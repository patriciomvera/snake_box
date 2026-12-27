import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s29613 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3219847) (lf 90117) (lf 90117)) (node (lf 1368103) (lf 122608700391432) (lf 1368103) (lf 1368103)) (node (lf 129207314768011) (lf 882795691481792520) (lf 129207314768011) (lf 129207314768011)) (node (lf 16175194349) (lf 101166478721066) (lf 16175194349) (lf 16175194349))) (node (node (lf 13624270987) (lf 1080943082922999824) (lf 13624270987) (lf 13624270987)) (node (lf 32439150206995) (lf 990873288258060308) (lf 32439150206995) (lf 32439150206995)) (node (lf 51132995625029) (lf 129749620490248) (lf 51132995625029) (lf 51132995625029)) (node (lf 16980598971) (lf 1098979471933440056) (lf 16980598971) (lf 16980598971))) (node (node (lf 12013756563) (lf 105564793733166) (lf 12013756563) (lf 12013756563)) (node (lf 35737953558581) (lf 891817741525762098) (lf 35737953558581) (lf 35737953558581)) (node (lf 1567320846287716436) (lf 91269397528596) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 3211529) (lf 8117540277710028996676) (lf 3211529) (lf 3211529))) (node (node (lf 85837127537679366701088780) (lf 131954818023496) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1026932878448541828) (lf 1004423676470984774) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15503777959) (lf 8707691955289546227748) (lf 15503777959) (lf 15503777959)) (lf 3227973))) (node (node (node (lf 7158066364012550996100) (lf 13423108168) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7046750217) (lf 129757338238984) (lf 7046750217) (lf 7046750217)) (node (lf 1062970472097464516) (lf 11408850952) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16309182643) (lf 972870983906623530) (lf 16309182643) (lf 16309182643))) (node (node (lf 112709673787531) (lf 819754091852234776) (lf 112709673787531) (lf 112709673787531)) (node (lf 8929043885775664726162) (lf 891817740586237988) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 102762974726248130400518164) (lf 666609717644263436) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 141304224719085) (lf 13154189380) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 99516339626117) (lf 112162266316852) (lf 99516339626117) (lf 99516339626117)) (node (lf 11585104751532957909018) (lf 122607895183416) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1827035) (lf 108861583835156) (lf 1827035) (lf 1827035)) (node (lf 3293461) (lf 972892974139195472) (lf 3293461) (lf 3293461))) (node (node (lf 270359) (lf 1135039061183922288) (lf 270359) (lf 270359)) (node (lf 7896134315035445444742) (lf 1099000918181838922) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15772246187) (lf 882795693897973796) (lf 15772246187) (lf 15772246187)) (lf 3244369))) (node (node (node (lf 13221666949) (lf 810727101253746704) (lf 13221666949) (lf 13221666949)) (node (lf 1400997) (lf 1004413776973873164) (lf 1400997) (lf 1400997)) (node (lf 1071978770998050958) (lf 101162049536008) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 2023543) (lf 8707755013380910923826) (lf 2023543) (lf 2023543))) (node (node (lf 5301739535) (lf 109956800512024) (lf 5301739535) (lf 5301739535)) (node (lf 101716973740197) (lf 1062954526426628132) (lf 101716973740197) (lf 101716973740197)) (node (lf 1777753) (lf 7453313345080875483148) (lf 1777753) (lf 1777753)) (node (lf 2105591) (lf 14764703824) (lf 2105591) (lf 2105591))) (node (node (lf 963870385950048390) (lf 12214501430) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1564855) (lf 14497079384) (lf 1564855) (lf 1564855)) (node (lf 1990891) (lf 990873288056635412) (lf 1990891) (lf 1990891)) (node (lf 3227941) (lf 1062964968028962898) (lf 3227941) (lf 3227941))) (node (node (lf 1269903) (lf 16107044948) (lf 1269903) (lf 1269903)) (node (lf 57729796874309) (lf 1062968266563772504) (lf 57729796874309) (lf 57729796874309)) (node (lf 139104396091621) (lf 972867686445547556) (lf 139104396091621) (lf 139104396091621)) (lf 3539291))) (node (node (node (lf 1140924421) (lf 102264245534736) (lf 1140924421) (lf 1140924421)) (node (lf 11745452199) (lf 1004396185324437524) (lf 11745452199) (lf 11745452199)) (node (lf 102158438020456222141603906) (lf 972885277557686280) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 17248985273) (lf 7969876246530466807864) (lf 17248985273) (lf 17248985273))) (node (node (lf 10035389081661512728588) (lf 98966515908636) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 1499191) (lf 11409285162) (lf 1499191) (lf 1499191)) (node (lf 138003542139083) (lf 945832894541742092) (lf 138003542139083) (lf 138003542139083)) (node (lf 8657969217) (lf 134156257230956) (lf 8657969217) (lf 8657969217))) (node (node (lf 6107389979) (lf 12885590080) (lf 6107389979) (lf 6107389979)) (node (lf 1663171) (lf 122608700489796) (lf 1663171) (lf 1663171)) (node (lf 6778560549) (lf 91270471270436) (lf 6778560549) (lf 6778560549)) (lf 3359031)) (node (node (lf 12953329821) (lf 81370235961352) (lf 12953329821) (lf 12953329821)) (node (lf 1663051) (lf 945832893064773640) (lf 1663051) (lf 1663051)) (node (lf 7449731119) (lf 107763280150566) (lf 7449731119) (lf 7449731119)) (lf 3244397)))) (node (node (node (node (lf 155655) (lf 3539325) (lf 155655) (lf 155655)) (node (lf 127005875364007) (lf 111057050353672) (lf 127005875364007) (lf 127005875364007)) (node (lf 8634058123378647646346) (lf 972867685371379720) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7852679251) (lf 828755796904312874) (lf 7852679251) (lf 7852679251))) (node (node (lf 7453250302387237781643) (lf 8855419019271705673744) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 63225878437907) (lf 1062972117538930708) (lf 63225878437907) (lf 63225878437907)) (node (lf 46734814781461) (lf 1062964968028782600) (lf 46734814781461) (lf 46734814781461)) (node (lf 16846250171) (lf 8117540271112959230008) (lf 16846250171) (lf 16846250171))) (node (node (lf 1220629) (lf 113261375242286) (lf 1220629) (lf 1220629)) (node (lf 35737953558553) (lf 972875382422962226) (lf 35737953558553) (lf 35737953558553)) (node (lf 121510733389981) (lf 6789167512429386874900) (lf 121510733389981) (lf 121510733389981)) (node (lf 3244301) (lf 990899677141106756) (lf 3244301) (lf 3244301))) (node (node (lf 121506572230805) (lf 13826097230) (lf 121506572230805) (lf 121506572230805)) (node (lf 98530627489893313900199942) (lf 1099000917913403462) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13282160193960349040712) (lf 111061680865316) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3162439))) (node (node (node (lf 2483101701) (lf 13826023502) (lf 2483101701) (lf 2483101701)) (node (lf 7046897673) (lf 1004384090159480844) (lf 7046897673) (lf 7046897673)) (node (lf 8707854107422429315212) (lf 11945787400) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 68727329300533) (lf 945849387216158762) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 112709673787525) (lf 12080021528) (lf 112709673787525) (lf 112709673787525)) (node (lf 31339638579237) (lf 909817291058266148) (lf 31339638579237) (lf 31339638579237)) (node (lf 103367511432038939215151126) (lf 7748371178268217606156) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9445872513900345131228) (lf 13288210502) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 98966046916740) (lf 1080962874132299828) (lf 98966046916740) (lf 98966046916740)) (node (lf 138001260109979) (lf 101162049855544) (lf 138001260109979) (lf 138001260109979)) (node (lf 876647) (lf 120956211920916) (lf 876647) (lf 876647)) (node (lf 3424537) (lf 990910671452045392) (lf 3424537) (lf 3424537))) (node (node (lf 221199) (lf 1080977167783460942) (lf 221199) (lf 221199)) (node (lf 1646665) (lf 134155384815696) (lf 1646665) (lf 1646665)) (node (lf 68727060930661) (lf 891802893152731172) (lf 68727060930661) (lf 68727060930661)) (lf 3162451))) (node (node (node (lf 1543577607) (lf 9663873040) (lf 1543577607) (lf 1543577607)) (node (lf 15906201765) (lf 972854491702034444) (lf 15906201765) (lf 15906201765)) (node (lf 44535523123217) (lf 13556596744) (lf 44535523123217) (lf 44535523123217)) (node (lf 2023655) (lf 1098976173398753330) (lf 2023655) (lf 2023655))) (node (node (lf 11745239183) (lf 1671192) (lf 11745239183) (lf 11745239183)) (node (lf 134702322573477) (lf 1099000915631702052) (lf 134702322573477) (lf 134702322573477)) (node (lf 48933972287513) (lf 107761535320076) (lf 48933972287513) (lf 48933972287513)) (node (lf 2056439) (lf 120960372670546) (lf 2056439) (lf 2056439))) (node (node (lf 48929945329673) (lf 105565599039546) (lf 48929945329673) (lf 48929945329673)) (node (lf 11806492703664705568800) (lf 1564776) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1990819) (lf 945837292588253204) (lf 1990819) (lf 1990819)) (node (lf 3424553) (lf 9003074078436385194076) (lf 3424553) (lf 3424553))) (node (node (lf 1564823) (lf 131955757547606) (lf 1564823) (lf 1564823)) (node (lf 57729259970569) (lf 1062972122370768988) (lf 57729259970569) (lf 57729259970569)) (node (lf 16980517101) (lf 9003074047650059616292) (lf 16980517101) (lf 16980517101)) (lf 3342685))) (node (node (node (lf 4899151881) (lf 109960827043856) (lf 4899151881) (lf 4899151881)) (node (lf 16040452263) (lf 12819005460) (lf 16040452263) (lf 16040452263)) (node (lf 102158438020456222074355730) (lf 1098986069003108360) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 140753999134904) (lf 891813886658396216) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 10805715085) (lf 900805693018800156) (lf 10805715085) (lf 10805715085)) (node (lf 101717107957927) (lf 1004413778987139114) (lf 101717107957927) (lf 101717107957927)) (node (lf 120410684874907) (lf 6789140490831622602772) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105585) (lf 9002902928456405270596) (lf 2105585) (lf 2105585))) (node (node (lf 14698127515) (lf 138551351017536) (lf 14698127515) (lf 14698127515)) (node (lf 11953868501719538221060) (lf 1004421477313478724) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 16443547845) (lf 9002758795676143108132) (lf 16443547845) (lf 16443547845)) (lf 3391803)) (node (node (lf 319523) (lf 122606552645640) (lf 319523) (lf 319523)) (node (lf 12175328513094792527882) (lf 801722100888010760) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16175194287) (lf 129753513033766) (lf 16175194287) (lf 16175194287)) (lf 3285391)))) (node (node (node (node (lf 1138821) (lf 3539327) (lf 1138821) (lf 1138821)) (node (lf 1035923583015338118) (lf 122609640030216) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 112713566560397) (lf 828753594659684360) (lf 112713566560397) (lf 112713566560397)) (node (lf 16577896691) (lf 11409162282) (lf 16577896691) (lf 16577896691))) (node (node (lf 9887580933094851559428) (lf 864776894657298456) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 133602945179827) (lf 1004396186398179364) (lf 133602945179827) (lf 133602945179827)) (node (lf 51133264076821) (lf 1098999263142838280) (lf 51133264076821) (lf 51133264076821)) (node (lf 68727329366109) (lf 9003002001051137835064) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 46732801155093) (lf 7379562419573154644020) (lf 46732801155093) (lf 46732801155093)) (node (lf 3825639449) (lf 1098983324385181746) (lf 3825639449) (lf 3825639449)) (node (lf 121510666272924) (lf 801722104512135188) (lf 121510666272924) (lf 121510666272924)) (node (lf 3375377) (lf 9003074065242245660740) (lf 3375377) (lf 3375377))) (node (node (lf 121506840682637) (lf 131955086458964) (lf 121506840682637) (lf 121506840682637)) (node (lf 127007486189767) (lf 972888576562495562) (lf 127007486189767) (lf 127007486189767)) (node (lf 7181262891) (lf 120957285662756) (lf 7181262891) (lf 7181262891)) (lf 3162443))) (node (node (node (lf 4630618117) (lf 1597524) (lf 4630618117) (lf 4630618117)) (node (lf 10994736874783047434250) (lf 765688908842614796) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 44535523139599) (lf 1062947375842476040) (lf 44535523139599) (lf 44535523139599)) (node (lf 13724904574675183108148) (lf 11946033202) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 10537246853) (lf 112162400288792) (lf 10537246853) (lf 10537246853)) (node (lf 64324987412517) (lf 945846088077295652) (lf 64324987412517) (lf 64324987412517)) (node (lf 119311441649815) (lf 747674510937079820) (lf 119311441649815) (lf 119311441649815)) (node (lf 1139548161054703836) (lf 134153707094086) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 3691192343) (lf 138550545711156) (lf 3691192343) (lf 3691192343)) (node (lf 1126004372998013082) (lf 13288333382) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1892581) (lf 7748515297854340235284) (lf 1892581) (lf 1892581)) (node (lf 3490077) (lf 1098999263142838352) (lf 3490077) (lf 3490077))) (node (node (lf 778255) (lf 8855419053356566134862) (lf 778255) (lf 778255)) (node (lf 40136939708425) (lf 1004423677276291154) (lf 40136939708425) (lf 40136939708425)) (node (lf 1639378441600868458) (lf 972867685371740196) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3293523))) (node (node (node (lf 11208351879) (lf 85771570872336) (lf 11208351879) (lf 11208351879)) (node (lf 1941645) (lf 76972794044428) (lf 1941645) (lf 1941645)) (node (lf 1513254010252492816) (lf 14764703752) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 16577880247) (lf 115461069619256) (lf 16577880247) (lf 16577880247))) (node (node (lf 11745222791) (lf 138546787287064) (lf 11745222791) (lf 11745222791)) (node (lf 134702591025301) (lf 1004410480183771174) (lf 134702591025301) (lf 134702591025301)) (node (lf 14564376776) (lf 118756651761676) (lf 14564376776) (lf 14564376776)) (node (lf 2023663) (lf 14496366680) (lf 2023663) (lf 2023663))) (node (node (lf 84628054252200188107210772) (lf 12482936890) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 17248559265) (lf 15839518828) (lf 17248559265) (lf 17248559265)) (node (lf 7852597349) (lf 8707836061681529323540) (lf 7852597349) (lf 7852597349)) (lf 3359023)) (node (node (lf 8191210140627507527822) (lf 138554572243056) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 57730333745161) (lf 1099008066416705644) (lf 57730333745161) (lf 57730333745161)) (node (lf 16980484301) (lf 97867675353126) (lf 16980484301) (lf 16980484301)) (lf 3195235))) (node (node (node (lf 1812045835) (lf 981896878617214992) (lf 1812045835) (lf 1812045835)) (node (lf 1433745) (lf 891794096455729172) (lf 1433745) (lf 1433745)) (node (lf 981902380672499858) (lf 1098987168514752520) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 140753864687800) (lf 7969903268128231079992) (lf 140753864687800) (lf 140753864687800))) (node (node (lf 5570207763) (lf 113260167282716) (lf 5570207763) (lf 5570207763)) (node (lf 135802102669479) (lf 105014769811498) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224371956933029675162) (lf 7453223277486374420500) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3187075) (lf 990899676335702084) (lf 3187075) (lf 3187075))) (node (node (lf 14698111115) (lf 1080976074177642568) (lf 14698111115) (lf 14698111115)) (node (lf 125907840344261) (lf 107759119622212) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892455) (lf 97867541135396) (lf 1892455) (lf 1892455)) (lf 3408193)) (node (node (lf 1368227) (lf 122607492284424) (lf 1368227) (lf 1368227)) (node (lf 129206509478091) (lf 81369229328392) (lf 129206509478091) (lf 129206509478091)) (node (lf 16040911023) (lf 7969876236634862157862) (lf 16040911023) (lf 16040911023)) (lf 3178869)))) (node (node (node (node (lf 1204359) (lf 10940022812) (lf 1204359) (lf 1204359)) (node (lf 2617548809) (lf 122610311200776) (lf 2617548809) (lf 2617548809)) (node (lf 130306960629957) (lf 990883183660941320) (lf 130306960629957) (lf 130306960629957)) (node (lf 16577880275) (lf 882798990822244394) (lf 16577880275) (lf 16577880275))) (node (node (lf 1206980094170578948) (lf 10469212184) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 133603213631667) (lf 14966620196) (lf 133603213631667) (lf 133603213631667)) (node (lf 64327672045637) (lf 6789068428839538032652) (lf 64327672045637) (lf 64327672045637)) (node (lf 14020102025499227553884) (lf 13153992772) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 83418980840614172431630340) (lf 7600959377255090946100) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12953526455) (lf 882806688410271800) (lf 12953526455) (lf 12953526455)) (node (lf 1826911) (lf 828743702276407316) (lf 1826911) (lf 1826911)) (node (lf 3178773) (lf 945866977925791818) (lf 3178773) (lf 3178773))) (node (node (lf 990879889489084564) (lf 14631403610) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 127008023109831) (lf 111063493050442) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040943819) (lf 7305793448880598712356) (lf 16040943819) (lf 16040943819)) (lf 3293515))) (node (node (node (lf 10000375941) (lf 14631329882) (lf 10000375941) (lf 10000375941)) (node (lf 12550758539) (lf 14966423564) (lf 12550758539) (lf 12550758539)) (node (lf 113813078204559) (lf 891813885987192840) (lf 113813078204559) (lf 113813078204559)) (node (lf 16980549861) (lf 11946229810) (lf 16980549861) (lf 16980549861))) (node (node (lf 7526974222789667537028) (lf 112163071459352) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 64325255864341) (lf 990882084351082532) (lf 64325255864341) (lf 64325255864341)) (node (lf 8191327264458147414166) (lf 801717706465624076) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 974959) (lf 129755928952906) (lf 974959) (lf 974959))) (node (node (lf 14429642899) (lf 105565330604086) (lf 14429642899) (lf 14429642899)) (node (lf 516151) (lf 778320) (lf 516151) (lf 516151)) (node (lf 1925351) (lf 8707745989688981749780) (lf 1925351) (lf 1925351)) (node (lf 3490079) (lf 8707836095766389784658) (lf 3490079) (lf 3490079))) (node (node (lf 1319055) (lf 14362001492) (lf 1319055) (lf 1319055)) (node (lf 57730333745223) (lf 1099000918718709842) (lf 57730333745223) (lf 57730333745223)) (node (lf 132507057873101) (lf 8117513238520078680100) (lf 132507057873101) (lf 132507057873101)) (lf 3227993))) (node (node (node (lf 13356032135) (lf 98965710602256) (lf 13356032135) (lf 13356032135)) (node (lf 11142112669538808283150) (lf 860277698713649172) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 50033618231379) (lf 891820483057057800) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577896665) (lf 134152767569976) (lf 16577896665) (lf 16577896665))) (node (node (lf 1187857) (lf 16912449560) (lf 1187857) (lf 1187857)) (node (lf 1098979476296319124) (lf 91266445205542) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 104576584825608357357895706) (lf 134149814779916) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1958079) (lf 129757136912476) (lf 1958079) (lf 1958079))) (node (node (lf 1946378251) (lf 13691781184) (lf 1946378251) (lf 1946378251)) (node (lf 614467) (lf 891820484734795844) (lf 614467) (lf 614467)) (node (lf 7315693637) (lf 1098959680724336660) (lf 7315693637) (lf 7315693637)) (lf 3506479)) (node (node (lf 2214797329) (lf 12818645087) (lf 2214797329) (lf 2214797329)) (node (lf 13490503876) (lf 828739301008310280) (lf 13490503876) (lf 13490503876)) (node (lf 7584211047) (lf 828753596270444582) (lf 7584211047) (lf 7584211047)) (lf 3211625))) (node (node (node (lf 9597722763) (lf 8043708236831480463376) (lf 9597722763) (lf 9597722763)) (node (lf 1974417) (lf 122605479264276) (lf 1974417) (lf 1974417)) (node (lf 51133264076883) (lf 1098989367538040840) (lf 51133264076883) (lf 51133264076883)) (node (lf 8255135803) (lf 972878680488017976) (lf 8255135803) (lf 8255135803))) (node (node (lf 12013707411) (lf 117658213859356) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651925142) (lf 860288695843356722) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 68725718605909) (lf 8117306064141126238228) (lf 68725718605909) (lf 68725718605909)) (node (lf 3285391) (lf 8117513256112264724548) (lf 3285391) (lf 3285391))) (node (node (lf 15944730714125) (lf 1135017065582329928) (lf 15944730714125) (lf 15944730714125)) (node (lf 1026932878649893058) (lf 945864779774967878) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 16040911047) (lf 828752496758816804) (lf 16040911047) (lf 16040911047)) (lf 3522881)) (node (node (lf 10773348927598900822020) (lf 778248) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 129206375243915) (lf 747687700647411720) (lf 129206375243915) (lf 129206375243915)) (node (lf 62129722695761) (lf 9002956955159259398182) (lf 62129722695761) (lf 62129722695761)) (lf 3342709))))) (node (node (node (node (node (lf 155653) (lf 3391869) (lf 155653) (lf 155653)) (node (lf 3691372583) (lf 108864469516296) (lf 3691372583) (lf 3691372583)) (node (lf 8634058124478226456770) (lf 891802890870751240) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 17248952557) (lf 7453313361573549899818) (lf 17248952557) (lf 17248952557))) (node (node (lf 11476885643) (lf 117657408552976) (lf 11476885643) (lf 11476885643)) (node (lf 63225878454323) (lf 1004423673115541524) (lf 63225878454323) (lf 63225878454323)) (node (lf 64327672045651) (lf 134148203872264) (lf 64327672045651) (lf 64327672045651)) (node (lf 16846315739) (lf 7969939296925250109496) (lf 16846315739) (lf 16846315739))) (node (node (lf 14161240211) (lf 918844286823890990) (lf 14161240211) (lf 14161240211)) (node (lf 3825655861) (lf 909832140035276850) (lf 3825655861) (lf 3825655861)) (node (lf 1567303803656110108) (lf 7231871355800711905300) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 3227913) (lf 972885278631592004) (lf 3227913) (lf 3227913))) (node (node (lf 10478164982626875818004) (lf 138551887888456) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1630279) (lf 108864469794886) (lf 1630279) (lf 1630279)) (node (lf 1108016365720617126) (lf 9002839860469435924516) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3260741))) (node (node (node (lf 1089541) (lf 13423370312) (lf 1089541) (lf 1089541)) (node (lf 3825508361) (lf 134153237331976) (lf 3825508361) (lf 3825508361)) (node (lf 990904631520952460) (lf 93463857414152) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 9224480056519836713138) (lf 990885382684540970) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10537246859) (lf 864790088797028376) (lf 10537246859) (lf 10537246859)) (node (lf 8929061900174174208146) (lf 891802892548751396) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1761367) (lf 9002677717688710758412) (lf 1761367) (lf 1761367)) (node (lf 141304224719069) (lf 129755526299716) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 810733704834072708) (lf 13691682868) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 11585104751532957843482) (lf 1004418177973239864) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1827031) (lf 111060607123476) (lf 1827031) (lf 1827031)) (node (lf 3326229) (lf 990907372917112912) (lf 3326229) (lf 3326229))) (node (node (lf 270351) (lf 963883575726997582) (lf 270351) (lf 270351)) (node (lf 8486430125394151096454) (lf 122609640030288) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9224444023324234301610) (lf 9002893903664964468772) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3260753))) (node (node (node (lf 13221798021) (lf 900799095143333904) (lf 13221798021) (lf 13221798021)) (node (lf 1400973) (lf 122604942393356) (lf 1400973) (lf 1400973)) (node (lf 1071978770998018190) (lf 1062950674377408520) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7986798679) (lf 97863514849330) (lf 7986798679) (lf 7986798679))) (node (node (lf 5301985295) (lf 13422362648) (lf 5301985295) (lf 5301985295)) (node (lf 101716973740181) (lf 1062939679261450276) (lf 101716973740181) (lf 101716973740181)) (node (lf 48934106603593) (lf 7969822179145682452492) (lf 48934106603593) (lf 48934106603593)) (node (lf 2105583) (lf 852048) (lf 2105583) (lf 2105583))) (node (node (lf 13745439023113) (lf 117659958689846) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564847) (lf 14496292952) (lf 1564847) (lf 1564847)) (node (lf 1925315) (lf 1098959680724140052) (lf 1925315) (lf 1925315)) (node (lf 3260709) (lf 1098993765584797778) (lf 3260709) (lf 3260709))) (node (node (lf 1564827) (lf 16912449620) (lf 1564827) (lf 1564827)) (node (lf 44535120437257) (lf 1062972122102333528) (lf 44535120437257) (lf 44535120437257)) (node (lf 132507057823949) (lf 9002983975657512042532) (lf 132507057823949) (lf 132507057823949)) (lf 3195229))) (node (node (node (lf 1677860873) (lf 105562780467216) (lf 1677860873) (lf 1677860873)) (node (lf 11745452175) (lf 860285395295158292) (lf 11745452175) (lf 11745452175)) (node (lf 102157552558725185994768402) (lf 990899676335603720) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16443449529) (lf 8117450199120411656248) (lf 16443449529) (lf 16443449529))) (node (node (lf 10035389081661512728584) (lf 8855247889082935050268) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 93694038668630720082395158) (lf 14966669354) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 121510733373595) (lf 9002956940865608237068) (lf 121510733373595) (lf 121510733373595)) (node (lf 2105597) (lf 891820483728162884) (lf 2105597) (lf 2105597))) (node (node (lf 10537361555) (lf 117660629778496) (lf 10537361555) (lf 10537361555)) (node (lf 1728707) (lf 945863680263340100) (lf 1728707) (lf 1728707)) (node (lf 16443613413) (lf 747687703466000420) (lf 16443613413) (lf 16443613413)) (lf 3424567)) (node (node (lf 12953329809) (lf 122605478772744) (lf 12953329809) (lf 12953329809)) (node (lf 58829979639883) (lf 76972793364488) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175194347) (lf 118758396592166) (lf 16175194347) (lf 16175194347)) (lf 3260781)))) (node (node (node (node (lf 155659) (lf 3359103) (lf 155659) (lf 155659)) (node (lf 127005338427527) (lf 122609103093768) (lf 127005338427527) (lf 127005338427527)) (node (lf 8634058124478159274122) (lf 990882084149297160) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7852679219) (lf 8707691958588081111082) (lf 7852679219) (lf 7852679219))) (node (node (lf 1155085) (lf 131951059927056) (lf 1155085) (lf 1155085)) (node (lf 92487031301390908245950482) (lf 1099000914557960212) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 64327135158293) (lf 1098993765584617480) (lf 64327135158293) (lf 64327135158293)) (node (lf 16846119099) (lf 972878681561825336) (lf 16846119099) (lf 16846119099))) (node (node (lf 15944596496389) (lf 11677630510) (lf 15944596496389) (lf 15944596496389)) (node (lf 3825655833) (lf 1004421476105519154) (lf 3825655833) (lf 3825655833)) (node (lf 139103053766813) (lf 93468420816916) (lf 139103053766813) (lf 139103053766813)) (node (lf 3260685) (lf 9003002007648207601732) (lf 3260685) (lf 3260685))) (node (node (lf 121506572230797) (lf 117661435084884) (lf 121506572230797) (lf 121506572230797)) (node (lf 98531217785703672605851654) (lf 122609103142986) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925227) (lf 11006509092) (lf 1925227) (lf 1925227)) (lf 3211591))) (node (node (node (lf 4630585349) (lf 688163) (lf 4630585349) (lf 4630585349)) (node (lf 1333096278577676296) (lf 860277698176778252) (lf 1333096278577676296) (lf 1333096278577676296)) (node (lf 1062970472097415308) (lf 882803388063301640) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 68727329169461) (lf 101167015591986) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10537279629) (lf 1080962874132037656) (lf 10537279629) (lf 10537279629)) (node (lf 31339638579221) (lf 1004413778584485924) (lf 31339638579221) (lf 31339638579221)) (node (lf 119311441748167) (lf 738667311682322444) (lf 119311441748167) (lf 119311441748167)) (node (lf 1153060609606975724) (lf 120959567364166) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 810733704834072708) (lf 117659824472116) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 855786745484361882) (lf 13154902084) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 942183) (lf 9932963860) (lf 942183) (lf 942183)) (node (lf 3490073) (lf 1062968266563715152) (lf 3490073) (lf 3490073))) (node (node (lf 778267) (lf 117661569302606) (lf 778267) (lf 778267)) (node (lf 44535120453701) (lf 972892974609006674) (lf 44535120453701) (lf 44535120453701)) (node (lf 13429788193594314408036) (lf 7969903257133114802212) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3195219))) (node (node (node (lf 2617319431) (lf 6641530507245635469328) (lf 2617319431) (lf 2617319431)) (node (lf 15906201741) (lf 1004421473555382284) (lf 15906201741) (lf 15906201741)) (node (lf 62127843434513) (lf 655368) (lf 62127843434513) (lf 62127843434513)) (node (lf 2023639) (lf 107764488110136) (lf 2023639) (lf 2023639))) (node (node (lf 13892722831) (lf 13825064984) (lf 13892722831) (lf 13892722831)) (node (lf 134702322573461) (lf 1004403883113906214) (lf 134702322573461) (lf 134702322573461)) (node (lf 1549287205854937160) (lf 108861046964236) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 2056431) (lf 14093713490) (lf 2056431) (lf 2056431))) (node (node (lf 48932092846089) (lf 109963645616186) (lf 48932092846089) (lf 48932092846089)) (node (lf 1441222253865320480) (lf 852063) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 8929278100447367282850) (lf 8707809040083765051412) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3162411) (lf 1099008059235991656) (lf 3162411) (lf 3162411))) (node (node (lf 1826967) (lf 138552827412566) (lf 1826967) (lf 1826967)) (node (lf 57730333810761) (lf 1099000919389798492) (lf 57730333810761) (lf 57730333810761)) (node (lf 16175177933) (lf 6789167522324991524902) (lf 16175177933) (lf 16175177933)) (lf 3318163))) (node (node (node (lf 79791760533807327459983364) (lf 9298059812248247402512) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 131403384971431) (lf 14966489108) (lf 131403384971431) (lf 131403384971431)) (node (lf 133605361377491) (lf 108857020432392) (lf 133605361377491) (lf 133605361377491)) (node (lf 1153056760913395896) (lf 891813888269008952) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 87970662170764) (lf 109961632350236) (lf 87970662170764) (lf 87970662170764)) (node (lf 101717107957911) (lf 1004418177033715754) (lf 101717107957911) (lf 101717107957911)) (node (lf 138003407855771) (lf 90169885884436) (lf 138003407855771) (lf 138003407855771)) (node (lf 2105537) (lf 7969903274725300846660) (lf 2105537) (lf 2105537))) (node (node (lf 12550627475) (lf 112163608494152) (lf 12550627475) (lf 12550627475)) (node (lf 11953940559313576148996) (lf 990899676537126980) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16443547813) (lf 93469494558756) (lf 16443547813) (lf 16443547813)) (lf 3506491)) (node (node (lf 352291) (lf 122606686879752) (lf 352291) (lf 352291)) (node (lf 12175328519691862294538) (lf 828743699054886920) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16040943823) (lf 134151559610406) (lf 16040943823) (lf 16040943823)) (lf 3457393)))) (node (node (node (node (lf 1204357) (lf 900799095143686160) (lf 1204357) (lf 1204357)) (node (lf 1035927981061849222) (lf 118753631862792) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 130306960629963) (lf 11140382728) (lf 130306960629963) (lf 130306960629963)) (node (lf 16846332147) (lf 120957688315946) (lf 16846332147) (lf 16846332147))) (node (node (lf 9887580933094851559428) (lf 900805692213133336) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 102816485367955) (lf 1004400584444756004) (lf 102816485367955) (lf 102816485367955)) (node (lf 64327403610181) (lf 134148204068872) (lf 64327403610181) (lf 64327403610181)) (node (lf 114852675792889672658419804) (lf 1062950674377801784) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 46732801187861) (lf 918839889179967540) (lf 46732801187861) (lf 46732801187861)) (node (lf 4362543129) (lf 1099000916571226162) (lf 4362543129) (lf 4362543129)) (node (lf 138553297944732) (lf 101165002326036) (lf 138553297944732) (lf 138553297944732)) (node (lf 3408145) (lf 108858631127110) (lf 3408145) (lf 3408145))) (node (node (lf 121506572181645) (lf 981902380201885782) (lf 121506572181645) (lf 121506572181645)) (node (lf 113812943986823) (lf 1004421477716131914) (lf 113812943986823) (lf 113812943986823)) (node (lf 16040960235) (lf 11006705700) (lf 16040960235) (lf 16040960235)) (lf 3195211))) (node (node (node (lf 2483200005) (lf 14362632278) (lf 2483200005) (lf 2483200005)) (node (lf 10994736881380117200906) (lf 1004400582834143244) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 100949364644900102929465358) (lf 1098976173398310920) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 112434676543674628493180980) (lf 115460666966066) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 112710479093893) (lf 12214255640) (lf 112710479093893) (lf 112710479093893)) (node (lf 64324987412501) (lf 1004418176631062564) (lf 64324987412501) (lf 64324987412501)) (node (lf 135804116164807) (lf 6789167508031340363788) (lf 135804116164807) (lf 135804116164807)) (node (lf 1153060609204256988) (lf 13556645962) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 5838675991) (lf 918836590779252790) (lf 5838675991) (lf 5838675991)) (node (lf 9224227823600260169882) (lf 14966898758) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925349) (lf 7969876226739257507860) (lf 1925349) (lf 1925349)) (node (lf 3522845) (lf 129749620686928) (lf 3522845) (lf 3522845))) (node (node (lf 86441664369572614215221262) (lf 131955220676686) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 48933703852103) (lf 115455701016658) (lf 48933703852103) (lf 48933703852103)) (node (lf 1639378441399517284) (lf 990882084149657636) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3391829))) (node (node (node (lf 13355835527) (lf 95667175669776) (lf 13355835527) (lf 13355835527)) (node (lf 15906152589) (lf 122604942589964) (lf 15906152589) (lf 15906152589)) (node (lf 12396716465226540187664) (lf 851976) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16577781975) (lf 120958627840056) (lf 16577781975) (lf 16577781975))) (node (node (lf 13892706439) (lf 14362001432) (lf 13892706439) (lf 13892706439)) (node (lf 134702322458773) (lf 1004413778718703654) (lf 134702322458773) (lf 134702322458773)) (node (lf 1794139) (lf 120955675049996) (lf 1794139) (lf 1794139)) (node (lf 2023647) (lf 129756868477016) (lf 2023647) (lf 2023647))) (node (node (lf 84628054252196339615170568) (lf 131953878499386) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1153027620231119008) (lf 16376127604) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7047258181) (lf 9002983966861419020308) (lf 7047258181) (lf 7047258181)) (lf 3408175)) (node (node (lf 2214830105) (lf 105013293342740) (lf 2214830105) (lf 2214830105)) (node (lf 119310502125765) (lf 666609712007053320) (lf 119310502125765) (lf 119310502125765)) (node (lf 9298240007368016167116) (lf 8707664934791293583398) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3228003))) (node (node (node (lf 2885787659) (lf 13691387920) (lf 2885787659) (lf 2885787659)) (node (lf 1974447) (lf 1004411578487455764) (lf 1974447) (lf 1974447)) (node (lf 1089988771729391762) (lf 111056043720712) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 2056315) (lf 8117477220718175928376) (lf 2056315) (lf 2056315))) (node (node (lf 5570453523) (lf 10469670940) (lf 5570453523) (lf 5570453523)) (node (lf 100617327796375) (lf 93465468461098) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956933029609626) (lf 738671708118220820) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3195139) (lf 107759119499332) (lf 3195139) (lf 3195139))) (node (node (lf 14698373275) (lf 113263120072776) (lf 14698373275) (lf 14698373275)) (node (lf 112713432342661) (lf 1062957271447494724) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047274567) (lf 801730898994544676) (lf 7047274567) (lf 7047274567)) (lf 3440961)) (node (node (lf 1400995) (lf 105015708942344) (lf 1400995) (lf 1400995)) (node (lf 113813212455051) (lf 945837291111350280) (lf 113813212455051) (lf 113813212455051)) (node (lf 16040714415) (lf 9002893904764476096550) (lf 16040714415) (lf 16040714415)) (lf 3228021)))) (node (node (node (node (lf 1335431) (lf 112163608395811) (lf 1335431) (lf 1335431)) (node (lf 7046750245) (lf 12818645000) (lf 7046750245) (lf 7046750245)) (node (lf 121509793800333) (lf 91266444738568) (lf 121509793800333) (lf 121509793800333)) (node (lf 16577880243) (lf 7969876238833885413418) (lf 16577880243) (lf 16577880243))) (node (node (lf 1206980094371930116) (lf 1080949679992307736) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 133603213598867) (lf 882810541331480612) (lf 133603213598867) (lf 133603213598867)) (node (lf 51132995510293) (lf 81373255860236) (lf 51132995510293) (lf 51132995510293)) (node (lf 139105067245805) (lf 115461874925636) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 83418980840616371454885892) (lf 900818887158333492) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12953526453) (lf 891813887665029176) (lf 12953526453) (lf 12953526453)) (node (lf 778331) (lf 8707691946493453205524) (lf 778331) (lf 778331)) (node (lf 3195157) (lf 972888576092667978) (lf 3195157) (lf 3195157))) (node (node (lf 990879889489084556) (lf 1080983771027472474) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 118211393151111) (lf 111057654505546) (lf 118211393151111) (lf 118211393151111)) (node (lf 16040943787) (lf 882795692287361060) (lf 16040943787) (lf 16040943787)) (lf 3490127))) (node (node (node (lf 11074117765) (lf 16107462768) (lf 11074117765) (lf 11074117765)) (node (lf 15772115115) (lf 882782499154460684) (lf 15772115115) (lf 15772115115)) (node (lf 131405532684431) (lf 101160438923272) (lf 131405532684431) (lf 131405532684431)) (node (lf 16980549813) (lf 129754318340146) (lf 16980549813) (lf 16980549813))) (node (node (lf 1140973579) (lf 105558753935384) (lf 1140973579) (lf 1140973579)) (node (lf 64324987297813) (lf 1004423674189283364) (lf 64324987297813) (lf 64324987297813)) (node (lf 9076798002144061571222) (lf 8707664920497642422284) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 909407) (lf 134153975529546) (lf 909407) (lf 909407))) (node (node (lf 12282159239) (lf 109963377180726) (lf 12282159239) (lf 12282159239)) (node (lf 516143) (lf 1826896) (lf 516143) (lf 516143)) (node (lf 1990887) (lf 9002893894868871446548) (lf 1990887) (lf 1990887)) (node (lf 3522847) (lf 9002984000946279481426) (lf 3522847) (lf 3522847))) (node (node (lf 1564833) (lf 1080981565829988436) (lf 1564833) (lf 1564833)) (node (lf 48933166964745) (lf 990910671653404760) (lf 48933166964745) (lf 48933166964745)) (node (lf 16175177963) (lf 945846088681275428) (lf 16175177963) (lf 16175177963)) (lf 3277145))) (node (node (node (lf 891803995751956615) (lf 918834389205827600) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 11142328850567594852390) (lf 738671709124853780) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 50033483997203) (lf 909834881834975240) (lf 50033483997203) (lf 50033483997203)) (node (lf 16577896633) (lf 7305793459875714990136) (lf 16577896633) (lf 16577896633))) (node (node (lf 44531361882121) (lf 6641611578635998052380) (lf 44531361882121) (lf 44531361882121)) (node (lf 9002839869819446395028) (lf 1062940778773078054) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 121510733439179) (lf 7748515293456293724172) (lf 121510733439179) (lf 121510733439179)) (node (lf 9445859000902036996286) (lf 134155183489116) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 3959660571) (lf 1080976073640771648) (lf 3959660571) (lf 3959660571)) (node (lf 680003) (lf 1004411581708681284) (lf 680003) (lf 680003)) (node (lf 7315693605) (lf 9003074038853966594068) (lf 7315693605) (lf 7315693605)) (lf 3162419)) (node (node (lf 4362346521) (lf 76972189384712) (lf 4362346521) (lf 4362346521)) (node (lf 118760746303684) (lf 9395339272) (lf 118760746303684) (lf 118760746303684)) (node (lf 7584211023) (lf 8117396146029278461990) (lf 7584211023) (lf 7584211023)) (lf 3309929))) (node (node (node (lf 10403029131) (lf 113259361976336) (lf 10403029131) (lf 10403029131)) (node (lf 131954281660560) (lf 945837291984273428) (lf 131954281660560) (lf 131954281660560)) (node (lf 48933972369477) (lf 115454224498696) (lf 48933972369477) (lf 48933972369477)) (node (lf 16980599027) (lf 990893079265935416) (lf 16980599027) (lf 16980599027))) (node (node (lf 14161191059) (lf 119857237147676) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651826838) (lf 14966734898) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 51133398294557) (lf 738671709728833556) (lf 51133398294557) (lf 51133398294557)) (node (lf 3293443) (lf 945863680867319876) (lf 3293443) (lf 3293443))) (node (node (lf 18143888187405) (lf 117661166649416) (lf 18143888187405) (lf 18143888187405)) (node (lf 918844288368394372) (lf 1004418178912763974) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16040911015) (lf 7969822192339821985828) (lf 16040911015) (lf 16040911015)) (lf 3547567)) (node (node (lf 12148056197) (lf 1826824) (lf 12148056197) (lf 12148056197)) (node (lf 129207314800843) (lf 801730896981164040) (lf 129207314800843) (lf 129207314800843)) (node (lf 13577380161132323242088) (lf 990883184466690086) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3252619))))) (node (node (node (node (node (lf 286725) (lf 3416479) (lf 286725) (lf 286725)) (node (lf 6912598055) (lf 108858027065352) (lf 6912598055) (lf 6912598055)) (node (lf 8043708269824413548682) (lf 90165322481672) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 140753663541484) (lf 828755795293700138) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 13624369291) (lf 8855401004873196158992) (lf 13624369291) (lf 13624369291)) (node (lf 63225878470707) (lf 81370840555540) (lf 63225878470707) (lf 63225878470707)) (node (lf 51132995624981) (lf 990907372917112840) (lf 51132995624981) (lf 51132995624981)) (node (lf 16846315707) (lf 8117513249515194957880) (lf 16846315707) (lf 16846315707))) (node (node (lf 14161436819) (lf 109962840309806) (lf 14161436819) (lf 14161436819)) (node (lf 31339772813337) (lf 122607492530226) (lf 31339772813337) (lf 31339772813337)) (node (lf 1567320846287716380) (lf 7748380189865518874644) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 3178765) (lf 8707836088069808390212) (lf 3178765) (lf 3178765))) (node (node (lf 10478164982626875817996) (lf 113263388557390) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 47834057990151) (lf 108858631249990) (lf 47834057990151) (lf 47834057990151)) (node (lf 7047274569) (lf 107763145932836) (lf 7047274569) (lf 7047274569)) (lf 3293509))) (node (node (node (lf 872488965) (lf 1671331) (lf 872488965) (lf 872488965)) (node (lf 7046897701) (lf 134155384815624) (lf 7046897701) (lf 7046897701)) (node (lf 1062962225558880396) (lf 945849385739436040) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2007157) (lf 93465468338218) (lf 2007157) (lf 2007157))) (node (node (lf 112710479093899) (lf 900818886352863256) (lf 112710479093899) (lf 112710479093899)) (node (lf 8929061901273685835922) (lf 1004411579561197604) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 48934106587207) (lf 6789140486433576091660) (lf 48934106587207) (lf 48934106587207)) (node (lf 141304224653533) (lf 134153572876356) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 85771907383428) (lf 113261777895476) (lf 85771907383428) (lf 85771907383428)) (node (lf 102816351084699) (lf 1004423675531460664) (lf 102816351084699) (lf 102816351084699)) (node (lf 1827023) (lf 9932767252) (lf 1827023) (lf 1827023)) (node (lf 3375385) (lf 115455700910160) (lf 3375385) (lf 3375385))) (node (node (lf 778273) (lf 981897974504915022) (lf 778273) (lf 778273)) (node (lf 8486466154191170060422) (lf 122610042732624) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1941613) (lf 891802891542118436) (lf 1941613) (lf 1941613)) (lf 3293521))) (node (node (node (lf 882795696851353733) (lf 112159849906192) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 1941675) (lf 945832893937762316) (lf 1941675) (lf 1941675)) (node (lf 8781650092016033906830) (lf 13153894408) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7986667575) (lf 8707809056576439468082) (lf 7986667575) (lf 7986667575))) (node (node (lf 9731956875) (lf 1135017065582231576) (lf 9731956875) (lf 9731956875)) (node (lf 134702591025331) (lf 1062972118612672548) (lf 134702591025331) (lf 134702591025331)) (node (lf 48934106603545) (lf 828739304229896204) (lf 48934106603545) (lf 48934106603545)) (node (lf 2105567) (lf 15838576720) (lf 2105567) (lf 2105567))) (node (node (lf 18143619751945) (lf 119858981978166) (lf 18143619751945) (lf 18143619751945)) (node (lf 1441187619047669792) (lf 14967079004) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 1925283) (lf 7969939277134040809492) (lf 1925283) (lf 1925283)) (node (lf 3309861) (lf 9003002018643323879512) (lf 3309861) (lf 3309861))) (node (node (lf 1826971) (lf 1135039055815114836) (lf 1826971) (lf 1826971)) (node (lf 57730333745221) (lf 120953259155548) (lf 57730333745221) (lf 57730333745221)) (node (lf 16175177957) (lf 9003001990056021557284) (lf 16175177957) (lf 16175177957)) (lf 3244381))) (node (node (node (lf 40133852274697) (lf 918844284810625040) (lf 40133852274697) (lf 40133852274697)) (node (lf 16040452267) (lf 1004400583371014164) (lf 16040452267) (lf 16040452267)) (node (lf 102158438002440724053245970) (lf 107759119400968) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 17248755897) (lf 882806689014251576) (lf 17248755897) (lf 17248755897))) (node (node (lf 10035389081661512712200) (lf 864776895999770652) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 93696104730989123407855638) (lf 882798991828877354) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138003542139035) (lf 1098955282677825548) (lf 138003542139035) (lf 138003542139035)) (node (lf 17249050865) (lf 7969885260326791331908) (lf 17249050865) (lf 17249050865))) (node (node (lf 10537361547) (lf 119859653066816) (lf 10537361547) (lf 10537361547)) (node (lf 1613893) (lf 1004418178778546244) (lf 1613893) (lf 1613893)) (node (lf 15906676933) (lf 7969741127546529169444) (lf 15906676933) (lf 15906676933)) (lf 3522871)) (node (node (lf 105563922071696) (lf 105014366601224) (lf 105563922071696) (lf 105563922071696)) (node (lf 12175328519692063694914) (lf 1098955282677071880) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16175194343) (lf 120957419880486) (lf 16175194343) (lf 16175194343)) (lf 3309933)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3383707) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 819750800901554310) (lf 14965932040) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 121509793849541) (lf 90166933094408) (lf 121509793849541) (lf 121509793849541)) (node (lf 7986896947) (lf 107763548586026) (lf 7986896947) (lf 7986896947))) (node (node (lf 15944059559947) (lf 138548129792016) (lf 15944059559947) (lf 15944059559947)) (node (lf 102816619602099) (lf 1004393987374891044) (lf 102816619602099) (lf 102816619602099)) (node (lf 51133264076869) (lf 118754235842568) (lf 51133264076869) (lf 51133264076869)) (node (lf 9298289549712696230074) (lf 8707836081472738623544) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 29139004497941) (lf 131953073193006) (lf 29139004497941) (lf 29139004497941)) (node (lf 4362543157) (lf 105015306682418) (lf 4362543157) (lf 4362543157)) (node (lf 139103053652125) (lf 9002776801278559600660) (lf 139103053652125) (lf 139103053652125)) (node (lf 3293453) (lf 1062957271447568452) (lf 3293453) (lf 3293453))) (node (node (lf 88521223348365) (lf 119860458373204) (lf 88521223348365) (lf 88521223348365)) (node (lf 98531217821732469624815622) (lf 945866978798223434) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315742795) (lf 115459727441956) (lf 7315742795) (lf 7315742795)) (lf 3227975))) (node (node (node (lf 1409392645) (lf 1335380) (lf 1409392645) (lf 1409392645)) (node (lf 1333122668064718856) (lf 738667311078342668) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 1695823) (lf 97861903990792) (lf 1695823) (lf 1695823)) (node (lf 13724936101522781798484) (lf 107764085456946) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 112710479126669) (lf 864791188308672536) (lf 112710479126669) (lf 112710479126669)) (node (lf 64325255864371) (lf 105014366961700) (lf 64325255864371) (lf 64325255864371)) (node (lf 119311441748119) (lf 9002749775282748817420) (lf 119311441748119) (lf 119311441748119)) (node (lf 1153060609606975708) (lf 13288407110) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 98966516703364) (lf 119858847760436) (lf 98966516703364) (lf 98966516703364)) (node (lf 1126004372998078634) (lf 13154115652) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 942187) (lf 129752305074196) (lf 942187) (lf 942187)) (node (lf 3375389) (lf 1098997064119550032) (lf 3375389) (lf 3375389))) (node (node (lf 188431) (lf 8855401038958056620110) (lf 188431) (lf 188431)) (node (lf 48933166964805) (lf 1004421478253002834) (lf 48933166964805) (lf 48933166964805)) (node (lf 13429788193594314408036) (lf 9002920925262728740900) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3227987))) (node (node (node (lf 4764803079) (lf 7379400270195359711248) (lf 4764803079) (lf 4764803079)) (node (lf 1351821) (lf 990868890211549196) (lf 1351821) (lf 1351821)) (node (lf 62127843385361) (lf 14093533192) (lf 62127843385361) (lf 62127843385361)) (node (lf 2023607) (lf 111063023042616) (lf 2023607) (lf 2023607))) (node (node (lf 11745222795) (lf 688152) (lf 11745222795) (lf 11745222795)) (node (lf 101716973625493) (lf 12819152934) (lf 101716973625493) (lf 101716973625493)) (node (lf 12691760790363645214744) (lf 111060070252556) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 2056415) (lf 134154512400466) (lf 2056415) (lf 2056415))) (node (node (lf 84626873552489231146975240) (lf 13691732026) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 12953526433) (lf 1826920) (lf 12953526433) (lf 12953526433)) (node (lf 1876069) (lf 9002956945263654748180) (lf 1876069) (lf 1876069)) (lf 3260715)) (node (node (lf 1564815) (lf 131956025983066) (lf 1564815) (lf 1564815)) (node (lf 48933703852041) (lf 129755190755432) (lf 48933703852041) (lf 48933703852041)) (node (lf 16980484325) (lf 7231889380094826070054) (lf 16980484325) (lf 16980484325)) (lf 3514795))) (node (node (node (lf 1138699) (lf 927853683088670736) (lf 1138699) (lf 1138699)) (node (lf 8781505959233624260750) (lf 882786897200971796) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 120410953375891) (lf 972886377069330440) (lf 120410953375891) (lf 120410953375891)) (node (lf 135256306548920) (lf 909828285167910968) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 1204243) (lf 8855337961075482624028) (lf 1204243) (lf 1204243)) (node (lf 135802102669491) (lf 972870984376451114) (lf 135802102669491) (lf 135802102669491)) (node (lf 9224371956933029675210) (lf 7231862348601457147924) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 17248952513) (lf 945863679390908484) (lf 17248952513) (lf 17248952513))) (node (node (lf 14698111123) (lf 981896882375311432) (lf 14698111123) (lf 14698111123)) (node (lf 97926681115941660810297348) (lf 1004423676336767044) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15369543845) (lf 7969759141945038684196) (lf 15369543845) (lf 15369543845)) (lf 3350935)) (node (node (lf 417827) (lf 122606955347976) (lf 417827) (lf 417827)) (node (lf 99740291233317385788735498) (lf 9932275720) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040943791) (lf 7453367402570055188518) (lf 16040943791) (lf 16040943791)) (lf 3482023)))) (node (node (node (node (lf 1335429) (lf 10939924496) (lf 1335429) (lf 1335429)) (node (lf 8486322024707295297670) (lf 122610042732552) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 121509793849485) (lf 91264834125832) (lf 121509793849485) (lf 121509793849485)) (node (lf 16443662547) (lf 11409358890) (lf 16443662547) (lf 16443662547))) (node (node (lf 1206973497100812292) (lf 112160655245336) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 133603213615283) (lf 1004403882979688484) (lf 133603213615283) (lf 133603213615283)) (node (lf 48933972254741) (lf 1099008059235991560) (lf 48933972254741) (lf 48933972254741)) (node (lf 14020102025499227619436) (lf 1098979471933636664) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 83417800140907063963435012) (lf 864790090139303988) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 106115288719541) (lf 12819300408) (lf 106115288719541) (lf 106115288719541)) (node (lf 1135028616763637916) (lf 828743700665794580) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 3490065) (lf 972886378143219782) (lf 3490065) (lf 3490065))) (node (node (lf 720662262378037388) (lf 14362968150) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 127008023060679) (lf 990902975072010314) (lf 127008023060679) (lf 127008023060679)) (node (lf 16846266603) (lf 129753378816036) (lf 16846266603) (lf 16846266603)) (lf 3244363))) (node (node (node (lf 4630683653) (lf 14362894422) (lf 4630683653) (lf 4630683653)) (node (lf 12550791339) (lf 1004403881369075724) (lf 12550791339) (lf 12550791339)) (node (lf 100949364644900102929432590) (lf 12348489736) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16980549875) (lf 118759201898546) (lf 16980549875) (lf 16980549875))) (node (node (lf 13758472325) (lf 12482723864) (lf 13758472325) (lf 13758472325)) (node (lf 31339638464533) (lf 972867685841567780) (lf 31339638464533) (lf 31339638464533)) (node (lf 118211661586583) (lf 93467883945996) (lf 118211661586583) (lf 118211661586583)) (node (lf 1056863) (lf 118760812511306) (lf 1056863) (lf 1056863))) (node (node (lf 5838921751) (lf 7379562420672666271798) (lf 5838921751) (lf 5838921751)) (node (lf 532543) (lf 13556768842) (lf 532543) (lf 532543)) (node (lf 1990885) (lf 8117450179329202356244) (lf 1990885) (lf 1990885)) (node (lf 3359007) (lf 134148204068944) (lf 3359007) (lf 3359007))) (node (node (lf 1319067) (lf 138552290541646) (lf 1319067) (lf 1319067)) (node (lf 57729796874311) (lf 1062964968028889170) (lf 57729796874311) (lf 57729796874311)) (node (lf 1639378441600868452) (lf 90166933454884) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3408215))) (node (node (node (lf 11208417415) (lf 7379508356586416799760) (lf 11208417415) (lf 11208417415)) (node (lf 129753781928076) (lf 1062926485121916940) (lf 129753781928076) (lf 129753781928076)) (node (lf 1513271052884049936) (lf 15838576648) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 16577781943) (lf 12348883000) (lf 16577781943) (lf 16577781943))) (node (node (lf 13892968591) (lf 14630469656) (lf 13892968591) (lf 13892968591)) (node (lf 828761849185206420) (lf 1004418176765280294) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 51133398278219) (lf 9396092940) (lf 51133398278219) (lf 51133398278219)) (node (lf 2023615) (lf 134154915053656) (lf 2023615) (lf 2023615))) (node (node (lf 84628054252200188107210760) (lf 918844288031850560) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 565315) (lf 16375513183) (lf 565315) (lf 565315)) (node (lf 7047258149) (lf 990873288862040084) (lf 7047258149) (lf 7047258149)) (lf 3440943)) (node (node (lf 2214830097) (lf 105015709261880) (lf 2214830097) (lf 2214830097)) (node (lf 118760746303684) (lf 738667307118723080) (lf 118760746303684) (lf 118760746303684)) (node (lf 1957999) (lf 101166210285606) (lf 1957999) (lf 1957999)) (lf 3309923))) (node (node (node (lf 5033271307) (lf 927820693713305616) (lf 5033271307) (lf 5033271307)) (node (lf 1581201) (lf 909808494965243924) (lf 1581201) (lf 1581201)) (node (lf 1089990970752647314) (lf 945866977925742600) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 8389615707) (lf 909828286778523704) (lf 8389615707) (lf 8389615707))) (node (node (lf 10134659219) (lf 1080949679992766492) (lf 10134659219) (lf 10134659219)) (node (lf 7010591510958326464662) (lf 1062942977796333610) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956382669815962) (lf 7748371182666264117268) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3219847) (lf 1098986069003206724) (lf 3219847) (lf 3219847))) (node (node (lf 8043618171440365453450) (lf 963880277192114248) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 125907571875973) (lf 1099000917779185732) (lf 125907571875973) (lf 125907571875973)) (node (lf 7047274535) (lf 801730900605157412) (lf 7047274535) (lf 7047274535)) (lf 3473729)) (node (node (lf 1466531) (lf 122607894986760) (lf 1466531) (lf 1466531)) (node (lf 129207314784459) (lf 990873288056143880) (lf 129207314784459) (lf 129207314784459)) (node (lf 8855513644349823500462) (lf 91266445082662) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3277173)))) (node (node (node (node (lf 1204363) (lf 112163609141320) (lf 1204363) (lf 1204363)) (node (lf 3825524745) (lf 6980100104) (lf 3825524745) (lf 3825524745)) (node (lf 130305886822541) (lf 1098969576328445960) (lf 130305886822541) (lf 130305886822541)) (node (lf 16846315731) (lf 7969903260431649685546) (lf 16846315731) (lf 16846315731))) (node (node (lf 86321394720907) (lf 810743593928343576) (lf 86321394720907) (lf 86321394720907)) (node (lf 6863008549520194945170) (lf 882795693293994020) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 64327672045589) (lf 7231790286609372577804) (lf 64327672045589) (lf 64327672045589)) (node (lf 139105067245789) (lf 118760409858116) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 83418980840616371656237060) (lf 109963242962996) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 105565532897460) (lf 1004411580903374904) (lf 105565532897460) (lf 105565532897460)) (node (lf 778327) (lf 9002839851673342902292) (lf 778327) (lf 778327)) (node (lf 3227925) (lf 990902974870585418) (lf 3227925) (lf 3227925))) (node (node (lf 990878240020267148) (lf 16107798640) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 127008023044231) (lf 1062960569982378058) (lf 127008023044231) (lf 127008023044231)) (node (lf 16846250187) (lf 7748515306650433257508) (lf 16846250187) (lf 16846250187)) (lf 3178833))) (node (node (node (lf 13221601413) (lf 16912769148) (lf 13221601413) (lf 13221601413)) (node (lf 129204361715851) (lf 891789698409218060) (lf 129204361715851) (lf 129204361715851)) (node (lf 1071978770998051014) (lf 972878680487821320) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16443547829) (lf 134152364916786) (lf 16443547829) (lf 16443547829))) (node (node (lf 1140973575) (lf 12885426200) (lf 1140973575) (lf 1140973575)) (node (lf 11363446580124630417428) (lf 105014367158308) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 9076798002144061472918) (lf 101164465455116) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 115457138689183988937637950) (lf 14093533264) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14429642887) (lf 13691699254) (lf 14429642887) (lf 14429642887)) (node (lf 1581247) (lf 14093639762) (lf 1581247) (lf 1581247)) (node (lf 1892547) (lf 945837291111841812) (lf 1892547) (lf 1892547)) (node (lf 3178789) (lf 990907373722501202) (lf 3178789) (lf 3178789))) (node (node (lf 1826977) (lf 1135024762163740756) (lf 1826977) (lf 1826977)) (node (lf 57729259986953) (lf 1004423677678944344) (lf 57729259986953) (lf 57729259986953)) (node (lf 16980484331) (lf 8707809048879858073636) (lf 16980484331) (lf 16980484331)) (lf 3391835))) (node (node (node (lf 13745036271623) (lf 100065222246416) (lf 13745036271623) (lf 13745036271623)) (node (lf 11142328850567594852366) (lf 1004392886789505044) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 50033618214931) (lf 107757508788232) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577667257) (lf 882806687403638840) (lf 16577667257) (lf 16577667257))) (node (node (lf 10035172900632860393480) (lf 7084360458003596869660) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1098977826827436180) (lf 1099000915765919782) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 138003542139091) (lf 9002893890470824935436) (lf 138003542139091) (lf 138003542139091)) (node (lf 8658067569) (lf 15838576744) (lf 8658067569) (lf 8658067569))) (node (node (lf 6107144219) (lf 1135019269169315904) (lf 6107144219) (lf 6107144219)) (node (lf 1614019) (lf 909834883244310596) (lf 1614019) (lf 1614019)) (node (lf 7852564549) (lf 6567788577942053109796) (lf 7852564549) (lf 7852564549)) (lf 3309875)) (node (node (lf 4362346513) (lf 122604941836296) (lf 4362346513) (lf 4362346513)) (node (lf 14497161414) (lf 882782497342062600) (lf 14497161414) (lf 14497161414)) (node (lf 7584210991) (lf 828753597881057318) (lf 7584210991) (lf 7584210991)) (lf 3178861))) (node (node (node (lf 13624254603) (lf 8855364976076177129488) (lf 13624254603) (lf 13624254603)) (node (lf 1466419) (lf 1004418175557320724) (lf 1466419) (lf 1466419)) (node (lf 64327403610195) (lf 120952453726216) (lf 64327403610195) (lf 64327403610195)) (node (lf 16980599019) (lf 101162049732664) (lf 16980599019) (lf 16980599019))) (node (node (lf 12013723795) (lf 131951865233436) (lf 12013723795) (lf 12013723795)) (node (lf 9076653868811560468630) (lf 882803389875388466) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725718605853) (lf 8707601874500905631764) (lf 68725718605853) (lf 68725718605853)) (node (lf 3318163) (lf 8707809066472044118084) (lf 3318163) (lf 3318163))) (node (node (lf 51129237020685) (lf 119860189937736) (lf 51129237020685) (lf 51129237020685)) (node (lf 8412634141899923931268) (lf 972886377539240006) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16577781959) (lf 8117396144929766834212) (lf 16577781959) (lf 16577781959)) (lf 3178821)) (node (node (lf 15369412773) (lf 107764957872136) (lf 15369412773) (lf 15369412773)) (node (lf 120410416439435) (lf 828752495148040200) (lf 120410416439435) (lf 120410416439435)) (node (lf 13577380161132323242064) (lf 1098969576328986662) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 3449251))))) (node (node (node (node (node (lf 90119) (lf 3506557) (lf 90119) (lf 90119)) (node (lf 100617059360903) (lf 122608834625544) (lf 100617059360903) (lf 100617059360903)) (node (lf 8634004080183119200394) (lf 945846087204503560) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1990771) (lf 7969822195638356869162) (lf 1990771) (lf 1990771))) (node (node (lf 13624500363) (lf 119856431841296) (lf 13624500363) (lf 13624500363)) (node (lf 63225610002451) (lf 1062930883168428052) (lf 63225610002451) (lf 63225610002451)) (node (lf 64327135158341) (lf 115455700910088) (lf 64327135158341) (lf 64327135158341)) (node (lf 16846250203) (lf 945857083797553208) (lf 16846250203) (lf 16846250203))) (node (node (lf 7748434236364146507923) (lf 13691633710) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362543159) (lf 945860937054306354) (lf 4362543159) (lf 4362543159)) (node (lf 139103053766861) (lf 9002758786880050085908) (lf 139103053766861) (lf 139103053766861)) (node (lf 3195149) (lf 9002983993249698086980) (lf 3195149) (lf 3195149))) (node (node (lf 86322065875085) (lf 981897982155374670) (lf 86322065875085) (lf 86322065875085)) (node (lf 98531217821735768226848834) (lf 1062958370959122502) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7584161865) (lf 108862657576996) (lf 7584161865) (lf 7584161865)) (lf 3342661))) (node (node (node (lf 1409359877) (lf 13825761358) (lf 1409359877) (lf 1409359877)) (node (lf 7046733833) (lf 666609717040283660) (lf 7046733833) (lf 7046733833)) (node (lf 1062970472097464460) (lf 93465468026888) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 68727329300565) (lf 1098971775352045610) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 9731940485) (lf 112162266054680) (lf 9731940485) (lf 9731940485)) (node (lf 1482805) (lf 909832139095752740) (lf 1482805) (lf 1482805)) (node (lf 47834326425623) (lf 90169349013516) (lf 47834326425623) (lf 47834326425623)) (node (lf 139104664527069) (lf 111063962566726) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 98966516703378) (lf 12080283700) (lf 98966516703378) (lf 98966516703378)) (node (lf 138001260109995) (lf 105015709335608) (lf 138001260109995) (lf 138001260109995)) (node (lf 876645) (lf 118757188632596) (lf 876645) (lf 876645)) (node (lf 3408153) (lf 1098993765584617552) (lf 3408153) (lf 3408153))) (node (node (lf 221207) (lf 13825114190) (lf 221207) (lf 221207)) (node (lf 8486466157489704943750) (lf 122610311200848) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 68727060930667) (lf 7969885242734605287460) (lf 68727060930667) (lf 68727060930667)) (lf 3342673))) (node (node (node (lf 1105927) (lf 79170474541072) (lf 1105927) (lf 1105927)) (node (lf 11476967565) (lf 1004418175020449804) (lf 11476967565) (lf 11476967565)) (node (lf 62127843434569) (lf 13288128520) (lf 62127843434569) (lf 62127843434569)) (node (lf 2023667) (lf 1062947375842918450) (lf 2023667) (lf 2023667))) (node (node (lf 9731956871) (lf 13690896408) (lf 9731956871) (lf 9731956871)) (node (lf 99517816152213) (lf 1098983323445657636) (lf 99517816152213) (lf 99517816152213)) (node (lf 48934106505241) (lf 8707691942095406694412) (lf 48934106505241) (lf 48934106505241)) (node (lf 2105535) (lf 16375513168) (lf 2105535) (lf 2105535))) (node (node (lf 31337759285257) (lf 131953610063926) (lf 31337759285257) (lf 31337759285257)) (node (lf 1441222253865320504) (lf 852031) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 1990851) (lf 8117513229723985657876) (lf 1990851) (lf 1990851)) (node (lf 3326245) (lf 1098999263142936668) (lf 3326245) (lf 3326245))) (node (node (lf 1237135) (lf 119861129461846) (lf 1237135) (lf 1237135)) (node (lf 48933166948361) (lf 1062970465587028060) (lf 48933166948361) (lf 48933166948361)) (node (lf 139104396091597) (lf 1098968476817358884) (lf 139104396091597) (lf 139104396091597)) (lf 3277149))) (node (node (node (lf 4899086345) (lf 900799095949033488) (lf 4899086345) (lf 4899086345)) (node (lf 11745419407) (lf 828743701672427540) (lf 11745419407) (lf 11745419407)) (node (lf 102158438020455122562727954) (lf 1062957271447273480) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 140753999134936) (lf 8707746009480191049784) (lf 140753999134936) (lf 140753999134936))) (node (node (lf 9731956877) (lf 105563585773596) (lf 9731956877) (lf 9731956877)) (node (lf 93696104730989123407757334) (lf 1004410480452206634) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138003407855819) (lf 6125057704176870785044) (lf 138003407855819) (lf 138003407855819)) (node (lf 17249050817) (lf 891820485338775620) (lf 17249050817) (lf 17249050817))) (node (node (lf 12550643867) (lf 131954281152576) (lf 12550643867) (lf 12550643867)) (node (lf 11953940565910847266882) (lf 972885278027612228) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 15906676901) (lf 747687705076613156) (lf 15906676901) (lf 15906676901)) (lf 3359035)) (node (node (lf 303139) (lf 90166329114632) (lf 303139) (lf 303139)) (node (lf 12175256455500754599946) (lf 738671705165299720) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16175194319) (lf 11140923430) (lf 16175194319) (lf 16175194319)) (lf 3342701)))) (node (node (node (node (lf 1106053) (lf 3506559) (lf 1106053) (lf 1106053)) (node (lf 1035927981531652258) (lf 115455096930312) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 130305886871749) (lf 1098968476816801800) (lf 130305886871749) (lf 130305886871749)) (node (lf 7718199347) (lf 111062083518506) (lf 7718199347) (lf 7718199347))) (node (node (lf 15944059559941) (lf 783712100156669976) (lf 15944059559941) (lf 15944059559941)) (node (lf 100617462112403) (lf 860280998322323492) (lf 100617462112403) (lf 100617462112403)) (node (lf 64327672078421) (lf 120953259130888) (lf 64327672078421) (lf 64327672078421)) (node (lf 2072701) (lf 990893080071340088) (lf 2072701) (lf 2072701))) (node (node (lf 46731190542357) (lf 7084369478396991160372) (lf 46731190542357) (lf 46731190542357)) (node (lf 35737953542169) (lf 97863514972210) (lf 35737953542169) (lf 35737953542169)) (node (lf 138553297944780) (lf 97866467393556) (lf 138553297944780) (lf 138553297944780)) (node (lf 3326221) (lf 1098986069003403332) (lf 3326221) (lf 3326221))) (node (node (lf 121506840682645) (lf 1671252) (lf 121506840682645) (lf 121506840682645)) (node (lf 118211393167559) (lf 1004418179181199434) (lf 118211393167559) (lf 118211393167559)) (node (lf 7315742763) (lf 118758262374436) (lf 7315742763) (lf 7315742763)) (lf 3260743))) (node (node (node (lf 2483134469) (lf 688195) (lf 2483134469) (lf 2483134469)) (node (lf 1400875) (lf 1004392886252634124) (lf 1400875) (lf 1400875)) (node (lf 44535523139655) (lf 97863514603528) (lf 44535523139655) (lf 44535523139655)) (node (lf 13724936101522781798452) (lf 111062620389426) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 13758505101) (lf 900819985864507416) (lf 13758505101) (lf 13758505101)) (node (lf 29140480991253) (lf 122606553006116) (lf 29140480991253) (lf 29140480991253)) (node (lf 135804250415303) (lf 6789149493632830849036) (lf 135804250415303) (lf 135804250415303)) (node (lf 1153060609606910172) (lf 129755660517446) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 1237015) (lf 131953475846196) (lf 1237015) (lf 1237015)) (node (lf 1126004372998078618) (lf 14966882372) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 106994141370981130044981282) (lf 134150351650836) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3391773) (lf 120953259130960) (lf 3391773) (lf 3391773))) (node (node (lf 778263) (lf 119860592590926) (lf 778263) (lf 778263)) (node (lf 57729259987013) (lf 990907373118521426) (lf 57729259987013) (lf 57729259987013)) (node (lf 1639371844329750628) (lf 945846087204864036) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3277139))) (node (node (node (lf 4765048839) (lf 702640712344371216) (lf 4765048839) (lf 4765048839)) (node (lf 1941669) (lf 1004423672578670604) (lf 1941669) (lf 1941669)) (node (lf 1513271052884099144) (lf 14496235528) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 16577880279) (lf 12348686392) (lf 16577880279) (lf 16577880279))) (node (node (lf 13892706443) (lf 131948912214040) (lf 13892706443) (lf 13892706443)) (node (lf 134702591025317) (lf 14966636582) (lf 134702591025317) (lf 134702591025317)) (node (lf 14564384969) (lf 9395896332) (lf 14564384969) (lf 14564384969)) (node (lf 2056383) (lf 120960775323736) (lf 2056383) (lf 2056383))) (node (node (lf 84628054144109948558278664) (lf 113262180548666) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 17248559289) (lf 15838576735) (lf 17248559289) (lf 17248559289)) (node (lf 7315726437) (lf 8117540251321749930004) (lf 7315726437) (lf 7315726437)) (lf 3309867)) (node (node (lf 1826959) (lf 138553095848026) (lf 1826959) (lf 1826959)) (node (lf 57729796874249) (lf 129749620686943) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906676941) (lf 765703201487142950) (lf 15906676941) (lf 15906676941)) (lf 3162467))) (node (node (node (lf 1006739467) (lf 963882480107700240) (lf 1006739467) (lf 1006739467)) (node (lf 1581231) (lf 1004410478975811604) (lf 1581231) (lf 1581231)) (node (lf 1089990970954113218) (lf 108858631045128) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 140753998905528) (lf 7748542339243313807416) (lf 140753998905528) (lf 140753998905528))) (node (node (lf 3422724115) (lf 13691486236) (lf 3422724115) (lf 3422724115)) (node (lf 101717107859607) (lf 1004423674591936554) (lf 101717107859607) (lf 101717107859607)) (node (lf 8191345281055680184474) (lf 7305649324896429572116) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3162371) (lf 972885277557784644) (lf 3162371) (lf 3162371))) (node (node (lf 12550627467) (lf 13691846728) (lf 12550627467) (lf 12550627467)) (node (lf 11953940565910645915652) (lf 107764958167108) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1099008066820014244) (lf 9002776810074652622884) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3375425)) (node (node (lf 1351843) (lf 105015306240008) (lf 1351843) (lf 1351843)) (node (lf 120410416455883) (lf 882786895388639240) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040911055) (lf 7748515307749944885286) (lf 16040911055) (lf 16040911055)) (lf 3539313)))) (node (node (node (node (lf 1138823) (lf 1335320) (lf 1138823) (lf 1138823)) (node (lf 3825524773) (lf 120952655151112) (lf 3825524773) (lf 3825524773)) (node (lf 130305886871693) (lf 945847186716147720) (lf 130305886871693) (lf 130305886871693)) (node (lf 16443662515) (lf 134151828045866) (lf 16443662515) (lf 16443662515))) (node (node (lf 1206980094371930122) (lf 85767544340504) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 102816619585683) (lf 12819136548) (lf 102816619585683) (lf 102816619585683)) (node (lf 64327403610133) (lf 6051198665889813790732) (lf 64327403610133) (lf 64327403610133)) (node (lf 14020102025499227619420) (lf 108864805060676) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 83418980840616371656237074) (lf 105565196386356) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 12416639157) (lf 14966784056) (lf 12416639157) (lf 12416639157)) (node (lf 138553297830044) (lf 8117396136133673811988) (lf 138553297830044) (lf 138553297830044)) (node (lf 3522833) (lf 1098987168515031110) (lf 3522833) (lf 3522833))) (node (node (lf 8117288054694580748428) (lf 1080981572004216918) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 118210990497927) (lf 1004423676739420234) (lf 118210990497927) (lf 118210990497927)) (node (lf 15906726091) (lf 134151425392676) (lf 15906726091) (lf 15906726091)) (lf 3260747))) (node (node (node (lf 4630814725) (lf 14631067738) (lf 4630814725) (lf 4630814725)) (node (lf 11745452171) (lf 9396019212) (lf 11745452171) (lf 11745452171)) (node (lf 131405532717255) (lf 882806686598234120) (lf 131405532717255) (lf 131405532717255)) (node (lf 16443662517) (lf 120958225186866) (lf 16443662517) (lf 16443662517))) (node (node (lf 13758603405) (lf 900825483422728216) (lf 13758603405) (lf 13758603405)) (node (lf 64325255864357) (lf 1004421475165995044) (lf 64325255864357) (lf 64325255864357)) (node (lf 9076798002144061571270) (lf 97865930522636) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1007711) (lf 13556842570) (lf 1007711) (lf 1007711))) (node (node (lf 12282159251) (lf 918839889314185270) (lf 12282159251) (lf 12282159251)) (node (lf 516155) (lf 14966931530) (lf 516155) (lf 516155)) (node (lf 1876131) (lf 882786897804951572) (lf 1876131) (lf 1876131)) (node (lf 3473695) (lf 8117540285406610391122) (lf 3473695) (lf 3473695))) (node (node (lf 1319063) (lf 981902372551442516) (lf 1319063) (lf 1319063)) (node (lf 44535120453641) (lf 1062972121699680338) (lf 44535120453641) (lf 44535120453641)) (node (lf 139104396091627) (lf 1098968476817162276) (lf 139104396091627) (lf 139104396091627)) (lf 3178841))) (node (node (node (lf 13355901063) (lf 810727103401459728) (lf 13355901063) (lf 13355901063)) (node (lf 1433647) (lf 1099000914021089292) (lf 1433647) (lf 1433647)) (node (lf 1728595) (lf 16375513096) (lf 1728595) (lf 1728595)) (node (lf 16577650871) (lf 129754720993336) (lf 16577650871) (lf 16577650871))) (node (node (lf 7600842263877932630150) (lf 16107044888) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1098979476296319140) (lf 1004423674323501094) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 104576584825608357357961242) (lf 129751768203276) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1958111) (lf 14764802140) (lf 1958111) (lf 1958111))) (node (node (lf 84628054252200188107194376) (lf 109964048269376) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 581699) (lf 16376389748) (lf 581699) (lf 581699)) (node (lf 7852630117) (lf 9003001981259928535060) (lf 7852630117) (lf 7852630117)) (lf 3457327)) (node (node (lf 4362346525) (lf 107764958093380) (lf 4362346525) (lf 4362346525)) (node (lf 118760746303684) (lf 747674506507681800) (lf 118760746303684) (lf 118760746303684)) (node (lf 7584211051) (lf 7231952430489609371686) (lf 7584211051) (lf 7584211051)) (lf 3342691))) (node (node (node (lf 5033517067) (lf 7896134284241535614992) (lf 5033517067) (lf 5033517067)) (node (lf 1974465) (lf 1004413777510744084) (lf 1974465) (lf 1974465)) (node (lf 8929206034056095482002) (lf 111057654333448) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8389615675) (lf 945857082321141816) (lf 8389615675) (lf 8389615675))) (node (node (lf 10403094675) (lf 1134992876326518812) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651925158) (lf 1099000916034355242) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810525) (lf 7969732111551181389844) (lf 1810525) (lf 1810525)) (node (lf 3252619) (lf 7969939303522319876164) (lf 3252619) (lf 3252619))) (node (node (lf 1286173) (lf 13422461000) (lf 1286173) (lf 1286173)) (node (lf 125907840311429) (lf 909835982755938374) (lf 125907840311429) (lf 125907840311429)) (node (lf 6912794663) (lf 101166076067876) (lf 6912794663) (lf 6912794663)) (lf 3506497)) (node (node (lf 1351717) (lf 1564680) (lf 1351717) (lf 1351717)) (node (lf 120410282221707) (lf 1098959680723648520) (lf 120410282221707) (lf 120410282221707)) (node (lf 1974385) (lf 945847188192903206) (lf 1974385) (lf 1974385)) (lf 3309941)))) (node (node (node (node (lf 1335443) (lf 981894680869027912) (lf 1335443) (lf 1335443)) (node (lf 7046897703) (lf 129749620613128) (lf 7046897703) (lf 7046897703)) (node (lf 130306960629901) (lf 828755793682972680) (lf 130306960629901) (lf 130306960629901)) (node (lf 16846315699) (lf 945849385739747370) (lf 16846315699) (lf 16846315699))) (node (node (lf 9731940491) (lf 11677319192) (lf 9731940491) (lf 9731940491)) (node (lf 8929061901273753084066) (lf 1004410480049553444) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 64327135043605) (lf 7748299120674179547148) (lf 64327135043605) (lf 64327135043605)) (node (lf 139105067180253) (lf 120959433146436) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 99516339626131) (lf 8855337974269622157364) (lf 99516339626131) (lf 99516339626131)) (node (lf 1531963) (lf 1004413779926663224) (lf 1531963) (lf 1531963)) (node (lf 778319) (lf 107762072190996) (lf 778319) (lf 778319)) (node (lf 3277077) (lf 9003002010946742485066) (lf 3277077) (lf 3277077))) (node (node (lf 990879889489035404) (lf 16913105020) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 8486466157489772093634) (lf 1062972121162809418) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16846250155) (lf 8117450188125295378468) (lf 16846250155) (lf 16846250155)) (lf 3211601))) (node (node (node (lf 11074183301) (lf 702640708586242064) (lf 11074183301) (lf 11074183301)) (node (lf 8633913991695749628042) (lf 909804096918732812) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 999912930287337614) (lf 990893079265738760) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1135041812513980596) (lf 882803390479368242) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 3154255887) (lf 112163608395800) (lf 3154255887) (lf 3154255887)) (node (lf 11363716797751741530132) (lf 90166933577764) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 9076798001593970114710) (lf 7231952416195958210572) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2105595) (lf 14496235600) (lf 2105595) (lf 2105595))) (node (node (lf 14429905047) (lf 113261912113206) (lf 14429905047) (lf 14429905047)) (node (lf 1564859) (lf 14966997074) (lf 1564859) (lf 1564859)) (node (lf 1892515) (lf 972858889278717972) (lf 1892515) (lf 1892515)) (node (lf 3195173) (lf 9003002015344788996178) (lf 3195173) (lf 3195173))) (node (node (lf 1269911) (lf 14630469716) (lf 1269911) (lf 1269911)) (node (lf 48933703852101) (lf 118754235899992) (lf 48933703852101) (lf 48933703852101)) (node (lf 15906726093) (lf 9002956954059747770404) (lf 15906726093) (lf 15906726093)) (lf 3490139))) (node (node (node (lf 1677795335) (lf 918836588229115920) (lf 1677795335) (lf 1677795335)) (node (lf 11142328850567594819598) (lf 1004393986301149204) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 63227757748243) (lf 945863679390810120) (lf 63227757748243) (lf 63227757748243)) (node (lf 17248985305) (lf 7748515317645549535288) (lf 17248985305) (lf 17248985305))) (node (node (lf 10035389073414974177288) (lf 7379508363183486566428) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1098979476296204436) (lf 860285396771553322) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 121510733439131) (lf 972854491232206860) (lf 121510733439131) (lf 121510733439131)) (node (lf 8658067521) (lf 16375513192) (lf 8658067521) (lf 8658067521))) (node (node (lf 3959644171) (lf 113262583201856) (lf 3959644171) (lf 3959644171)) (node (lf 1630403) (lf 1004413780731969604) (lf 1630403) (lf 1630403)) (node (lf 7852564517) (lf 6789149506826970382372) (lf 7852564517) (lf 7852564517)) (lf 3424565)) (node (node (lf 10805813393) (lf 105013292728328) (lf 10805813393) (lf 10805813393)) (node (lf 14497161412) (lf 76971182751752) (lf 14497161412) (lf 14497161412)) (node (lf 7449927759) (lf 8707691956389057855526) (lf 7449927759) (lf 7449927759)) (lf 3195245))) (node (node (node (lf 11476787339) (lf 9664364560) (lf 11476787339) (lf 11476787339)) (node (lf 32439284441139) (lf 972858889748545556) (lf 32439284441139) (lf 32439284441139)) (node (lf 48933972369429) (lf 6979977224) (lf 48933972369429) (lf 48933972369429)) (node (lf 16980599003) (lf 1062950674377605176) (lf 16980599003) (lf 16980599003))) (node (node (lf 14161207443) (lf 138548935098396) (lf 14161207443) (lf 14161207443)) (node (lf 1515577) (lf 1004410480989077554) (lf 1515577) (lf 1515577)) (node (lf 68725718556701) (lf 9002749779680795328532) (lf 68725718556701) (lf 68725718556701)) (node (lf 3326211) (lf 9002956971651933814852) (lf 3326211) (lf 3326211))) (node (node (lf 10477894764999764770828) (lf 8855419050058031251528) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1026930679425286276) (lf 990900776048754758) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16577781927) (lf 828752498369429540) (lf 16577781927) (lf 16577781927)) (lf 3195205)) (node (node (lf 1026919682161262724) (lf 107758515421192) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 129206509461643) (lf 11006148616) (lf 129206509461643) (lf 129206509461643)) (node (lf 13577380161132323209296) (lf 97867943788586) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 3187075))))))
set_option maxRecDepth 524288 in
private def p29613 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13d629084f489e3148427844ef8a4213ba279c52109e53d8e1b08f629a8b0d7c6a2504586c641127ffc56b1ffd3e7e0f78f9e9f43148c7d0419f83ea067a7d9c3411f6541ce0208f748e531ff439450719ed60f6a108c581042141be01a836ca0db046c835cc8506d91d263fe87488ec71ff43b14f539ea60a2a834c2350655419e0b38194a0cb0834107800f0a6207fa683c63106da1e143fb411981de0462681cd031a0d418e39087f68fb315943ec4def8b6e17042a54d4580b216041d340cd81a20334010436d86aa0db2699d0590c0924d649a847d092e124c6984935926a122c2438d32926b351424f8ef6915f24d418988ae9a0b19fc28586ac926b22dc185893488e70d8c2394d039a06341424f8dee9a07122c2438d02a0c3075c0ad8182a0bf122c77c505d893e122c77d47338ef61cca82dc1610cf2116426b50598bca178c2a550578156067282acbed17b605f462850539a763c1c23f8efea0a3355c78584891e7d04661aa8035023232141b644738c4211ca827c165014606526fcc5230ca60e5425e4d079a0e37e42448df2a09b2a2c5dc848916e93b366978ecd09123a92239c10508e5412e1b085a10a953ea601e8fa8865f0cfc1974381881a0e02824c0430701411e07d8474a08b1484291846ea08715fc2bd86da851707b4145504186c603ec239503f8d020cba7eac6e51fa90d4e3738352a07b0d8c23948af915e0c1c45b503b817e097a198c33f066140e619f8681066140de0b3819aa06b40bc11945ed8be217b42a5436986aa0da2119c1eb00e608ca78acf151e060ef47724f1587920ec478a50338792154c1b650318b1e07ac039900d046640be7c28704a05b00fc091502b8d921afc33750298dba1a5a7bec3590b223df4811502780624082812c33f0c26185c196502383d601dc11950218ab20dba80fc5590b1e0d540f58073006208cc3a5836e8f0b1f2c3c24f9f8ada010c0ff4c9181e200cc15d848b1f463e7c08c47218f961c82642c7870e471db43914c63990a32442438c62a03b407424e848519154076642848b1921406e29c853b0d193dae2c08f6aa033044c0c146cf8d9e1b2c364820905fa071c13650178d9e1b2c105826ca02b177419d80bf04b9404e36f83488d6702dc05580a30d6601440104fff83de0b4c7ff501186aa15641b5500f849a3322806c0730fc1402e7c2873ca0133fa437186daa00f0d7c2928523074d40160a484970231400e03b82308eb71ffc3ad500183de0b347ffc03f03fd3ff606580ea9ff7152c31a85d288ef041423b42e586720b927fcc02b06d53fde1af805301aa0e9a108c1f100b209a41084ff585d23daa7f9c07d08093fc60b4816508093fbe2918f710042058c0e84fed8ede1d4640687509fd706ec0e680ea8e5f20143974fe98cfa19ec2a54fe783e208427f2c07d080d3dae0f88f6a9fc70cf41a94fe18cfe142c3574fdf8bba080c12f44418a4a03542204fdd80fa10227edc50b0d613f6619c82030bba097c0d682e69faf19e40b083209fab178c36d4fd380820df20cfc621020a0a820cec19d036a067a7e0c52f1f8216ca7e8c2b3093e03bc08d493786260c2c49b4fcf8e7e1c0640087008a2b05dc269868f0a2919c634086da8cdb19c4360866c9f9b1b943544fcb9f5e1d027e4c6910bf216c27e3c6910b651f8601280db01291bde3c085f90dee1f842d74fc58bf215cc2d78fc38a5e3f063ee87ff0f9d3efe348849d0c6507e60f3802f03f13ef62fc8fbb8b1a16ba7dcc58f0b5d3ede1b585b31f6b1e047d7c7fb0fc11d2e7d7874a9f67195c09f82f89f63079c0fc47918f223ebe3ff877c9f5b157401a849f06dd3eae2a385351f53106c1c04fa78c3e1a2c1514fa5891603c408d4fa38abe0aec0fc4fa18cae04fc25d4f9f8e861c7e3f4871e9f3b1e443ff87049f3700f41be4f9582fa026a096c67f09e1049e0968013024d16d61b08f948b6316d429385b09f333e440914f978b1a16ca7cac5a1010e101a7c9cd2f059e344a7c7c6890659001600280031f1d3e4607b80f503a13d4e3ad87ff0fe111062f98440888b14942f9844486f70d741bd46b3830e063405181d101ea3d4a358c6b10d7e1aca7a9c1f1017200840c3818d1ea53d9e0fa82cb1ecd3e3e305828a9f1b14942204f779eee1d2a7c5c7ff0f211e261ae83808de31bc43c44f8981f204a27c3c35d0ada0e027bac35d1ee93e163ff874a9f071e2c3c947af800a00042c782308df31be43d74f818ae60e2a3ecc41907011bd637a87d88f171bd43c54f7f8f2a1fec3d6437f86ba0dfa7bec3e90dfa1d3a7bdc5b31ef31e447bbc7ff0fb93dd62b483809ee7093466a479981f204aa37ec6fd0f313dc609c813d00413dbe09d813700413db633f816909e13dae02c821286970cd41a54f6980fe098c11f4e83858603e41504e5f9d0611e42468e5e9d0739842408e829ecf03e430b82a09ecb06dc0df819a9ec705940b484089ebb06e40e0819a98db0ebc1e483c518d93d6e7ae8f5a9ec3393c71882a91b153d7e65b8ca7056233627aecf5d1b2e0aa471e4f5d855a0adc6b84f5b9aee38ac1588e589eb339542fc8e569eaf111c4c44f5580a23d4e02a81d09e9b00f47a64f51807204aa7a7c47b091a351a5e9cf4f17a600940148c9697a73d3c5f3802f17a53d3e013802d00662f527a6c4110701) (ReplayFast.packedGroup 6 0x4a23b4c7690ee109767f6825c89b319e426c511f82ce40fa88ec15d09f6406288bd11702da0a7288dc24b0661445e0cf9117053d0afe31582bea23304340e98182a1ff43fc0c14fa785463e9c31084f0a22f187c2785115840209f417e5113816e0652172c13505c91d9607c829c8d7b04fc25e42e58a3a0cdc322827f05ca1d9435e511182ce0662887c64505c944361fb817109e5442e1f79106a21318ac0898d568e4f1c9c0bf47d5826a19143ea51078d7e1b0c882c4f3220707047c651018e66061287fc7310ed543f639986968dfb07042794433886a10cc2b986fd07d543ee04a90f98e1e1e1a3a7c6fb0e9d43de7ae80eaa1eb00f43ec50c1867e4302879ced51a4e127c74e50f198a2379410c8d90a1df1ca43b98348a1db172430250838cfe420a875cf6b07b943a67c88128a1b708e486d50e7871e0f52872cc7f180a086c60a50e383b2018c07150e1869606143988776a1bf428c1b650dd807e07fa86dc297004142ce0ad90b2a1b3058c0b28020a1af185482047178b0e019c38b50d582ce40e2869c6c10d921aba868c5b3219f1c3c3f350cd816e17440ce903703361abc3588165219719f47ff90c9847e0952863c6810d5d431632786daa187178421950c18d0a0cbc30dc61b0db542fe2f0825ca17b078481b46fd8dfa1ce285dc031013142e62cf823e8d131a2419850b78da209b285ac22f202942ce33b8322a16315a41bf50af869642b634c90ab8fd21dc2854c1692105429e37a87dea14b00f41bd50a38e8e1e1a388c7510e2105563958154a1433dbc17d509f8d1613d284ec5c50a95029e053809f0041426e28b84f2a0ef176c83b5099817e038284bc039017103861a5907901c11cce3998808a12b058433c832289b3058426c50938bd21812848c56506f1423e83c834aa11b1b7c1a5414f8e4e053a845c16909e542262c083a4a10f0704075508582ba13f433a84d8a1070fbc279508187de110283fc10f030541f60eb907b8dc20d2a83cc7150eed41de0608432a0d31fac2ff47ef8ef21fba82dc6ef0ef91c9e39787268e571cac3bb50538bc2097a38bc0e30e2e17fa81dc6f90f0540ce3c28738a04310ac21283ef0a25404e0998150a00b1bec39c47d583661f5238bc7170fdd400e2f384429ff715746834ff98bce18127eac38f09793f4606080e29f8f1d9c1904fbf820a1884151412b801e00640954fb78d2e155c34c46b380721aca7d1c5631ff53e561aa8fb69f0324d48294f7d804e4012648c02d1f2920462ab8fbe901f155c7e3480d867e41a2405c51b20b520160159032900719f47ea480180ee3df21c0c36107011ffe19d903a8ffb0cd480947fb83ce32423fac35520411fb61aa8ff88f9b164480147cb86ae3e023dfc0331f451dee01a8fd084bb0cec12e423183d608c21f6c35907d90e1e1ab8386871b0d5c1c642e786720b9a12fc33b04bd096619d825887d30d641f442e386720b8a12dc33b04b50d2619a8348868f0cd41a34345866a0d121b5c35506d50d9e1aa836686df0d541b7446586b611921c4c35707110e2e1ab838a88c30d6c230446986b611a2231c35b08c5136628d84d88867147c21947358ef61cd23bcc77b0ef11d963bd87648e2f1dec38b41b38f9a06ca398c7cd0e611e6e3e6879a8edb1f343df47158f9a1c52395c7cd0e5500363b6800c8e8f1db43a3470f8eda1c3a37dc7cb0df51e963e587a48e1b1f2c38647b18f961ec23f5c7ed0fd51d5e3f687568ebf1ff43af47e9900a200a3dec8050f791ece40287b28ed320143b447d3901a1f4a37fc80d0dfd1d9e40687668ec320343b047d78fd21fd23e3c7e90f8d1eee3f487ba8f8b1fec3e247a18ff61e823cac7fb0f291c263fd87088f3f20043cf47cf8ffe1f3a377c7ff0ddd1ea63ff87a88d7b204435e47d5901e1af23e9c80b0d7914be3e9852e8fa31f4429747cf8f9e14ba39dc7d70a5d1ce63ea852e83671ce40d947378e6e06ca39ac73b03651bfe39a81b2801b1bfc00646fb8df60032379c6f300191bbe377800ca09701043c44321866e0c82191c3370645135e28d84d68953147425444358a3e10d21f3c35907cd0fae1ac83ea87cb0d641f2446786b6119a7a7c4951e9d1f661ae87d8825b14840964353867a0d4a7d4c35d1f5141261ae9048a08f07cc825503f867e40fa811c363208d3fd62c08ff4a02f164481140d181a2405a7f8c3611fe13fce1b08ff288ef188423b4fdd86c23f727d6c3551f5941d62ad81f89f4f07d47d34fd7866e3f5a7f2c3611fc93eae01e8faa9fa70d747e94f9b86ba3e6a7c7c33f1f1d3db62858f6c84db0d0c13641ff83de07fa7a6c3611e990df61ae837c89db1484276437986ba0de2205c361081510161b0840488070d842014e8383ea3a0a21fc525087d10f6292843c8887149422142f786820bda17dc34105f50bf61a082fc88df0d8c2374333867e0cca196c33f06590cae19f832a842707c4109420f83e2083a10ac1f104293da60f98f68853b07d414e42a183ea0a82238c36308e108360f8820c874b0d7c1d244bf8a4612fa25ec523097912ee29184ba85eb0d0417a42f986820be2152c1f505490a7e0fa829e854707d4151423f83e608fa1d3c35f074d0e8e1af83a2873f0d7c1cf43a186be0e82203c361080d10261b0840888eb0d8c23a44b78a4612da25cc5230971)) (q (ReplayFast.packedGroup 6 0x115c27b84ed09aa26325ccc64b096d2e0e0f387be958f14e47f347b18b4210221c6c6e90c090dde01e80430082008c008800f0ad215941bb83750f620e342458c57001e0044011838d09163b7c563848b17992b1e007801100460e34242847f09163b7c5cc8dc91b8a370c5638ac90a6615342988c971b5a102427082290442360c5c18d68992f325c38787e71f7a36da64bc0750fc236da5ccc00f0022008c1c6848b044e3b7a048c05d01212c5606d809a800f001c0484a5980ea02521c6cd2b17da15342988b15071a29641138cfe94b314cc298847d0906089c6788cf719f210242708a5d14b208a41108ce919ce2e0e1098fe704d20bc433286da96a7143c0b48516903705a427a445b8c9613421c6c38d044e33f21c6c227071a3e2c3ee8fbd19e50e362c6807506b6298c1f5842d08b2116c1d18cef0ae60ef4026838d10361bca58ac227192d1ec65a987b117da2e0c1138cf294c701d483247b18a9a003c5cc87b1162a2ffa3d8cfcb044e1824078854d0a622e0c6b982b314c61ec47c18da49ae72e0c6b950e18ae60ef4026838aa0cb16341f44a638fee298a3e5c573077a1f2a7e5c227044208a45c18fcb1ac20ba46bc4fcb8a62084c6b04da588ca128c1d28da49f070ef44b54f7b85d2084a683c6810d552f361138cac9733315c5c182271b6d2e0e1e7896a96df0ba41504b539a563b7c2a68d93162b18240f382bb22aa1efa3fdc1490ff52c4632b912a961b01d42c68f7b07d12c1e017802917b92c0e26d90229603158401b8fb095f3075c8704af181e6183c2334adf8d4e2b362b1863e9583163c2d94abd8fae1f8a556c41522ed2a9e38f878306dd2a8625583a4953709443554a978026007405c4a8fa0761192531c6090c6128ae20b917e9447163c40749ef89aa0faa4f2cfcb0b5d1f2e02686c7885e0e2a143d1a10f960a1c3638a230f97093454b46c7945600944f2428793de0a1c5669183067e0d041a1820d041e011c00b8539047e298c55e8aa113ca2a3c54d83bd158228ac03986c7081e2ab4553842f0b221f2a363c33f06862b341a0820f0a72083400b823f13de298c5478287008e2af48c18aa1153627941de86c71583104420e8aad154e2b042c6842f00ee1f2e3e58a699f060fa2511c24f0d8f1b643638a2294c71b64363824d049e288e3028a0386860cf451149ef969227bc5018343049a0cf42fb8a239fd609ea501c343159a0d0410785712306280c4fec55306d61dfc4f9c6f50b1127be19f8343159a0d041078539041a005c11f85710aa60a1c8c18a0306d61dfc37a87870e1e2a3c4f785f70b1127be1a1833d04f6036405789331455277e30a903c88bf1a447ca4287a30a2b348d28af1050e46c48c181f106820d0c1079065233614c422f89fd13e627bc50190012366277c511803514c5117e5958343068207c48328af1050e46c48c18a030056117c5318b1523662d4a531ca63054e182c683849f14d1298e1668b1488bf00ac8c1828714060d5419f83430682083c29c820d002e08fc2b8853b0a620064023919b15e246c45808af915be40048d981eb14c62c4424f836d0efa1bc41c5838d085a128c2038b030b2201dc3e786ef08be2c1a578c287045227da3a5c74b06d50a1e143824f17990a1e8d88b6f04822bc48c18b8314360ec4026802b06820d0c106820f2336005c29c8571161a0a1c5cc8407085a0e2c3788288a36707c41a08343059e41928d8cb490aa62caa8d7c5390ba546b61e487eca35703cc37751a989b611ba8d3c00f0251046624f8118a34b468454b51a3801e006409451a19692089c4fb519b867e0d041a1919b0419467e3a2919d8f0a0daa8cdc019054a14ec1075199853e0a7429d80190429280e1d783c9140524ce039809485131df41b542878b1e0d540f6833f068201dc1b5877d0f9e1bbc14482871265465e2d08087047d4616566834106864614298820ea32b163c3e75193801e0df28c8c59107d1463e0098788a31b003c3c45185a30a2b328c5c0ef056646268b990631ef945ce2a882b322e514ae1c6852b08c91e3e23286f90f1d461e28f80c303651bce3c586f2a2e7182c8b94b07a07a2c1a8c2c34106861e24007820ca3070d041a191818b02016410a517f8b2e3f728bec017017145ee39e87450e823e2c3868faf07d2025422585ae870f15cc1c351798bf216ba8bbc4db1fb945d603a87e0a2e7125c31851718ad23ea28b7c41d0f1145b60828621054945ae2cb85d2a2d300f43c451678fae18c22d6cfaf0b59459620e837ca2c71d143868094a2c301cc04c42338b1e08ca8afc7090e813d460c98f50a2bb0ef42b9915b809a0e328acc4ab2081455e07d8128a2ab18c43eb8742a2a7004c0ff51518c1618c28a7c6310ff21d1c7d8514d8c2a408a8a5c33d0639452619b86770fa5444e0dc81c12225038637081dd01c1451e4c08973089621a230dc61f0c35451633b8698a287345474082bb1af145062b48f9aa27f06fc27a50c38186430a89ec08100f2109289dc0ad03be066a89cc1730d1613c289bc0c5018e008283cd079069144d60ad91338cee0c82898c5d10d5d44be322813505cd44b627e84fb138544ae09f84be81ff040c07f81d0a253076c36f830f0691449e19f816703a144960b3833087eb05a41fa84f2a24717cc06a8442a21f04d488751218082) (ReplayFast.packedGroup 6 0x46fa442cb5122ce022c5a686d7039e1b1429181bd0a421814075917723c22e3c5c585f901b62206440888908b222128f0cb3b00ea153c7de90cf0fc145de2a785231416284450680750b1a17e47de87dd1f160fac4e0845913912e06120833087c7154c8ef43858d8a1b4c3344249870a21b48e48b4d07c62ba4124855317012ba60188b8084930e1443683e323c21e1c5a6824f0e1e09248e49167048a45da124c5210d4e144c0bb809922c201d45748249155547861f191c9169a477c5c0c24f153d0f8e8e49167169a14842aa802f07c61a9c289817717021e1c59791df86d6475e1e483c114192e06017870f013201d459b43e3969a2e040178b4d0aaa475c8f091df0f0e1d1c1f181f8a3c32d342aa81e723ae47245af8b6513362bfc1ac860f056207e439e87cf0b22091457351d7a3922d3436681c5237603e45c4824f048a0cc48bb81e70aaa00bc8eb873d0e8a1e148ef8b5f16ea2d944cd8ae706b218242c887cea3bf1b1429186d306d6199c1d484d0a3af07e4112821b054e0a7458b82e9159d45de2918525153e2b245598aab15220d542a980310c12121c1b781eb0b221df43e785750ae62a365468d4515492e2630b82cb15bd21b61c28b4d14ee01d45c4886d14de154c01883af06d61df47c58a79085e298c1f48a890b220914530512b837a0714290912a90db2d342b88a79085e0ed443684191512153c2fc8a6313e61e4a436ca7913c6022c0e781bd0a4a036c075886c94bf351452f821b049e2972803c3c913c52e265a685250a462e221c2c38514d52e265398d4514be08844f145718a4614942ba857314be351453943858ae2022c0e781bd0a4a0e14803916723ae45dc8f183d301d6477c2b88385200e475c8bb91e323c2120c5c451e38a4613425c4cba90116073c0de83d3171203ac5128877885e036c43b51e18ae20e148f391d7a2ce2e3c5d084831716022c0e781bd23c1401e80391d5a2ce2cfa803c385165e12040459006979b2b245c0c22714492dee11389fa9337148c29285750ae62b446a28b5a932f2a7c4c2c227140121d6291852515ba35145c4445d81f20a8a1f1c2b115f50e162b88385004a28621c2cbcb22ce2ec43048b4d0aa22e5c03a8875132e2e048e38b6d090e148c2908525131626344c2836f08ba0f8c1c2877c932f459c5d88b4d0dae1b14291852117922e9c30285f91336265c22c899090eb2f2c5a6808b084e459c5d88b970116073c0de8525179a2db4020856506fe2e9c5bd8bbd07a603ac43a4b7b88fa2dea5e6c08b06ca108a5c0c1e703d62aec1248aee942b148c29285750ae62b5c6a28b808ae32d345358a15179a2d121c2cf8b06b20fa437787cf008e0e142b84bcda3aa01d48aa86cd23ae478c2a98031179a263c5d183c106d61e1c38780990a4213ec4cc4bcd89022f328f1d1550a422d9426a8998a3af022c21151d5a2aa022c5c78b9716be1204803c423131d28568aa8b4d200e479450a8bbd17622dec5d3808b039e148c0de852101d6286406d91e3110d2dee5d385230a4a2dec8ea8b8096f7148c2928d4515ae088450c4a15a2aa022c5a681cf037a28545d18b7b01d6475c5084b7b9746022c291852523d210bc5bd8d4515aa088450851e9837a07142908525135e13ec0cd88f0942b13548f38479174a47a406d8a14a3d3022c0e781bd01d6148444351e789aa14844df51e58116073c0de8b8f17262e5c5c5847923c303ac8eb8a0aa00f022c839842722aa073c0de80eb23c22e3c5cb8b8b1416401c06d887f0a46478e22c8882a3c3022c0e781bd01d615a4020837f07a6455429291e117622e9c43aca1910ea2e028f0c08b039e06f4075856900820dfc1e991550a4a401c26a91df974628445bd80db085e21ea803c08b037a41cc0e291df0336401a8efc521137e148427f85d1139d401e29088fa83f315540fc4af189aa2bc22b8c571200e2e028eec61701f20b2c15147f5a2c243e43fa51d9894a10bc8ec51dba2e206f40e2852120e644aa8ecc5230a4a26aa43ac0db085e21dc43a51d781b621fa8eac4a5085e268a8cfd19f1f6115de20a8ff2809f013c2bb838aa0c718248318fa4a2df00f42b2916e90f300f43ec91ce90ef148c290852510ee116443c51d381f200fc09451d18d8a1b4c17f8668a39f1b34362852108361aac28751cd8a421a9c20f850ea397107483951c98832471e2b2904aa38b148429291c3810e168420551c18c2e0a8a8dec40d237946fe3478512a37b14842928405080600442998788a377148c2909088a3731b34362863b0d59418e8318632a36f1b3436286aea36b226446a84fd11b146ce30b863ea17f030c85f51b18b96181212ec0c30bc20972381c7090e0546868348348a30b1b841a35069a0d21dd28bfd0ab0d2d45ee22589aaa2ef1b143698666a10f0ba418e4a53a10e294a8b3c5230a4242ba816c0f92059455630a9044a257065428850af81f611c2843c9dd044e421a844c36308ed421e1278a2ea0cb14842928fcb8b2e100a7c1c68b02e60cc26e4c6df0cea42ba6e1c2b31fad36b602c908897f71ba433746718dca19c25f4c1b5210d27be03a89ee97cf2fa415882b317cd2fa65f482bb17f5369629684669ae701d42c6917a99fb046c38f870a99ef122c30491668fc71f8c2d84cf18dd2199c677c6d10c09325e7e19178979b))) (q (q (ReplayFast.packedGroup 6 0x14945198a191f5246f443b915508e2004c3ec8a1501d629cc1138a2f15562b1453c8aae94e704245e989e913ba282c5128a21141a079c2aa8d730f7d21de8de86d70d8a21dc50889dd091628948ed84190c0a45dc5104877a37a073c0de8227145e2aac55980eb10ee2aba50cca73143212145598227142129f653e8bcb09162ec253ec49d090a2ee2539d155143212745e64a199576089c50c4a339466455408481bd038a28a47cf863b14e6066453e8b250452286253ec521090a46d45088147164529ce0de81c50a4245c40ca8512946726945198a7d09162a245d88ad7208a29cc1c24a898086042436686c5037a07142908fa90fb20654541c6ab0a2529f602186d7039e1b140de8525144a2f2c7d491bd0fb2295c0758ba117a218145d48a7981b610bc2fc887c94671b14369849d090a2b745dc90450a7628cc3344a77803a102a539c53b146529be16781fe94cb15b402183e294c3148c2928a8c94bf0f4c8f14a5d85d23a0a529c2e9054200647bd4a358ae615d44d24a339f3e148c2908471003228ae18b821294530b3c7cf4a158dae1b1430245ad8b5a1e02503c193024d27ae36986c50cdd278e2918525140e35144f549a59666148c2928d45159d22261618f8890db086c11389ea8fa300e4094452f88be18b40918b4d0a42459c2978ab3145e28ac8e591cd15562a7c55d855309020d9c3be87a915e22a4c22f91dd024618b451786cd038a446a297c52f0fa247345a247d18246294a297c45f024614845298a2b23aa2cdc26a87d10a4214bc1ef897c8a5f14bc22f812314a600e41538663025203e4154cb1705522bea3e8c52f08be459c091804120e6103c8e58a41148e1f441538663146a04a415480f9146514be22f8123169a14bc52991670a4228ac8e591cd16be2d945b684d510da14845158b5f0a4614945b0842f16b6351410d8ad090db148429289ae8a5f117c8b38123169a148c290852506ca294c51582250436089c8e6886d111235142978b1d16462c7c590842f090213544d24889a2ce148456a8acb15a60b4426a892c90db14845158ad70a5e2c923e8ca4b08f2479a297c2d1141a14942918d45140e0f64505842f1231117e3168123169a28a452e845f0a5e2a2237bc2e9053d14be2aa86f722de29bc01b836b0efa3e2c2908a2b14ee148c292852f0a5a092c530807714f20fa42178a5f14e51bde1d4900714de15c62b2803d22c914be2908a2b14ee0d642aa81e70ae21df43e785910496298222fcb4d0c5a29742aa8123145214842928a150dee2a2c2978a771fe6266c20a8a7914de2a0c1e0803708bd14be37b8a8b111228545a6862d14ba15540f38571024628a41ac852f1f5e1f448038a6f10f22a0c53c86910bf216aa3e8c62d14ba079c37b8b4d0aaa29e450a8571151622241ac87d10dea21b237bc12314522d3437b900713c615a453746f7942a1bda511c5210a4a01f42054a158b1a163c53b91c514c1278e1d4900714de21d601e837e8def21d42d2862d14ba048c5148b4d0dae1b1429086f714de45c4541899b14ee13543028a79138b17e44e6499b8a4214942088ff28def155401b8a790dee0daa444c5230a4218243058a7d21122992316c24d0c5922061dc83af16d118b60918a3887c70f4c1bf424983d6153c8ca41f9973e13545db4123849247140fc812320ca103c5748ae307c6093c4f443e3a0ca103c5a6862d0e1e1e1c1f18b2e8c5b24cc06d8b3a824709245a68b51024622048e28a610a9e46f45378031200e18b41b54881824609248e28a6116a22a0c4408a8b14461f943868a79201a278a440cb4d16a2048c04586d7039e1b140de915514fa181453c89e301d617e406d888090eb455453e412396a207e41248123169a4714548858f0a9e2abc8bc87e50e1a40344f446a989fa26fa091cb4d16a20924354812322ce4714444899b138a21d457549c5a38a18247ff887515ed266e8b386cd038a2d94304860f16ea2bfc19891dc9113459c2a791c511122b9c4cd8b6503d6163c1ad8c9716c122268e28ae310eb00c42a791df0c5b163c03980311111048e3548b4d0a9e47140918aef15ce0d548b38aeb0902409c3c187d710ea18243164875a38a3ffc57b462d8d2218b2091c6a9169a459c4e281231ffe2dd2091cb4d0d52459c4e288750b1e153c1aa8031024628543038fc117721204307901f16260c7c07c82c705453f062b582d3236e18fa43acb4d0aea15cc7ff8874942b00c41aa858f03d614bc3e78fc10e121df48b084ff204d048e0f5803f169a14842928a15179615ac16991b70c7e181c2a0852f08161c2400e8122938b163c0f5854f23da0d544e28a151762121c3049033204d47b62c781eb0a9e2d944cd8b6d06b61a443048fc0938b0d5424c8a231f6a409a354cfff22ce2d3436b86cd0d8a46f4354860516ae2cfc59d8b450d22120c2fc89c4a3d71e1c3878932824745840bb812283f309248e281f903ee022c12a51e9854e049a0fcc02f169a15540fc878723be47a20fcc521049214942cb840b003a01b4008802f169a1c3c3a3809903f20a9c0bb812314d547a61249065081e2cba440c5230a422202027c42f009d479687c80989113148444451e18a9e2ea443a91bf9f7a221621787dd1f16298a436c5f90b1109264368249110922263c387810e1e3ebc04c85b302ee) (ReplayFast.packedGroup 6 0x12da672c1f506c618842a54cb985220be2650c67902c2135a64bcda907623682638cf7109792f3625e8bcd096d31be81e84f498db13d40df84be91b7044408788da8e671ccc0c14c339cfa39a41d78e5c97cf05a428484f297a3142c8454929803a006406b48f5827e0bf2254cb6907b104d609a84a891c724a447a88e292530434087892891eb044447a4bc38d861b4418d866896cb0c6433449ad935a2f0c5e88dc682af055c5b24bd185660aec6ba4bcd827211d25e5c72b11b92f260988150978726b467d472783a61c9c0a84bbd8ec60b9a5b0cf1516c12ede1e483bd1b312ec66028d9b079236d25d6cf9102812ea6223895e974f04040e84ba582e605ac23a4ba1827e0bea5cfc4871c3d2e5e3de8770834304340a6415783ee2f9c5fb82af1865054e0ab81a102a52e4e0d38182971f01541094b7b88360dea5b6cfbf05f92da602c8fe6964b01545924b6597ce303a5b0cc8d18da31825adcc7119260ebc6344b3b8cc615ba599cce705663572592c2ef04252c8e6728ca1056632e204dcf850f99025e04d8001012d2c860b3832e84d709ac2fa4b1f83be065258ec035093e182c7fd4b158236002c04c4b0b81de0a22583c5350a620ba47bd801905491ace0f886b295ff122c83149c58ab23e522a3c64f0a8d26a60ee89c4930b26a44c24af18ab63ef2577c02516292bae2a7917895d3077484c4ae789fe442248ac9a912291efe15987be8ce30cfc338436f80620dba56bc5591f2d2b562a78fbc95a70cec8c34ad186763f7a545c56115152b3e01b8b0687eb14241fa4acb83ae423255dc50721052ade28490a895230d54813480586aa20123e6c1eb0f992a3e084862c951b14847b64a8b806e0daa544c553235900ce245803294e701cc2c782308a93136c20445478a92151c7b88021072e12f2537c1df21ed293e1f980cf087d1af632b86bc949708d47c1487b90f6451a523c16909e1222e341888a8743015c1d0488b82d211ac28484f090f721ec224844d136521ee43d84471115290e2cc840a9483142423a4a338af20e8a514c05303a1288e439844913112856439844d133927ae4af844912ad27161a28fed0ffd26ee0ef80c703a126de4db89bb13520ef44c249bb936e245462e83b518c926de4dd89a9136e26124ddc91518b126de4d483cf1dc526c618b820e930b261477949a9878626a24d6c9ad1c920aec68849ad85620abc6ac49a987920ec47894985879e0edc7734915922a31fc1d78c6a922b0f041d58c6e91cb186c15148dd83b6054245dc1f106be16047f447c58f8a1eb2448c89111ba245408688ba91bb044c08788a29123224446e811111c922062d080870a1a142c204460f8bd6152a21ac0c10896176c21a452f810a138c204445f8dc6199a1dcc1df015a3ff21c2c1e11fc50e0e2388535231d0a2e2b69048806700cc15d90628513182c14541f9934a06f40e28a29051207e41c18a4b024604241c283b9032e048c5de817d11e50ee636b86c50a4a46f48ed841917262f0c30283b917490e0e0fc828922aa269436b86c50a4a14bc1c18a471762048c8de91db08320e145c78bb70c0a2e8c1dcc42f0bf226a21c1c52f134a07e414483830212048c52791bd148247645214383934a28a41dc84a50706148c22f838507ba25d2297c9a50a5e11e42528523137114be27b81f922aa06f40e28a47024605f40848385032e23ca0fcc2890ad2455429789a522e245a44cd86d70d8a148c292841d0c0a07e45d38bb1172e2f242fc842f094a26b20fcc6d70d8a1814292860f03f222045c789851745220629184a508f213544dd85f91715183e30786d70d8a18142908bb7138a2e8a307c5230a42129423c89b68a5f0a248b8899b22aa28a44d285210a4a2e4c5de8bad09aa45bc50a8bc3174a17e421789b0851328a44d28357146a2204519855314de048c316845f0a5e459c4f58a7314962adc5e18bad1616079c01b860f14461f3c1444a238b1616345118b9294e727ac537845f22ce28a44d288810a5e28cc31689a511020d5c5398a9315662a24252860f01e611ec5474a738c5a154c01b836b0efe1bd45394a8993d22acc23d880494e7154c51a858914e617e45068a7d844e2aba4f5ca2914de117c5678f6705d227aa537c38514522694440838307b625da519ca3322aa2d92519ca33134a28a45b484a5070a22042918975134a0e0c1ea4a338c5a265a514ca3314de2cbc5148b17045227ea539cac5044e2882537cb7b153128ce4d28365146528ae2b58a6e93df13546d289ee90f345c443c49858bf210bc4d94877883244aa3dfc0ef0c163d4c8b9447783ce1efc80587cc870b29f41c28877130a0e14019855510ee04244d285230a42127c1d7904d15ba0d8c23b8471208a2c4c07680190a76181c1578a2b05160b841094a2ba33a1d721c2c87714e629f41c28a9f093e2b221c2c1090a4614841c28a89093e41345158adc9513148c2908ad116ca28ae23890450026006429d8535145607fa53eca7310ee45545b28a7d164608a45084a7da2aa12543318bac94e721dc4d2848908fe2da4519c3830a4628661ec84d090ef21dc29a85690ada411450c8ac909162aca50cc9a510ee14d4822856914fa15948e791bd1466122c50c4a338aaa291c5c78ba3237e2eda50ccba114ae47845e84877934a073c29181bd0a42)) (q (ReplayFast.packedGroup 6 0x1cbc3b88344a47f1924323854aa30f16f48c3523d8dd60c6c1c24def8dd237bc32386350cd148ee3259239871e3f540e38442a46f29647ce8a62a0f30774031907901c51cae39591d8a46b19fc33d86c9099e117c31c8bcd072a3fa2919c63508bd0c0632584bc85cb0c0417252318bba02fc38b522f897a31c40528f64a45b15f436d522b8a66102a914c53103fd489e2b6837ea44b120424c8f42a16f42dc17e517f83ba0d2a861d17f069517868af9160823b1784861811d04bd423e0ee908f01b9488e30a846e9fbf3f7c787401b8a7e006a910c44b01c1487e2e886b0a2cb06e40e080ab163e45940909136a43b01041bd521b8d961afc3024b6d827e1af47d08b6916d91d6631d86b0823b1e6c3ac411783f22d32001c11d0006045a90cc1bf038e022290bcb53163e145a90ac5650832174a909c35f242522ce18983071165396e4e689d109fa23f2619cc331cb639941d58e6a8067157c019426b8b3609aa901c193240540b6163902c9973194465c4bd18cfe2f425d0c65717412da62c08b6887eb1a1c1fa4717889a1c5a866c50d2199484e2bc854aa40f3ed41b351eba3d60daa8dbc22d0e921dca8c6c599080543fe1c786bca1473e0449a849508f635327abcf571339420e395834489d30214274817499b7122c66d4fdf9e8612246ac4d7f9afe481c67f4d7f890e127c67a453d84f214f254dc24f23f914f636586c321fe1b448f986cb0d8635fc31d86ad0ba217342c98a9b239a2fa4138853d2106093c36586d106f2134428890a3231a183c7ef846b236d46362fa896f0af226da6bfcd7f231948462bd820e927324e418588bc9bc7378c62782191b1d483e6ea91fb986a08646bb4d7f84e2093c6bf91fca32304c40998942a31b1b0c36590ff8c761aaa78bc57907b935fe2e885cd1afe4634906426b8af609aa701c58d0b1e380a5ebcbe3043e2f5a6cdd00d205e29ca29ec1df239a2fa40758ffd163e066c064853d21fe366a65fd045206517f62fe907a8fdf2f641e48cbe87630f241d88f168bfb1fbc2fe50df80ee4642851c01523f5322e24c8481191533e66dc8cf90916371267dcd03043233ea7e7cb010ac200dc86f4ddd8aba371a54dc63b1535359e58090a315152a6e36586c31535357e16f91d505ad306e16f82e905b93046014806b1f9e3ec25fec6ab22e21aba5fccd5f182230345fc821f17f930466088225042e306a608cc111881357e6af8229043a088c6b34d7f84220f626afcddd1abe08846bf4ddd844e08646ee520d8af63f9a905c57b04d23f9a904c1491199304610d8c109ff700ac7fd44b5896a13d25f7d20917de2fcc2438bf6a413482424f848919154826634848b18bd481e2448dbe8013002403552058c1618ca901c039213148063048632a3fb47f46298bff0436304a8fed1fd1b2647fe1108d60a3fb08641138de69b3b1e441f44cfb9a0608846e3905d19f533b66ce8ced0916368a8fdc01f03ea47e609282dc9beb25ec26288c29bb33764114821d1be9376673e82211bb147de73e8dd9044230ea872d1f121c947d672e8c3b079239f28f9c63b08bd47c68f88221044e358a8f8cdb5043237d28f7d1ef18a631141e08c4aa3df47bc1e783c91d3147be75083c31d8547b62a785591e052e9e0fa8ba69a2328cc688801908e9479e01a849f1ff518be304862ea2fb18848be50d18b1e01cc8688094a3c7315476e82271b293f7e2688fdf0a21402e8e5900aa3c31b2c36186aea0d31b84834907c9b37047c6cd4e5b98660f041da8e5a9a231b442bc8d11203d477e0ed88c29a8f351c2438d34a3b7255c5d4cba912cd476637083488bfb1b842fe4947928e0c2446b51d581f204928e7c63b0cd117ee37085fb0fde41ea8e6c1b7038e03aa8e5c1db03ae22628e2c0af084946fe11a91248e6719dc0ad873289af19d40ae84fd09ad1cce3998698a2371b6436b859b047e446c03f81d0a36f10dc27a51ad9f7e2c42898c6cb0d861434898507f89fe41fa8cecdf90a9546562c985d2a31f344c71582af1aed461e2e6854a974f2e9c010517d820a11d27cbc28d1f2e0cba8bcc6cb0d861aaa4f5c9eb10c545de007917ca2cf0a443115165823e0652636c6cb0da231b28a3c8c3088e232a5d3c6d90dae03f45d342398472022288dc083204d442613f893ca1ff14fc2a285f4a1070d7c84150a99b1638c41588ec6a13303ec09242e382620b8a846c579074d420e1b0853d20cb032c21f5063818e016a824c6cb065e409a822d045078a0f4462250459d420f1c62950339da23a741e48c4ea04f166c11f501f8af20e7a80cc0c70276016a2a1c5310a8531c66738c70a01722f40e988e68a8714cc2fa453d8a7a150a803c599080d3fce03d807903a13f7e23584be9f830e9c1ee4fbd9132044c4544f97837e0be27cac01d02493db6086811111e53d4e0fa82fc8037006c1d14f1588d6188a789cf830a213bce29d85410be9054608681d302a20d22773c10f03b613fc3fe81518ee61ddc394873102a139260ad8ad29c3f0be417b813b1fcd369636586d10532369417e45438a8617d26d4c15b203136960df8332972707c40fa82f682a32e4c0a84d9b8db21b5c0c48121226e07426ccc4ff1aeb44d40ad90fe8c1f17bc3074d4b852a0cba69ccd4b08f634e26aec0390249344625d84b7027a0e8a673c36306be) (ReplayFast.packedGroup 6 0xde2516c28b22de28b4556d27713b528b684883d30516147c51689e71546036c1c38451153b1e843c64a2d844e27e24c6c0db08a1262e2b3828b1559159e2808b550aa2146c28e8a9d145a262c01889870f2240ec1b58bc1173a2ed43be85670de22f1c1c384db170e12ac4c9498b8a022a745168b550aa229544c5903b006e0934561498b94aa2ed42b38bc7131e127c57045678aa2261c28d84f709320d9c4c5856708d62632598c3e1176a2f1c93184db0a82408c9358a86945b2cc401b8031049e09445164b3196aa15444c3903b06d61df4378838716622d0c59e84ab24f714744ca527384a215443c892730fda276a939c77d1f1628c61f6824514611e4601892590f220daa7bcc6010db52bc651f8b95171a480c53a43ed8a3e146c03b859107d92ac628f851b0a3a271c1c789ae953b2dcc1278a9d044e27fa280c00107520f041e7837913fd00065aa80010aca2ac42808bcf079e287a550cbbf079a2872280cb4b079e14042b689e714120f947c587dd15e116ae2c683e51ef216aa280c3cb079e0ed41d485310a0249cc1bd800f140a284c5508a0ea4e714c429a8a0524f60fbc939527b873e284c2558a0ea4e7284c9398a0e8a030f3c1bb850124f6103450b527b87520dea55cc227157149e628f83e5089e49d63cf8792a4df17e428f8691089e1e7c3ef85b0a4db147c28e89ab24af179c1c6524b8dd22ebe325866695632d2c558800096ff00640924ae1a4062a1a265c51d09952b6e10d8ada956315942b6854d0fb62ab65618227143d268e228896d81b6287a3edc51f0bf21eee227879f0f4a1f7c3ed87138b5e14a42c441b181b627fa06ec5f916e100065968b5524be14d42a6926d0362000406e80350e2612644c383670efa159c3d484608e2714d42a68bc71502092c4c3879d0f3e2eec378877f070e0d9c5bf848722b22eba06ec00124be14d42a6903b01ba0dac2b3c77d0efe1bc43cf838704962f1c5da8b8709322f04255846f0a3e14744c5842107de268a125c51f0bf2113a06ec51d09261eec1b640018ace497c29a854d0a3e146c4c3896d0efa1e1c3788f8b0e8e0e1c06e925907ce000403b903b0e262e0c937824b15c11c4e128871292db2a2c1b3849915710376598854d24be261c2b39275166a25b406e8aad006e40ec1288a44955b492c5568ab092db094452440dd8a9a159c29a851f12da12ac3f6877f0f3e114493b84171316495c24c80dca4ef089c516498b8a3a262a93ac54d24be261c28f851d011600c481d836b0efe1e7c22880db16862cf44b684ab172a108c24c898a92db12ac29a85310a3a11bc81e8019074e0fbc4c58499142d06c69368b5524be14d42a6851f036225b4018898720760dac3be877f0de23e2c3cf838724b2113c2fc92770ace2ac45518aa924ea2ad293bcbb5170e2e745e0927589b649ce255846e92db2d5492f854d12da121c556c4610df21e0c1b3496d96aa497c93681b10e2614d4299854d0a3e146c4b68567083e2ac45568aa9130e2ad492b8aa3070e49c63c686f10f2a1df41f3800106d5495e28e91590956296c24f898a92db2d5492f926d03621c4c27b854d0a3e147492b8387130e25b424f8fad0efe1e7c22785f9176a2f045c39265895626e24c3c51d09261eec1b3496d8a6a153428f896d06ce1dfc3cf8986a4af14cc2a6851f0a361e3437887a10f2a1df4227836b0bf200041f3926292db14d428f896d130f113c2fc8bb5150e2f048ac8b8692db14d4299854d0a3e146c3ce879f1f161dfc544836b00020f9c938926512da2e348ac8b7692db14cc5568a0e8e2714d42a6851f145a159c52a85f9089e1e743cf86f10efe0e1c7d683670926121c93741b1a4da2d5492f81f70ade25b40d8469980722a5c09241b189ee495c2e780dd8b4a1adc0d281b10d6a173411380dd0e261fa434c899e92db153492f803720760dac3be86f11f160e1c92c8b350826147c28d851d167a2cc426d896d130e0e3c4c952598a3e146c92c526da4da2d52938ca75155a29ea937ca45144e28f48ac8a4895eb090c57a526da4be153450e926d178a12643f692610f06036c3e38a5124ba09445e7526d8a9a497c015903b176614d49349023150a49ae24f9266a4d3147c28d84db17361fb43be8f8b07ca0f9c5e7807500ee2bce528824b15e5499e28d89bea4cb124c24c8bbb17562c0c5c8525d8a36497281dc48706da40ec2305263978e29545ce8aad1769118628d851d0c121182930c51f08a2491c1b3525fa4be0f0c1e08a1ca4bf2dc43e2c3cf13fd140628d851d0c12120c28087c508c1140628d86910906140292ec6910a01496e24c849f16fe480c53843e58a3e146c2c683e4870f147c28e83868f771e0c3dd84ca92eb12ac4ba525980ea0f9a231c03509120da481d851b0a3a03c4231519d86ba0dc48ce52578a3e2a2c9238450a493147c92452558a1a487a1f5c58d07d50476061811ca4a7112c49252518c6a18e4307524f8682193436d509d8b7642727aac6e124611ec604387b0980701646014c978c9619a25dbcf5504290ebe1d78bb7192d300e2c083a2875f303460083af1805493632984bca29f157c8a746198c3a186436d524b893236e62438db8a4932a2c923844e917f22fc0318864a48f1e843c052458c26184436d5243823e048406650538186414a920c1830e5f)))) (q (q (q (ReplayFast.packedGroup 6 0x26ac41888cb099e06c4000837906fe010428488f1021e2a12399c4f70a3e14744d58b55106225d44da88cb099e25cc31586270996130400081a50d6a27e428488f1021e06bc4a78733029e3ea41bf80410086289c0118a7514b6268e6b99074835f05cc84f414f835606940d781831346053a4fcc51f131125d628f81b100022d544ba8507131125d628e851f12ea26aa418c51b137e147c4d380010996276c418843d06be20b44c548318bce1b2c36880010996276c4fc882d12ee20c44e0860f089a11ac4c7887f18da13d431180cb073606d40b88ba7015302a47fe49f98a3e146c4d3882d137e20c41c7898b18da279e235860e93b714744dc49a387862cb24c9c3a903622d543cb8b7124d228724c6c27d1ae9262e21e8f8d09560e640e0868309e9261e636843c8d071a0c343854a8f8b179c7c644cb8f8a132c0d88b55178a261c5b88499131d261e26581b1178a1f140008b55131e1e2424e804115091f1628e851f0f8a0fbc4d587c507de132c0d8800116aa25d6267896d8a3e1f0c4d347e3970a0eac5b847db8196110a3e2c4cb0a0206c40008b550a36133c4df87c3978a126424e87bb96e22a143d5c04106fd140628d851d138d132e28d851d099614044e3851f0a3a1eaa3cbc3a907a628745b88bb30056157481d4501a4f6132e28084cb0f2e06c42068b708f471b4421b84be8f2f14043cb84ab0a361e8c3dcc4cf12f91e8e1d583c314091e5e28081b116aa1e8c933450196aa06c428084db0f2e1e8e2438bb28f2f2d54280898f09b6147c1f789a7090e2cf2280c501081a2cb23c5c015003e04922d5c0111f2914065aa80010362136c4c78b7120962ecc2458a848997146c4cc43678956136c2a4854108dd06c65aa81b10aa20d9c3ed438784c22da21b3c38716aa06c41b387c487c709c45b443878a02132c1c381b116aa154400083d31f520de41bf840d004601040218aad07c60f3c50489e113ce35cc5c145018a0216ac265838707a600041bf8a1700862ae22d5c4cb070e0f4c0d885f916aa000428f85ab079e089c22787a30f8e497424e837f0082010c52d45ab89960e1c1e9800116aa16ac24e837f008227822d5cb55036217e4348925d0f8e1f8a280cb5503620d9c5b587c516aa49bc0d844cb89960ed41e78a0489972d540d883e38aa21f6a1c3cb55036217e42a8851f070e0f2c3dd4387870e2d540d8836716ce00042658a4907c63ea45dd43e396aa06c41b38b67007a17e42a880010a3e1a441f185ab0f862e443cf8411089e0ea41be44cb870e284c5aa81b106ce2d9c2fc8001079e089c4b69279156a1e8c5c880430f8e0f8c1c08bba87c749ac92e438796aa06c41b38b670bf2000428f80410f120dfc1d49279089e2e443cf840d0fbe2eec34885b086cf17e42a883c1049649e44c3879d0f3e1bc43bf84cb1f5a0d9c80887ed0932121c01889db15e2284c1b384870fda0e1c507836709321fb42558a170a36147420a84db13250e1e243925b16f106c65aa85510a020f8c0d88b730782261c5e087970932127c2438bc7150e2ed43dc84ab170e0e1c378878b0efa2e741b5803116611ee607d847109b6480c21247978aa22dcc1e08987178214741b3877d0de21ea42658461170e49945da41b184a206c23c5c51f0a3649c20d8c3e303621e2c5aa83c124e62cd2265c3b5070d06c626583e30a022d540d8879716aa28dc1e0855124c2036c4fc479787c62cb20d8c4130f2e1f14209879716d6120c5b1849d14da03ec51d851f0a3a06c4228879d0de20e1c5ac84ab08e21eae1f789aa8f2f15441e08499149a00c41b5877f0f3e1eaa3c5ca3b16ba49643c9879f12da27fa265cb4307c62d542a883cb130e2cb21f1c50109961ee420e8419081e0f8c5248b9124b21e4c3cf896d14250f8e0008b550f2e1e2c3ce86f11f160f8c92c8a4d093a262a1f1c51d172a282424e915d14ea2ddc02083e28f1700043cb8b550f5612744ba87930f16262c4b689e100820dfc1d483d3070e28124c5c51d13b6289c8ae804107c628f23d5ca4d12da285a3cbcb550f2e11843d587ad0f3e1e544bac98b12da496450447978a3a1e5c52289db079e25d451e83870f1a1e544c547978a3a1e5c92c8b8d14120f3c4b6879d0de245744ba8b768f2f1e5c3c987c70f3e25b45078a170a36140c0bb817d13c2010484c496d8a3e26323dcc96d14aa1ee42658bc116aa147c28e8a1f079e036c228879d0de21ea48ae8461170e2ed44bac3d312e926361e7898c92db132c5e080010a3a00f44b687930f160dfc50f83d322ba2e1a4b6ca3f0a011ee62658bc10a02000450f83cf0f72295401e841106fe2e741e98b87070e1e343ca8a308f7300042658bc1143e0f3c2808b550a3e036c228879d0de23e2c1c39259170e2e741e9840d06fe2f1c020849d150d132e2808b550a3e0f2c51684cb091e2f1c20d840d14aa2e7492c87930f3e268a265c501145a0f2c28f84cb0f6e1ee47c587a108a225b452a8a3f88222e74518c3ed15e928b620e8419081e0f2c5aa851f145a123c5268b9524b21e4c3cf845101b6285a516c3cb0a3e132c3db87b91f161e84228898b24b2036c504498b946228fa2b3c5950b2e13b2280c5010ace262c51690910a3a265428f838f13112a065408497177549ae247849d14fd498e2cb854a945b28b40008ae187ba) (ReplayFast.packedGroup 6 0x1be44be44b58a361be440f446186c215a41bf8379002a132a1fecb731782125423d8a8720462ed21eac3610ac6498a1d5c3ab1f1a110c1f7838f07aa0de41fe41c9a48a18540e443fd88860e641c78f8d07f60fbc1b080010a32118425a854b07fa072630881c9097512d637c881c88c30d8430a88250a950f5600085690ac618141ea846116ce2dc41e585f9130111862fd896e87ab2dcc5e0847b091a2ed426d8bc68757000423084b50ad214fc1f7843707560f544b744b58002118430a86d119ce17ac2f784b50a9514fe00085690ad614fc1258b5d16ce2dc41e585f924f1092e2fd824b07ca2e6c55485f9249117ee1e083bf177d092e7c5877d0f261e7c1258a8b157d14fe00085630ad215345ce8b7317822f3c1e08495091a1e445438bc724062952230c6d108c220ea25ac6cb0a7e06fc41283ef096a10fa29fc0150da23f541bf846b8df220821fec6830db63e3432783fb0a9506c636186c1247102a629d853f07322632000c0a903622d542fd87b90f860ff428e872d00021f0c054851d13cd00063e187330152000428e836308d61f0c1fe851d0e5911ae4dc846b105a26322fdc0a90f860ff42fd897493cf20ec4dc49758a3a0f74396c38f137117ee4f38b55000202a439987c30e5a0ff40d885fb177e125c54245fb92ea0d7428e804101f61e242fd86fd071e0e4c41980210d0644322fdc0410bf5279e5aa81b113ce02a40d88bbe92eb0fbc3c4804124d62a0426d8975092e122c5d5497594fe11f453d472d86ba1f0c1fe87330152000428e853b0a7e0e442f7898d0e5a10f23e1c51f000206c405487c312ea269c5aa8bbf143a2e6c2478497178a2a147d491c914a22f3c06d8025246d279e23e8bb292eb147c4ba89a6932705b401049758f86147c41488270a3a26ac1fe8733015206c40008b55177e0f7423e8397072a2ecc236846b09b6152c2008021008249ac54047c381520f7c1fe47b98f722efa35dc509131117ee284909887fb147c1fe897512e50ff639980a90362000435d8519034a1ad41fe83630f8611ac4ba88210c1e263425983990d06152c1fd84411f1a24140e680cb0db621a437489810dd6255c2fd917f0b4a1dbc2d1875121692636307843d08860fec0e3924d0a950eae4c68b6707562df24c6c3b3077e2d624bac0a903622a823e1c0a903622efc28e897b079a06c450e472d87de265237cc6f916ce0f0c50946f9879a0efc4ff43fd8a3a0ff40d8800116aa1cb44dc43fd8e6602a441d83fd0da211863658437227e12ea1fec73312ea071c7c683fd027202a441d839b06be06c40008b5517661cb423086f90f0626340d88b550f862dc4410855d06da008c010498d87de0de24bac0a9102925b60e0843909e920ee25c84b7038e1b4422147338e6602a4000883b16a9254e0ef8ffc9077146c28e89c7137e192c25b88d5156225f42648bab090e122c5b387ab14fd20c68568348902b192c25d47c3815206c45df83bf16e11eee2648a128f73124c5b847978d86199a399c51b0e6625f405481b111aa26fc2648bbe8e67146c05480011332146c28f89af156214744e3883706c6293c3998f7106e60f5a399d24d1faa1b44327843d09970fc42a540a98a3e146c28e84cb0152271c4d78733095610f483285e7110e273422687b88e67132c28f851b015226bc28e89c7106206c40008b550c4e2ac4396cbb3090e122c3dd4627887a10fc368814f838e12fa054c4cb03622d5439980a9029e1e5c21e843f0d96070427a414f8e66132c396843d09961ccc39686fd06c600040a785071076189a396c0a9075220c40d88b5507a62dc450e855d093249a45e246278a3a205437e414f81521ccc41884cb03622d5428e84cf139618ac313892b029e0f4c5b8899309322f120a7c5e7088241945e1827a81531ccc26580010a3a053c05483630e5a1f0c4e5883d13cd1f0e39984cb029e02a4396836300021f0c37e850724f620ee41289e68f8702a441881b100022d5428e84ab132a141c3e1472d8a3a3e3421e81c10956272c55d89948153053c39984cb000220ec4c3835f01523e344c581c1107a19fc27a40a98e66132c0a7894f0152260c283896e8153132c36584f510361ccc0a7883b130e0e6c257835f129e06bc4a9844d0e5a141c446883d01511cb62f386cb09ee20c400086b703560694412851711de253450a860f0a7a188c491827d1b523f1c396495389961ccc2f3814f129e2744283899c9077253c28e89cb102b141c4ca414f89a2132c4ba800110621ccc4b684c1130e0d7c40a898b002a20841bf8817104a053c2848818902b132c3998975130e12bc1af81af106200040d286cb1036205441088eb1296183c31188c304fa043c6cc4815800220c439984cb12da13dc4ba81af130e0d7c25786cb103620ec347851709ea0e6c260844d102a02a400a881906fe053c40b40a982da05c40da835f0152008241dc5e70d96069441d895311fa183c4c688d6902b1b2c0d2881510a221843078849131b188c087898c92eb0004265873306c61344255846b087a41942f3860f10422054226883a92db253c37e84ab09a11bf621e843f0d961bf24a7c4ed09de1b2c8814733836200045aa851f0a3a26ac267873312d9053e27f814e8e67147c28e89ab099e25cc0d887330956253c3f1414f821e053a4a7c51f0a3a)) (q (ReplayFast.packedGroup 6 0x32c309850113a2260c226888c8c2725dc4e0844d10fd14061d580dd096a06c42fd8501099517ee47588fd089a2142280c0010c4a1adc0d581a50d6a1182265c8c311ae113442444b588d6037435f80010c4a1adc0d581a50d6a147493d910b156e1a8c47c89cb13721184469446b81ba14040e486c30002146c41c88370cbe1ba491d89cd12fa1a1c2268999110e032c23484cb1f1907260e480010c2a14d406e86c30d82146c28e89c7029e0e3c4be83ab0976071c46a8f8d08d6146c3dd89be88d7146c03286f9110e3d348e643ab81ba197c000436187a60f920e4c0dd00021afc361861506c20fbc0e4927a86c310f44b68f8c8393037400086150d861afc360814f071e25b47c683ef0cbe00041f286f912dd053e0a7844281bb000406e877906c2184c30a83ab0c4e0e3c933896d1f1a179c4bb89c10b0e07221d5c0dd0a361e444df4363821a249a1b0c77901ba1e4c1b08363105a11ac307898b07f60fbc2a58653075611a2235c0dd000212d43c985631ff2270423583ef131d11ae00085630ad213dc31286b7035606944c785090a0e109447989c3011617ea1b1c77901ba00041b185690d0e439c4bb43638ef21e4c1b080dd0a3220b4235436186c60d841af898688d7183c054898d0d06152c1fd8f8d039a11ac36d479381ba499a25ac0dd0a3612d44df4687800215a437c44b58ef203740008791129e1bf41b1861509660e3c1cc84ab105a25dc3c991051f1a1a1c34183ab096a158c2104793800217ac25a86f88f230fbc06e898e8ef303744ed47338ac6174a396c319070906be3098615148d03ce0b981af08e603ca2fdd101205114fe0b980f38d160cba06ec0dd0a3a03cc469434b90121de41a540f381ba146c28e89c7000203cc47c85fb1256044439689cb151a435c4e9853e8e5b1a3c28e80dd000217ec07988f90a36271c396863f0c262adc4ca472d800214742b1926d13922d3c308c5f9169517ee28e80f311f220cc41a851b138e189435b81a50d6a18f431d8637247a272c30789630bf620243bc83130ff917ee41988350d2e1a5427b85a5132a0fbc55b843d0842109c341803d07220dfa079c51d0c4a1adc0d581a50d6a03cc495863b0bf503ce28e80f312c60cf408781770c4a1adc0d581a50d6a0a9c093853f0bf711844e5453f8a3a20cc41a851b138e146433f9251249e1b6c4a1865b060a299a079c10f02ee147441988350a36271c35b85190356069435a80f3139619fc928863b1256049c18789d314ce196c36d40f38c4a118206ec0dd038e073406580f30002146c28c8839106e221c32584af12fa11344cc89cd0bce491436d86050ac616542a5839907fa103c21e44af8c96133c7ea439b8ac61812079c0f301ba0e6c32583aa88d71b24259896c8757032c0e681c70a321b6c1d5835f07320e3c00088250d06158c30283d5942a25ba1d5c4bf09ce10f2125c0010ad615a42fc824b16e10e6e07983ef087a0e641c7835f01ba070455d81cd0a32000492281c70d6e06ac0d286b50c961b6c34384b5073612ec26e84210ac611ac2a5439b87320d7c1c784b507de1894255894f0a1247bc39640f381ba071c0e080010c4a1adc0d581a50d6a1b4436585ef0bd610ec25e84bf06c6185426784b507fa25bc4618ab7157623ac230898281bb037426783ab08d2037400085190a7e12ac25780f31f1a0fbc4b7882507ca0e6c4eb8b71248a0f543028b730bf226721cdc51907822ecc4ec84810db613845e240f387561b2c06e853f095610dc27a816d02e206d44a7881b0bce17ac1cd835f08d2000431286b70356069435a85fb0a0e1cb439980210c2212d402081c90c6e03cc1e788d711c62782399c83d102e118440c46118d6a06940d586b700021894396835f0c220082396c9831186118447546118002198c1f380b5084a158c7f192130c2e03cc7d9894712cd17ee41292510a2d14fe000843f07de25bc1f283fc88c313fc87e907e87cb15a41bc43ab87560f947c6843f071e118225ac56906fe00542a544618bce17ac000851b106e25f44e69213089a15a42b18999238a221a1f2c0dd099e0eac23480dd0002146c23083e509560ff44be43e587560f9406e44698bde0e6422143fd8fc60f041da8b5887db062409243e586c2000428d866311aa20dc4be83e508860e64230899907e2152c31e892d06220f9e59483c116310f964be883706c217bc21b860f08c22c4431e8c33128a0c1449643ab81ba000428d85190c2e0eac267897d0c6e198c4968fb311aa251418289d5165249141da843716350eae28d8f8d087e179c1c7897d0a3603cc4e641c98002185430b8607039103ce00086150c2e181c0e485f907820f3c50f83e515fa0eac07943e58c2a14d41bf83790832283c0208a17090a2782079c51b0a3a2d745b18a3b01e611a47bf92588757146c28e82430ae22d745b18ae501e611a47bf83ec8393146c28e8b9b161e2ecc07984690f5a1e541f283ed24b22bcc5e740dd8002147c28d851d0756072436885f301ba181c30b8615107612ec1c78437037e25f446a84c917222eac58480f308d21eb43ca83ed07ce2bb4036904881bb1b4467385eb00022f341c7843701ba15a41bf8015242503762f380010a3612d4307856b0ac60ff437c824b01ba25fa0e4c3ab0002146c28c8f8d088607241c7839908c2) (ReplayFast.packedGroup 6 0x116409a4a178402414a50ac0b70339284e23f8ef88bfb176c2fe4a0f88f234c2504c0b70a1d17ee03185fa8307075c0ae8182940b19d436f86968ed31da489a49ff838a1b6a4fcc64d05ed279e0b3832a93c3363c62782271da119ae36486bf0cd5276e0ed831323b127666a984891e75275e36486aa8f2b1304851445b89a2116c25f47938f2a1e4a4eac2f10425274e0da8fe286a707841a949cb90f643924e3c1bf036e06624d7c35f06ba26da4d1cf371e02121c7a249938bce10f2222c0d50889263614683e693170c64326834105f20bdc0e5813b24161b6a4c3c61d08dd25fe267924a92eb13fc477496d8db6139c3dc494f8d4a1a7c36d4947a48e114a4a1c63d0cd908e60b78238927f350c2448f2692571b8c268866e9213137434648f98b26165436d48f58ac622ae30a863e9137173c2df854a907b238c44d8113115520ee7968d3f1e3636c423b8e209073193441bc6e30cdd141e22083fc825b141c09648358f023ebc2d8483382722052413c61508e908f68c18083047a209c0e8482d8da21b0c33743ff819e0ffa414c6350c72152a413c13f2301165e3758596904b43cc4128d1f092634ba412c495092e3a92410c6e71a0d207e018836a9033481c2d848178c9a0bf2404c03506d5201e05185aa9007095c5b443ff87fe3e323fec41322d5149e0188073012a1c143878f850f0e08c4293836a8fc7179c84647c38dc61aac364845e86ef0dec1bb8378800741ac00147bd8cae23d21fec3fd1a891eee2ce84e108111ee630c84748f6b15a431f47ad89b611d23cac2b10576343a3c9cd2f055e38f23c8cedb093e3a7a3bcd1ad1f651cb629985410c7d1c4605b819a8df309fc71546ef8a464312376c61b05491aee29a85d28bfb112c2fe46b784ce3f9a0d1d11f065e1a1431f40e58ac20dba06fc0df0346039235ac6df02ba13f457c469381824882343c6851a95189e298853b0c7d0e1637583848c271bac39646118a1a1ac22fdc203017e17743ff871101c517c631d866c8b2f0c6428fc64d0cdd146e26e846e8843156c2104501a2fa2c4225ac1530953076c877446d8b2e1022235cbad03a1119e87c809288c715642a9855d1e9511862a98ddc884300bc4d143fd9f423daa1fdc59704a90fde35e8b6917410f9e32682f8851f0a3c17a43aba1b206521bec0430ada0df21cdc39b1aa23c142448f38873734e424a847f1df90e260ed81dd10910d2e0f580730ddd092e0219226842f1e047d78fb8839343ec3f641b19b3a2a2a0d5c60908cd06962b2916a81bb104401e80b881671ef43da40a9868617c436d40a583be02ac0cd4047816e10aa000c0dd0a3a147c05489ab099e192c05288f10002189435b81ab034a1ad44d3804724660722023c51f0152269c06e851d1356192c0598395014a23c40238829104e000431286b70a3206ac0d286b50a96232c08781b113a62a1423089b52012200c2c989b30bf22a1a0d8c8cb134e23c431281270c7611844da417182e2264a06ec0b30152037428f89730df2300c28e89ab0002198c5d083e711960c2c49f40dd815202cc601851f014a23c4023851d1356146c4d780010c4a1adc28c81ab034a1ad44d3837f001e00f402183a31466194c06e8feb17f206c436d867f039326d423088ca8363198400040dd815202cc023837f001e28cc00083e510f61ba48d840b38152147c46580a90a3e02cc4b980a511e2011c4d383fd021e0dfc0208a71076e2782059c0a907ba147428f84cf13550296054851f0a3626bc35d80010152147c28d89af0a3a26ac4138829008e037405980a503620dfc020819c8363209c41481af07ea152c3298373072a133c91740a587ea06bc01e80a51ee20dfc267919c81bb02a428f898901ba10ac28f80a90a3626bc2d28169033607844af81b10ba226d20d8c0010c4a1adc0d286b503030d2c34a40dd816e02ce28f80a91311011e0008563169e18440c080a90a3e146c4d780010ac615a40d8898907ee10ac06e83a90ad620a4413851d135626cc227879d0f3e1bc43ef81c90166085c523846d0042011c1cb838916b2492455142178d7e1b2c1cd41c98a3e26cc0e4827712bd072628f88f10ac615a44c4842b011616c428f81ab0d6a2be427f89a683630004054851f0a3626bc31286b7034a1ad427b89890a12141c0d889b52186257a0d8c0a90a3e00042b185690ad603741d4818104ee26cc28d89af09b614c41378909095206c42fc8bb3157e2b645b88203042e118c49f8b29150a0c5409341b1979e2b6c56141818002158c2b480a90a3e146c4d786250d6e06ac0d286b513121084212850909ee141c04588f1136a440434b40dd800215a4054851f24be25ca054c00103561ad406e86bf08d60eac25a81b1015215a42b1868703021bb44ab81c9220e13dc4b78ab7084a23ac0458af8839302a41d5868701ba12d40d881c908d506061d580a90d0e037425a81b108d606040e4c3ef12dd06061d580a90d0e037425a81b1130200042b1856908d61b0c35f86250d6e06ac0d286b5220e3e3427b86a312de25dc12580cb13062adc2128bc10d262dcc2fd808b100e1254398818081530eac06e86c1096a339c0d8846b03921b0c05485010c2620942a583fb1f1a032c1ea46138dd20372280c3ab01ba12d40d8846b0d861afc000910b07de2adc3518f8d0dd2))) (q (q (ReplayFast.packedGroup 6 0x2d343548b5705522bec0e58a99057629ac07c82a7023a2d140918f511471072e1548247039645548dd8b128397091c15481cb162621b44f841cb8d9a07141208331048e0a9c0e58f9f0c5a00b45a68a8f0a462ee457b8a2516ea41341ad80f103d601cc025905b1009072e36681c504820cc41238b4d0396148c52b8a2500762d3c1108adc8a470a9c2b58828848f1bec51c824715c607ac2908523120e422431686fb1472094c5a88b3f091603c4304835b169a154451a894d04921cec3be89fb004e012c402800d165e01dc4cd8b368df714842918907211218b459f80f10c120d6c5a68551146a00b41208ae303d601cc4a687390df6012c4fd494d823a2d1429085250b1e16445a88abf166d241e1548afa8397072c58b42a985520acc5ab88b793f621b65a686a98442045a154c2a714d604745a28123140e28e20e5c2a90c5a0ae40e5811716ad072e154862d05722d5c154862d05560a9c10082ff15f61b4c0e582fb0d9a071430b8b81053d0aa654c886d022e0bfc35482ff0da6072c10082fb05522a64436c2b716ad0aa617f8f6705522a6208cc2b302311c467c587a913dd1aa654c8a6b056a2c5a28cc311061a22da001c0350005072606d81c88807157c1589204868b18243058ab323762a4a19bc20110da08844f4411d866e13dc36686c50d5e04742e88337866e100c1a289c2880714844e7840309f223fa201c521139e23ea1a2c33711e614843544337823a13dc0de81c50e210b9626a89be84ff112c4d3411d89ee1b340de81c5023a253413f8a2d143a066a13fc6cd0d8a071481c82450d5d04765be892304fe0474439427f8a42266433c85251312148c4ca81cb0da609e41388275133a241c4ac85db01861b8418682e5230a24f43b787510ece097c88a8fd6823b14944c480c1023a241c137827312b22674370844b1016232208ec52513120304290899902c20cdc5be89230a46265428c811d04ee25640ee830d068a1ddc0d981331191047618f827f16fa248c29089990a4a26240e586d3133a112c5d184d51716047420184050402150400e82a3171a2c1213fcb7d124614944c486cd23762e1c4a68ad312b209d413b8873133a112c582827f131624f2569d1bb170e25345be892309ee1b3436285230a422b4c4cf92230d592b4e19a85211332058429289890a46265428c88c90266076c894877703662b4c060890704e221ca5c3c6cd038a0cba5becb8716f92e3617e910896fb14845be8998970f13dc8dc4b7d933e13e44c74a2d8a4226964cf899909fa23ba025c04b009a26924e9cb7d1261133602684cc862b0c544e98f9705f21afc5164b858dd628b41f345c38c063de22dcc5b90b86152a3acc5d10eb12e0e31e86370a951ede5b486bc8a5703e41658128899b12940a480f1099a1edc37887a90a55193e7c182a48973193c09c84b896fb238427e892c857f044415f4b799a9e3d3c69a4b7787de109a514c05714512dce0b9868b227211cc1974b719b2e0acc6b842e38ec60b8a5b5c0d300412d9e05880a315852d8e0568b1e96c32da42208c028c9f12dc35e864f05412d76139919696b319fc3554b558da21b0c3344b4f85822c1c0ff4b4382220c3c262813317960d12050c0a101d52cf602091569053454c8e041358af248b2059c0b302690d761ae882891370d7444d4b3986ba461a341c35d0d0505c61ae817087570d741d54b3586ba4362598c35d22c92cb61ae923496530d746f74b1b86ba48fa58cc35d24852c3e1ae90a096130d749284afd86ba427257cc35d21b5183e1ae860e95eb0d7489b45ed86ba17b2053c35d014d2bce1ae90588d670d743594af186ba4022576c35d1f452b961ae8fee95b70d747f44ad986ba3dba561c35d1ee100861ae80208a970d742a54abf88263f2a407cc910d221c2c38787d70fce18cc296880e803f007c00a812895771b948764ab9a14e162255ac3ef15011e961e0881e8ebb1d743d28452950b2a14212436980620da24ffc1c313fd205e0fa81f1102d2ac636f917e9493123c5244aad8dbe45124c5c6eb1315288e511896e955307747aa4aa3899e48ea4c6c3171319146e30e851a88c3158423040dd80fa0372147c137051d069620781a49543191c91943ff8bd60ffa066c35d14da03320a8c30f02a12a1e0eb911c950b10ac284840a9503032c7c6400180022ce2052c1690a12029253fc03122c129ee18b81f503e227e251ec1db062628f253ac1dd23b117f60ee85fc90170c4c83c40b38166202a538cedb1b220ac471b4a0589fa2812536c1ef03e247f20a6c1d900c605324e9c6c90d82274c1974a67895636b252dc35d0dd234ca528c6590cbe1b6a4ecc19300fa425a49ac98311d613f44be47978da21e5a3cac6490b050ece49a8f810f2a27621d6cb61076629441df83ad18d529561108d028767294462c83b318b929461dd83cd078e3b8a526c58f00562712524c49308fa3be2522c48f091a11e477f49cf89f613fc4e74a3f89ea13bc33f8516947b1b848d04a3b97d2065251bc4bf09a128ce37084b48e57076c39588dc935f15741b6482399f62fba1aec35d135e208a09ac64502690d7e37581e31fc50d761ae835f07b128c637191ce945b06dc7f14a278d961ab250fc5a523891ece32682fa8ea71ecc3a947038e0601aa50ec243224911660ed91d8826b) (ReplayFast.packedGroup 6 0x13ec4774b91802e0e9a5c6c6530b052e2e19f81ca970f3a8476f8e39163a34aa5c0cc57188a2fb458e8c2896fb29b41ae86aa837b00ec58b81bc96eb1b9430286cb17f92dc68fa8b5f96be0f3c1e18e6496cb1b0467749478786251a5afcc37078231025abc1d11ab9102e20584e308552d466338c95090e3222534cd651b4e36ac027c59100ee10bc534804e94c710bc229ca6324ea114a5a7c32715252d366e0822918112d16107820d0a62464a510c61b0a420b724f6ca2113da0adc6a148db8caa0be244ec65505f9223e46d888f0226227254ac6c915292cfe58d8666952b168c32a468d8d9a1a32471c0171529233e1f98f8c907b238c41e88ce8ddb1bac3764b3791ca08320cbc1df032d2cbe32a81ce86671afc1994b1787b20f7c267908c9463193418b8a30962b1b8c2b54b13866e084a585c2f1039d12e60cf84b8960b01342b9900495f7126c38b4af78e2e127c8284107820e0082377c6ef0ca6152a571cae312c12bc6262888295c722f4262896292cb13e44b24add86ba2d52569c343026a3fda564c6831e291226244849f19c52b1607f903c957f32746518487193d2ace09a83a2955f30ec73e83bd1cd12aae68b8e9109163a1232ac6550ca2152a552c683153f05c42794a9d81520d7254cc65b0cc2073a54ac01d02812a4e32e8665039d284666a8a1119912a3e5368adb14711c463888cce950f3d3c767849b1a4d2a0e56183a094f329e46298a83189529e653c8ead076e3b0a53cca8314f11c467608eb31a4a1c4475e4a83876a0f3c6234a7d963619a253cc3bd1d5129d67c68c03136d1fbe3f78cc494d7160c56d4a51982637846e88d0114a237aa530ca390d9228c252fc6811471295e1ab83591d4d27562bf89d494a300ac3dc457784020a1c0e58ad90aed28e631d8a358dc61aaa4a3c559128e1fb2517c1c1145b06e40cc4a2b8d921afc334420b84160082514cbb1145230041e78da094530f041e18c0c944b06440c581ca944327b46794a1da1c22a74229475d9cb20aec68942898eba0a22508c3c917b50a6e14d854a941b3dac1ec49dd93ba3b1a505cb1b03f128266c4842f1b0d22ae6c983c917fd0ae615c8d96842b0cdc10a485797f619b42b18b1a909f03e4010484b81d2039c0e548418ad222aa41fc84f10962104089883e9097043c088884a909f211c42b810d109d281e81a893294032b0c25f49fb8d0613b24fac6cb0c4617b24f8c02d0e421c3458a49ef81fa05024f6c2b5057236da4f4c93306961c124f1c02d19fa025a4eec2bb1a4907a629082a083cf079c0f481eb1ac609046e749bb888e27424d7c44711e1266e2ce840a89d713ac4ff49978d0613ca4c5c58d06b2155c3048fc31f751c6633f81748e2303c40be802d0e221c6408d496d80ea012a4a7c42f246d253609b8106920f2bd407547939f0645f237ccc5701b63b1a18ac79316e233aa182c3050df1055603181d90626055453a428d851a0c5247cc0cd04d9239602a8051039522de0e08ff11ec617ac2214105820a18845b741c98056072243cc2a71f3d21de10d8de890db099c0e548298aba41ba402c2b316151ee624f877b190a26ba39cc01d02511cbe296818703951c5e38b872f1a9a1264698472f8902120c69d47179a8e355a37dc08303951bb63268b648343075c18781a08db703042ed87168daf07848334405880e10142ce84f08cdf192c267866e807700ec5144135807604d22e1c03b0b851b4e01d8a50847b00ec11e46cd807623e2363c03b12d91b1601d87b88d6700ec4a7446b807611aa354c03b21d119c601d86ec815300ec054463380762392316c03b1fe5186601d86188c3700ec922457780762eda2b5c03b249d14b601d8f988a4b00ec4dd4523807619c2290c03b0c350fa601d912681ff00ec07f43458076430219bc03b2085091e01d86b283f300ec57841d180763e420e7c03b0db5072e01d81d0838b075c3978a86837b00ec51483a2824714a41f4411d8a5a18ca08bc5f91f71039613c8a22809741d40179162807722dc8e8803b023a2d1436b81cf0d8a06f42928117009603944f48a2f038a2a7c52f91bd169a048c5528aab02120cdc5628aaf01d6181453c41c5809600ec0728a2f13d2045c0fc81cb0cc62d340918ac907920d1424f8ffa81cb071402581cb023a2d144ee82470212039450091bd14160cdc510842114190cde08e887716890396123804b13ba072c290856b01c9091e123804b866e012c5064521893e1224512915514210cde025803b14fa2d32025c04b066e282c01d8aab023a2d1443c8b5f078604745a28879066e2d7c2b0802b0396467a19bc11d168a14842928576809704745a28879169a00ec19b89e900962a7a19bc03b0aaa148c8eb803706d61df411383371f16278c21790df048627b22b5c7870e8e2c02291c03b132d012e8eb8a3500762a24025877d0de2089c19b86c714c10aa6130825483f300ec54a89f5038b089c5a641198aba046201dc6c500761b4c3348b4d03f2088401d81f9043e27d201dc1c50d9a1b14154803b14561aac08e8b450a42282428942a9838a045c54786630551094e3048248838b2a3c129811d168a06f40e281950a4244ac2e88512822f2d3436286d30cce045c11089fa855306f40e28195023a2d1436686c50a422a0a0e5c1cb13f5091e09189dc8397)) (q (ReplayFast.packedGroup 6 0x16a7d1c27316d13e6605880a30ea5377e6218ddf04423a4a7cbc62d01713e560fe856e93cb156c4f28fb09cfb18642374e658476152a6fac0590ea5372e00783a4996337d44bb4ca58032372a637c33718dd0e7e601839e978320b41c643a197b233141138ca485f7195417d439f97420e7c1d0857d05f52d362f98cb0860f2f045a68225060d32c606a826c98771a242a54bd798762f5c114821d196121ce0318872976b2ed47324dcb802e05d44724b7f801e2dfa657c5530ab23a4a646ce09183e08846e54c3b998a2f641108cae95fb10f422092108a0f141c1ee490f81fa0a921cbc3972045130e26188cc91472bf46a248a19cfa30ec1138d78860f088c64643038606243c45183071141243e189830b121d3e463078a8089fb13f4443475d8eba35da7c0c0fd05453dfe307843c9e9f19c4152853523292de6891827a942719347bf4a0f9e9e284c2488a0e94273d3c5098b78950f2a1c74e4da3891a123c6d14f7f8bda244a7bcc26905f93dc67c185129edf3b4c7b78ed092db3adc66a896d1b253dbe2fc8ebe9aa7354c6bfc315124527764ee8d8a9a7f18147fc900699db35fc6764a699a7e359c5344f579de2359c6d949b593a2223422589b49eab1b2c13644d992a213644df4f518922123c6a14f4b899e1af27a2c4cf0601348e6b38daf090e36da027cd0b1a0234840278d229227244c0fc48958226044444a4f3b8fc6181279ccf39131d37ce6eb85791909368e6f98f0f0436368a79cc995098a23226abcd571b253cde36e89c290ef21dc76e4e238f62110223bcdb31a823c7471184771e613c561c883f10a952a0e0df8a829de72d7412a45eb887e1f6c2f5852e9a6b05c427a45078a0e2da254ac6d115292bee1518ef30c652bde01a906c81fb03f469a471795ee1c5c24e8afa9e0b1a6c19b8aec9b6336c44e0491384121e5245cc8b912252e2e2b9860b04911eb62a485410f5913ae27586c49227229c1898912915b040407e8b8b053d0c0e188830d060622b2780c7b305413bfe37186689dfb230448d810d11d122e6188830d1171319e3738c669df3451c46b4eeb881a3dd2407c60f0fb5167624e880e8b3316642ce8a9288e3136c2384ee58b1e281a771c44112212c3e7ab896e922324bc92988588a33146458789109d4f1cb4399456b8ad62c4a74dcaa10bda3212748c43f087a448c0dc81c722353a06394814c8b3f167c2cd8a989cd315ac18e4e2b86222332710c3410c9a1b3270dc531235d29f62e68a7c9bf31b8c53e4def8dc61ab26eec4430b692cbe1a08b2e9baf2a8459c4dcf8dc62cfa29ec53d0d653706285819c937726ec4da4db191ae13144e4498990e62624225899c8ccf1b2435f86669b4f369c8cb4dab8f6214fc8cb4da98da21b2c311860e9b4f14fc8e14da189023cea4d7c8eb135e23f26cece9d1ace363a642c6e3190936664e0827f10fd35d60dd8194973719845cd45478a8e37e444d4d739dde359c6d84d6d8c1e110a6b2c6cb0885139e01891ea89bb139c26e84229ac7406c19b46bb8a821aea6abce39055e34aa6a9c2e90a420a6a541c1b7032907261e181c8822f153c08b43ab94da0eaa00dc01b15051ee601a87b88143031405047f580621fd214ac68505292dee01e8b7a970b0c645c245b994da16e24ecc41513b135462259076974f187c5d34d4f89b610342998409003a14d423a433784020cda6a6c57f039d352e15d8c569a8f0c4c92047d58a3a1f520d1c167034508f603f823c96db195c5b64af983ea2be257ec44116d10a6e2e28a6d15fa2bcc2c1416b82d60a6a69fce1b1dd637c4772804f1ddd29a66b68a691b6127b64f691429a733b1c74c849f1a4924de72e8d15093e3a02205c40b084922c649b88b0961f0c4c45248db85f22e4c56c42f591b607c417a4afb890a2bec77f475397262c3a250c75309410c261848940853729b414d83309a6b04040e54295852a0cb252cca59219e3eea458c8b9060e22c257aca6d15e934ce37486689a63245c45489311063076c4184d179306230c4bb89571dce23aa67dccfb113133f6773899e90631b7c4184cfb91b222a457388cc99df1ac45ac8510853708ec14d832e99cf2b0c25d4083810608fa57bd05115ee417c38b46c581fe1b12671c64b106d327e13e91348ddf1bbc0e74c9d8dca1aba64ac5e92421321658d8b3f0d36073a637c8e51fcd1a360b4868c98db13742874c6b96d20f62633c67f039d316608f812100411a360e189ff02ce1a3261ec1df015a03aa61bd13b015a2fa2604d1cd0f6530066278ed1079e3afa5fecbff1ace31125e7cba3179e2fee6c9822318a52f3e112822917fd2f2e5e58c53043a379a5e5c229043e304a5e3c49f09163a6a5e2cbed1a02086467543479fda0d1a5e0cd7b1d16089c61e4bbf8bc617945c18b54977708041078337850e0cda5dcc6051ff2290a3dbc7b70f792d0e0ed8b428d2b1b7c34a90ab22512ede62282211bc12ed66eb8221186d2a9614a829906390e5e1ca839715492ece0b884ee9763364462882271dad119e0df808915b10da6018846706d12eb659a846a9757004c6374b9b8cb62e6a5d3c32902020a925d1cc351aee089c72a41e9866205ac0f4832c973b0d0456c80210396040417e48e391c6072a0cbcbe9032d2e6e3668b82972b074409249998406414a27dc999131e) (q (ReplayFast.packedGroup 6 0x27345c788d489d337bc33d8a6d15b60c5c27486cf146d2176430885d110e02cc441489b884617441278def0cfe13ec5d847179e463cc42438ef08847226c128871708461aec70d815302c6091412785a5062e06740848f650cba256427482fd068223fc138905b124523fe26082ff04f628cc1348a931192248c339896489d33d740ce82e909d211740ef91251eaa09ea44dc7170846058c18e8251033a042470d824f09820bfc4ac91fd136209c41c48a330dbe0d243b9872911922f2449e4717849e09140b181530846386c38b8317113647f238bc31d20860b745bf821323f9108e12884231eba30f42e788ff0846058c128819d15361c5c10082870212054c12785a504f608241348917898229b417f8317152619cc3418917146628845388d30946723644e8888d00c628ca510c4f9125a23544b2c62b0d29245e48b868d14e123fe211816304a22a6c1008287049e0c743328f570cba19940ce831d023e3dac10082871eca288247dc16909dd1c5e16190868d1b25944b4442382a6058c12782510e2e09c48fe8201050e2da4332865d11360c5c346820d242206dc00c84229137130417f831d024e0ba418a891719f624c477388e08eb323fc27c88fa8e2f054c0b1827b0e2e0c5c0b1824f23fa0bfc7b584c1136e0f6468b4717868629b4127831d024e199438b91fd041209a430c889a87e7466c79d415382a60fcc3ac898e94df29bc7b584bf14312e3e098815494df3d741368a3794de09ea1f9c1530982058c127825105fe0fcc70d8a37021247f44d8827120c928de18b82dd033a47f48cd89b1171e09c4134826703ca2a4c5d381ca87e719743328153062e13040b1824f04a20bfc1f991fd04020a1c327811f1eca28dc7abc27103be1a3251bc201050e3dac510c27b04d2108e21183d90d8e28da327c10920ca09c45bf820c87e719940a98317054e058c5368245049e094402282dd033a47f47b5919b203e09c4134826703ca2a4c51080fd174e193c33881cb11ca050456184cf04720fcc43d89b7126a3d5a80fd19b062e3dac79d89b1041a48440dc853b066e005c00c84430846193c4cd41538cca13040b18a6d049e094418e901f02a617343568adb20ba08248fe505d863a09ec8fe892105d20c54537812682a724841278e1b05fe0c7482e827102a647f2832c961138621fc46686df20bf018c25a505d863a47f482dc2e91fce468c18a501f82c60c7412782510ba2407c493905984e247f426082ff02a70ba418a8109119a21fc03181530e521dcc4b091291385407e493827b063a407c0ef8127062a414617491fca03f0c741a08665209a134480f91fca09b0f64824cb6923f9058e18d81628d1b083c59b820d242215fc79d853b0d1a003c00c91f89ddb120c776504385861e4c38b503596d2083c59b92110afe06fc0e084eb097d3f7e26e902289d31e5427481270e2d1e5681a917c89d3067481b845c82c713a4137834f14da093c18c8fdf124e058c3ca90098b9a368e2de8b3e8f2b386c1078da282c709441a6831904ea09bc7ef84e9069e0cf4536824f2012173435686cb15b61e5438c8b37041a06740b191a68f2b1e547fe891121c9402670d8ffb841e47f27efc31904de0d34122824f04a240247fd8fdf0629402618c826f04ea0d3412782512011368e6f18da321e113a62e8826f04ea0d34122824f04a213a281dc00f241940d67c18fbea03f2da41748b11062a03ec0938129033605a47ae800f241a1b127e3cfc71b0940264668fdf13a53cee1078b37174e0cda77bcf83222d274e0ce8ef689d30c6419e8f3b124e3fec8048fdf0846067438b89d3166e040c27449d3a1ca43c448883ef13a540264f3832d0656049c3428ba50e2d3fee3c98717024e40dc3b24f3b9e763f7e093819b02c604a40078dc7841a47f26b4cc0f1b8e08846b44fc7893212046df4f3b833a0c543c98717119a3bde479905500c621fa774d161013201d470748f19daa38d41588d8e8ddf23f4428844b11e11b5636486d10daa1bba456c8ad0541389e8918f6b169938665a68f6b088934de18a819f076625da66ec4831ded1e4e3c9916c99b704d42a54cab9b2233ac0be8ca69877158c32d8ea70d9a37ca60cc087064e08fa5eacbd5045232aa5dacbb50b5d1c6610783370d020804143820f041a2cdc19b801700321c625adcfdf20ba35242438d3687632d6c1d88ee9077a3c3a57fc21f0452306255fc68309e9122655f848919b633724cfc02715fd25d64ba899e9117163c2c68e0e87eb0fd4445854a868b0d147328c3a995b2b6c3554b9f9c322e7c71346fb80fe1bea61dc34518752e4607c863287ff0ffc5c84add995a359c66e452389a22acc25f42179ff61ba456e89f90f66193409b86692382185c2918acd15ba1ba47fd87b3036e3f8c09d81bf17420d0410b8f3b1f8e26dc28c4add842e3fec13b83028a472b74291421797f2093c5fc8b71049a090410b4add94da178c2f28adca00f1ba453686350c722bcc3025005977e18127fec391073213420c0c6df03013fee7f78ff9849e2fe27f9c53f0a1d3fbe5368bbf07193ed6255901e93cb163c4f24ddf8326425a646c08108112ed67da836a842f17dc6ef8bd7176a32342ac8217103d119e0e384669fd31b242c14fc78c0a0f6401d87e283ab075442445ad8ab216b4808405b8382) (ReplayFast.packedGroup 6 0x104c1278a93242247f23d1c01b08260c722f0c41300361184249c26f0639104e2498413197d124e24984130bc2006c0a9824f0f4647f41748739062a209449347a3824e20944bb44938926104c12783bfa06626dc5b490e5079a0efc1e58c648927104c2f0801b048a093c2498cb113c11ce61a0826705de208a209d1ef02a61784209827109a204fc1a0801b048a093c39c87a310462a6c17483151239208e0c7818903951e8e13380d513951ce626085e1082609bc17f8d170caf17444b744138bc2104c26845239fce47f2209c3190cae04fc2f083410036054c5368245049e094413d8be90cca388439c84ab0a46254c0658469024e1e8c90b85130b9e104c55f47a38ba21a7c35985110f4613d2291c24f048a054c00d85e104a21994710873916d21ef4255827b0cae04fc1a0852323de208c4bb452397d213dc2d282ff024e03e42928afb0a464354339885b21ca2ea477c88311375216e8728ef923b620c44c14739936e2c44196879501661ef419b905b123917861ef84610682054c12784cf07b217848fe826904ce35145498f8d09c2104c28745e182a611841ec86651c42133c00d8a6d048a093c2e685d10d3e2c545698a490be642340078019027604a485b87951046263a293c7bd0f2a3e82249cb6d065a3e82230c24f20990ece008873881671a7c30e890880370c6c00d405590b6217c43880b310dd006e00d88ff23de25da00dc2a702a629b4122824f04a20c5c47f84610766124c0c4811f02422914293827b0686178453789070826022456484410042006c02a893c920f386c3cb8b2511f1149e0a9824f048a0c5c23083b30926063c5368121023e09444834493849e091418b8461076623fc153815304a22dfc2938413146609ec12b844110f632fc6b984931d3128ce12782711b8d24f61d68cb114d117861a185cd0b7a3a6a293c46102a629b449e851688c323fc18b82a702a629b4122824f04a228cc0bb85270826134429e827b0686110443d8ac917a60b743c98ced09122e7c23085e11f612b260c48121148a2b24537453d966230f2293c53d0cca0c5c0a98245049e2b7416e879317de2d6c11085271a052b7629e8251049e09140a988ff1466386c53a827b068629b45378b2515372d344e54a7594da077c535cb3101d528ce47f831702a609141278251146629ac54d827b0cca0c5c5bf91fd082611041a182a7042609a41338a75162614ec7ef887b146d29ae18b827114d62a6e16e879319da2fbc1138b5a94d70c5c5bf8dc69467054c28b853d8cba23fc18b815314da091412782510ba22a6c5198a6b0a1606240908a4509a214f413d8343169a29bc7e58ac981122b0a29ec2510a7928ce54d8a3294d71a7c2e885cd0cba19945368251058614f413d80a916721344564851091ff0c5c1ec824f11fd149e122850f1f06386c18b8a6d049e08045928213050e29ac00c8f4f05b9124e2498d6715ba303c6b78db701b6149a29ecfeb0a790ece16e8793076529be0c78a6e94d7145c5a9818f14d52a6e10082870a7a1acc134827a94df0624535ca45039529267b58211165d29165988b1904f528de6918e9894670b743c988228d5b29b42e68adb0d59187e3b28e830c3e44924c3ca6d0b9a261a194c1cb06523e02510cad905f927362558e7c930f1ab43658a6a8abf19fc4c3446188c2157c2aa8f0e9347358c7f349658e1a3ba2246cfc70919251611382e291ab414418e423991f209ea105c2390415226e65380db1b15186630c90408d2b489434a47918f22235234acefb09063c3a314cc63091a089c1b4448d9b8a36e46cf43699e8e3c242438f3c85c7322c62f848318d1058e70c827a82a70914127825102c6054c171848d06d21e543148f6504fa0bfc4b089c1230a1dcc3b188151372443c82889408c530b8c1b4848d02c6093c493836f91e60c7409388cd05d204345e24369848a25144f38251091a0b8c44d815302c6093c2d282ff063a193422f817712c227044668927138625448c28f5f0cee1dbc34a87670c520dbc4df8fd7212a0ac40398bff1b0a01a4031836886df263c0bb84d3014a140c43f87c700c61e0c1b78c44928b1234171824f124e049c18a4791948a1e4424c8cdc8f2329146d08f068c9f09b413d44bd934e242c1f78e1885c7058c127825105fe123425e827d05860c5c171451d902a23348e689d285c706744b089c1119a23cc4a08459195641543b9821905c512f6246815302c6091412782ff05ba1e44327811f0242279c18b8945097a270c5718db10dbe23344dc894112a2116428e86450ee61dbc3b18751229244bc7ec85d5040223e448544bd84a23d940a984bc928b093c4f044bd849e192c25e88ff9ed647f2327c24f05ba0a9c17f8b7f062e193c8fe820d20e209c48228bfd10cf230403188668c9f193c6f1448d82a6226c47f848d091e3a9247fced509323a7244dc89b02c6093c47f831d124e29c417490f091ff226c0a9824f054e23fa49ec5cd0b7a373a47fcecf18a2364474f83c71f9d226e0a9889a865b3e0c8be832c91ab268c5248f0b08f63cfa44dcecf1db6124c74f47918b7a17340a98a6d1b9d13a647084ff12621744491432d865a0cac30e8ba488471e44694415384a2226c7b2819d084617340a98163048a199432e8def1a0a1b2c33d902309d229ba430c945110e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3e247ad43938726286a388c07322c240bc11846d5867a0d3c13790348d1b344c729817d197918a605a804488cf119c17c448d891a18a44a286948d132b4c1ec45679c462d322a3d17d08de11d43de826701fd0a7e150829f020240e21dfc53b0ca2387a123c201050e091a15cc75d077e0ae467544b78d821b5223bc03123c9104e6358bf8877f0ad415b8d2e85c70b8c631436f97ba2f842438be4853b03f414e4293872a12da0b2c1651801082e848801a83773fdc6a2826c835b1b841a4880b0ee606b4740416587960f3462940d180360344122824f0aca0de41bf840f0832010450a816504f6095c220887b1405059618b816311e9034600d80d1034a09440b284cf0376082c0ce8419242a1f645a9850f0d7616545d5420b8376006c10580d1049e0a4c46a8294809f2ec40278f6d23690a5618a84e917610a4e20c85168377059400d83d30cba082c06881a5049e094453685650b4a04248e480412242049c7c480f501ee3d740cd843f037609ec42f831d0826082430f8911122e41620b2c20b003603440d28245049e09440b284190526285414a879504f6095c220868d136a24443778ae706dd0cfe6948d9105763b6a14ac165003610641498a15041603440d28245049e0c54274827b04ae3b8c23b42938036159453681650b7e0dcc10580d1034a2cf418e85070ca90596105801b01a20694122824f04a229b42b285d30d76412c3c48013052606740b2879505460a842b38689067e0704564898882cb093c18a8165124d0a4e00d85650f12004c06885d30b2a412c35d820b048a093c1e282a31afd082e00d824501a2069418b827b0686093c1288a6d0aca151c16e87110cca197436685d3242a0dcc50a81e5077e0a54149854b0bda082a1dfc34323fa09a413383be8e230c5c122824f0a8e0b743c9801b01a2069428391fc8d1b20ec23b8f510e21151e122801b01a2069418b8163049e29b42b282ff0212472402085470982133c436883111f6187c4da8bb10ffa13e4430868c9227089c797454780361594536904b0b7e2c6c16180412392091406881a504f6093c128886d023e3d947ae80890a8e20c44fa850711f121b613d834303ca04940e8826723f91fee220827a8df30e442f7843c82cb09440ce824f062a13a40b28d29092e3b6a105c8f9019a082a0b2c24f11e213a4767408982ca0222356c6ad053d0cfe23a84fb1a823cc47948f2318fa1fec6d941e98b2a0cfc7c781e90d5b0d0417686cc81a3034413d43c5a24a3c4a0bac6f919b103462de85d1048a0944536801b0aca0d0c3718b1b15c60f146f786ad0cfe1a0459680d11d36412c3c483d3033a00440098987122607940ba814110d92b8e2e8801b0aca16f45368b1b06861acc2f9898904d2093c8724a03940611da56ed1c7003524be497891c94d329a424e84831a791c464ee871095a73dac8724ac981a63e346d2860e95373dac57e40d388822da40694a878c1e3e32537ca691e46122c6a04a699a863c9c2428f30906342bc0b488309493089c79a4a4598f636bc1138f248cab19543b24a379806110442a4a339e523cb42418f20945b004c513cb6f0a763dea24cc49d0931286e0678442925f24bc2268858941f16ac84c8ce6919f008406788ce9407277427449ff8b7a17345368df293c332947f344dd89ba195e32b83c10786324a47fc8ff0339272e8cb8e9080a7014c06b493d888622dc516491f82422b0c411491996320652274c4e9124d24266928ec7056638c2443c87f111a13e4443490782422eb247fc12901ee066a47ac87b0c3d235e6b38ca6919711cc30c82dc90e3208c5bf486f9c362e6a42fc31d0cba1d9242dc2e9233121566d68fa12301034e21f843d01a64832418d041215e14ec4cb47fd8982419224cc4991a3d1e8e697849b1d4906560e081b903291d961d9812915b203e417e432985d60bb419489ff03951b0e64982191bf91a7e113821b1839195e63483cf1e1d187e7618c4b044e362a28ec8491196112c46b4437886e0f62067c0cf16d5137679a8ef50792320a249c9dd08ba42a21e2c6c3144d0efe07e867081671b0c2c1401b849e006c1df80b304de0c6c18c86271ff502ce00d8663197e006c1df8663049e02cc47a83c488270c747bc827a878b0f7c4f0831d1f4232c2059c41304a2006c1df83c50b7e198c32d86610ac629b412782d11706011415387fd07be29b4122824f04a202cc6ce8cb1102a486467340b3848a093c19680b3066e47f2209c25100360efc1e285bf0cc60f7c127841311ea2b342498977141e2a1a249c6611406186c0938f5d187a09ec13491fc8827198c1ef865b0cc229b415382d10c6e2e0c2098d9d1962283c28e441387be367465891fd0b020cdc26e8bcc878b196c330873314061b321dfc01b0cc60f7c32b85d1003618ec331866114da0f1461d83ac82a70e645c6401b849e006c209869f02a6124c1df45e184ea0c721e2cb2b16820f1c1e28a1a82a71a7c2f084130036054c122824f0f460d3c3b2891d1a6e187c4788baf19611d961a78a6d201117ee0ec85fa8c3f187c7b887648d3f1784209801b02a6093c32e84930cca1a7c3d1834d04ea47bc19e91fd14da083c1068b6924223cec59b85310a76003c00c805109d60fb43fe8f7f062a246448d8a37123e112c42a469f8826006c8a581530d3e) (ReplayFast.packedGroup 6 0x6be05589fa806700cc0d785690bc906be0d780330ad229b4534819d1506070c14587890d461a7412a801100260cf40e684410476447c2a583370c76198c7804441838606743518255067a1a7453686d30bda409a0e6c033035e070c0ce86a314d20a2c12a85690f120044536819507ca22040e68dc10026209c007869d15060f7409a8815074d0cf630b861b223e099481341cd8ad23e34220860f204e185c88f41af806615a45369073008202dc286913106fe434c7ae8f650a56447c21381cd04aa16848cb8261067a0f4c0d791c315423c520d7c56900820dfc839850d151a06bc8ce90d6867b110c2c191c3035e411a0e6cfff00671ac492a862f209614cc020828b006609548bc86e5067a071c0e68f69223e03e44e98820867b1ac43178041031e1d0c19e81d1247a04a23a1d1790d624954145803304aa22047c686e50c5e063c075898904f60984872462fa2f200cc92a828b04aa065435888811f1a1b9431789fb131118be92a828b0c3d00ce358925505163f6c8bc868f02ee02ac0c985e5214a3eac2a685331fba2dd43e183d3087a26244ee84cf08de29144cf862f17e200cc641462f80523ec43a187d70c5e29224cfcdb7180a267c679438987120d224ebc5d1212124f649e8fe48c9f090c32746c18d82275a410c2631ed2208413d41c3838635d211cc2410471179605b80b10f110d7653686e522f2178c2f2835c8dcb1b943024aed833a09541d9823e95cf0de41bd85311b952b8e4fa81ca873f0e7c5884acd959a29fa569d161159b433c56048ad82420112194c3291159294e29a853114a52b262fc83c11769094e1ad8252958b08d47134abf86260d222dcc6690c0a191c32485b8953b23241898958916b226446c88b50ed31da45654a018c96280223dce5f1cc63a1423d8e8894fb0e1413d4a6f8962015a534c50d03390bc65a782a4818725cc0618904842b073c17882148337077c0cd811f0242274a52aca9505f928ee6938cd102fa3b3a50dc41d08361ac2501c0ad13f527fe348897893f7077c51d49f98aca006a0a0ca6914dd015e02b814093df12e44f749f5895a2b12355d1790d55278688f8ff293a72bd441149ad88f2123c79347338cda20dc31f415782ae26b41138221166635a232cca6d0ade32b22f7c65f0cb21b3457687330bde1a6c36944cd8d4e13324c3c6811469251605380ea8a0314047d9493998f2121c63a49319ca239642438e4a900f418c403492d9cfe32041148f32922315a43d548e39eee29ca10ecaff191e08746fd486f84d22c2a14fc617053d217e1598ede900f3d4c5ce47fd88c61ff478785571e191ff62a785511e210ec61d88c2f078230aa1d8c3cf078638fa15bcc33075e0adc1d8459d8aae16720eac1d303a9016e27a805b1a691af67528e2d0566347a355c6ab1fd232b225cc6bd09711f8e68082b31ba11b4620284ee8d771b3466d46ad8da21ef417e813b0fc519565f78a5516b50e4e0078019072502a61ae8b1b0151173e1e9843e8b7f39ec72e84811ced13ae326846682d700740b5823e81671b0405944bb9eca12ea083cb35020d13a610792112036353203fc23f010601fc471429b900e377a0f4cbed1a56089c675404f809e07a443085bf049e29b4331829b17060d0e1ee858123f90a6e12881e910c2172c00d8419048a093c2e885bf0b9e103c1b9804f053606743308a6d10822b34313902513f60d0c19e826f069a278487885d9236a273c4e94343959a185c128819d049e09ec1a1844110be186c3778d99136a09a427f90f085370b44566829b067a0d343fe8126853729b4168866104f60d0c30d82690caa0c72027c86103d2172c2df80d1069e173c5368b3f03d221842e5801b01a20c6c20c8251069a0cf41b987fd024e0c642e8834f04de103c127824507520f4c275829b062a3bdc1f9804e853713a44888a9b21e107a6430829b10de09dc0f4833d06363a9c4ff83dc83d321844378277003615941a7829b14da368c437827710c20d3c35d82450636006c2b291950ba607a4356824f238e35fa437c92d05362184127886f04e641241ee48f59e72378a437c65b0cc229b413d88f5068647cc437492d90c203442e2829b08ef16ec5368603167d0a6e430829b04ee006c2b28789001e09bc12783191b8d0a6e43086630535118623b881e853724b443080d10c0209cc2e28603049e197418b8461238e1e241e982dd001e083414d91a50a41232e8d288ca8d2b13ec87843698d2a0da2230c86101a209cc230492d90c2034430082730c06093c18e83410c9a41348e383d31aa5246636584f2916722cc49c4917841227e2450c8a1122e31fc1128c04922f08a41118db492272afc28948f594da3a9c13d85bd0d362a7246ac3911ad9233e1ec8b69042d21b62de8a7c90c3093c5e7485f9d8234946c58e31055e13a2399c7330cbe1964366484f924e24c427c892c907701046af46a598fa244c6d944cd8b7a1a9453e447f88fe1332329ca6d12310fb607b83ec8527194c14941538bde054a418c5a118311f5619e8c668db307d442741bd8db206f20ebc1d71a8d15de0f885768e5f00e4397433986721f523acc6e316f913ae4ee90e509d2249c5dd820d24222cdc53786c900a213aa2ecc75911e5175e2eb85d90f9d1ff67ae86a903391f661c988ce8f2720c429a90408ebb)) (q (ReplayFast.packedGroup 6 0x127c7d687870e460a9c01a811b00161c3c85d408d848237fa02ec08d00ba003246dced702fa33523f0c06311851f065e38ecc8f7309ec120826c8e6b0764428455d8aae1574751471d8a9e249238dcc57188a1ee4614470984f2006a380c24f04920b3469646cd87861fb222bcf770461092612682cd19362fb412480db1a4909261668c9b0482342c5f682cf0de60b046878d2b004a182c1108d0104921c1449942499f0a29cc12b8b691a420d5c2b98248886310346d543eb977a1d520bdcf9f07b105e618b87b280d7152c56d86cd0d5d012622b817d02f605e4012824f0482385476e8b4716963b5c039806b051610341258ec31d6e0ea406d87e1206248dc3828707086210bc7c587011d5a0fac5328ca100923b42035c0731d4215640e48ec280931f040a48735009201aa003c025022a1c7438d87090e02001c03547ad9a9e1e2400880130f5920de2ad8fb0810302040678406854320cc7d082a08f1706444fa8a248e5f20dc397435b86b6236a328c65122cd11fe1dd847e839b17440e646b780a21ada179c2ff05e515e62e289f8837b15e40de43418682284a2a3c3410a8d119e5c984668ecb1e2c507401f803e1d92249c2a7092529fe2ac8bb4868b29b41a2481d94da32b22f5c1c10bd50ed61da8e6b076e31021dac3b5079e30e23a1c48317e5121667c874319fe12146df47438906127467a41cd839a172400d85cd20960a2c0e181e9131e23bc08788c8839b073402782750bea093c5d145f5917228c445841cd8e86093c2e4881d0b9a16f40e68bf88b27164c2fa49bb9376260a53ec31323b506860ed9083034129362b8801a9493013c92b49d789ee109c4d249a1863609ea4baccb11bc52576375827a92b725d44c7492b92561b8436f89a09257256c36e895c8b4740ac41685a28de71bcc6ad8a491a76350c2ac892b17ee1fb43c3870f149a33fc1268ca3201a275a526cbf7044e356240fd0df1f3a207a492c5f9124a2b52524cbf71ab229241148d1c94930bfc1138cff1f263e7a522d0cf1f71275e1208d0c8de72fdc6ac82270de5267e06d894e92570f046ac49258ae62ae2379c24f19fd112602686f322b9107e20f829a87172164224892482473e2c378804d085e048c1c548db83da46aa17bcd4505ed21b60c986b0907338ec3488e36855b392c71682ad1d4920de12691a4906b090c85e826f047d20a672c8e530d22395a413c2c723a5126e24d8035154e046a410cccb19b2335465b8b8b196914864838b9486531484194481f805e24ca40cc82d19091fbe2c78fc31f711f1e2fc8a6283a7074c724429185220efa3d8c04f14c11d0e2e4820a8e3f013c848462f94da18ec371886d14c1179603481db0dc2161c8db8abe8b631b8c677452b8cfa4322282d02b105a15aa269c56910e9125624f882888f7193477f445d862e0f9a220c40f06f110265b28d32878f172c00d4009804e036c577870b0e0e1c7c38080090229000e0a48495078e000a1aec4111f3508ee17981c304763a4c1ae8c43044e09346c0435d8066070c179823b1cce331c0188e9302ee0d743c3870f14fe382c1208d81044e310a1aec2f3038600cc11d8e67195e3a4c1b583c11cfd08ee17980331c960bcc347823b06ba10241268243088217e46bc8037138a163c70244418b621f943c28a8b1aed1026179803316e10d761798e5484770bcc0e18caf06ba1104019868f02ee08ec6628031067a39d45698e09110247840ce8e8f08121e0c3e3845d08561ec222ece8f0d1e05dc269850488132c9c54884811d0e453433f86d284770bcc0e18caf088200cc347823b04aa10245ec87ef149a32ca204c68f02ee00c420485b3138a1f941e4870d14fe307a204c1770b16380c2c78c1f079211840368fff1b8229a4204423b85e6070c657868f02ee08ec2d987e50f0a2a2422e833d17b111761ae844105e6070c65780330d1e179444085a1010e47847ae819d08561174546840884770bcc0e18caf06ba110411d80330d1e162c2c6847b0bca22048f08f5d033a10ac1d9852b08ba2a322f2ccc11cda0f042fc8835103d14ae21584091ce511ee2c6858b06ba1104179823b038600cc34784f723c23d740ce842b0766117454684091cde39b424084cc88bb115c30a845d22b2377222ecbd1229a39ba1aec44105e6070c019868f08ba3a347308e8b0ab2338c2958cc306ba067486b847b099a39e2295c03305e6117473081c31d1a1564745824d048635ec70380370b1e2b2473c44cd8ab20f042fc881888bb070c22e90d3106d117628688370c963ce2220c1c3073f1b0477f435d8d1e05dc19e8e7111022b34703433d80ea2b5c86790ba866f0ecc82742f385e608ec1a9830285e708ec0e18a6d0dc6193433486390c6a0bcc340867d0d3a2b6c19e8209066e0ecc22e8fff11b602c4576433d8c9a3e647b287b2866f415c1ae8a7c85e71b8c32686690c6a18e40e18fe110720d0411d803314da1abc0e7850d15e617b4307918d066e24ac19e826b21aa0bcc1f391c100324832179c2f3073e02c405188da873f29b42338255007e2a0a19ec7b302762c5a19bc4cf0a023ed41cf423b838629820e6c6e31e0a37e20e1c5c9038600cc00d8353015316f42e68a6d0dc637e434d80a904f5070e0ef80ab21ee1724019801b14da1332019c0330ba2471c01989d7009e) (ReplayFast.packedGroup 6 0x2476f8a890f0e1c3c02e4003801a0a9c380800700060124127855d006a002c0168e98801b0a9c380800700060124127855d006a002c7508049054e1c0400380090006093c2ae80350016182c74c80db0bf2088422a8de10f3a04543ad8e97001a201201ac0490012001c1278701054e3a8c3058ec50786479a001c0030516001c38082a7201e47bc58e402d8012000c1d483cf06fa3a82005c49f005a2a42004c00300120df462282cf18ae1c041538007093e093c2ae802d1f590026001828b059e0ea416082cd054e2e02003c2c1059e38f4001824f0e020a9c0038e3b00be002471c849f006a155c1b687830fae38c441c800a811b45e437240078582001c001805f851638b2024c04300063e1a004c365076200247214007800e0b041678e3d0e02127c001804912d600261b280088093390c61783c312d500261e483b11859001e16082cf1c7a1c0424f824f08c600d400182a7075212543be87870f061ea439187d70012001a005c5f9023900260789201035614547d240078e020b041678e3d075212543be86f106ca0f641ef8003049e001c7238c311c8a002c00488a30442374a004c471003a0d9a003c70105820b3c71e836507b2127c0018e39185238c42fc822113223e8c6e8400385820a9c380800307520024003824f059e118c02f8049185238e41b283d91c6208846e88b690482095c6ff8d9b049a32da02fc2a7059e0b04380824f000e002400183a91c76118c024c809093e00b63c187d722a1002e25184ab22ba3902003c24d0e02002c1278c55058238ec0778009000e127427b82a70512335c76280db13c5002e12782cf000e13dc35880090e02127416082cd054e1a44126819d11ee05f446d8cb70c1620443f98faf1f92333a003c24d0012093c38082a7000e002c62988db1d42335476e840d0aae3b0c75b917500921c2c67b8eca801b0b847b5400b800e017c001800d188a002c664400d80121544001870105820a9c0168cb717b6334c66780ef081a17e4666800d1f7500b60048003049e1c0416082cd054e02340168c51081a3122016c09301b60884016840d0482222c7078aeb012b433c806402d805a38dc6f280ef012a0f4c492409587ba28ec7b582e10f7d024e760840d1d650236016855101260f4c04680950122046c71840959852312c8b98abd15a9024e2c683590aa2024c6148c4b188e07b43058fc4812701d42c68359005a15440488e311d5207b4077860b160902462fc8090811b3afc08c8c4e80bf002400183a9049e1c0416082891c763a8c66b8c55081a00b47628eb901b601d404a87050e16048c3eb8eaf22e60f4c769400780be0024001824f0e020b041538007196e2f6c66b8cd519a603bc2068ccf199a2b54006c7dd0fca1bc439087cb1efa332c1e98cd0800f002400183a9049e1c0416082a7000e3b6471d8c55081a03bc7628eb901b6278c04b8075092e1c140918ed307a63aba003c00900060ea42ab8007081a314476b8ec115de17e4383870f0dea1f9c2c4852915d5001e380802d00060ea416082a7001a3b0c71c8c531d6e036c0778075000e024c0a487051da2048c1e98eac801b00242ab8701005a000c16082a7011a05d41e98a57069617e46258e311d663aa40f680ef0c1600321a5c241111616bc4b287e482eb00242ab8701005a093c6278ebf1d6a04667b7809181b62962046c0090e020b04153849713e21f943fb91731c622b54717400d8b1a01d42b9800d0e75017e6648ea1049e3a8c622800300170f6474c82211bc22da412b8d9b04823832004c2cf00163a941678701049e002400587fd049a000c1d488090f0e1c3c66c805d941e3b1a005c24f059e3b8412682cf1dbe153c00587010012009c66c817d1db6103476381751d7617e452c400b859e093466c87010012009c1608e3d01de000c1d482a702ea001c0a48ed507a63ac41ab804d13d227e2004c2cf18ad000e12582a7059a1c0402e800300160b047168091011a3a642fc8119140603bc8f78027201e0904577800901b63834382805f10260d2a08cd1ef00063a6402e88ed201e09e406d884c8123000c1258c44811b000c127824b1d45002e001824b1d41000e02e8701058202347d687870e461dec71c8701011a01747d687870e461dec153849f006a3e943be824f059e118c1b2835505820b348f78c291c7638cc00182211c6a2944005824114ce23a405b8820811b093c16784630e020d9402e82c1059a0a9c71e84dd01de202457b849b0efa1e1c378870f1a723b7c62b8423104a3b341108deb0482299c70b8eb1201a1f2c66c84151d7501761258091054e0b3416782c10e02093c12689f500ba023408c411d823a16b2046c7fd078220243c187d7011a336465b849f22a102361e088090f0e1c3c0468a0fa01a27e61208e16811b0f0424f88090f061f5c3c3870f201a4544046411987822e0202ecc4b006a0d5454483c90f0e1c3c6678e311d8e07b4077811900ba09044998e1093eb314c76183c3170d24967558357009a27a41208e128513335c0be8ed8823703bc8c440918122403a08ac5f903da0452048c24f059e1ff438082c1054e3a648f78c451c5a3a8c7528ea101b607b4077860b0bf208846f080911d2e04562b982411c1a0d5c3f740919ed6300c170842d05110036391870f022a0244006400b8e02))) (q (q (ReplayFast.packedGroup 6 0x95478b875880d715a430b81f50d961a7433f86810d362b6c03582a30722004c00e899b084e3dd2058c1c301610e665368af285433dd400989de851329b42f640b18162198c11d40b18162435412186e31fc202c488f917d0c7618d415090c70a1a1a04536863905123d9c8d1904b162a2c2484683df075a25ba144c6e31fc202c488f917d0c7618d415090c70a1a435444081670d0229b431c868f02ee2c7c11d85c50eb22c24579813515c20f7c65f8288816302c411d428999620e62058c65b14da18d431c863b0dc60a2405885ed04de073c0fc831d0d3a08241ce40b1851218ec0588fff076609542cf823e81630a2401980b10cc61b8c7f08a6d0c6a18e43478177033a29a434e85c516122bcc8c689fb073326247958cdf1e360cf47774289806602dc05580b10cc6313c1ef8cbf117d02c6331865b14da18e431d80b105121a7456d839904de0c74104839d016e093447a439d833a3d948ee82fc87330a2437180b1073207848668f3887331a7431d839904f61df40ce8fff076614aa1ccc69d0c76077c82b80ab066e432a144c6e301621abc2868f388163198c32d86e31fc229b431a80b116122f34688803307bd02c633186350dc63f8432d8bcd0c7618e4536873705120c740e781f90d3a0e641ce827504de0cdc06b8607016212ea39bcbcd027e2db47d085ed22fa073c45d82fc8003000439b41b3800206ca37fc0010dfd1e2e00087d28eb3167c3ac4783849a3d7224cc4990f451df6128900681271a6c049477b85d22eea3a9c32906291d0e1e990b08e7703ec1239096888315a4220428787a60a1a399c1e905be0c5c38443eb87d61ffa391c3e706051c86326875285f3077c0558a6d05f209d4535830285f309d439188b90e461934390827116d202ac0ef82ff014a27ec07591cd0766468c35b850105f21b64298853b008228643994723815629d2390c2ff01563022237c3e90c35048e03a812287070e0c2374717a4363f322f9c6cb0f763e322d9c04f0ba2082a2c6c0c110150476093811c8a5b126c1ed4363919a0d8c479430986122332222c5630b9104e632585f31faa0e3c22281390a5a2e622c1c5b31582163470e406ba1a6160c0354713a03a1bcc3a18bf4823b04340ba406b823a01aa049c11d01251c2e08e878a8e1304744874521823a1482383c11d17291c0608e88188df7047437d4505823a14120cdc11d03350ca608e832885e3047417846f1823a2d5a10ac11d04291b4e08e89d28bdf04742f746c7823a21ba14ec11d05391aee08e86ba89d30474274407f823a01fa362c11d1f2d1ace08e891e8c33047430c46a9823a241a342c11d10e119c608e89cc8caf04744114633823a2e42316c11d1449188608e8c6e8c3704747c040fd823a03f22ccc11d0b31167e08e859e8ad704742b54607823a1b12301c11d1735176608e8ab28b93047458945c5823a2a622e1c11d152516ee08e8b368b5b04745054563823a23922aec11d109500ee08e803a826b047409a4551823a1b4a296c11d0d8d149608e86b288d704742354515823a1aa226ec11d0ce1132608e8632898f047431644c3823a186a25bc11d0a5912a608e852481ff047407f41f9823a07e20e8c11d03a1073e08e81ce839704740e543b599620ed426484c713710ed626188d286d30ed455742e386d2137417183cf07923bb438b44a5823a2b8a251c11d030e31640c6803a89370f7443a44958bb244b44e789be891b04240f4446d96d248343ed42dd823a468c06b86a8829f09440a781950782093c300827304f2013c2e59049088603920a7c11d078218041398251048a09e402785c50b76172c53682771fa6053c58d85c301ca1f142218b69042e0b7418e8f630766007c23687bb00263e0c7d38f6511390b7608e8279009e17142e58fd304e6053c30085bb04a2180c12783c101ca110c5b482170f8a29b458d82a7023e0b4418b86c705ba29bc4118ffd0a96181c24a865714522b3c246914e892b12344b5446385de47f20a7c279009e17142e58fd30782093c300827304a209142e485bb03723d740728463023a17242e5850f04f2013c2e285bb14da2c6c16e85c309a231b43418399029d11de06991fc88c704740c486030c0229b45c4861b0a1e2b7c58d88ad05a2170c10b84e108ce2cda1e0c24f0c3d03960728b0e876318940f440b1823a07840588ae486cf05dc1b388c7112a229a1b3c10d021e248216ec5c508ed0b6678a8a868493000c52981fe83d30b7400182d882eb07a469583671a5a05d468f82491a2608a45f6424984923e7a0bac3671a5a349469583b1193605d43c08faf0efe1bd42fc83c10ab21c4a1d8cd2b06ce34b469285f9078215641268ceb15161e047d78fb90486342a0b5ca6d0a9608fc342816a86db288c2e5887a86cf093c0f443598e12013a1aac041007210aa1a5cdcd202e37b2167c425059b3e7c12a42c18be609ea144c1e106390a1e3d5853522b10a0625488dc8233129408c41ed881a1eb20d5ca07050227a20bac5530f4904764fb8b4904420a1a08dc58f14fd04663c7915a822b07c457985e9077e3252049c56310ae2bcc369405f8c42297202ec4cf07b901263749092806b000c7cf402d819e10fa006c6170f69002e25b8ce6800f22fc03380691089000e00182cf000e00261268cd8800f0b3c00180491d4a) (ReplayFast.packedGroup 6 0x3dd41b0916922de050429885330d6e3f7421f80b9031a306c10780491312187a05cc1cb07d2061c05c40fd815601e205ccb0703d101ee14588a1007a45bc7ba840914da00f48b4853300b63f741b0828b1eea050403c82df023e00b44c48079013a03a4536828b007a3dd40a082df030e31642b18bf880f30a2c03c803d1eea05a203cc103007a090c06e80b904a201e485291691eea173c29a805b00fa1ac403d89a50d4a262413b81e480f71ac405c807900f61b1438380fd0662486c4c489a51d81040e02d80e901ce00f403e88ef11923dd408184fb0de2263c2428713021e089c6aa4141807a45a429881690282063407f85148283016c8528361028201741c1414180fa050402d91690a663f74852807d02d228bc2e7916f0d6214d40b6884f176105b651789c705720c5423780e90486262490d91250dee47f20b4c12700fa45bc02d8103028205b43898169090a00a48b786b122d214cc7ee854d134a3ec43a08faf02e205d42458ec882e33d2478f8ad51e8d05a6358816882db1ac44938169934a0cfa0a0c9dd02822482081d1690a6a0e0c23a84ad152e040c2ae407d80b601f42884081854e1d4c15c407d80b600cc287405b80b602ac0408fa90a620a2c03e80ff8d6e47f2067c26721c901f603e80810516016c0c9803d1eea3eac0c882431f0618b407e870b1f5214dc40d80cf01fd03f616f81e901fa0bac15240ff81462b6418e8a2a80fb03fc0408fa90a660d8403e840720062de207fc08100b618b401e82431f0606440c98fa90a6e14cc7d58f7505160d84067807d080e2b642218709178635fa067c0811f56016c385803d031606447d4853121ea0a2c85285cf1036486c4c480a304de15dc872405b81023ea429b8fab21ea00f47ba805b22ee02e406e817100f2033c2528a3e819f145c8bc86c10faa079202dc03d0102033c7d485370a6614c47d58f7505160d8413c80ff02d206fc2f5852f09be13940b9827104ea016c10785431836170c2be8ba282d30204145803d1eea3ea429880cf01fe03a429b81690ac6029a0b4c0811f56157401e80cf04863ea429b8f75051603a4073809f04ea3e0c56c870902d103fe07480e7003203fc0b680fd129a09d4109816983d20c745fc40cf824a0fb434c80f50ab9020601e81990102049407a80f70aba2a5a040c199209614dc29a85330a620a2c1b090a5238e00f40b4818d0582028c1bb873b01f6129406780812116486c4c490e486ef05a452386d10d96448c1c98522858305a407380e9013a12945238d650da10666121824d1f06066407380e9007a45a47ba85350e66186c6bf419984863e0c536824d04a200f41b081990dfa0b048bb80b902e22ecc54f80790c3a486c7ba84a503ca26241a684931abe248a160d0a506c2066437e82431f060934128803d11f6422c35f86cb0c3a486c7ba898909260174465892283330d8403e80dd116e28bc0cc81e11e9a14cc203893d20060b021b0c3d321220f4c1bc836106ee3d04644837d044e36f21bbc3d306ed0de61e984ab15cd0d861e9836106ee0de4298837b001e0e942558ebc86c30f4c1be8361214a0de41bd8377243a2f4c298800f074a12ac2c1858b1952301c6dd80db0bf225c413c88648b070f4c1bd800f06f214c41d284ab06fa48748528bd306ee0d842c1858b8b16089c2fc821b17e6352c60b838713ca30922c5cce11a92321c7a180db057608640258df700e60e1c7144583980e0f3c6dd457d85461c8a2b0cddb1afa086461f452da13211cc0f4452b935a3c8c23e8f308a4f448c4e545259d8a1a4476044fd9a2a2fac68c85270a4a346c113854f19d2090427e8a451a11149e2fc8d1b0a4b093c29241c980e615840e44525844e33a2227c7a1089d073e35081ce89fb09341208c99201a342226ec1e122210e6e31586f285cf080c3ff86b905cd044e1cd8113112512ee13880dc85ef3ecc1d3857d05ed11ee23d8302812729b477f80930d8112e60e190d2880b1a7435181ce87b70f7c145830681272ca42db85c10a76024c6fc43c5963614921dac27914910eb60278378873b221456a4113821e044c452439b821e044446f438b809e095208cc57302310dae00b8df486973fc4202432587b615a429642ed831a1cba0fac669145619345dd41c189ba07a20b7ca210639040642884fd111901ae1c5891c808b1b8c0588d04804709d40358279058a18e400d831d05d601140118013020207fc2ae825480470b1402287950c2e18e432d831d05d2198c29382eb00d609e400d86e3016207d434791c1063e1a041988f83039e1abc0da81c102de183c192858b004602bc1e24023824e09540ff800f00460f7c84683ad196225dc1cd89c518c20bb46f843258c1e290c293868f24260f6c1d68807004632c41d683db024e25dc1cd91ed0b061f743f28f850f0a0dac630834b05db08847814045858a185c31c831d05d209c405881270dc601ac0fa82410b3e090c2a58045052e47043408af9026a406214bc01d052e08fa035c2c50dc6198c18e806b05d20bb41628f9f0ad2185c0fa837f001e004c8e08681039e183c2ec84b9076a378a035c2e9058a3e7c2b48617016201ac0da81c10c360ca41928f83073a47847d48254873b1a9c2e8869480d70ba417582ed058a3e7c2b4861703ea157403581cf073a174435d8ae0873b)) (q (ReplayFast.packedGroup 6 0x1bac64b4015802a218209acf6b17f100561ac81cd06b204d40c58035048a280c20c80151f0612545d8401584f20d6411283dd002a00d409a818b04ea06940578a03083247f4267866504e22fa41b98295063a13a429684ee852b0c5c1748294844b0d6401a83e323f904d61ac801504e2174401a8579238e1e2400791fd041a28c41748d7e802b005433183dc802b00541ac8a6d0d361a841e981351bad005600a800314da198c1a18602802b09e400d86631082069413a8507002a0c72111cbd5044a088c5f1424981f244820fcc0030492003c51641ef85b235b20b7c6c31ad10356447890a81672b2c5cb9084814f030437f80a70bb6112c21a85ff1fa2129c1e540a78c12155c4c58fbb0bbe1f743c587a90c861192051c0b10e2d00561ef8015013f00d48fe401587be00540f7809f014e3e7a04fc3e307b900561ef83dd07c6028c6048015013e1c8200ac015007a0dd48e682fa814709c41fb83dd07be14e429985410a8a02cc051800f007a0e9c7c885a107f502ce29c83fe81470f741f18720813b12e4058845e80af1494763403b8076063401c888900ae48f45c286eb22ae145409491a3049a20cc04e80b10c4e196c10980a307be32fc4ba40a3922215a419281f9074d02760c6803900ae1bac01d824d030e22245c28667088a47f202bc33f0072222401d8a6d030e063404e85310a7219248008b3f0146015c26380b3094616040b740b38a764104298818d030e29b40c983dd0166126c65f85630f2232c462c88f11235015e0e380f50a2a0c5c20380570ac602ca051ca6d16ce29b40c680390145027601d8a6d031a00e404e8b6701470c0426388150946455a04ec0ab013a09ec126803b067e1e5c0c68187013a00e44448a6d03260d1406a8ff707ba21ec85480a2868b072c592864e8147033458c80fb0146249a19fc18d00720b4405886270cb6145418e86b7003d028e2958a32813b00e40c6809d0a2a04a419f82510719027601d82d104a233c201dc03b01ce00ec536809d0326061c89d805b06ee00e41d584a3143100ee0c3818d0cc6094412680b700b615bc051886d0cca00e4444837714da064c268846f094600ec8ab8515068a4234368837b05ba170c406901a868b29b41c884391b5203541a2843f089d11be1bb84d1016e119e02d83d8889f268c8fe444984ce2da21bbc4cf015602dc2248039014629b41bb8a01094604a43328b6704a206340c381cb067e18121bbca6d01462d9c12880ab016e09340c68187039600e407d91570e76033433289a11a7e0dda224c3d5049a187a1bbc4ad09563d141bb90e4874b2d541d242b384aa053c00d400980120acc0ba444382ea217c71c443f8f2623ea21ecdd51caa088461a43b794da1ba41289004835b0c4c0d6407d883601f2091c3b7024510ee18985e486cf14c41b3436b801e0daa19fc279067d10261378b68880f148428a41eb83d61fba1edca6d0d550f2e1ab84488747154c5644393869a1b520d6c1db03590de61e5871c83430c3c0d0419b83362c7a1b3c53b11a90c466c289fd1b250b6e0ef80cb015603aa144c28911dd0a86477812706cd0a2609383a283c7010438341af880e0eb4188828b039a078c336882d128617c457090731eea0e3400a828904ea06bc1f1851712b6029c4588560851320b44c483db15463ce20f1c3ad099e0d8402d840706220a2c0e68bf914da078c2b490731eea18dc32f82a1001e004452d82db239a2fa440782890aa209c431d820d1fce263480d92170da10a26144920c85b726243079123088609ec0dc8fe283c70a2c1d6836114da2fe420381cd16aa28ac1c681e313120e4c891895d0ad5078e1d6828b17f2133c02d82db0a621adc07581df03c623bc54e837885b72d541d68311131e28ac1458bf9099e1e24825800f05b615ac23986e30dd606bc54e851712b62aaa203c28b11410c46145892306220104839875c8623263c4648923022213f4464831112450d9e1b384fc875b0f941be921d05720b7c49141cd839a09e438f41cd8aca0eb4128824f04e242442b283a9039a2fa470d85d3034a16548e38789163e003c7f385172136269487843eb84060faa0c5d1c9031507e621d8a6d098607e431f43f1891e27fa016ca6d00590fb609383e981621cb21d5c12703be14521d2c6e90b710e662b4861707310e8e1b381748707004400b83b30755021689e808503950dee1d184cf074d0de613c88c90982263c13a810f12b226744ca81330e550dde1ea899314450cfe2f485e712510cc65b4921108850bb621e802d01f236a2160ca9508cd0ad622589c885571bbc087851c854b0fc47bf41f182ea463c15a82ab1ae1073e7fc827504de07c437385cd0b7a073c107859315b62cba0e7c57b0afe073c2d98efe839f1a6c0e7428f84de08fc1c54199836e071c7b287068317013c128818b078e29b401a8279034a062c1b98be904e244ec0938b7f21322ecc24a8317041a43c20c5c27915b905e642e887e82e31ecc181416d824e13f4089c1131df905a6093889109f905062b382611c4d04ee227878c814f05e409d828f014e4732081c2ed04a903f6093817481bb03e41619120817326cc829890c80f713b452380dc80f30ba44a6405b80f20a2c03d807d00b6271c8258531164a47f202dc05b051647f202dc05b01fa01ec1458079007a) (ReplayFast.packedGroup 6 0x11344bb822506aa008407a84af137204cc0a640b3821206b2047c927019e258443f804f12a2270c030808f1381029e5bb827e811f2ac43b887e90ede1d9c33b8175011e370c4df898f0a122852047c6e10d2e13dc50a898e80c323cc030892700f304744664061819e25844e0804f12a221fc479907d0ede1d9c3bb87150e62056c0ee882b105e29b403c89c30cee42cc89a898f04fa023c34986b5030a05fc4d389bf09ee042407783ef03d2189431e86370302183c2d38061089a441437e897707221a0a047c8f3009e25440678961138221fc83e876f0ece01e44e1913504fa42cc117898f0cee1dc43f481dd14da022c0538aad0bfa060427b849502fa269c312808f02ea0fbc16b803f09d6058a053c08b11e6013c4a880cf12c2270483e876f0ece01e44e1913504fa42cc1178777131e19dc15387710fd21e6c53685a50b52169c12a800303fa07ec13d825714e61d343eb9151140a26fc05383ef0582058a030c6e101c22ba406f80bb017a08c4030874e814f2704370833510fe20ac4178d99134e176c34980c120d21e2c039860d0865023e479907d0ede1d9c4e190b3045e263c89a82a70ee21fa40ad81dd062e000c0478941119a26fc24a81d700c60a14502810b229e302a047c76f0ea21ddc38a87730ec60bfc18b8941119a04c403182e7066212f203cc0cf12c22704027895111e641f43b787670eee1cc44c7863b02b6174490f8a3909ee19cc83083590641013e06781b300f2013c04789c30d02089451c408f90fe25844e088f315961dd43f587710fd21dbc3a887770f361db438a87310d1e0c7c37081dd066a20ac09c8f83137e1254289815d0166135c35a81f9140a19d4709818300ee03c404780a71001013e03c88cd0366033c43f89611382013c4ed876f0ea2263c09c80b7224a279c12a86c90d7e000c1648668827308bc11a9015121501e6067827b1382033c4b086e110fe23340ec88cd019e258409c813d0266270443f8079021b13040aa4079919a033c4b08927061e04e409e813313821b8443f83890ee61ca411a8b4d040e0534084810d11e6059c8df832d101a40ac03c8a26827b23340d989b90406133c87f4139846a06cc0dc89b9099e233410184af02720e3c0df813d13de0cca101c9c1019e2584370887f03b336642c689a6837323344a081311382033c4b086e110fe249c18783890ee61d8c3b78645221e06e44798063034106e613e89610dc20cd488f89c30372292c4df41b98cea1e2c2ed8ac5134d06ce4bb89c1019e2584370887f03ba2aa436d890b134e0d0c100843b1199033e1b681d911e6080c18d887f119a033c3758a6d13820cec2ee80bf06163cdc4e1898f246225dc0dc8951036619bc4dc41b98bba08b4375831b1fc606e40da828d0d0e25042fd866904fe18f40f7430b84060c6c31741b38cee056c0998339036625043b58c9f170908b6320864d0c9625048c8830b07d5080e0ec812710fe23344798927021a080c08682ff063225040988374840738ac27e41d990fe076491e88cd1382249c137804f0c26242c0318e2b128202fc1018ad10bf61d5413f874900a208b411585f910ed07664e08977119a028c79b81d924620db21bac14d0e4a1d443b082e706db09bc485435984fa12321a2c127107a13f219ec0b124a90b0e536853c84a3000c12a420b858618ca0fcc0b309ae13546e441e7821e05d20eac2e907e506461a681e480370f04112801a81a300ec093401b81a2006c1e385cb006a103c23b887a81a3006c1ea827701a2093c8fe8fa3136e25ba068c191003642442e580d08323110400d81cd0b961fec1b6401b84f2006c0c881cf806a187a0c8c015032209e400d8419149a2fa489d85d1081e15e41228be9006a09e43d581cf09e61b2c54089af02ea236c82a82271955073e13c80d9176246d449a8e5b0b0e01a42238c7717c6303440f8c268323005413c820a819f075439a40a994da02a42e885bd0b9a37e438085ef039d028e0e1809d8146033c04e80b10dc63f848bc8a350d62184433d86671456000c0c8827b048207e426881e7063907e600181b9031e09b40fc89091245079e19b85470f762c445b0800712de079c6408c8318fe31cc63d85870b0a262a0c8c0cf016228d45158003049a18441be86b1013a05dc347834d07061eec0038c8117be317419e8c72819f02c406786c110da1b8c68380a3013a29b422f8eff146a1ac433d84d1092606444d086530d6608dc12a419181621ac42868922819f033c0a7c0b10f85033e06782ff01620e7a067c09d0162033c16f89ed124e00cc49b40cf816202744ee814f0a1a033c491865d029e142c051850d01621b8c683809d146226840f484d1150605048b684bf04aa470c5b090e4819f0274051814f0a1a02c43718d0716f6064432c853b124626840678732829f02c435840a394da028c05883750c020232051c14f014502760588359013a14341a2409d94da03942f38377014609442e085b7013a3d742d6846909a10dde07285e714da0dd637285c10b6e0f121acd25507a90d162e380a2868708d45a6433f88ce0f72198c44b1fa10c06433806900ce211a028c20d00a20cc2162c2c502090a8645c82a085f70d3419442d983c2137401d9036856b191c31142998a820a6411f4295a2be2bba112c015009d069615a89aa8317)))) (q (q (q (ReplayFast.packedGroup 6 0x1bc038874502860514000870d0eae025c12c810f121503b61538d5701c2421a074c09b1b25039e03b8d9304fe3b7462980251d860364039858f1dca366c0258bcf23fa0c7c12b82a716d2216c7568e3906ae01340d540778056314c01280d9006a395403b8bcb04820f8c70a8ead14f224cc026870280ef00ac62980351caa051c0ba856d02963b443d583d31d5a01341ab8043004a036417c8241024a385407689e88057314c03b8ea11d860f0c015801512dd00ae750802b1d860f0c03b8edd20221e1c38782851b2608646f38bcf02b2359c0b38e15201a33542f080e701d20ba41778d570aba00e40c384b682cf0e1c1ec8166850b3a847b98ec303630f0c01590110f0e1c3c15140779d423b0c03b8de718a647bc01582191b26093c76e90110f0e1c3c160407798a63b0c1428eb7052a0b3c75083c3143e3b741228e150b2201dc0d882dc859f10b42178c031d590a5614a8c52850b3a8476182cf19aa0a1476e82451c2a314c0e482dd849e364a167c417050a3b7214acea100563b0c1e1801507b23b7480887870e1e02bc7618cd5201a0e1c70a4285a3de3b0c7508c53005640443bf879f0f0e1c3c06c82cf050a0a52167cc531d8647f4160c24d19aa0a8e80682998482385214acc531d423b0c8f7802b20221e1c38785a5015e3354212900d1c2a09041308d93179e369c13a8159210d0a16216845084ff006c5e740dd96d229e204dcc5323fa2f3c76e8ec304fe010406e809b16d20e1c76f82571c2a42c416890730e86366c59e85070822335213fcc5300523b7476191ef1d4240443c3870f02b2049c0bb803b15de33520acc2a71acd026e629802923fa2f3c76e8ec301ba2da41c38ff504ae385471c8d9b0562335413f883709761cf404d8eb681bb0104629802923fa2f3c7618ead01ba05643c48531164a1adc342865704260c5c09341599dba106c2068cd5133e3ada06ecbcf00363b7453c836501c601045d880dd1da20f7485886b107e23b7a06ecbb118a63ab40268029179e006c76e82ff23fa010408484c10cc603743588edf1c721a44158827f16fe426409289d51d9603d424184bf11ee100c46889bd0fe21fe4099835b0e8e056483a872684ff00a400d8edd02ee00ec66a8295106d09765e7803b003647f4020836514da1adc7ae82670a6216042bd838103720e34071827b01b2097413f822700523b7475b8cd5129e3ab213fcc5718aa30a45ed8c490562108212ecd931b2a329c6c3839d1b1108d62868a14845b073c5e04223839e0e320c1c183127d081601d8798823b187c126811c83f329fc29489fc823b088c0fc82730bee333c1028f9f1d32085c120803116d226dc53f858f0239088e0fc81cf125908160fc8203839e3fba0fcc1cf1d8a00d474c8ccf006217dc1208e110b1e47bc53f4049839e01220eec1cf04a907661d982dc83af245407141cf803621820dcc65b0cc215a420284c30e5a189c2a54185925e038a053d12300a1004600e8011014d060e24f84871a7905563e08174826f187c09b824b02aa093c12080d91d3206048f7818282ab09346c580af189604dc071822706ca09c413a818507c626140aa418583ee47c209bc185049a04da0c2c185026f04dc1388c6b21c906ce2b4812707da0ecc0d1823e830b038c1208184835b00fc81680f90da5061600a8181075203640c1ce1109ce333a0c0c5590aa63cca0bfc2511741059e8f7896e8227044c0ba4161824e13f40afc06106c505766648a1111ad056e13c88c312ae24144c0897304ba11620aac2791192240c4aa89710bba28f20a7cd5f024d053607d8397207904f620d81930a2d04e618e91cd05f904de0e7810a823b047470241318532399415140e381c6042a08ece250452308a086d01b0aa1042e6258ec30452393a077cdd923ee305410f8c7e81c7073c74c40e185d20d341a783f281bf2d5464b861881830c4c41440bd854e167205dc223074102ce088839a814f08dc47c409991b2018c44640619f7a043c08888e0809f06dc0e38137128901165368ac28043013c4a88045137e058433c80610042028c1d480b102ee270406789610dc221fc0ee907b0ede1d9c190827d119a0bcc03181c30066053c260871b20bd0116010804500c100860308177009e25444e080cf12c21b8443f81dd138619dc55887770ee21c543cd87e9119a00840d481a702c2057c4df80b3131e142405e80bb0c4a060434b85a50a06029c3e480e101c61c3c0128098817b006c05390e2817702ec5f38ab707c235444d340bb821a19aa059c6e10116018c847402180c20084047c0b7131d008602789511386033c4b0887f15621dbc3b3913304fa00843b9872900c227040478109016623347b2845d12820c24098814c8167254433b8ab10ede1d9c1919133054e1dc43f487510eee1db4370882b105e13dc8a290291f6e263c2d3860b0c6214243f884d91f0a175c3e787cd040a1ffa047c96110fe2ac43b78767226609f43b887e90cee27040ce84f7076240a2010c927009e01844a888cd011e008401d87d101f203d418283e712810086067896110fe013c4a889c315621dc43f4876f0ece1ddc3b6806113821b844c7802109ee14248a284d9137e16941f09095045e0b3a010c8cd011e0ecc8d180cf12c2270c43f8a6d13820424493830f15621dcc39480b304fe) (ReplayFast.packedGroup 6 0x2ad205ec42b07a6448a04bc13704f226bc1af845d146226348ed827d137629e43b4894a80970a9c5e791fd0096006c1f189b7026e00a45fe91e302ba17e411380971b09012e5e7827123fa0f8c00d8255009602f48e68be903360c5c1069211001e00645bf837f07ba198c17881e881cf101421340bda3fa2f3c13885311361026e37d90b92236170a045c83b05bd012e29d82710116026c5f486870a6a150429d8271239a066c06c82a714da006c12a9197047e265c0368a8f13ae334c6c8804b1db1026e29d82710a822fa4343809b0036095411f91cd232e14d40cd8a6d151e18dc2d581e919ca244a04dc53b04e2022e148820f17f101ee09b833f01c901be1bd90210511017e4db804f8c9a0dac5c983e3009e1eca028c0590b020dea015c02b039e3652015c0511b1e2ffc045806f00be24440ba8569005636342d280511b1e2ffc23f8d8723fa28dc42a835d0551017e014806f005636340288d8f00be026c037807b2439017e6cb860900a2363c23e8bff02ea017c07881191b0d01ee6c585f9005601bc0288bff08361034653889b1b1208845318d61146e361a015c06f00a2363c5ff802b00f605d4020921d0f5603ec4888535207a00a425983d1013629043b2409b9b2e169405e8d9081170f346c5407b80a2363c037807b1b2e125c5ff81491b160f34460407b80a2363c5ff814914da15a430a887500f636440f68d8b11360f3442182791f223be203dc56910ea04240288d8f17fe13dc04d402b80de039c0ba808b007a42c46c3802900a2363c5ff80e702ea05240158d91077601bc2d28d970d6201ea073cd87005200ac6c880511b1e2ffc1dd806f0b4a24446cb80bd8d620fc2045cca71b0e00a40158d9100a2363c5ff83bb00de0424248817d033a23a203dc691118900ae0288d8f17fe0eec0f68d890056106c6538d8b11361f1a015c06f00a2363c90e83e502ea00ac6cb406f80de329c01483a900a22ffc6c583dd113617e41108d6108aa1e9c387900d070e35aa037c5a500a20f7404580291b1617e42a783a900de11543cf87df01ce15a47a68fbb1b1101be0148d8b0bf201441ee803d0b4a363c53680d9017a364403780e71e9a01ec4e0849108f205d40768d8c80f73d346c480511b1e36441ee803d17fe29b490d80e901da363403d847905c903b630a814c81d305d4248920881cf01446c78d910b4a365c358848f0d22270a037c0511b1e0dc42b4806f1b2d02f602883dd011745c420d805f032616c409e405f9b2e00a40288d8f17fe05d43368221231635847fa8d7080a32ffc0288ca700b6362c20e84111b2a022c1e9805f0051022e0148051194e016c20d8d91011605d42698d97093a10746ca86911436362c5ff83cf12f1022e0288ca700b6106c6c8841d1b2a10446c5803d17fe00a41e7805f050e0f4c3a18d8d1b2e286c24189fe80bf17e41e78d891b0e282409d87ca80a3022c02880bd1b290146028802901162ffc2d282211ac2039c6c4840d00be0952073c0291b162ffc1108d610bf20f3c045889b14c6361c1e98c03085a114a028c361039a022c5ff889b1b1600a46c383bd1b2a08842fc8d6114c62f3c6c4825504c216d46d582e900a102f612281dc813732ac0ce81751b2212440a4889680bf098465391971b16226c02f83871b0d017e1e785f9179e017c8e1842d1439017e6c891390a7e0b1402f81051b2e02f40ba409780620d9401482270792361c2b9831080e300c41b2802923de07e2037c48f131d00ae24b898e805300ac02691fd012e1694038804d1b26314c0148ec300022f3c073817500de335406d809b1dae0954000826104f603846ab843112d9026e2ad85a51922095438682610e8a09ec7d880e11aad01be0738175009a364c5e780970ab601c462980291d86090c70a80e91f621cf47c28f8b0136314c86f8eb7082201ba074c175009a364c1538d5705760ba45298edf053e46ca073c5a501cd026e000842d01363adc3e6842f04ae2da4756409b8822262204bc04d1b26156c6298ec31d4247bc3f68787179e47f43a38b0102b2025c70a81c901363352073c04d01d1026e04d82e9063a09bc070409b809a03446ab4097809a47bc7508ec318a6364c8fe81590ab61fb43c3874716021c3c5e780710002090c1308cd504f6036c04b80e102ee049c6ab4071809a364c6298ec30bee073c76e855b00e23a848f787ed0efe1e043cf8faf1f7238541218cd501b61152038c04d1b26073c76e855b2436314c0148ec300e2026c13981cf1dba17dc000824319aa036c52c8eb716ba10c4590853f1dae3274080409b80e2073c76e85f7009a364c62980291c2a279404d8d5680e309cc02681cf24362fec72a91fd0dd21dea026cc531d86093466a80db000221241268ec300ee314c2b680711caa052c0a38ed102ea0a2c3d583d31d5a3ffc76f804d0532314c66a80db004a073c76e900d21a21c1434881231dae103475b407780ee093c76e40779d420a642ac8ec318a61b343c3870f201a3dca038cf7300363b747618c53006a06c4750404d8aae00ae0e78edc800300ac0008f72805700ac0008cd5009a03a40ba80af000233540158c5300df016c46481491da1013600a85708003039c70a80771b2609fc76e855b18a603645a38bcf23fa08641c382611d5a29e402680e902ea03b402590751822)) (q (ReplayFast.packedGroup 6 0x47643b787670ea21ddc3b9875f01ca25cc2ed80af04e2030c482899904be24ec1008073137602544bd804b026e09e477c827523b624745a18976812b000413a82ff026e0394057827102b608bc13c8ef9003605fc3de891d04fa0afc4bb4073800209d417f813701ca02bc138815b045e24145f4897304f23be400d833d207226bc4a581d3026625ec0bf87bd04fa3efc7eb812d12f9017e04b895311d6230c4bb810f000209d480582ff12ae47643b9872901da25ec3b787510eee1cc43af86e117d209c448285dd009e2414461810f000209d44ab82ff123a0c740e2897d00be054488c84c10352069c3db825f034209f410c82bc80bf13dc074896e80bb40fc0118986809f0004025c01b0096094201bc039029d00560148229000900366c182271d29000613a8001001a00541f183a904962fe200ac01504ea0da40004015801a00540578271239a09d400083a911661ecc027803716aa40ec8584037826e09e403987db1df1003613a8001001a017c459400d84ea0034000401584ea00041d483ad00be22c413a800107520eb4006cb5f026d000600680ab015e0004150400d806e0004138805d153a003400a82551f3e31ac21e405d801a09c48e68001006e01740b88c6b002a0b3202ec00d000200dc00a82cd012a00dc00a91c500ba000406581df13f6029419b922b21b9032e000816080bb003400080d100ba00da04ac00d012a00da02ec2db002a0b34810400d84e20004068803704f208bc120805d0196003416d900b024e05a41a284fd23b203543b785dd0ea247ec12d400d848200341c38bf8801b00dc068800100ba032c120827117d200340b081df0b762fe2006c27117d2473400a83e7001a039c0ef84a913f60cdc8e280410db1032e13891cd002a0c0c3918171009e032c073800d238a09244fd400d809e3d2c1388be9002a11cc07391c5084e00342898a2b09e9039e7a5919723862dcc20683d88197013c0f98271002a032c16d836708da293c00c813106e2408202ec24104e200dc0d784128003000408280ab00ba0344073800100ba041401b81af07ae09341f1920e820b000402e80d1006e29d407381af07bd039e26088ef12b2232467e898e800302bc000804b8482012a000c03700ba000204ac01504a900060578015026e000472b8e01000a32f404a811681bb30fc6ed82211d1d0176068803700ba041453d80dd009e039a082c05d0196005445880af077240841b88a6d03de18dc3368b5507a61f6a073c80f0fb618f45aa405d953a02bc8e6827105f2039c459804f131a0f9c02e827d0209039e17c88b3131a0f9c13e80e6820b22f44af89691292239c4b18901226a04cc0e9876a81cf0c4c45a40dd84e20a42068c037002a0344530801504f2037426788b9015e47345f48303009e1c8c0b8864d172611cc096847b07b218d431c8f9f101e095413591c301cd0376371851f0605034611d8161006e00545304037806e025e057896e806f09e44c0813704e200dc04b80d10476254c4dd91db0dba477c1a4876f0ea22fe44828a1712e5034604b8037009605b204bc03700961462039c13704f21f6c53e403794da2fa48e68037115e146465c804f033607f44078096806f093c13c8037130101c60268005007b08846f440379eb204da018c663035d00be72b87f519790016014803d000a2ffc625802f18aa153c0188035186a09341208bdb1842045c3ee87df1f0a1bd45398257006e2f2c5b48a790b1100c60178c5500523114625800500622ffa01ec00517fe312c01485f9049e3152018c24d17b600c41d1858f0482308201bc0290aea304c2b98c470a52153c5b4824d0482095c2d78bdb11c63082017c005049e2ffa002c005048600f40148c4b000a00dc1228c550bf207dc5ed802f130229e41c391fc807b01c417f803d0052312c0028037048a315411781f704ee09cc1218bdb005e01cc8fe821b070e311c53c839d1892465c206810512ae24144c18869017e1b7c1a3825880e700a401781f723fa091462a8387168a311c174839d1b563122038c1f7179d00f613c80291896001401b824518aa17e40fb824304e22f6c01791fd01ba260201bc1f7007a312c62280290bf20014121807117b500160148c4b1842001462291ef006e01cc62a85f9023501ce0fb827e800b07dc002803d84fe3152002cc21005215540fb8c4b0bf2163c2d781190fba1f9c7c28747000a2f3c33185690052312c627803d188e0f74039837917b60d74624403d805215545b48ff50246095c6148bdb0f5e03447d882af02e900160148555184207dc62585f90232163c2d787dd0fbe1bd462b813b0ae6311c3ad8bcf02463dac7fa8bdb05c230a401e800513c904ee0148c4b0bf2162412983a902ca29e45338c4c823307dc8fe407380e60d5c2b9813a807b00f462b82a705620aec614820502e900be1d4802f0aaa07dc08c82270bf22f3c8fe812307ba311c2b9813d1f6227cc39f413d827a198c62b413d854e0aec1588175049230a209dc5f9044e00bc2aa858f022e27940f587dd054e3e14118823304ae0c7c141885b1851048e5b4838704ae3084039858f08ae045a08cc1cf044e3152068c11905a2034208cc24d179d044e0e7921a811b073c0464105839e1a0464e410192fa25dc27c898281e3049c08940ed898a404a074c3ef1232) (ReplayFast.packedGroup 6 0x4432c8a3501561ac427b8a5f22f22d6418b8abb07b20e4434480e700c60572019c01b00c228d40198666800f001c002403380c2006c8bc8abb0012018400d803309a21b8c00180110cb2028c0a48a350cf6297c091805502a6025c87240558552099c05a87070e6500ce051806100361ac40048a5f22f21b8c5ac8003062e2aec0918141161e00cc04f814b038100ce15490e4802300240308011022e028c125808a80230024030801b146a1ac452f867b0cfa00cc3338003003601f40a482551ed2078c3994009802200cc0408061044a1b0422f80110d6201f41e98a35145600d400486ed069a1b8c2d8837107b60aa438c40118102089403087fd00121bb413b80cf146a28ac1a680ab0abe1b0422f84c10d6213dc34086e316b21a3c0aa81270336468c1d9818908d649543dd826f1192015403d842d00c60dbc5a88b0d1272316a004c08100c2089451a811300c202041128a3514561b0422f831d0156157c35891790d1e004492a8033011a06841ec8241049a14c43fe817700e60ea47fb81bb026217cc529873900da248c48486bd08c20022046c0110066018492a80730102089451a8a2b0d82117c18e80ab0abe19ec34091790dc6207406b8ffd02e2032474c808d0d9e0904872408d899218cc009818303fe124c493401180e601840408225146a28ac360845f063a19ec2d8801107a60dc406b401180c202041128a351456052403980ab0cf61a048bc86e307b2004419484c90dee3fdc009922923f90046040822500c21b042d88a351456049c039831d22f2023400882fd0236071c0988166811b02040308225146a28ac360845f07b216c409380ab0abe1ac434788bb1146068420a808d02aa249a046c9090012023400240098d7a12245918009099a32ea046c0db0171020604686e300c2073c51a80a314560524093867d0d0245e40588365049605fc0ac82551ed20202058d1ef01e10236030808c80f30aa48fe406180f218ec058812700c205d203fc59b00fd01e631d89270c7602c403c41a984ee033a03cc07911e5069e0e78bb8805722ac01540ad839e02b20d0c01b1675051629981448337070c4364197844a0e320b5c1cf0c09007600e816a8323073c677418785fe1c8a0c2c31320bd05162a0814482ff2dec26986b0817302e40ba417d862613f20bcc499084505c6104807282d3389c04b40a79ed6029a015c02b1b09028632580a082cf0dcc314416583063a6202cc06300b1021621280850815058e26d8b03215e15042568549191a195c2d5416184d201ca04ec6c70b910006000809c82bb00040bc415b8002132a0acc0010309054600082aa829f29b40dc414d800207620a5c00105350266000809880a7000402940cf8002033a010c0010041052600081908153000405440a38002028a0a3ca6d05d9051653682a482870004147413d800221ca09dc001071501ae000806a82730004180413794da3162099c00113d504c600087b8801729b4005412d8002107a091c0011341046e5368a208233000411c411780021ec2087ca6d14a9041e53687d8820b29b427540ff94da34d207ec001110d03b60008af081d700041ea405580020152074ca6d0d51039e000851c81cb00040b140d994da0fd2003c001000d035e536834081ab00044da40c980022622063c0010ddd03160008d98818729b45df40b9800220fa057c00113b102b65368a5a815729b459640a594da2c62050ca6d18e1027e0008a96812f000443d409594da2b6203dc00101ad01ce000827a80e300040f2406f8002216202fca6d0a950176000885280b7000443e4059800221aa027c00110d10136000888280970004424403d80022142011c8630003025c01e8023077202b40ef80a10002006c0258a85084a1664026404b807a008c02583730002013c0ef80a1015a30f406384cf239a016440b86650192016c0ea920b042a017418c803504b901768e68023032e146c083405b807a0dcc0118059009630f400f911280b3000402585e0809f00f41b980010046012c0568be9186e2d8c20691570a0e178400fc64d003d012e1618022807b00f401181df009647345f480eb095229b4062804f009a27ec0118c59167a412c40a85311f81013e01181df009603ac06280c914da47345f484a9007a000432e804f18b2016401a8783035a31ac13a813880b3008c0ef80eb00b2412c29880fe80b30004332865d0046077c07580c5019247345f484a9003631ac58b85c3009e316413a813904aa0c9c105404f93f6008a025c0ab004500f616d8023804609341389049004602bc03d80a5067e1f6c02d91410f2d008e000804b0002008c00d803d00e6017c0278035014a0f7c2c0805900dd013e01e83e30052001406180a4807b008c000801b026e09e41388275009e0014014803d0bf208844e880b912ce23f47f68aca809f10b4000801b026e03640028029007a17e44a3809f176d01361ef8cbf00bd008e371805d04ea09c4000801b026e013c18e80d500460ba48bc8a35099219f414b8255009a02542fc807081ab000413a804f063a19348e682fd07c6000405280d1806a032e00280290187089c015405d97d2000400d805c814b26dc1ec805e812f01cc02fc27900be260204ac279107a03f2039c137000a0f3c014405f80020bfc13c813704ea017c8ed8ef903b6))) (q (q (ReplayFast.packedGroup 6 0x145401f81d114de184c04d400b8002049c0c983b3039e004c003806f038e002c029826f04ce098c12a803f1ffe209c8ab800d030e00ba005c1cf0872109404f4001824e001c00584d10956073c009806f008e02444c780010092198c02b82e300b101260e78047131e232404883850b7e0c3c4ac400b8752004c0e7804702ee001c1d9800b131e01241c784ab00e20d2c74c8ccf0302118403a8f1d09023c62024c3b3039e13040848009009209bc0f0838505b2184c47f8f5d1eca01dc01f8102809323244ac809d117204f425a400b800e01bc12680390486063401d87d11f1214540758f6101ea002c1c283e7087201f2009c36501c6004c00383d314ca0d840e7824900821d0c05b806f00b6109c1f78127015249540028a710202019407e4013800e29941e98361081a2d848fe4007824e004c02480070076089407980788093004c01d8663000e0894079802d04aa078403f80410492053447f8527086227841b8804880ff0f640034077a17201fc2e14013800e004c1ec401f81ca2fe4123813a8027001c11280f3016e092412a80cf01ca06ca003c127000e2cf40769120801b007c18e400781e6004c006801b00760acc0028029000e10a42d08087106a089c06a91fe801b08ec03b80f300de0adc02c80f1000a0034315813881e30e1428c407781e6198c5e74013936e064c07980130cc601da04dc1cf005a039412a4013832603cc0098077839e09541c280e50059004e009819301e6006c159800100ee195c131802d08b60c640cf407780b2468c07c8a2700de0bac18e81a90c5601da009c0f301e2004c04d80cf09a204fc18e839323f9026e0798193019e0acc0c4818f0cae098c003845b0136290430e832e81e3455c07840f3807e455c0bd80f1825203b607a845a805f05dc1568931005e3802075c0391f12033a006c00d0009039e169806e81cb09041308bf880d3016c450406780ce01a402540d981aa47f2011c8bd0022008a06bc50517f10356154802c81a30d3c17d40b380e602cc04140cf85ae3d6c03740c98dda0b245c240c785aa07c4037406180c2145a062c2b905be01be454801100dd030e3738353032102e626d91a908e2150453b40b7849a032a036c06d00d5028e051806a816b095c0164059918a0164002406d80da13fc0394017a24600b2005c017001501ee00b807a8163005c0b040ad802e05a2055c017130102a600b815a8147005c0a84021802e0082050c0170261027600b892a812f005c08c4091802e03aa041c01701cd01f600b80e480e7005c06a4071802e0322036c017018d01ae00b80c480b7005c04b404d802e016a016c01700e50076016814522461be400e4049805a03ec0a34017801209dc04f81cf00da01ac024842b084a005c1da81970a2601c427181bd07b1012600b806b013e01f4289840d00e201341d2897f006a01ac0cb85e30dd20124089806d027603cc041862123f9013604f806b032e0dcc1b880ad0c6e0e640ff8091009901f604f806b06e20dcc1da806d039e109c04e8197015a18dc1cc81ff00f9027604f806d00d6073c2138371074a02b401a809d154a3bca04ec09f00d60e940368035039e109c1da807c802f028404f806b0226027400b837106e61ba40248203177607fc5fc40a1813a027c035801706e201240cb83a5015a0e641df409180d6044c331809107b9027606880168123027418e839904221ab200bc09f039e01b4035842b0a1210941da86e9032e069c00b8b16810b1f84027407d80da073c1398da704a901ae13b822300d6030c36585e90146000c8fe40779ad21a7c0b7406b8bd21754048811d026601ac18680851f3e01dc8f78005044201f2042c6cb0dd20214050832f0bd21b2c5e7877b23f9028604f806d039e09545ae80cb084902160df80910bc6027c0e7806d036a032c042409f919204f4002409d8dd239a2049c09d04d901b60368093067e001a049cfa3013d01b604f806d0226024c05b82731f460f6405080a38dd20c5c5dd40a1936e03c204fc24d23f9024e068806c8123179c111408ba3fa032c506402b805602060028227005101f602789a9120901b611686e90092044c1db824300da085c4678b69177613443bc8f830a0101b612686e902d62d541cc8569009b04545fc400b812e3ffc02682d10cc601b41ef83dd07fa15a4020800b1bc501360268fff17f203240e78081076601f42d5404d9ffe025c1ef804d060d02067ff8bf9012e03240e78081024e0fb404591210fa22a12045c3ed234603e407a808b07b215a417a80610c4e084a040cfff17f2025c06482cb0102006407d80f501ee022c1ec808d042608342bd8261065604ec030810d22e21044277408d85961172045c2f71ed502067ff8bf9012e032404081251aba010409d826118d502067ff81cf00fb48f403dc07304c202dc12a404d818a01042b480970192130407384c52056013400582d30c6e01ec6d8917b01d901ee04b80c9039e20545cc8293036e011402f83f917f208f42d1404da1ae453484c80d90a120e5488680a08017031426083b301ce0fb4262800b034a0132036cb3d07bd0156153812a808715b40218cbd00aa0e0472640558a9e001401280911c9d00ce20483d88023018c002400980c20024008809301522982008c0050012018400d86c1006647cc26086e30006) (ReplayFast.packedGroup 6 0x34003800900222fe2004c007007a200c1ec80130c4a001c01e8803040208941b28569001e165c26080b701c600c41b986eb00122e1402081a904aa08bc023801d003e028c03684a0801f004c2b48365000e00f401a8029001e00643c4810701c6028c0ba4013800e0034022803c801b08940014007844a01241268241000e003400580b5002e0132006c00710f20122003c049049a0894004800b005e00ac01180b5004e039c019866d16aa001c0cc83e7002600b404b8f6b07b2001c145810b008600342134013809202d411280270016039c3368241049a0ea40258015002501361d480250009009e02480b5044a002c120824d0752009c025c005002a0092013c049016a08941208015004d0126112800b179d00861538020808f095c025806e808b095c0244011802201ba021c0bd00890006153800080830324037403b811a01ba01cc2a702d900d612b921080670b1c037402f83fa01ba016c11f00dd00ae0fd806e8053095c1064013801600b4011836507a600ac8918012804b32f40128cbd1c0200a472b8e4b14e6153c3a540278052002c00284fd004e093465e8e011cae010c2c7868d0e2100ae005802d000e00ac8918fff10521ac403980e28057002c01680e50275005e186802280270d9400980e28017002c015803523dd002e00180850009000e00b8663007200cc00182a7002e0004005802f049a0d340ca86d7009e184c14e403980b2002a017c03923f9005e0058017005e0934192840923f900be0198017007609340058003054e0c5402b91fc802f00bc1ef800b0066000c153834d0706005c1f48569008e068c0a14021801218fa00bd1fd069a0a9c02b83150082145422483dc801701343318081000601340058017049a02dc15380010066133c0ab847319da023a00bc24d054e0142005c003054e01340008033001600d4120819515060674267802d063a198c3328021002e42dc2398654802f00b401a80b1040e15ac28d81548017020400182a7009a0004019801707b203545e28053046a10ac21286630cca1424267800b086e19c467680208017002c05c81650041005e00182a7009a000401983d301aa016c11a866321ca005c005405b809a198c00182a7009a0f4c00089dd002e01c2029c98f02222322019c003054e00cc000815f02e900ce0178032809f110c00282210fc637aa019d1fd00060a9c029804f0002016c02b866300660c5202dc149054e02c4016831d04ce0984177820703960024332851309ca024a027c00323d200bc027805300060a9c0589087062a053c1ef4059807200ce01a803280a700e401a8003054e0134000866302f2008201cc003054e013400080530072015e070826704d20342029c003054e0134028c001063a0ba401c404d805e0132027c31921d5013606583de800701bc18d806f000647f4040804f005a01bc00182a9016e013403d83171ed60ebc4b7404d81020804011800305fe472c18b8f6b075e02ac8ec87730e920132027c06f000647f4016806f00060aa405b83171419013604082ff0456019c042404ba32e20c41468bba80931bac0fa4047801246ca01ec26f008900460d4824d00120e1413786eb1fc606d408580c9002200f40f3804b0152020c0238049014e304c10f8c52807b0b4c06f866d03ea28ac00384f1139e087406e40119132004401e404981b608a466a40478dd6001406d826f17ae07d403180bb16d23ffc04183dd07b21a34069803106e63baa022c89f0022017201fc31b00dd00e63318314805f00d41ef40138106028c0be400d80e6020c1c080c0801702cc0354007801a02dc00583d9015e064c0968039049a00046ae91d501ea001c16881491f2a07442248243021e022a003c00d0326357407a80b700160f641268001000e023409a400d801a004c17f802f007e0bcc03080c2807f00bc00982ff001a0e1428b402f802622cc006800b00260bfc00085f50a2e063c5a9802d014a072c090850f044a025411b825501123ffc41381fd02c610042708651122e017a009c0010026000c005822506360362009c00d0002130408480050012145c1c2802d0046029432b8099025e1b7c14088c8801b00bc005813b1ffe00fc009800d16fe42640048513145603fc20683ef07b2014401bc015087900be006802f0012144a017c01301ca00b41208bf9000200bc14681730d162eec1a885ba805f004c1208bf901ca00342d58b7f158e08fa00fc259217e096c05f85dd0099004e006800106362dfc0a480010006006c005802d04aa098c1328009099e0c5c2e1851309ca11aa006c001039e0034009800301b1004e000811f001a00b4005801f001a002c2848189031e00040fe88271ffe090408f8121005a03342678b55145642bc05082b50ac603a409b8917020a0fe402f400da47a0002005c013005a0034000800b0242029432b84d1008a04fc2588237122a02b4071400b802600b400680090016145c289908100b6075c60180ee80270004004800b00261342006c00b0002003426880090027062c1c282d30596145c2898fb300d22fe41f78a9a801b130408480ab001a008a005c0010982042418d8023001602ac006c8c3009e1b840c2400b8002000c0154007849a00da000c001000e049c0c7800b0cae14540e88a6f007e118c0008127000e002c32b8193031e)) (q (ReplayFast.packedGroup 2 0xe00d800a8003001c000800d07090006004800f0002001c3758225000619b47ff805501ad003e00386eb001200fc01e8fe316fe06dc0088bf9008a00ec0144009800e00341c28009001a00da004c007007a200c1ec800f001a002443c8569018e185c010400f800e003401e88030012031443c83d88013) (q (ReplayFast.packedGroup 1 0x93c00080670012002c1c28038801721e400280b5004900260008007000600540028067001202d4120824d049e092c0124009800e000c0084007979e) (ReplayFast.packedGroup 0 0x7000600540028241049a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29613 : (runProg 6 (evenMask 217) (s29613,get4 s29613 0) p29613).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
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
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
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
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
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
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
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
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h30 h38 h48 h68 h76 h84 h86 h88 h94 h104 h106 h112 h116 h124
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s29613 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3868,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z917,(R Z5992 u68 68),Z917,Z917⟩,⟨Z1917,(R Z6754 u68 68),Z1917,Z1917⟩,⟨(R u88 Z2889 88),(R (R Z7423 u30 30) u94 94),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4886 u106 106),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1241,Z6155,Z1241,Z1241⟩,⟨Z2141,(R (R Z6867 u68 68) u104 104),Z2141,Z2141⟩,⟨(R u127 Z3154 127),(R Z7672 u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z5460 u48 48) u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1395,Z6414,Z1395,Z1395⟩,⟨(R (R Z2369 u38 38) u48 48),(R (R Z7057 u30 30) u94 94),(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,⟨Z3352,Z7759,Z3352,Z3352⟩⟩,⟨⟨Z693,(R (R Z5783 u48 48) u112 112),Z693,Z693⟩,⟨(R Z1763 u106 106),Z6588,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2636 113),Z7236,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4574 u48 48) u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u20 Z980 20),(R Z6024 u68 68),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R Z1971 u104 104),(R (R (R Z6782 u30 30) u68 68) u94 94),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u113 Z2958 113),(R Z7469 u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z277,(R Z4966 u76 76),Z277,Z277⟩,⟨Z1285,Z6198,Z1285,Z1285⟩,⟨Z2162,(R Z6898 u116 116),Z2162,Z2162⟩,⟨Z3214,(R (R (R Z7694 u30 30) u94 94) u116 116),Z3214,Z3214⟩⟩,⟨⟨Z502,(R (R Z5552 u38 38) u106 106),Z502,Z502⟩,⟨(R Z1470 u30 30),(R Z6468 u104 104),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z7119 u30 30) u94 94),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3418,(R Z7818 u104 104),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z727 15),(R Z5815 u38 38),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1813,Z6628,Z1813,Z1813⟩,⟨(R u113 Z2745 113),(R Z7254 u116 116),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4737 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 (R u86 Z1103 86) 88),Z6072,(R u88 (R u86 Z1103 86) 88),(R u88 (R u86 Z1103 86) 88)⟩,⟨(R Z2027 u104 104),(R (R Z6826 u68 68) u116 116),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z3018,Z7603,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z5014 u76 76) u106 106),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1316,Z6226,Z1316,Z1316⟩,⟨Z2242,Z6974,Z2242,Z2242⟩,⟨(R u127 Z3249 127),(R (R (R Z7714 u30 30) u94 94) u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z562 u76 76),(R (R (R Z5634 u48 48) u106 106) u112 112),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z6514 u30 30) u94 94),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2534 113),(R Z7154 u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3491,(R Z7840 u116 116),Z3491,Z3491⟩⟩,⟨⟨(R u79 Z748 79),(R (R (R Z5847 u48 48) u106 106) u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1830,Z6683,Z1830,Z1830⟩,⟨Z2790,(R Z7284 u116 116),Z2790,Z2790⟩,Z3741⟩⟩,⟨⟨⟨(R u20 Z153 20),(R (R Z4845 u48 48) u112 112),(R u20 Z153 20),(R u20 Z153 20)⟩,⟨(R u88 Z1156 88),Z6112,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2104,(R Z6843 u68 68),Z2104,Z2104⟩,⟨(R u124 Z3110 124),Z7647,(R u124 Z3110 124),(R u124 Z3110 124)⟩⟩,⟨⟨(R Z377 u24 24),(R (R Z5111 u48 48) u112 112),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1341,(R (R Z6307 u30 30) u94 94),Z1341,Z1341⟩,⟨Z2329,(R Z7024 u116 116),Z2329,Z2329⟩,⟨(R u63 Z3273 63),(R (R Z7732 u30 30) u94 94),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z634 15),(R (R (R Z5734 u48 48) u106 106) u112 112),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6544 u104 104),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2551 49),(R (R Z7177 u30 30) u94 94),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3572⟩,⟨⟨(R u79 Z787 79),(R Z5959 u68 68),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1871,(R Z6725 u68 68),Z1871,Z1871⟩,⟨(R u63 Z2826 63),(R (R Z7343 u30 30) u94 94),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3879,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z961,(R Z5999 u68 68),Z961,Z961⟩,⟨Z1922,(R Z6759 u68 68),Z1922,Z1922⟩,⟨(R u49 Z2920 49),(R Z7431 u116 116),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z244,Z4895,Z244,Z244⟩,⟨Z1254,Z6164,Z1254,Z1254⟩,⟨Z2145,(R Z6872 u68 68),Z2145,Z2145⟩,⟨(R u127 Z3165 127),Z7678,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z459,(R (R Z5484 u48 48) u112 112),Z459,Z459⟩,⟨Z1400,Z6431,Z1400,Z1400⟩,⟨Z2383,Z7070,Z2383,Z2383⟩,⟨Z3375,(R Z7763 u116 116),Z3375,Z3375⟩⟩,⟨⟨Z704,(R (R (R Z5792 u38 38) u48 48) u112 112),Z704,Z704⟩,⟨Z1787,Z6600,Z1787,Z1787⟩,⟨(R Z2668 u60 60),(R (R Z7240 u30 30) u94 94),(R Z2668 u60 60),(R Z2668 u60 60)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4636 u48 48) u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u20 Z990 20),Z6032,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1975,(R (R (R Z6807 u30 30) u68 68) u94 94),Z1975,Z1975⟩,⟨Z2983,(R Z7476 u116 116),Z2983,Z2983⟩⟩,⟨⟨Z286,(R (R (R Z4975 u48 48) u76 76) u112 112),Z286,Z286⟩,⟨Z1290,Z6203,Z1290,Z1290⟩,⟨Z2212,Z6911,Z2212,Z2212⟩,⟨Z3224,(R (R (R Z7698 u30 30) u94 94) u104 104),Z3224,Z3224⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z5569 u106 106),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1492,(R Z6483 u116 116),Z1492,Z1492⟩,⟨(R u49 Z2514 49),(R (R Z7124 u30 30) u94 94),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3434,(R Z7823 u104 104),Z3434,Z3434⟩⟩,⟨⟨(R u15 Z732 15),(R Z5820 u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1818,(R Z6652 u104 104),Z1818,Z1818⟩,⟨Z2764,(R Z7262 u116 116),Z2764,Z2764⟩,Z3697⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R Z4747 u48 48) u76 76) u112 112),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u86 Z1109 86),Z6083,(R u86 Z1109 86),(R u86 Z1109 86)⟩,⟨Z2037,(R (R (R Z6831 u30 30) u68 68) u94 94),Z2037,Z2037⟩,⟨(R u127 (R u124 Z3049 124) 127),(R Z7631 u116 116),(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨(R u79 Z334 79),(R (R (R (R Z5025 u38 38) u48 48) u76 76) u112 112),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1323,Z6232,Z1323,Z1323⟩,⟨Z2257,(R (R Z6982 u30 30) u94 94),Z2257,Z2257⟩,⟨(R u127 Z3253 127),(R (R Z7719 u30 30) u94 94),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z580,(R (R Z5659 u48 48) u112 112),Z580,Z580⟩,⟨(R Z1629 u30 30),(R (R (R Z6522 u30 30) u94 94) u116 116),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u113 Z2538 113),(R Z7160 u116 116),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3510,Z7851,Z3510,Z3510⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z5857 u48 48) u112 112),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1834,Z6696,Z1834,Z1834⟩,⟨(R u86 Z2794 86),Z7292,(R u86 Z2794 86),(R u86 Z2794 86)⟩,Z3749⟩⟩,⟨⟨⟨(R u20 Z161 20),(R (R Z4864 u48 48) u112 112),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u88 Z1162 88),(R (R Z6126 u30 30) u94 94),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2109,(R Z6847 u68 68),Z2109,Z2109⟩,⟨(R u124 (R Z3119 u116 116) 124),(R Z7653 u104 104),(R u124 (R Z3119 u116 116) 124),(R u124 (R Z3119 u116 116) 124)⟩⟩,⟨⟨(R u88 Z393 88),(R Z5150 u106 106),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1369,Z6320,Z1369,Z1369⟩,⟨Z2339,Z7041,Z2339,Z2339⟩,⟨(R u127 (R u124 Z3295 124) 127),Z7740,(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z5749 u48 48) u112 112),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1734 u38 38),Z6552,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u113 Z2575 113),Z7187,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3591⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5964 u68 68),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1894 u38 38),(R Z6735 u68 68),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z2841 127),(R (R Z7351 u30 30) u94 94),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3886,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z966 u84 84),(R Z6008 u68 68),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1957,(R Z6767 u68 68),Z1957,Z1957⟩,⟨(R u113 Z2940 113),(R (R (R Z7437 u30 30) u94 94) u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z268 u22 22),(R Z4910 u76 76),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1265,Z6176,Z1265,Z1265⟩,⟨Z2149,(R Z6880 u68 68),Z2149,Z2149⟩,⟨Z3194,Z7684,Z3194,Z3194⟩⟩,⟨⟨Z475,Z5532,Z475,Z475⟩,⟨(R u20 Z1408 20),Z6446,(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨(R (R Z2396 u106 106) u112 112),(R Z7104 u116 116),(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨Z3392,Z7768,Z3392,Z3392⟩⟩,⟨⟨Z712,(R (R Z5799 u38 38) u106 106),Z712,Z712⟩,⟨Z1797,Z6611,Z1797,Z1797⟩,⟨(R u49 Z2719 49),(R (R Z7244 u30 30) u94 94),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4660 u48 48) u106 106) u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1046 u22 22),Z6043,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z1981,(R Z6816 u68 68),Z1981,Z1981⟩,⟨(R Z2989 u60 60),(R (R (R Z7581 u30 30) u94 94) u104 104),(R Z2989 u60 60),(R Z2989 u60 60)⟩⟩,⟨⟨(R u86 Z290 86),(R (R Z4982 u38 38) u76 76),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1297,Z6211,Z1297,Z1297⟩,⟨Z2224,(R Z6929 u116 116),Z2224,Z2224⟩,⟨(R Z3228 u94 94),(R (R Z7704 u30 30) u94 94),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z5583 u48 48) u112 112),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1497 u94 94),(R (R Z6499 u30 30) u94 94),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2525 113),Z7131,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3456,(R Z7829 u104 104),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z739 15),Z5829,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1822,Z6660,Z1822,Z1822⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z7273 u104 104),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3704⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4764 u48 48) u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R Z6091 u116 116),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R (R Z2052 u38 38) u48 48),(R (R (R Z6835 u30 30) u68 68) u94 94),(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,⟨(R u127 Z3057 127),(R (R Z7637 u30 30) u94 94),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z5041 u76 76) u106 106),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1330,Z6256,Z1330,Z1330⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R Z6987 u30 30) u94 94),(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨(R u127 Z3257 127),(R (R (R Z7724 u30 30) u94 94) u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z588,(R (R (R Z5689 u48 48) u106 106) u112 112),Z588,Z588⟩,⟨(R u88 Z1652 88),(R (R Z6528 u30 30) u94 94),(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨(R u49 Z2543 49),Z7165,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3536⟩,⟨⟨(R u79 Z757 79),(R (R Z5870 u48 48) u112 112),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1838,Z6712,Z1838,Z1838⟩,⟨(R u86 Z2799 86),(R (R Z7321 u30 30) u94 94),(R u86 Z2799 86),(R u86 Z2799 86)⟩,Z3767⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z4871 u38 38),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u88 (R u86 Z1211 86) 88),Z6135,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R Z2131 u106 106),(R Z6855 u68 68),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u124 (R Z3123 u116 116) 124),Z7662,(R u124 (R Z3123 u116 116) 124),(R u124 (R Z3123 u116 116) 124)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z5168 u48 48) u112 112),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1376,(R Z6338 u116 116),Z1376,Z1376⟩,⟨Z2344,Z7045,Z2344,Z2344⟩,⟨Z3318,(R Z7750 u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z659 79),(R Z5758 u38 38),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1750,(R Z6559 u116 116),Z1750,Z1750⟩,⟨Z2594,(R (R Z7216 u30 30) u94 94),Z2594,Z2594⟩,Z3615⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5980 u68 68),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1900,(R (R Z6741 u68 68) u104 104),Z1900,Z1900⟩,⟨(R u127 Z2850 127),Z7357,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3842⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4174 u48 48) u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z973 20),(R Z6016 u68 68),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1967,(R Z6775 u68 68),Z1967,Z1967⟩,⟨(R u113 Z2952 113),(R Z7446 u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R (R (R Z4917 u48 48) u76 76) u112 112),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1274,(R (R Z6192 u30 30) u94 94),Z1274,Z1274⟩,⟨Z2153,Z6889,Z2153,Z2153⟩,⟨(R Z3201 u30 30),(R (R (R Z7690 u30 30) u94 94) u104 104),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨Z483,Z5543,Z483,Z483⟩,⟨(R u124 Z1427 124),Z6455,(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨Z2401,(R Z7115 u116 116),Z2401,Z2401⟩,⟨Z3412,(R Z7797 u104 104),Z3412,Z3412⟩⟩,⟨⟨(R Z720 u94 94),(R (R (R Z5807 u38 38) u48 48) u112 112),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1808,(R Z6618 u116 116),Z1808,Z1808⟩,⟨(R u113 Z2738 113),Z7248,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4696 u48 48) u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u86 Z1057 86),(R (R Z6060 u30 30) u94 94),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2016,(R Z6820 u68 68),Z2016,Z2016⟩,⟨(R u124 Z3002 124),(R (R (R Z7585 u30 30) u94 94) u116 116),(R u124 Z3002 124),(R u124 Z3002 124)⟩⟩,⟨⟨Z295,(R (R Z5003 u38 38) u76 76),Z295,Z295⟩,⟨Z1304,Z6219,Z1304,Z1304⟩,⟨Z2237,(R Z6968 u116 116),Z2237,Z2237⟩,⟨(R u63 Z3241 63),(R (R Z7710 u30 30) u94 94),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z5604 u48 48) u112 112),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z6507 u30 30) u94 94) u104 104),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2530 113),Z7135,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3465,Z7835,Z3465,Z3465⟩⟩,⟨⟨(R u79 Z744 79),(R (R (R Z5839 u48 48) u106 106) u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1826,Z6672,Z1826,Z1826⟩,⟨Z2782,Z7279,Z2782,Z2782⟩,Z3727⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4822 u48 48) u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1150 u24 24),Z6102,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2084,(R Z6839 u68 68),Z2084,Z2084⟩,⟨(R u124 Z3100 124),(R (R Z7642 u30 30) u94 94),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z353,(R (R (R Z5053 u48 48) u76 76) u112 112),Z353,Z353⟩,⟨(R Z1337 u94 94),(R Z6283 u116 116),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2319,(R (R Z6991 u30 30) u94 94),Z2319,Z2319⟩,⟨(R u127 Z3261 127),(R (R Z7728 u30 30) u94 94),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z620 15),(R (R (R Z5721 u38 38) u48 48) u112 112),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6535,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2547 49),(R Z7171 u116 116),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3542⟩,⟨⟨(R u15 Z763 15),(R Z5943 u116 116),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),(R Z6719 u68 68),(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨(R u63 Z2811 63),(R Z7336 u104 104),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4878,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R Z6144 u104 104),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2137,(R Z6862 u68 68),Z2137,Z2137⟩,⟨(R u63 Z3140 63),(R Z7668 u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z5179 u48 48) u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1390,Z6402,Z1390,Z1390⟩,⟨Z2354,Z7049,Z2354,Z2354⟩,⟨Z3324,Z7755,Z3324,Z3324⟩⟩,⟨⟨Z676,(R Z5773 u106 106),Z676,Z676⟩,⟨(R Z1759 u106 106),Z6579,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2632 113),(R Z7231 u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3619⟩,⟨⟨(R Z889 u22 22),(R (R (R Z5987 u30 30) u68 68) u94 94),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z1907,(R Z6748 u68 68),Z1907,Z1907⟩,⟨Z2871,Z7387,Z2871,Z2871⟩,Z3849⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3874,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u20 Z922 20),(R Z5994 u68 68),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1918,(R Z6755 u68 68),Z1918,Z1918⟩,⟨(R u88 Z2900 88),Z7426,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4890 u48 48) u112 112),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1242,Z6156,Z1242,Z1242⟩,⟨Z2142,(R (R Z6868 u68 68) u104 104),Z2142,Z2142⟩,⟨(R u127 Z3162 127),Z7673,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z5464 u38 38),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u20 Z1396 20),Z6418,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R (R Z2370 u38 38) u48 48),Z7058,(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,⟨Z3353,(R Z7760 u116 116),Z3353,Z3353⟩⟩,⟨⟨(R Z694 u30 30),(R (R Z5785 u48 48) u112 112),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1765,(R Z6590 u116 116),Z1765,Z1765⟩,⟨(R Z2645 u116 116),Z7237,(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3637⟩⟩,⟨⟨⟨Z35,(R (R Z4576 u48 48) u112 112),Z35,Z35⟩,⟨(R u20 Z984 20),(R Z6026 u68 68),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨(R Z1972 u104 104),(R (R Z6786 u68 68) u104 104),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2961,(R Z7470 u104 104),Z2961,Z2961⟩⟩,⟨⟨(R u86 Z281 86),(R Z4968 u76 76),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1286,Z6199,Z1286,Z1286⟩,⟨Z2189,Z6900,Z2189,Z2189⟩,⟨Z3215,(R (R Z7695 u30 30) u94 94),Z3215,Z3215⟩⟩,⟨⟨(R Z506 u76 76),(R (R (R Z5555 u38 38) u48 48) u112 112),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R Z1471 u30 30),Z6472,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z7120 u30 30) u94 94),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3420,(R Z7819 u104 104),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z728 15),(R Z5817 u106 106),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1814,(R Z6632 u104 104),Z1814,Z1814⟩,⟨Z2750,Z7256,Z2750,Z2750⟩,Z3692⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4741 u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R Z6076 u104 104),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R Z2028 u104 104),(R Z6827 u68 68),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u63 Z3035 63),(R (R Z7615 u104 104) u116 116),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u15 Z320 15),(R (R (R Z5017 u48 48) u76 76) u112 112),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1317,Z6227,Z1317,Z1317⟩,⟨Z2244,Z6977,Z2244,Z2244⟩,⟨(R u127 Z3250 127),(R (R (R (R Z7715 u30 30) u94 94) u104 104) u116 116),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z567,(R (R Z5639 u48 48) u112 112),Z567,Z567⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z6515 u30 30) u94 94),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2535 113),(R Z7157 u104 104),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3493,(R Z7841 u116 116),Z3493,Z3493⟩⟩,⟨⟨(R u79 Z749 79),(R (R (R Z5849 u48 48) u106 106) u112 112),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1831,Z6684,Z1831,Z1831⟩,⟨Z2791,Z7286,Z2791,Z2791⟩,Z3743⟩⟩,⟨⟨⟨(R u20 Z158 20),(R (R Z4855 u48 48) u112 112),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u88 Z1158 88),Z6118,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2105,(R Z6844 u68 68),Z2105,Z2105⟩,⟨(R u124 Z3113 124),Z7648,(R u124 Z3113 124),(R u124 Z3113 124)⟩⟩,⟨⟨(R Z378 u24 24),Z5112,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1362,(R (R Z6308 u30 30) u94 94),Z1362,Z1362⟩,⟨Z2330,Z7026,Z2330,Z2330⟩,⟨(R u127 (R u124 Z3291 124) 127),(R Z7734 u104 104),(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z5739 u48 48) u112 112),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6547,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2572 113),(R Z7181 u104 104),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3575⟩,⟨⟨(R u79 Z792 79),(R Z5960 u68 68),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1885,(R (R Z6728 u68 68) u116 116),Z1885,Z1885⟩,⟨(R u127 Z2834 127),(R (R Z7348 u30 30) u94 94),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3814⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3880,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z962,(R Z6000 u68 68),Z962,Z962⟩,⟨Z1923,(R Z6760 u68 68),Z1923,Z1923⟩,⟨(R u49 Z2921 49),Z7432,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z247,(R (R Z4898 u48 48) u112 112),Z247,Z247⟩,⟨Z1259,Z6168,Z1259,Z1259⟩,⟨Z2146,(R Z6873 u68 68),Z2146,Z2146⟩,⟨(R u127 Z3166 127),(R Z7679 u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z470,(R (R (R Z5490 u48 48) u106 106) u112 112),Z470,Z470⟩,⟨(R u20 Z1402 20),Z6432,(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨Z2384,(R (R Z7071 u30 30) u94 94),Z2384,Z2384⟩,⟨Z3376,Z7765,Z3376,Z3376⟩⟩,⟨⟨Z706,(R (R Z5796 u38 38) u106 106),Z706,Z706⟩,⟨Z1788,(R Z6604 u104 104),Z1788,Z1788⟩,⟨Z2700,(R (R (R Z7241 u30 30) u94 94) u104 104),Z2700,Z2700⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4657 u48 48) u106 106) u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R u20 Z991 20) u24 24),Z6034,(R (R u20 Z991 20) u24 24),(R (R u20 Z991 20) u24 24)⟩,⟨(R Z1976 u104 104),(R Z6808 u68 68),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2984,(R (R Z7567 u30 30) u94 94),Z2984,Z2984⟩⟩,⟨⟨(R u86 Z287 86),(R Z4976 u76 76),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1291,Z6204,Z1291,Z1291⟩,⟨Z2217,(R Z6914 u116 116),Z2217,Z2217⟩,⟨(R Z3225 u94 94),(R (R Z7701 u30 30) u94 94),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R Z510 u106 106),(R (R Z5573 u48 48) u112 112),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R Z1494 u94 94),(R (R Z6494 u30 30) u94 94),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u49 Z2515 49),(R (R (R Z7125 u30 30) u94 94) u116 116),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3437,(R Z7825 u104 104),Z3437,Z3437⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z5824 u48 48) u112 112),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1819,Z6655,Z1819,Z1819⟩,⟨(R Z2774 u38 38),Z7267,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3699⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4754,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u86 Z1112 86),Z6084,(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2040,(R (R (R (R Z6832 u30 30) u68 68) u94 94) u104 104),Z2040,Z2040⟩,⟨(R u127 (R u124 Z3050 124) 127),(R (R Z7633 u30 30) u94 94),(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨(R u79 Z335 79),(R (R (R Z5032 u48 48) u76 76) u112 112),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1324,Z6248,Z1324,Z1324⟩,⟨(R (R Z2263 u48 48) u60 60),(R (R Z6983 u30 30) u94 94),(R (R Z2263 u48 48) u60 60),(R (R Z2263 u48 48) u60 60)⟩,⟨(R u127 Z3254 127),(R (R (R Z7720 u30 30) u94 94) u116 116),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z585,(R (R Z5668 u48 48) u112 112),Z585,Z585⟩,⟨(R (R Z1630 u24 24) u30 30),(R (R (R Z6523 u30 30) u94 94) u116 116),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u113 Z2540 113),Z7161,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3517,(R Z7852 u116 116),Z3517,Z3517⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z5859 u48 48) u112 112),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1835,Z6700,Z1835,Z1835⟩,⟨(R u86 Z2795 86),Z7295,(R u86 Z2795 86),(R u86 Z2795 86)⟩,Z3756⟩⟩,⟨⟨⟨Z163,Z4867,Z163,Z163⟩,⟨Z1168,(R (R Z6128 u30 30) u94 94),Z1168,Z1168⟩,⟨Z2121,(R (R Z6849 u68 68) u104 104),Z2121,Z2121⟩,⟨(R u124 Z3120 124),(R Z7657 u116 116),(R u124 Z3120 124),(R u124 Z3120 124)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),(R (R Z5153 u48 48) u112 112),(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨Z1370,Z6328,Z1370,Z1370⟩,⟨Z2340,(R (R Z7042 u30 30) u94 94),Z2340,Z2340⟩,⟨(R u127 (R u124 Z3297 124) 127),Z7743,(R u127 (R u124 Z3297 124) 127),(R u127 (R u124 Z3297 124) 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z5754 u38 38) u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1735 u38 38),Z6555,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2576 113),(R (R Z7191 u30 30) u94 94),(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3595⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5968 u68 68),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1896 u38 38),(R Z6736 u68 68),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z2846 127),(R (R Z7352 u30 30) u94 94),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4011,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z967 u84 84),(R Z6011 u68 68),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1958,(R (R (R Z6768 u30 30) u68 68) u94 94),Z1958,Z1958⟩,⟨(R u113 Z2943 113),(R (R Z7440 u30 30) u94 94),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4911 u76 76),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1267,Z6184,Z1267,Z1267⟩,⟨Z2150,(R (R Z6882 u68 68) u116 116),Z2150,Z2150⟩,⟨Z3198,(R Z7685 u116 116),Z3198,Z3198⟩⟩,⟨⟨Z478,(R Z5533 u38 38),Z478,Z478⟩,⟨(R u20 Z1411 20),Z6448,(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨(R (R Z2397 u106 106) u112 112),(R (R Z7107 u30 30) u94 94),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨Z3393,(R (R Z7779 u104 104) u116 116),Z3393,Z3393⟩⟩,⟨⟨Z715,(R Z5802 u38 38),Z715,Z715⟩,⟨Z1798,Z6612,Z1798,Z1798⟩,⟨(R u113 Z2727 113),(R (R (R Z7245 u30 30) u94 94) u116 116),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3663⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4678 u48 48) u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1048 u22 22),Z6052,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2001,(R Z6817 u68 68),Z2001,Z2001⟩,⟨Z2990,(R (R Z7582 u30 30) u94 94),Z2990,Z2990⟩⟩,⟨⟨Z291,(R (R (R Z4987 u48 48) u76 76) u112 112),Z291,Z291⟩,⟨Z1298,Z6212,Z1298,Z1298⟩,⟨Z2229,Z6934,Z2229,Z2229⟩,⟨(R Z3229 u94 94),(R (R (R Z7705 u30 30) u94 94) u104 104),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u15 Z519 15),(R Z5589 u38 38),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1499,(R (R Z6500 u30 30) u94 94),Z1499,Z1499⟩,⟨(R u113 Z2526 113),Z7132,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3458,(R (R Z7830 u104 104) u116 116),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z5832 u48 48) u112 112),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1823,(R Z6663 u116 116),Z1823,Z1823⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z7274 u104 104),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4809 u48 48) u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u86 Z1121 86),(R Z6092 u116 116),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R Z2053 u38 38),(R (R (R (R Z6836 u30 30) u68 68) u94 94) u116 116),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u127 Z3061 127),(R (R Z7639 u30 30) u94 94),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z344 79),(R (R (R Z5043 u48 48) u76 76) u112 112),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1334,Z6264,Z1334,Z1334⟩,⟨Z2295,(R (R Z6988 u30 30) u94 94),Z2295,Z2295⟩,⟨(R u127 Z3258 127),(R (R Z7725 u30 30) u94 94),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z589,(R (R Z5702 u48 48) u112 112),Z589,Z589⟩,⟨(R Z1655 u94 94),(R (R Z6530 u30 30) u94 94),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u49 Z2544 49),Z7166,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3538⟩,⟨⟨(R u15 Z759 15),Z5883,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1846,(R Z6713 u68 68),Z1846,Z1846⟩,⟨Z2800,Z7330,Z2800,Z2800⟩,Z3769⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R (R Z4872 u38 38) u48 48) u112 112),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u88 (R u86 Z1212 86) 88),Z6136,(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R Z2133 u106 106),(R (R Z6856 u68 68) u104 104),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3124,Z7663,Z3124,Z3124⟩⟩,⟨⟨(R u1 Z426 1),(R (R (R Z5174 u48 48) u106 106) u112 112),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1381,(R Z6339 u116 116),Z1381,Z1381⟩,⟨Z2345,(R Z7046 u104 104),Z2345,Z2345⟩,⟨Z3319,(R (R Z7751 u104 104) u116 116),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z5764 u48 48) u112 112),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1751,Z6563,Z1751,Z1751⟩,⟨(R u49 Z2597 49),(R Z7220 u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3616⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5982 u68 68),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1901,(R Z6742 u68 68),Z1901,Z1901⟩,⟨(R u127 Z2852 127),Z7361,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3845⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4553 u38 38),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u20 Z974 20),(R (R Z6018 u68 68) u116 116),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1968,(R (R Z6776 u68 68) u116 116),Z1968,Z1968⟩,⟨(R u113 Z2953 113),Z7448,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R Z4918 u76 76),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1280,Z6194,Z1280,Z1280⟩,⟨Z2154,(R (R Z6890 u30 30) u94 94),Z2154,Z2154⟩,⟨Z3208,(R (R Z7691 u30 30) u94 94),Z3208,Z3208⟩⟩,⟨⟨Z484,(R Z5544 u106 106),Z484,Z484⟩,⟨(R u124 Z1433 124),Z6459,(R u124 Z1433 124),(R u124 Z1433 124)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7116,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3413,(R Z7798 u104 104),Z3413,Z3413⟩⟩,⟨⟨(R Z721 u94 94),(R Z5808 u38 38),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1809,(R Z6619 u116 116),Z1809,Z1809⟩,⟨(R u113 Z2739 113),(R Z7250 u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4710 u48 48) u112 112),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u86 Z1058 86),Z6063,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2022,(R (R Z6822 u68 68) u104 104),Z2022,Z2022⟩,⟨(R u124 Z3004 124),(R (R Z7586 u30 30) u94 94),(R u124 Z3004 124),(R u124 Z3004 124)⟩⟩,⟨⟨(R u15 Z302 15),(R (R Z5005 u76 76) u106 106),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1308,Z6220,Z1308,Z1308⟩,⟨Z2238,Z6969,Z2238,Z2238⟩,⟨(R u63 Z3244 63),(R (R Z7711 u30 30) u94 94),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z5613 u48 48) u112 112),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z6508 u30 30) u94 94) u104 104),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2531 113),Z7136,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3467,Z7836,Z3467,Z3467⟩⟩,⟨⟨(R u79 Z745 79),(R Z5840 u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1827,Z6675,Z1827,Z1827⟩,⟨(R u86 Z2783 86),(R Z7280 u116 116),(R u86 Z2783 86),(R u86 Z2783 86)⟩,Z3729⟩⟩,⟨⟨⟨(R Z139 u68 68),(R Z4829 u38 38),(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R Z1151 u24 24),Z6103,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2090,(R Z6840 u68 68),Z2090,Z2090⟩,⟨(R u124 Z3101 124),Z7643,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨Z366,Z5088,Z366,Z366⟩,⟨Z1338,Z6287,Z1338,Z1338⟩,⟨Z2326,Z6995,Z2326,Z2326⟩,⟨(R u127 Z3263 127),(R (R Z7729 u30 30) u94 94),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z5722 u38 38),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6536,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2548 49),Z7172,(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3553⟩,⟨⟨(R u15 Z764 15),(R Z5955 u68 68),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R (R Z1868 u68 68) u116 116),(R (R (R Z6720 u30 30) u68 68) u94 94),(R (R Z1868 u68 68) u116 116),(R (R Z1868 u68 68) u116 116)⟩,⟨(R u63 Z2814 63),Z7339,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z4879 u48 48) u112 112),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z6147,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2138,(R (R Z6863 u68 68) u104 104),Z2138,Z2138⟩,⟨(R u127 Z3151 127),(R Z7669 u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z5183 u48 48) u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1392,(R (R Z6408 u30 30) u94 94),Z1392,Z1392⟩,⟨Z2355,(R Z7050 u116 116),Z2355,Z2355⟩,⟨Z3325,(R Z7756 u116 116),Z3325,Z3325⟩⟩,⟨⟨Z682,(R (R Z5775 u48 48) u112 112),Z682,Z682⟩,⟨(R Z1760 u106 106),Z6580,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2633 113),Z7233,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3620⟩,⟨⟨(R u86 Z907 86),(R (R (R Z5988 u30 30) u68 68) u94 94),(R u86 Z907 86),(R u86 Z907 86)⟩,⟨Z1911,(R Z6751 u68 68),Z1911,Z1911⟩,⟨(R Z2881 u24 24),(R Z7392 u116 116),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3875,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u20 Z924 20),(R Z5995 u68 68),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1919,(R (R Z6757 u68 68) u104 104),Z1919,Z1919⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z7427 u104 104),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u65 Z238 65),Z4891,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1248,(R Z6159 u116 116),Z1248,Z1248⟩,⟨Z2143,(R Z6870 u68 68),Z2143,Z2143⟩,⟨(R u127 Z3163 127),Z7674,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z5469 u48 48) u112 112),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1397,(R Z6424 u104 104),Z1397,Z1397⟩,⟨(R (R Z2372 u38 38) u48 48),Z7062,(R (R Z2372 u38 38) u48 48),(R (R Z2372 u38 38) u48 48)⟩,⟨Z3372,Z7761,Z3372,Z3372⟩⟩,⟨⟨(R Z695 u30 30),(R (R Z5789 u38 38) u106 106),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1783,(R Z6591 u116 116),Z1783,Z1783⟩,⟨(R u20 Z2657 20),(R (R Z7238 u30 30) u94 94),(R u20 Z2657 20),(R u20 Z2657 20)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4606 u38 38) u48 48) u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u20 Z985 20),(R Z6028 u68 68),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨(R Z1973 u104 104),(R Z6787 u68 68),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2965,(R (R Z7471 u104 104) u116 116),Z2965,Z2965⟩⟩,⟨⟨Z282,(R Z4969 u76 76),Z282,Z282⟩,⟨Z1287,Z6200,Z1287,Z1287⟩,⟨Z2191,Z6905,Z2191,Z2191⟩,⟨Z3217,(R (R Z7696 u30 30) u94 94),Z3217,Z3217⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z5562 u48 48) u112 112),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1490,Z6480,Z1490,Z1490⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R (R Z7121 u30 30) u94 94) u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3432,(R (R Z7820 u104 104) u116 116),Z3432,Z3432⟩⟩,⟨⟨(R u15 Z730 15),(R Z5818 u106 106),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1815,(R Z6636 u104 104),Z1815,Z1815⟩,⟨Z2753,(R Z7258 u104 104),Z2753,Z2753⟩,Z3694⟩⟩,⟨⟨⟨(R Z87 u68 68),(R (R Z4742 u38 38) u76 76),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R u88 (R u86 Z1106 86) 88),Z6079,(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z2029,(R (R (R Z6829 u30 30) u68 68) u94 94),Z2029,Z2029⟩,⟨(R u63 Z3037 63),Z7621,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z328 79),(R Z5020 u76 76),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1318,Z6228,Z1318,Z1318⟩,⟨Z2246,(R Z6979 u116 116),Z2246,Z2246⟩,⟨(R u127 Z3251 127),(R (R (R Z7716 u30 30) u94 94) u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z576,(R (R Z5643 u48 48) u112 112),Z576,Z576⟩,⟨(R (R Z1627 u24 24) u30 30),(R (R Z6520 u30 30) u94 94),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u113 Z2536 113),Z7158,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3495,Z7845,Z3495,Z3495⟩⟩,⟨⟨(R u79 Z750 79),(R Z5851 u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1832,(R Z6691 u116 116),Z1832,Z1832⟩,⟨(R u86 Z2792 86),Z7289,(R u86 Z2792 86),(R u86 Z2792 86)⟩,Z3745⟩⟩,⟨⟨⟨Z159,(R Z4859 u38 38),Z159,Z159⟩,⟨(R u88 Z1159 88),Z6120,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2107,(R (R Z6845 u68 68) u116 116),Z2107,Z2107⟩,⟨(R u124 Z3116 124),(R Z7649 u116 116),(R u124 Z3116 124),(R u124 Z3116 124)⟩⟩,⟨⟨(R Z379 u24 24),(R Z5141 u106 106),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1364,Z6311,Z1364,Z1364⟩,⟨Z2331,(R Z7035 u116 116),Z2331,Z2331⟩,⟨(R u127 Z3292 127),Z7736,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z5743 u48 48) u112 112),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1712,Z6548,Z1712,Z1712⟩,⟨(R u113 Z2573 113),Z7183,(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3579⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R Z5962 u68 68),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R Z1892 u38 38),(R Z6730 u68 68),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u127 Z2837 127),(R (R Z7349 u30 30) u94 94),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3881,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z964 u84 84),(R (R Z6004 u68 68) u104 104),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1955,(R (R Z6761 u68 68) u116 116),Z1955,Z1955⟩,⟨(R u49 Z2927 49),(R (R Z7434 u30 30) u94 94),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z249,(R (R Z4900 u48 48) u112 112),Z249,Z249⟩,⟨Z1262,Z6172,Z1262,Z1262⟩,⟨Z2147,(R (R Z6875 u68 68) u116 116),Z2147,Z2147⟩,⟨Z3175,Z7680,Z3175,Z3175⟩⟩,⟨⟨Z471,(R (R Z5503 u48 48) u112 112),Z471,Z471⟩,⟨(R u20 Z1405 20),(R Z6438 u116 116),(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨Z2394,Z7081,Z2394,Z2394⟩,⟨Z3378,(R Z7766 u116 116),Z3378,Z3378⟩⟩,⟨⟨Z708,(R (R Z5797 u38 38) u106 106),Z708,Z708⟩,⟨Z1789,Z6607,Z1789,Z1789⟩,⟨(R u49 Z2706 49),(R (R Z7242 u30 30) u94 94),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4658 u48 48) u106 106) u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R u20 Z995 20) u24 24),Z6035,(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,⟨Z1977,(R (R Z6811 u68 68) u104 104),Z1977,Z1977⟩,⟨(R Z2986 u60 60),(R (R Z7578 u30 30) u94 94),(R Z2986 u60 60),(R Z2986 u60 60)⟩⟩,⟨⟨Z288,(R Z4980 u76 76),Z288,Z288⟩,⟨Z1292,(R Z6206 u104 104),Z1292,Z1292⟩,⟨Z2219,Z6916,Z2219,Z2219⟩,⟨(R Z3226 u94 94),(R (R (R Z7702 u30 30) u94 94) u116 116),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R Z5577 u48 48) u112 112),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R Z1495 u94 94),(R (R Z6495 u30 30) u94 94),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u49 Z2518 49),(R (R Z7126 u30 30) u94 94),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3451,(R Z7826 u104 104),Z3451,Z3451⟩⟩,⟨⟨(R u15 Z735 15),Z5825,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1820,Z6656,Z1820,Z1820⟩,⟨(R Z2775 u22 22),Z7271,(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3701⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4758,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 (R u86 Z1114 86) 88),Z6087,(R u88 (R u86 Z1114 86) 88),(R u88 (R u86 Z1114 86) 88)⟩,⟨Z2049,(R (R (R Z6833 u30 30) u68 68) u94 94),Z2049,Z2049⟩,⟨(R u127 (R u124 Z3051 124) 127),(R (R Z7635 u30 30) u94 94),(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨(R u79 Z340 79),(R (R (R (R Z5038 u48 48) u76 76) u106 106) u112 112),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1328,(R (R Z6250 u30 30) u94 94),Z1328,Z1328⟩,⟨(R Z2264 u48 48),(R (R Z6984 u30 30) u94 94),(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨(R u127 Z3255 127),(R (R Z7722 u30 30) u94 94),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z586,(R (R (R Z5676 u38 38) u48 48) u112 112),Z586,Z586⟩,⟨(R u88 Z1649 88),(R (R (R Z6524 u30 30) u94 94) u116 116),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2541,Z7162,Z2541,Z2541⟩,Z3522⟩,⟨⟨(R u79 Z754 79),(R (R Z5863 u48 48) u112 112),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1836,(R Z6702 u116 116),Z1836,Z1836⟩,⟨(R u86 Z2797 86),Z7297,(R u86 Z2797 86),(R u86 Z2797 86)⟩,Z3763⟩⟩,⟨⟨⟨Z194,(R Z4868 u38 38),Z194,Z194⟩,⟨Z1181,Z6131,Z1181,Z1181⟩,⟨Z2122,(R Z6851 u68 68),Z2122,Z2122⟩,⟨(R u124 (R Z3121 u116 116) 124),(R Z7660 u104 104),(R u124 (R Z3121 u116 116) 124),(R u124 (R Z3121 u116 116) 124)⟩⟩,⟨⟨Z406,Z5154,Z406,Z406⟩,⟨Z1371,Z6331,Z1371,Z1371⟩,⟨Z2342,Z7043,Z2342,Z2342⟩,⟨(R u127 Z3299 127),(R Z7748 u104 104),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z5756 u38 38),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1736,Z6556,Z1736,Z1736⟩,⟨(R u113 Z2577 113),Z7197,(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3613⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5972 u68 68),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1897,(R (R (R Z6737 u30 30) u68 68) u94 94),Z1897,Z1897⟩,⟨(R u127 Z2847 127),Z7354,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4034 u48 48) u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z969,(R Z6012 u68 68),Z969,Z969⟩,⟨Z1959,(R (R Z6772 u68 68) u104 104),Z1959,Z1959⟩,⟨(R u113 Z2946 113),(R (R (R Z7441 u30 30) u94 94) u116 116),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R (R Z4912 u38 38) u76 76),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1268,Z6188,Z1268,Z1268⟩,⟨Z2151,(R Z6883 u68 68),Z2151,Z2151⟩,⟨(R Z3199 u30 30),(R Z7686 u116 116),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨Z480,(R Z5535 u106 106),Z480,Z480⟩,⟨Z1421,(R (R Z6450 u30 30) u94 94),Z1421,Z1421⟩,⟨(R Z2399 u106 106),(R Z7111 u104 104),(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨Z3397,(R Z7788 u116 116),Z3397,Z3397⟩⟩,⟨⟨(R Z718 u94 94),(R (R (R Z5803 u38 38) u48 48) u112 112),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1799,Z6615,Z1799,Z1799⟩,⟨(R u113 Z2731 113),(R (R Z7246 u30 30) u94 94),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4680 u48 48) u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u86 Z1051 86),Z6056,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2002,(R (R (R Z6818 u30 30) u68 68) u94 94),Z2002,Z2002⟩,⟨(R u124 Z2992 124),(R (R Z7583 u30 30) u94 94),(R u124 Z2992 124),(R u124 Z2992 124)⟩⟩,⟨⟨(R u86 Z292 86),(R (R (R Z4998 u48 48) u76 76) u112 112),(R u86 Z292 86),(R u86 Z292 86)⟩,⟨Z1302,Z6215,Z1302,Z1302⟩,⟨Z2230,(R (R Z6935 u30 30) u94 94),Z2230,Z2230⟩,⟨(R u63 Z3235 63),(R (R Z7707 u30 30) u94 94),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z531 15),Z5598,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z6503 u30 30) u94 94),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2527 113),Z7133,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3460,(R (R Z7831 u104 104) u116 116),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z5834 u48 48) u112 112),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1824,Z6667,Z1824,Z1824⟩,⟨(R (R Z2779 u22 22) u38 38),(R (R Z7275 u104 104) u116 116),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4816,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R u86 Z1127 86) u94 94),Z6095,(R (R u86 Z1127 86) u94 94),(R (R u86 Z1127 86) u94 94)⟩,⟨(R (R Z2056 u38 38) u48 48),(R (R (R Z6837 u30 30) u68 68) u94 94),(R (R Z2056 u38 38) u48 48),(R (R Z2056 u38 38) u48 48)⟩,⟨(R u127 Z3062 127),(R (R (R Z7640 u30 30) u94 94) u116 116),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z346 79),(R (R (R Z5047 u48 48) u76 76) u112 112),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1335 u94 94),Z6272,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2300,(R (R (R Z6989 u30 30) u94 94) u116 116),Z2300,Z2300⟩,⟨(R u127 Z3259 127),(R (R Z7726 u30 30) u94 94),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z590,(R Z5708 u38 38),Z590,Z590⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6531 u30 30) u94 94),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2545 49),(R Z7167 u116 116),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3539⟩,⟨⟨(R u15 Z760 15),Z5907,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z6714 u68 68),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨Z2806,(R (R Z7332 u30 30) u94 94),Z2806,Z2806⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4876 u106 106),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u88 (R u86 Z1222 86) 88),Z6139,(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R Z2134 u106 106),(R Z6857 u68 68),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u63 Z3127 63),(R Z7664 u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z434 65),(R Z5175 u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1388,Z6343,Z1388,Z1388⟩,⟨Z2347,Z7047,Z2347,Z2347⟩,⟨Z3320,(R Z7753 u104 104),Z3320,Z3320⟩⟩,⟨⟨Z669,(R Z5768 u106 106),Z669,Z669⟩,⟨Z1754,Z6568,Z1754,Z1754⟩,⟨(R u49 Z2598 49),(R Z7224 u116 116),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3617⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5984 u68 68),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1905,(R Z6744 u68 68),Z1905,Z1905⟩,⟨Z2855,(R (R Z7380 u104 104) u116 116),Z2855,Z2855⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4554 u38 38),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z978 20),(R (R Z6019 u68 68) u116 116),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z1969,(R Z6778 u68 68),Z1969,Z1969⟩,⟨(R u113 Z2955 113),Z7463,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z275,(R Z4952 u76 76),Z275,Z275⟩,⟨Z1282,Z6195,Z1282,Z1282⟩,⟨Z2155,Z6891,Z2155,Z2155⟩,⟨Z3209,(R (R Z7692 u30 30) u94 94),Z3209,Z3209⟩⟩,⟨⟨Z485,(R (R Z5547 u48 48) u112 112),Z485,Z485⟩,⟨(R (R Z1441 u76 76) u84 84),Z6460,(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7117,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3415,(R Z7799 u104 104),Z3415,Z3415⟩⟩,⟨⟨(R Z722 u94 94),(R (R (R Z5811 u38 38) u48 48) u112 112),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1811,Z6623,Z1811,Z1811⟩,⟨(R u113 Z2743 113),Z7251,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4718 u48 48) u112 112),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1065,Z6067,Z1065,Z1065⟩,⟨(R Z2024 u104 104),(R Z6824 u68 68),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u124 Z3006 124),(R (R Z7587 u30 30) u94 94),(R u124 Z3006 124),(R u124 Z3006 124)⟩⟩,⟨⟨(R u15 Z305 15),(R (R (R Z5008 u48 48) u76 76) u112 112),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R Z1309 u30 30),(R Z6222 u116 116),(R Z1309 u30 30),(R Z1309 u30 30)⟩,⟨Z2240,(R (R Z6971 u30 30) u94 94),Z2240,Z2240⟩,⟨(R u63 Z3247 63),(R (R (R Z7712 u30 30) u94 94) u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z556 79),(R (R (R Z5621 u38 38) u48 48) u112 112),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z6511 u30 30) u94 94),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2532 113),(R Z7152 u104 104),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3488,(R Z7837 u116 116),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z746 79),(R Z5842 u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1828,Z6676,Z1828,Z1828⟩,⟨(R u86 Z2788 86),Z7281,(R u86 Z2788 86),(R u86 Z2788 86)⟩,Z3735⟩⟩,⟨⟨⟨Z146,(R (R Z4834 u48 48) u112 112),Z146,Z146⟩,⟨(R Z1153 u24 24),Z6104,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2096,(R (R Z6841 u68 68) u104 104),Z2096,Z2096⟩,⟨(R u124 Z3107 124),(R Z7645 u104 104),(R u124 Z3107 124),(R u124 Z3107 124)⟩⟩,⟨⟨(R Z374 u24 24),Z5104,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R Z1339 u94 94),Z6292,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2327,Z7000,Z2327,Z2327⟩,⟨(R u63 Z3266 63),(R (R (R Z7730 u30 30) u94 94) u116 116),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z5724 u38 38),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6539,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2549 49),Z7175,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3560⟩,⟨⟨(R u15 Z766 15),(R Z5956 u68 68),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R (R Z1869 u68 68) u104 104) u116 116),(R Z6721 u68 68),(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R (R Z1869 u68 68) u104 104) u116 116)⟩,⟨(R u63 Z2815 63),(R Z7340 u116 116),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4880,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1235,Z6148,Z1235,Z1235⟩,⟨Z2139,(R (R Z6865 u68 68) u104 104),Z2139,Z2139⟩,⟨(R u127 Z3152 127),(R (R Z7670 u104 104) u116 116),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z5187 u48 48) u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1393,Z6411,Z1393,Z1393⟩,⟨Z2358,Z7051,Z2358,Z2358⟩,⟨Z3326,Z7757,Z3326,Z3326⟩⟩,⟨⟨Z689,(R (R Z5779 u48 48) u112 112),Z689,Z689⟩,⟨Z1761,Z6583,Z1761,Z1761⟩,⟨(R u113 Z2634 113),Z7234,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3632⟩,⟨⟨(R u86 Z908 86),(R Z5990 u68 68),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨Z1912,(R Z6752 u68 68),Z1912,Z1912⟩,⟨(R Z2883 u24 24),(R Z7396 u116 116),(R Z2883 u24 24),(R Z2883 u24 24)⟩,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3878,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z960,(R Z5996 u68 68),Z960,Z960⟩,⟨Z1920,(R Z6758 u68 68),Z1920,Z1920⟩,⟨Z2912,Z7429,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4894 u48 48) u112 112),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1251,Z6163,Z1251,Z1251⟩,⟨Z2144,(R (R Z6871 u68 68) u116 116),Z2144,Z2144⟩,⟨(R u127 Z3164 127),(R Z7675 u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z455,(R (R (R Z5477 u38 38) u48 48) u112 112),Z455,Z455⟩,⟨(R u20 Z1399 20),Z6426,(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨Z2382,Z7067,Z2382,Z2382⟩,⟨Z3373,Z7762,Z3373,Z3373⟩⟩,⟨⟨Z702,(R Z5791 u38 38),Z702,Z702⟩,⟨Z1786,Z6595,Z1786,Z1786⟩,⟨(R u20 Z2666 20),(R (R Z7239 u30 30) u94 94),(R u20 Z2666 20),(R u20 Z2666 20)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4634 u48 48) u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u20 Z986 20),Z6031,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R Z1974 u104 104),(R (R Z6790 u68 68) u116 116),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2982,(R Z7473 u104 104),Z2982,Z2982⟩⟩,⟨⟨(R u86 Z285 86),(R (R Z4970 u38 38) u76 76),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1288,Z6202,Z1288,Z1288⟩,⟨Z2204,(R (R Z6906 u30 30) u94 94),Z2204,Z2204⟩,⟨Z3220,(R (R Z7697 u30 30) u94 94),Z3220,Z3220⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R (R Z5568 u48 48) u106 106) u112 112),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1491,(R Z6482 u116 116),Z1491,Z1491⟩,⟨(R u49 Z2510 49),(R (R Z7123 u30 30) u94 94),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3433,(R Z7822 u104 104),Z3433,Z3433⟩⟩,⟨⟨(R u15 Z731 15),(R (R (R Z5819 u48 48) u106 106) u112 112),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1817,(R Z6640 u104 104),Z1817,Z1817⟩,⟨Z2755,Z7260,Z2755,Z2755⟩,Z3696⟩⟩,⟨⟨⟨Z88,(R (R Z4744 u76 76) u106 106),Z88,Z88⟩,⟨(R u86 Z1108 86),Z6080,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z2036,(R (R (R Z6830 u30 30) u68 68) u94 94),Z2036,Z2036⟩,⟨(R u127 (R u124 Z3045 124) 127),(R Z7630 u116 116),(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨(R u79 Z331 79),(R (R (R Z5022 u38 38) u76 76) u106 106),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1322,Z6230,Z1322,Z1322⟩,⟨Z2251,Z6980,Z2251,Z2251⟩,⟨(R u127 Z3252 127),(R (R (R Z7717 u30 30) u94 94) u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z579,(R (R Z5647 u48 48) u112 112),Z579,Z579⟩,⟨(R (R Z1628 u24 24) u30 30),(R (R (R Z6521 u30 30) u94 94) u116 116),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R u113 Z2537 113),Z7159,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3496,(R Z7850 u116 116),Z3496,Z3496⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z5853 u48 48) u112 112),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1833,Z6695,Z1833,Z1833⟩,⟨Z2793,(R Z7291 u116 116),Z2793,Z2793⟩,Z3746⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z4861 u106 106),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u88 Z1161 88),Z6123,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2108,(R Z6846 u68 68),Z2108,Z2108⟩,⟨(R u124 (R Z3118 u116 116) 124),Z7650,(R u124 (R Z3118 u116 116) 124),(R u124 (R Z3118 u116 116) 124)⟩⟩,⟨⟨(R u88 Z382 88),(R (R Z5144 u48 48) u112 112),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1366,Z6312,Z1366,Z1366⟩,⟨Z2338,Z7037,Z2338,Z2338⟩,⟨(R u127 Z3294 127),(R Z7738 u116 116),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z5747 u48 48) u112 112),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1733 u38 38),Z6551,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u113 Z2574 113),(R Z7185 u116 116),(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3589⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5963 u68 68),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1893 u38 38),(R Z6731 u68 68),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z2840 127),(R (R (R Z7350 u30 30) u94 94) u116 116),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3885,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z965 u84 84),(R Z6007 u68 68),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1956,(R Z6763 u68 68),Z1956,Z1956⟩,⟨(R u49 Z2932 49),(R (R Z7436 u30 30) u94 94),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z258,(R Z4906 u76 76),Z258,Z258⟩,⟨Z1264,Z6174,Z1264,Z1264⟩,⟨Z2148,(R (R Z6878 u68 68) u116 116),Z2148,Z2148⟩,⟨Z3177,(R Z7682 u116 116),Z3177,Z3177⟩⟩,⟨⟨Z472,Z5510,Z472,Z472⟩,⟨Z1406,(R Z6439 u116 116),Z1406,Z1406⟩,⟨(R (R Z2395 u106 106) u112 112),(R (R Z7096 u30 30) u94 94),(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨Z3380,(R Z7767 u116 116),Z3380,Z3380⟩⟩,⟨⟨Z710,(R (R (R (R Z5798 u38 38) u48 48) u106 106) u112 112),Z710,Z710⟩,⟨Z1796,Z6608,Z1796,Z1796⟩,⟨(R u49 Z2707 49),(R (R Z7243 u30 30) u94 94),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4659 u48 48) u106 106) u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1023,Z6036,Z1023,Z1023⟩,⟨Z1978,(R (R Z6815 u68 68) u116 116),Z1978,Z1978⟩,⟨(R Z2987 u60 60),(R (R Z7580 u30 30) u94 94),(R Z2987 u60 60),(R Z2987 u60 60)⟩⟩,⟨⟨(R u86 Z289 86),(R Z4981 u76 76),(R u86 Z289 86),(R u86 Z289 86)⟩,⟨Z1296,(R Z6208 u104 104),Z1296,Z1296⟩,⟨Z2223,Z6920,Z2223,Z2223⟩,⟨(R Z3227 u94 94),(R (R Z7703 u30 30) u94 94),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨Z512,(R (R Z5581 u48 48) u112 112),Z512,Z512⟩,⟨(R Z1496 u94 94),(R (R Z6496 u30 30) u94 94),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2524 49),(R (R Z7127 u30 30) u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3452,(R (R Z7827 u104 104) u116 116),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z5828 u48 48) u112 112),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1821,Z6659,Z1821,Z1821⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z7272 u104 104),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3703⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4761 u106 106),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 (R u86 Z1115 86) 88),Z6088,(R u88 (R u86 Z1115 86) 88),(R u88 (R u86 Z1115 86) 88)⟩,⟨(R (R Z2051 u38 38) u48 48),(R (R (R Z6834 u30 30) u68 68) u94 94),(R (R Z2051 u38 38) u48 48),(R (R Z2051 u38 38) u48 48)⟩,⟨(R u127 Z3056 127),(R (R (R Z7636 u30 30) u94 94) u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z5039 u76 76) u106 106),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1329,(R (R Z6252 u30 30) u94 94),Z1329,Z1329⟩,⟨(R u124 Z2276 124),(R (R (R Z6985 u30 30) u94 94) u104 104),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u127 Z3256 127),(R (R Z7723 u30 30) u94 94),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z587,(R (R Z5683 u48 48) u112 112),Z587,Z587⟩,⟨(R u88 Z1650 88),(R (R Z6527 u30 30) u94 94),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2542 49),Z7163,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3524⟩,⟨⟨(R u79 Z755 79),(R (R Z5865 u48 48) u112 112),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1837,(R Z6703 u116 116),Z1837,Z1837⟩,⟨(R u86 Z2798 86),(R Z7300 u104 104),(R u86 Z2798 86),(R u86 Z2798 86)⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4870 u38 38),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u88 (R u86 Z1210 86) 88),Z6132,(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R Z2130 u106 106),(R (R Z6853 u68 68) u116 116),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u124 (R Z3122 u116 116) 124),Z7661,(R u124 (R Z3122 u116 116) 124),(R u124 (R Z3122 u116 116) 124)⟩⟩,⟨⟨(R u1 Z414 1),(R (R (R Z5161 u38 38) u48 48) u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1375,Z6336,Z1375,Z1375⟩,⟨Z2343,Z7044,Z2343,Z2343⟩,⟨Z3317,(R Z7749 u104 104),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z658 79),(R (R (R Z5757 u38 38) u48 48) u112 112),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1737 u38 38),(R Z6558 u116 116),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2593 u116 116),Z7201,(R Z2593 u116 116),(R Z2593 u116 116)⟩,Z3614⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z5978 u68 68),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1899,(R Z6738 u68 68),Z1899,Z1899⟩,⟨(R u127 Z2849 127),Z7356,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z4106 u48 48) u76 76) u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u20 Z972 20),(R Z6015 u68 68),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z1960,(R Z6773 u68 68),Z1960,Z1960⟩,⟨(R u113 Z2947 113),(R (R Z7443 u30 30) u94 94),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R (R Z4914 u76 76) u106 106),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1273,(R (R Z6190 u30 30) u94 94),Z1273,Z1273⟩,⟨Z2152,Z6884,Z2152,Z2152⟩,⟨(R Z3200 u30 30),(R (R Z7688 u30 30) u94 94),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨Z482,(R (R Z5538 u48 48) u112 112),Z482,Z482⟩,⟨(R u124 Z1424 124),(R (R Z6452 u30 30) u94 94),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R (R Z2400 u106 106) u112 112),Z7114,(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,⟨Z3399,(R Z7795 u116 116),Z3399,Z3399⟩⟩,⟨⟨Z719,(R Z5804 u38 38),Z719,Z719⟩,⟨Z1800,Z6616,Z1800,Z1800⟩,⟨(R u113 Z2732 113),(R (R Z7247 u30 30) u94 94),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3666⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4694 u48 48) u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u86 Z1052 86),(R (R Z6059 u30 30) u94 94),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2015,(R Z6819 u68 68),Z2015,Z2015⟩,⟨(R u124 Z2995 124),(R (R Z7584 u30 30) u94 94),(R u124 Z2995 124),(R u124 Z2995 124)⟩⟩,⟨⟨(R u86 Z293 86),(R Z5002 u76 76),(R u86 Z293 86),(R u86 Z293 86)⟩,⟨Z1303,Z6216,Z1303,Z1303⟩,⟨Z2236,(R (R Z6960 u30 30) u94 94),Z2236,Z2236⟩,⟨(R u63 Z3239 63),(R (R (R Z7709 u30 30) u94 94) u116 116),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z5599 u38 38),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z6504 u30 30) u94 94),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2529 113),(R Z7134 u116 116),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3464,Z7833,Z3464,Z3464⟩⟩,⟨⟨(R u79 Z743 79),(R Z5838 u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1825,Z6668,Z1825,Z1825⟩,⟨Z2781,(R Z7277 u104 104),Z2781,Z2781⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4819 u106 106),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1129,Z6100,Z1129,Z1129⟩,⟨Z2083,(R (R (R Z6838 u30 30) u68 68) u94 94),Z2083,Z2083⟩,⟨(R u127 Z3063 127),(R (R Z7641 u30 30) u94 94),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z349,(R (R (R Z5051 u48 48) u76 76) u112 112),Z349,Z349⟩,⟨(R Z1336 u94 94),Z6280,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2318,(R (R Z6990 u30 30) u94 94),Z2318,Z2318⟩,⟨(R u127 Z3260 127),(R (R (R Z7727 u30 30) u94 94) u116 116),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z591,(R (R Z5713 u48 48) u112 112),Z591,Z591⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6532 u30 30) u94 94),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2546 49),Z7169,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3540⟩,⟨⟨(R u15 Z761 15),Z5915,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R Z1866 u68 68) u104 104),(R Z6715 u68 68),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u63 Z2808 63),Z7333,(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3774⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4877,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u88 (R u86 Z1223 86) 88),Z6140,(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2135,(R (R Z6860 u68 68) u116 116),Z2135,Z2135⟩,⟨(R u63 Z3128 63),(R Z7667 u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z437 65),(R Z5177 u106 106),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1389,Z6348,Z1389,Z1389⟩,⟨Z2348,Z7048,Z2348,Z2348⟩,⟨Z3322,Z7754,Z3322,Z3322⟩⟩,⟨⟨Z671,(R (R (R Z5770 u48 48) u106 106) u112 112),Z671,Z671⟩,⟨Z1757,Z6571,Z1757,Z1757⟩,⟨(R u49 Z2610 49),(R (R Z7227 u30 30) u94 94),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3618⟩,⟨⟨Z864,(R (R (R Z5986 u30 30) u68 68) u94 94),Z864,Z864⟩,⟨Z1906,(R Z6747 u68 68),Z1906,Z1906⟩,⟨Z2859,(R Z7385 u116 116),Z2859,Z2859⟩,Z3848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4570,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 Z979 20),(R Z6023 u68 68),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z1970,(R Z6781 u68 68),Z1970,Z1970⟩,⟨(R u113 Z2956 113),(R Z7468 u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u86 Z276 86),(R (R (R Z4962 u48 48) u76 76) u112 112),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1283,Z6196,Z1283,Z1283⟩,⟨Z2156,Z6895,Z2156,Z2156⟩,⟨Z3211,(R (R Z7693 u30 30) u94 94),Z3211,Z3211⟩⟩,⟨⟨Z491,Z5548,Z491,Z491⟩,⟨Z1447,Z6464,Z1447,Z1447⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z7118 u30 30) u94 94),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3417,Z7814,Z3417,Z3417⟩⟩,⟨⟨(R Z723 u94 94),(R (R (R Z5813 u38 38) u48 48) u112 112),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1812,Z6624,Z1812,Z1812⟩,⟨(R u113 Z2744 113),Z7253,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4733 u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1075,Z6071,Z1075,Z1075⟩,⟨(R Z2025 u104 104),(R Z6825 u68 68),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R Z3016 u106 106),(R Z7594 u116 116),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z5012 u38 38) u76 76),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1311 u30 30),(R Z6223 u116 116),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2241,Z6972,Z2241,Z2241⟩,⟨(R u127 Z3248 127),(R (R (R Z7713 u30 30) u94 94) u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z5628 u48 48) u112 112),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z6512 u30 30) u94 94),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2533 113),(R Z7153 u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3489,Z7839,Z3489,Z3489⟩⟩,⟨⟨(R u79 Z747 79),(R (R (R Z5843 u48 48) u106 106) u112 112),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1829,(R Z6679 u116 116),Z1829,Z1829⟩,⟨(R u86 Z2789 86),Z7282,(R u86 Z2789 86),(R u86 Z2789 86)⟩,Z3739⟩⟩,⟨⟨⟨(R u20 Z149 20),(R Z4840 u38 38),(R u20 Z149 20),(R u20 Z149 20)⟩,⟨(R Z1154 u24 24),Z6108,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2099,(R Z6842 u68 68),Z2099,Z2099⟩,⟨(R u124 Z3109 124),Z7646,(R u124 Z3109 124),(R u124 Z3109 124)⟩⟩,⟨⟨(R Z376 u24 24),Z5105,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨(R Z1340 u94 94),Z6298,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2328,(R Z7017 u104 104),Z2328,Z2328⟩,⟨(R u63 Z3268 63),(R (R (R Z7731 u30 30) u94 94) u116 116),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z632 15),(R (R Z5728 u48 48) u112 112),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6540,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2550 49),Z7176,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3566⟩,⟨⟨(R u79 Z786 79),(R Z5958 u68 68),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R Z6724 u68 68) u104 104),(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R (R Z1870 u68 68) u104 104) u116 116)⟩,⟨(R u63 Z2823 63),Z7341,(R u63 Z2823 63),(R u63 Z2823 63)⟩,Z3811⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R (R Z4885 u48 48) u106 106) u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1236,Z6151,Z1236,Z1236⟩,⟨Z2140,(R (R (R Z6866 u68 68) u104 104) u116 116),Z2140,Z2140⟩,⟨(R u127 Z3153 127),(R Z7671 u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z5189 u48 48) u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1394,Z6412,Z1394,Z1394⟩,⟨Z2367,Z7052,Z2367,Z2367⟩,⟨Z3327,Z7758,Z3327,Z3327⟩⟩,⟨⟨(R Z692 u30 30),Z5780,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R Z1762 u106 106),Z6587,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2635 113),(R Z7235 u116 116),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3633⟩,⟨⟨(R Z914 u84 84),(R Z5991 u68 68),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1913,(R (R (R Z6753 u30 30) u68 68) u94 94),Z1913,Z1913⟩,⟨(R Z2884 u24 24),(R (R Z7412 u30 30) u94 94),(R Z2884 u24 24),(R Z2884 u24 24)⟩,Z3866⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29613 ok29613)
