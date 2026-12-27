import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s24041 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 123157382692916) (lf 90117) (lf 90117)) (node (lf 16040452263) (lf 666609714691473420) (lf 16040452263) (lf 16040452263)) (node (lf 139103322218701) (lf 13556940874) (lf 139103322218701) (lf 139103322218701)) (lf 3326211)) (node (node (lf 11476770955) (lf 14966390792) (lf 11476770955) (lf 11476770955)) (node (lf 11585104750433446215706) (lf 120956211920916) (lf 11585104750433446215706) (lf 11585104750433446215706)) (lf 16577781959) (lf 3260741)) (node (node (lf 12013723795) (lf 14966784068) (lf 12013723795) (lf 12013723795)) (node (lf 14497161414) (lf 1062940779310055462) (lf 14497161414) (lf 14497161414)) (lf 16040714415) (lf 3441023)) (node (node (lf 990879889489035404) (lf 8117197971152999383048) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 135804250415303) (lf 14497022040) (lf 135804250415303) (lf 135804250415303)) (lf 16846250203) (lf 112162266251316))) (node (node (node (lf 4630618117) (lf 7896125307828606435400) (lf 4630618117) (lf 4630618117)) (node (lf 102816619585683) (lf 76970377838604) (lf 102816619585683) (lf 102816619585683)) (node (lf 1827035) (lf 950376) (lf 1827035) (lf 1827035)) (lf 3522841)) (node (node (lf 9887797112474236461060) (lf 14966489108) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 4094074909) (lf 801730900605157412) (lf 4094074909) (lf 4094074909)) (lf 7315742763) (lf 3424599)) (node (node (lf 98966516703364) (lf 129757338239036) (lf 98966516703364) (lf 98966516703364)) (node (lf 1053955576194228362) (lf 11409457194) (lf 1053955576194228362) (lf 1053955576194228362)) (lf 16577880243) (lf 119856431841296)) (node (node (lf 1564815) (lf 765686708007419912) (lf 1564815) (lf 1564815)) (node (lf 6510288969) (lf 7785185340) (lf 6510288969) (lf 6510288969)) (lf 139105067180253) (lf 113262180548666))) (node (node (node (lf 4765048839) (lf 117661435084876) (lf 4765048839) (lf 4765048839)) (node (lf 64324987297813) (lf 120955675049996) (lf 64324987297813) (lf 64324987297813)) (lf 942183) (lf 3506473)) (node (node (lf 5301723147) (lf 14966620196) (lf 5301723147) (lf 5301723147)) (node (lf 1459221259681832964) (lf 118758262374436) (lf 1459221259681832964) (lf 1459221259681832964)) (lf 110016824881924623630630988) (lf 3342691)) (node (node (lf 153937533648904) (lf 1004423676470984774) (lf 153937533648904) (lf 153937533648904)) (node (lf 130306960629901) (lf 97863514751026) (lf 130306960629901) (lf 130306960629901)) (lf 16712130803) (lf 98966515908636)) (node (node (lf 3691372583) (lf 990866690986704904) (lf 3691372583) (lf 3691372583)) (node (lf 121510733439179) (lf 129749620686908) (lf 121510733439179) (lf 121510733439179)) (lf 2105535) (lf 123158993305676))) (node (node (node (lf 598025) (lf 136354475212896) (lf 598025) (lf 598025)) (node (lf 135802102669463) (lf 7305712375291212873748) (lf 135802102669463) (lf 135802102669463)) (lf 7315693637) (lf 3391803)) (node (node (lf 149534722342920) (lf 122607895920682) (lf 149534722342920) (lf 149534722342920)) (node (lf 963883583378350214) (lf 91264028999718) (lf 963883583378350214) (lf 963883583378350214)) (lf 1135037413930598604) (lf 3252619)) (node (node (lf 51129237020685) (lf 15838576735) (lf 51129237020685) (lf 51129237020685)) (node (lf 1522279352254513235) (lf 1062947375842918450) (lf 1522279352254513235) (lf 1522279352254513235)) (lf 136905775325369) (lf 9298077833243826683932)) (node (node (lf 1342130966160039946) (lf 8707773004689676255240) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 68725987057755) (lf 1062964968028782660) (lf 68725987057755) (lf 68725987057755)) (lf 8658034785) (lf 138552827412566)))) (node (node (node (node (lf 1138821) (lf 7896107283534492270646) (lf 1138821) (lf 1138821)) (node (lf 1966254) (lf 666609717644263436) (lf 1966254) (lf 1966254)) (node (lf 1135030266232520908) (lf 111058459885642) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 3293453)) (node (node (lf 11476885643) (lf 105015709630476) (lf 11476885643) (lf 11476885643)) (node (lf 138001260044443) (lf 8707836061681529323540) (lf 138001260044443) (lf 138001260044443)) (lf 66528037642343) (lf 3424585)) (node (node (lf 14161436819) (lf 1564856) (lf 14161436819) (lf 14161436819)) (node (lf 1663051) (lf 93463052255274) (lf 1663051) (lf 1663051)) (lf 13577380161132323242088) (lf 102264245534736)) (node (node (lf 1288081172219478030) (lf 81372987424776) (lf 1288081172219478030) (lf 1288081172219478030)) (node (lf 135804116066455) (lf 1507444) (lf 135804116066455) (lf 135804116066455)) (lf 2072701) (lf 123157382692916))) (node (node (node (lf 9463472261) (lf 9298077857433082495048) (lf 9463472261) (lf 9463472261)) (node (lf 1089973376486105234) (lf 76973599064076) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 12987084341976450695256) (lf 990910673062690904) (lf 12987084341976450695256) (lf 12987084341976450695256)) (lf 3490077)) (node (node (lf 86321394720901) (lf 860280998322323492) (lf 86321394720901) (lf 86321394720901)) (node (lf 11658900734477227950108) (lf 90164517371940) (lf 11658900734477227950108) (lf 11658900734477227950108)) (lf 16846266603) (lf 3244381)) (node (node (lf 5838659603) (lf 1564740) (lf 5838659603) (lf 5838659603)) (node (lf 51132458688581) (lf 990885384295252010) (lf 51132458688581) (lf 51132458688581)) (lf 1126035163082014898) (lf 102265050841116)) (node (node (lf 15100813469) (lf 801715505026449416) (lf 15100813469) (lf 15100813469)) (node (lf 123709622509769) (lf 972888576092618812) (lf 123709622509769) (lf 123709622509769)) (lf 140754468946140) (lf 138550948364346))) (node (node (node (lf 13355786375) (lf 138552156323916) (lf 13355786375) (lf 13355786375)) (node (lf 101716973625493) (lf 972854492306014220) (lf 101716973625493) (lf 101716973625493)) (lf 1925349) (lf 3457327)) (node (node (lf 9731956871) (lf 1004400584578973734) (lf 9731956871) (lf 9731956871)) (node (lf 12027736550504854519879) (lf 11006804004) (lf 12027736550504854519879) (lf 12027736550504854519879)) (lf 13429788191944845590604) (lf 3309933)) (node (node (lf 10537361555) (lf 1004418179181199434) (lf 10537361555) (lf 10537361555)) (node (lf 1062970472097464460) (lf 891810590539431986) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 16577880279) (lf 102265050841116)) (node (node (lf 100067236438150) (lf 891787497708224520) (lf 100067236438150) (lf 100067236438150)) (node (lf 121510733373595) (lf 972886377069330500) (lf 121510733373595) (lf 121510733373595)) (lf 2056383) (lf 1687630))) (node (node (node (lf 900799099506311300) (lf 860277697908342792) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 9076653869361651925142) (lf 81368424349716) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 6778560549) (lf 3244349)) (node (node (lf 9731940489) (lf 14966669354) (lf 9731940489) (lf 9731940489)) (node (lf 1646665) (lf 91267250225190) (lf 1646665) (lf 1646665)) (lf 7584211047) (lf 3473785)) (node (node (lf 10478164998020038606860) (lf 1004423677276291154) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 133605092909203) (lf 1507388) (lf 133605092909203) (lf 133605092909203)) (lf 136905708208312) (lf 136349911810076)) (node (node (lf 102266259726474) (lf 9127657480) (lf 102266259726474) (lf 102266259726474)) (node (lf 53332555702301) (lf 129749620686916) (lf 53332555702301) (lf 53332555702301)) (lf 1056865) (lf 138553498501216)))) (node (node (node (node (lf 1204363) (lf 136351925076026) (lf 1204363) (lf 1204363)) (node (lf 11289920815357227335731) (lf 91268860657676) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 1135028616763637916) (lf 120960775323736) (lf 1135028616763637916) (lf 1135028616763637916)) (lf 3522833)) (node (node (lf 1155085) (lf 9396019212) (lf 1155085) (lf 1155085)) (node (lf 1126004372998013082) (lf 91270471270436) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 66528037642313) (lf 3342667)) (node (node (lf 10182836931262867980292) (lf 12819300456) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12175328513094859710474) (lf 909820588183814186) (lf 12175328513094859710474) (lf 12175328513094859710474)) (lf 17248952557) (lf 123154966773776)) (node (node (lf 1564833) (lf 738665109706276872) (lf 1564833) (lf 1564833)) (node (lf 9076798001593970114710) (lf 129754720993384) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 70926889558109) (lf 109963377180726))) (node (node (node (lf 11074117765) (lf 136352864600136) (lf 11074117765) (lf 11074117765)) (node (lf 33538661834773) (lf 990868890010025996) (lf 33538661834773) (lf 33538661834773)) (node (lf 123709890961569) (lf 1062970466124005468) (lf 123709890961569) (lf 123709890961569)) (lf 3522847)) (node (node (lf 702640716170477700) (lf 122606552842276) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 2621500) (lf 990882084149493796) (lf 2621500) (lf 2621500)) (lf 16040943787) (lf 3440993)) (node (node (lf 12282159239) (lf 122610042732612) (lf 12282159239) (lf 12282159239)) (node (lf 59928551710733) (lf 12349489202) (lf 59928551710733) (lf 59928551710733)) (lf 112434676557187077582389300) (lf 1277980)) (node (node (lf 1315106070263537668) (lf 101164197117960) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 123159866687688) (lf 15838576700) (lf 123159866687688) (lf 123159866687688)) (lf 1056887) (lf 117661166649416))) (node (node (node (lf 13355901063) (lf 8265123242996786741326) (lf 13355901063) (lf 13355901063)) (node (lf 101167217803412) (lf 738671707312914452) (lf 101167217803412) (lf 101167217803412)) (lf 1990891) (lf 3309875)) (node (node (lf 13892706443) (lf 1004411579695415334) (lf 13892706443) (lf 13892706443)) (node (lf 118211393167559) (lf 990882084955062308) (lf 118211393167559) (lf 118211393167559)) (lf 139104127639757) (lf 3457393)) (node (node (lf 12550627475) (lf 14497079384) (lf 12550627475) (lf 12550627475)) (node (lf 100949364644899552838074382) (lf 120958225186866) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 16577650871) (lf 9297996768450533867548)) (node (node (lf 1035927981531652230) (lf 972852292208853000) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 138003407855771) (lf 111057654333508) (lf 138003407855771) (lf 138003407855771)) (lf 1958111) (lf 1753174))) (node (node (node (lf 1138699) (lf 122607895642120) (lf 1138699) (lf 1138699)) (node (lf 12416630964) (lf 81370840268820) (lf 12416630964) (lf 12416630964)) (lf 7449944167) (lf 3440961)) (node (node (lf 1204243) (lf 122606955954218) (lf 1204243) (lf 1204243)) (node (lf 57730333745223) (lf 1062940778772856870) (lf 57730333745223) (lf 57730333745223)) (lf 16175194347) (lf 3375485)) (node (node (lf 88521223348365) (lf 122610311397468) (lf 88521223348365) (lf 88521223348365)) (node (lf 133055269986450) (lf 129754720993340) (lf 133055269986450) (lf 133055269986450)) (lf 8389615707) (lf 9298239962830412316700)) (node (node (lf 1053944579064422538) (lf 8707836055084459556872) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 12839366271999406604316) (lf 118760544075846) (lf 12839366271999406604316) (lf 12839366271999406604316)) (lf 17249018097) (lf 8264979113515059462196)))) (node (node (node (node (lf 1409359877) (lf 9298239979323086733370) (lf 1409359877) (lf 1409359877)) (node (lf 100617462112403) (lf 97865930522636) (lf 100617462112403) (lf 100617462112403)) (node (lf 778331) (lf 14764802140) (lf 778331) (lf 778331)) (lf 3326229)) (node (node (lf 81000833945388945089052676) (lf 1004400583371014164) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8389107771) (lf 801730898189238308) (lf 8389107771) (lf 8389107771)) (lf 1925227) (lf 3277139)) (node (node (lf 85771907383428) (lf 778300) (lf 85771907383428) (lf 85771907383428)) (node (lf 113813212455051) (lf 93466273546282) (lf 113813212455051) (lf 113813212455051)) (lf 7852679219) (lf 102264245534736)) (node (node (lf 1564827) (lf 747672308961034248) (lf 1564827) (lf 1564827)) (node (lf 66526426882121) (lf 557116) (lf 66526426882121) (lf 66526426882121)) (lf 68727329366077) (lf 123157516910646))) (node (node (node (lf 1006706695) (lf 8265123239698251857992) (lf 1006706695) (lf 1006706695)) (node (lf 64324987412501) (lf 111060070252556) (lf 64324987412501) (lf 64324987412501)) (lf 1153045214564909216) (lf 3309861)) (node (node (lf 918820095354028164) (lf 1004411579561197604) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 2621568) (lf 90167738662948) (lf 2621568) (lf 2621568)) (lf 9224444023324234301610) (lf 3539297)) (node (node (lf 1543675913) (lf 14966227012) (lf 1543675913) (lf 1543675913)) (node (lf 59929625468941) (lf 97863514685490) (lf 59929625468941) (lf 59929625468941)) (lf 8121147479) (lf 131951865233436)) (node (node (lf 15302172804) (lf 74771354583048) (lf 15302172804) (lf 15302172804)) (node (lf 136354476007624) (lf 990910671452045372) (lf 136354476007624) (lf 136354476007624)) (lf 2105595) (lf 138551887888456))) (node (node (node (lf 1140924423) (lf 123159932829786) (lf 1140924423) (lf 1140924423)) (node (lf 101717107957911) (lf 747678906030800916) (lf 101717107957911) (lf 101717107957911)) (lf 7852597349) (lf 3473719)) (node (node (lf 7600842263877932630150) (lf 14966636582) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 118210990497927) (lf 97867675353126) (lf 118210990497927) (lf 118210990497927)) (lf 139104127590605) (lf 3178869)) (node (node (lf 14698373275) (lf 14967079004) (lf 14698373275) (lf 14698373275)) (node (lf 999912930287337614) (lf 8707809056576439468082) (lf 999912930287337614) (lf 999912930287337614)) (lf 66528306077785) (lf 8855337961075482624028)) (node (node (lf 7046733833) (lf 74774575874056) (lf 7046733833) (lf 7046733833)) (node (lf 9224371956933029609626) (lf 14764703812) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 8658067577) (lf 2031736))) (node (node (node (lf 2885804043) (lf 105012487815176) (lf 2885804043) (lf 2885804043)) (node (lf 16644513972) (lf 81371645640724) (lf 16644513972) (lf 16644513972)) (lf 7449927719) (lf 3547567)) (node (node (lf 10134659219) (lf 1004411580500721714) (lf 10134659219) (lf 10134659219)) (node (lf 57729259970569) (lf 11140923430) (lf 57729259970569) (lf 57729259970569)) (lf 16040943823) (lf 3539325)) (node (node (lf 720662262378037388) (lf 7453115184498247565320) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 103367511432038939215151126) (lf 12348883012) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 16980599003) (lf 123156980039726)) (node (node (lf 11745452199) (lf 74774576168968) (lf 11745452199) (lf 11745452199)) (node (lf 123709890977949) (lf 118760812511306) (lf 123709890977949) (lf 123709890977949)) (lf 3162371) (lf 7896125296833490157620))))) (node (node (node (node (node (lf 155659) (lf 131953475846196) (lf 155659) (lf 155659)) (node (lf 8781505959233624260750) (lf 666609715228344332) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 123709890863261) (lf 972888577971781706) (lf 123709890863261) (lf 123709890863261)) (lf 3178765)) (node (node (lf 13624254603) (lf 105012488208392) (lf 13624254603) (lf 13624254603)) (node (lf 102816351084699) (lf 9932963860) (lf 102816351084699) (lf 102816351084699)) (lf 16577781927) (lf 3293509)) (node (node (lf 14161207443) (lf 122608835559494) (lf 14161207443) (lf 14161207443)) (node (lf 13490503816) (lf 97867943788586) (lf 13490503816) (lf 13490503816)) (lf 1974385) (lf 3506559)) (node (node (lf 221207) (lf 8707493781512778776584) (lf 221207) (lf 221207)) (node (lf 119311441649815) (lf 14765457500) (lf 119311441649815) (lf 119311441649815)) (lf 16846250171) (lf 1474612))) (node (node (node (lf 2483200005) (lf 8265060189303468556360) (lf 2483200005) (lf 2483200005)) (node (lf 133603213631667) (lf 9395732492) (lf 133603213631667) (lf 133603213631667)) (node (lf 1827031) (lf 15838642284) (lf 1827031) (lf 1827031)) (lf 3375389)) (node (node (lf 86321394720907) (lf 1004423673115541524) (lf 86321394720907) (lf 86321394720907)) (node (lf 8389107765) (lf 101166076100644) (lf 8389107765) (lf 8389107765)) (lf 7449960491) (lf 3539287)) (node (node (lf 1237015) (lf 14966227004) (lf 1237015) (lf 1237015)) (node (lf 1053962173263995018) (lf 945849388021465130) (lf 1053962173263995018) (lf 1053962173263995018)) (lf 16846315731) (lf 123154966773776)) (node (node (lf 1826959) (lf 93467615510536) (lf 1826959) (lf 1826959)) (node (lf 8120967257) (lf 13288128572) (lf 8120967257) (lf 8120967257)) (lf 141304224653533) (lf 1523770))) (node (node (node (lf 9597689991) (lf 119860458373196) (lf 9597689991) (lf 9597689991)) (node (lf 101716973740197) (lf 9396092940) (lf 101716973740197) (lf 101716973740197)) (lf 942187) (lf 3162411)) (node (node (lf 5301723143) (lf 945860936114782244) (lf 5301723143) (lf 5301723143)) (node (lf 1459221259950268420) (lf 120957285662756) (lf 1459221259950268420) (lf 1459221259950268420)) (lf 13429788193594314408036) (lf 3178861)) (node (node (lf 153937533632520) (lf 122608835002438) (lf 153937533632520) (lf 153937533632520)) (node (lf 129757137707210) (lf 1062947375842623538) (lf 129757137707210) (lf 129757137707210)) (lf 16712130791) (lf 9297969746852769595420)) (node (node (lf 100617059360903) (lf 74773770502152) (lf 100617059360903) (lf 100617059360903)) (node (lf 138003542139091) (lf 7785480252) (lf 138003542139091) (lf 138003542139091)) (lf 2056439) (lf 131955086458956))) (node (node (node (lf 110510650499207) (lf 138553498501216) (lf 110510650499207) (lf 110510650499207)) (node (lf 100617327796375) (lf 97866467393556) (lf 100617327796375) (lf 100617327796375)) (lf 7315693605) (lf 3440955)) (node (node (lf 149534722326536) (lf 122606955495466) (lf 149534722326536) (lf 149534722326536)) (node (lf 1035941177416278150) (lf 11140562982) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 1135039063399366860) (lf 3375481)) (node (node (lf 51131384569877) (lf 15839518828) (lf 51131384569877) (lf 51131384569877)) (node (lf 1522279351986053138) (lf 97864320352306) (lf 1522279351986053138) (lf 1522279351986053138)) (lf 141303956054201) (lf 117658213859356)) (node (node (lf 1342130966965346314) (lf 115457848393736) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 53332555816989) (lf 118754235842628) (lf 53332555816989) (lf 53332555816989)) (lf 1056889) (lf 123159932829786)))) (node (node (node (node (lf 1204357) (lf 112162400469046) (lf 1204357) (lf 1204357)) (node (lf 16107552912) (lf 738667308729532428) (lf 16107552912) (lf 16107552912)) (node (lf 1008927827197264028) (lf 1062960570519355466) (lf 1008927827197264028) (lf 1008927827197264028)) (lf 3326221)) (node (node (lf 13624369291) (lf 122604942229516) (lf 13624369291) (lf 13624369291)) (node (lf 855786745484361882) (lf 972858891157831700) (lf 855786745484361882) (lf 855786745484361882)) (lf 8121032807) (lf 3162443)) (node (node (lf 7748434236364146507923) (lf 1827000) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 50033081294923) (lf 909820588183748650) (lf 50033081294923) (lf 50033081294923)) (lf 1657395039200723052) (lf 109960827043856)) (node (node (lf 1319067) (lf 8117233999950018412552) (lf 1319067) (lf 1319067)) (node (lf 9076798002144061571270) (lf 118759604682840) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 68727732084845) (lf 131953475846196))) (node (node (node (lf 10000343173) (lf 117661166649416) (lf 10000343173) (lf 10000343173)) (node (lf 1089973376620322962) (lf 909804095509397516) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 1585337444088922204) (lf 118755041280088) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 3522845)) (node (node (lf 112709673787525) (lf 860285396368900132) (lf 112709673787525) (lf 112709673787525)) (node (lf 1564859) (lf 909817289648865316) (lf 1564859) (lf 1564859)) (lf 15906726091) (lf 3277149)) (node (node (lf 5838921751) (lf 778308) (lf 5838921751) (lf 5838921751)) (node (lf 59928551710789) (lf 1062942977796407338) (lf 59928551710789) (lf 59928551710789)) (lf 68727597867123) (lf 109961632350236)) (node (node (lf 15100813457) (lf 97865662087176) (lf 15100813457) (lf 15100813457)) (node (lf 136904298930391) (lf 14496235580) (lf 136904298930391) (lf 136904298930391)) (lf 1153060609606910172) (lf 112163608428616))) (node (node (node (lf 11208351879) (lf 8265105227498765598796) (lf 11208351879) (lf 11208351879)) (node (lf 101167217918116) (lf 972854493111320588) (lf 101167217918116) (lf 101167217918116)) (lf 1990885) (lf 3162419)) (node (node (lf 11745239183) (lf 122607895887910) (lf 11745239183) (lf 11745239183)) (node (lf 12027736546106405347334) (lf 972867686445547556) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 13429788193594314358860) (lf 3342701)) (node (node (lf 10537361547) (lf 122609103437898) (lf 10537361547) (lf 10537361547)) (node (lf 129757137707148) (lf 111062620389426) (lf 129757137707148) (lf 129757137707148)) (lf 16577880247) (lf 8264979100320919928860)) (node (node (lf 126456052433063) (lf 909801896486141960) (lf 126456052433063) (lf 126456052433063)) (node (lf 138003542139035) (lf 1062958370958917700) (lf 138003542139035) (lf 138003542139035)) (lf 2023663) (lf 123159127523406))) (node (node (node (lf 109960357789828) (lf 1004393985495842824) (lf 109960357789828) (lf 109960357789828)) (node (lf 9076653869361651826838) (lf 9932603412) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 15906676901) (lf 3350935)) (node (node (lf 10805715085) (lf 1004418177033715754) (lf 10805715085) (lf 10805715085)) (node (lf 48933166964805) (lf 909818389160558630) (lf 48933166964805) (lf 48933166964805)) (lf 7584211023) (lf 3539321)) (node (node (lf 86322065875085) (lf 122609640308818) (lf 86322065875085) (lf 86322065875085)) (node (lf 133605361344659) (lf 115461069619260) (lf 133605361344659) (lf 133605361344659)) (lf 1153058410315055288) (lf 138548935098396)) (node (node (lf 128655344124075) (lf 129751499767816) (lf 128655344124075) (lf 128655344124075)) (node (lf 68725987057693) (lf 7785480260) (lf 68725987057693) (lf 68725987057693)) (lf 17249050873) (lf 136355548954736)))) (node (node (node (node (lf 80273610948740) (lf 138550948364346) (lf 80273610948740) (lf 80273610948740)) (node (lf 11289920813158069854226) (lf 765688907030675468) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 1135030266232406172) (lf 14496366680) (lf 1135030266232406172) (lf 1135030266232406172)) (lf 3178773)) (node (node (lf 15944059559947) (lf 1062972117002059788) (lf 15944059559947) (lf 15944059559947)) (node (lf 9224227823600260169882) (lf 8117315080136474017828) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 8121098345) (lf 3490127)) (node (node (lf 99516339626131) (lf 14965833788) (lf 99516339626131) (lf 99516339626131)) (node (lf 12175328519691929477130) (lf 11409063978) (lf 12175328519691929477130) (lf 12175328519691929477130)) (lf 140753663541484) (lf 136349106503696)) (node (node (lf 1826977) (lf 90169080578056) (lf 1826977) (lf 1826977)) (node (lf 1777753) (lf 129754721058924) (lf 1777753) (lf 1777753)) (lf 70926889558077) (lf 112162400469046))) (node (node (node (lf 11074183301) (lf 138551887888456) (lf 11074183301) (lf 11074183301)) (node (lf 64325524299827) (lf 76972793823244) (lf 64325524299827) (lf 64325524299827)) (node (lf 1153045214564942040) (lf 129750157590632) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3178789)) (node (node (lf 7526974222789667537028) (lf 105014366863396) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 21475885116) (lf 90166933291044) (lf 21475885116) (lf 21475885116)) (lf 16846250187) (lf 3473761)) (node (node (lf 14429642887) (lf 122610311200836) (lf 14429642887) (lf 14429642887)) (node (lf 59929625468997) (lf 11945869362) (lf 59929625468997) (lf 59929625468997)) (lf 13724918087124272316468) (lf 117658213859356)) (node (node (lf 125906229436549) (lf 12349145096) (lf 125906229436549) (lf 125906229436549)) (node (lf 136354476007638) (lf 950332) (lf 136354476007638) (lf 136354476007638)) (lf 1056863) (lf 123158724870216))) (node (node (node (lf 13356032135) (lf 119861129461846) (lf 13356032135) (lf 13356032135)) (node (lf 1499191) (lf 7305649324896429572116) (lf 1499191) (lf 1499191)) (lf 133056612319460) (lf 3326259)) (node (node (lf 11745222791) (lf 1004413778718703654) (lf 11745222791) (lf 11745222791)) (node (lf 127007486189767) (lf 90167738957860) (lf 127007486189767) (lf 127007486189767)) (lf 139104396091621) (lf 3482023)) (node (node (lf 14698111123) (lf 14496292952) (lf 14698111123) (lf 14698111123)) (node (lf 131405532717255) (lf 11946229810) (lf 131405532717255) (lf 131405532717255)) (lf 2039929) (lf 7527172387765978988572)) (node (node (lf 2617548809) (lf 990866690986770440) (lf 2617548809) (lf 2617548809)) (node (lf 138003407790235) (lf 1062960569982206020) (lf 138003407790235) (lf 138003407790235)) (lf 1958079) (lf 1785946))) (node (node (node (lf 1812045835) (lf 105012487749640) (lf 1812045835) (lf 1812045835)) (node (lf 136351858475188) (lf 9932668948) (lf 136351858475188) (lf 136351858475188)) (lf 7986815079) (lf 3473729)) (node (node (lf 3422724115) (lf 122607895986226) (lf 3422724115) (lf 3422724115)) (node (lf 57729259986953) (lf 91267250290726) (lf 57729259986953) (lf 57729259986953)) (lf 16175194343) (lf 3391869)) (node (node (lf 121506840682645) (lf 5460866824533992112136) (lf 121506840682645) (lf 121506840682645)) (node (lf 133055538421906) (lf 12348981308) (lf 133055538421906) (lf 133055538421906)) (lf 8389615675) (lf 9298275991627431346204)) (node (node (lf 1433647) (lf 972852294088065032) (lf 1433647) (lf 1433647)) (node (lf 12839492372788972978204) (lf 13288407110) (lf 12839492372788972978204) (lf 12839492372788972978204)) (lf 17249018081) (lf 9297996781644673400884)))) (node (node (node (node (lf 4630585349) (lf 9298276008120105762874) (lf 4630585349) (lf 4630585349)) (node (lf 133602945179827) (lf 8707664920497642422284) (lf 133602945179827) (lf 133602945179827)) (node (lf 778327) (lf 129757136912476) (lf 778327) (lf 778327)) (lf 3375385)) (node (node (lf 9887797105876965343236) (lf 122605479100436) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 33539064504349) (lf 7305712384087305895972) (lf 33539064504349) (lf 33539064504349)) (lf 7449976939) (lf 3293523)) (node (node (lf 98966516703378) (lf 1826876) (lf 98966516703378) (lf 98966516703378)) (node (lf 120410282221707) (lf 118758665027626) (lf 120410282221707) (lf 120410282221707)) (lf 8255332403) (lf 7527172381168909221904)) (node (node (lf 1826971) (lf 747672309497905160) (lf 1826971) (lf 1826971)) (node (lf 5973401673) (lf 118753161936956) (lf 5973401673) (lf 5973401673)) (lf 68727329235005) (lf 136351656640566))) (node (node (node (lf 2617319431) (lf 8855446071655795523656) (lf 2617319431) (lf 2617319431)) (node (lf 33538661720085) (lf 909804097522712588) (lf 33538661720085) (lf 33538661720085)) (lf 843877) (lf 3326245)) (node (node (lf 918820095555379332) (lf 909832139095752740) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1459221259950293061) (lf 891802893958037540) (lf 1459221259950293061) (lf 1459221259950293061)) (lf 1941613) (lf 3162467)) (node (node (lf 5972860937) (lf 1004413780866187334) (lf 5972860937) (lf 5972860937)) (node (lf 130306960629963) (lf 1062947375842558002) (lf 130306960629963) (lf 130306960629963)) (lf 8121147447) (lf 136349911810076)) (node (node (lf 125356406513796) (lf 891787497708158984) (lf 125356406513796) (lf 125356406513796)) (node (lf 1794139) (lf 118754235842620) (lf 1794139) (lf 1794139)) (lf 2105591) (lf 113263388508236))) (node (node (node (lf 4899020807) (lf 131956025983066) (lf 4899020807) (lf 4899020807)) (node (lf 135802102669491) (lf 93468420816916) (lf 135802102669491) (lf 135802102669491)) (lf 7047258181) (lf 3506487)) (node (node (lf 1187857) (lf 1004423674323501094) (lf 1187857) (lf 1187857)) (node (lf 127008023109831) (lf 8707664934791293583398) (lf 127008023109831) (lf 127008023109831)) (lf 1135039063399416036) (lf 3228021)) (node (node (lf 8043618171440365453450) (lf 1564776) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1071978770998050958) (lf 8707836078174203740210) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 13872496543863466164312) (lf 9150485866255372320796)) (node (node (lf 162730271342600) (lf 108860778528776) (lf 162730271342600) (lf 162730271342600)) (node (lf 9224371956382669815962) (lf 852036) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 8658067553) (lf 2064508))) (node (node (node (lf 5033517067) (lf 891817738707189768) (lf 5033517067) (lf 5033517067)) (node (lf 1531963) (lf 891794097865015316) (lf 1531963) (lf 1531963)) (lf 6912794663) (lf 3178821)) (node (node (lf 10403094675) (lf 11946156082) (lf 10403094675) (lf 10403094675)) (node (lf 57730333745161) (lf 129753513033766) (lf 57730333745161) (lf 57730333745161)) (lf 16040943791) (lf 3359103)) (node (node (lf 990879889489084564) (lf 76974940848136) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 103367511432038939215052822) (lf 13289062470) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 16980598971) (lf 136351119769646)) (node (node (lf 11745452175) (lf 1062924286635638792) (lf 11745452175) (lf 11745452175)) (node (lf 139103053766861) (lf 120959835799626) (lf 139103053766861) (lf 139103053766861)) (lf 3187075) (lf 8265060178308352278580))))) (node (node (node (node (node (lf 1161938600137375748) (lf 138550545711156) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 16174669969) (lf 81373255860236) (lf 16174669969) (lf 16174669969)) (node (lf 139103322218653) (lf 990902975675990090) (lf 139103322218653) (lf 139103322218653)) (lf 3244301)) (node (node (lf 11476787339) (lf 122604674252808) (lf 11476787339) (lf 11476787339)) (node (lf 138001260109995) (lf 129752305074196) (lf 138001260109995) (lf 138001260109995)) (lf 15503777959) (lf 3342661)) (node (node (lf 12013756563) (lf 111063493705802) (lf 12013756563) (lf 12013756563)) (node (lf 118760746303624) (lf 101166478753834) (lf 118760746303624) (lf 118760746303624)) (lf 62129856946281) (lf 3539327)) (node (node (lf 778263) (lf 828743704423596040) (lf 778263) (lf 778263)) (node (lf 135804250415255) (lf 1507432) (lf 135804250415255) (lf 135804250415255)) (lf 16846119099) (lf 117659824472116))) (node (node (node (lf 4630683653) (lf 8855355999663247949896) (lf 4630683653) (lf 4630683653)) (node (lf 837769598330101906) (lf 972854491232043020) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 1827023) (lf 115456506396754) (lf 1827023) (lf 1827023)) (lf 3391773)) (node (node (lf 112709673787531) (lf 122605479559188) (lf 112709673787531) (lf 112709673787531)) (node (lf 8389107741) (lf 12349374500) (lf 8389107741) (lf 8389107741)) (lf 7181262891) (lf 3211609)) (node (node (lf 450583) (lf 122608834625604) (lf 450583) (lf 450583)) (node (lf 1053962173398212746) (lf 972870984980430890) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 16846315699) (lf 138548129792016)) (node (node (lf 8191210140627507527822) (lf 8707628889501600137224) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8120901705) (lf 108858631045180) (lf 8120901705) (lf 8120901705)) (lf 1153060609606910172) (lf 123157785346106))) (node (node (node (lf 10134560903) (lf 123158993305676) (lf 10134560903) (lf 10134560903)) (node (lf 101716973740181) (lf 129751768203276) (lf 101716973740181) (lf 101716973740181)) (lf 1594336947366314084) (lf 3244331)) (node (node (lf 5301985295) (lf 105014367158308) (lf 5301985295) (lf 5301985295)) (node (lf 1630279) (lf 11006705700) (lf 1630279) (lf 1630279)) (lf 13429734148749317144652) (lf 3244397)) (node (node (lf 1269787) (lf 13556768842) (lf 1269787) (lf 1269787)) (node (lf 120960038027404) (lf 97864320057394) (lf 120960038027404) (lf 120960038027404)) (lf 16712130775) (lf 100066027552796)) (node (node (lf 127005875364007) (lf 1062924286098374664) (lf 127005875364007) (lf 127005875364007)) (node (lf 121510733439131) (lf 129750157590588) (lf 121510733439131) (lf 121510733439131)) (lf 2056431) (lf 136353133035596))) (node (node (node (lf 110510650499205) (lf 138555109113976) (lf 110510650499205) (lf 110510650499205)) (node (lf 135801968418983) (lf 7969795161945964691476) (lf 135801968418983) (lf 135801968418983)) (lf 7852564549) (lf 3506491)) (node (node (lf 9731956877) (lf 122606955561002) (lf 9731956877) (lf 9731956877)) (node (lf 1035945575462789254) (lf 972868784883204134) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 1957999) (lf 3424633)) (node (node (lf 51131384569869) (lf 950367) (lf 51131384569869) (lf 51131384569869)) (node (lf 1522279352254488594) (lf 12348588092) (lf 1522279352254488594) (lf 1522279352254488594)) (lf 140754200477912) (lf 119857237147676)) (node (node (lf 102816082649227) (lf 118756383326216) (lf 102816082649227) (lf 102816082649227)) (node (lf 68725718605853) (lf 120953259130948) (lf 68725718605853) (lf 68725718605853)) (lf 8657969249) (lf 138553095848026)))) (node (node (node (node (lf 1138823) (lf 138550679928886) (lf 1138823) (lf 1138823)) (node (lf 1966224) (lf 90169349013516) (lf 1966224) (lf 1966224)) (node (lf 1135030266232520860) (lf 118761349382226) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3457297)) (node (node (lf 13624500363) (lf 76972189843468) (lf 13624500363) (lf 13624500363)) (node (lf 1126004372998078634) (lf 6567788577942053109796) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 7047274569) (lf 3244363)) (node (node (lf 1220629) (lf 118760075100248) (lf 1220629) (lf 1220629)) (node (lf 12175328519692063703115) (lf 11408998442) (lf 12175328519692063703115) (lf 12175328519692063703115)) (lf 1657395039200723048) (lf 112159850332176)) (node (node (lf 1319063) (lf 8707529810309797806088) (lf 1319063) (lf 1319063)) (node (lf 9076798002144061571222) (lf 1062970470687408220) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 68727732019293) (lf 136351522422836))) (node (node (node (lf 11074084997) (lf 119860189937736) (lf 11074084997) (lf 11074084997)) (node (lf 1482805) (lf 9395798028) (lf 1482805) (lf 1482805)) (node (lf 1585337444088922200) (lf 1062968267100749912) (lf 1585337444088922200) (lf 1585337444088922200)) (lf 3359007)) (node (node (lf 112710479126669) (lf 1004400584444756004) (lf 112710479126669) (lf 112710479126669)) (node (lf 1564855) (lf 11006345252) (lf 1564855) (lf 1564855)) (lf 15906726059) (lf 3318163)) (node (node (lf 12282159251) (lf 1826884) (lf 12282159251) (lf 12282159251)) (node (lf 42336231399437) (lf 93466273841194) (lf 42336231399437) (lf 42336231399437)) (lf 68727597867109) (lf 112160655638556)) (node (node (lf 123156108116112) (lf 8707664918298619166728) (lf 123156108116112) (lf 123156108116112)) (node (lf 136903762043081) (lf 14764703804) (lf 136903762043081) (lf 136903762043081)) (lf 139105000063196) (lf 113263120072776))) (node (node (node (lf 13355835527) (lf 8265123241897275113548) (lf 13355835527) (lf 13355835527)) (node (lf 101167217918100) (lf 990868890815528972) (lf 101167217918100) (lf 101167217918100)) (lf 1925351) (lf 3227955)) (node (node (lf 13892722831) (lf 122606687060006) (lf 13892722831) (lf 13892722831)) (node (lf 12027736550504451858438) (lf 8707836070477622345764) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 139104396091627) (lf 3211631)) (node (node (lf 12550643867) (lf 14093639762) (lf 12550643867) (lf 12550643867)) (node (lf 1695823) (lf 115460666966066) (lf 1695823) (lf 1695823)) (lf 16577781975) (lf 8855274910680699322396)) (node (node (lf 126455515504774) (lf 9127362568) (lf 126455515504774) (lf 126455515504774)) (node (lf 138003407855819) (lf 108859436351556) (lf 138003407855819) (lf 138003407855819)) (lf 2023647) (lf 136353267253326))) (node (node (node (lf 109960827576454) (lf 860280996443275272) (lf 109960827576454) (lf 109960827576454)) (node (lf 9076653868811560468630) (lf 945837291111677972) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 15839568036) (lf 3375425)) (node (node (lf 10805715081) (lf 1004421475568648234) (lf 10805715081) (lf 10805715081)) (node (lf 57729259987013) (lf 11140628518) (lf 57729259987013) (lf 57729259987013)) (lf 7449731119) (lf 3187075)) (node (node (lf 121506572230805) (lf 1004423677678944344) (lf 121506572230805) (lf 121506572230805)) (node (lf 133055538446547) (lf 120958627840060) (lf 133055538446547) (lf 133055538446547)) (lf 140754200232120) (lf 9298167905236374257692)) (node (node (lf 128654538793098) (lf 9127755784) (lf 128654538793098) (lf 128654538793098)) (node (lf 68725718491165) (lf 129750157590596) (lf 68725718491165) (lf 68725718491165)) (lf 17249050865) (lf 138555109113976)))) (node (node (node (node (lf 1089541) (lf 9150566947541339553850) (lf 1089541) (lf 1089541)) (node (lf 11289920815357093109778) (lf 801717703512834060) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 1826911) (lf 129756868477016) (lf 1826911) (lf 1826911)) (lf 3277077)) (node (node (lf 42333143965709) (lf 122604942688268) (lf 42333143965709) (lf 42333143965709)) (node (lf 4094124085) (lf 747687705881919524) (lf 4094124085) (lf 4094124085)) (lf 7584161865) (lf 3162451)) (node (node (lf 99516339626117) (lf 122608834625596) (lf 99516339626117) (lf 99516339626117)) (node (lf 12175328519692063694858) (lf 93465468239914) (lf 12175328519692063694858) (lf 12175328519692063694858)) (lf 1990771) (lf 98965710602256)) (node (node (lf 1269911) (lf 8117306057544056471560) (lf 1269911) (lf 1269911)) (node (lf 66526963769431) (lf 108856349327420) (lf 66526963769431) (lf 66526963769431)) (lf 70926889492573) (lf 1490998))) (node (node (node (lf 738671712145571973) (lf 8265105225299742343240) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 29140480991253) (lf 1062926485121695756) (lf 29140480991253) (lf 29140480991253)) (lf 1013431976714764448) (lf 3227941)) (node (node (lf 918813498284261508) (lf 122606552907812) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 21475885116) (lf 90167738597412) (lf 21475885116) (lf 21475885116)) (lf 16846250155) (lf 3490145)) (node (node (lf 14429905047) (lf 12818645060) (lf 14429905047) (lf 14429905047)) (node (lf 51132458639373) (lf 945853783786094642) (lf 51132458639373) (lf 51132458639373)) (lf 13724936101522781798452) (lf 119857237147676)) (node (node (lf 12080947332) (lf 972878683709308936) (lf 12080947332) (lf 12080947332)) (node (lf 136354006221000) (lf 972892974139195452) (lf 136354006221000) (lf 136354006221000)) (lf 974959) (lf 131954818023496))) (node (node (node (lf 7305658333200028598407) (lf 123159664394326) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1396180759362191382) (lf 90169885884436) (lf 1396180759362191382) (lf 1396180759362191382)) (lf 1876069) (lf 3359031)) (node (node (lf 13892706439) (lf 12819152934) (lf 13892706439) (lf 13892706439)) (node (lf 113812943986823) (lf 1062939679798427684) (lf 113812943986823) (lf 113812943986823)) (lf 132507057823949) (lf 3506545)) (node (node (lf 12550627467) (lf 14967046232) (lf 12550627467) (lf 12550627467)) (node (lf 113813078204559) (lf 129754318340146) (lf 113813078204559) (lf 113813078204559)) (lf 66528440393833) (lf 8043681221830785957916)) (node (node (lf 7046750245) (lf 74773770567688) (lf 7046750245) (lf 7046750245)) (node (lf 8191345281055680184474) (lf 14093533252) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 9445859000902036996286) (lf 1835104))) (node (node (node (lf 2885787659) (lf 74773166522376) (lf 2885787659) (lf 2885787659)) (node (lf 136351858475188) (lf 990873288056537108) (lf 136351858475188) (lf 136351858475188)) (lf 7047274567) (lf 3506497)) (node (node (lf 5570207763) (lf 122607492366386) (lf 5570207763) (lf 5570207763)) (node (lf 57730333745221) (lf 111061815083046) (lf 57730333745221) (lf 57730333745221)) (lf 16175194319) (lf 3416479)) (node (node (lf 121506840682637) (lf 630578718649188360) (lf 121506840682637) (lf 121506840682637)) (node (lf 1089990970954113170) (lf 1507396) (lf 1089990970954113170) (lf 1089990970954113170)) (lf 16980599027) (lf 109962840309806)) (node (node (lf 61026049777679) (lf 990866691792273416) (lf 61026049777679) (lf 61026049777679)) (node (lf 123709890977997) (lf 972886378143219782) (lf 123709890977997) (lf 123709890977997)) (lf 17248952545) (lf 109963242962996)))) (node (node (node (node (lf 1409392645) (lf 7600977402648716738632) (lf 1409392645) (lf 1409392645)) (node (lf 102816485367955) (lf 101164465487884) (lf 102816485367955) (lf 102816485367955)) (node (lf 778319) (lf 14764900444) (lf 778319) (lf 778319)) (lf 3424537)) (node (node (lf 9887797112474236461066) (lf 122605479165972) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 68723570860085) (lf 97867541135396) (lf 68723570860085) (lf 68723570860085)) (lf 8255283307) (lf 3342675)) (node (node (lf 98966046916740) (lf 122609640030268) (lf 98966046916740) (lf 98966046916740)) (node (lf 1053962173398221003) (lf 120957688315946) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 7718199347) (lf 112159850332176)) (node (node (lf 1237135) (lf 91268592222216) (lf 1237135) (lf 1237135)) (node (lf 8120901719) (lf 6979878972) (lf 8120901719) (lf 8120901719)) (lf 68726792364093) (lf 109963645616186))) (node (node (node (lf 4764803079) (lf 9150593976835685220424) (lf 4764803079) (lf 4764803079)) (node (lf 64325524299813) (lf 115458116829196) (lf 64325524299813) (lf 64325524299813)) (lf 876645) (lf 3424553)) (node (node (lf 3154255887) (lf 12819136548) (lf 3154255887) (lf 3154255887)) (node (lf 1459208065542299652) (lf 111061680865316) (lf 1459208065542299652) (lf 1459208065542299652)) (lf 68726792478797) (lf 3260771)) (node (node (lf 1261056275651919880) (lf 13288333382) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 121509793849485) (lf 909824986230325298) (lf 121509793849485) (lf 121509793849485)) (lf 7986798647) (lf 138548935098396)) (node (node (lf 125356406513796) (lf 9127297032) (lf 125356406513796) (lf 125356406513796)) (node (lf 51133398278219) (lf 118755041148988) (lf 51133398278219) (lf 51133398278219)) (lf 2105583) (lf 1671244))) (node (node (node (lf 139273) (lf 136354072559706) (lf 139273) (lf 139273)) (node (lf 101717107859607) (lf 801722101559345172) (lf 101717107859607) (lf 101717107859607)) (lf 7047258149) (lf 3522871)) (node (node (lf 9346855575561) (lf 122606687518758) (lf 9346855575561) (lf 9346855575561)) (node (lf 127008023044231) (lf 101166210318374) (lf 127008023044231) (lf 127008023044231)) (lf 1080994218402152652) (lf 3277173)) (node (node (lf 1286173) (lf 852063) (lf 1286173) (lf 1286173)) (node (lf 1071978770998018190) (lf 972875383832248370) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 13872528070710259417176) (lf 9298059818845317169180)) (node (node (lf 162734700544008) (lf 7969885227341442498568) (lf 162734700544008) (lf 162734700544008)) (node (lf 1810525) (lf 15838576708) (lf 1810525) (lf 1810525)) (lf 1056893) (lf 123159664394326))) (node (node (node (lf 9597722763) (lf 909832137216704520) (lf 9597722763) (lf 9597722763)) (node (lf 33539064487979) (lf 111060607123476) (lf 33539064487979) (lf 33539064487979)) (lf 16040911047) (lf 3195205)) (node (node (lf 12013707411) (lf 1004418177570586674) (lf 12013707411) (lf 12013707411)) (node (lf 12101532535098123534344) (lf 11141021734) (lf 12101532535098123534344) (lf 12101532535098123534344)) (lf 16040911055) (lf 3383707)) (node (node (lf 990879889489084556) (lf 7748263089678137262088) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 119311441748167) (lf 13557497930) (lf 119311441748167) (lf 119311441748167)) (lf 16846315739) (lf 102266661453876)) (node (node (lf 16040452267) (lf 6272559594774731063308) (lf 16040452267) (lf 16040452267)) (node (lf 121510733389981) (lf 13556842570) (lf 121510733389981) (lf 121510733389981)) (lf 3285391) (lf 117659824472116))))) (node (node (node (node (node (lf 1106053) (lf 9298167918430513791028) (lf 1106053) (lf 1106053)) (node (lf 1425552) (lf 8117234002149041668108) (lf 1425552) (lf 1425552)) (node (lf 139103053652125) (lf 990902976481296458) (lf 139103053652125) (lf 139103053652125)) (lf 3260685)) (node (node (lf 13624270987) (lf 1004392886252634124) (lf 13624270987) (lf 13624270987)) (node (lf 138001260109979) (lf 9933062164) (lf 138001260109979) (lf 138001260109979)) (lf 1108016365720617126) (lf 3162439)) (node (node (lf 14161240211) (lf 122609103994954) (lf 14161240211) (lf 14161240211)) (node (lf 14497161352) (lf 12349423658) (lf 14497161352) (lf 14497161352)) (lf 70926084186217) (lf 85771570872336)) (node (node (lf 778255) (lf 666607515668217864) (lf 778255) (lf 778255)) (node (lf 118211661586583) (lf 15839199340) (lf 118211661586583) (lf 118211661586583)) (lf 9298289549712696230074) (lf 119858847760436))) (node (node (node (lf 4630814725) (lf 9150503904843137646664) (lf 4630814725) (lf 4630814725)) (node (lf 1089971177462849682) (lf 1062926485121630220) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 1843297) (lf 1062964968565866578) (lf 1843297) (lf 1843297)) (lf 3440925)) (node (node (lf 112710479093899) (lf 1004393987374891044) (lf 112710479093899) (lf 112710479093899)) (node (lf 68723570810909) (lf 101166076461092) (lf 68723570810909) (lf 68723570810909)) (lf 16040960235) (lf 3277145)) (node (node (lf 712727) (lf 122609103093828) (lf 712727) (lf 712727)) (node (lf 1679437) (lf 972870985785737258) (lf 1679437) (lf 1679437)) (lf 16309182643) (lf 98966515908636)) (node (node (lf 10805813393) (lf 801715504489578504) (lf 10805813393) (lf 10805813393)) (node (lf 12691900407449987498056) (lf 13556596796) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 140754468946156) (lf 131953878499386))) (node (node (node (lf 11208302727) (lf 136353133035596) (lf 11208302727) (lf 11208302727)) (node (lf 99517816152213) (lf 9396191244) (lf 99517816152213) (lf 99517816152213)) (lf 1892581) (lf 3359023)) (node (node (lf 9731956875) (lf 122606553301028) (lf 9731956875) (lf 9731956875)) (node (lf 47834058006599) (lf 129753378816036) (lf 47834058006599) (lf 47834058006599)) (lf 13429788193594314408012) (lf 3260781)) (node (node (lf 3959660571) (lf 14966931530) (lf 3959660571) (lf 3959660571)) (node (lf 129756131049612) (lf 8707755013380910923826) (lf 129756131049612) (lf 129756131049612)) (lf 16712130743) (lf 7527109337371195686940)) (node (node (lf 127005338427527) (lf 74774575808520) (lf 127005338427527) (lf 127005338427527)) (node (lf 138003542139083) (lf 13288128580) (lf 138003542139083) (lf 138003542139083)) (lf 2056415) (lf 138552156323916))) (node (node (node (lf 79174032212100) (lf 9150593984532266614870) (lf 79174032212100) (lf 79174032212100)) (node (lf 135801968320663) (lf 12349243412) (lf 135801968320663) (lf 135801968320663)) (lf 7852564517) (lf 3178813)) (node (node (lf 9731956873) (lf 11409285162) (lf 9731956873) (lf 9731956873)) (node (lf 1035945575865442438) (lf 91266444918822) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 7584211051) (lf 3449251)) (node (node (lf 10478164998020038606868) (lf 1826932) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 133605361377491) (lf 111063023042620) (lf 133605361377491) (lf 133605361377491)) (lf 140754200477880) (lf 123155772080156)) (node (node (lf 129204361715851) (lf 120955406614536) (lf 129204361715851) (lf 129204361715851)) (node (lf 68725987057741) (lf 1062970465587003460) (lf 68725987057741) (lf 68725987057741)) (lf 1056881) (lf 136354475212896)))) (node (node (node (node (lf 1204359) (lf 9298077849736501100602) (lf 1204359) (lf 1204359)) (node (lf 11289668611578937106450) (lf 747674508521160716) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 9298167940976811278492) (lf 14093811794) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 3490065)) (node (node (lf 7453250302387237781643) (lf 122604942295052) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1126004372998078618) (lf 747687702123823140) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 8121032805) (lf 3260747)) (node (node (lf 3557007381) (lf 122610043519064) (lf 3557007381) (lf 3557007381)) (node (lf 12175256455500821782538) (lf 1062942977796046890) (lf 12175256455500821782538) (lf 12175256455500821782538)) (lf 16175194349) (lf 1179664)) (node (node (lf 1319055) (lf 6567779555349635563528) (lf 1319055) (lf 1319055)) (node (lf 9076798002144061472918) (lf 120958628036700) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 70926889558125) (lf 138550545711156))) (node (node (node (lf 10000375941) (lf 123158724870216) (lf 10000375941) (lf 10000375941)) (node (lf 33538661834789) (lf 945832893065232396) (lf 33538661834789) (lf 33538661834789)) (node (lf 141302345474265) (lf 120954064535644) (lf 141302345474265) (lf 141302345474265)) (lf 3490079)) (node (node (lf 112710479093893) (lf 105015709827108) (lf 112710479093893) (lf 112710479093893)) (node (lf 1564847) (lf 972867685371576356) (lf 1564847) (lf 1564847)) (lf 16040943819) (lf 3408225)) (node (node (lf 14429642899) (lf 122609640030276) (lf 14429642899) (lf 14429642899)) (node (lf 51132458688525) (lf 1062942978333311018) (lf 51132458688525) (lf 51132458688525)) (lf 13724936103172250681444) (lf 113260167282716)) (node (node (lf 1351717) (lf 801715508247674888) (lf 1351717) (lf 1351717)) (node (lf 136904298930377) (lf 852028) (lf 136904298930377) (lf 136904298930377)) (lf 140754468831452) (lf 1638472))) (node (node (node (lf 11208417415) (lf 119860592590926) (lf 11208417415) (lf 11208417415)) (node (lf 99517749035156) (lf 1062926485121990668) (lf 99517749035156) (lf 99517749035156)) (lf 1990887) (lf 3277107)) (node (node (lf 11745222795) (lf 122606687125542) (lf 11745222795) (lf 11745222795)) (node (lf 12027736550504854511622) (lf 972867687250853924) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 132507057873101) (lf 3285391)) (node (node (lf 14698127515) (lf 14966997074) (lf 14698127515) (lf 14698127515)) (node (lf 12322920488879339945998) (lf 118759201898546) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 16577781943) (lf 9150422815860589019164)) (node (node (lf 126456052375686) (lf 945830694041976840) (lf 126456052375686) (lf 126456052375686)) (node (lf 120410684874907) (lf 13556596804) (lf 120410684874907) (lf 120410684874907)) (lf 2023615) (lf 138552290541646))) (node (node (node (lf 109960827576452) (lf 860285394489851912) (lf 109960827576452) (lf 109960827576452)) (node (lf 136901614297269) (lf 972858889278554132) (lf 136901614297269) (lf 136901614297269)) (lf 1892455) (lf 3408193)) (node (node (lf 720655664502898824) (lf 1004423674591936554) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 40136939708425) (lf 91266444984358) (lf 40136939708425) (lf 40136939708425)) (lf 110620845065368920025317422) (lf 3219847)) (node (node (lf 121506572230797) (lf 122610042962008) (lf 121506572230797) (lf 121506572230797)) (node (lf 119861130453138) (lf 12348883004) (lf 119861130453138) (lf 119861130453138)) (lf 2056315) (lf 9150666010240467468316)) (node (node (lf 128655344099466) (lf 972852293282758664) (lf 128655344099466) (lf 128655344099466)) (node (lf 12839492374438441861196) (lf 111063962566726) (lf 12839492374438441861196) (lf 12839492374438441861196)) (lf 17249050849) (lf 102266661453876)))) (node (node (node (node (lf 872488965) (lf 9298167921729048674362) (lf 872488965) (lf 872488965)) (node (lf 102816619602099) (lf 801717704049704972) (lf 102816619602099) (lf 102816619602099)) (node (lf 794719) (lf 14496464984) (lf 794719) (lf 794719)) (lf 3293461)) (node (node (lf 9887580933094851559428) (lf 1004392886789505044) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 4094124061) (lf 93469494558756) (lf 4094124061) (lf 4094124061)) (lf 8121032777) (lf 3227987)) (node (node (lf 810733704834072708) (lf 122609103093820) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 120410416455883) (lf 1062942977796112426) (lf 120410416455883) (lf 120410416455883)) (lf 7852679251) (lf 7379535378184181071888)) (node (node (lf 1269903) (lf 738665113464373256) (lf 1269903) (lf 1269903)) (node (lf 6510288983) (lf 111055641018428) (lf 6510288983) (lf 6510288983)) (lf 68727329366109) (lf 117659958689846))) (node (node (node (lf 1105927) (lf 9150548940839411433544) (lf 1105927) (lf 1105927)) (node (lf 64324987412517) (lf 76973599129612) (lf 64324987412517) (lf 64324987412517)) (lf 1153045214564941984) (lf 3260709)) (node (node (lf 918820095555379338) (lf 891817740586237988) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 21475885116) (lf 11006410788) (lf 21475885116) (lf 21475885116)) (lf 15772246187) (lf 3514795)) (node (node (lf 963870385950048390) (lf 129757338239044) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 59928551661581) (lf 972875381952970802) (lf 59928551661581) (lf 59928551661581)) (lf 8121147507) (lf 123155772080156)) (node (node (lf 15302295717) (lf 101164197412872) (lf 15302295717) (lf 15302295717)) (node (lf 1117015867454570696) (lf 115456506216508) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 14093889000144529899614) (lf 136352864600136))) (node (node (node (lf 1122313) (lf 136353804124246) (lf 1122313) (lf 1122313)) (node (lf 101717107957927) (lf 7969732111551181389844) (lf 101717107957927) (lf 101717107957927)) (lf 7315726437) (lf 3424567)) (node (node (lf 13892968591) (lf 11140849702) (lf 13892968591) (lf 13892968591)) (node (lf 127008023060679) (lf 801731997163995174) (lf 127008023060679) (lf 127008023060679)) (lf 139104396091597) (lf 3539313)) (node (node (lf 14698111115) (lf 14764728412) (lf 14698111115) (lf 14698111115)) (node (lf 1071978770998051014) (lf 11946328114) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 66528440295513) (lf 8265042150715703230492)) (node (node (lf 7046750217) (lf 1062924286098440200) (lf 7046750217) (lf 7046750217)) (node (lf 9224371956933029675162) (lf 14496235588) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 2105473) (lf 1966192))) (node (node (node (lf 5033271307) (lf 122604673794056) (lf 5033271307) (lf 5033271307)) (node (lf 16644513974) (lf 1062930883168206868) (lf 16644513974) (lf 16644513974)) (lf 7047274535) (lf 3522881)) (node (node (lf 5570453523) (lf 122607492431922) (lf 5570453523) (lf 5570453523)) (node (lf 48933166948361) (lf 118758396592166) (lf 48933166948361) (lf 48933166948361)) (lf 16175194287) (lf 3506557)) (node (node (lf 121506572181645) (lf 630578719186059272) (lf 121506572181645) (lf 121506572181645)) (node (lf 1761367) (lf 118759604551748) (lf 1761367) (lf 1761367)) (lf 16980599019) (lf 1425454)) (node (node (lf 1360147563759845390) (lf 990866692597579784) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 139103322218715) (lf 108859436630086) (lf 139103322218715) (lf 139103322218715)) (lf 1157563659344281824) (lf 112162266251316)))) (node (node (node (node (lf 2483134469) (lf 112163608428616) (lf 2483134469) (lf 2483134469)) (node (lf 133603213615283) (lf 12349177868) (lf 133603213615283) (lf 133603213615283)) (node (lf 1843423) (lf 15838576744) (lf 1843423) (lf 1843423)) (lf 3490073)) (node (node (lf 9887797112474035109892) (lf 9932890132) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 68723570860061) (lf 7969795170742057713700) (lf 68723570860061) (lf 68723570860061)) (lf 7315742795) (lf 3359063)) (node (node (lf 810733704834072708) (lf 129749620613180) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 981897982156300426) (lf 11409358890) (lf 981897982156300426) (lf 981897982156300426)) (lf 16577880275) (lf 117657408552976)) (node (node (lf 1826967) (lf 8117315064743311228936) (lf 1826967) (lf 1826967)) (node (lf 66526963769417) (lf 129749620391996) (lf 66526963769417) (lf 66526963769417)) (lf 114852675792889672121417788) (lf 112162668904506))) (node (node (node (lf 2617368583) (lf 9298167929425630068808) (lf 2617368583) (lf 2617368583)) (node (lf 64325524299797) (lf 118756651761676) (lf 64325524299797) (lf 64325524299797)) (lf 876647) (lf 3457321)) (node (node (lf 5301739535) (lf 11006631972) (lf 5301739535) (lf 5301739535)) (node (lf 11953940561512800755716) (lf 115459727441956) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 68727060930637) (lf 3309923)) (node (node (lf 153937533648916) (lf 14966898758) (lf 153937533648916) (lf 153937533648916)) (node (lf 130305886871693) (lf 11945934898) (lf 130305886871693) (lf 130305886871693)) (lf 7986667575) (lf 6862999529118679597084)) (node (node (lf 1368103) (lf 972852292208787464) (lf 1368103) (lf 1368103)) (node (lf 67626072694811) (lf 120953259130940) (lf 67626072694811) (lf 67626072694811)) (lf 2105567) (lf 117661435084876))) (node (node (node (lf 4899086345) (lf 138553095848026) (lf 4899086345) (lf 4899086345)) (node (lf 135802102669479) (lf 801722102096216084) (lf 135802102669479) (lf 135802102669479)) (lf 7852630117) (lf 3359035)) (node (node (lf 149534722342924) (lf 105015709876266) (lf 149534722342924) (lf 149534722342924)) (node (lf 1035945575865450695) (lf 12349390886) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 1135039063399416012) (lf 3309941)) (node (node (lf 33537050976269) (lf 1826920) (lf 33537050976269) (lf 33537050976269)) (node (lf 63227757748243) (lf 8707854092572713254962) (lf 63227757748243) (lf 63227757748243)) (lf 13872528070710125199448) (lf 112160655638556)) (node (node (lf 1400875) (lf 891787500795248648) (lf 1400875) (lf 1400875)) (node (lf 53332555817037) (lf 950340) (lf 53332555817037) (lf 53332555817037)) (lf 8658034801) (lf 131955757547606))) (node (node (node (lf 10403029131) (lf 9127583752) (lf 10403029131) (lf 10403029131)) (node (lf 67624059232307) (lf 118757188632596) (lf 67624059232307) (lf 67624059232307)) (lf 16040911015) (lf 3227973)) (node (node (lf 14161191059) (lf 122607492825138) (lf 14161191059) (lf 14161191059)) (node (lf 119310502125705) (lf 990883184466690086) (lf 119310502125705) (lf 119310502125705)) (lf 16040911023) (lf 3408255)) (node (node (lf 990878240020267148) (lf 7969624018563054534664) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 119311441748119) (lf 14094368850) (lf 119311441748119) (lf 119311441748119)) (lf 16846315707) (lf 109963242962996)) (node (node (lf 11745419407) (lf 6567707499954620760076) (lf 11745419407) (lf 11745419407)) (node (lf 139103053766813) (lf 129755928952906) (lf 139103053766813) (lf 139103053766813)) (lf 3293443) (lf 119858847760436))))))
set_option maxRecDepth 524288 in
private def p24041 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b4c31f46a18dce1a82344c6e70d111b7637a86f28cc31bd433046bd8dfa1af2300c6fd0c011a7e37e869e8cbf1bf432f46558dfa1952367c6cf0db91aae36786aa8d4f1b3c35346a98dc21aa2346c6e10d1919a637086688c0b1b8430244ef8dde13ba352c6ef0d491aee37686ba8bf31bb42fc46958dda1a522dbc7050b6d1b3637f85b68d831c0c2db46bf8e0216da35ec6fb0b6d13be36684ee888b1af422246bb8d761112318c6c1088918be35f8444831318bc0c4462d8c620622300c62d0311001630080048bff17fc00245f98bf200126a7c45f18fd0de620d837886f7106c1bd4351883a0d42279c2ab09e510e620f843899fb0aac67e4cf7815a33da657c485195d35362f482b899cf12946734cd581a6335265cc5271971352e2318c8098bf0aac62f4c3f87fe30fa623c033188d080e157820286b310941ac4357884a0d5a1aec42506b909ae156826a84db0ab4136429385560a4a146c2ab05190a2e155828a8723108c1c8438f88460e3a1c6c423071909a615682688717108c1c543db88420f6a1ebc42107ad0f5621083d487b310841ec4435883e10d2219c41f086510de20f84369a9311ac64c4c678846319a639c2ad18e5351e0798213199a04426a2c13f1a871ac430ec6e70c3932ce2428cb29a8300941604d3f82223374160463d8dce18f232bc6e70cad315e62b82129a7b05340bc4d3b8a660b0469cc6830dbd34de0fd8d35810a07b2699c6170dbd34c60258d29039934be26684d308a534b6029848505cd34ae2bd8575045534a606980cf002510a620b85e90851349e2bc83ff0b5134960168d05088e06e24c5c157018e0692315c6790c5513ce2bd828c885b105c21644f189e613c422946e58dce1b924c0cd251302058c0b289729303262c0af89809a4b261c4ba81611381348e0238d218056019a68fc1f903d53476325867a9a37149c08483709a33105c2f4842919360ada68bc4b708a53456017806e851f0aac1474d13805a011c0334d1181fe0dca687cd011a09343601581191a17003c0334d098846107c1d94d078456004c0f281550521341602381ce9a071084211836c9a03120c23f85d490231da414b881099ff03fc1b84cfd8af60a3a67dc46b037133e6015806a99ef069c2038cf285230aac1484cf5855615ec1484cf3829a05f2676c4b7011a07ba04bc0750942025c6768be297eb13fc27d845297c701d40f144398bea10e25e4cbf517c60bcc5e44bf585f20bbc5fa4835874a20d2678c39d072e0e6c41e4cef85f2116c1604ced98a2180a675c033022d33a60108ce499cf01ec0f14ce588c20b0a671c33708c2128403a802103c6190c16146838d5a1a0a30bc6ad0c2d338601881b499bf0cd40b08c6f192a337634286198cd6186266dc44d089e161a66cc4490896161a61ec4851879335e2e485c50b860714136819d040533562e485c5038e080a1adc41f019a0d6a669c4170bca10aa668c45f0b321322667cc510c6533363258612999702ec2f585d49993109421182e6998f080c04380d70641331603d81e099871464079853518ae0852325c6ed0c95330612481bb806606ea65fc0cd01dd32ee65d8bdd197b11946114cbb88be11845ef4cb982120dd265bc01b057d32d602680d705cd32ce0298cb184020732657c257187932b65eb8337147d32ae041831e9953053c0a5831e994f108c271801302920692323c66d03431bf432341918322068407746258dea189205dc5770aea114a05bc0b7001202ea652c08306412ffe5ff8bdd194a2f3a5ffcbff065a0cac5224bff97fe0cdc51c4ca586620cac51645af884a035c2d74ca381060c8a650cca117ba0cd45224ca186660ce45164c9f9482306c19b8bd8993b105c15c842b193719d435ac6b70d69326601881b8992f00bc62c80128b070aac2c184f10ba9060621082ab0b0a17520bfc17f03160602641c4451906132264ac23901e60442649c47b00820b32648c089089a07c4647c151002532360748066991705741dd8589082115b62bd85d48ad315b42dd8568991317b42d24c878b2e0ce42644c858bf619ea641c6c30dda1aea640c01f036131fe11e81b098fb12842624c7b8b32131a63cc2bf099231de33f86c58dc21b1263ac44903d931c62cc85348c8731c432145fd8bfa1b7429a4c738aa204d4134468b8d1631c6376867a98df119401282c298db14942c2822898d703d40884c6988ce09040d84c678aa204d41c646158d9e1852632c16106720282090c1250a7609542ae86550dfa1b8a08dc1210016046a037c081016101b6037800700d9132e20f8438898f132c21e84c698c7316408b4c61896e02341904c5f8b060a3262ec08103f207b262dc1170022316407580b098b303ec07c81a498af192c37686d88b5f14041ad45ad8b5a16e42d74c558a32084a629c42506b51ace35986428d0f1bb434545fb8bf61a1a628c6ed0c85313e0008c4d89420782625c4a1093e2c4234cc5fd0d31312623a82ca8c9f17f43274c47849206d2622c4c918871a2c359c6ed0d85191632686e10c89183635986d30c19138e09781330025137e271844909bd3106098812d002530fe2bc814f07ad30f602981ce8de3197c37e86f0987706340ca817c9873052c0a78322986f063c0cb817c93bb0bb417c82f513b930d65988aa5045e2da208fc02f023d) (q (ReplayFast.packedGroup 6 0x22a628b8c709107112c22884e090e70cfc716486f89421bca165c3bd062500de01b895b059623540ec8e071c7621ba01bc9290596256c0ec88730596256c22e88d5006e06c41178e3c806f0b2c4ad845d006e0c9c46a8e2f0c721a0c62482be90e70b2c0138928859722f416588d4806f235401b82cb855a0abc71b82ca90db113427042cb855a0abc0e481d1800e06e201bc03703a2117422d88b283a324d423488c4806f256c46a82cb11aa00dc70381d9110500de703803703b221e201bc02705560ab415781d90392072c7038e3b03a20034226886f03e2146443688730c6617ec35d84a5006d21ce349887290d3111c22684dc869b03f411542cb859622ca166c4ab19490b2e71788b7118a0ab41578e0710d207240e58e3b001a003c226844f11560aac15781f1115200f417684750dc219ec2fd82cb059a0d341bb832106e222ec46184a51c6138f670388729c770aac15682af0392003c115844f0395312617682f91c7521f603a809a90f709f43ce40379c5e0ab415781c90396381c01b800d089a21ec43e832105da0d3462441d19c5e0ab4157846f08ea0744023887a9c77381c43d4e3985560abc25b808d03e138de22381ca9c6b128435d4e2188b208e47104e33883a03140c44e218a323882718c51d0d7538be15682af090a014c0e84e2d8956328a715c00d016538a631c8609013d0b2623a82c89c4f0f046514e2580920b92711c07b094a0c4a409c297054a204a710c5590a65387e28982089c3b0424293822a8c0b181404d4e1b83d607a42248009037138661048d490a25385e15582af0db91fce14b87f29c2b01d404f4be389422f8a302c6050c691d0e0bb811e8e7f1cfc14c87429c2715643c64e1185e611d401e82cc9c1f147407b83629c1b03fc08e4e0b8a3214ca704c2ad04e1381e15682af1c0b011c0e44e038ae61af26cac5251b2938062b9859e9bff299c5c48241154937f62fa8d569bf706ac21c4df9815a069c0be4df78a72049c09f861b0d3e0dec162830287af05642c283d69beb031c06480129be7358c15c4df18a9e09b26f7c1ab099504ae29f812b04a935e614f8d789b9f3104009821904d1325e0408c9699e3049429d825490ab0e7442a48678dc6051c14f85731b9d20d6678883510cd37b63f383a50f6520de1d088368fcb1cd43f283e30e791cd61f083eb0e6937ae67683db0112054e0a9801299df124c6774de9826a0e4241bc397074620da6f3c125024e1e5a6f2c1251bbd041e083810303490bf624a82fc9bc705f4679814b03dd20c61d088309bc30f9c1f4876a9bbf17841d18d429bbb0aac0a681a485ab035427a82d49bb705341484d8b825614fc6c586709bb3140406b835c9baf34e42974dd5814e0c641a241bb848e06ea6e9c0811ba312b40f64dcf8cbe0a026e6c14d19f918462f286109b9700a40584dc983060a0232dc1410c3e196a6e3c0fd0449371609a838e8cbb19742db4dc38636055c1ec4dc182a6069240ac5730ae220526bcc1470ae635e40b44c7f807611dc63f4dbf805e02c26dec0211b770afc6dcc09b0c161a126dac17f186e05f46da80ee9b6f06a46c64db58056018c0a44db3819a13d4168835c9b0b361415c4db198b204726d7c02b190e004a6d6c02b1b57321c0334da98c3a19c415c4d9f8bda135c6cf4da789ae144a6d2c02b0239368e4de8aad03b22eba63ac1b5036e002463a4da1805a11ac0de42d585aa0d724cec9e9132607544ce4d9f8b5617142894d9d8352100c6c64d899b120b02308c4eb017e18426a9c5ef1aa5329e0548ca69b1f051c6c741498292052c0094d8f853e363a6cdc1a504c6080a6ccc60b0d95365e2a485d4869f13b41a74d958a4217526c9c6750d6a10b26c8c5cb040510ae1f585db0855363e2b982809b1b17d421b46dd895a07aa337c5dd056f0adc2cf86dd0cdd1b0633586c09b171a841bd4d559aaa142a6a1c42d1a860502200c5ef0802355a6c4c63b0d091836306842c9b0f0ad46c2cd510281360e620826a9b0316141ed4d7f8a7e35f6095837a9af700bc0594d798b3e1be631586f89aef011c0e64d7588d606da6b9c48505c935c60cb80ee9adf07644f54d6d862e16ba6b5c1a9080610da6b4c1590b0a0f626b3c3f9086d359627b85129ac7183c33a4d53880a354a6b0c5e9056d357e2f482b7193610aa6aec6d10a19356e04180b88daf19dc36b4d598bf219ea6abc1ab086d355636a842c9aa706a421b4d518c3e19d25f7c2c717dd33be275850c8dab1ad436a4ce989da07da66fc6990d0133161968ab699431b743574c9f8352132a64ac6830c5d321e0218045034931fe2ff862e98d30624360461181be142c30886d698cb13d41ae4c5b805202c44c5c00d00cd1c162328d3a8e0713d4289470185a20e3a37fc02d03691bf6084852704511bee0178c5a8deb007463246f388be321a377cca1193d1bb6210898a8dcf0cdc67446e1803633ba369c02519bd1ade2528cc48d5b008c634469388ce31fa33cc025192910ae20b842a869f10741a7462d8cf218b233bc6790ced197633c865c8c4319e431046118cf218420c4c6b7031118a635b86288cd71adc349460f8d6e183a30fc6b70c3d001633580048c7719ac31d460b8cd6182a329c66b0ca517fe35685fe8c131ab4304469b8d5a1a6a368c6d30da1192636986488c7f) (ReplayFast.packedGroup 6 0x1cd2061c89d12c622844518099053a1084212831f002200244af80c3066e24b2061c01f018618e43048e1502ba0a6c48d40c38942007c22e80910326066c6a5822d022e13242c480c310b9045e36486091c2a057408b429d9146128400f895f08ba0c9c233815d1c2a180c305860918a21b2c31c8be30992352c14e891a88cf228c233891a8e6b107c21083e50e6a1f8a233c32700ea007c4af829b08ce259a14dc4a108ba107c21081650536132473f895885371b0c3658c510c762f8c14d8d4a9147026474188e8913b02647338327003e257c22e88a30d0a04a444e48a38842026421284ab064a004403880091cce0c9c42b801f12be182c31d809f190208b40ae8117114522762108099084a12ac192801100e20024733885712be227449988b50c1218e4640822d023922d6193801f013e0594489484d81ee085231ac29b1c5906ee20f842111a5026604c88a10376258c4a38331093e01dc45a895f08ae18d442689671a9e246a426c84d118118d620f84210c7218d430488ce91e700ac685811c91730be465b484d914221346238906909b026445081bb12c6127c03b88b9066e22d44af8457083e108442688d38d0a19fc30588cf8d8a027c264815d1cfd22e66238900916b0084493802112c60cc424f895f08ae39bc492892f1272145c64185991225229e22d8128910308b40da4633802a008467d88b4837722840dd8633118121c625681ee8c6700cc67d41bb9cde06ea094c2bf05f20bb417a893f110204a44aa41bb803e257c22e81bb129624e403b832d109a1a14305809b01b607540ec88dd1a4622120ddc01f12be11740dd8633109a1a1431d8c81047a08dc47a463392be11740dd8927125e249447b80f70a3a08dc64086330c961aec10a8499094a09ec4728d1f03aa233a435c2e907612136743894686eb11dc23a88a71a5a22e20ddc375037623021f8c32d05ea0afa1bac01f12be117407e837507e209140ea81d9119e234c435832d00ee00ac74381170d0a0574305809e8b2317a415c8c9b08510fc64af81d511950dd607e80910346066c1ba808f03b20fc4438802b008e004a1f8c2450b8e066c12b82911b8d0dd621284231a5a07e46e88071001a072412b820701b6007c22e8901120e240c19682ed1b750266450895912be39bc496845b00420cd404c83751292252c28b82c30cf61aec211842508ee11d44698d2d12750dd64af845b06ea0cd401082cb0d160b0a04cce6f0132253a1bace6f129d026604c89468253108c2128e748133259c221895906ea24b419a802112be116c161867b0d2a0ef41b28361025203c43438077061e1a0435586cf0d0a182c479809907e214bc2cd81d910ed0fc62a98393083e108c6fb83b6813301dc1c98091083e108402b802b01320d146ef884c813314bc2998591045a045c0ae809907e2183605f860d01c123ce2218959125a0cd4010895f08b60b0c33d8695077a0d940788c49012223040c9819b11e605f467548f3848e0924479494388d63302492c423084a11dc23a88cf1a5a249242ec17d022d0dd62e685bf0aca25644af837510ba15644aa439588ee11d4430437592de252c2e685bf0aca21741ca8375089e250c16283011ce53a460158e8f808e01aa4a1c423084a38dc4a1439592de107c211842112d60ef442c839510a52186211842511ba34b44a14375884610841ba485d8b8e16fc20f842110ba21841f085a910c9250620f842305d20eda0ddc46b0375236e211842508ee11d446d8d2d12813a3625684da9147228c0b2889a990311746404c49877a3122622c4691889215e19d8e668d7f1b9435f485590aa107c21186978d2e215a42ac41f08461a3234bc39710c11a361d1885486270cac24f86970d321a34340831300023392745c44903dd3a262fe868090db111c4364e87865a0b0a742c41f08421dac42f83e310c53a0e21084251d03023425b83249cff16242064e7d801a02c2061c41f08421022060c0c1018617e273dc423084232e273cc335058539de07e811c9a6734cc29a4e7585fe398a352c6a50cf9357615c8d5d0ce539ce2a9841f08460e8c41a437581fe0dd2738c25704e139be21184211cdb03fc1b74e6b805a33ea734c5531a11399e21084251ccb12ac18e4e6380920b82730c3e10ec915c62c2815905210ade2ee8571056d146e28d8573042935ce0298d728ad717c42b5456d8bda15b26b8c18b1ae1397e2f98d569cbb09ec0f742cb80ee0cbc1654e5b88860d9234dc69b0ca139662f885651c53172c289446788ce08f471481b09caf0ef44214e55895a1372729c4ab0641394622681cc9c9f12dc1914e49877239242f885d49c9b10240a784129c97053c1ed4e49877215141d84e478bde0ee2722c65d04a9390e11b8a629c8308fc454815f0dbe185c6354e3f84ae073a71ec257044d38ee2e185bb0b4d37a62a88de89c6f0b7c1738049060d311601381b0862301dc24f8331188a0c42718c011017138be10a86791c5b0a7c29a4e278c9618ca652c03703aa24d2638c6e50c4d312607b851d06c9256e195849f0991000e0018214925319dc3754653867a389a318c2150ca618c2333c64b0ccd23561e080b306e523161e0831e807f01e401f8004918700bc45ec0ff023122ee0058011016922de00680b48167002c00880b291571284264829f19cd))) (q (ReplayFast.packedGroup 6 0x361a2edc1270bb6350a720cb8516f60bb45ba4d45854a1cda357c0950e550366008800f01b118961d484388857351421442a7842e31ca0c1cb1f05f22c4a09ec13504d9043e08782a708560fac35886af0c3a189409e818302cd37de2de85cb1bed38d6398810f0f05232e4658ac914aa08e454e4e2d92f6290c17c8a2c8cbb14fc32e812a971f04945c74df7875e15926efc3eb054a34626e3c3a911d91a8e0978372858f0494163853f06f6188635186210281371610b8cfc9b83085c67e819504d92f2629c837a93f3179421648c9919227e24e8cbc913a136ee4c98ab705f22b126dac0270585359e62c81369a9f1f6c1f387bc9a770e8c3ec4c9b820a06925c7c5e5193511ee2ce8599171d0b3e23d82ce9a3f05640a88372990304d41354abb831a0e3a090c3a502412a6e2e285bd0b4d294e02781ce93f32aec5298239153527be02981cc93bb013c64042b5856a24a42ae49d193de27744e849df93be27e417689d89a1f01441c182e499d70024671c00d00d5333e29d812518d13326023804504d9331e2f083a30859330e0038e7c993b0cac65b4c9b8742350a646cc7719c9320612e81ce98f319c432b812a98af0b1c1bd4c4d8bd2364c6b040a1802202c204ec53b0ab9000605080010139312664a8c6e987f053414746bf8d7e15725f1c2a3052a1ea25a4c081016929ee3e38a6185321e7a4edc101044d27260d3817892e300944b7c5190e0925b602482e292d31464079821492c7090c147495b81e631524a5c00d03d9252604481ec9283112c22382571c7e003c115493f804a3a1a1f8c02107e122a611f88a89277117c72049339c0e343a498c239198522d61578cc6914f22d4453492f80423a1a39ac45b0e691ade11c86b68adb0aac2b64927804239e2492c46112b520c61d18830920f11a4483491b8352359a48ac0cd18c9242e2108c3e920f009c15f48b988b622e2481c0751899240623282f7058123e61e0832291ef069c6da48ef80920bfc67c48ed8aa23712475c3f91b6d23a60d4843491cb172c2e2852909e1238602882e091b712bc19248d987fa0dca469c47d05c5234602681a486a303142768350919f069c06481a4919b233446788b505e62f6a467c8a71399233646688a71391233645a8bc69197232c11a824116ad232e7218a869193232411b823514f523265308241169122d617c82ef17e5229e4f482ed13b5228e01b81d5122122766ca82289103109406681a490df121405d486b89f2114a430c5e91939217604583c90645215e04081ee90a317ac2b24815884237021a7c34f12951cd61768d408d831a7c37142cb877a396c16546b781e6146462b8e208b6f1ab466786b68b2b0c0c1d8458d883e108c4354499884a108c46c8d2d127d123601681b888df192c35d82150932397221dc02901d201a21bac43b08ea11dc430846f05360dd411e859488df11d423b88610b1a10ec116846f048208e41ba848d0b6e001c0da45b7999238fc468448d884610942db443b924a11d423b843b10c1122e00781ce88771234012843a88830094160867b0c9603cc6788212887710ec220848a891b11d423b843b08820a6c1ba802710c2122e246848b1a7518ce2e683930b7e159442a462b82ee046a2dbc8f91a5a23222c6c47508ee16322cac9150846109469688cc8b1b108c21289031a5a232a29bc2451ced0dd6211842506e9119e04081ec882b12b462e43958652395a184c0470052323214ec4571c690a6e4508129988e242a061c0fd048e08a422581bc817b00cc0dc40998132030c05e8633025106ee0088009023104a6733832712be04a43058685114e24b2094c421084a12ac19280711cce0c9c42b89591236059404f40bd9142030c460892d12be02644b180bd037604a414d8e8311e2115c01082f5006615644408d3a8537257c4b1845700420cdc04c80bd02520bd415f867f0d8a1a14305867b18a206ec1c983dd0b7e10542e6842109420a745f18c791c2a131435d856504f620540a3829f0a0a141c23981670c5616da0ddc1291cde115c74185150536008419b82f5057e19ec628894f0a2e147447f88f101fa091c5f1827b045104a67378e8303760a6c184812911d50c267418517025223c214dce6f125e145c49c41bb925a3a0c09488ed1cd20a6a094c3370042115c09484a100ea0cdc01081ba8537115c47886e70d021b3c297859911c502f64af84571d0602f414d88ef11ca39bc47586e70d021b3c1a7851706110d3e74188f08613165c297429b92be39bc14d893912be39bc14d834f08ae0c2428a896b0a3a338c47f827b01fa091c114434f872a257a184c4a106110a6e25084570536119c46d89690a2e0c2664a86e68537128422b892f124a0c2449940bd92be115c741829b1cde02f4472892f124a24cc49c84a106130ce42cb8517190502f62a98e830612250405e8c4711c102f639a8971094201d419b802108ae107c20a8421084a31e414e82bf0b2a163429b867b0d0a19fc628860b0d8a078470a887d098a0f941f580bd0a0a2144360834e8e6b0cdc0108e6f0aa6119c4b489410a2e0a7214dce8312be0a6c2ac88ed126225b4233c86f18ee1b9a14dc96f12e2257c741829a853b128422b82bf0cf619fc35d86c50912131214dc33908ae24e4478802105ea0afc250868518f2182c70a811782ba) (q (ReplayFast.packedGroup 6 0x179c40d4df38a8615042294d51895a215a693c50119da0d6a67cc539073a1572380c2d10e0206741ae40e180ba37cc0704bc980ba05046a88d4c92a3049c1ce8bc88b6b3544494450d85a237621dfc5b50a190de627684190ce219d433686a11c661af41df837886d717b427a8da7019a349c48a895100920dac27a8c530bda144c2668c3919f22722693c0e912a3033427a8c53034e03bc27a85ed0a2621cc485c5ed1a4d0dae27a85ed0a26245416982d105aa13d40668c53084a17b40d384d7099a134c1b5839308a602ec79585d5055a214413b8908915f0ab413b88a3914622ba1b5c5ed09ea069c26984cd09ae245416982d105aa0334629842508a602ec4a880ef014602a4439801306d6242a4a8c1a705fe3cac4a885d49e5730e42e7851f0a960694485813700220c8a794c5ed0a253c9e1c3805105c91aa62a2838e87e731bc35483f29e4b119433c85191a653c8e08a80af02fd395e223844b1cae1a8c1b9800f05c53c8625583249e3f0b7c41b8f1d8902175278dcced040536466c8826c9e33124c5b7404d809a0b8278bcd9d0415037e6f980de852b1e0c14a87a29e2b1dfc15187b89e27111c22684da80d301a4021804906b93c460f782029e1f0b7c172804d18a51df63be82990f1d3c3602480689e1712cc18e4f098b8a16e42894d9384f231ca1cfc5e31a9a0e7c6c94f078be6132a782ce4d1392104a3b8c2990ee10fc622d83f09153117c454493b803a24ea461c177118539762a88e5c9203006c4804e7f8be639fa61fc57f187d32062a88c8093df12144f74d9b855e366a781c50109ea0822780c47d08a53bfe5c28adf03aa2a9277ecb871df7287c19b8b749df3130463b82ba9def0cd450f46978016003c035468d8d1a1a5a285ca9b0a1e142a2afc55f0f5d3bd63ea83970fa13bce3ca81c10eed390e19e8d5a97e71e7c396450b8a162a6a5e3ce4318cd0bc65f98bc705e22f6a5f9c2f505d62fca469c04911a52f5e51f8bf9065a2f5a57bcac115ee07546094aaf97762b940ea8aae9de333b41a24ae395c63bc4556450b8976139428587d69de307545d74eef828235441584eed88fa0d4c4b64eeb808e0732774c3ef0d531aa433f4a39865228e2773c5910ed92ad65e18ae903aa2ad2772cae1155207545ce4ee3956e2bb40ea8bda95ff143c54d4a93848609b24cac1ab197d074e4ca8a9303b2074c57f45098a1224a2285c50b12513abe10b84f29d5b21843d946d79d5e3ab2284c6d70a11362606580ee97ef01840a049f585f20bbc5fb450b8dae142a4cfc731052e1e8a4cac99f132a07544fa4ad1826a0eca549cad103ae2a4a622cc4508d2009c6c44907920e09da770c46515a53b7e128881704953b76128890784ae093a23fc9070d0a18ec62241cd88fe073276dcac706562af2658c47f196138c600d870495cf002c7184a8f8a2e14d24c8ca8f138626440ea8998951f2b9c55981d7151d2b9e0e981d915cd3b66249855a9daf04641274ed58b8a169a4f2c9e503b22b02769c9e51582074c57b4ed195be2a940e989b29d632e1456f81d7136513e627c8ca31d613b3e6a4899d933a2be657c81d703b22a4257ccac503a62be20c1c18313453b364de8baf05f22e62765c0250e093b0e2938ec29d930f8c4214ded8e560a5c3ce4d8f87461f123cfc2970f3d156e2f1855b05711dce083836e8e731dcc39c4d558b8a16f42d44831906237b2494c5e70571206e6c98d4c902f03f408c45e58bca35523b6c76d0e6d1e9e1a080ee8a13179c2844773852e1e9a3b6c2970f4902ae05280ab18811d2e0c6819d01dd142e2f3850a8b3f167c14c82a50e95167e40b82970ed9059e2b9814702ce167a3a7c77305320a943a747738ee60a5c40d46f1865a2df22adc9290ab519663788d8e8c93192432c4ec784762a1a762cb850ab22e222e8c5d100253b0e08483729d3b085c74e828e95772aec26542cf80820b3a715c0071c553b0610d8528909b14644264ebf876a37ea51dc329066a28ea75ec2910451203e10d824a8ba3174c2e8810119351d861dc8b808e8f203c3b082990e8d203e6ef8297101d3aee5ab822f15913ae65568b33046e2eca75bc37d06053ad623e82e69d670b441d94eb1819a0d6215ac5e305693abe75782f505f626e2757cb9d05ee270a756cbbb17360be44df4eab87c620b2754c9e517ae0be46094ea791da20d241bc47d05bd0156064813100a920d641b88349013049c09288088ea30a5415082a30ea130465fc8bd7181a0e546084ea5895e0c82751c07f00fa0692750c04d05c512c625881ec9d3f05ac05c4e9d832a09a274dc007001a02e2721c1351c8609b274cc4051bf91bc63788e009d2f011409b4c3f843e30fa74ace3706010d9e1b385289d271f243de830b0fa53a1e0c6838c8ccf199c15447298e521c9c14b877c8e530a8414a87289293252414742938b8a172c111829304d934ee69d87d49cff0ebc6f74293832a0a4a73ec4a709b539e60a68217051d39d625384dc90d713f44354e5d826a39746f44e738806355a1ccc3990f5d39a63ec83a50f5d3976293826c9cb700bc08c4e57871a0e2c09982e29c87149c2294bf182de02e254fc239153d0e663e883990fb1157e1d087d48ab7157c2d8855a8d470e3c351838a8df3304c5eb82ed17e110ae092842a82cf1be40b34d87824e) (ReplayFast.packedGroup 6 0x5e22dac5b5027d3f4623282c09f9f17c42b24c498bd6159a296c52d0a563122650c5c30b511d965f28a33065e2f42214c765194210a264ac18b0b7210da39ac45b0e6a11d464a40f78a3a03da673c19b0ba903de07b864584fa08543228ce68ea30534145473f8e7e1d4264ec46119393f3612f81ce9a870e5c6a14fcb986e080a2f2c4eb0bc93f2602e89808a47148c1b647f3875a3d4a39fc2a50e7d1d4639f87510fe53f1e0bf815a9f8b17541e68f9a9f87168c2d085d49f830cec6294659853e19627dfc21704f13ed624085511c491d9614c8e0087d30f7c1f48764978f022c1924a8b890215147124a7989ea234a528ca5114f129960d58f06894f129c25485d494af0b5c2a88bc6846f2a2c52b823714c93e162dc85289b1f2eb46becb99066a288a40cc3c108191dc62d78f848e9b1dc43a682a510311dc614b877091d305dc47446219b1e1f02097c12f0846041c7da84ca8a7f14fc09386211af93ef609e810918cd3eee1958b7c9f7317cc64f4fb7825e3eb27dac5bb0719033e15780cf011606927d9c5450aa209d27d8c08d068d3ebe240854505cd3dd67ba8a429f5b15141c642cd867e0b327d5c025057d10f628c8214800709f400181e283c3008403a809b0c06182c628868503c210f415f4fa9873a049c310895093f339fc03346b189ea3ad2344c0cd1ed10bf64fc86b10d120bf27d3c5f3075637ba55cc0610e170174385413d8aa204f253cca7915713e961e08ec29f470b447b34f859f0a34b27d0c337167d1abe357870a9f3f12cc1e383229f3b023425b81ec9f373cb41b94d639ac6038a7ccc4c90d66339a7cbc147053e05a239fc7510e7d3e5622883729b2f108c6cb4e519b2a08aa1c4c38905cd31760d3817a8da307e47288c5c877f177c33886730dca1b441df855c8c5b04943164f93832a0a3a7c8c54b04d609b410d82789f1f0cec2d74f8d83ae15727c5ce290acd252e0e581c9089a252a6e4c4070b5909566e48254885b0e842164f839f06291a7c3c24504f13cde24981dc9b5336a40a14cc581ee3cda55eccc515793e0e5ef833718453dd65ed8337183d359e255832299c7359c0d246f1943e1bc45ba4a99868a3c841a5435b8352107c47484cb0b76170454c835b19c605b45a2813511d2338c0d48d531e0e37ec201817704ee137c770cefd0f79338e0d484cb0b762a641ad85c1083e338c0748f8699c70e3c024814919c52d161c681a501fe37d253cc1af14a22d1411a8a78997b118465e4e3788b63b82693c337158d0d6e47484031bf6354c26f835b15323e2c7ba806301d22e040d484cb0b763c1c13c82771a4e067406589ef04da09144594d2783523c1c13b84cb0b7209e473c81a9083e132c2e085bd1bf608240a481a504ba080c6938e37088e06e457b4f75883e06a47ba88e9099617042018f8b06b63e0c7c680cd1e0e211c0318a991f1e30f40a481a501d2097477e4f8f9eea23a42018f831c9e06a426585bd1bf6039c70f4f8d9c6e113418e4f8391d2100c0d48f071f06211a7c5c30106b53e2660a8bf9066228fa7c1c0e917fd211e420839d108d338e07381a486b703a44748403153206a426585bd1eea0d6c7278f8319c60c7a7c1cdfb019a0d746b98e1f840608221adcdfb11d2100c6a984df0352132c2de8f0706b62ffc7318f88953306a426585bd11d2100c6fd8f751e0e354c0038009001602a4032802b1f06032c26f8a991c3e376418f8bff1f130e6437c87aa953306a426585bb15320e3c7c3c19502f12a660d484cb0b7a23a42018f751f0e16bc54c896d0406113469e81ee9f0f0c8c727845104060dcc7c2cc6718793e0e6fd82089c3f0b84172835b089a0c8a652c8ed13de320264dc2af0bea13dc2ea4935855a04b464d854704d122ce0a4817890f321e465288b290f3174c2e082af126a21e47358e1e926b00dc0eb89349f0300740af809e9eff12842644f7d8ebe21241f588449ef7366470a4f7980ea17e27a7c00d1e9d3dde07a83658a2e0d921c5c545071513fe15784ff0ba93dd61fc88e882a7055c0a94f4580523d127b9c1ab08693dae1ab8f6b18a53dc60ac8585051d3dbe0c681789edb13f416d835c8e0316f42dd87009ed7065c1aa83da9d0f3c1c2a28e869b0305646c045818afa16042294f6989ea314a7b3c0cd06b93d262328f489ecb107420c884e9ec70df41e088f908a20db27b0c1f913dd3d7e010830f0d160afa7aec50f0ba939de1238e76862b107420c807b094a0c527adc4df1eb317bc6f74f5789ea3d562f885129ea717c42a28564801f003c08c4f51805a012417f806a9e9f00240334f4d87820df41b6430f883a10641874f4b80920c027a1c419082e3d0a7a4c2c119be0d8620c841b0a2e0d827a3c697023110ee024843a9e8b020c0094f418832106c28b8f4119c93d0e2cb83ee9e83337c1b04f3f80fa020c629430d883a106424f830c8593107420d82c8861f01dc1874f3d805a01aa79dc5f508653ce60bb8e429e6f14741094f358b32117c2614f33855a151c2ea4f31874a0272727c08d1c9d3cbe0298a9894bf15142b34a5194a2090411b8a5e953312141714a5194a208e454c4f2d8a46147c2ea471b80ba1c6a62ac51901ee315434d83629e57044c08a8d2899d30a3c08585850afe0db2487c0c519d12436487890d0349206e2f4881a9c67)))) (q (q (ReplayFast.packedGroup 6 0x89e2ea82269273145c59a493589660c921e8c3d119cd24ce14481ee925b12847cc40f7981a2d3c58d8bab01ee2fe2491c3d3064924862c083d8859703d40b0801d0596184c088491d82a60c6c0474235846e090411a8b5c922f299c11a8b308eab0fac1f087549227055464746f981160c8a178c2f10df124363088e9a91ff04b408546778cee331a17ec06105f901a67b3806891fb345c256834691eb0b5c180446988d236d2478cd290405013e0fc8f9c8097013c02581a491c7145c1b148dd88ca3502467c23912b5231e33c8cdd1fa123060b581a4883f00ac20f48b181ae3192456c089034912fe3da87ab097e1ee2452c24118890f5e0d28149083d026604c83d6914302646d5489d8132400a23ec09908f9226e04c8f5c819f026406744a78132129a44cc0991f89225e04c8f9a912b02647e1488b8132338a443c0991b61221604c8b4490ef026472844ff813213fa42ac09912691dce04c87728e87026444e46fb81323a8a379c0991e5918ce04c8f1e8c57026479946118132233a2b6c0990ad9181604c8e488bab02646ca45cd813237722e3c099192d041e04c81068b7f02646d7458d813236b22c1c0991b35147e04c8c86893302646804425813224ca211c0991995108604c8582883f02646314375813231621a7c0990df50a6e04c85d4834b02640d2423b813205ac6314193889e147c6bb826c822f12b40f58f9d1ad1026608b858d0c66255449680991a12154c11d894f1cde39ec4b38193114108ee4b38d090aa624b404c85171d961c1414d8027118106f601480e90347262c05a419b9a96007c30241938c223b2a094cd190f11045e4aa88550b7e17342b240998252064c4638923047618ac47f88a501fa08b408b89590e86026444a4193832618ac47a81291162090444d80fd045a045c4ac80990e86222a0c9c1290c5608b408b8959047a08fc456889701fa02643a18886825318ac09481931cf623fa0c9c1290c5623fc0d1812903260a6c00e819b12be25ac4788885127203d403a849906e9066e11686fe832708b437f85c70336068c148812912be064c44a8885006206f40eb88dc834704a44af829b0346077c116834f112a107c37f8884883f126400e807712d603d449c83759ab21b82094c29b047e04a444581a3845a3382094c421084604a40d18cb9053608fc48e80f50a2e257c22c8375045a007420f88e300ea109435d862f0cf617fc24c88771b42244c3738920884b045c4ac8421084a128425289210de6245a20fc29b047e244c14d823f1d06245c03b801d12be1164116893f083e1bfc43b441f893219ec21084230252068c65c829b047e247407a85f8834718ac47a823f1131067e00881ee832717342df85670846068c0cf841f0326066c34683b3121918ae11688fd046208bc08b89590536228404c862b110d23f647e8239124523f6116889b022e256404c862b11150b2e343869505950af6012811119ba0af242dc7870f120f843c7484f8a323392390c535088633420bdc2391e49045e2df85c707ba16a40bd8e8502f6107c21081171cc21d9a308c5150a2e146468188fc8b570024008811c867303142768fe882f710840bd8339077b1f6c1f087d28673107c3ea417b87ba064c0cd817b1cde0ce40be80911bf2171c2df85ab09760cfc26b8ec9084210944a3894f077a213c42d86110e413b2619c819b07ba064c0be85c70b7e16ac19f817b1cde107c2108947129e0ef442c433986721ef2733c397108124de42483e1108522de764875e9127114422584dc86730ce44a3832912590ce67338338893300ec01e8498911f001c45b4339884210946558893126e0ce4447489386660cd444943f787ee355a7aec5111eb9401e26784d508a51696210850b0bd615e42d285d5200b134426c8df2a00700a46d5500193de23b27f8c51908be166425085350db23144325800286c703d41b14ce588ca0ccc2cb8e8919c9361e2b8822a873b0e746c34e23827a0b9a621cf7f1886388a468c3fd014e0c6c1a243d780a223420acc1590b0a0f5c68d828e99a70f9c6694e799cf2085c6208ff08d73053462e46778d7219dc6a64f1d81aa004a74fc9ef0b5e3cba6a1c5790b4d250603f8e9e837b090c4a081bc8deb0294077447d88fa3c72379c33b1cc91b2e09385e91a85181e37a85970c0e182c36786cb0a6a110c3794fff86620cdc5754ffd83aa307a318c0f30a3218c27fdc50b1b4d3fe67a982769fdf3fbc1a34ff7827a09da2b5c545075a15aa673c19919cd10a62ee84289f8303347e04f5f865a3d7a1c4c48107113fd600f8692924f11944934e3788d238da64dc41f19353a1e1d58e869fe715044284167853e059a163c39b058d13e627c8f668cbb106c32e4ff18b8609b27f7c34b07fa0c927f6c0cd18a53fae21b818d04d93fa66b0864703ed3f9e0108e149fcb04f41d940e1817e03826d3c5ed1b4d3f8e1fa83249fc306741014fdf89f6080a275c49309d535ee7e785690a8e09c26aec37d1ae5119e147828b096a119a275c4eb1ab91b0667c86c112a120fe0fc8208907305dc0418d7a8eaf20fc3ab83e510713f762e585bd0ac93f6e2a184869fb3303c28e8b569faf288c5d6816114d53f567ea82a185460a843b54fd5900a0a943a04d5d8bce3572177c2ef13720bcc5ce42ef85de0bb44e14fd39ae2) (q (ReplayFast.packedGroup 6 0x2b961748553040a25c44d3c9ef060525c61168991188e090c4b8499982ae26644df8bbb060e075c1588ae482af17c410289a704de1bfc83e8157134e09bc102850f1b1e27bc6bb891520fd363e37f8ae296734144829886c82af269c13786ff0be2081483e8e7f16720eb44d3826f0faa0bfc48a806500c61bfc2a382ad01ce03a407689990be20814287889b094e363c26a8da7200635dc12e8157034a419c1a250038a8e41547ed801120c616046d289c90fca34626c7c2ad00ae41b45718d77088e35046c74b39a102269e4cc8057200526662f88205072641ec4cc85470ac90ac610281bf13de245417782b093330c1c2a98271133227bc17787ae933308b44c88c4704863b344d38b3903ae266283dc39320f642062a38fcea0ff36547ed81bf056141f62898eeb15c541ee1c985f1040a38147ee85131cd62b8a4aac19512aa222c12742b18eea1eb4487864705613d1e73f8ef48f7f14e43df47cd8ef6243c3e6478780563d1a324c649121d126601b849887c71e243c3872707c604a26cdc5ed122a366c3814ff38bda3f3c7f985130a8634ba81acdfd206a265283cc47d1f9941de27a8fc10e05400e8018794a0eb144c38188daa0e7012453c82e520e321b42895001a00204f2837c3931bf61a32836d0470f7d3ea63df8fa90f8941ae4dc81d715c1088e10f822304e1356652181d912f52dbe0d580ee95bb2b740ea8b6e977f05f40bf802b02912ac64b6844f07fa161c0a685cd011e27240158d589383054c1ea431b956227040ec8bbe82af113c7ce906b02ae0c6c0d28cdb04c60a2a835cc4112460692834cd9d0765419e22781570796004c0a88cdaa0cb06540478c40a0c706540ab852504d941860458b5ca0bf0524445505d842e0a2a82dc941049d416614381050455415e26984cd0a2226ea733cb4f116e399a0abc15702aa161a82ac2ad1882004c0d2810504d9414e2888e531ace414448a857908f9414607380ed1ca6359c48a8e251a1e0e040d283d31135413e6c3824ea0671bc4346903285b70b6c48a5003824a3bba6bfc6a11afd32fe6b88191197e400a733c8451cce1642826c37502312d7628f8b5ca097313442248b7908a0fa61f488b69d4f0e4c1828ea6815702ac3a550499a3a0eca77bc2d707652b4656881a48a9b15342434abd957a28325c1cef71705411e0938eee8673070419c504590921d7c6ef88449d57103454c4971934e2ce40eb8ae114b22b5c4b88ae896732e745e18b3912e229c24d3c9c71372261c4b889a68eaf17b43aaced50a2518ce38186328ba71d5c3aa8eab0eb917062e085d30a25410e3588f3e95272a4c13b4e298b7638a2820c26b04da090c13c4fbf84d63efc136473597322c345d78a6b17661cd45994e1b84ba09da4a4c9491c351cd62508734a07f0c941e4834aa07b022c0a98324a07725ac1c28261026d40e64b59037988209da16fc2e5206e0b7a77cc4610b2e3be281bce9b206b0cf43444823904620861cb8820a06716443fd50318aa20eca817c089002540b61428dac966b026459a81a4a057154409a902a995332a44e4502b84d6090c09e5029973e271417c8bc083a30b7c170844703a1409e09a8551042e09b2812c5ed0b4d408e2ea824ea043133426980bb1f89407e4308844a03b206c411501b86960fd474050199ca209b225cc4b908a52a7e2ef855c928300bc4a0484d85560a6c210c421153d1a6e426869b1c1d405e6f98564a02b299c5bf8a1f16fa0b2c5c14cdf94ce2dfc5c48b7518de337c4715013894e136a808c0a3194d403e2538586a01b04d40d2500b8df602e2804c4d909a239426d8c00d1b61400e04c82e69fd311f417285491a5d1bce379837098a70c646294fcd81320b927e2ce5105353f0e13785669f37399c4224f9986060c1c1d68eb49ecf17ac3154ce3836a06dc0038ce29ebb09bc12e85f703560692799c4f7055e17c46f9829a9d4f0e4c7534f2d8932073a792c29b093239440e74f1f84be0a6a567c4a9153f15fc22942379b2e15342294235846e08d454f8ace9d930ee452f83b08e0f1c1c3918ddf0e493a8e0188b4886d30da41d94e8589ee0abc2698b449d07161c14d43678b020d9a73dc3c11d0139be08383709cc337647404819882620641a34e518a9e152c2294e49870234b26eec4b3053536d622488569b63004409b4daf99b20a6a6d6c5610ac60a6a6d5c449193136862858e7c9b3711f46974d9597322ebc1768ba29a6734cc0884d5989c623824ddcdf30acd0bbe17789bb1729352e6298f2f11993506253889509c134761818383060d34266308bfe9893321c233c5c3189107a6040846703d101fe03f80b09333266452c813b15c91cd628c873492b728045108a29142a256c68e8fd09a07151c2b34d0188d63a32671c447039d332e2418fcc99732d1426d4c97837e00dc2ea8265094e114a5f8c07f17e12d3e5a78b98990f17ac2d34c6382a2069262cc1cf029231040d24bf98b8616e42b34ba782ea05bc0d24ba58ada06042044907920e09e25aec137034926ee5d282f9137524fe49f8bb2969f2eb41948ba6968b37cc2114b3587060b82598c6fb01692c6e0a481a4931703f4009496b81d603940d2410b832e067408549678b0224d24afc4e30721256604581a492ab040409b494f8d4e0e9a4a3c87d1ef2180a49fc24114d5) (ReplayFast.packedGroup 6 0x64c1b9455b93de29e47c88a8b0a250c2e01b83e902ae09dc10c855102620814185855b0a1615b440d876c8ab7156c2e046259a8a1fa22e0c2770dea09e22adc42d00ae03b40748da90b8216440b1873b0e7a1cac24b859b0ab50c2e01b83e902ae09dc10c8551055a18942f6850b1ff60dac14d85791e16206c3f387c10fc61f2c3d9849706162ff2312c03707d2055c13b821904f204c4102842d0c4a1bd61dc86f48f4b0a643d246f591da40044f782431da518960d3805701d217042c883dd02fe04346d445c18b821fa21f4c21907d206ac31243e9806e086437a82770aa20ab409887e10bda142c7fd856d05361db4408857907460fa42c847e1806e086437a87e1060600dc37a8277026a1544098820513de25423f0c205026209dc13c87e1026a0ab407680e700c601940d281530faa1f942c847e18726400410b876d0e670e8c40846f584ee04d41568279034e0b7c06388f701ca028c65382d906050b7e0d380e700c6019458d4219806e0b7c10c8ebe8c231ccc15287e0843300dc13b82df0eaa1fb4181803704ee0ab409882791bfa06ac06386110bea1d5410289ef14b2039456b83f5068202ac37a8e2912d63efc136821902b52b5e74d86b120e20b9a52cc2770e9632fc24089519f7e267a308c5f51bf637f434482d5132a40d43818949078e2b9c1e4903b1135031e4a8874b1ae203bc0bc8611018e25c608981150025254605180a902de40e24a4c5f50d1213d44ca87031e7e359a3f6d06f00ae1a823aac5f51bfa0ab428585132042153c44a46a1885a0ae4338861d0282049c3e8448f80ca018c0748057035641bc74c88b3021a36a4216c5e30bba1fb216fc03720de206c0e8d06f040a1f9c3bc87dd03a2178c29c82b90ce219b435086e5034225447c682c5121e24543e541d18fce1f742f181271b0900de52c8971085a074401b848f05be2522247c0370a8a074452c89710be204c4102805701da03a47a983ab0ef2123c2e087e90eaa143c44d84d30ada225405d876d177e1cde0238fda8b830a942ee82990e6e36a42e087a4806f07442168037156323343d749499bf627443d9403783a2245452c842d0be204c410280e919d625241d88dfd006e3c24289902509622ac41fa88db068d2ac67528bff14f615c46ed8410806f0814098842d14b207444a483b11bfa158407480ed0be2143c7358ab1006e13546ce8787133e21347ed8e051dba3f52558c50f1bfa04c4202856d133d00de6758dd11cd61a5c44180370f0e10442b8873f04de413a01bc88312362a2c0bc8da50b7e09bc779803695170664673814d201d25266fd82f10f6517060868d3c83a3074452c8f5305bf0eac3ea41d1840a27bc52c8971085a17c42e08a8b1562158416f81d113390b7e28782c50be2252481a82de929304c43ee89490fd215b41b5876c85bf1a246fe899510e60fdc48d886d05bd2ac66fd8ea90f652a2e2f8842d0b82143c1628a5912e204c41028ceb1516398c3448fcf15621de43ee848f12922ce46d387e8956338942268e630d1237f483b907307ee0c8a549c2870e8529664b8881a934f069c05680ee8c671ee4152872a8b831704784863292e30e4c6fd87d5085a0e4c6fd8f5312470e844cc442d885a248a4a4c2a30bba1e2415c826f0ce235fc3cc49239cfe1f52216c42d103522be1378d7a8f630f743f28159133d123e156803703821e62216c3931ea63d1a19cc7770f923bcc48742b58bd210b2098c13116d10ac656e8aa282af0e4c6fd88308263055c13c822d04ee04c419c82b11322311c81582431d9a41bc3d889710a72049c2f182b3056a3bbc338906b091e075c32b8ae914b22b5c28c844082630ce418182050672055c4f78991040a27bc13b8279205622bc49181310e960b9c2238c98924709e4121820513de09dc8158a931be238a4173800719f522be13b820513de13d416982d5115e1d2c09680311e7e004a457c68904ee0ab413c8a931f22170c7148d9b200e12ac23584e0906b3efc2c3464780ea066a19cc157040a22bc48a827704f20ce43238ae31cd6090c79e8e291991191e0df8d950f6e1dd43d685e3121e191c159433982ae09e44578205067239ac2468c4704862ec4784844912921cd639a8ba286730194031815704ee0ab407380ed040a0ce46fe85f515c63bac6bb825f1c360a6c289844d034a1684833433986720194031815704ee0ab445780e701da08145718d771c36113c0d2815307662b946f44339915e245407380ed02ae08146fd8923106a39ac37f848d005a090c6ca8e29088e0ce46bb8cc919d6415241ac9a711da20d45d549a79c0a2b8a491c301115f039c07480ed02ae08144f78049134e0bfc79e827704f233ac34b88af14f23ed45dd8dfd0bea0a6c63a851309521684731896d166a3744436813d12460f2c558821702b531d634490771f3d2eee17f83b8934f055c4d3827895cb041c1b949a7840a27bc02b815704ee269c7358243205638a4136906f02463bba4d3c1571bf608144f78d3b155d0ce63ba87910f660ce43d649998f660e5c3d841578aa608140ab89990ac2269c158899112e233846ba81b5036e31d4138874b1ae23c24005844b1d7a09b24b8cecd12e1269e0ab85f1040a2b945dd87030a26363c4d389908e4f1e3c6ef87269b1f06d40038f989777055c5728d751b45))) (q (ReplayFast.packedGroup 6 0x1e243c285db0f1d07060e082348f6b1edc24987b4905707147ed46cb895e0c721e8c82b0d9620ba185c3d106152a2e417882b072e26ea53cc4af064529661fa8e5e895f12bc6ee4a57881a0d2a528cf950649236e49a88db0c5529062c88800896712bc2598dac86df0f041b74a0f87ea0dba197ca2d065e2f3a4f0c233047a2a72420cbdb10822ff2401c8011c66200a4ddc83310561fd4151904689fb398c71284fd1fd91eb63d68e8c933318ac79649518b963fb47d743f19b720fc24a4ca5515923b2c55b49239bee17cc2b485650c5609c2120c2411c25245642884de92233ffc507490f8bd626ea47ec5eb0b5123261568fc4918f2eb4520815f1501212e6ec862490830cb452148399ee2393a410c321063e11446c347cf975a29045ec8a81183a1f3c5a84819917a37a2403caed14220cb457a47fb8a1622521cec73907391fe675287f19f3e0a6a3f6c3c506e51fae2a38dce87d30ecc6398fa51bd10bae17583e88fcb00b47a58066874712d41d181ee8f9b29943e647e3829a0d423f0cd2b190d1f7e3ea8e330fad1e4e3e18793171e1f022b2c5c30b7215923eec7c50cee1f023e7c15f0e551f3640c834a873b1fac1ce87de8f670d1c73d834a8f63389c46745b18b620d2a39bc0670e6e114a3d6c5eb202d1d263a482990ed51e962c887228f3f112c26d46d3973629bc59b8bbd0da62ee23b7c495092e1dba3cecb991446078458647979e7a0edc2a88cc88f23085c14785c31f7d0e762f1839c8f03002c68546a184ee394403686490e8e3b74350868c8efb02342d747338e66167a3bdc8450d9621023a3cd230e8d1de63fc86cb0ff51dd63c483970f091d560ce8f91200d1d1e7a7802b00ce360c7c38cc88e7b08cc7f8473b899a3a1217ec3a105f91cb601b8da08e57009446340c38066030a10fc57f043d0fde2f783f68e4f0cf441c47038a4a41621c4c051071112660df84988dfb00dc10346f582a233a22efc5df19dd1a8652b88ec8d3f16bc4f7468990361f02335c17502de2272324c2771e9e00b46899037208110b619c842d0ecd18f611a82048c4b0c9c68445dd995a3052070c4531a2e23f45ff870d01c21eea2e0cfbb170d16c67f183468ad740fc1a3455b999241522a4cbfb14820cb45ec45398a4e347c37e44ed98ee130a082c105034912e63a3859e843f087c146448f8be2159a216c3ed10c5109e40387f1053219ba202c7a510c50fa61cd884a87470a14127437b89e212e21bcc3391a310dae1b589790656260a1b5c337065a27821a8c08903e10ce62138de11ef90c2e083889685d70e8441042db89a617b469780bb1b2d08de11b829a854f0a84102421997c61df2102c7270f11043e3e087810f8e043c39641f78e561ee46ef87b283bb00cc73b41d190361eca0e0c8c905d629420d0c08b063d055e05180a9002504fe6a787d48263046476e412b872623b406240c782664042062c99912460e6c3ee4037818a00dc0638dfd1bf617d409f815707ee101420083b502561ebc03089b3026203a4675831f1c821bc453c83810e5a15b43cf4157827e031c6fd8393018a00dc0988205085a055c15c86710cda18740d081c10c6601846d48141024e184471a899f054e0ce20e0c5f5035637ec6fe8689122a1c0c83b84ab09c221b442e846b1a1e228c4404157827e10b40638dfb072606ac0628037026208146ce8ebf02ae0ae4338866d0c3a06840e080611b5205040868123136603a40738ca90b9a1bc453d41c18eea1ee43d682a30532243c3bf879d03820a9c3c841578bea246c6ce86890e0625246758d66827f031c6fd83ab026200dc10c8393018a04fc3d7861100c2049c0a0861b0c3a1a7c33882b90b62177462b837b0f9e0b1448a413f818e37ec1d580370432031409f87af00c226cc7318e40827f17d448d8d9d122a41cc4a4412b8bda04c427a82db0e0634bc26985750a9221346cb8ded1022125c48840c7818a031c0ab80370ec1031e2f8803714be031401b83b10ad103160628e7f1bf60ea41c985f5040a031c1fb812b0fb2178c3bb87c9057219b40d0890f038204fc3aa8796827f178c15c81270a720de43e9412b880217d41fb8dfb122a0bfc4a440c7818e031473f8dfb07520e4c01b8131040a1fb421686a10c22049c15c86710cda187437281a1027e043471a812b0fb21f243bb85391f1a243a095c5f5040a13d44ca8e1904a1031e0628e7f1bf60ea41028e991b3a23ac247842d12920ae433a866b0f921ddc18182c51d260d42062c0c7006e04ac40d82050fce1de40e885e31b660ae43e5866d09da03140d081f7037e07046408798825708141c9868d194a36cc09587e70ef21e643e581c10c9233c2095cd4d0cda06841d1877b0f3607043e640c7806e04c4063812b03ba086682b8c4883bb18942b581938f621642095c0370ad617c4102819306d6340c0ee87790fba1e643e581c10c9204aa0eecd4d0cda068419c4193806e17c468180370ad608140c987790fba1fa43cc85dd038231e415c4193806e15ac1028d4d0ce2195c3e887951de604aa063c0370ad63bd201bc03704ee04c410282190aa204d41f4830b0eaa10b406387af00c20ae4338866d0c7a06844cf8fbf037e27bc0ee8915092e1f32063c27704f21d542fa81ab1bfa04d42a882ad040a246c06380e70d2e06942ad8de91d86) (q (ReplayFast.packedGroup 6 0xc9c3a083ad0ac615843d18271023617442c484d90bb632c45fa82930a2a0a5455a8ee51c6e220429745db9056108a2e8c2710bb60d143c188cb04b2095c21c80cf0ba11e8e137839d0c4a3a5c00983450dda1fec206474181c20c0239fc38b11da22f4293824f04e11c7e3fd84128c4b09bc1ce90610025176e19d840d02a6023c0d2801318820e74138457390920a8c3fb4455840e359410641e7895e114c16986ca826300dc10440e18262038417f8e59041a079c138804901d203b4032845505be04b4299c11d1165115617f80e10aca3f740f382711ece04c472c820900ca03b407380e91246012402b841f08aa097412b81a51196054c42d88610f111156299820315ca0b5c16985b7011a189446583470ef10e5e465877883cf0bfc07081311cb2079c10643878e3e1c8c1cb87a483cf03841378c3d05fe3f740988e5901d2039c07680651cfe082410182ff04de15942368049190e0e7400981e7011a02246f9834717fe2d740d282d7070e114c294824511663df480f439d86ea0404127413181c204c41388547073a39fc03280ed01ce00dc25d82ff00923f742b2885104123c4c299825d04ae20fc2ed82df051a232c22a453395ca080c04685b70b5e388a22ac7ef100a20043a0873f0ae60fac337413181c209bc1ce806505fe0ba4098429988fe3b92098cfdd187a039c01b8209040612b43d6804901ce03b461e8fdd006e082410184ad10160c9c2b2822d01d2036c2a984550896136441a824f06ea004c038808d03ca02244a8888b110a0e1c3ed87a3053204c4440847f174214cc705893891031b7c34182bb1dc920d60808d069017159401b84df122a17ac2d4854512a23ebc42e895511011b0638e880b108a3e6c0928bc8873b038417f820d115e3d4c17f820d0a1e3fcc61e82c500ae2b8c1ce8fb90a7f1f6c1f8c2a50e610e7677a87950a7e1f4218cc46d049e086c68b4131955e282c5558ab3155200841f8412f825e28c40b18a02825f05940af8a7481c30c64070827705fe01241748209041a03a407380ed00ca0d6c6f785bb026220d41a3812f03f2023482a412f841a03a41a38327009209dc10480e701da0d6c6f785b90b7a17bc2eb81f301b60b1402b820304ba095c067828d002604bc1ce879d1022184424986c0906b012413b80e10412083407380ed00ca0c6417f835b1bde16ec2de813101d20b1402b883520aa080c04685b717fe04f47d44835809209dc070820d01ce019418c82ff06b63dcc6f785ef04f23d740a98410826337bc2f785bd0b763dcc13c82770f1e3f0478983f51d2a04bc09a8c6706e604c47c847dd8436093a21cc2590202096c0d28013094e418c14d437b8bee129a18cc0e104ee0bfc0248209041a03a407380ed00ca0dec21c8319068e1f74101808d19da310456b47dd8b961ccc82a8135019d0c66104827904ee20d478987dd06ea0914009813d1d2a0c642d74835a012142c3fd8dc11de2080a3eec209041a09e413b87dd0406172c73e873320aa112c7de813518ce1bb41b947dd8b6e093a3bed04d049d1a862fb901286f70384104820d00ca03b407380e904f209dc02482c500ae1a8421c837b06ea0914009813d0e66080c0468bff1f510dee21c86a101c20824106806501da039c074827705fe0124162805711661f7428582030b6e04f41bd47719c9e16ba399cf031d691a860708209041a019407680e704f209dc17f804909be142c21c82031caa111c2db824f027a0dd474a877d002516de12c8101205e069221cc27701c2083407380ed04f2019412e8edd05be4132070c27904ee0bfc02480371e9e1e040338d21005203842db8f3b087217d41fa818f0ee116de0708049006e019c0148d2104f209dc17f820709ee369c2db83471c523c2448386a1042e3e4c7df46a1806e081c27b8ced0406065c0c7817915ee1ccc57145b781c200dc10384f70092348413c82ff0a2213542679023200e121413c86a115ed038659a80e086732f7c5e78b130b6e29ca070c037040e13dc19c85130bda0384024806700521f7219cc2ff04ee09e401b8f4f00923484033802901c20ce4288820709ee015c76e824f04b6085c25388710ef61a3445a8bd6867300dc10384f703e623d416881350aa20b6c2098e5311360e8c76e8a811f7e0ce43b68ae281c3012401b8067005234847a782ff02fe20d4070804900ce00a4162805706f73ea434685dc81c300dc10384f70a26175c13c827711ea0b4409a8c671dba3e4423688c51e1200dc070837a906b012401b8067005234840bf827904ee0bfc41a89070d1a2bda483c037009234844834835806e081c27b8511204623d409a8c670aa20b6c44d84a707863b7441a47dd88261bbc3ee4a39866a28e2540cac315022fec58e85b718391dc659c850f09aa133c19d86fd112e23243b883a304052ce683a8346966b00dc59a8e291e12326c1034b3585fe10e40c7818b009200dc6908f4f04f209dc2878037040e2cd42e1825f04b60a3c59bc87104052cd62878c9b07463b741014b1b9ee2103257ac1951edd2bb62d78d2c95d321c46c84ae7904640720d1c02903452b962a390548327064c3ea4add9bb608aa3b8c77113dd2b5e6318012953b009469f41058026040608081048f6f319c17f8de88f1f00dc3fd84de8f0b00a40b581711141176e12e83d6846b) (ReplayFast.packedGroup 6 0x9dc08c81590aa21d1c3c08f4f09ca143c44d820707460f0c014830911e10f0e0ac853304ee1544272889b0f6e04643c0851101c223b4287889711320f0c1c98dc70a52152619786888a67056408c87f304191426409874882b304640ac82068687142460a419380520c240d18dcb1a52080c73c866b19da0d0a0acc4e502b23c247148c9b03250566272815904ee04643c08f4f0a1e081c29980290612372c69482031cf23542299c119040e038408c815909ca14a47a782e9032615242998dd91ca62af413b822d1dba311477145499a1a0f8c6db453381c20c0427283930232056429485110a1e09dc02b8edd049e096c10b848720420f5a197c54914720cba294c5110a1e09dc7a784d5099e1bf472888c90e8e0e8c76e8203090e1d5220fcbf50405064e0ac80e107660c020acc0e102b20ebc1804159823203840c984e50be20564103845509ee1cec7ed8d23049d056627285f102b209bc08c8f4f01c2081c22a81a310da376472983011a0a0e4c3448abd10820754403419384de04643c081930fc234ac27284cd09a63ccc103419381c204641378159048a139468d841f0be23d3c18086c10726081c22a81a31bb2394c0bf8193169d107e3c08f4f1c9a104c204866b02f2063c632841f18c2208220fce4b1b0215f4115433989ae08320acc339083e09bc08c87811e9e038427285f1040e11546ec84f709aa133c43b85d502b21cdc0148a988a1328fc53f8c171276303219cc41f048a0c9c2a9822d02323d3c07082e90602346c2b18561041a081c22a81f30676226c1d18339157e2b2428b8948867311fc19c441f883e04647a780e1049e34842728d0d0f0a0b54180834b15320d142b0889b09aa0564676820719aa160220fc119083d139608c820c883f093c68683e3805605cc0b688a0873b30b45448acd16b61ec435641a198c2068438f81a51b620c820d0c15303410e2e1d688ec85bf40dc0d2429380c600dc47683a90aa204d43db813d0bee0694658830a82ab3cdc249863f0dd22a7a08cc06500c603b4073811902aa09e413885470b6e0b7c0d28c41011a0554138806501da039c031811904f2151c2db82df034a04b4074853305250b7e0ca826d03f232446bb429380c6046407380ed00ca055413885b7083e232c13c8e7f052603a402b81a5026a0d1c5ff877882ab0464149806500c603b407380e9006e036c0708057045a0e740098071011202340d2815511ee0e2c13b81350412079416f835b0806354c1c9884b07af1f1c530906c85bf0ecc3468f8905bd0e2e032806301da0464073839d002602240d280e104de25541d68300869321843ea415581da039c08c806500c6038401b815507ad0b7e60a8ac1033628fa0aac39d002602240d2826f12aa0eb41c5820903ca387476b411980ca018c07680e701d204644598375023a03a414980e700c6019408c814901da22cc1ba8013011e0b7c47b8037041209140aa827704c204d412e836f04061714294846d17e9055603180650232052407480ed1166039c1ba8013011e03842d48300823300dc149820901c2046413c82710a8e05542f585a70b8a11b42ed4155823209e41388e7f01ce03b420f803701d20a4c104806500c60d241c983ad07c6004c2848155019e09642724155882641940478bff0dda055425c8e668a130d2c48e840c8693046413c8e7f01ce03b420f8271006e03a4149820900ca018c070805711da0f8c00983490a123bd47c482a720d914260678259119617421f1ce7f083e0404083812d119623fc40a81510e521dd41f1434984e209e4009891d081a0d240678fdd0a1117463ba863c8233174413b806501ce03b41ce80370526082423681191dba093c101821b17e9174607380ed073a0a4c032826f0ba21f8476b45d19cfe039c07680e90526019403180570ba20eb42d48bff068e1dea2e8c26f1cfe039c076839d01c203a4149806500c6174408c824f0c4a151439f8d870d451896137839d0026015c5ae862502aa3bd46f38f8909723bba38fc44d1a0a3f7a2e8c39d00260464127891d1d8610341c5862506910a4e149806500c603b407380e9006e038445988f705be05241ba80130ba208240fe81e50e3e09dc130878f0ff623442018e8d0bee36ba38fc37506020eb46d2826f11151746032806301da039c074829311660dd400988f702920b7c070808f06760c046d285a904ee09843c745a9875a1892284c25d04050a4e032806301da039c01b80e1052620fc25682091bb207f41eb8e7f06023f6c1d685611b5a32e42848c6109be22542bd857910e200440448b5d1cce09bc14a450981ce03b41eb8561072603a43d184d904e2046c2db84e5919608121ebc27704f216dc3be429380ca018c07680e701c20a4c13b8279073a004c1eb81350f6e206437684399d86093a1ebc06501ce03b41498279073a09dc01b81191dba10e41eb803709bd10e6032806301ce03b41498279073a004c13b8119049e09640d2808b042e3b7411684bb01d20ba419385a90e820ecc1a2842f08721394284829985322ab2284c0370e9a204424985088b5300dc1ebc50b1c3d0a4e73f806500c603b4073803701c204c414984df0bd60c042b0871f094e16a426e85c5088e080c682825d04ae09bc1eb852f91961e0a149c13101c239fc2a9806500c603b407380e905d2))))) (q (q (q (ReplayFast.packedGroup 6 0x386087827904ee03840368037041203b4073869719d60564285815b025608d41028551026a23b41c681a5044616bc1e787dd06e508167ac8057040a0f4211ac06d01da1a5c67585bf0f0e05b42d642058a163ed427e8d731b823c6a095c0e100da09e42858277006e08240738ceb02563b741278203042e21c2095c27904ee01b401b820901ce33ac095415b87720ed42f783f71aa6154409a829b034a15ec0ad4159821e09e4116827704a603840368037041203b407380e901b61a5c0ac80491f6a13ec035802b040a08d409a838d034a088c18585af0bee0f3c1ad8f7308220dcc761833b064e3e4441f8e690f5e1f641ce849714922b2c3238b24846b0124035802b09f601b401b820901ce13f46b9820319da085c127420581c20564024806b005613ec087827704f201b401b820901ce0ed41c18205044616bc7b68edd0632080a111c4fb1f6a01b401b820901ce33ac4b68f2f089a3efc7884205809201ac01584fb1f6a01b401b820901ce33ac76e8fbf166d05660708235021e09e413b80e100da03b40738ceb076a15440ac802b048a3a442ad415981c201b4074803704123764102810f044609dc1da855101ce03b409a81a502b20a6442587bc85330384036803701ce043c13c8209044609dc1da846d1dba397420f415986960d1c1e48158844701b401b827701da039c074869709be16a411183b5046b0bc43d74223826a37a40d28373078a0f3c1a2420581c2043c13b8057077223b41e8412b805609147488787206e39e4574412986960d1c1e38934821f03840368037041233ac11182710a8e043c53285f30756355c094846d0256100476a8f670bb63e7c27e412b821e038403685f31aae29941d5822304e21a5c6d280370412039c09584fb1c4a35cc27e862b04060f1c66d82850a5d04ae070806d021e299409485f31aae0e4c1d5822304e2151c01b820901d233ac02b8dd902561fe45ff8234825717cc52c812a8253043c070806d0be629941d58223006e082467585731bb204a420083f71ca61ebc3e487d11d262fba094c06d0be629941c983ab006e137c6b584e51faa3652087c0e10d2e088c6d2827100da00dc10480e919d6015c14c810f025213ec7b385750aee15ec11481ef19ae11b45a241299bb204a2095c8db068d04a62f585a71a8617142ba857b11b6225c114834717fe37a41cb410f8532038434b82231b4a09c40368037041203b407380e919d6043c27d81290256070678286ef0f7904ae1a5834719da12dc0958d6d081a05344e4412b9cc615ac8064129858a00dc1018caf11961dfc3c582fd0f11043e6d280571bb204a442581c11e0a05fc095810e83830d2c1a387b31d0237a41fe83b1038104a66ec812b02523c140bf86ef021d04a60948fdf1fde0814153819282530d2c1ee834704ba095c0d288cb0ad60f2409484b314a20d0a14cc22304e2151c07086971b4a01b401b820901da039c0748ceb05320f5c25c84fb1ece225410185790af609747e381a489f73c0c46944b98bd6151c42883b1026a37a40d285390616080413643d790e207f42bd8f668533038403680370b52137c789869704463694138820901da039c14c804905ca25b409a85011ada06941b98fad072614cc46588028533038403680370b52137c34b82231b4a09c410480e919d6376414c8eab07ae16dc43843d78ae208a4465812b04090a6613886971b4a01b4074817f11b237a41d88528844709bc070806d01da039c34b82990ba229942f983ab1aae2d7425c80e100da03b4073826f0d2e29941d58b5d08da0e4c01b820901d233ac02b87e10e0636b427d8f0317ea16c4190822317fe0f5a163c7930f550a66137822d01c201b401b820919d6189478984df0ba234141938e5f067629942f983ab0ae6100c0368037041216bc02b82990f5e18443e482c70f291896137806d01da039c34b8ceb0a16189412785bf1d221e1c101814d10e118962f58d2b10ee109414d82030a8a0a0c5ae45d181c201b401b855f0fbd16de26f82091bb23aac2c2857103fa36b417881f78abe07da2d4c4510f3d0e8641482a50ea50706532834b07ba015c3e6840d18ce0f2418b8a8b034a398c1d0825903810e8640083a1148115f62c8882e8ae701246ab83ab09fa0b9419d8f9f08f914ce2b18a931b5914a60368a6500ae0f4617883d089cb015c4dd44b9849e05b43c342999b2a0a62257c4f7099e401c72881c5090d109e0f2801318821bd21e1d01b068d0e2e3a684930e9d05661a3834b178e10bc2574119a07a2b42070c11902b209e407084e50be2115211ac57320d9068e7fe8afa81c303840ac827904e20e2c2a381191e9e13946bd850f11360e4c1d781a3040e37644158e5309aa259a0d1c27904e208d428785f10a8e00a418481a300ce3f6c80385d5199108d6479827904e2151c44d856f0a1e17c43c08057040e20ac39d83c3110608d4465822918da2e940bf82a11ccd0f0e25d84d5068a401c42683dd0baa232c2c8842686f308f47634193927e2ab20acc1190f023d3c07081590a6609dc6e387b70786083410384f70326081c6ec8f4f06f20c9c5ff88c50ddd0de613b88ed040e37641c987811e9e0de452883c106961a221bcc27711da11542f685510e8e0e4c09a83470a523b740bf8fbf09720de4422452987ba164442243c38a66) (q (ReplayFast.packedGroup 6 0x8cc5434179832e063c0bc40fd8b56047462080fd04d90bee754859f05ea0bec4e6459f97b60bdc4f4422f8b4e08bc119859f151a075c55040d181a23c72324cc2117be0be44f6464786ba03446b3463f8b7632822d3c991045e169a31ecfd108ca375a2bbc5771d71097615681ff04ba1842312c3ab04f118460b9816d034918364ee85cc8bef023c27143cb879606922f9c2451fed178661e8cb311910a1e0d28287020d177e620826c877f0efc494422f845e08f44d781d916c517761d783ab05c1176e1468c9505150f861f0882c8ba309dc633868c8b9f2f94526832d180917060a783d48b6f091473845b19fca09da216c42d1ef9169e4cb8ad303ae2a522cfc9970466263a15bc8050ffe3f5415b457793c23aea2b9c5c30b96173c11b456b89561be2205cdd9187a0c621bcc3271ace102c197419383260de4564823f14a9156e729832e898b30f418044b389661312179c9df13ea2f341798bea8a730224499419f896a0a140cf88768a67002c0088e8b03710f6e2c083da8a5f34a409845298942127c5854501878e104227ecc8d098d021604288ac8143002c05044fb8df636fa276c6af0f5513963598c7c8973206c3f4447b88f62e4c2cd8b8c879f0a141e744b398ee0afa258cd491da111b67598e52884f021c0d2441f8bc21832207c48710990f6601b8454869b092c1a6825087af118427682c0851f23b4147434f8b822dd2111c3d70446083453283d7060e39a41a743d7860e00dc55c89b7136226d417a87ae87a3017438643cf896a161a1e4c1ab1b110f0e253855105cd0e761a080b6872f17d46b2438f838604c2111c22317010d3e4da8b8b16ee0be43da4343954e11fc5bc43258f76331c36a85de863b394413543198a02035c101430b83f204c217ec1f91295003e003800e85d704c410680cb04050b7e22d8461172103ee00d8025130903e60ac8e5b037603ec07c896b1b7d0a9e0d380ee854704041154299810202e2149c6810ab2253a147ca53071d08d634f8d2c844715a469d4209970a26cc0ec8aa4840f08f45b4420581ca0d3a0e0c4770d7506860fe84b082b721ac7f6412d987a294c354412b819634d208cc5f10419041e080822881c304ac41140cf97062dd2034c05701c200b4735848d0dfe04c42248243055e041c0348277019e01b46758f3d1d1e03a40768049199240ac28f8dd90b7615ac26582a2819f01a413b8253020e04c407086ff04861234224802d188e39ac08c80e901ce03b403188b3019e3d646f78f730b7204b40d081c117fe2fcc0ad41c18b7a00dc157885d19da3d7410141a181c200b409886ff048604640318107019e37bc2dc812d0b7a3d640768c4701d222cc073803700d209dc1298e6b035e0d1c6768203037e0a640adc2a7175504b6102828c819f0384016811901da311c07480631166039c01b806904ee04c437f848d089639ac067815b0b5a38ec54d82df055e102c0a98579034a04b409a825d06e237ac101415b81d20702067c0e1005a04640768c4701d2018c459810701ce00dc034827702620abc37f8243091a1124735834706960f740ad8e3b15360fec16f8ced0406097406783250a1a1a347738baa82b70d2c0d082930819046608387e501c101a608380e10dfe090c6238e6b04de3f7408c806902b62994036415b9cfe1f9208cc0e9023101a6735802d0aca321c6928fdd02620abc246844902b601b46758f3d01ce03b402480450406147c17880690d52212c2b58ae682b715947ee813102b6039c0768063040622cc0d08413040a07bc11a8ced01120f62102c28f03ca323a0d0c34706962c6c676415b9fba04667aa820c820f038437f8243005a311c7a8815b04ee068408c8107040a3a3c81583b4840b03a40988dd907261234224802d1cd6018c1d4820707ee0c74102420781da03a445980e702620abc02b8207133e08240a981a50246088a103cf71084e104414685b91aad041e0d080ed01ce056c13b80e11ea204c415786ff048612342258e6b0f2e081c2d683b3026a1edc0d281070fd90b7e75782c7907e3702103c0ed040d04660d080e901b603847a881311bb207cc37f8243091a11247358327068e0d2c08c83c307ea10bc73985b1178e33ac14582e9133e1e7208cc0e11cd60684074834701da039c0ad82771ea204c46ec82af0dfe090c2468449005a1e5c03181188343056c0708e6b041a38a4324415b81c23d440988dd9055e1234224802d0dfe39ac2b1856104de1154074815b03420ebc6ab8ceb0ff208165ff87bc8343115407481311aca376402b81a119d60c845ff82c6834303b407380e9055e015c03183ad03422ffc3bd415b81c2158c735845501d23d440988dd9091a11240ad83af19d616c20adc56301c23d4409882af091a112473584551bb203b40ad8ceb1e7a15ac28f415b81c239ac1a583dd068e00b42b1845501da039c0988f511bb21bfc1378393055e090c2468449188e018c1d688b3207a2d7400881291b5a321c14781fd02b60812153cbaf14d62ecc35b8b3285471a342ee877a8533015c0ed863f0ce624a43a6429382a6247416f423591660ba47838235081e1bbc45b87ce846b3c1c52b422380ae3bba104c4110dde41b2103c0e705260eca102c7351761056e2c8859e81c303840acc2af026304c4103412b85d20baa087c2a310c5) (ReplayFast.packedGroup 6 0x2fa21b3c45708b22fb210fcc5f043d0c6e22f84c918ee31ba18bcded19fa18ca16bc91715490a5614a883c85a7308458f8c1f16a61cf45d742c59ae6080c18c88368577119474442ad88ba116422b8ad4843f087c2294285850a03ba14ac497092620ea142c0cb0261096622f8606845f060412d8f70844f120417342258b221e6210dc44d038a37c40f78fe083cf075c57941d3975a307460d8b510e7a2c720bcc9fb066627da08ac9d713960cc44bb410f816e05d459840fd88b60aea00ac225044d003e034800f01fa00547048307060615846ba820d09a6226c2bd886f052a264207ec069002a043c00783070ac20ebc1d6839306063824106850f113604c408d82711aea04540bc81d3132203f41178295005e0a147e541d3995e15da08ac11b04ba2672087c015001e0c1c2b18561075e0eb41c983031c1235d410681311136143c08a827103ce26440e981791faa0a54465810f02fe08840c0828507be24dc05788f083cf32bc46581798ffa1c543ba8800822b0f740c98a40802b003c0348303060e0eb41d782e9002a04540bc826f0da905e6007806908d633046a48cfb11fa05fc004857901760de41698a9902f104560078069060e0ba418183ad075e09bc61e8015133a11ac6608d4902fe0b141c98069022a3f24383401584de154c00a80690da9005661e8069045a090c67d801507ba0e1c34f870d0a321c1402e89cc801f083413c800f00d20c1a007c0690606143c0ac800f09ae134c26685ed04ee39444648749112a15d42bc886f03ce086c05b8d531ded086e1978179048a0f9a0bcc17f0ebe3f2438e4173937a057c4bd400f80d2003a08ac7450ec61d9c6c58d4c801f09e41838393022a003c6db881b0fa9003e08a8277060e0c0c25d8173188e09140dd800f1b7e05e42fa83a90d62086c26784d51ca223241f3856f090a16041f2421b8bea10dc0c7839310da0b9c7b48d671ee2142418d8d7d07a241b20bcc1bb060e0c0c1d9855105ae05e426a8259200d05e61838303072611b4197904482e7045413b82ad060e0c0c0b984cf09aa39440bc83170bea0ea421b83e70316063c10d82171a36401c780847d0dfa161c1018ced07a90c5e13b83b30b620b5c10d900682f309dc0b984d5099e394408a8303060e12ec65789ef090a3b748038cfb1a9200241a28259076634b464d831702f109661688367153105ce08a8277060e0c0c0b982590bea10dc0c5818d031e1e441e1850913210f0e23583c309c212ac7b44259885a0ecc81581d282e70ab412f8edd08d61384254889a822b0f741838393060612ec08a817320d2100c16b82d1200e30fc20f842882e709dc08a84d5099e394419d8341055a0c1c181825902e6091410d8217006a3c041ed83b30bea0fd47414173822a096419d8307060605cc1d482351339096613b811509aa133c72882ad060e0c0c25d8cfb0486001c2a781730bea0fd414d81798ade0f920b9c27709aa133c72885b1076610342428367200d045613b8307060621b412c8179022a3b744ce411584ee0ab4089811502e617cc69883e282e709dc156817302da02641d982e711d604c412e873e82f311ac6a48cc109c205e42558f690a220f0a12cc86d04ee0ab4183830309e20f8412d8259082610441d484310262226c65a83ca87c321b4156824f08260ea420881bb001e1ac41738f7110e204c42d7831904be0f82278c883055a0c1c1818cfb08d6002c27884e1095612a420984110bea0ea41e186f31ed51c960508e5a87b70ea416b82d906fa0f6a20fc05d083d1c8e431880d1bca219220fc7d90f92107c3ea454f91ca0df435843c3855a21b467d846b000e0f0c27044ff8a9e13fa38cc9c10b0d1c3656c89ab03ae2d4a214c7190e4610a439242078e1a081c3c64775824e2f221edc3db08190f9e13b8feb0b61042e101810b11e10b2e5dc8bb5144a2ea41658a6e87bf0f7c1f3885e8e930ab43a4423b921a223a0ccc199047502ce71580b28ee300dc73a475584de1faa3a9c5bb1fd11d3e1748d4a8e9b113483347498bda40823a3c5471f8508ee0c5823a8b4b0fec2d24631847218c2274c3331df1139e27384e90d75169e6b485791b8621c21f8c5a7089633fa1f2c7db0e621f4c1f883e50cdd1d061f587d48bef1214181417d832a06742fb4149829205f208fc0a1023d05960b288c68e1f100c0bf43e387c63474308446d837611b204ac0950e1d067e0cf829a8e7f1dc418c42739b2609ca39bc0091ba1109e2b584271acd10ae3cd842b0fcd19de33b87888a1b14341d945738b7615ca39ac301060e0124690470d9d8a2e02103cb89040e2a92381caa3188a2d9237cc8a516e908be11789908deb0ebc7dc46ed996a34b410146e98296023a36acc3d133903562d789ef01a905960b28fd68b4f39b40a785a68d8338f42278e3e8d6f057c52142ab85562b3c6d64225855608921edc15307b51ace00980d118a51abe0c784ca89d7209441384eb103902ce0598f448d5317bc6ab46a394e62a0c17c898882cb058c0b28a048d3f2bf461081d713d908c61188a6b176608e45994673822a417a0f8c5cd03e10d460be8cf306a119ae46587f487c310bc3f8435995da0c0a1abc3e11065073681b901904ed03561ac835701aa07322d3ccff1cda113c490459f86fa34b2118c23114c608fc5ab42318462))) (q (ReplayFast.packedGroup 6 0x26e061809a8083030c020809b9cd63bfa020c0e91dfa030c07480ed01ce036c1748b8715be2dec4848a1f170a2c1c22b8477008201d425081290136251c30185fb0d76324c28a835f06ee39bc5bf412980422dd2091c5c505d5030e01b883f018603a403180ed1962381c07380650252048c09b814306960d1c0a98c730d1a052469683e90601054e080826312b2004a0a4c35d05fe2e020a1c0e9026e048c0618063196206fc02b80371dfa0c943e187c50c423e8c3df8154826f048c09480c300c60194174803701da04c40e280e903e639ac6588e0701ce036c09b84df064e076c0a1814918b20cec374414385423f540a1891320b9050e1c58342826f036c0a18bbf019e076c09b8bf309a21364229880f0e51050e1ee88950aa240241338265034a092c61a81530ad640ca091c0ed1c0e039c03281231cd6050c6a981ae8287048c73584bb1c0e03a407680e700c6019401b84df02862efc0d7d04d1dbe37fc3c1414387ba0fd4201904d1dbe37fc15b4123835e03a409881f3018603b4031803701b60ba477e81db02462efc1a581c90e61048e0618e0701d203b4073806300ca00dc29f88b30286100c0868611108e1f0c09185b483b7287458281e116c907263e387c30f8a0a9478c41af81d210047704137922633d2094c0e900c603b46588e0701ce01940e481cf0816120c2628137075206bc77e812908021ef2094c1cf1c0e076c21784250e9a06946d881290f79076e1a587bc835f00dc2078f12826f018c0e78483089e03a40e480e70e3e102c69280c301da32c47038065006e04dc7898869112a0d1481e8cf5035e0d340ed4137898a0e4c07480630392102c06181bf00ae3bf4192834b07ba08941ef810d085614ec0aa813687bf03b407480630392102c073871f01863bf419281cf089e13147038065068e40f40d2840d07660ddc66f41db986a10b20d7c1cf089e0a8a0a1c3a906b5030e70380e901da039c03180650186113c22581cf10aa132c24683e0818703b470381bf01ce015c2658575035e15a41c983ad1cde076c320861f018609340868142818704c403284cb1a4a151c5fc8e9d00c61d540748037107e39ac0768cb113f2119c20980e70186160c2f9808b07be40522bac4cb00ca3b7c2658037107e381c07480ed01ce018c03288b306ea2fe412583e115b9132e23387828827381c209446781da381c0738065045a1bfc4438dfe882717ac233899887bf0f7c7d8841287c3092c1288edf04c60f845df41cb8b8616ec24c81ca84b716ec12d801488230944125802f02ee205a1f1c5f51cd20f8c26984cd202d0f8e73483e310da17d4265818f193e10441e08f6905e21eba1f1c86d1d0e1ebc1f182fa85e315d417846478c8e399233bc24319c119be121825719c508160af8730823f08b44658205023d193e0f9813080a300240288dd085ef0bdc17c8c2a85cb08dc172460794f2004444b45f3834e019403188b28bcb09e46e28276812f09f404b45d380da3ac22e7c8310ec116467978eb08afb0e0483c45799b323f9a063c0c7187515de70a8d991efd025604a87bc86af3ab41ab882e8ae700b4786439596ce2dac5b6839516c915962b285728aeb25b417d4567806e01b22a0c51901e634ca1cdc5670a2615042a19006824f049c1cd8bf68ae70ea416887010d5e0d722b2c2d10b7a172c1d48aba8a9b383463382751f6e0472192c0370f8a1f0c19287c083c712840f14545990208aa264c895068913062a2895e881f225435442fd88be1934327864b0d8a111436c84c1091214c2155c06d04450a2611c896880a30abc25d846b095a250c6ba8d4919f639ac1218009001621c413d8f710a9a00dc27b800f099217c413790171be60aac79982fd0ada103c2b782891a6e138402881a50aca1c3c1f24565889e0e4c005822d035a3c8c1ee88d907620ddc2be86490f4a017c386869b13c501461c18050899339ac67d800910e215341578037001e13dc00384c90ada15ec3a98ab08993250c6ba8d4919f60024438854d095a07e42b2851108d639ac1578037001e13dc00384e1099215cc144823705ca2ac22b9c4f7048611ac4b185c3159e103c13b8df1204e06344708f8f086d159657a814d0f2209da264c4ad08d633ec00488710a9a07e42888e6b1aea090c01b800f09ee3dc425d854f0ade132417d85d30ac318cc33787b88a9f232413b454d841a35d467d800910e2090c2358e8d19fa065c0ca818b0af6395473587a703f218fc47e904104ed13c61be854c899309dc81583b6894b09dc816822a8397097c0e543db87b61b5a1b3c36717da2f4c53b8b43162e129413e8630892316ec7c242978e721db42f2829687b72fcc39c881109220f6a24bc8510aca40146434429872634ec2148ef482b71374255815a89030864766447d834e3f4a09bc0370fad0146028813688db004410e887088bb2bd42e6442d8cee1e32214c54510a1107e1d98eb7077110361bf8e6e879f17541e7829a87cf057c51a43e39c4a0bc21f0cdf50c210f7e206891d08250b9623e82e486d73b6c55b411586d604520cdcb87143e066c55243db8b9e28ec3b2432381160c8c67343d58af6321a1e9c76f0eb6124c3ac43cb89420c6a1e1c05300250ebe2358e5486470f4c19142978e5e0a5c3d0438784023c7a1bcc57307210d9e1b38beb08be) (q (ReplayFast.packedGroup 6 0x29f428c859908be24942fe86c683fb166422f84a11efe1b0c001cc510c96000a0f8c27d1259078628c8a628007146400141db83b607840f6c0830062092464c80b50172112461c8c5c83d736ac32941e58062390a0f0c24303b607240418f9f051a07740188249150e06fc2cc8a5b04fa326405c87a908920ffc65141dd8492090c53141db89760cf42d68249150e06fc2cc87da839312dc41c8856837f092453541bb8a6a34e437041b1931a26b44fd872b13ad06be21e82150a3a30920cdc0a302d631044b540d188c61a7431d81b0810f021c068832083330ffc7614197847e03cc28c864482fb152c760409b8b92026a0a1c041060d04ce0cb8198825705642e341178b96096a076c041134d00ae01b802a819300bc05880ab82e2056446040a988c212ca052c4d5095d026e2928286811b056427d4089806e00ac62f84f309b500ae256802b011206ac04d812b011a1e9c7b9409b80820224015808d080229947468f131bde3dcc1ad85bb0b7a0fd47e08e5705e20e643198baa811b02240158f5a811300ac044806901510226256812b013600ac044846b09b20c1c17d89a70c6620fc4c84089895a026c0158e8d0e5a032424b80890b42168c2a740899d1a026c31f80ed011237e404d8e8d0c7e03b404685a70056125c06480a501121794055872d1fda014411684bb037610e42e88297059503b60158e8d0136125c06480ab10e20b1c13b405180a233ea064c02b044502ae055802b04e2088a055c09b0192136480480ab0262385c25681fd03f20c7413682790bd63d9c2bd887100221d0a064c09b005612b4680830705f634dc4d38633026207e44c8409b813601a4015809b015315a402085ce81373954235883f133900ae0648131072600ac04d84bb03fa07e46768fed052e21c40048cfb01522642064c1310136354405483c8813702a404d813103f207f406582af0af603b40648401075e3b4413b82790bca085c127894116dd032609882af03fa07e404d80a90af60324076c4ad1b5a3b44235890e819304c404d80a9019235c42f281f91d610326098809b0af602a40fc81fd055e352406480ed12d60a0c258827704f209b4804905a81db02a409881f920920edc258813504ed03266d684b0815339ac098806903f23bfa04dc13103f20abc0158d01013601040348ceb01da1a5c43882b11faa094412582830b7d026e680813103f22672031cd511de100ae25681a70056385c04d8dd30fc607b436e8d3513920694004800d19ee373467985ab0f1e085c1c28062813700ac70b8d530152026c2d081fd112a3d9c81840a98192026e065802b1c2e354c0d384ad1bc602b46a88081015215ec35c85cd09c623f404d83b6819300ac2038e5508d6224c0658e17019235440548ba717e233f44ed846d0822142c25240c98056354c2d180c901960a9a064c04100d23b22015c0c9034e12b426f85a91e2602b46f180ad0196069c20187a7067601042d78ceb0d2e0ee41d8896d10e22364260802b08b903260d384ad1ba603241a884df095a34dc3d340c98192045c26f8dd1080637540a1411787f2045a064c0410e6e12b41d8817d034e0034064813303e105f6020806a8177136405d823682cb1cc43a087da82b705fc29f41558bc617a441e41538bea144c6a084368293059439841439d0202041a2413798e6325c640404d9ae60c6402682c482531c94670824902b205ac0b88129113a088a094c13119c2044c0b8816b02b204a42df8ce1049205640b58171005e044c094801300963ac2094cce102e205640b58f2b034a05dc123808101061d440948c991a92112422585ad0b0e10342e04129810233840b8815902d63cac0d28247049204a41018c99088e294c6398267041a123c64d83b2825302046708f2b0402041a091c1770b59041e106813109ee080a082c47b16e62db42cb8b708203058c073c0250222337416140c3806e21a402083af0dda0c0a04dc0e501d6171c020830312820262045c4650a69021601b815a80eb097c13b404180d20102032c3e714ed018e339904c8083026c0748a1f0082018c03282e916ea03b407380e900ea0214038801300ee022c1ba8efd0186093437f40c3954a0b5c23f408b9c722412042cefd01b6021203acefd01b601d4042c08b16e901d603a8b06808303a407680e700c6019406d82e9010a010408280c300e2004c080888900ea237a061cefd16ea287c045c2df1b790106020808505fe030c03180650252022c047c5af0261022e07380ed02b20404009807101d23bf406d808b05ce0654223844f011e12340918107045a066a094c06500c6039c07681590202004c02080e905fe030c64082d1011605f40ac80ed01ce048c151844b091a3bfa045c1a51226022c640822704d5022e1518e1d089e14841c682e6810b022c02080c301d203b4073806300ca05640808013010a244c047812383ca04c2042c0e701da040400980e9006e04a4256808503d616bc0fe8389028622541a28869112604da045ce6b0082030c07680e700c6019408288a30202004c045803702460a4409441439e2616a409bc54505cd04a601b82eb0e663204151844b0e59010607480ed01ce018c0328041020a1bc402080c300c6019404d8b8701ce03b40828b7d093e3bfc0ee8b6917122dd453385990635041671c808d0209) (ReplayFast.packedGroup 6 0xb465e800500d2192419380c313da1cc40568ab88187005c7d586850c1601a452389ed0002036c55c406584fa01ec0f14005864e01a40168017048608b40ae8cbb00ca0014061817316ae19245e18c3301e63eac0b1867b0cfe30bc628864b0d8a0cf460488ab165a3264224844b10ae0c5c13d8f7102a20dcc0d74173818608b41218017005a01a40328005012232ec1938b5318de1a0436786850c3219ec3258519119e0a240338e0b01162f044e185d90276165c04e8c711f2d030e1168243002e00b40348065064e030c4de89ed135627ac2cc8c6f0a320aea061c22d0486005c016806900ca001465d8327018600fe00b88b90d021b3c33d864b0d0a0be40488025005a090c116817312322ec459980f305121464705813904f6051c6728c9902d21124313862310ae195c3008b0d007e11020b9c01711721a0436786850c3219ec325802d048608b40338b5503ba2c0c18581d715b1030e0328327117219fc362867b18a208b41218017005a01a40028cbb1766308c0b18c1d067a30044558b210616075c57e4005864e0d1c0618173004a22e433d86850c96182c10f8a2316662ecc0798289000a09ec676887d1619087e34086cf0d0a186433d864b02be291c0338a1881871adc5d7406597be090c59f801701862e640b1802d0486092410b821f17ce2fa40328af1067a3a7c5e5847506160d9a10fc0c31732085c00b8163005a32ec1938599043e2f945198aef067a2f440f8830b1629087e5cc8599002e14640168cbb064e08b410f843f05fa0a2466886c70d9e18d210fc0c31732166400b8519042e055400b8b9902c600b465d8327043e0cf45ec421f9906127c625830b15d5086e03489cc842f00b45ee801702c600b465d83270b32085c5f28a33067a2f440f88b150102326422481ef04f624c210bc5990a32058c193847702aa2f6419e8bcf093e320a061c0c3002d024e59d815f143501662388e02800b024c02c800480bf064411685970a821d7450b89a900be0962108c17b0a82146400c853513ae272c4ea86cf0e7a127c4d0844508ee0c2c4cd416182c2058c0c88a211452289c4278a1483c330f4098810708163a820c8c01d032107762cc873d07962cfa0dfc9bf13e616644f84191803200944bb417d8c5a1bac04e416788be11945cf4155945a030e0af8b988177166422f872080cf119407985191c5d01460208066805b00b400b82431cd6014405d8017005a35247358172817726ac4e689ed137a268c13e8679199a0a22016c1551a9200b402b824908f900b605d800f1a92014401b802d08d633ec003824304221dc402b815905d6332c3c7803709be11ac26e8159094e17bc2558307065e0e4c5f9904a817702ec6a48cfb000e090c2358051005a089c0618057041a137425584a910d2137c73a815905d6332c3c7829b0846391c1ed40c3805a35242358051017633ec0038ab910d2137c73a815905d6332c3c7842303b902ee01b8ab8805b00b401b8154805b352467d800700a2015c235824302aa1cb4016819105d604c466583c902860c0c61e848504de030c2cf82e70176114c268837a817711442d484910175030e02b81430792143203ac2bb1fa100b623581550e5a090c6a48051042233ec0048007002e006402b8249045a00b417581311bda0f2403a85af081637647e084ab04a609bc10d813b09b6114c4ad886f02fa107c369407582620f2439682eb199606441168f2f00ea094c1378ea712b61a8444a83b90da501d639682eb04ee030c0e78f210b4a3c4a016c46b02aa090c6a480510422015c14281ab1d9a0bec39c876d072638ca00bc249150601a41248989005a01d46a48249150e090c00b89ff0a32154c543822d14060be47184017805a01d40288d4908d609bc00b8cfb000e030c0aac00f1571030e0ac80370e5a0bac0e78ccb10d213247894017802e01d4235802d00d209bc2a98249150e090c67d80510262030c351840b001208b47298f21067615c47918ded14ba25bc53440c382b212ac034800f006e1cb465c85f705d501d61248074811311640f0408597e225ac087402d849200b403ac1bf150900b6016846b1a9201440ac8075001e00dc39682eb026209dc042825f07921fec350408580ea003c124802d1a9211f4183830308d61cb4121803700a206fc11682eb026209dc0e283c904a602141a284ab09b6114c437841f02f90216098839308d6022401b8a8711260214061859f052e0ddc5368c5514b901d61248051048600b4351807514d61d44531887b14b501d61248243005a11ac6a480510d4606fc03a815502cd08462798f13043d059e19c863314d505561938a87045a00dc044872d04ee0bac0988ded04a607fc52e898714d229c45b785191172116c1e98155052a19ec0dd864b07d6059c108407582b2085c1138225006e1cb43c7807505d508962768973140227fc4fe827d0449089e279886d043d089602e8716842f2a1c11681dd09da280c4b98a0113fe2824503845b0a3207862cd81ba83bb00dc39684dd09563fb419784ea805b09240df802d19f62a120edcdb5193106fe1248a8703ba08b40df859903c2076c10ac45f0a6a34e437341db83b60924502420399da3e747b88e608403393c7b88cec83c30924543824303c107761248a7283b70924539822d04922a1c0df81db03ba)))) (q (q (ReplayFast.packedGroup 6 0x5fc02f409f82ba019c4c0409d93b227dc0bc84610201022e03489ed012600ec116851908be166404586d90a69022e0498005007601a40168017045a192c34a828904f6076c0458977127602744e7408b8b32146404582150db61b1449289791c9e00fc1dd8f7712f9024e016806913d5016601d8069005a005c174805913f6271404989a504fa0a24328868311ba275a049c02d00d201644e282e9000a005c1218249036205740af8067130501660348093138e117c01d887505d2005c11689b911ba19ec34286810cfa1864367805881270ba401d8069002e08b404f851908be166405d8093003a25da04ec03f022a01dc4e54093845a005c174809f007614642cc80bb000a01a4049815d02c602744e940bb804a01d204ec0671342065c0f289ca8127027c174803b002e1cac039c59908be00ec0028069005a005c121822d0e7a26840e4821080cf00c414c401d803a057c2a0403f8782393a01dc24316ae01a40168017045a00ec5aa8b3f007e2ccc22f8b510666024a01dc243167e005c1218069007e00b4116803b00ce2d5201fc03f16a5019e5ab8517004a01d42cc8b32807700ec121800500d200b45aa8b53007e207c7d0832b169a28640f58b4a807f0be44d5403b84862d5c00b802d197a0094002822d05d2237433d86850d021a5430c86cf007603d45478365191631aa01dc243005a00ec5aa401186de00447b1403b802e090c5ab82e900d20c1c1818b3311ba19fc36286810d9e08b42cc808b0a2a05441958b4d1e9a2d2a002c02d002e08b4193800505d200ec0398cbd007e019c049cfab0d021b3c33f86c50175019e121822d002e01a400282e9007601cc0168cbd007e2ccc1938fab0d021b3c34286190cf6192c33e80671232016628c808b0b16382c2ec864b119e14ec092872b0512051c03380791386388404981410502186c02c829c80f31cac3258289028e233c28c80f3004a04ec049828109421aec01c817d08e2333a01cc03900f217e2049c53b024a03cc01286630cca198432b86e503121b34220809d018211c4282849b03ea13ba01fc22d0486005c016806900e600ec00282e901262cec3958025064e32f47d5867b123e2714079864b051204e434086cf0a32022c70585d901aa058401f8bc081ab051c7008d790cb21bdc7bc80390311024e193800505d200b40398cbd002e3eac34086cf0d0a186433d86950c9600ec0348243045a019c5b089ad01aa058c0498b5f03ae0cf456d8307060608d41bb837d11c62d6206ac32705d23eac34086cf0d0a186433d864b00ce17ec01282bd027631ac0788b5b16b203545af80dd02063b2c2a98191141e0eca0c8c37706fa38445a341038a2a14ac46c8371075a1da206ec1bb0a2a23641b983fb0ed5035617482bd01e2166c04480d507e501ce01d8069005a005c121822d00e6037465d8b9f13ae2d0c2cd81630032150206ec03b00e6165c22f801700d208b45cc816301ba150400c89cc81bb090c59f40d5877614541b9407397322f6401d80dd08b201cc048800500d200b400b8243049208b419e83070606040c4eb8b43003203cc28c80d517c20644578821708ee04441b381dd0c25064611a8c3d06ee094c62a410380761664039833d01ba0c9c00b8243045a040c0c88b3f0b3211640f88b1283232c440fe8b3c82073264224885704f62cfc5e7849f0a320bf414440dd80e6024401d832700d200b400b8243045a2e7465d8be517d22d0419e859917a207c458a830b15de085c108407380e62e6400b815f1459030e333828880e72e64516802d00e62f72056c64b051101ce0398bda80ef127c03b8cd11b323e02039c02d19760c9c00b8069032200ec2cc8577127621e40028243068e0c1c181834b00e6273c4d087b307820df41aa83530ee6148c1b6836f086236b41b4403b97be2ecc116801704862d5c079803b064e00141748a4702be0af201dc03b005a32ec00b824316ae03cc193822d17be04045d9403b805a32ec04f800505d20c9c01d867b196e2f7a01dc64b000a01a418183070062005c04f801904862d5c079822d007617e40388c21015a27bc61e83c304a6084c1078cc50a2a09ec29980c3176e09f459140ad815a00140348303060e00b465d8243183a0cf406a8c0115fa3f6424f81c081ab0df464c815908960db41b883fd078a040c4b580a08077192c04f803b15fa00140348303002e090c5ab80f3045a30f41298213198a14540028069060627bc1838c0f01870df42cf8d6d06d902b6002806906060c1c0168cbb013e005c1218b5701e60ba4193822d18662fb45e28fab020219ec6188695067a02b401d8b0101aa167c6968c2706ee14741b140ad864e03cc5e2810118620cf46058fab0cf600642fc807b165e075c1858b00813f01a44f64005800a02b45ef4005815a2e6400b81e3003206bc0618459015a0014121822d0b32150459f4073868e006422c822d0b3224ac1938577167e2c4c28c821b0ca2193432586090cd21b1436c8001013e0aa4263853102720374039827f0bce14142aa8c6884370a2413d8cec83c702b410d41dd810211ba0d7c0ad02e700b45ee40c397b602b61218017015a00141938c6f0d0a186433c802d16aa030c00b80ad064e31bc33f86c50d021b3c0a8c22d0175030e00b80ad000a0c9c63786850c3219e41218b32815b) (q (ReplayFast.packedGroup 6 0x15f2088c159023d043e0ac8606818f0564063410382b20f3a080c159070d03d60ac810e81e7056421340f182b2067a075c1590c21039e0ac8ba681bb056436540db82b2266206ac1592045030e0ac8fcc8183056479640bb82b236b205cc1591689012e0ac804a815b05646a0409f82b208ea04ec15912d502660ac8098812f0564450409582b22272049c1591135022e0ac84a68113056444c408582b2225203dc159111501e60ac888680ef056437d407582b21812039c1590ba901c60ac858c80cf056428f406582b20dd2030c1590535016e0ac81a4803b1ebc00e805a80bf0564792405b8a2201b402d88cd09a6133402e401d82b21444287806d026207fc00e870b119a0bec3a7805f1ae612141c0833b05b6140414d401d826207fc288850f00da00743d7805f82b2233417d874f1ae612141c08383067612ac19182db053606941e381a90811007609881ff0a1e01b402f801d06761d3c3d7405f873a01b44bd405d90de178202dc51100da0bec4668d7300b636dc1dc8a5f1ec232bc61e87470ea2120202dc06d00b314fc766404782b205ac4b88171013100f62e184208077093c000824c80730104007402d800235d200ec0950e610066230857918f9005e0238e9100823482002c5f11ac9000e030871a800300ec00085190072005c02c8019000a08b400e802d08be166401e805d000615040ae80671625000e2cc845f0a3209f425080030d861b642618531091218c201ec05b002e00ec01c8001005a166422f803d1261016e01c8001005a166400e803b0a3200140348017045a02ec0bd873d02ba019c0c1403d803a00e401d827b04fa076c58a402d8002016401d802d002e05cc01e82890ca21a0c3708c1e807b007401d80010a3200e402c802d002e08b413d827d03b62cac17c805d053e1caa00ec02d003a08b400b803b00b200e40008cbb17ba00f40af80f3153a039c17c8f74807b146400c80f3149e28d417c8089153a0b0402e867b0b2635e4056401d807200042cc802d197600ec0348017045a00f400e85990a3228cc71680ba807b00e40008599005a32ec01d851900b2005c116803d00b60174509827d02aa030a02ec2f90175016e2cc801c807f0cc403b401186fa004201ec03d002e000401c85990076057c0bd8059000a090c100830b03ae244403b8aea807b00e4000802d197600ec00b8059000a092411685990a32006407985410a6a06ec09781390db21b6c446864b0d8a233c144827f007a28bc01f8a2b093e3cd435d850709ce11cc23b8e44807b1a5428c83651c1e0eec7278a2b093e3cd435d850709ce11dc32e4001805a308c0008059000a00b401e8f8307a100f6000803900b2005c01d80f3000a01a40168243045a3a8c65d8649016e05743a8803d153a2c6201ec27d00ba1c22000cbdf005a32ec00b803b01e601a4116800102ba192454e4001845a005c01d80f3007200b465d805f000201640028067007a07b46178b29180e0be402d403d8002019401e8031000a3264075844702b23a6c8058e4307060b9c7818fec800300e400b800102be291a000c017005a00ec02c803901b601a40388cbb148e036c19b80010c161a143248cb680e300645f58a3702be025c58c830b03cd01960388069007a0e4c01c8005005a0924032407180e206cc223806905e600b401b80050486056418184bf153616b40428bf113ba33f40ed82ea80e301a401e83930072001401682491932019603282f306063e0c23e83a107aa2fca032c2f3006e0c0c7c188271db2209202fc3330201016e64e864300c900f65ef801700b200b401e813b185900f602c82f7002e001401d8059007208b4230801901e62a74160815d02c6057c09d867b1852292c628803100ce2c9c0328e43180500e65d98017007608b402c8039005a059c01e8b990a32006407983370dce0854073867b0d02163c32586cf119e0a24705805b123201c202dc2f900b63cc47bc8866807b00b45d84039805a00f4513891f0076146400b8059003203cc0028069045a2e7c0b38bc1205206ec370872b1d96176433d815d0272155432580670512146c587814701aa00e41f68c69094611c4296403d80be057422f803b0a3201640028069002e08b403a82e900f228845ce8031007a356c0028073094228840188879002e016400c803b01e62e5c03d8ae1090a277405b80eb201501d601d801700b201a4116807500f32464766807080eb08b400b8069000a00ec02c805f02ba01d422f851914422e7403980311ab6128400b8059003200ec0798b9700f63a7c570407585de00f2039ca2100ce2c2201ec45f0a320064079891900e228845ce803d00ce1284584407188be146400c807511ba3b2c2c7858b0cf601e433e403d94422e54018803d08ea18bc2ff80710171017e02f81df00e62e6203dc07b18fd01ce01d801700b200b4121872b05f20b4a02fc03b002e016411680731232017a039c01700b2006401d80f3045a0444309864b051209ec51081db1611017e22f8519003203cc09d817b0cf21cac6a380e70b1e162c30986150c2e0be425e864b088a1b7c144853d1c161afc2ae84790dc6195432f825480b3016403489bc80b3024c01d806900b227b439e89a280b3024c0028059002e00ec0798069005a090c124822d011616b404e845f0b32027c0bd807313a6) (ReplayFast.packedGroup 6 0x9441068d7b14ce2e045c28aa504822e2206dcf7b18f9035608c862a81a3146411c8eca819b00dc094824d19c1032621b83b0800f001c006838f1b0502be27b85ed1e5213fc3a4401d815e0072059c3cd021d00762f882d5026222c424785690b86151c17f801c815f00dc0078f568117022c27040859be60212055c3331585023623282c280cf02046e5401180221af2024c10104ed01165fc80da803b030475840158be200dc287801d06820cfc26b84cf073613540078df30126011400a8acf0b02354401b806d0262041c2d7818f1d4236344668356802b011401b801d099e13546f980930a1e17c41cd800f202e0cfc00a8487026216bc0248cc305c217741c1813d035a023401d82708093121c6a480af014e177c13880470746042c278804c808b00dc28785f1003a0e6c007806d067e005474f88cd006e003c2f88d490a1e04c40ff8049200e27740338cc3008a04443c14067806e029c06480d50cd501260988415099e13546f9809319ae071c1388045807603e40538970803b00dc022800f003a06f47674045806e223c28785f10091005628785f1006e0114447801500932fe406d81bd1d61005601b80451176223c28785f100e6352400781bd00921b0400a8229022e08bc2b681310e7e21b417188cd1e2a2642024c50f0be201cc1378131045601242b685430e7501264368e3f1339011628785f100e612ec01b8341067e135c267839b09aa401c6f980930ade0114137813101e2335402480af014e004c10e81090e31012613780730142361c1f24045806e143c2f8839b001e01b426b8d49008a330c05086c11faa2642022c037099e13546f980930be2405c287839b001e01cc80384d7067e0d040578d9d014e09c412b848707620df416e89c10026088466d4043808a010c0554011925604844b2804912c2117c07e88910832019c45f802701a2253400882c30cf61a1c0a38945067a0542008c0d1129a0cac4a283c10ca61144688889f114a1ab417486390d06004408f832b128a194c228832711a9004619589450ca6113419383c1195613e406680111e4e254c0738901016621fa068c02706c2034411e891880cf048407e8891009225844b284190062019c0aa894d06c2054c189889f1e7225120aac87f0036117c08f8155058619ec343814703ca25120aac0310656055208fc15d02ee227c48c859902f623ec2938109033223647d2884906562512033c0fd112200c409089650092258422f8419023e227c0a9894d02b205740ba816f00ce24642cc817b11f604240098f4501022514473832b1885056601880b318de19ec343814702ab390c4a240b3864e0cac4a280e90165054e1b086950db222a448c411f81fa047c448412192ca01244b0845f01fa22444ab892b06663d0c3558681058611a4637801b117e227c43f811f81d204a207ec04912ca258407e89570b2e058449540fd92ca01244b081551256054c4a680fd12a6117c04884190836105c19b8c6f023e19ec34083c11f4a17ec32586cf10a63d9442c88fb06fa159411c88cf1c1624f4090882c82ab2594024896102a6253407e895308be107444f80ff1232166418889451f4a0dbc49588fb06fa0cdc11981fd0406239a07ec92b066e03f44ae4153925600840a941518782210a090c3a5030a16cc20d8151024233c4708865a82a70cdc7a04151883a106c167404992ca0544024892b08ca0ba44488f5f128a054c19d815f12ad054e010895d02aa054c4a9415585d200847a4894d08ca3d7c4a2895d004205540b2893d0b1200440b08956809324ac024896508ca05640a8889081fb106c20b855905ea0e9c35280fc809301244a241538836105c0a9411f91222514495846502b101260a88965112224ac4ae81650b1205844ab85a10b46246419d80210956055449e81630c6e1a047fa86e1117e21fc2358eed0092047a0b2c4ab02be255c19d84e108d622fc0108155127a058c31b8ff51231058e20d84170d321a9c1b0894d0022254c2ac82f5074d057e0af81618832105c49383351dd10566196830f0d1624ba0aac2ed1fa23214164415385ea0a4c7e8415182aa054c0ac896502a20584439841707ee1f520aac9451256054447383150d1e1aac34c86910c7625940a981610b120d844a6816312ae230c48c889f004a1a4c0aa41638832105c19483ee82c3106420b84df064e0cfc1a088e7128a255c18a868f0d560fbc0afc59b12310566106815382a605566a488be82a724ac0a888e712ca009c0a98155128a0c54348863b0d2624620aac03710e60cfc47580b682a700dc20b87110122061c2d980de82a310544ae88d71a92075445f414786560c3204dc5c3013609a20a2c26704c23ac2076c1f301d905067848c88827714bc02d41278dde03cc19740ef81320b82076c0370eee1f5c2f382b90ce219d430e86b501da1ebc24a8127056a1f443ea8fa71cd20efc3ec40ed806e1f5c2f382b90cea18a433886e50196010407681ab1cfe03bc3ec8091092633e43e8813b075205042f7843504ee0f7409a80e7013a1cc429f814502d103b601b87d70bce0ae433a86b501961f540a380ed0fb5051e3ea8429103503b666987bd01da14fc0b28d5e828301041d4822282770ea46f741399cd601a477f4097832a025a097c159033504960ac8152823f0564172411582b2))) (q (ReplayFast.packedGroup 6 0xfe6c6820c807303a40214035800a09e2016cd6f183d002e0058ab717b607644e6806916e9002e5ba800d0002311c5ee8ce1036a06dc5398bdf145a0024005844908962e64033803f127608145e78bd511b223e200ac223001b047c01a802d002a00342fa850f026201240ff84a9007206a46a9891b10da220c30685868073005407680b7006a00342fa802d0a1e045c00b8049095204c40ff830b0e622ae401c89810b6e176c02c84ed1bda25d202ccecd00ae204c269805c807315bc00b8117001a12ec1ee84310b4221b42b089dd0e9e0f1c0794035802a00342fa811701da01a42198c9f07c60e7455c897f05f613b2016c02d002e267200ac00d022e135c6ce802d002a01a402c86331321005600a833b022e3a7c02b87ae802b00346c6818f031a135426784d70bea03b42878015020e018c01c8e51030200d201cc015001a04c46c6818f01da041c0318d9d09aa133c26b84bb04ee3ccc2b7858507c900d6728810320310056006830b00d2367426b8117002a16dc2ed85091d9a1eba00ac00d1e7636340c58069022e00545588c3d1aba042a00ac02d00d2005419f8035022e00e47978053027100e60768117001a17d42878f3b0092170c00a808915720cfc26b815b026236340c6839300d200b46ce84d5099e233401c837910123bba00ac00d1e7617d42878049026201a40168d9d022e03b474f8345002a028413b803989ae02942bf85091dba01c417787f4801b03b4106800d005a03b408b806d0abe0212006c039022e003426b807d01da2ae403483930972166c4f6403980d200b46d1400d822e003401c839300ae0742024c061017601240e54039805a01a44ce807d187a1214088813e801b04c40168039010a0204288899d060e01e428780ed1bb2021c030849900920404060806b01fa003403780e0810f00b401c80850102267418385c3018a23b4147827710a221b2042c9e5182502062888039005a2674183850f13de35cc61e8e9f18ce097c0598100807303b401c407d80f200b40768ac3183207644f38039807201b203cc3dd069101de2b8856b051501ce034899c805708340158aff00e500ae6a985eb0282367c287801509a61334015890b0c7e30dc05c83930a1e04c42a480dd0c8e3db46b9873e80e73ca426984cd010901c646585110a1e01cc71e406f864e156a02bc8cd00d2390202acdd90261014625a85388097005c1814047846219dc0c94041808206ac142402b8c7e2142007c0ed041a00ac017800f0a9a00ac0078ff902e223b409a8077008d003e0b8802f001e01e408e80d900963d5400782788097005413c400f806e05ac0b88071005e14dc0158113009601540078051008e026482182e080a323a400a868d02ee00bc02884ab059a021c632405187e20144608405591d2015472c868c80ab048c116817700aa011c041808107e203da02ac03713a2015a025c11302d605c401785370056029c4b8804b00a9015e18287b9157206fa02ac055002a133c26a81cc80ab396481b813a805705dc02b802b00aa36dc1d9856307b10156037820d02d605c405180e904f225c4023827700960152037c20d01ca083405180e902ee158c02b8171005e046c02384370b2900ae02b817702d605c4037807d0ac600ac00780c8805705dc0b5802f1bf200ac26f8869025e02746aa8a5305d501f603783b50766003c6a98df909bd01be01b8015001e0ed202bc17700ae01bc063813100fa0ee42b1820d002a359203ec02f00de138c041817706fe170406385370102015c0078123012d01be0b58171005e016c03780ff0a5d01be017816b013a05c403b805b00ae01bc26083910772003c03e8f2b1c52082a04bc10903a501f60378fb3072101be017816b0a6e05c403b804700b601bc09e827080df07fc4f74057805e0eac29b827302ee015c0518db70419015e0b58171005e138c4b8805b013a027c0698f1680a30fc42e04031806e338402880571a9200c405a807d1692223c0948c99020e16b401d8447039e098c07a40579a9200dc0188051016a01f40418b49111e3384000809700de08b409485031e12376c1ec85bd0bea32640988107088e073c7a782230e9e015c09a80f5069e29ec5b28b7116da2dcc07d814280af0d641db405199c2000404b805700a1025e2f880151f15015e03784d71b9101460988c990896111c01b812919c200ec6a4806f014e367400080311c523c240288eb10616376c02b848b0455015e0038dce80a30004018809700ae3524018805101a6001c07381050e4501be0188037016201f4661807f00de338400080cd193204c46a48107088e13dc0e78583072e06b20a1c4e90886339209cc4f50d65025e0c6809680330cdc00c413388c631f201ec5b9007904562e18114818f0634063412d805e04ca06cc03701b104862b48206822b16ec08a40c7833a031a00bc121002e04e2090c1211cd60ba40348a6717121be455241218ace047e076820c80d7223c0de8ccb1339019e0bf8148808700a4033804300d5046e08d81a700f1036627b84f501b101ae68a808102d605c44c5801303d207ec032403380660004706405180a201aa08bc0ed001d0446287874881db03b4098410f8a2204da04ac0e90129042e12b88fe8117144404540f182860c1c0348e6b0e6a03c2084c3bd0fa903f6476812c81e3) (q (ReplayFast.packedGroup 6 0x1ca001c001002a2b140018c1f0a0604cc36186c918a21a0c0058c4f011a3082004c0011709001e0018001183e0ccc0054005800a000c3ab40058262005400680910002000c01b8f09183235941cb85d70e22037c15c80bf0cea1f2c30785af01c60cf457c8baf016e07e46ed84048003000c01b8015000204c40068d65072e02442eb800510c21c4415c81d91ac5001600280010012140c2ce800b004e0ccc27e4005800207640008003026200540068091006e00141cb8d650bae00446af800714d6008c004800f001500460ec87111ac60aca007c333006e140c6b08c4d0cea19b417a860f0152038c24e849b0e26155c0084007800604c427b8f29002a003400080091e1200dc0058027000e004c0b8816b001e02541044013805e00dc2818d15016e02c403f832701060a4405485090a51001e00988a705f6001c07c401380520ba47868056800300040048003002a0ab428180190026295400d8039152e12840058017015231f43618c510c9e313a00dc01500262954104800f01f1004e00c8003002a0ab400d800b00260c9c7d5867f0d8a007c00e8992803f00dc62d817502de0252009c037002a002c01280190006140c0de888f003e1b44009401f802a267200ec00900060054156850303ae2a4409881f918fa2a5a00dc0151586006400480150a06002c564810d004a050c0238dfe803300546dd805705d210ea00bc009002a000c01b836b0e4e02aa004c009002b00c4000400980062b1c00080090006068a004c003158e0c2401640018262000c0068009000200d2004c0031dfa000c5c3800d0006002c65e80090042005400b82e9057e19fc3628503171231ec5b440178006002c27b8f29072e00dc281801703ee2e1c0ae8019160e0c2c2e940178006002c65e81f3006e140c17c80570ae63ac44f5830b030613944814015800600340058503183e3dd45c28c4715063084637867f0d8a31ec5d7400d801a01a400a400d80060034174850300122e1c552801f00163bec0548eff094207e4583401580060e5c0068307072601e4020400d806e00340368208801b000c0068005072e00541a380370036013c00b401b800600340028397002a0d2c1ee8ead09ee3ca4004807300ae000c7848caf051a01a4001800b197a00842818da3030636ec016881301b5005e036899c802b1eac3e2839f0f81003600180090016349c19b802d00d22e1a004c015143e311c5028015001225ec50f800d143219bc50881d7148500365168a47001a154c50f8015000209d41298025119e19443418e2d1fa1005650f806900290036004800d002b3564506400d945a25ec00d8a47143e00345228a431c5a005c5028033147a145c00a863c802f28b40688a1903ae19bc50840158b32288a004c069143d000e001801500a9000e00b8003002a015a001c0150606003401b820908d600c40dc8009003a394c37880031365007600680150606135c288801d1ad618cc5b4401d801a088c1c981d0802b007401d802b001a005401e82ff1d623924021808a8077003401e8f2f007500f600b803d09ea00fc6b98485001a144461e8137008711ac104403f801a3ac201ec08f0056007425584e108d60034104401d801a134c2f684cd003a13d400b8eb100a621bc02f401d801a007401dc0171d61007600a84d31c9221bc0494015803a39ac00a401d803a003401d8251006e1cd201dc00d024100ae288850f05d2133c26b84d5001a012c01581b7007612142f08c3d192e00f410c8c350e0500ee025800d1d620bfc078402b806e1354015800d1d62012c17f848d0e6a0942015c04b0a22143c26a800d090a30f464b824b017a00ea00ec037001a0aaa009caad158e2a5c564859909420f5a003c8ef000e069c09882850196004a003c01d001e05c400388ef008604c200ec8ef041a00ac01f8eb100a630f409881c5003a010c07584f7072601141d98049069613540874049819e1a22022c4f702320112021c1ff1d6100ae01f8131041a00ac12280490b6209dc12e8042809300340024043801a0e4c020c34b0dde1a22015c00d0069001e09888ef0026007410684f70082010c1c0805b029e052c2e6803f077201d40158cdb00a2078400389710135010e1be805b029e052c2e680eb11de0b641688eb112e22a6418f8c3d0136049c05780668083016c0a5803f11de3ac461e805312e2026c06a83b2803b00fc1c183b111de0e0c7588d2d11de1d2c106803f003a0102009c17102d600bc032809900b6004c0ab812b0706020c0838359009901061c183b2807f23bc09880590dea00fc79581ff04f23ac201fc1a900860264032804102ee055c01f40418352010c02d8099009201ec02c87330262354c47780630082100c21783f908aa051400680ad00c23ac466c8f6106b2098c03b40598352010c04c80490e6604c447780ef022a013406180d70256111c4ca820d1b3a0492024c043026206a447783a907560e0c02d8f2b04f20162021c1310352052c0b6814d02d6018c02e83ab0086189413b824512e2070c09e4043829605340d4816d02d6018c02e83ab0092010a033ca7b0729018e020803e80bb04c40268ced034207bc2268f0e808706a447783a907060164021805a80b304c406b8590808706a40b6812d0085012609881a911de3cac1da838300b603ac0b580439ae2) (ReplayFast.packedGroup 0 0x11f000221840024001826207cc00080070012000c58f81f9002a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24041 : (runProg 6 (evenMask 217) (s24041,get4 s24041 0) p24041).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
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
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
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
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4285 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4287 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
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
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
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
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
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
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h40 h42 h76 h84 h86 h88 h94 h96 h98 h104 h106 h116 h122
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4285 u22 22) u42 42) u86 86) u106 106)
  have u81 := (R (R (R (R Z4286 u22 22) u42 42) u86 86) u106 106)
  have u33 := (R (R (R (R Z4287 u22 22) u42 42) u86 86) u106 106)
  have u97 := (R (R (R (R Z4288 u22 22) u42 42) u86 86) u106 106)
  have u12 := (R (R (R (R (R Z4945 u22 22) u42 42) u76 76) u86 86) u106 106)
  have u20 := (R (R (R (R (R Z5201 u22 22) u42 42) u84 84) u86 86) u106 106)
  have u32 := (R (R (R (R (R Z5366 u22 22) u42 42) u86 86) u96 96) u106 106)
  have u16 := (R u32 (R u15 (R u12 Z764 12) 15) 32)
  have u28 := (R u32 (R u20 (R u12 Z1411 12) 20) 32)
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s24041 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5568 u42 42) u106 106),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u88 Z1162 88),(R Z6890 u94 94),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2388,(R (R (R Z7802 u40 40) u104 104) u122 122),Z2388,Z2388⟩,Z3327⟩,⟨⟨(R u65 Z226 65),(R (R Z6004 u40 40) u104 104),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1471 u31 31),(R (R Z7154 u40 40) u104 104),(R Z1471 u31 31),(R Z1471 u31 31)⟩,(R u113 Z2634 113),Z3637⟩,⟨⟨(R u65 Z446 65),(R (R Z6456 u28 28) u98 98),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R (R Z1865 u98 98) u104 104) u116 116),(R Z7397 u122 122),(R (R (R Z1865 u98 98) u104 104) u116 116),(R (R (R Z1865 u98 98) u104 104) u116 116)⟩,(R u127 Z2852 127),Z3883⟩,⟨⟨(R Z723 u94 94),Z6727,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z2223,(R (R (R Z7668 u28 28) u40 40) u104 104),Z2223,Z2223⟩,(R u127 Z3164 127),(R (R Z5331 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5755,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1273,(R (R Z6982 u94 94) u98 98),Z1273,Z1273⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R (R (R Z7831 u40 40) u104 104) u116 116) u122 122),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3439⟩,⟨⟨(R Z273 u22 22),(R (R Z6144 u40 40) u104 104),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨(R u32 Z1512 32),(R Z7224 u116 116),(R u32 Z1512 32),(R u32 Z1512 32)⟩,(R u49 Z2707 49),Z3719⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z6528 u94 94),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R Z1920 u97 97),(R (R (R Z7473 u40 40) u104 104) u122 122),(R Z1920 u97 97),(R Z1920 u97 97)⟩,(R u113 Z2953 113),(R (R Z4884 u42 42) u106 106)⟩,⟨⟨(R u79 Z754 79),(R Z6783 u98 98),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u12 Z2260 12),(R (R (R Z7696 u94 94) u98 98) u122 122),(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3211,(R (R Z5355 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5796 u42 42) u106 106),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1308,(R (R Z7018 u40 40) u104 104),Z1308,Z1308⟩,(R u49 Z2515 49),Z3514⟩,⟨⟨(R u15 Z315 15),(R (R Z6208 u40 40) u104 104),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R (R Z1736 u33 33) u42 42),(R (R Z7273 u40 40) u104 104),(R (R Z1736 u33 33) u42 42),(R (R Z1736 u33 33) u42 42)⟩,Z2774,Z3774⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),Z6588,(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨Z1970,(R (R Z7594 u98 98) u116 116),Z1970,Z1970⟩,(R u127 Z3045 127),(R (R Z5108 u42 42) u106 106)⟩,⟨⟨(R u20 Z922 20),(R Z6835 u94 94),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z2326,(R (R Z7730 u94 94) u116 116),Z2326,Z2326⟩,(R u127 Z3252 127),(R (R Z5386 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),(R (R Z5848 u42 42) u106 106),(R u20 (R u12 Z161 12) 20),(R u20 (R u12 Z161 12) 20)⟩,⟨Z1377,Z7098,Z1377,Z1377⟩,(R u49 Z2547 49),Z3591⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),(R Z6304 u28 28),(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨(R Z1813 u97 97),(R (R Z7343 u94 94) u98 98),(R Z1813 u97 97),(R Z1813 u97 97)⟩,(R Z2804 u86 86),Z3854⟩,⟨⟨Z689,(R (R Z6647 u40 40) u104 104),Z689,Z689⟩,⟨(R (R Z2104 u33 33) u42 42),(R Z7630 u116 116),(R (R Z2104 u33 33) u42 42),(R (R Z2104 u33 33) u42 42)⟩,Z3107,Z5164⟩,⟨⟨(R (R Z1046 u17 17) u22 22),Z6861,(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨Z2351,(R Z7757 u98 98),Z2351,Z2351⟩,(R u63 Z3270 63),(R (R Z5407 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5611,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R Z6898 u116 116),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨(R Z2395 u106 106),(R (R Z7816 u116 116) u122 122),(R Z2395 u106 106),(R Z2395 u106 106)⟩,Z3378⟩,⟨⟨(R u65 Z237 65),(R Z6054 u28 28),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1493,Z7165,Z1493,Z1493⟩,Z2652,Z3654⟩,⟨⟨(R u65 Z452 65),(R (R (R Z6466 u28 28) u40 40) u104 104),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1871,(R (R Z7434 u94 94) u98 98),Z1871,Z1871⟩,(R Z2881 u24 24),(R (R Z4787 u22 22) u86 86)⟩,⟨⟨(R (R (R u15 Z741 15) u16 16) u31 31),(R (R Z6741 u40 40) u104 104),(R (R (R u15 Z741 15) u16 16) u31 31),(R (R (R u15 Z741 15) u16 16) u31 31)⟩,⟨Z2235,(R (R (R (R Z7672 u28 28) u40 40) u104 104) u122 122),Z2235,Z2235⟩,Z3177,(R (R Z5336 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5760,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1286 u81 81),(R (R Z6991 u94 94) u122 122),(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨(R Z2477 u16 16),(R Z7845 u122 122),(R Z2477 u16 16),(R Z2477 u16 16)⟩,Z3456⟩,⟨⟨Z284,Z6174,Z284,Z284⟩,⟨(R Z1525 u22 22),(R (R Z7238 u94 94) u98 98),(R Z1525 u22 22),(R Z1525 u22 22)⟩,(R u113 Z2731 113),Z3745⟩,⟨⟨(R u15 Z525 15),(R (R (R Z6542 u40 40) u98 98) u104 104),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1929,(R Z7485 u122 122),Z1929,Z1929⟩,(R Z2961 u122 122),(R (R Z5076 u22 22) u86 86)⟩,⟨⟨(R u79 Z788 79),(R Z6808 u98 98),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2273,(R Z7707 u94 94),Z2273,Z2273⟩,(R (R Z3226 u94 94) u122 122),(R (R Z5362 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5801 u42 42) u106 106),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1328,(R Z7028 u116 116),Z1328,Z1328⟩,(R u113 Z2526 113),Z3540⟩,⟨⟨(R u79 Z331 79),Z6244,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1786 u33 33),(R (R (R Z7277 u40 40) u104 104) u122 122),(R Z1786 u33 33),(R Z1786 u33 33)⟩,(R Z2778 u22 22),Z3816⟩,⟨⟨(R u79 Z645 79),Z6608,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1974 u104 104),(R Z7604 u122 122),(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R u127 Z3056 127),(R (R Z5131 u42 42) u106 106)⟩,⟨⟨(R (R Z964 u81 81) u84 84),(R Z6839 u98 98),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨Z2330,(R Z7736 u98 98),Z2330,Z2330⟩,(R u127 Z3256 127),(R (R (R (R Z5390 u22 22) u42 42) u86 86) u106 106)⟩⟩,⟨⟨⟨(R Z190 u84 84),Z5962,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1390,(R (R Z7118 u94 94) u98 98),Z1390,Z1390⟩,(R u49 Z2551 49),Z3601⟩,⟨⟨(R u88 Z391 88),(R (R Z6324 u40 40) u104 104),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1818,(R (R Z7352 u94 94) u122 122),Z1818,Z1818⟩,(R u63 Z2811 63),Z3862⟩,⟨⟨(R Z695 u16 16),Z6660,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z2125,(R (R (R (R Z7636 u28 28) u40 40) u94 94) u104 104),Z2125,Z2125⟩,(R (R Z3121 u116 116) u122 122),(R (R Z5176 u42 42) u106 106)⟩,⟨⟨(R (R Z1070 u81 81) u86 86),(R (R (R Z6866 u40 40) u104 104) u116 116),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z2363,(R (R Z7766 u98 98) u116 116),Z2363,Z2363⟩,(R u63 (R u32 Z3274 32) 63),(R (R Z5414 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5691 u42 42) u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1257 u17 17),(R (R Z6925 u40 40) u104 104),(R Z1257 u17 17),(R Z1257 u17 17)⟩,⟨(R Z2399 u106 106),(R (R Z7823 u40 40) u104 104),(R Z2399 u106 106),(R Z2399 u106 106)⟩,Z3399⟩,⟨⟨Z247,(R (R Z6075 u40 40) u104 104),Z247,Z247⟩,⟨(R Z1497 u94 94),(R (R Z7181 u40 40) u104 104),(R Z1497 u94 94),(R Z1497 u94 94)⟩,Z2664,Z3670⟩,⟨⟨(R Z484 u42 42),(R (R Z6482 u28 28) u116 116),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R Z1894 u33 33),(R Z7445 u98 98),(R Z1894 u33 33),(R Z1894 u33 33)⟩,(R u88 Z2900 88),(R (R Z4795 u22 22) u86 86)⟩,⟨⟨(R u79 Z745 79),(R Z6753 u94 94),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2241,(R (R Z7685 u28 28) u116 116),Z2241,Z2241⟩,Z3189,(R (R Z5342 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5772 u42 42) u106 106),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1294,(R Z6997 u98 98),Z1294,Z1294⟩,⟨Z2493,(R Z7851 u122 122),Z2493,Z2493⟩,Z3467⟩,⟨⟨(R Z294 u86 86),(R Z6192 u94 94),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u32 (R (R (R (R Z1627 u16 16) u24 24) u28 28) u31 31) 32),(R Z7244 u94 94),(R u32 (R (R (R (R Z1627 u16 16) u24 24) u28 28) u31 31) 32),(R u32 (R (R (R (R Z1627 u16 16) u24 24) u28 28) u31 31) 32)⟩,(R u113 Z2739 113),Z3760⟩,⟨⟨(R u79 Z555 79),(R Z6552 u98 98),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1934,(R (R (R Z7571 u28 28) u40 40) u104 104),Z1934,Z1934⟩,Z2987,(R (R (R (R Z5081 u22 22) u42 42) u86 86) u106 106)⟩,⟨⟨(R (R Z889 u17 17) u22 22),(R (R Z6819 u28 28) u98 98),(R (R Z889 u17 17) u22 22),(R (R Z889 u17 17) u22 22)⟩,⟨(R (R Z2290 u76 76) u106 106),(R (R (R Z7716 u40 40) u94 94) u104 104),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,(R u63 Z3233 63),(R (R Z5376 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5828,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1340 u94 94) u122 122),(R Z7043 u98 98),(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,(R u113 Z2534 113),Z3560⟩,⟨⟨(R u79 Z341 79),Z6260,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1796,(R Z7287 u116 116),Z1796,Z1796⟩,Z2787,Z3829⟩,⟨⟨(R u79 Z656 79),(R (R Z6634 u40 40) u104 104),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z2003,(R (R Z7614 u40 40) u104 104),Z2003,Z2003⟩,(R u127 Z3063 127),Z5137⟩,⟨⟨(R Z969 u81 81),(R Z6843 u98 98),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2340,(R (R Z7745 u98 98) u116 116),Z2340,Z2340⟩,(R u127 Z3260 127),(R (R (R (R Z5397 u22 22) u42 42) u86 86) u106 106)⟩⟩,⟨⟨⟨Z194,(R Z5984 u28 28),Z194,Z194⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R Z7125 u94 94) u116 116),(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,(R u49 Z2595 49),Z3616⟩,⟨⟨Z406,(R Z6348 u122 122),Z406,Z406⟩,⟨Z1826,(R Z7360 u98 98),Z1826,Z1826⟩,(R u127 Z2834 127),Z3873⟩,⟨⟨Z708,(R Z6700 u122 122),Z708,Z708⟩,⟨(R (R Z2133 u97 97) u106 106),(R (R Z7641 u28 28) u94 94),(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,(R u63 Z3127 63),Z5191⟩,⟨⟨(R Z1075 u81 81),Z6876,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R Z2370 u42 42),(R (R Z7777 u40 40) u104 104),(R Z2370 u42 42),(R Z2370 u42 42)⟩,(R u127 Z3295 127),Z5528⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5706,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1264,(R (R Z6964 u40 40) u104 104),Z1264,Z1264⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R (R Z7827 u40 40) u104 104) u116 116),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3420⟩,⟨⟨Z269,Z6120,Z269,Z269⟩,⟨(R u32 Z1504 32),(R Z7217 u98 98),(R u32 Z1504 32),(R u32 Z1504 32)⟩,Z2700,Z3703⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R (R Z6507 u40 40) u94 94) u104 104),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1901,(R (R Z7452 u98 98) u122 122),Z1901,Z1901⟩,(R u49 Z2921 49),(R (R Z4842 u42 42) u106 106)⟩,⟨⟨(R u79 Z749 79),(R Z6768 u94 94),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2250,(R (R (R (R Z7690 u40 40) u94 94) u98 98) u104 104),Z2250,Z2250⟩,Z3195,(R (R Z5348 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5779,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1298,(R (R Z7009 u40 40) u104 104),Z1298,Z1298⟩,(R Z2505 u104 104),Z3495⟩,⟨⟨(R Z298 u86 86),Z6200,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R u32 (R (R (R (R Z1631 u16 16) u24 24) u28 28) u31 31) 32),(R (R Z7256 u98 98) u122 122),(R u32 (R (R (R (R Z1631 u16 16) u24 24) u28 28) u31 31) 32),(R u32 (R (R (R (R Z1631 u16 16) u24 24) u28 28) u31 31) 32)⟩,Z2750,Z3764⟩,⟨⟨(R u12 Z567 12),(R (R Z6568 u98 98) u122 122),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1944,(R (R Z7585 u94 94) u116 116),Z1944,Z1944⟩,(R u63 Z3024 63),(R (R Z5085 u22 22) u86 86)⟩,⟨⟨(R (R (R Z913 u81 81) u84 84) u86 86),(R (R Z6829 u94 94) u98 98),(R (R (R Z913 u81 81) u84 84) u86 86),(R (R (R Z913 u81 81) u84 84) u86 86)⟩,⟨(R (R Z2294 u76 76) u106 106),(R Z7723 u94 94),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,(R u127 Z3248 127),(R (R Z5381 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u12 Z146 12),(R (R Z5843 u42 42) u106 106),(R u12 Z146 12),(R u12 Z146 12)⟩,⟨Z1370,(R Z7057 u94 94),Z1370,Z1370⟩,(R u49 Z2543 49),Z3577⟩,⟨⟨Z349,(R (R Z6268 u40 40) u104 104),Z349,Z349⟩,⟨Z1800,(R (R Z7325 u40 40) u104 104),Z1800,Z1800⟩,Z2796,Z3842⟩,⟨⟨(R u79 Z660 79),(R (R Z6640 u40 40) u104 104),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z2025 u104 104),Z7621,(R Z2025 u104 104),(R Z2025 u104 104)⟩,Z3085,Z5154⟩,⟨⟨(R u20 Z986 20),(R (R Z6847 u98 98) u122 122),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z2345,(R (R (R Z7750 u40 40) u98 98) u104 104),Z2345,Z2345⟩,(R u63 Z3265 63),(R (R (R (R Z5401 u22 22) u42 42) u86 86) u106 106)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z5990 u98 98),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R Z7136 u98 98) u122 122),(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,(R u49 Z2607 49),Z3620⟩,⟨⟨(R u65 Z434 65),Z6416,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1834,(R (R (R Z7380 u40 40) u104 104) u116 116),Z1834,Z1834⟩,(R u127 Z2846 127),Z3879⟩,⟨⟨(R Z718 u94 94),Z6723,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z2212,(R (R (R Z7649 u28 28) u98 98) u116 116),Z2212,Z2212⟩,(R u127 Z3153 127),(R (R Z5323 u22 22) u86 86)⟩,⟨⟨(R u88 Z1156 88),(R (R Z6882 u116 116) u122 122),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2378,(R (R Z7798 u40 40) u104 104),Z2378,Z2378⟩,Z3317,Z5553⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5569 u42 42) u106 106),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1181,(R Z6891 u98 98),Z1181,Z1181⟩,⟨Z2389,(R Z7811 u122 122),Z2389,Z2389⟩,Z3372⟩,⟨⟨(R u65 Z227 65),(R Z6026 u122 122),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1490,(R (R (R Z7155 u40 40) u104 104) u116 116),Z1490,Z1490⟩,(R u113 Z2635 113),Z3639⟩,⟨⟨(R u65 Z447 65),(R Z6460 u28 28),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R (R Z1867 u98 98) u104 104) u116 116),(R (R Z7416 u40 40) u104 104),(R (R (R Z1867 u98 98) u104 104) u116 116),(R (R (R Z1867 u98 98) u104 104) u116 116)⟩,Z2859,Z3885⟩,⟨⟨(R u15 Z731 15),Z6729,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2224,(R (R (R Z7669 u28 28) u40 40) u104 104),Z2224,Z2224⟩,(R u127 Z3165 127),(R (R (R (R Z5333 u22 22) u42 42) u86 86) u106 106)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5757,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1274,(R (R (R Z6985 u40 40) u94 94) u104 104),Z1274,Z1274⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R (R Z7832 u40 40) u104 104) u122 122),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3451⟩,⟨⟨Z275,Z6156,Z275,Z275⟩,⟨(R u32 Z1513 32),(R (R Z7227 u28 28) u94 94),(R u32 Z1513 32),(R u32 Z1513 32)⟩,(R u49 Z2713 49),Z3724⟩,⟨⟨Z512,(R (R Z6532 u94 94) u122 122),Z512,Z512⟩,⟨(R Z1922 u97 97),(R Z7478 u122 122),(R Z1922 u97 97),(R Z1922 u97 97)⟩,(R u113 Z2955 113),(R (R Z4885 u42 42) u106 106)⟩,⟨⟨(R u79 Z755 79),(R (R Z6786 u40 40) u104 104),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u12 Z2261 12),(R (R (R Z7698 u40 40) u94 94) u104 104),(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3217,(R (R (R (R Z5356 u22 22) u42 42) u86 86) u106 106)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5797 u42 42) u106 106),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1316,(R (R (R Z7019 u40 40) u104 104) u116 116),Z1316,Z1316⟩,(R u49 Z2518 49),Z3517⟩,⟨⟨(R u15 Z318 15),Z6210,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R (R Z1737 u33 33) u42 42),(R (R Z7274 u40 40) u104 104),(R (R Z1737 u33 33) u42 42),(R (R Z1737 u33 33) u42 42)⟩,(R Z2775 u22 22),Z3810⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),(R Z6600 u122 122),(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R (R Z1971 u98 98) u104 104),(R Z7595 u98 98),(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,(R u127 Z3049 127),Z5114⟩,⟨⟨Z960,(R (R Z6836 u94 94) u116 116),Z960,Z960⟩,⟨Z2327,(R (R (R Z7731 u94 94) u116 116) u122 122),Z2327,Z2327⟩,(R u127 Z3253 127),(R (R Z5387 u22 22) u86 86)⟩⟩,⟨⟨⟨Z174,(R (R Z5849 u42 42) u106 106),Z174,Z174⟩,⟨Z1381,(R (R Z7100 u40 40) u104 104),Z1381,Z1381⟩,(R u49 Z2548 49),Z3593⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),(R Z6308 u94 94),(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,⟨(R Z1814 u97 97),(R (R (R Z7346 u40 40) u94 94) u104 104),(R Z1814 u97 97),(R Z1814 u97 97)⟩,(R Z2805 u86 86),Z3858⟩,⟨⟨Z690,(R (R Z6648 u40 40) u104 104),Z690,Z690⟩,⟨(R (R Z2107 u33 33) u42 42),(R (R Z7631 u116 116) u122 122),(R (R Z2107 u33 33) u42 42),(R (R Z2107 u33 33) u42 42)⟩,Z3116,(R (R Z5172 u42 42) u106 106)⟩,⟨⟨(R (R Z1048 u17 17) u22 22),(R (R Z6863 u40 40) u104 104),(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨Z2352,(R (R Z7760 u98 98) u116 116),Z2352,Z2352⟩,(R u63 (R u32 Z3271 32) 63),(R (R Z5408 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5618 u42 42) u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z6906 u94 94),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R Z2396 u106 106),(R Z7817 u122 122),(R Z2396 u106 106),(R Z2396 u106 106)⟩,Z3380⟩,⟨⟨(R u65 Z238 65),(R Z6060 u94 94),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1494 u94 94),(R Z7166 u122 122),(R Z1494 u94 94),(R Z1494 u94 94)⟩,(R u20 Z2656 20),Z3661⟩,⟨⟨Z455,(R (R (R Z6468 u28 28) u40 40) u104 104),Z455,Z455⟩,⟨Z1873,(R Z7436 u94 94),Z1873,Z1873⟩,(R (R Z2883 u24 24) u40 40),(R (R Z4789 u22 22) u86 86)⟩,⟨⟨(R u79 Z742 79),Z6744,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2236,(R (R Z7679 u28 28) u116 116),Z2236,Z2236⟩,Z3182,(R (R Z5337 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5768 u42 42) u106 106),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1287 u81 81),(R Z6993 u98 98),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R (R Z2478 u16 16) u40 40),(R (R Z7847 u116 116) u122 122),(R (R Z2478 u16 16) u40 40),(R (R Z2478 u16 16) u40 40)⟩,Z3458⟩,⟨⟨Z286,Z6182,Z286,Z286⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z7240 u94 94),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u113 Z2732 113),Z3746⟩,⟨⟨(R u15 Z531 15),(R (R (R Z6543 u40 40) u98 98) u104 104),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1930,(R Z7486 u116 116),Z1930,Z1930⟩,Z2966,(R (R Z5078 u22 22) u86 86)⟩,⟨⟨(R u79 Z793 79),(R (R Z6811 u40 40) u104 104),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2274,(R (R (R Z7713 u40 40) u94 94) u104 104),Z2274,Z2274⟩,(R Z3227 u94 94),(R (R Z5373 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5803,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1336 u94 94) u122 122),(R Z7030 u122 122),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,(R u113 Z2527 113),Z3553⟩,⟨⟨(R u79 Z334 79),(R Z6248 u28 28),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1788 u33 33),(R Z7284 u116 116),(R Z1788 u33 33),(R Z1788 u33 33)⟩,(R Z2779 u22 22),Z3817⟩,⟨⟨(R u79 Z646 79),(R Z6628 u122 122),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1976 u98 98) u104 104),(R (R Z7605 u40 40) u104 104),(R (R Z1976 u98 98) u104 104),(R (R Z1976 u98 98) u104 104)⟩,(R u127 Z3057 127),Z5134⟩,⟨⟨(R (R Z965 u81 81) u84 84),(R Z6840 u98 98),(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨Z2331,(R Z7739 u98 98),Z2331,Z2331⟩,(R u127 Z3257 127),(R (R Z5393 u22 22) u86 86)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z5968,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1392,(R (R (R Z7121 u40 40) u94 94) u104 104),Z1392,Z1392⟩,(R u113 Z2574 113),Z3613⟩,⟨⟨(R u88 Z393 88),Z6328,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1820,(R Z7354 u98 98),Z1820,Z1820⟩,(R u63 Z2814 63),Z3864⟩,⟨⟨Z702,(R Z6672 u122 122),Z702,Z702⟩,⟨Z2128,(R (R Z7637 u28 28) u94 94),Z2128,Z2128⟩,(R Z3122 u116 116),(R (R Z5177 u42 42) u106 106)⟩,⟨⟨(R (R Z1071 u81 81) u86 86),(R (R Z6867 u40 40) u104 104),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨Z2364,(R (R (R Z7767 u98 98) u116 116) u122 122),Z2364,Z2364⟩,(R u127 Z3291 127),(R (R Z5415 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z5692 u42 42) u106 106),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R Z1259 u17 17),(R Z6936 u98 98),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨(R Z2400 u106 106),(R (R (R Z7824 u40 40) u104 104) u116 116),(R Z2400 u106 106),(R Z2400 u106 106)⟩,Z3412⟩,⟨⟨Z249,Z6096,Z249,Z249⟩,⟨Z1499,Z7184,Z1499,Z1499⟩,(R u20 Z2665 20),Z3686⟩,⟨⟨Z491,(R (R Z6496 u94 94) u98 98),Z491,Z491⟩,⟨(R Z1896 u33 33),(R (R (R Z7446 u40 40) u98 98) u104 104),(R Z1896 u33 33),(R Z1896 u33 33)⟩,(R (R Z2906 u104 104) u116 116),(R (R Z4797 u22 22) u86 86)⟩,⟨⟨(R u79 Z746 79),(R (R Z6757 u40 40) u104 104),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2242,(R (R Z7687 u28 28) u122 122),Z2242,Z2242⟩,Z3190,(R (R Z5343 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5773 u42 42) u106 106),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1295,(R (R Z6998 u98 98) u116 116),Z1295,Z1295⟩,⟨(R Z2501 u104 104),(R (R Z7852 u116 116) u122 122),(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3488⟩,⟨⟨Z295,(R Z6194 u98 98),Z295,Z295⟩,⟨(R u32 (R (R (R Z1628 u24 24) u28 28) u31 31) 32),(R (R Z7245 u94 94) u116 116),(R u32 (R (R (R Z1628 u24 24) u28 28) u31 31) 32),(R u32 (R (R (R Z1628 u24 24) u28 28) u31 31) 32)⟩,(R u113 Z2743 113),Z3761⟩,⟨⟨(R u79 Z556 79),(R Z6556 u98 98),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1941,(R (R (R Z7581 u40 40) u94 94) u104 104),Z1941,Z1941⟩,(R Z2989 u42 42),(R (R Z5082 u22 22) u86 86)⟩,⟨⟨Z910,(R (R (R Z6822 u28 28) u40 40) u104 104),Z910,Z910⟩,⟨(R (R Z2291 u76 76) u106 106),(R (R (R (R Z7717 u40 40) u94 94) u104 104) u122 122),(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,(R u63 Z3235 63),(R (R Z5378 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5838 u42 42) u106 106),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1341,Z7044,Z1341,Z1341⟩,(R u113 (R (R Z2540 u81 81) u97 97) 113),Z3561⟩,⟨⟨(R u79 Z343 79),Z6264,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1797,(R (R Z7291 u116 116) u122 122),Z1797,Z1797⟩,Z2790,Z3830⟩,⟨⟨(R u79 Z657 79),(R (R Z6635 u40 40) u104 104),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z2015,(R (R (R Z7615 u40 40) u104 104) u116 116),Z2015,Z2015⟩,Z3071,Z5148⟩,⟨⟨(R u20 Z973 20),(R Z6844 u98 98),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z2341,(R Z7746 u98 98),Z2341,Z2341⟩,(R u127 Z3261 127),(R (R (R (R Z5398 u22 22) u42 42) u86 86) u106 106)⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z5986 u94 94),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R (R Z1443 u76 76) u96 96),(R (R (R Z7130 u40 40) u98 98) u104 104),(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,(R u49 Z2596 49),Z3617⟩,⟨⟨(R u1 Z414 1),(R Z6404 u28 28),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1828,(R (R Z7361 u98 98) u122 122),Z1828,Z1828⟩,(R u127 Z2837 127),Z3874⟩,⟨⟨Z710,Z6713,Z710,Z710⟩,⟨(R (R Z2134 u97 97) u106 106),(R (R (R Z7642 u28 28) u94 94) u122 122),(R (R Z2134 u97 97) u106 106),(R (R Z2134 u97 97) u106 106)⟩,(R u63 Z3128 63),Z5192⟩,⟨⟨Z1129,(R Z6877 u122 122),Z1129,Z1129⟩,⟨(R Z2373 u42 42),(R (R (R Z7779 u40 40) u104 104) u116 116),(R Z2373 u42 42),(R Z2373 u42 42)⟩,(R u127 Z3296 127),Z5531⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z5707,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1265,Z6969,Z1265,Z1265⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z7828 u40 40) u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3432⟩,⟨⟨(R Z270 u22 22),(R Z6128 u94 94),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1506,Z7218,Z1506,Z1506⟩,(R u49 Z2701 49),Z3704⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R (R Z6508 u40 40) u94 94) u104 104),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1906,(R (R Z7469 u40 40) u104 104),Z1906,Z1906⟩,(R u49 Z2930 49),Z4859⟩,⟨⟨(R u79 Z750 79),(R Z6769 u98 98),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u12 Z2251 12),(R (R Z7692 u94 94) u98 98),(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z3196,(R (R Z5350 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5783,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1305,(R Z7013 u116 116),Z1305,Z1305⟩,(R u49 Z2509 49),Z3496⟩,⟨⟨(R Z299 u86 86),Z6202,(R Z299 u86 86),(R Z299 u86 86)⟩,⟨(R (R Z1733 u33 33) u42 42),(R Z7264 u122 122),(R (R Z1733 u33 33) u42 42),(R (R Z1733 u33 33) u42 42)⟩,Z2753,Z3765⟩,⟨⟨(R u12 Z580 12),Z6572,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨Z1958,(R Z7586 u94 94),Z1958,Z1958⟩,(R u63 Z3025 63),(R (R Z5086 u22 22) u86 86)⟩,⟨⟨(R (R Z914 u81 81) u84 84),(R Z6830 u94 94),(R (R Z914 u81 81) u84 84),(R (R Z914 u81 81) u84 84)⟩,⟨Z2295,(R (R Z7724 u94 94) u116 116),Z2295,Z2295⟩,(R u127 Z3249 127),(R (R Z5382 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u12 Z150 12),(R (R Z5844 u42 42) u106 106),(R u12 Z150 12),(R u12 Z150 12)⟩,⟨Z1371,(R (R Z7075 u40 40) u104 104),Z1371,Z1371⟩,(R u49 Z2544 49),Z3578⟩,⟨⟨Z353,Z6280,Z353,Z353⟩,⟨Z1808,Z7330,Z1808,Z1808⟩,(R Z2801 u86 86),Z3845⟩,⟨⟨Z669,(R (R (R Z6642 u40 40) u104 104) u116 116),Z669,Z669⟩,⟨(R Z2027 u104 104),Z7625,(R Z2027 u104 104),(R Z2027 u104 104)⟩,(R Z3095 u28 28),Z5155⟩,⟨⟨(R (R (R u20 Z991 20) u24 24) u28 28),(R (R Z6849 u40 40) u104 104),(R (R (R u20 Z991 20) u24 24) u28 28),(R (R (R u20 Z991 20) u24 24) u28 28)⟩,⟨Z2347,(R (R (R (R Z7751 u40 40) u98 98) u104 104) u116 116),Z2347,Z2347⟩,(R u63 Z3267 63),(R (R (R (R Z5402 u22 22) u42 42) u86 86) u106 106)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z5994,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1447,(R Z7144 u122 122),Z1447,Z1447⟩,(R u49 Z2610 49),Z3632⟩,⟨⟨(R u65 Z437 65),(R (R Z6423 u40 40) u104 104),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1838,(R (R Z7381 u40 40) u104 104),Z1838,Z1838⟩,(R u127 Z2847 127),Z3880⟩,⟨⟨(R Z720 u94 94),(R (R Z6724 u40 40) u104 104),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z2214,(R (R (R Z7653 u28 28) u40 40) u104 104),Z2214,Z2214⟩,(R u127 Z3154 127),(R (R Z5325 u22 22) u86 86)⟩,⟨⟨(R u88 Z1158 88),(R Z6883 u122 122),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2382,(R (R Z7799 u40 40) u104 104),Z2382,Z2382⟩,Z3318,Z5555⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z5571 u42 42) u106 106),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u88 Z1218 88),(R (R Z6894 u40 40) u104 104),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2390,(R Z7812 u116 116),Z2390,Z2390⟩,Z3375⟩,⟨⟨(R u65 Z232 65),(R Z6028 u122 122),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1491,(R (R Z7156 u40 40) u104 104),Z1491,Z1491⟩,(R u113 Z2636 113),Z3641⟩,⟨⟨(R u65 Z449 65),(R Z6462 u28 28),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1869 u104 104) u116 116),(R (R Z7423 u28 28) u94 94),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,Z2860,Z3886⟩,⟨⟨(R u15 Z737 15),(R Z6736 u28 28),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z2225,(R (R (R (R Z7670 u28 28) u40 40) u104 104) u116 116),Z2225,Z2225⟩,(R u127 Z3166 127),(R (R Z5334 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5758,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1282 u81 81),(R Z6987 u94 94),(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z7841 u116 116) u122 122),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3452⟩,⟨⟨Z277,(R Z6168 u122 122),Z277,Z277⟩,⟨(R u32 Z1516 32),(R (R (R Z7231 u28 28) u40 40) u104 104),(R u32 Z1516 32),(R u32 Z1516 32)⟩,(R u49 Z2719 49),Z3726⟩,⟨⟨(R u15 (R u12 Z518 12) 15),(R Z6536 u98 98),(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨(R Z1923 u97 97),(R Z7480 u116 116),(R Z1923 u97 97),(R Z1923 u97 97)⟩,(R u113 Z2956 113),(R (R Z4888 u42 42) u106 106)⟩,⟨⟨(R u79 Z757 79),Z6791,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u12 Z2262 12),(R (R Z7702 u94 94) u116 116),(R u12 Z2262 12),(R u12 Z2262 12)⟩,(R Z3224 u122 122),(R (R Z5359 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5798 u42 42) u106 106),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1317,(R (R Z7020 u40 40) u104 104),Z1317,Z1317⟩,(R u49 (R (R Z2524 u17 17) u33 33) 49),Z3521⟩,⟨⟨(R u15 Z320 15),(R Z6222 u116 116),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1765,(R (R (R Z7275 u40 40) u104 104) u116 116),Z1765,Z1765⟩,(R Z2776 u22 22),Z3813⟩,⟨⟨Z618,(R (R Z6603 u40 40) u104 104),Z618,Z618⟩,⟨(R (R Z1972 u98 98) u104 104),(R (R Z7596 u98 98) u122 122),(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,(R u127 Z3050 127),(R (R Z5120 u42 42) u106 106)⟩,⟨⟨Z961,(R Z6837 u94 94),Z961,Z961⟩,⟨Z2328,(R (R Z7732 u94 94) u122 122),Z2328,Z2328⟩,(R u127 Z3254 127),(R (R Z5388 u22 22) u86 86)⟩⟩,⟨⟨⟨Z180,(R (R Z5852 u42 42) u106 106),Z180,Z180⟩,⟨Z1382,Z7102,Z1382,Z1382⟩,(R u49 Z2549 49),Z3595⟩,⟨⟨(R u88 Z382 88),(R Z6312 u98 98),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R Z1815 u97 97),(R Z7348 u94 94),(R Z1815 u97 97),(R Z1815 u97 97)⟩,Z2806,Z3860⟩,⟨⟨Z691,(R (R (R Z6651 u40 40) u104 104) u122 122),Z691,Z691⟩,⟨(R (R Z2108 u33 33) u42 42),(R (R (R Z7633 u28 28) u94 94) u98 98),(R (R Z2108 u33 33) u42 42),(R (R Z2108 u33 33) u42 42)⟩,(R (R Z3118 u116 116) u122 122),(R (R Z5173 u42 42) u106 106)⟩,⟨⟨Z1063,(R (R Z6864 u40 40) u104 104),Z1063,Z1063⟩,⟨Z2358,(R (R Z7763 u98 98) u116 116),Z2358,Z2358⟩,(R u63 Z3272 63),(R (R Z5411 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5637 u42 42) u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R Z6910 u40 40) u104 104),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨(R Z2397 u106 106),(R (R Z7818 u40 40) u104 104),(R Z2397 u106 106),(R Z2397 u106 106)⟩,Z3395⟩,⟨⟨(R u65 Z239 65),(R Z6063 u98 98),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1495 u94 94),Z7175,(R Z1495 u94 94),(R Z1495 u94 94)⟩,(R u20 Z2657 20),Z3665⟩,⟨⟨Z459,(R Z6474 u28 28),Z459,Z459⟩,⟨(R Z1892 u33 33),(R (R (R Z7437 u40 40) u94 94) u104 104),(R Z1892 u33 33),(R Z1892 u33 33)⟩,(R (R Z2884 u24 24) u40 40),(R (R Z4790 u22 22) u86 86)⟩,⟨⟨(R u79 Z743 79),Z6746,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2238,(R Z7683 u28 28),Z2238,Z2238⟩,Z3185,(R (R Z5338 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5769 u42 42) u106 106),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1288,(R (R (R Z6994 u40 40) u98 98) u104 104),Z1288,Z1288⟩,⟨(R (R Z2479 u16 16) u40 40),(R Z7848 u122 122),(R (R Z2479 u16 16) u40 40),(R (R Z2479 u16 16) u40 40)⟩,Z3460⟩,⟨⟨Z288,Z6184,Z288,Z288⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z7241 u40 40) u94 94) u104 104),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u113 Z2733 113),Z3756⟩,⟨⟨(R u79 Z550 79),(R (R (R Z6544 u40 40) u98 98) u104 104),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1931,(R (R Z7487 u116 116) u122 122),Z1931,Z1931⟩,Z2976,(R (R Z5079 u22 22) u86 86)⟩,⟨⟨(R (R Z810 u76 76) u96 96),Z6816,(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z2276,(R (R (R Z7714 u40 40) u94 94) u104 104),Z2276,Z2276⟩,(R (R Z3228 u94 94) u122 122),(R (R Z5374 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5807,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1337 u94 94) u122 122),(R Z7031 u116 116),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,(R u113 Z2530 113),Z3557⟩,⟨⟨(R u79 Z335 79),(R Z6252 u94 94),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1789 u33 33),Z7285,(R Z1789 u33 33),(R Z1789 u33 33)⟩,Z2781,Z3820⟩,⟨⟨(R u79 Z647 79),(R (R Z6631 u40 40) u104 104),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1977,(R (R Z7612 u40 40) u104 104),Z1977,Z1977⟩,(R u127 Z3061 127),Z5135⟩,⟨⟨(R (R Z966 u81 81) u84 84),(R (R (R Z6841 u40 40) u98 98) u104 104),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨Z2338,(R (R Z7740 u98 98) u122 122),Z2338,Z2338⟩,(R u127 Z3258 127),(R (R Z5395 u22 22) u86 86)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z5970,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1393,(R Z7122 u94 94),Z1393,Z1393⟩,(R (R (R Z2593 u98 98) u116 116) u122 122),Z3614⟩,⟨⟨(R u88 Z396 88),Z6332,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1821,(R (R (R Z7355 u40 40) u98 98) u104 104),Z1821,Z1821⟩,(R u63 Z2826 63),Z3866⟩,⟨⟨Z704,Z6676,Z704,Z704⟩,⟨(R (R Z2130 u97 97) u106 106),(R (R Z7639 u28 28) u94 94),(R (R Z2130 u97 97) u106 106),(R (R Z2130 u97 97) u106 106)⟩,(R (R Z3123 u116 116) u122 122),Z5189⟩,⟨⟨(R (R Z1072 u81 81) u86 86),(R (R (R Z6868 u40 40) u104 104) u122 122),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z2368,(R (R Z7768 u98 98) u122 122),Z2368,Z2368⟩,(R u127 Z3292 127),(R (R Z5417 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨Z35,Z5700,Z35,Z35⟩,⟨(R Z1260 u17 17),(R Z6960 u94 94),(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z2401,(R (R Z7825 u40 40) u104 104),Z2401,Z2401⟩,Z3417⟩,⟨⟨Z262,(R Z6100 u122 122),Z262,Z262⟩,⟨(R u32 Z1501 32),(R Z7187 u122 122),(R u32 Z1501 32),(R u32 Z1501 32)⟩,(R u20 Z2666 20),Z3697⟩,⟨⟨Z502,(R Z6500 u94 94),Z502,Z502⟩,⟨(R Z1897 u33 33),(R (R Z7450 u98 98) u116 116),(R Z1897 u33 33),(R Z1897 u33 33)⟩,Z2912,(R (R Z4819 u42 42) u106 106)⟩,⟨⟨(R u79 Z747 79),Z6760,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2248,(R (R Z7688 u94 94) u98 98),Z2248,Z2248⟩,Z3191,(R (R (R (R Z5345 u22 22) u42 42) u86 86) u106 106)⟩⟩,⟨⟨⟨(R Z87 u98 98),Z5775,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨Z1296,(R Z6999 u98 98),Z1296,Z1296⟩,(R Z2502 u104 104),Z3491⟩,⟨⟨(R Z296 u86 86),(R Z6196 u98 98),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R u32 (R (R (R Z1629 u16 16) u28 28) u31 31) 32),(R (R Z7247 u94 94) u122 122),(R u32 (R (R (R Z1629 u16 16) u28 28) u31 31) 32),(R u32 (R (R (R Z1629 u16 16) u28 28) u31 31) 32)⟩,(R u113 Z2744 113),Z3762⟩,⟨⟨(R u79 Z557 79),(R (R Z6558 u98 98) u116 116),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1942,(R Z7582 u94 94),Z1942,Z1942⟩,(R Z2990 u42 42),(R (R Z5083 u22 22) u86 86)⟩,⟨⟨(R (R (R Z911 u81 81) u84 84) u86 86),(R Z6824 u28 28),(R (R (R Z911 u81 81) u84 84) u86 86),(R (R (R Z911 u81 81) u84 84) u86 86)⟩,⟨(R (R Z2292 u76 76) u106 106),(R Z7718 u94 94),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,(R u63 Z3241 63),(R (R Z5379 u22 22) u86 86)⟩⟩,⟨⟨⟨Z139,(R (R Z5839 u42 42) u106 106),Z139,Z139⟩,⟨(R (R Z1366 u28 28) u31 31),(R (R Z7046 u40 40) u104 104),(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,Z2541,Z3572⟩,⟨⟨(R u79 Z344 79),(R (R Z6266 u40 40) u104 104),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1798,(R Z7292 u122 122),Z1798,Z1798⟩,Z2791,Z3831⟩,⟨⟨(R u79 Z658 79),(R (R Z6636 u40 40) u104 104),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z2016,(R (R Z7616 u40 40) u104 104),Z2016,Z2016⟩,Z3073,Z5152⟩,⟨⟨(R u20 Z974 20),(R (R Z6845 u98 98) u116 116),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z2343,(R (R (R Z7748 u40 40) u98 98) u104 104),Z2343,Z2343⟩,(R u127 Z3263 127),(R (R (R (R Z5399 u22 22) u42 42) u86 86) u106 106)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z5987 u94 94),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z7133 u98 98),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,(R u49 Z2597 49),Z3618⟩,⟨⟨(R u1 Z415 1),(R Z6408 u94 94),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1832,(R (R Z7370 u40 40) u104 104),Z1832,Z1832⟩,(R u127 Z2840 127),Z3875⟩,⟨⟨Z712,(R Z6720 u94 94),Z712,Z712⟩,⟨(R Z2135 u97 97),(R (R (R (R Z7645 u28 28) u40 40) u98 98) u104 104),(R Z2135 u97 97),(R Z2135 u97 97)⟩,(R u127 Z3151 127),(R (R Z5317 u22 22) u86 86)⟩,⟨⟨Z1148,(R Z6878 u116 116),Z1148,Z1148⟩,⟨Z2376,(R Z7788 u116 116),Z2376,Z2376⟩,(R u127 Z3298 127),(R (R Z5544 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z5753,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1267,(R (R Z6971 u28 28) u94 94),Z1267,Z1267⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R (R Z7829 u40 40) u104 104) u122 122),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3434⟩,⟨⟨(R Z271 u22 22),(R Z6132 u98 98),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1507,(R (R Z7220 u40 40) u104 104),Z1507,Z1507⟩,(R u49 Z2705 49),Z3706⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z6512 u94 94),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R Z1918 u97 97),(R (R Z7470 u40 40) u104 104),(R Z1918 u97 97),(R Z1918 u97 97)⟩,(R u49 Z2932 49),(R (R Z4869 u42 42) u106 106)⟩,⟨⟨(R u79 Z751 79),(R (R Z6772 u40 40) u104 104),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u12 Z2252 12),(R (R (R Z7694 u94 94) u98 98) u116 116),(R u12 Z2252 12),(R u12 Z2252 12)⟩,Z3197,(R (R Z5353 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5784,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1306,(R (R Z7016 u40 40) u104 104),Z1306,Z1306⟩,(R u49 Z2510 49),Z3510⟩,⟨⟨(R u15 Z308 15),(R (R Z6206 u40 40) u104 104),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R (R Z1734 u33 33) u42 42),(R (R Z7265 u40 40) u104 104),(R (R Z1734 u33 33) u42 42),(R (R Z1734 u33 33) u42 42)⟩,Z2761,Z3771⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R (R Z6575 u40 40) u104 104),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨Z1959,(R Z7589 u98 98),Z1959,Z1959⟩,(R u63 Z3036 63),(R (R Z5087 u22 22) u86 86)⟩,⟨⟨(R (R Z915 u81 81) u86 86),(R (R (R Z6832 u40 40) u94 94) u104 104),(R (R Z915 u81 81) u86 86),(R (R Z915 u81 81) u86 86)⟩,⟨Z2300,(R (R Z7726 u94 94) u122 122),Z2300,Z2300⟩,(R u127 Z3250 127),(R (R (R (R Z5383 u22 22) u42 42) u86 86) u106 106)⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),(R (R Z5845 u42 42) u106 106),(R u20 (R u12 Z158 12) 20),(R u20 (R u12 Z158 12) 20)⟩,⟨Z1375,(R Z7096 u94 94),Z1375,Z1375⟩,(R u49 Z2545 49),Z3579⟩,⟨⟨Z354,(R Z6292 u122 122),Z354,Z354⟩,⟨Z1811,(R (R Z7332 u28 28) u94 94),Z1811,Z1811⟩,(R Z2802 u86 86),Z3847⟩,⟨⟨Z671,(R (R (R Z6643 u40 40) u104 104) u116 116),Z671,Z671⟩,⟨(R Z2028 u104 104),(R Z7626 u122 122),(R Z2028 u104 104),(R Z2028 u104 104)⟩,(R Z3096 u28 28),Z5156⟩,⟨⟨(R (R (R u20 Z995 20) u24 24) u28 28),Z6851,(R (R (R u20 Z995 20) u24 24) u28 28),(R (R (R u20 Z995 20) u24 24) u28 28)⟩,⟨Z2348,(R (R (R Z7752 u40 40) u98 98) u104 104),Z2348,Z2348⟩,(R u63 (R u32 Z3268 32) 63),(R (R Z5404 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5998,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1452,(R (R Z7145 u40 40) u104 104),Z1452,Z1452⟩,(R u113 Z2632 113),Z3633⟩,⟨⟨(R u65 Z440 65),Z6428,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1843 u40 40),(R (R (R Z7382 u40 40) u104 104) u122 122),(R Z1843 u40 40),(R Z1843 u40 40)⟩,(R u127 Z2849 127),Z3881⟩,⟨⟨(R Z721 u94 94),Z6725,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z2217,(R (R (R Z7660 u28 28) u40 40) u104 104),Z2217,Z2217⟩,(R u127 Z3162 127),(R (R Z5328 u22 22) u86 86)⟩,⟨⟨(R u88 Z1159 88),Z6886,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2383,(R (R (R Z7800 u40 40) u104 104) u116 116),Z2383,Z2383⟩,Z3324,(R (R Z5566 u42 42) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z5583,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),Z6897,(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨Z2394,(R Z7814 u122 122),Z2394,Z2394⟩,Z3376⟩,⟨⟨(R u65 Z233 65),Z6036,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1492,(R (R (R Z7157 u40 40) u104 104) u122 122),Z1492,Z1492⟩,(R Z2645 u116 116),Z3642⟩,⟨⟨(R u65 Z450 65),(R Z6464 u28 28),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R (R Z1870 u98 98) u104 104) u116 116),(R (R (R Z7427 u28 28) u40 40) u104 104),(R (R (R Z1870 u98 98) u104 104) u116 116),(R (R (R Z1870 u98 98) u104 104) u116 116)⟩,Z2870,(R (R Z4761 u42 42) u106 106)⟩,⟨⟨(R u15 Z739 15),(R Z6737 u94 94),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z2230,(R (R (R Z7671 u28 28) u40 40) u104 104),Z2230,Z2230⟩,Z3175,(R (R Z5335 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5759,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1285 u81 81),(R Z6990 u94 94),(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨Z2454,(R Z7842 u122 122),Z2454,Z2454⟩,Z3454⟩,⟨⟨Z282,Z6172,Z282,Z282⟩,⟨Z1519,(R (R Z7235 u28 28) u116 116),Z1519,Z1519⟩,(R u113 Z2727 113),Z3729⟩,⟨⟨(R u15 (R u12 Z519 12) 15),(R Z6540 u98 98),(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨Z1924,(R Z7482 u122 122),Z1924,Z1924⟩,(R u113 Z2958 113),(R (R Z5074 u22 22) u86 86)⟩,⟨⟨(R u79 Z786 79),(R Z6807 u94 94),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z2263 u42 42),(R (R (R Z7705 u40 40) u94 94) u104 104),(R Z2263 u42 42),(R Z2263 u42 42)⟩,(R (R Z3225 u94 94) u122 122),(R (R Z5360 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5800 u42 42) u106 106),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1322,(R (R (R Z7021 u40 40) u104 104) u122 122),Z1322,Z1322⟩,(R u113 Z2525 113),Z3536⟩,⟨⟨(R u79 Z328 79),(R Z6232 u122 122),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1770,(R (R Z7276 u40 40) u104 104),Z1770,Z1770⟩,(R Z2777 u22 22),Z3814⟩,⟨⟨(R u15 Z621 15),(R (R Z6604 u40 40) u104 104),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1973 u98 98) u104 104),Z7603,(R (R Z1973 u98 98) u104 104),(R (R Z1973 u98 98) u104 104)⟩,(R u127 Z3051 127),Z5129⟩,⟨⟨Z962,(R (R Z6838 u94 94) u122 122),Z962,Z962⟩,⟨Z2329,(R (R (R Z7734 u40 40) u98 98) u104 104),Z2329,Z2329⟩,(R u127 Z3255 127),(R (R Z5389 u22 22) u86 86)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z5858,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1387,(R (R (R Z7111 u28 28) u40 40) u104 104),Z1387,Z1387⟩,(R u49 Z2550 49),Z3598⟩,⟨⟨(R u88 Z385 88),(R (R Z6323 u40 40) u104 104),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R Z1817 u97 97),(R (R Z7350 u94 94) u116 116),(R Z1817 u97 97),(R Z1817 u97 97)⟩,(R u63 Z2808 63),Z3861⟩,⟨⟨(R Z694 u16 16),(R (R (R Z6652 u40 40) u104 104) u122 122),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z2121,(R (R Z7635 u28 28) u94 94),Z2121,Z2121⟩,(R (R Z3119 u116 116) u122 122),(R (R Z5174 u42 42) u106 106)⟩,⟨⟨Z1065,(R (R Z6865 u40 40) u104 104),Z1065,Z1065⟩,⟨Z2362,(R Z7764 u98 98),Z2362,Z2362⟩,(R u63 (R u32 Z3273 32) 63),(R (R Z5413 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5679,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1256 u17 17),(R Z6922 u98 98),(R Z1256 u17 17),(R Z1256 u17 17)⟩,⟨Z2398,(R (R (R Z7822 u40 40) u104 104) u122 122),Z2398,Z2398⟩,Z3397⟩,⟨⟨Z244,(R Z6064 u98 98),Z244,Z244⟩,⟨(R Z1496 u94 94),(R Z7177 u94 94),(R Z1496 u94 94),(R Z1496 u94 94)⟩,(R u20 Z2662 20),Z3666⟩,⟨⟨(R u12 Z471 12),(R Z6476 u28 28),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R Z1893 u33 33),(R Z7442 u94 94),(R Z1893 u33 33),(R Z1893 u33 33)⟩,(R u88 Z2889 88),(R (R (R (R Z4792 u22 22) u42 42) u86 86) u106 106)⟩,⟨⟨(R u79 Z744 79),Z6751,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2240,(R (R Z7684 u28 28) u122 122),Z2240,Z2240⟩,Z3188,(R (R Z5339 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5770 u42 42) u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1293,(R Z6995 u98 98),Z1293,Z1293⟩,⟨Z2492,(R (R Z7850 u116 116) u122 122),Z2492,Z2492⟩,Z3465⟩,⟨⟨Z291,(R Z6186 u28 28),Z291,Z291⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z7243 u94 94),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u113 Z2738 113),Z3759⟩,⟨⟨(R u79 Z551 79),(R Z6548 u98 98),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1933,(R Z7488 u122 122),Z1933,Z1933⟩,(R Z2986 u42 42),(R (R Z5080 u22 22) u86 86)⟩,⟨⟨Z864,(R Z6817 u122 122),Z864,Z864⟩,⟨Z2285,(R (R (R (R Z7715 u40 40) u94 94) u104 104) u116 116),Z2285,Z2285⟩,(R (R Z3229 u94 94) u122 122),(R (R (R (R Z5375 u22 22) u42 42) u86 86) u106 106)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5818 u42 42) u106 106),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z7034 u116 116),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,(R u113 Z2531 113),Z3559⟩,⟨⟨(R u79 Z340 79),(R Z6256 u98 98),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1791 u33 33),(R Z7286 u122 122),(R Z1791 u33 33),(R Z1791 u33 33)⟩,Z2782,Z3823⟩,⟨⟨(R u79 Z648 79),(R (R Z6632 u40 40) u104 104),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z2001 u40 40),(R (R Z7613 u40 40) u104 104),(R Z2001 u40 40),(R Z2001 u40 40)⟩,(R u127 Z3062 127),Z5136⟩,⟨⟨(R (R Z967 u81 81) u84 84),(R Z6842 u98 98),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨Z2339,(R (R (R Z7741 u40 40) u98 98) u104 104),Z2339,Z2339⟩,(R u127 Z3259 127),(R (R Z5396 u22 22) u86 86)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z5978,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1424,(R Z7123 u94 94),Z1424,Z1424⟩,Z2594,Z3615⟩,⟨⟨(R Z401 u104 104),Z6336,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1822,(R (R Z7359 u98 98) u116 116),Z1822,Z1822⟩,Z2829,Z3868⟩,⟨⟨Z706,(R Z6688 u122 122),Z706,Z706⟩,⟨(R (R Z2131 u97 97) u106 106),(R (R (R Z7640 u28 28) u94 94) u116 116),(R (R Z2131 u97 97) u106 106),(R (R Z2131 u97 97) u106 106)⟩,Z3124,Z5190⟩,⟨⟨(R (R Z1074 u81 81) u86 86),(R Z6875 u116 116),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨(R Z2369 u42 42),(R (R Z7769 u40 40) u104 104),(R Z2369 u42 42),(R Z2369 u42 42)⟩,(R u127 Z3293 127),(R (R Z5525 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5704,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1262,(R Z6961 u98 98),Z1262,Z1262⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R (R Z7826 u40 40) u104 104) u122 122),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3418⟩,⟨⟨(R Z268 u22 22),Z6104,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u32 Z1503 32),(R (R Z7195 u40 40) u104 104),(R u32 Z1503 32),(R u32 Z1503 32)⟩,(R u20 Z2667 20),Z3701⟩,⟨⟨(R Z506 u76 76),(R Z6504 u94 94),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1899,(R Z7451 u98 98),Z1899,Z1899⟩,(R u49 Z2920 49),Z4839⟩,⟨⟨(R u79 Z748 79),(R Z6763 u122 122),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u12 Z2249 12),(R (R Z7689 u94 94) u98 98),(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3194,(R (R Z5346 u22 22) u86 86)⟩⟩,⟨⟨⟨Z88,Z5777,Z88,Z88⟩,⟨Z1297,(R (R Z7000 u98 98) u122 122),Z1297,Z1297⟩,(R Z2504 u104 104),Z3493⟩,⟨⟨(R Z297 u86 86),Z6198,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨(R u32 (R (R (R Z1630 u16 16) u24 24) u31 31) 32),(R (R (R Z7250 u40 40) u98 98) u104 104),(R u32 (R (R (R Z1630 u16 16) u24 24) u31 31) 32),(R u32 (R (R (R Z1630 u16 16) u24 24) u31 31) 32)⟩,(R u113 Z2745 113),Z3763⟩,⟨⟨(R Z562 u76 76),(R Z6564 u98 98),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1943,(R Z7583 u94 94),Z1943,Z1943⟩,(R u63 Z3019 63),(R (R Z5084 u22 22) u86 86)⟩,⟨⟨(R (R (R Z912 u81 81) u84 84) u86 86),(R (R Z6826 u28 28) u116 116),(R (R (R Z912 u81 81) u84 84) u86 86),(R (R (R Z912 u81 81) u84 84) u86 86)⟩,⟨(R Z2293 u76 76),(R (R Z7722 u94 94) u122 122),(R Z2293 u76 76),(R Z2293 u76 76)⟩,(R u63 (R Z3247 u31 31) 63),(R (R Z5380 u22 22) u86 86)⟩⟩,⟨⟨⟨Z141,(R (R Z5841 u42 42) u106 106),Z141,Z141⟩,⟨Z1369,Z7048,Z1369,Z1369⟩,(R u49 Z2542 49),Z3575⟩,⟨⟨(R u79 Z346 79),(R (R Z6267 u40 40) u104 104),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1799,(R Z7321 u94 94),Z1799,Z1799⟩,Z2793,Z3832⟩,⟨⟨(R u79 Z659 79),(R (R Z6639 u40 40) u104 104),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z2024 u104 104),(R (R (R Z7617 u40 40) u104 104) u122 122),(R Z2024 u104 104),(R Z2024 u104 104)⟩,Z3079,Z5153⟩,⟨⟨(R u20 Z980 20),(R Z6846 u98 98),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z2344,(R (R (R Z7749 u40 40) u98 98) u104 104),Z2344,Z2344⟩,Z3264,(R (R (R (R Z5400 u22 22) u42 42) u86 86) u106 106)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z5988 u94 94),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R Z7135 u98 98),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,(R u49 Z2598 49),Z3619⟩,⟨⟨(R u1 Z426 1),(R Z6412 u98 98),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1833,(R (R Z7378 u40 40) u104 104),Z1833,Z1833⟩,(R u127 Z2841 127),Z3878⟩,⟨⟨Z715,(R Z6721 u98 98),Z715,Z715⟩,⟨Z2189,(R (R Z7647 u28 28) u98 98),Z2189,Z2189⟩,(R u127 Z3152 127),(R (R (R (R Z5320 u22 22) u42 42) u86 86) u106 106)⟩,⟨⟨(R (R Z1154 u24 24) u31 31),(R Z6880 u122 122),(R (R Z1154 u24 24) u31 31),(R (R Z1154 u24 24) u31 31)⟩,⟨Z2377,(R (R Z7795 u116 116) u122 122),Z2377,Z2377⟩,(R Z3316 u96 96),(R (R Z5552 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z5754 u42 42) u106 106),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1268,(R (R (R Z6975 u28 28) u40 40) u104 104),Z1268,Z1268⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R (R Z7830 u40 40) u104 104) u116 116),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3437⟩,⟨⟨(R Z272 u22 22),(R (R Z6143 u40 40) u104 104),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1510,Z7222,Z1510,Z1510⟩,(R u49 Z2706 49),Z3716⟩,⟨⟨(R Z510 u106 106),(R Z6527 u94 94),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R Z1919 u97 97),(R (R (R Z7471 u40 40) u104 104) u116 116),(R Z1919 u97 97),(R Z1919 u97 97)⟩,(R u113 Z2952 113),(R (R Z4883 u42 42) u106 106)⟩,⟨⟨(R u79 Z753 79),Z6775,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2259,(R (R Z7695 u94 94) u98 98),Z2259,Z2259⟩,Z3201,(R (R Z5354 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5785,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1307,(R (R Z7017 u40 40) u104 104),Z1307,Z1307⟩,(R u49 Z2514 49),Z3512⟩,⟨⟨(R u15 Z309 15),(R (R Z6207 u40 40) u104 104),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1735 u33 33),(R (R Z7272 u40 40) u104 104),(R Z1735 u33 33),(R Z1735 u33 33)⟩,Z2767,Z3773⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),(R (R Z6576 u40 40) u104 104),(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨Z1960,(R (R (R Z7590 u40 40) u98 98) u104 104),Z1960,Z1960⟩,(R u63 Z3037 63),Z5103⟩,⟨⟨Z917,(R Z6834 u94 94),Z917,Z917⟩,⟨Z2314,(R (R Z7727 u94 94) u116 116),Z2314,Z2314⟩,(R u127 Z3251 127),(R (R Z5384 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u20 Z160 20),(R (R Z5846 u42 42) u106 106),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1376,(R Z7097 u98 98),Z1376,Z1376⟩,(R u49 Z2546 49),Z3589⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),(R Z6302 u28 28),(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨(R Z1812 u97 97),(R (R (R Z7336 u28 28) u40 40) u104 104),(R Z1812 u97 97),(R Z1812 u97 97)⟩,(R Z2803 u86 86),Z3848⟩,⟨⟨Z688,(R (R (R Z6644 u40 40) u104 104) u116 116),Z688,Z688⟩,⟨Z2099,Z7628,Z2099,Z2099⟩,(R Z3097 u28 28),(R (R Z5158 u42 42) u106 106)⟩,⟨⟨Z1023,(R Z6855 u122 122),Z1023,Z1023⟩,⟨Z2350,(R (R (R (R Z7753 u40 40) u98 98) u104 104) u122 122),Z2350,Z2350⟩,(R u63 Z3269 63),(R (R Z5405 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z6003 u40 40) u104 104),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1454,(R (R Z7153 u40 40) u104 104),Z1454,Z1454⟩,(R u113 Z2633 113),Z3635⟩,⟨⟨(R u65 Z441 65),(R Z6448 u122 122),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1853,(R Z7392 u116 116),Z1853,Z1853⟩,(R u127 Z2850 127),Z3882⟩,⟨⟨(R Z722 u94 94),Z6726,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z2219,(R (R (R Z7667 u28 28) u40 40) u104 104),Z2219,Z2219⟩,(R u127 Z3163 127),(R (R Z5330 u22 22) u86 86)⟩,⟨⟨(R u88 Z1161 88),Z6888,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2384,(R (R Z7801 u40 40) u104 104),Z2384,Z2384⟩,Z3325,(R (R Z5567 u42 42) u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24041 ok24041)
