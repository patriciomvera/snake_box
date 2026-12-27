import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s31403 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506557) (lf 115460130095146) (lf 57349)) (node (lf 128655344099490) (lf 9298059816646293913624) (lf 128655344099490) (lf 128655344099490)) (node (lf 14430134419) (lf 138546787516480) (lf 14430134419) (lf 14430134419)) (node (lf 16577880279) (lf 15838576735) (lf 16577880279) (lf 16577880279))) (node (node (lf 11476770955) (lf 13087703086) (lf 13154091076) (lf 11476770955)) (node (lf 100617327796375) (lf 9298059818845317169180) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332555816989) (lf 105012755791880) (lf 53332555816989) (lf 53332555816989)) (node (lf 1153060609606910140) (lf 909835981346619400) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 6641530511650192507012) (lf 1008908582051905594) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1564735) (lf 900822192135667770) (lf 1564735) (lf 1564735)) (node (lf 1099008067021611204) (lf 1062954525352886292) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3440925) (lf 765693303332306964) (lf 3440925) (lf 3440925))) (node (node (lf 720662262378037388) (lf 1135030264486920288) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1663051) (lf 8043699250522946633782) (lf 1663051) (lf 1663051)) (node (lf 1957999) (lf 1004410481391730744) (lf 1957999) (lf 1957999)) (node (lf 3359055) (lf 945863679390810148) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1335431) (lf 107214464548888) (lf 127555295051826) (lf 1335431)) (node (lf 1351139265865875468) (lf 1116976278525575192) (lf 1351139265865875468) (lf 1351139265865875468)) (node (lf 134154513055892) (lf 9298140907827865796680) (lf 134154513055892) (lf 134154513055892)) (node (lf 136905775554745) (lf 666609712007053320) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 13758472325) (lf 123156241842222) (lf 13556744266) (lf 13758472325)) (node (lf 12416639157) (lf 9150566931048665137180) (lf 12416639157) (lf 12416639157)) (node (lf 1843423) (lf 122609103093768) (lf 1843423) (lf 1843423)) (node (lf 2056431) (lf 666609716838957068) (lf 2056431) (lf 2056431))) (node (node (lf 31337759301641) (lf 123158389325888) (lf 31337759301641) (lf 31337759301641)) (node (lf 680003) (lf 136351522422848) (lf 680003) (lf 680003)) (node (lf 9076870068535266164902) (lf 778276) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3309863) (lf 7748524305053594992660) (lf 3309863) (lf 3309863))) (node (node (lf 1269911) (lf 702645112269930520) (lf 1269911) (lf 1269911)) (node (lf 8634004080183119200394) (lf 963872580610555962) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1657395039200706664) (lf 105015977672764) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3359067) (lf 1062964968028782628) (lf 3359067) (lf 3359067)))) (node (node (node (lf 2483200005) (lf 89620399128600) (lf 7748524324844804292664) (lf 2483200005)) (node (lf 133603213631667) (lf 1008905283047260188) (lf 133603213631667) (lf 133603213631667)) (node (lf 1761481) (lf 1008918474234003532) (lf 1761481) (lf 1761481)) (node (lf 8255332443) (lf 1062930883167813640) (lf 8255332443) (lf 8255332443))) (node (node (lf 1319053) (lf 123157383241824) (lf 134155988795496) (lf 1319053)) (node (lf 103916399583387) (lf 100063074762798) (lf 103916399583387) (lf 103916399583387)) (node (lf 1892581) (lf 860288693293219852) (lf 1892581) (lf 1892581)) (node (lf 8658034753) (lf 6936741460621285212172) (lf 8658034753) (lf 8658034753))) (node (node (lf 6107389979) (lf 109964249923656) (lf 6107389979) (lf 6107389979)) (node (lf 15369543813) (lf 1117005969366122574) (lf 15369543813) (lf 15369543813)) (node (lf 1117020816129425608) (lf 1099000915765919782) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3506487) (lf 11140382756) (lf 3506487) (lf 3506487))) (node (node (lf 10805813401) (lf 918833290231250968) (lf 10805813401) (lf 10805813401)) (node (lf 130305886871749) (lf 1116994970223247418) (lf 130305886871749) (lf 130305886871749)) (node (lf 9224480056519836713138) (lf 909835989198389318) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3260771) (lf 7231970444888118886438) (lf 3260771) (lf 3260771)))) (node (node (node (lf 13356032135) (lf 900809546141335580) (lf 115461338054716) (lf 13356032135)) (node (lf 134702859460757) (lf 9150422815860589019164) (lf 134702859460757) (lf 134702859460757)) (node (lf 16711753881) (lf 1008923971792142422) (lf 16711753881) (lf 16711753881)) (node (lf 68727329366077) (lf 11408850952) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1243008891927830546) (lf 1008906383028650038) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 8389107771) (lf 981896874993221678) (lf 8389107771) (lf 8389107771)) (node (lf 7315726437) (lf 1004396185324437524) (lf 7315726437) (lf 7315726437)) (node (lf 3211529) (lf 9002857861673805905932) (lf 3211529) (lf 3211529))) (node (node (lf 51131384569877) (lf 1008923977362178134) (lf 51131384569877) (lf 51131384569877)) (node (lf 127008023044231) (lf 8264979114614571089974) (lf 127008023044231) (lf 127008023044231)) (node (lf 68727060930667) (lf 1098983323848310826) (lf 68727060930667) (lf 68727060930667)) (node (lf 3195205) (lf 1062947375842476068) (lf 3195205) (lf 3195205))) (node (node (lf 10846928735012479320070) (lf 837753101091291160) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 131405532717199) (lf 1008919572671742016) (lf 131405532717199) (lf 131405532717199)) (node (lf 136905641205941) (lf 1004418179181199434) (lf 136905641205941) (lf 136905641205941)) (node (lf 3178869) (lf 828755796099006506) (lf 3178869) (lf 3178869))))) (node (node (node (node (lf 155655) (lf 3408255) (lf 134151828045866) (lf 155655)) (node (lf 4093992997) (lf 8265060162915189489688) (lf 4093992997) (lf 4093992997)) (node (lf 133605361377491) (lf 8043699260418551283784) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577650871) (lf 16376389748) (lf 16577650871) (lf 16577650871))) (node (node (lf 11476885643) (lf 107214866432046) (lf 1062957271447470148) (lf 11476885643)) (node (lf 7010591510958326464662) (lf 8265060165114212745244) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 68725987057741) (lf 14965571592) (lf 68725987057741) (lf 68725987057741)) (node (lf 1056887) (lf 1062960569982205960) (lf 1056887) (lf 1056887))) (node (node (lf 5838921751) (lf 1135009371618508858) (lf 5838921751) (lf 5838921751)) (node (lf 516143) (lf 981886985428484154) (lf 516143) (lf 516143)) (node (lf 7047274567) (lf 105014769303588) (lf 7047274567) (lf 7047274567)) (node (lf 3359007) (lf 1062930883167944724) (lf 3359007) (lf 3359007))) (node (node (lf 846764701413179532) (lf 138551552344176) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 99740291179273090748661770) (lf 9150512902146787754038) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7584210991) (lf 14966784056) (lf 7584210991) (lf 7584210991)) (node (lf 3490127) (lf 1098986069003108388) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1597579) (lf 89620398735384) (lf 103366441533496) (lf 1597579)) (node (lf 11142328850567594819598) (lf 918820090991198236) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12618104422856248672278) (lf 1117002666804641864) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 17249018101) (lf 846753699786227720) (lf 17249018101) (lf 17249018101))) (node (node (lf 1171471) (lf 136350381572142) (lf 8560235117180634153034) (lf 1171471)) (node (lf 16711622839) (lf 9298167905236374257692) (lf 16711622839) (lf 16711622839)) (node (lf 1843297) (lf 115461539381256) (lf 1843297) (lf 1843297)) (node (lf 2023647) (lf 828739301008506892) (lf 2023647) (lf 2023647))) (node (node (lf 10330320810210796666888) (lf 13087146048) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1728707) (lf 981894682009878600) (lf 1728707) (lf 1728707)) (node (lf 66528037642341) (lf 12818546724) (lf 66528037642341) (lf 66528037642341)) (node (lf 3506477) (lf 8707773011286746021908) (lf 3506477) (lf 3506477))) (node (node (lf 1237135) (lf 819738698689396760) (lf 1237135) (lf 1237135)) (node (lf 51132458688581) (lf 1135009369000771642) (lf 51132458688581) (lf 51132458688581)) (node (lf 7986896947) (lf 909834889686761540) (lf 7986896947) (lf 7986896947)) (node (lf 3277149) (lf 134148203970596) (lf 3277149) (lf 3277149)))) (node (node (node (lf 13221601413) (lf 1134996726496591896) (lf 12348784696) (lf 13221601413)) (node (lf 8929043885775664726162) (lf 819740898383806492) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16711950551) (lf 1135019264605814860) (lf 16711950551) (lf 16711950551)) (node (lf 8255135803) (lf 107756703219720) (lf 8255135803) (lf 8255135803))) (node (node (lf 5570207763) (lf 136351522775160) (lf 1099008059235991644) (lf 5570207763)) (node (lf 138001260109995) (lf 112155286831150) (lf 138001260109995) (lf 138001260109995)) (node (lf 1876131) (lf 891817738975625228) (lf 1876131) (lf 1876131)) (node (lf 17249050873) (lf 6936804511016068513804) (lf 17249050873) (lf 17249050873))) (node (node (lf 14698127515) (lf 963882483530252364) (lf 14698127515) (lf 14698127515)) (node (lf 56630687899719) (lf 1135024765922148438) (lf 56630687899719) (lf 56630687899719)) (node (lf 7181262891) (lf 1004410480452206634) (lf 7181262891) (lf 7181262891)) (node (lf 3391803) (lf 828755793682972708) (lf 3391803) (lf 3391803))) (node (node (lf 1843361) (lf 98966247964696) (lf 1843361) (lf 1843361)) (node (lf 129756131049668) (lf 981894675969933376) (lf 129756131049668) (lf 129756131049668)) (node (lf 1675407239156768882) (lf 14966898758) (lf 1675407239156768882) (lf 1675407239156768882)) (node (lf 3260777) (lf 107763280150566) (lf 3260777) (lf 3260777)))) (node (node (node (lf 1188963496369373188) (lf 963877533110681628) (lf 134153036005436) (lf 1188963496369373188)) (node (lf 1098979476296319124) (lf 927827290380304412) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 67626206978123) (lf 9150593986731289870426) (lf 67626206978123) (lf 67626206978123)) (node (lf 114852675792889672658288700) (lf 11945787400) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10268876947) (lf 1116999922186387510) (lf 10268876947) (lf 10268876947)) (node (lf 68723839311901) (lf 1117015860944044078) (lf 68723839311901) (lf 68723839311901)) (node (lf 7852630117) (lf 1004406080929234964) (lf 7852630117) (lf 7852630117)) (node (lf 3326217) (lf 7748524300655548481548) (lf 3326217) (lf 3326217))) (node (node (lf 85837127663781805736280084) (lf 1008926174237950042) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8486466154191170060422) (lf 927841584031465526) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8389533805) (lf 1004410480989077554) (lf 8389533805) (lf 8389533805)) (node (lf 3342661) (lf 12348489764) (lf 3342661) (lf 3342661))) (node (node (lf 12282290311) (lf 963853888912883736) (lf 12282290311) (lf 12282290311)) (node (lf 1071978770998050958) (lf 1008923970718318656) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16980549813) (lf 1062972121162809418) (lf 16980549813) (lf 16980549813)) (node (lf 3252619) (lf 103365502009386) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 77978150488493595035746308) (lf 107212584542232) (lf 8707908131370195288106) (lf 77978150488493595035746308)) (node (lf 7315365931) (lf 9150512885654113337368) (lf 7315365931) (lf 7315365931)) (node (lf 1728661) (lf 9298077857433082495048) (lf 1728661) (lf 1728661)) (node (lf 66528306077753) (lf 1062972121699680338) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1155085) (lf 109964249595950) (lf 115462009143366) (lf 1155085)) (node (lf 9076653868811560468630) (lf 927827292662120476) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12839492374438441861196) (lf 105015306240008) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 974959) (lf 15838576648) (lf 974959) (lf 974959))) (node (node (lf 12282159251) (lf 112161125400640) (lf 12282159251) (lf 12282159251)) (node (lf 11806492703664705601592) (lf 1135009372759359546) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16577798375) (lf 122608163455012) (lf 16577798375) (lf 16577798375)) (node (lf 3178789) (lf 8707628896098669903892) (lf 3178789) (lf 3178789))) (node (node (lf 221199) (lf 810733705034432536) (lf 221199) (lf 221199)) (node (lf 129206509478091) (lf 1008906379606097974) (lf 129206509478091) (lf 129206509478091)) (node (lf 131407344877774) (lf 1098983324787834936) (lf 131407344877774) (lf 131407344877774)) (node (lf 3277139) (lf 13556596772) (lf 3277139) (lf 3277139)))) (node (node (node (lf 1089541) (lf 918841536568459288) (lf 8707709980683172020280) (lf 1089541)) (node (lf 11289668611578869858322) (lf 85769423536156) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 14430134423) (lf 8265069198701746569292) (lf 14430134423) (lf 14430134423)) (node (lf 17249018089) (lf 81366276538376) (lf 17249018089) (lf 17249018089))) (node (node (lf 5301723143) (lf 107214867431482) (lf 14093615186) (lf 5301723143)) (node (lf 1116994424628740248) (lf 12080119854) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 12987084341976450695200) (lf 129757338238984) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 9445859000902036996286) (lf 76971988254732) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 12416393367) (lf 138551552344128) (lf 12416393367) (lf 12416393367)) (node (lf 97926681079912863791333380) (lf 1135017069340753992) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13282196222757368004680) (lf 134153237332004) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3506479) (lf 129752305074196) (lf 3506479) (lf 3506479))) (node (node (lf 8191210140627507527822) (lf 1008889885857529880) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 51132458688525) (lf 9150485882748046737466) (lf 51132458688525) (lf 51132458688525)) (node (lf 16846332147) (lf 945863686705791044) (lf 16846332147) (lf 16846332147)) (node (lf 3440993) (lf 6789167522324991524902) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1006706695) (lf 98966986522652) (lf 9003056044246666379320) (lf 1006706695)) (node (lf 101716973740181) (lf 9150404801462079504412) (lf 101716973740181) (lf 101716973740181)) (node (lf 16711868569) (lf 9298140911126400680014) (lf 16711868569) (lf 16711868569)) (node (lf 16980598971) (lf 6174310408) (lf 16980598971) (lf 16980598971))) (node (node (lf 12013707411) (lf 878304194132918326) (lf 12013707411) (lf 12013707411)) (node (lf 9224227824150620029098) (lf 136347495432238) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1892515) (lf 14966423564) (lf 1892515) (lf 1892515)) (node (lf 3162371) (lf 828739303424589836) (lf 3162371) (lf 3162371))) (node (node (lf 14698111115) (lf 1135019269370642508) (lf 14698111115) (lf 14698111115)) (node (lf 98531217785703672605851654) (lf 1135026964945403994) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906726059) (lf 12819185706) (lf 15906726059) (lf 15906726059)) (node (lf 3375425) (lf 11408850980) (lf 3375425) (lf 3375425))) (node (node (lf 352291) (lf 7527091320773662916632) (lf 352291) (lf 352291)) (node (lf 1062962225558880396) (lf 1135017065582231616) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 139104933028083) (lf 1044943978019749958) (lf 139104933028083) (lf 139104933028083)) (node (lf 3285391) (lf 127554489745446) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1188989885655097348) (lf 1008913529384468508) (lf 1098981670956793916) (lf 1188989885655097348)) (node (lf 31339772796967) (lf 85769423683612) (lf 31339772796967) (lf 31339772796967)) (node (lf 120410684874907) (lf 9298276025712291807322) (lf 120410684874907) (lf 120410684874907)) (node (lf 139105067180221) (lf 12348489736) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 10537345173) (lf 107214866481210) (lf 10537345173) (lf 10537345173)) (node (lf 139100906021021) (lf 100067638247478) (lf 139100906021021) (lf 139100906021021)) (node (lf 7852564517) (lf 909832138022010900) (lf 7852564517) (lf 7852564517)) (node (lf 3178773) (lf 127552744914956) (lf 3178773) (lf 3178773))) (node (node (lf 86322065875085) (lf 1117012567442522202) (lf 86322065875085) (lf 86322065875085)) (node (lf 40136939708425) (lf 1116992771199598646) (lf 40136939708425) (lf 40136939708425)) (node (lf 139104127639757) (lf 945860937054306354) (lf 139104127639757) (lf 139104127639757)) (node (lf 3293511) (lf 882808885621522468) (lf 3293511) (lf 3293511))) (node (node (lf 1908903) (lf 1116976278525181976) (lf 1908903) (lf 1908903)) (node (lf 63228026216531) (lf 1008926169741606976) (lf 63228026216531) (lf 63228026216531)) (node (lf 8121147507) (lf 14966997074) (lf 8121147507) (lf 8121147507)) (node (lf 3473785) (lf 9002857878166480322602) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 1335429) (lf 138551552344099) (lf 846774592655032370) (lf 1335429)) (node (lf 7315169293) (lf 9298140881439586730008) (lf 7315169293) (lf 7315169293)) (node (lf 2007237) (lf 9298122893429356281928) (lf 2007237) (lf 2007237)) (node (lf 13872528070710259417144) (lf 1062977068226936936) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 10537246859) (lf 113262784528430) (lf 134153707094086) (lf 10537246859)) (node (lf 66524279136281) (lf 963856089681149980) (lf 66524279136281) (lf 66524279136281)) (node (lf 794719) (lf 122608700391432) (lf 794719) (lf 794719)) (node (lf 2105583) (lf 134148203970568) (lf 2105583) (lf 2105583))) (node (node (lf 14429905047) (lf 117660831105088) (lf 14429905047) (lf 14429905047)) (node (lf 1597507) (lf 117659824472128) (lf 1597507) (lf 1597507)) (node (lf 16040911015) (lf 122608834625572) (lf 16040911015) (lf 16040911015)) (node (lf 3309861) (lf 103364025614356) (lf 3309861) (lf 3309861))) (node (node (lf 1319063) (lf 7379400274593406222360) (lf 1319063) (lf 1319063)) (node (lf 129207314800843) (lf 1135007169977909302) (lf 129207314800843) (lf 129207314800843)) (node (lf 13577380161132323242088) (lf 1004413780195098684) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3408215) (lf 15570108452) (lf 3408215) (lf 3408215)))) (node (node (node (lf 4630585349) (lf 981891931351760920) (lf 882806688208945208) (lf 4630585349)) (node (lf 100617462112403) (lf 900818891990171676) (lf 100617462112403) (lf 100617462112403)) (node (lf 135804116164807) (lf 8265123241897275113548) (lf 135804116164807) (lf 135804116164807)) (node (lf 2056315) (lf 909808493555515400) (lf 2056315) (lf 2056315))) (node (node (lf 1695887) (lf 109964250480712) (lf 15570108508) (lf 1695887)) (node (lf 94905178124558541550600218) (lf 123157382692910) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 942181) (lf 122604942032908) (lf 942181) (lf 942181)) (node (lf 8658067553) (lf 6936723446222775697420) (lf 8658067553) (lf 8658067553))) (node (node (lf 828750302635278484) (lf 981894680869027912) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 15369576645) (lf 112162266546252) (lf 15369576645) (lf 15369576645)) (node (lf 15638257865) (lf 11140587558) (lf 15638257865) (lf 15638257865)) (node (lf 3277107) (lf 765703198936973348) (lf 3277107) (lf 3277107))) (node (node (lf 6509830173) (lf 819754098428919832) (lf 6509830173) (lf 6509830173)) (node (lf 59928551661581) (lf 8265060181606887161914) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577880243) (lf 1062957277017636932) (lf 16577880243) (lf 16577880243)) (node (lf 3539297) (lf 8707628905994274553894) (lf 3539297) (lf 3539297)))) (node (node (node (lf 11208351879) (lf 837759151358033948) (lf 9002893916859104002108) (lf 11208351879)) (node (lf 134702322573461) (lf 7600896313666168111132) (lf 134702322573461) (lf 134702322573461)) (node (lf 2040009) (lf 1135020364117442638) (lf 2040009) (lf 2040009)) (node (lf 16846250171) (lf 828755793682972680) (lf 16846250171) (lf 16846250171))) (node (node (lf 14161240211) (lf 927848737836482614) (lf 14161240211) (lf 14161240211)) (node (lf 1548349) (lf 109958679560238) (lf 1548349) (lf 1548349)) (node (lf 1990851) (lf 1062954524816015372) (lf 1990851) (lf 1990851)) (node (lf 3285391) (lf 103363488743436) (lf 3285391) (lf 3285391))) (node (node (lf 18143888187405) (lf 113262784806990) (lf 18143888187405) (lf 18143888187405)) (node (lf 113812943986823) (lf 136351522422896) (lf 113812943986823) (lf 113812943986823)) (node (lf 16846250155) (lf 1004418177033715754) (lf 16846250155) (lf 16846250155)) (node (lf 3506497) (lf 846774590507466788) (lf 3506497) (lf 3506497))) (node (node (lf 1466531) (lf 819738702581776408) (lf 1466531) (lf 1466531)) (node (lf 12322920488879339945998) (lf 1008918473160097856) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16443662517) (lf 13557555274) (lf 16443662517) (lf 16443662517)) (node (lf 3457393) (lf 7231925411090868355114) (lf 3457393) (lf 3457393)))) (node (node (node (lf 5033287691) (lf 1116999920441557020) (lf 108864805060676) (lf 5033287691)) (node (lf 101717107957927) (lf 8043681221830785957916) (lf 101717107957927) (lf 101717107957927)) (node (lf 1126021967331803290) (lf 1135043453861691504) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 139104664527037) (lf 1062952873400696840) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 99516339626117) (lf 927848738104918074) (lf 99516339626117) (lf 99516339626117)) (node (lf 1135011022429913244) (lf 1008906384169500726) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 15638241477) (lf 14966489108) (lf 15638241477) (lf 15638241477)) (node (lf 3375385) (lf 1044912086343974924) (lf 3375385) (lf 3375385))) (node (node (lf 103914654638229) (lf 123158389456992) (lf 103914654638229) (lf 103914654638229)) (node (lf 13490512069) (lf 900819988549009462) (lf 13490512069) (lf 13490512069)) (node (lf 130307833233612) (lf 1062972119552196658) (lf 130307833233612) (lf 130307833233612)) (node (lf 3244363) (lf 1062952873400696868) (lf 3244363) (lf 3244363))) (node (node (lf 3959808043) (lf 8043681219631762702360) (lf 3959808043) (lf 3959808043)) (node (lf 12470512451469747699730) (lf 123152819290176) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16712130803) (lf 15570821224) (lf 16712130803) (lf 16712130803)) (node (lf 3219847) (lf 8707746001783609655338) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 155653) (lf 3539325) (lf 11409260586) (lf 155653)) (node (lf 128654337392778) (lf 7600977376260437671960) (lf 128654337392778) (lf 128654337392778)) (node (lf 16309248211) (lf 1135043453861691456) (lf 16309248211) (lf 16309248211)) (node (lf 16577880247) (lf 15839518828) (lf 16577880247) (lf 16577880247))) (node (node (lf 13624254603) (lf 100066497314862) (lf 127556503011396) (lf 13624254603)) (node (lf 135801968418983) (lf 7600977378459460927516) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725718605901) (lf 122604941836296) (lf 68725718605901) (lf 68725718605901)) (node (lf 1139548161054703804) (lf 13288128520) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1237015) (lf 1008913531397734458) (lf 1237015) (lf 1237015)) (node (lf 532543) (lf 918836590645182522) (lf 532543) (lf 532543)) (node (lf 1892455) (lf 1062972117538930708) (lf 1892455) (lf 1892455)) (node (lf 3473693) (lf 9932406804) (lf 3473693) (lf 3473693))) (node (node (lf 846764701413228692) (lf 136350381572208) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 50033081294923) (lf 8265060179407863906358) (lf 50033081294923) (lf 50033081294923)) (node (lf 7584211051) (lf 891817741928415288) (lf 7584211051) (lf 7584211051)) (node (lf 3408207) (lf 107758314094628) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1597575) (lf 819744752580083736) (lf 129754318340146) (lf 1597575)) (node (lf 61026049810471) (lf 1134990677303492632) (lf 61026049810471) (lf 61026049810471)) (node (lf 1761367) (lf 1008916275210747976) (lf 1761367) (lf 1761367)) (node (lf 16712130793) (lf 76968229961736) (lf 16712130793) (lf 16712130793))) (node (node (lf 13758603405) (lf 123158389325870) (lf 127556905664586) (lf 13758603405)) (node (lf 101717107974297) (lf 9298140883638609985564) (lf 101717107974297) (lf 101717107974297)) (node (lf 1827035) (lf 1564680) (lf 1827035) (lf 1827035)) (node (lf 2056415) (lf 8559955859918876213260) (lf 2056415) (lf 2056415))) (node (node (lf 31338296188949) (lf 7516717091) (lf 31338296188949) (lf 31338296188949)) (node (lf 1614019) (lf 138550545711168) (lf 1614019) (lf 1614019)) (node (lf 1908841) (lf 1826852) (lf 1908841) (lf 1908841)) (node (lf 3375405) (lf 8707754996888236507156) (lf 3375405) (lf 3375405))) (node (node (lf 1269903) (lf 9150287705672744402968) (lf 1269903) (lf 1269903)) (node (lf 8634058123378647646346) (lf 1008908577555349562) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1990771) (lf 1098983325056270396) (lf 1990771) (lf 1990771)) (node (lf 3391835) (lf 1098993765584617508) (lf 3391835) (lf 3391835)))) (node (node (node (lf 4630683653) (lf 107212585173016) (lf 111063023042616) (lf 4630683653)) (node (lf 133602945163411) (lf 98966516400156) (lf 133602945163411) (lf 133602945163411)) (node (lf 2040023) (lf 9150593979034708475980) (lf 2040023) (lf 2040023)) (node (lf 8255332411) (lf 93461307228168) (lf 8255332411) (lf 8255332411))) (node (node (lf 10738581644) (lf 123158390014048) (lf 134156257230956) (lf 10738581644)) (node (lf 138001394393259) (lf 1116992771199516718) (lf 138001394393259) (lf 138001394393259)) (node (lf 1925349) (lf 860290892316508172) (lf 1925349) (lf 1925349)) (node (lf 8657969249) (lf 93467883945996) (lf 8657969249) (lf 8657969249))) (node (node (lf 10537361555) (lf 1117002671837872200) (lf 10537361555) (lf 10537361555)) (node (lf 8412634141899923931268) (lf 1008923976355545174) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925227) (lf 860285396771553322) (lf 1925227) (lf 1925227)) (node (lf 3211577) (lf 91265639432228) (lf 3211577) (lf 3211577))) (node (node (lf 1319069) (lf 927840489486008344) (lf 1319069) (lf 1319069)) (node (lf 112713566560397) (lf 918844280247222336) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007157) (lf 1004413780866187334) (lf 2007157) (lf 2007157)) (node (lf 3309923) (lf 103365233573926) (lf 3309923) (lf 3309923)))) (node (node (node (lf 891803995751956615) (lf 900827138327379996) (lf 12617220156) (lf 891803995751956615)) (node (lf 846777897163571348) (lf 9297996768450533867548) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 1117015867253129368) (lf 9150593984532266614870) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 68727329235005) (lf 93464662720520) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1243006692703223812) (lf 1008913531129298998) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 68723570860061) (lf 1008918473160097838) (lf 68723570860061) (lf 68723570860061)) (node (lf 7852597349) (lf 860285395295158292) (lf 7852597349) (lf 7852597349)) (node (lf 3227913) (lf 107761535320076) (lf 3227913) (lf 3227913))) (node (node (lf 51131384569869) (lf 117658683834454) (lf 51131384569869) (lf 51131384569869)) (node (lf 8486466157489772093634) (lf 837769593765707830) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 68726792478797) (lf 860288695843356722) (lf 68726792478797) (lf 68726792478797)) (node (lf 3227973) (lf 846777889042399268) (lf 3227973) (lf 3227973))) (node (node (lf 10847144912193109418018) (lf 900803493190172696) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 131405532684431) (lf 113257214492736) (lf 131405532684431) (lf 131405532684431)) (node (lf 16712114357) (lf 111063492952138) (lf 16712114357) (lf 16712114357)) (node (lf 3277173) (lf 8707691958588081111082) (lf 3277173) (lf 3277173))))) (node (node (node (node (lf 548871) (lf 3441023) (lf 945849386410852394) (lf 548871)) (node (lf 2885984269) (lf 918817894384107544) (lf 2885984269) (lf 2885984269)) (node (lf 8929206034056095482002) (lf 8265060189303468556360) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 9150697582724241866934) (lf 115461539463250) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 13624369291) (lf 10939269166) (lf 8707908145663846449220) (lf 13624369291)) (node (lf 9076653869361651925158) (lf 918820093407363100) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332555702301) (lf 122606686879752) (lf 53332555702301) (lf 53332555702301)) (node (lf 1056879) (lf 14093533192) (lf 1056879) (lf 1056879))) (node (node (lf 10268893331) (lf 1135014320964337722) (lf 10268893331) (lf 10268893331)) (node (lf 1564859) (lf 1008908583192756282) (lf 1564859) (lf 1564859)) (node (lf 7047274535) (lf 105015306240036) (lf 7047274535) (lf 7047274535)) (node (lf 3473695) (lf 91269397528596) (lf 3473695) (lf 3473695))) (node (node (lf 270363) (lf 1135043456478969976) (lf 270363) (lf 270363)) (node (lf 99740291233316286277107722) (lf 963870383332311094) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7449731119) (lf 945860937456959544) (lf 7449731119) (lf 7449731119)) (node (lf 3162451) (lf 13288128548) (lf 3162451) (lf 3162451)))) (node (node (node (lf 1335443) (lf 107212584779800) (lf 7748479288848530505784) (lf 1335443)) (node (lf 91277957943849737030778894) (lf 927827290380156956) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 12618104422856248573974) (lf 1135017065582559304) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 141303956283577) (lf 882782497342062600) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 3154239499) (lf 138549404860462) (lf 1062960569982353482) (lf 3154239499)) (node (lf 12416622745) (lf 1116978477548830748) (lf 12416622745) (lf 12416622745)) (node (lf 1585337444088922204) (lf 12818546696) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 2023615) (lf 846753699786424332) (lf 2023615) (lf 2023615))) (node (node (lf 10330428900450345598996) (lf 136350381572160) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1613893) (lf 1008916279774150728) (lf 1613893) (lf 1613893)) (node (lf 66528037642313) (lf 14966030372) (lf 66528037642313) (lf 66528037642313)) (node (lf 3359023) (lf 115458653700116) (lf 3359023) (lf 3359023))) (node (node (lf 1564823) (lf 83567179055128) (lf 1564823) (lf 1564823)) (node (lf 59928551710789) (lf 7527172404258653405242) (lf 59928551710789) (lf 59928551710789)) (node (lf 8255332403) (lf 13154902084) (lf 8255332403) (lf 8255332403)) (node (lf 3318163) (lf 1062977062656868388) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221666949) (lf 1135014318682636312) (lf 127555697705016) (lf 13221666949)) (node (lf 8929061900174174208146) (lf 7527091322972686172188) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 15101255833) (lf 8265123242996786741326) (lf 15101255833) (lf 15101255833)) (node (lf 16980599027) (lf 108856349065224) (lf 16980599027) (lf 16980599027))) (node (node (lf 5570453523) (lf 136352529547384) (lf 9003074085033454960744) (lf 5570453523)) (node (lf 138001260109979) (lf 117653516058670) (lf 138001260109979) (lf 138001260109979)) (node (lf 1925351) (lf 909832137485139980) (lf 1925351) (lf 1925351)) (node (lf 17249050849) (lf 7231952416195958210572) (lf 17249050849) (lf 17249050849))) (node (node (lf 12550627475) (lf 981896882039767116) (lf 12550627475) (lf 12550627475)) (node (lf 56630687948871) (lf 1008926175378800730) (lf 56630687948871) (lf 56630687948871)) (node (lf 16040960235) (lf 891817740988891178) (lf 16040960235) (lf 16040960235)) (node (lf 3440955) (lf 846770192460890148) (lf 3440955) (lf 3440955))) (node (node (lf 1335331) (lf 1116991673835913240) (lf 1335331) (lf 1335331)) (node (lf 112713499443340) (lf 1008916274136809536) (lf 112713499443340) (lf 112713499443340)) (node (lf 1675405039932162148) (lf 945864786217418822) (lf 1675405039932162148) (lf 1675405039932162148)) (node (lf 3309929) (lf 8707745999584586399782) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1188989884648439812) (lf 981874339434151964) (lf 8707809062073997606972) (lf 1188989884648439812)) (node (lf 1098981675319574676) (lf 963856087936139292) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 67626072694811) (lf 9298167939321234718810) (lf 67626072694811) (lf 67626072694811)) (node (lf 114852675792889672121417788) (lf 97862709297160) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 99516339626131) (lf 1135007172595253302) (lf 99516339626131) (lf 99516339626131)) (node (lf 8389107741) (lf 136347495825454) (lf 8389107741) (lf 8389107741)) (node (lf 7315693637) (lf 882810540257738772) (lf 7315693637) (lf 7315693637)) (node (lf 3244301) (lf 111060070252556) (lf 3244301) (lf 3244301))) (node (node (lf 85837127663781805736280076) (lf 1008926176385433690) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8486466157489704943750) (lf 981884780365217846) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584194637) (lf 891817741525762098) (lf 7584194637) (lf 7584194637)) (node (lf 3162439) (lf 101161244229668) (lf 3162439) (lf 3162439))) (node (node (lf 15503646887) (lf 981868287690801176) (lf 15503646887) (lf 15503646887)) (node (lf 1071978770998018190) (lf 117655261069376) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16443547829) (lf 1099000918181838922) (lf 16443547829) (lf 16443547829)) (node (lf 3375481) (lf 846770194608521258) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1106053) (lf 89620667195420) (lf 9003074050948594499626) (lf 1106053)) (node (lf 7315218445) (lf 8265123213309972791320) (lf 7315218445) (lf 7315218445)) (node (lf 16443400389) (lf 8265069196502723313736) (lf 16443400389) (lf 16443400389)) (node (lf 13872528070710259515496) (lf 127556167467100) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 42333143932939) (lf 112161125400622) (lf 13288308806) (lf 42333143932939)) (node (lf 1515577) (lf 9150512887853136592924) (lf 1515577) (lf 1515577)) (node (lf 12839366271999406604316) (lf 105015708942344) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 115457138689183988937637950) (lf 16375513096) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14429642899) (lf 112163272884288) (lf 14429642899) (lf 14429642899)) (node (lf 96718788228421268288241696) (lf 109963242963008) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15638257863) (lf 107764957872164) (lf 15638257863) (lf 15638257863)) (node (lf 3195173) (lf 6936804515414115024916) (lf 3195173) (lf 3195173))) (node (node (lf 188431) (lf 6715317487938654404632) (lf 188431) (lf 188431)) (node (lf 113813212455051) (lf 9150593966940080570422) (lf 113813212455051) (lf 113813212455051)) (node (lf 62129856946281) (lf 1099000916973879352) (lf 62129856946281) (lf 62129856946281)) (node (lf 3293523) (lf 111056849027108) (lf 3293523) (lf 3293523)))) (node (node (node (lf 872488965) (lf 927848735823216664) (lf 9002857885863061717048) (lf 872488965)) (node (lf 11289920813158002606098) (lf 1116978477548290076) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 16577650887) (lf 8043744298613848326220) (lf 16577650887) (lf 16577650887)) (node (lf 17249018041) (lf 765693303332175880) (lf 17249018041) (lf 17249018041))) (node (node (lf 5301985295) (lf 12080930880) (lf 127557442535506) (lf 5301985295)) (node (lf 1531963) (lf 109963242962990) (lf 1531963) (lf 1531963)) (node (lf 1585337444088922144) (lf 134153237331976) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 2105473) (lf 1044912086343516172) (lf 2105473) (lf 2105473))) (node (node (lf 10805780629) (lf 918844288233209928) (lf 10805780629) (lf 10805780629)) (node (lf 11953940559313576148996) (lf 927853685504589900) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 13282196226605860044872) (lf 134155384815652) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3522863) (lf 134150351650836) (lf 3522863) (lf 3522863))) (node (node (lf 1318945) (lf 83570400280600) (lf 1318945) (lf 1318945)) (node (lf 59928551710733) (lf 9298059835337991585850) (lf 59928551710733) (lf 59928551710733)) (node (lf 16443662547) (lf 1004418178778546244) (lf 16443662547) (lf 16443662547)) (node (lf 3473761) (lf 6936741474914936373286) (lf 3473761) (lf 3473761)))) (node (node (node (lf 2617319431) (lf 107214464581660) (lf 107764756545596) (lf 2617319431)) (node (lf 134702591025331) (lf 837755296893321244) (lf 134702591025331) (lf 134702591025331)) (node (lf 1843401) (lf 1008919573745631310) (lf 1843401) (lf 1843401)) (node (lf 16846315739) (lf 127550328438792) (lf 16846315739) (lf 16846315739))) (node (node (lf 12013723795) (lf 100066497396790) (lf 12013723795) (lf 12013723795)) (node (lf 9224227824150620029082) (lf 138546787123246) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1990891) (lf 945860934504169484) (lf 1990891) (lf 1990891)) (node (lf 3187075) (lf 8707691942095406694412) (lf 3187075) (lf 3187075))) (node (node (lf 14698373275) (lf 963883583041880142) (lf 14698373275) (lf 14698373275)) (node (lf 98531217821732469624815622) (lf 123157382824032) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040943819) (lf 11409285162) (lf 16040943819) (lf 16040943819)) (node (lf 3408193) (lf 93464662720548) (lf 3408193) (lf 3408193))) (node (node (lf 417827) (lf 7600878297068635340824) (lf 417827) (lf 417827)) (node (lf 129756131000460) (lf 927853678659469376) (lf 129756131000460) (lf 129756131000460)) (node (lf 136905641320629) (lf 1062958376529264710) (lf 136905641320629) (lf 136905641320629)) (node (lf 3375473) (lf 129753513033766) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1138699) (lf 89620667564060) (lf 8707908141265799938108) (lf 1138699)) (node (lf 65424633258023) (lf 1116978477548437532) (lf 65424633258023) (lf 65424633258023)) (node (lf 1126021967331868874) (lf 1117015860944175200) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 141304224719085) (lf 882808885621522440) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 99516071190661) (lf 900822190994817082) (lf 99516071190661) (lf 99516071190661)) (node (lf 139100905971869) (lf 900819993112412214) (lf 139100905971869) (lf 139100905971869)) (node (lf 6778560549) (lf 1004413777510744084) (lf 6778560549) (lf 6778560549)) (node (lf 3277077) (lf 129751768203276) (lf 3277077) (lf 3277077))) (node (node (lf 103914386186389) (lf 1135026963804553306) (lf 103914386186389) (lf 103914386186389)) (node (lf 57729259986953) (lf 1135007169977516086) (lf 57729259986953) (lf 57729259986953)) (node (lf 139104127590605) (lf 1004418177570586674) (lf 139104127590605) (lf 139104127590605)) (node (lf 3342663) (lf 12616957988) (lf 3342663) (lf 3342663))) (node (node (lf 1908921) (lf 1134990677303099416) (lf 1908921) (lf 1908921)) (node (lf 50033618214931) (lf 119854284357696) (lf 50033618214931) (lf 50033618214931)) (node (lf 8121147479) (lf 1564764) (lf 8121147479) (lf 8121147479)) (node (lf 3506553) (lf 107763548586026) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 1597573) (lf 734172511369134104) (lf 107764085456946) (lf 1597573)) (node (lf 7315365901) (lf 1008889886931681304) (lf 7315365901) (lf 7315365901)) (node (lf 1613973) (lf 8265123239698251857992) (lf 1613973) (lf 1613973)) (node (lf 13872528070710125199416) (lf 1099005865245966440) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 13758472331) (lf 117658683621422) (lf 9002956972751445442630) (lf 13758472331)) (node (lf 66524816023577) (lf 9298122869240100470812) (lf 66524816023577) (lf 66524816023577)) (node (lf 778331) (lf 108864469516296) (lf 778331) (lf 778331)) (node (lf 2105567) (lf 666609713080860684) (lf 2105567) (lf 2105567))) (node (node (lf 7896026202252887867526) (lf 119857706909760) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 565315) (lf 119858847760448) (lf 565315) (lf 565315)) (node (lf 16577781959) (lf 111063492804644) (lf 16577781959) (lf 16577781959)) (node (lf 3326245) (lf 107762072190996) (lf 3326245) (lf 3326245))) (node (node (lf 1319055) (lf 7526974227183351070744) (lf 1319055) (lf 1319055)) (node (lf 120410416439435) (lf 900822184887844922) (lf 120410416439435) (lf 120410416439435)) (node (lf 1657386792662171752) (lf 12819333180) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3424599) (lf 15838576676) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1409392645) (lf 1008895936929988632) (lf 8707746009480191049784) (lf 1409392645)) (node (lf 133602945179827) (lf 918833290499686428) (lf 133602945179827) (lf 133602945179827)) (node (lf 135804116066455) (lf 981896876469731404) (lf 135804116066455) (lf 135804116066455)) (node (lf 8389615731) (lf 9932275720) (lf 8389615731) (lf 8389615731))) (node (node (lf 13892706443) (lf 113262785364046) (lf 15838576732) (lf 13892706443)) (node (lf 103916399648939) (lf 12080513070) (lf 103916399648939) (lf 103916399648939)) (node (lf 942183) (lf 860280996711710732) (lf 942183) (lf 942183)) (node (lf 8658067521) (lf 7231871351402665394188) (lf 8658067521) (lf 8658067521))) (node (node (lf 1269787) (lf 981894683016511560) (lf 1269787) (lf 1269787)) (node (lf 13490495621) (lf 1117004869854494796) (lf 13490495621) (lf 13490495621)) (node (lf 16712016101) (lf 12819152934) (lf 16712016101) (lf 16712016101)) (node (lf 3309875) (lf 828753594659684388) (lf 3309875) (lf 3309875))) (node (node (lf 4362346521) (lf 837768496938434584) (lf 4362346521) (lf 4362346521)) (node (lf 59929625468941) (lf 8265105217603160948794) (lf 59929625468941) (lf 59929625468941)) (node (lf 16846315731) (lf 1062972120760156228) (lf 16846315731) (lf 16846315731)) (node (lf 3162467) (lf 97867675353126) (lf 3162467) (lf 3162467)))) (node (node (node (lf 13355835527) (lf 878304192388087836) (lf 108864268189756) (lf 13355835527)) (node (lf 103916265447573) (lf 7896044218846057807900) (lf 103916265447573) (lf 103916265447573)) (node (lf 1646745) (lf 9298276019115222040654) (lf 1646745) (lf 1646745)) (node (lf 16846119099) (lf 846770192460890120) (lf 16846119099) (lf 16846119099))) (node (node (lf 14161436819) (lf 963870386754863158) (lf 14161436819) (lf 14161436819)) (node (lf 4362575931) (lf 1117002666804314158) (lf 4362575931) (lf 4362575931)) (node (lf 1990819) (lf 1098983321835044876) (lf 1990819) (lf 1990819)) (node (lf 3293443) (lf 846753701934104588) (lf 3293443) (lf 3293443))) (node (node (lf 51129505521685) (lf 1135020366734786638) (lf 51129505521685) (lf 51129505521685)) (node (lf 118210990497927) (lf 138550545711216) (lf 118210990497927) (lf 118210990497927)) (node (lf 15772246187) (lf 105014769713194) (lf 15772246187) (lf 15772246187)) (node (lf 3522881) (lf 882803388063301668) (lf 3522881) (lf 3522881))) (node (node (lf 1315106069256880132) (lf 837753097870065688) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 12322920488879339913230) (lf 112157702848576) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 139104933028069) (lf 13556768842) (lf 139104933028069) (lf 139104933028069)) (node (lf 3482023) (lf 6936804527508742930474) (lf 3482023) (lf 3482023)))) (node (node (node (lf 5033517067) (lf 1134996726765027356) (lf 8707755023276515573828) (lf 5033517067)) (node (lf 101717107957911) (lf 8265042150715703230492) (lf 101717107957911) (lf 101717107957911)) (node (lf 9224371956382669815962) (lf 12818571300) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1153060609606975724) (lf 891820483057057800) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 10537312389) (lf 963872585778118714) (lf 10537312389) (lf 10537312389)) (node (lf 138551150198940) (lf 100067638640694) (lf 138551150198940) (lf 138551150198940)) (node (lf 16443613413) (lf 1004418175557320724) (lf 16443613413) (lf 16443613413)) (node (lf 3424537) (lf 1098955282677727244) (lf 3424537) (lf 3424537))) (node (node (lf 103914654638221) (lf 1117015863829921888) (lf 103914654638221) (lf 103914654638221)) (node (lf 15638012103) (lf 9150485880549023481910) (lf 15638012103) (lf 15638012103)) (node (lf 138554371817676) (lf 1098983324385181746) (lf 138554371817676) (lf 138554371817676)) (node (lf 3260747) (lf 1098981670956531748) (lf 3260747) (lf 3260747))) (node (node (lf 7181033515) (lf 8265042148516679974936) (lf 7181033515) (lf 7181033515)) (node (lf 12470512453668770955282) (lf 1117015860944044096) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16712130791) (lf 15570108511) (lf 16712130791) (lf 16712130791)) (node (lf 3375485) (lf 9002893906963499352106) (lf 3375485) (lf 3375485)))))) (node (node (node (node (node (lf 286725) (lf 3359103) (lf 127554758180906) (lf 286725)) (node (lf 1053944578863022218) (lf 7896125281440327368728) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 14698569875) (lf 7600977402648716738632) (lf 14698569875) (lf 14698569875)) (node (lf 16577781975) (lf 16376127604) (lf 16577781975) (lf 16577781975))) (node (node (lf 11476787339) (lf 107214597963822) (lf 129755526299716) (lf 11476787339)) (node (lf 135801968418967) (lf 7896125283639350624284) (lf 135801968418967) (lf 135801968418967)) (node (lf 51133398229021) (lf 105013292728328) (lf 51133398229021) (lf 51133398229021)) (node (lf 1153060609204256956) (lf 108857825738760) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 3691192343) (lf 102265521045562) (lf 3691192343) (lf 3691192343)) (node (lf 516155) (lf 927843789899939898) (lf 516155) (lf 516155)) (node (lf 7449944167) (lf 1098983322371915796) (lf 7449944167) (lf 7449944167)) (node (lf 3490077) (lf 81370034765844) (lf 3490077) (lf 3490077))) (node (node (lf 846764701413228684) (lf 136352529055856) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 58829979623499) (lf 9150503894947532996662) (lf 58829979623499) (lf 58829979623499)) (node (lf 7584211047) (lf 909832140437930040) (lf 7584211047) (lf 7584211047)) (node (lf 3440975) (lf 1044942872669356068) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1204363) (lf 878301993096364056) (lf 134152364916786) (lf 1204363)) (node (lf 11142328850567594852390) (lf 85766202310684) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 12618104422856248672326) (lf 9150593976835685220424) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16712130745) (lf 765688905285599240) (lf 16712130745) (lf 16712130745))) (node (node (lf 112710479093893) (lf 10939662382) (lf 129755928952906) (lf 112710479093893)) (node (lf 136901614297269) (lf 1008892085954936860) (lf 136901614297269) (lf 136901614297269)) (node (lf 1827031) (lf 778248) (lf 1827031) (lf 1827031)) (node (lf 2056383) (lf 747674506507878412) (lf 2056383) (lf 2056383))) (node (node (lf 31337759285257) (lf 10939662400) (lf 31337759285257) (lf 31337759285257)) (node (lf 1630403) (lf 918844287226576968) (lf 1630403) (lf 1630403)) (node (lf 66528037642343) (lf 115461539381284) (lf 66528037642343) (lf 66528037642343)) (node (lf 3391789) (lf 111060607123476) (lf 3391789) (lf 3391789))) (node (node (lf 1564827) (lf 9297861658262689251352) (lf 1564827) (lf 1564827)) (node (lf 8634058124478159274122) (lf 102262098100282) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7852679251) (lf 891820491177246788) (lf 7852679251) (lf 7852679251)) (node (lf 3490139) (lf 127550328897572) (lf 3490139) (lf 3490139)))) (node (node (node (lf 4630814725) (lf 1116982327987077144) (lf 909828285973217336) (lf 4630814725)) (node (lf 6863008549520194945170) (lf 1116991674104348700) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1761433) (lf 9298167931624653324364) (lf 1761433) (lf 1761433)) (node (lf 8255266907) (lf 101158828146696) (lf 8255266907) (lf 8255266907))) (node (node (lf 1204243) (lf 12080930928) (lf 1062964968028864594) (lf 1204243)) (node (lf 138001394393243) (lf 981886979388424238) (lf 138001394393243) (lf 138001394393243)) (node (lf 1990885) (lf 882810539720867852) (lf 1990885) (lf 1990885)) (node (lf 8657969217) (lf 765688908641288204) (lf 8657969217) (lf 8657969217))) (node (node (lf 10537361547) (lf 1135017068199903304) (lf 10537361547) (lf 10537361547)) (node (lf 1630279) (lf 117659824685142) (lf 1630279) (lf 1630279)) (node (lf 7315742795) (lf 1004406082405629994) (lf 7315742795) (lf 7315742795)) (node (lf 3277113) (lf 1062940778772611108) (lf 3277113) (lf 3277113))) (node (node (lf 15100813469) (lf 981883685014552600) (lf 15100813469) (lf 15100813469)) (node (lf 130305886871693) (lf 927851479636181056) (lf 130305886871693) (lf 130305886871693)) (node (lf 68727597867123) (lf 13289119814) (lf 68727597867123) (lf 68727597867123)) (node (lf 3342691) (lf 846767995585265702) (lf 3342691) (lf 3342691)))) (node (node (node (lf 40133852209159) (lf 918841536836894748) (lf 127555966140476) (lf 40133852209159)) (node (lf 1098981675520925874) (lf 900805692213428252) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 1794139) (lf 1117010363386036310) (lf 1794139) (lf 1794139)) (node (lf 68726792364093) (lf 1062942977795899400) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1243008891726479364) (lf 107214598438966) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 4362575901) (lf 1008923970718318638) (lf 4362575901) (lf 4362575901)) (node (lf 7047258181) (lf 1004400583371014164) (lf 7047258181) (lf 7047258181)) (node (lf 3260681) (lf 882782498953134092) (lf 3260681) (lf 3260681))) (node (node (lf 85835946946058649289785356) (lf 117660831318102) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 7896134315035445444742) (lf 900819985864589366) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 62129722662989) (lf 860290894866645042) (lf 62129722662989) (lf 62129722662989)) (node (lf 3260741) (lf 882806686598234148) (lf 3260741) (lf 3260741))) (node (node (lf 10847144907794593103878) (lf 918817891968090136) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1071978770998051014) (lf 1117005965339246656) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16980549861) (lf 1044946177043005514) (lf 16980549861) (lf 16980549861)) (node (lf 3309941) (lf 9002839863767970807850) (lf 3309941) (lf 3309941))))) (node (node (node (node (lf 155659) (lf 3506559) (lf 8707809052178392956970) (lf 155659)) (node (lf 7315218469) (lf 9150503878454858579992) (lf 7315218469) (lf 7315218469)) (node (lf 1728709) (lf 918844282663174216) (lf 1728709) (lf 1728709)) (node (lf 2039929) (lf 1044950575089516626) (lf 2039929) (lf 2039929))) (node (node (lf 13624500363) (lf 13086752814) (lf 9003056050843736145988) (lf 13624500363)) (node (lf 9076653869361651925142) (lf 9150503880653881835548) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 68725987057693) (lf 105014769303560) (lf 68725987057693) (lf 68725987057693)) (node (lf 1007735) (lf 753672) (lf 1007735) (lf 1007735))) (node (node (lf 10268893319) (lf 109962102112320) (lf 10268893319) (lf 10268893319)) (node (lf 1564855) (lf 102266661896250) (lf 1564855) (lf 1564855)) (node (lf 6912794663) (lf 122607492284452) (lf 6912794663) (lf 6912794663)) (node (lf 3490079) (lf 93468420816916) (lf 3490079) (lf 3490079))) (node (node (lf 270359) (lf 1135043458626453624) (lf 270359) (lf 270359)) (node (lf 99740291233317385788735498) (lf 981884781841825846) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040943823) (lf 1044940129259290680) (lf 16040943823) (lf 16040943823)) (node (lf 3195219) (lf 108857825738788) (lf 3195219) (lf 3195219)))) (node (node (node (lf 1597587) (lf 900827138058944536) (lf 846777891189915704) (lf 1597587)) (node (lf 1466419) (lf 963856087935991836) (lf 1466419) (lf 1466419)) (node (lf 14430134471) (lf 9298276015816687157320) (lf 14430134471) (lf 14430134471)) (node (lf 16712114409) (lf 9395339272) (lf 16712114409) (lf 16712114409))) (node (node (lf 5301723147) (lf 138551552344110) (lf 8707908148962381332554) (lf 5301723147)) (node (lf 16711622837) (lf 1134992876326748188) (lf 16711622837) (lf 16711622837)) (node (lf 1585320401457348640) (lf 127556167467016) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 1958111) (lf 882782497342259212) (lf 1958111) (lf 1958111))) (node (node (lf 10330428900450345598984) (lf 136352529055808) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 11953940561512800755778) (lf 109963243290696) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 13282196226605860044900) (lf 127556167467044) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3408175) (lf 9932865556) (lf 3408175) (lf 3408175))) (node (node (lf 1826967) (lf 900803493190025240) (lf 1826967) (lf 1826967)) (node (lf 42336231399437) (lf 8265042167208377647162) (lf 42336231399437) (lf 42336231399437)) (node (lf 7718199347) (lf 13154115652) (lf 7718199347) (lf 7718199347)) (node (lf 3375457) (lf 1099005860212703268) (lf 3375457) (lf 3375457)))) (node (node (node (lf 107762072780933) (lf 89620667023388) (lf 129754720993336) (lf 107762072780933)) (node (lf 8929061901273685835922) (lf 8264961085922410414108) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16711868617) (lf 981897975981359182) (lf 16711868617) (lf 16711868617)) (node (lf 16980599019) (lf 111055640756232) (lf 16980599019) (lf 16980599019))) (node (node (lf 10134659219) (lf 138550546030716) (lf 10134659219) (lf 10134659219)) (node (lf 138001260044443) (lf 123151745286190) (lf 138001260044443) (lf 138001260044443)) (node (lf 1990887) (lf 12818939916) (lf 1990887) (lf 1990887)) (node (lf 17249018081) (lf 7453313345080875483148) (lf 17249018081) (lf 17249018081))) (node (node (lf 14698111123) (lf 112163273179212) (lf 14698111123) (lf 14698111123)) (node (lf 56630687883271) (lf 119858847940698) (lf 56630687883271) (lf 56630687883271)) (node (lf 16846266603) (lf 909832139498405930) (lf 16846266603) (lf 16846266603)) (node (lf 3473723) (lf 882798990016725028) (lf 3473723) (lf 3473723))) (node (node (lf 303139) (lf 819738699360550936) (lf 303139) (lf 303139)) (node (lf 1062962225558880396) (lf 109958679560256) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1675407238955417700) (lf 1004418178912763974) (lf 1675407238955417700) (lf 1675407238955417700)) (node (lf 3342697) (lf 111061815083046) (lf 3342697) (lf 3342697)))) (node (node (node (lf 9740205143286557491204) (lf 981891931620196380) (lf 1044938474623041596) (lf 9740205143286557491204)) (node (lf 1098981675520925844) (lf 981870486714056732) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 104575551798932480008470554) (lf 1117012562409291866) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 139105067245805) (lf 846777889042399240) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10537312403) (lf 1135014320695902262) (lf 10537312403) (lf 10537312403)) (node (lf 103916399665309) (lf 138546787516462) (lf 103916399665309) (lf 103916399665309)) (node (lf 7315693605) (lf 891817739512496148) (lf 7315693605) (lf 7315693605)) (node (lf 3293453) (lf 115458116829196) (lf 3293453) (lf 3293453))) (node (node (lf 85837127663780156267462668) (lf 119857707090010) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1646665) (lf 1008906378532094006) (lf 1646665) (lf 1646665)) (node (lf 8389501005) (lf 12819251250) (lf 8389501005) (lf 8389501005)) (node (lf 3211591) (lf 1062950674377408548) (lf 3211591) (lf 3211591))) (node (node (lf 1035927981061849222) (lf 1008889885857677336) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8781650092016033906830) (lf 1117010363385823296) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9298276040563618513076) (lf 14094426194) (lf 9298276040563618513076) (lf 9298276040563618513076)) (node (lf 3424633) (lf 8560136020396645777450) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1138821) (lf 10939293742) (lf 6936804531906789441586) (lf 1138821)) (node (lf 4093943821) (lf 981868289167409176) (lf 4093943821) (lf 4093943821)) (node (lf 14161584277) (lf 9298086864632337252424) (lf 14161584277) (lf 14161584277)) (node (lf 13872528070710259515448) (lf 129755190755420) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 5167620109) (lf 112163272884270) (lf 127556637229126) (lf 5167620109)) (node (lf 35737953558553) (lf 8043744272225569259548) (lf 35737953558553) (lf 35737953558553)) (node (lf 12839492374438441861148) (lf 122607894986760) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2105595) (lf 115454895603720) (lf 2105595) (lf 2105595))) (node (node (lf 12282159239) (lf 113262784528448) (lf 12282159239) (lf 12282159239)) (node (lf 11806492703664705601568) (lf 112162266251328) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 15638257831) (lf 122608700391460) (lf 15638257831) (lf 15638257831)) (node (lf 3227941) (lf 101165002326036) (lf 3227941) (lf 3227941))) (node (node (lf 86441664369572614215221262) (lf 6862891440528599253016) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 129207314784459) (lf 9298167919530025418806) (lf 129207314784459) (lf 129207314784459)) (node (lf 70926084186217) (lf 882810542942093372) (lf 70926084186217) (lf 70926084186217)) (node (lf 3342675) (lf 14093533220) (lf 3342675) (lf 3342675)))) (node (node (node (lf 1409359877) (lf 963859940656201752) (lf 7453367412465659838520) (lf 1409359877)) (node (lf 11289920815357025861650) (lf 837768497206870044) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 14430036119) (lf 8265105227498765598796) (lf 14430036119) (lf 14430036119)) (node (lf 16712016057) (lf 846758097832804360) (lf 16712016057) (lf 16712016057))) (node (node (lf 1171595) (lf 13087703104) (lf 129756465823826) (lf 1171595)) (node (lf 94902964506261946789871642) (lf 112162266251310) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 140752589668512) (lf 860268902083624972) (lf 140752589668512) (lf 140752589668512)) (node (lf 8658067577) (lf 6272640659568023879692) (lf 8658067577) (lf 8658067577))) (node (node (lf 12416393365) (lf 927851487487967304) (lf 12416393365) (lf 12416393365)) (node (lf 11953940561512599404548) (lf 981896881033134156) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 13282196226605860028488) (lf 1004410480183771174) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3162419) (lf 1062930883168403476) (lf 3162419) (lf 3162419))) (node (node (lf 2214830105) (lf 1116976278525034520) (lf 2214830105) (lf 2214830105)) (node (lf 59929625468997) (lf 7896125300132025040954) (lf 59929625468997) (lf 59929625468997)) (node (lf 16443662515) (lf 107764958068804) (lf 16443662515) (lf 16443662515)) (node (lf 3490145) (lf 7231889380094826070054) (lf 3490145) (lf 3490145)))) (node (node (node (lf 4764803079) (lf 819744752848519196) (lf 882808887232200764) (lf 4764803079)) (node (lf 103915996995733) (lf 7379535384781250838556) (lf 103915996995733) (lf 103915996995733)) (node (lf 2040033) (lf 9150593980134220103758) (lf 2040033) (lf 2040033)) (node (lf 16846315707) (lf 129749620129800) (lf 16846315707) (lf 16846315707))) (node (node (lf 14161207443) (lf 107214598045750) (lf 14161207443) (lf 14161207443)) (node (lf 9224227824150619963546) (lf 918844280247222318) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1925315) (lf 1004418175020449804) (lf 1925315) (lf 1925315)) (node (lf 3195139) (lf 9002839847275296391180) (lf 3195139) (lf 3195139))) (node (node (lf 8043618171440365453450) (lf 981897981551394894) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 118211393167559) (lf 1117015864970772576) (lf 118211393167559) (lf 118211393167559)) (node (lf 16040943787) (lf 14966669354) (lf 16040943787) (lf 16040943787)) (node (lf 3440961) (lf 1044928579017981988) (lf 3440961) (lf 3440961))) (node (node (lf 1368227) (lf 8043600154838469885976) (lf 1368227) (lf 1368227)) (node (lf 1695823) (lf 963882476215304256) (lf 1695823) (lf 1695823)) (node (lf 16980549875) (lf 1098987173548294214) (lf 16980549875) (lf 16980549875)) (node (lf 3408241) (lf 134151559610406) (lf 3408241) (lf 3408241)))) (node (node (node (lf 2885787659) (lf 107212853608476) (lf 9003056046445689634876) (lf 2885787659)) (node (lf 93696104730989123407855638) (lf 1134992876326354972) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 999919527894007962) (lf 1135030259722092640) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 141304224719037) (lf 12616957960) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10268876933) (lf 900827140340645946) (lf 10268876933) (lf 10268876933)) (node (lf 103916332548252) (lf 918834391621926966) (lf 103916332548252) (lf 103916332548252)) (node (lf 15906709733) (lf 12819005460) (lf 15906709733) (lf 15906709733)) (node (lf 3293461) (lf 134149814779916) (lf 3293461) (lf 3293461))) (node (node (lf 103914386186381) (lf 1135026965952036954) (lf 103914386186381) (lf 103914386186381)) (node (lf 57729259970569) (lf 7527172402059630149686) (lf 57729259970569) (lf 57729259970569)) (node (lf 1135037413930598604) (lf 105015306584114) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3490121) (lf 103360267517988) (lf 3490121) (lf 3490121))) (node (node (lf 15570763942) (lf 7527172385566955733016) (lf 15570763942) (lf 15570763942)) (node (lf 12470512453668972421186) (lf 1117012562409111616) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 8121147447) (lf 778332) (lf 8121147447) (lf 8121147447)) (node (lf 3539321) (lf 7748515309948968140842) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 1138823) (lf 878287699444989976) (lf 115460666966066) (lf 1138823)) (node (lf 1351139265865924644) (lf 9150593950447406153752) (lf 1351139265865924644) (lf 1351139265865924644)) (node (lf 2007189) (lf 981894677446475848) (lf 2007189) (lf 2007189)) (node (lf 136905775554793) (lf 1099008064269221996) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 112710479093899) (lf 119857706909742) (lf 1062958370959097926) (lf 112710479093899)) (node (lf 1405189058262908952) (lf 8265123215508996046876) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 778327) (lf 122608834625544) (lf 778327) (lf 778327)) (node (lf 2105535) (lf 6789068428839538032652) (lf 2105535) (lf 2105535))) (node (node (lf 1253401) (lf 119859854393408) (lf 1253401) (lf 1253401)) (node (lf 581699) (lf 123157382692928) (lf 581699) (lf 581699)) (node (lf 16577781927) (lf 122609103093796) (lf 16577781927) (lf 16577781927)) (node (lf 3162407) (lf 8707745989688981749780) (lf 3162407) (lf 3162407))) (node (node (lf 1564833) (lf 8043483061248158040088) (lf 1564833) (lf 1564833)) (node (lf 8634058124478226456770) (lf 918836583665762362) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1657395039200723052) (lf 14966816828) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3490135) (lf 16375513124) (lf 3490135) (lf 3490135)))) (node (node (node (lf 2483134469) (lf 1008889885857701912) (lf 9002893914660080746552) (lf 2483134469)) (node (lf 133603213615283) (lf 963869286773473308) (lf 133603213615283) (lf 133603213615283)) (node (lf 9076798001593970114710) (lf 9150566957436944203852) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389615707) (lf 81370034634760) (lf 8389615707) (lf 8389615707))) (node (node (lf 13892706439) (lf 117660831875158) (lf 16375513180) (lf 13892706439)) (node (lf 103916399648923) (lf 136351522422830) (lf 103916399648923) (lf 103916399648923)) (node (lf 942187) (lf 860285394758287372) (lf 942187) (lf 942187)) (node (lf 8658034801) (lf 91268860657676) (lf 8658034801) (lf 8658034801))) (node (node (lf 3959660571) (lf 1008916278633300040) (lf 3959660571) (lf 3959660571)) (node (lf 15369609413) (lf 1135019268364009548) (lf 15369609413) (lf 15369609413)) (node (lf 15638241481) (lf 14966636582) (lf 15638241481) (lf 15638241481)) (node (lf 3326259) (lf 846767993437601828) (lf 3326259) (lf 3326259))) (node (node (lf 6509830169) (lf 98966247571480) (lf 6509830169) (lf 6509830169)) (node (lf 12249052438445024641036) (lf 1008908578629353530) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16846315699) (lf 1098986074036666436) (lf 16846315699) (lf 16846315699)) (node (lf 3195235) (lf 6936804525309719674918) (lf 3195235) (lf 3195235)))) (node (node (node (lf 11208417415) (lf 89620667170844) (lf 8707755018878469062716) (lf 11208417415)) (node (lf 134702859493557) (lf 8264979100320919928860) (lf 134702859493557) (lf 134702859493557)) (node (lf 2039961) (lf 981902374027870294) (lf 2039961) (lf 2039961)) (node (lf 2072701) (lf 882798990016725000) (lf 2072701) (lf 2072701))) (node (node (lf 7748434236364146507923) (lf 963877534855512118) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35738222026781) (lf 1135017065582231598) (lf 35738222026781) (lf 35738222026781)) (node (lf 8929278100447367282850) (lf 105013292859412) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3318163) (lf 8560136003903971360780) (lf 3318163) (lf 3318163))) (node (node (lf 33537050976269) (lf 1135020368882270286) (lf 33537050976269) (lf 33537050976269)) (node (lf 127007083520135) (lf 1135043457619820664) (lf 127007083520135) (lf 127007083520135)) (node (lf 9224444023324234301610) (lf 1044940128319766570) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3547567) (lf 11945787428) (lf 3547567) (lf 3547567))) (node (node (lf 1368103) (lf 7379535382582227583000) (lf 1368103) (lf 1368103)) (node (lf 131405532717255) (lf 1117004865827602496) (lf 131405532717255) (lf 131405532717255)) (node (lf 16980582645) (lf 14966931530) (lf 16980582645) (lf 16980582645)) (node (lf 3506545) (lf 7231952432688632627242) (lf 3506545) (lf 3506545)))) (node (node (node (lf 9597722763) (lf 1135014318951071772) (lf 111063828348996) (lf 9597722763)) (node (lf 135802102669491) (lf 900805694897848348) (lf 135802102669491) (lf 135802102669491)) (node (lf 53332555817037) (lf 122606687084582) (lf 53332555817037) (lf 53332555817037)) (node (lf 9445872513900345131196) (lf 13153894408) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 12147990677) (lf 963877535123947578) (lf 12147990677) (lf 12147990677)) (node (lf 1135011022429913244) (lf 1116992775226589238) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 15906676933) (lf 105013293318164) (lf 15906676933) (lf 15906676933)) (node (lf 3490073) (lf 8707908114877520871436) (lf 3490073) (lf 3490073))) (node (node (lf 103914386137229) (lf 1117015865977405536) (lf 103914386137229) (lf 103914386137229)) (node (lf 15638012101) (lf 9298059833138968330294) (lf 15638012101) (lf 15638012101)) (node (lf 1135037413930598604) (lf 860290895269298232) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3293515) (lf 891820483057057828) (lf 3293515) (lf 3293515))) (node (node (lf 3959775243) (lf 900803495874592792) (lf 3959775243) (lf 3959775243)) (node (lf 14698602707) (lf 1135030259721961536) (lf 14698602707) (lf 14698602707)) (node (lf 16712130775) (lf 15571083368) (lf 16712130775) (lf 16712130775)) (node (lf 3391869) (lf 108863060230186) (lf 3391869) (lf 3391869)))))) (node (node (node (node (node (lf 90119) (lf 3383707) (lf 129753781469226) (lf 90119)) (node (lf 1053944578863022218) (lf 8043699234030272217112) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 16309182611) (lf 7896125307828606435400) (lf 16309182611) (lf 16309182611)) (node (lf 16577781943) (lf 16375513183) (lf 16577781943) (lf 16577781943))) (node (node (lf 13624270987) (lf 102265520603182) (lf 134153572876356) (lf 13624270987)) (node (lf 135801968320663) (lf 8043699236229295472668) (lf 135801968320663) (lf 135801968320663)) (node (lf 68725718605853) (lf 12818087944) (lf 68725718605853) (lf 68725718605853)) (node (lf 1056891) (lf 13556596744) (lf 1056891) (lf 1056891))) (node (node (lf 5838675991) (lf 1116994973108994106) (lf 5838675991) (lf 5838675991)) (node (lf 516151) (lf 963872586918969402) (lf 516151) (lf 516151)) (node (lf 7986815079) (lf 122606686879780) (lf 7986815079) (lf 7986815079)) (node (lf 3522845) (lf 1044916484390027284) (lf 3522845) (lf 3522845))) (node (node (lf 846763051944411276) (lf 138549404860528) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 99739700883462732043010058) (lf 8265069186607118663734) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7584211023) (lf 12819300408) (lf 7584211023) (lf 7584211023)) (node (lf 3457359) (lf 1062957271447273508) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1335435) (lf 878304192119652376) (lf 7231970454783723536440) (lf 1335435)) (node (lf 11142328850567594852366) (lf 900805692213280796) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12617996332616565440534) (lf 9298167929425630068808) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 141303956283625) (lf 828739301008310280) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 918820095354028164) (lf 13087146030) (lf 134153975529546) (lf 918820095354028164)) (node (lf 12416639129) (lf 9150593952646429409308) (lf 12416639129) (lf 12416639129)) (node (lf 1827023) (lf 1826824) (lf 1827023) (lf 1827023)) (node (lf 2023663) (lf 765688905285795852) (lf 2023663) (lf 2023663))) (node (node (lf 31338296188937) (lf 7516741696) (lf 31338296188937) (lf 31338296188937)) (node (lf 1663171) (lf 927851486481334344) (lf 1663171) (lf 1663171)) (node (lf 66527500755017) (lf 122609640030244) (lf 66527500755017) (lf 66527500755017)) (node (lf 3457325) (lf 8560199058696801173524) (lf 3457325) (lf 3457325))) (node (node (lf 1826971) (lf 98966247424024) (lf 1826971) (lf 1826971)) (node (lf 1679437) (lf 1116994970222854202) (lf 1679437) (lf 1679437)) (node (lf 7852679219) (lf 1004411581708681284) (lf 7852679219) (lf 7852679219)) (node (lf 3244381) (lf 129749620588580) (lf 3244381) (lf 3244381)))) (node (node (node (lf 10000375941) (lf 1116999920173121560) (lf 115461069619256) (lf 10000375941)) (node (lf 8929061901273753084066) (lf 1135006072613863452) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 15101255881) (lf 1117004865827897420) (lf 15101255881) (lf 15101255881)) (node (lf 8255266875) (lf 103358119837704) (lf 8255266875) (lf 8255266875))) (node (node (lf 3422724115) (lf 13087703152) (lf 1062977062656868444) (lf 3422724115)) (node (lf 102816351084699) (lf 109955995140142) (lf 102816351084699) (lf 102816351084699)) (node (lf 1876163) (lf 1004410478438940684) (lf 1876163) (lf 1876163)) (node (lf 8657838145) (lf 8560054939110678544396) (lf 8657838145) (lf 8657838145))) (node (node (lf 12550643867) (lf 1135017070347386952) (lf 12550643867) (lf 12550643867)) (node (lf 47834058006599) (lf 1117010367412633686) (lf 47834058006599) (lf 47834058006599)) (node (lf 7315742763) (lf 882810541734133802) (lf 7315742763) (lf 7315742763)) (node (lf 3359035) (lf 1098969576328445988) (lf 3359035) (lf 3359035))) (node (node (lf 1319065) (lf 1008905282778824728) (lf 1319065) (lf 1319065)) (node (lf 130305886822541) (lf 963880277192015936) (lf 130305886822541) (lf 130305886822541)) (node (lf 13724936103172250681444) (lf 13288333382) (lf 13724936103172250681444) (lf 13724936103172250681444)) (node (lf 3211625) (lf 8707709970787567370278) (lf 3211625) (lf 3211625)))) (node (node (node (lf 40133852209157) (lf 927848736091652124) (lf 129754989428796) (lf 40133852209157)) (node (lf 9002857885867424759956) (lf 918820090991345692) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 51133398278219) (lf 1008926170815397978) (lf 51133398278219) (lf 51133398278219)) (node (lf 114852675792889672658419772) (lf 1098971775351734280) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1243008891927830532) (lf 1116992774085738550) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 8389140541) (lf 123152819290158) (lf 8389140541) (lf 8389140541)) (node (lf 7047258149) (lf 860288693830090772) (lf 7047258149) (lf 7047258149)) (node (lf 3293449) (lf 108861046964236) (lf 3293449) (lf 3293449))) (node (node (lf 85837127537679366701088780) (lf 1135024766928781398) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 8486430125394151096454) (lf 918834384642506806) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 68727060930637) (lf 882810542271004722) (lf 68727060930637) (lf 68727060930637)) (node (lf 3293509) (lf 891813885987192868) (lf 3293509) (lf 3293509))) (node (node (lf 10847144912192639614982) (lf 927825091357048856) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 999912930287337614) (lf 1135020364117164096) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 139104664461493) (lf 1062960575552520266) (lf 139104664461493) (lf 139104664461493)) (node (lf 3342709) (lf 7231970447087142141994) (lf 3342709) (lf 3342709))))) (node (node (node (node (lf 286739) (lf 3539327) (lf 1062942977796309034) (lf 286739)) (node (lf 4093992973) (lf 9298077831044803428376) (lf 4093992973) (lf 4093992973)) (node (lf 2007251) (lf 9150503904843137646664) (lf 2007251) (lf 2007251)) (node (lf 70926621122665) (lf 1062964973599031378) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 7453250302387237781643) (lf 109962102112302) (lf 111063962566726) (lf 7453250302387237781643)) (node (lf 9076653869361651826838) (lf 9298077833243826683932) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68725718491165) (lf 122606955347976) (lf 68725718491165) (lf 68725718491165)) (node (lf 1007727) (lf 15570108424) (lf 1007727) (lf 1007727))) (node (node (lf 12282175639) (lf 109964249595968) (lf 12282175639) (lf 12282175639)) (node (lf 11806208975238779568160) (lf 1116994974249844794) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16040927463) (lf 105015708942372) (lf 16040927463) (lf 16040927463)) (node (lf 3522847) (lf 765693306687799316) (lf 3522847) (lf 3522847))) (node (node (lf 270351) (lf 702645107840745496) (lf 270351) (lf 270351)) (node (lf 120410416455883) (lf 9150566945342316298294) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040911055) (lf 1062972119954849848) (lf 16040911055) (lf 16040911055)) (node (lf 3227987) (lf 1062958370958917668) (lf 3227987) (lf 3227987)))) (node (node (node (lf 7158066364012550996100) (lf 918823944382414872) (lf 8560136028093227171896) (lf 7158066364012550996100)) (node (lf 32439284424723) (lf 1008892084880785436) (lf 32439284424723) (lf 32439284424723)) (node (lf 16577650899) (lf 8043708269816829296716) (lf 16577650899) (lf 16577650899)) (node (lf 16712114361) (lf 76971988058120) (lf 16712114361) (lf 16712114361))) (node (node (lf 3154239495) (lf 102266662314042) (lf 9003056054142271029322) (lf 3154239495)) (node (lf 16711622809) (lf 9298275991627431346204) (lf 16711622809) (lf 16711622809)) (node (lf 12987084341976450695200) (lf 129755190755336) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1958079) (lf 9395535884) (lf 1958079) (lf 1958079))) (node (node (lf 10268893333) (lf 138549404860480) (lf 10268893333) (lf 10268893333)) (node (lf 11953832472922519257092) (lf 1117002670831239240) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 13282160193960349040712) (lf 129755190755364) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3457327) (lf 127553281785876) (lf 3457327) (lf 3457327))) (node (node (lf 1564815) (lf 918817891967942680) (lf 1564815) (lf 1564815)) (node (lf 59929625469003) (lf 900822187572265018) (lf 59929625469003) (lf 59929625469003)) (node (lf 16577896691) (lf 14966882372) (lf 16577896691) (lf 16577896691)) (node (lf 3408225) (lf 1099008059235991588) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1105927) (lf 107212853067804) (lf 134152767569976) (lf 1105927)) (node (lf 103916265447603) (lf 819740901605031964) (lf 103916265447603) (lf 103916265447603)) (node (lf 14430052505) (lf 9150566958536455831630) (lf 14430052505) (lf 14430052505)) (node (lf 16980599003) (lf 294920) (lf 16980599003) (lf 16980599003))) (node (node (lf 10403094675) (lf 138551552802940) (lf 10403094675) (lf 10403094675)) (node (lf 7010609527555859234970) (lf 7516717102) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1892547) (lf 9396019212) (lf 1892547) (lf 1892547)) (node (lf 141304157634784) (lf 101164465455116) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 12550627467) (lf 1117004870861127756) (lf 12550627467) (lf 12550627467)) (node (lf 98530627489893313900199942) (lf 1117012566435889242) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15906726091) (lf 1004413778987139114) (lf 15906726091) (lf 15906726091)) (node (lf 3350935) (lf 909820588183601188) (lf 3350935) (lf 3350935))) (node (node (lf 319523) (lf 7379517368183718068248) (lf 319523) (lf 319523)) (node (lf 129756131049612) (lf 1117002666804314176) (lf 129756131049612) (lf 129756131049612)) (node (lf 1675407239156768868) (lf 108864469696582) (lf 1675407239156768868) (lf 1675407239156768868)) (node (lf 3244397) (lf 115459861659686) (lf 3244397) (lf 3244397)))) (node (node (node (lf 1188989885655097350) (lf 1008895937198424092) (lf 1062952873400959036) (lf 1188989885655097350)) (node (lf 1499191) (lf 1008892084880932892) (lf 1499191) (lf 1499191)) (node (lf 104576584825608357357895706) (lf 1135026961187209306) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139105067245757) (lf 882806686598234120) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 12147925139) (lf 102265520652346) (lf 12147925139) (lf 12147925139)) (node (lf 139100906021045) (lf 1135043453861691438) (lf 139100906021045) (lf 139100906021045)) (node (lf 7852564549) (lf 1004411578487455764) (lf 7852564549) (lf 7852564549)) (node (lf 3326221) (lf 9395994636) (lf 3326221) (lf 3326221))) (node (node (lf 85837127663781805736230924) (lf 119859854573658) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 57729259987013) (lf 100063074844726) (lf 57729259987013) (lf 57729259987013)) (node (lf 110016824881924623630630988) (lf 14966734898) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3260743) (lf 1098979471933243428) (lf 3260743) (lf 3260743))) (node (node (lf 1515687) (lf 83570400428056) (lf 1515687) (lf 1515687)) (node (lf 1728595) (lf 1135024762163740736) (lf 1728595) (lf 1728595)) (node (lf 2023543) (lf 14093639762) (lf 2023543) (lf 2023543)) (node (lf 3449251) (lf 8707709972986590625834) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1204357) (lf 109964249595939) (lf 103366038880306) (lf 1204357)) (node (lf 7315365925) (lf 9150566928849641881624) (lf 7315365925) (lf 7315365925)) (node (lf 16443400341) (lf 8265105225299742343240) (lf 16443400341) (lf 16443400341)) (node (lf 13872496543863466164280) (lf 134153237332060) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 9887797112474035109892) (lf 113260637044782) (lf 129755660517446) (lf 9887797112474035109892)) (node (lf 66524816023607) (lf 8265105201110486532124) (lf 66524816023607) (lf 66524816023607)) (node (lf 1826911) (lf 107764957872136) (lf 1826911) (lf 1826911)) (node (lf 2105591) (lf 129749620588552) (lf 2105591) (lf 2105591))) (node (node (lf 14429642887) (lf 117658683621440) (lf 14429642887) (lf 14429642887)) (node (lf 11806492703664705568800) (lf 113261777895488) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16040911047) (lf 108864469516324) (lf 16040911047) (lf 16040911047)) (node (lf 3260709) (lf 828743701471100948) (lf 3260709) (lf 3260709))) (node (node (lf 1319067) (lf 702645109048705048) (lf 1319067) (lf 1319067)) (node (lf 120410282221707) (lf 1116992771199991862) (lf 120410282221707) (lf 120410282221707)) (node (lf 13577380161132323242088) (lf 1004410481660166204) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3359063) (lf 753700) (lf 3359063) (lf 3359063)))) (node (node (node (lf 2483101701) (lf 963877532842246168) (lf 107764488110136) (lf 2483101701)) (node (lf 102816619602099) (lf 98966516006940) (lf 102816619602099) (lf 102816619602099)) (node (lf 16577650839) (lf 963882477960216652) (lf 16577650839) (lf 16577650839)) (node (lf 9445854497302812360888) (lf 891794094777597960) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1171591) (lf 109963243708488) (lf 134154512400466) (lf 1171591)) (node (lf 94905178124558541550665754) (lf 119858847760430) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 843877) (lf 105012755988492) (lf 843877) (lf 843877)) (node (lf 8658067569) (lf 6789149493632830849036) (lf 8658067569) (lf 8658067569))) (node (node (lf 12416458905) (lf 963880284506996808) (lf 12416458905) (lf 12416458905)) (node (lf 13758963909) (lf 1008918478797406284) (lf 13758963909) (lf 13758963909)) (node (lf 16712016103) (lf 1004413778718703654) (lf 16712016103) (lf 16712016103)) (node (lf 3195187) (lf 8707908119275567382548) (lf 3195187) (lf 3195187))) (node (node (lf 4362346525) (lf 1134990677302951960) (lf 4362346525) (lf 4362346525)) (node (lf 51132458639373) (lf 8043699252721969889338) (lf 51132458639373) (lf 51132458639373)) (node (lf 16577880275) (lf 1044942878508122180) (lf 16577880275) (lf 16577880275)) (node (lf 3514795) (lf 93469628776486) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4765048839) (lf 878301993364799516) (lf 8707746011679214305340) (lf 4765048839)) (node (lf 134702859460787) (lf 7527109337371195686940) (lf 134702859460787) (lf 134702859460787)) (node (lf 1843353) (lf 1117005965339525198) (lf 1843353) (lf 1843353)) (node (lf 16846250203) (lf 134148203511816) (lf 16846250203) (lf 16846250203))) (node (node (lf 12013756563) (lf 900827140072210486) (lf 12013756563) (lf 12013756563)) (node (lf 9224227823600260169882) (lf 1008916274136809518) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925283) (lf 1044940126306500620) (lf 1925283) (lf 1925283)) (node (lf 3219847) (lf 7231970430594467725324) (lf 3219847) (lf 3219847))) (node (node (lf 1286173) (lf 1008919579315667022) (lf 1286173) (lf 1286173)) (node (lf 127007486189767) (lf 1135030263480287328) (lf 127007486189767) (lf 127007486189767)) (node (lf 16846250187) (lf 945860936517435434) (lf 16846250187) (lf 16846250187)) (node (lf 3473729) (lf 828760191729549348) (lf 3473729) (lf 3473729))) (node (node (lf 1400995) (lf 8264961083723387158552) (lf 1400995) (lf 1400995)) (node (lf 12322920488879339946054) (lf 981896874993221696) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 139104664576181) (lf 1099000917913403462) (lf 139104664576181) (lf 139104664576181)) (node (lf 3441009) (lf 6936777505910978658346) (lf 3441009) (lf 3441009)))) (node (node (node (lf 5033271307) (lf 1116982328255512604) (lf 9003074060844199149628) (lf 5033271307)) (node (lf 93696104730989123407757334) (lf 7527172387765978988572) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1126021967331868826) (lf 9298276029010826690656) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 141304224653501) (lf 103360267517960) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 12147957909) (lf 918836589504331834) (lf 12147957909) (lf 12147957909)) (node (lf 138551150198964) (lf 981884786405228598) (lf 138551150198964) (lf 138551150198964)) (node (lf 16443580645) (lf 9932890132) (lf 16443580645) (lf 16443580645)) (node (lf 3326229) (lf 8560235083095773691916) (lf 3326229) (lf 3326229))) (node (node (lf 88521223348365) (lf 123156241973344) (lf 88521223348365) (lf 88521223348365)) (node (lf 1477237857281687620) (lf 7896107283534492270646) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 138554371817700) (lf 1062954527366152242) (lf 138554371817700) (lf 138554371817700)) (node (lf 3162443) (lf 1044938474622779428) (lf 3162443) (lf 3162443))) (node (node (lf 1400875) (lf 7896107267041817853976) (lf 1400875) (lf 1400875)) (node (lf 12470404365078690807826) (lf 1135026961187029056) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 7986667575) (lf 1826908) (lf 7986667575) (lf 7986667575)) (node (lf 3187075) (lf 882798991627550762) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1204359) (lf 89620398587928) (lf 11946131506) (lf 1204359)) (node (lf 1351139265865924620) (lf 9298167903037351002136) (lf 1351139265865924620) (lf 1351139265865924620)) (node (lf 16443285653) (lf 9150566955237920948296) (lf 16443285653) (lf 16443285653)) (node (lf 16712130805) (lf 1099008066416705644) (lf 16712130805) (lf 16712130805))) (node (node (lf 10537246853) (lf 119859854393390) (lf 115462277578826) (lf 10537246853)) (node (lf 1405189058732695576) (lf 981870488190664732) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 778319) (lf 111063492804616) (lf 778319) (lf 778319)) (node (lf 2056439) (lf 81373255860236) (lf 2056439) (lf 2056439))) (node (node (lf 13745439023113) (lf 123156241842240) (lf 13745439023113) (lf 13745439023113)) (node (lf 614467) (lf 12080513088) (lf 614467) (lf 614467)) (node (lf 15503777959) (lf 1564708) (lf 15503777959) (lf 15503777959)) (node (lf 3211559) (lf 108861583835156) (lf 3211559) (lf 3211559))) (node (node (lf 1826977) (lf 8264843990133075312664) (lf 1826977) (lf 1826977)) (node (lf 8043708269824413548682) (lf 927843783054721082) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1657395039200723048) (lf 1004418178241675324) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3539287) (lf 115454895603748) (lf 3539287) (lf 3539287)))) (node (node (node (lf 4630618117) (lf 1008913529116033048) (lf 108863999754296) (lf 4630618117)) (node (lf 102816619585683) (lf 981883685282988060) (lf 102816619585683) (lf 102816619585683)) (node (lf 1843415) (lf 9298140910026889052236) (lf 1843415) (lf 1843415)) (node (lf 8389615675) (lf 1044916484389896200) (lf 8389615675) (lf 8389615675))) (node (node (lf 1171597) (lf 119859855130714) (lf 129757942218856) (lf 1171597)) (node (lf 138001394393267) (lf 100059853537326) (lf 138001394393267) (lf 138001394393267)) (node (lf 106994141370981130044981282) (lf 1004400582834143244) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658034785) (lf 6789167508031340363788) (lf 8658034785) (lf 8658034785))) (node (node (lf 6107144219) (lf 1008916280780783688) (lf 6107144219) (lf 6107144219)) (node (lf 13758931077) (lf 113261778174030) (lf 13758931077) (lf 13758931077)) (node (lf 16712016073) (lf 1004418176765280294) (lf 16712016073) (lf 16712016073)) (node (lf 3424567) (lf 882796790993436708) (lf 3424567) (lf 3424567))) (node (node (lf 6510092321) (lf 900818891721736216) (lf 6510092321) (lf 6510092321)) (node (lf 12249124504285601153036) (lf 9150593969139103825978) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16309182643) (lf 1099000917779185732) (lf 16309182643) (lf 16309182643)) (node (lf 3228003) (lf 101166210285606) (lf 3228003) (lf 3228003)))) (node (node (node (lf 13355901063) (lf 107212853215260) (lf 111063291478076) (lf 13355901063)) (node (lf 134702591025301) (lf 837755300114546716) (lf 134702591025301) (lf 134702591025301)) (node (lf 16711950489) (lf 9298140915524447191126) (lf 16711950489) (lf 16711950489)) (node (lf 68727329366109) (lf 909820588183601160) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1220629) (lf 981884785264377910) (lf 1220629) (lf 1220629)) (node (lf 4094124061) (lf 963882476215304238) (lf 4094124061) (lf 4094124061)) (node (lf 1876069) (lf 122605478903828) (lf 1876069) (lf 1876069)) (node (lf 3178761) (lf 8707709956493916209164) (lf 3178761) (lf 3178761))) (node (node (lf 51129237020685) (lf 981902379597906006) (lf 51129237020685) (lf 51129237020685)) (node (lf 118211393151111) (lf 837769590544482358) (lf 118211393151111) (lf 118211393151111)) (node (lf 1941613) (lf 1062954526829281322) (lf 1941613) (lf 1941613)) (node (lf 3178821) (lf 1044932977064558628) (lf 3178821) (lf 3178821))) (node (node (lf 56628540203047) (lf 7527109335172172431384) (lf 56628540203047) (lf 56628540203047)) (node (lf 113813078204559) (lf 1135019264605519936) (lf 113813078204559) (lf 113813078204559)) (node (lf 139104933028021) (lf 945866985240674378) (lf 139104933028021) (lf 139104933028021)) (node (lf 3539313) (lf 101166478721066) (lf 3539313) (lf 3539313)))) (node (node (node (lf 10403029131) (lf 12080930862) (lf 115461874925636) (lf 10403029131)) (node (lf 135802102669463) (lf 9150485866255372320796) (lf 135802102669463) (lf 135802102669463)) (node (lf 68725987057755) (lf 122608834625599) (lf 68725987057755) (lf 68725987057755)) (node (lf 1153060609606975676) (lf 1062957271447273480) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 12147925125) (lf 981891933633462330) (lf 12147925125) (lf 12147925125)) (node (lf 138551150149788) (lf 102266661503034) (lf 138551150149788) (lf 138551150149788)) (node (lf 16443547845) (lf 122605479362580) (lf 16443547845) (lf 16443547845)) (node (lf 3391773) (lf 9003056020057410568204) (lf 3391773) (lf 3391773))) (node (node (lf 6936696433977169445004) (lf 1135030262339436640) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 127556839325892) (lf 7896125297933001785398) (lf 127556839325892) (lf 127556839325892)) (node (lf 138554371768524) (lf 882810542673657912) (lf 138554371768524) (lf 138554371768524)) (node (lf 3391821) (lf 13153894436) (lf 3391821) (lf 3391821))) (node (node (lf 102266058326154) (lf 9150485864056349065240) (lf 102266058326154) (lf 102266058326154)) (node (lf 16309215443) (lf 136347495825472) (lf 16309215443) (lf 16309215443)) (node (lf 16712130743) (lf 15839256684) (lf 16712130743) (lf 16712130743)) (node (lf 3416479) (lf 891806190882308138) (lf 3416479) (lf 3416479)))))))
set_option maxRecDepth 524288 in
private def p31403 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bae3f486ea8e871fe43a147bb8fee1eea368c7f70da11e2e3fb878a8d27203c349480590121a4a3e2c80d0d251f0e40586928f83201434944bf8f8212fa3dfc7bf097d1ef63de84be8f771eec25f470f8f8a12fa386c7c3097d065638681948e171c2c0ca47098e1e065236dc7090329004636d80108dab1b5400846d18da2004215ac30505690ae618282b8884b12742124429893a10a2213c49d084d10ae24e842a87af127c1eb43db893e0f6a1c3c31f070d0e2e18f838a87f70c841fd44af893212ba255c499095512b624c84aca32b075c8ca51a7837e46328c2c30b230943f625190fca2fb075c8be5175861645d2891c6c722454536193914ca29f0c9c8a751558b7e4552898c32722610ade18282b6a2770c9c89d5119863a446288fc323223d44061919100a25f128c89750ef861643ba1f6c4a707d907fe0eb81fe8407075c101420183ae08021a1c323068511ce2518472874b0c9c1d2439f864e0e7a1cec327073943660ec90d887cf129c1f343e5894e0f921f5c4a707d50a2e186828a851f0c341474291861a0a4216bc30b05ad0b4618582d0859f0c2c16741ed83aa07b2122c1d9048909260ec824888170ca42054369864a0da221ec4a508790a261868288851b0c34146424d83b20932123c1d9048d092e0ec824a840f075c103436b864a0daa1b3c32506cd0d8e192836286cb0c941b243a1864e0e821d1c327074511ee251847a88ef128c23b4475894611d223cc4a308f1435619390d4896b128425a5191864a4642102c1d7040906260ec8188a2230c3488851a589ee17b28d1c7b10df71fbc37d51a180860cca8cfc4cd0bd91e763db879c8e7f1fbc39f519d80b206c28cdc5cb066646663b387e4a32f031c8bb5195810a080a8c9c6f50fc9147628e85150c6d4646030851f06d5463e0ec86510c960932199c31b0665463624c86c7095d462e327867e82d306e43dc81690e0f1d743835189837e46028c3c1c70271461632882d0896712642594e77861a043c1444e358f621fb63f787ec9c4338d473b816102c6388273bce3d02ba38ba71ace351c52057c73b51838d2e1a7c33d51778636010c0719167066529868bb8a7305b629828c0c4990d8e12bc8bfd12521b545f6193855b09b90b4e18582d2a2f7065c0d08138a2f3147428c86b08467074c119517785be0b945d351758ca20b4a8b9c7cb0dcf1eac37350e78d9244fc8b084dd0a9619f2395d0e70e550b5618582d4a2e30c2c32882d4a2df051c0c242058ab60234102516d89ca14c257ec37509ca0cca4dcc9b922da2bc414d8afca2db0a5414c8b209373272c4dc82971379312661d8c4908fe310219ac4eb06691d9e3d587668deb1eac37a516b89f619e42f6510f86360edc0af910f22d344748b3c7690def1d3c37b43e9894202e41f443158d720c0c0df82e7062945962c485690b39458e35d8312a2c344fc36486b0a2bf0c9425384a506d51cd63fb8734a2bb15a42b58c44a2b7071c8acc0b90185455e8ab908509de430a8abc4e909d6421a8aac0db081509d61838274a2a71b843b051238606448a8a8c0390661090e01790e104860a328a7c083073d45360a48145073d452e2528113005e050c0d851498ea2451e403872aa28b06740d780c289631264258816722871ebc37fc7ff0dfd45062cf90e70f0144fe326864b09b944f62a98590a277020c1d05135a276421489a907ca27744ec1d683ab1de544ee85283b91dd544e673e8e9107563a1a89bc13f08dd44d61d983ab1dc544ce2c4859ea263020c1d1512f8ca6100c23b512da25a42141db8ef2a25b0ed41dd8ee2a2573bbc85d83b9210144a627a91278a9e15e2892c7590f6b1edc3da5123837e0c5a890c047019a00ba15bc64902820ada88fc04b068506262df80db0491061e0c381970311447606380e4a237139c0ed51198a1a015c1a950f780d61f1e38986e18ff21b8236bc7610dae1f1c87b432d86360cb288bc65f0b99445618d8334a2270b040d847cf8fd21f3a36cc6d90fc61732888c60902320a323bbc7770fee1d7a887c4ef00860cd2886c0c901c9442e0dc8195095e1c2440387aca2130c842d280c907f5441e07291058e2e1bce3e886f2a207187431386b0a20301241a150ff820e17cc09686190dfa1edc3f950fd8c9e11da87dc6230c621ac287cc3270ab602341d050f7897614c2877c65905a10016002800321dd43d60408202819f040406080cd819e03340d850f384223d4a342cf7304223d42341c6830d2a1a12878c05f005d41160ec8259208943be2d38232a1db043c1518138a1d7129c1f450e98e421dc63d58770a1cf201c3e9476b8fee1dda369c6d30ed543961e38f9a9e9f151c2a28f4e8f231b643c850e38a120d423b6c6d70f8d1ce636c87388e6f1b5c3b6471f8e3e1fe439b477d8ff21c7a36ec6dd0ef91c763fb871c8aff070c04f81808227044c08b802e8af715fc261857aa1c30454088802ea1bf0434085802ea1bb193c0a484768ff71d1c40387faa1b70c0c18a50d984a2034412450d7876a3a32822c0d10b6a092281ad03520720eb4822503587620edc81a50d5828a05241d150d38336068c0c2427984f20ac2868c1d5099a09040f650cf80b201740d8432f86360cba74dd0cf21a200cc01b8e9aa1a3433c718803d1c41433e01a803b0082388a866c1bf0625) (ReplayFast.packedGroup 6 0x471c23983c90346100c2b891e707cd2bf624785670d6e06e48718afd226d496e07480f5005d496627d85eca4af014c0f352558ab2081a929c63d0cd5494608882888f0f1e1c3d9524f828603b40c0524d81a20912896c4af225a19a2925c40b084144de35c9136a4931a7c23b524786520c9c23a5237828e060a8fdc5f704e90e5e1cb815108f147ce00f8100a3b70e3c8ed49cb8bee1e164e58784a3e304242fb910ea3b71a5434c918188f2068c8754b5da3e205aa5acc13d0c7e47cc0b54afd8f661a3c57e4b5580a6142c88b4b4f8d1e19aa59dc76d0ec12c8689684ae961f0b9491f4a458ab643aa465c64f23b5232619b83ca90172d645228b5d165e2d548c080a3167602fc04f80991642070c40588cb119215ac8fd82db161e0c2c0a3917522e2491c23e8b4f0946437491b81b0a48f42ec91cc551040547ee522918101462cec5908b5d165e2d540e1880b1b3a462423e8b4f02924374208818296bb29148c080a316762c844058b5d05ce492218ac1bf0629460652281c31016434e86980c2957b08247574a45a48e291455e8b3b2302030491c91fb16a948e60dc92391641460655e8b3b148a025440591811db147ee36584b4957b291455e918185ca2c8255eca45248e48445aa81b910162c848c08481169e193c55e91fb20ce026c7b9820d1fd247d610181ff0ab647d255eca45248e48445aa8b210d8e157c55e8b58a48f491c5ae52498ada15ec8335247948a202c1759063091a2d548d986b316422d642b48abca48b3d4410b9006a4870d640315241883e0f4a91fd0db02d648f63828758a3f7202c76c918102be1a0c1e9841f1e312af68fd8abca477483c199523989160b948c0514b813e452a90cc13d243148de8708188a46b050c0a2802ea4330b8c90c523385020922918c7a30f0548be0a39170a45b050c0768182a4571a5c34f8680862b1b1c18a52298c021ac2913c383244b162c1ec52238b721ac2910c58b044d0c568e68314a43f1db4389521d827a0b740b551e585d2479290dc13d243318fc15c52178aa208028ebc6bb168f436c33587e30ea52d063e189cb8f3610aa405d1d7242e2cbc5ac8b210d8a202c59d921705b22d742b38b410b3a1f7c3ad91d50376115c4e54b4196b2162455e480ba42e475c4058b2f8d9646ba405d1d716ba028c5909217157a2d6416c880b0fba1f7c3c4875b23aa063c0dd89cb08b6456c2258b2f168246dc5a3521796b20b645aa86c3164206fc8e691d4a34712cc8d1812ca42b029407d8180a427103c33d51d785fe475c9088b54a3ef16248fc51d796b229140dc82ff05b2475c59d82f5157a2c84328858923b246043ac84810f122d3c8fb8153168211e4059838107b147e636291f8a4231b2c8d9520f8e361da2906c1a90271482e324838308dd482618991ad0259481e870828ea40b02cc1ed5203836e12348c0447b8cb611ea900c34723ff17dc084842aa3fb043c14651fb8b1247e68ec91b50b3947de1c791f582a611e28f9c66b23e31c1c40151ef84323b0a8f6c1410c920ae28f5c337079947a6087828ea3cf0d5c26e51e58d76436a8f1c14908f147862c383d8a3bf147c1b451dd8346030a8edc38f08f146c61c9808ea35746c42ce468b8c7e202c2c481f90fa6451c3a391ab044d16860a9865b08f1166e2d0868b0b3547660db91d4a3af0b640dc848b23022c828eac6c521b5474e19b83d2a3a306fc8e7c6c721b647363ac91cb8f6a12ca8e4c6c721b5471e2b985e50cf547163da8730a38710641e951c18fb2167a8dfc13d02d546f604180a6a37705ac8a184aea373193c23c51b78b0e0d1c1ed51b58eb61f7a8d9c1c9096946c68d484b2a35f071425a51ad8dfa1d628d5c191057146a63da87dca33710fc1b45165827606c28b1c58b045145463c88764a26f12bc335912d8fc61eba895c7e30cd544763b3870ca2371f043d6511780221c32887c1950f89442e277919aa1eb1f4425f50e38d72123425750cd820e203257ec7d90b39203e06d85bf0495033e02380ce84870c34121480d8932442a258c1b90961202e35b9164901313a488b4807a25a44aa3ffc03915f91ff61819162866b0c6c19a47f9863645423fbc043221d1fbe24d91368fd30c7487147db839a446a3dbc04322391eae0eb90f48463074c118431786060c5a113c309044d0e3618f838c86a70c741a94277860e09da0f3c1cf03cd078e0e781e283cb073c0f241e1839e0782114c30904510e2618f838884570c241154225861208920edc1cd03b508d60e982348f4b0c0c866431386060c4a188c30306210c3e181830e86630c6c198475d80860cba1fcc32107f10d3e18e834e86a30c741a843f586420fd21fbc32107ed11b624d846c88df126c23743d9893e0f62384c75d0e111d6e3ae875a8e671d7439941958f6e0652382c7b70e091e263db87888eeb1edc3d2474f8f6e1dd237ec7b70df91c6e3a7871a8ddf1d3c37746e98e9e1ba239ec74f0e7900463d580108ddb1eac37647938f561e4a3ecc7db0fb11e1e3ed87868e5f1f6c39747278fb61c9a3cdc7ef0f351f8e3ff87fc8f471ffc3d1477f8ffe1dfa3a4c7ff0e911c963ff87248f83201c3e046db900e1b6a3d0c8070f411e5e40387968f03201c3c04747900e1d1a3e8c7d10fc51ea63e887a88e8b1f443a247a78fd21e9a3bcc7e90ef1)) (q (ReplayFast.packedGroup 6 0x8341008c8c9a9b321c1a9d2db06a6369468b8dd30b5701141ba85ab1b820eac19887690fd31c6c3ed45aba5b633b46a64353860235846898c7b1a5e16a41a98d1a8b5300e4284837300aa0c740e983ab0a8a0cc43af87690ec21b4c3dd86e90fd10d4e01c8c7b0a120dcc02a831d03a60c046768d090a8e360c3e5870d0a5e14c42d685ab0b521af42c987c50f3a3614198875f0ed21b4c374835324fa01b26c2c3b51a51360e01c83730ece0cca6adc0391ab535866d58d5f806e0dcc02a831d0ffe357697787689ab70dcc02a90f699db0c2c10247e98eda1fa41a985ad0b5616a4036852f0a62161c93e86bd0f3a1f12673d2e507f1332601b87da996f142418e8ce6873f34ec96d839f09be13e427f84fd061a13040f6830b0986007410384c5003e093465b804f19da332468b8dd31a9b08346a54ced9a5a3864665c20d1ab933261858207199634246b08d5f006e33246ad87db253a2022665c509063a07446768d311a5e33242a387bb199634a2676c373006e33b41068e1c99db0744284831d19921f6c3888ce78da61eec3f485490a8e0f541d08de699971f844044cc98b4e16942068d70996f32bc6438c85841a32325d5c5470f751dbe0f88d3a873f34ec186839f0a2a0df40f6874180260d0a1cfc76f1756116c3b78bab0ede34ec96d8cb7035e1abc1f5840d25be1164229839f0e82327a5d5d11f22020d0c018840d195a32146408c87195232ac3ed80c902be441a5c0c54907112dfe5068b7596fe2e123b7cd3b25b61abc0d783eb0ede4b7c1cf476f8ede32dc1be8d3b081a106c22d92df08b2114c5d58741861a2dd45eb8a07187230f45c086c1037609de13b91cb0e812eae6788de51b0a377a5bacdf308ce37b23b7c76f196e34ec96d830b0d5e06bc180819d034a0c3488f91010686004c00a80170062103496f81ed0302132c2668515040e0e8c1268ccb07da35346648ce717862eac56a8b75181229dc6028109028206dc2c580b325da1cc41144cc9833a06940c08dcf1b9633242338a8699cf0d1c1b98c2f1c1a119c709476f996e34ec96d819d034a1dbc22d911f22024b7c2228457030230cc6038c3503e22a14664848125c52dfe14a829917b91dbe65b8d3b25b606ac18686ab081a106c20c843d17aa2dfc502829503e207bc3b74cc999924b9c676476f9b1a362c6738d831b220dcc28480c900aa16943b74cb79a7632dc1a192eb1b891dbe1a983f90f221dba6e2d2db1b8a328c02a81af0d5e0fac666836d081a106c20c92df1bda33d46f98e05229e03242d280351bb2119c1fd879525df1ba403552eba5d634ea976c49f01660652975d2db0d5e06bc96f83eb1be60e7c1d88dd8a5d307fc6a151058402350a70dc0c7220932de96d830b061a004c00a80170062012c02481ed099613342818515040e093465b8e1b1a96082c68b52e782be373a70dccf50616081c70d8c870416323270dc30b040e4b7c1d18d4d076201dc6948e1b25c70dcc7094e1b839a015418e830b061a093497186d30da20d4c06480c70846102c6b84cd789e2386a049c7110e321b4437a809301c932de185820719ae33246408cb719960dcc02a83a10fb60f5438886d30fd14b963c98718a5c71b7c0354d4d9a9a082c68d4ccb99ae32d46648cbd1996320465b8cbb063a074c063805500f61f6c970c0110e314b7e35281a525bb103423b4d85819207bc6c292d71a354b6e18692d98a3e01840f6528d824a4a3296bc041024a44121cfc30d073a0e7c96ac4cb003a07b2969c54f22614b4638d81daa59f055c96252cd8e2e1f442e34abf957e0a644d552cb86160c34964c0db0b7e0932963c54f0ae94b1632e82faa58713e41be9100a5830f1c1a152bf97fe0a645b747338e661a4a95ec30b25614aee1859216a573038c8c985caa56f05f417a52b58b6a091a959c62f05614ac604081fea20b038c88287daa55f0dcc284805506a54ab602080e3255744140ed52a986de14248b65279808a49e2953c42d06f64a962898368a5470c3457989bf052a2c4a950c1db253f172c94ec7d10e2d4a6e2d385caa53319e417b5297860a18fc3e052238b7a488a94ac63f0cd548960599224a52717cc083842aa523028c947c1c303094a3601b84f1251701b43e3c7c703b543c6029803900da454c19746fd8362035487846f98be6041c35f81bd02561be437e87970fe610ac30c83450a460dfa944c1530cb611da896c6b922594a1e05a80b7005d4a163038290a50711f41c190a0a5030cdc210521b85d607e490d527f891a05aa93ec1070be610a293dc22d0b8609aa93cc4f306652d661718b58a4ef438401782390519448604081d7224146ee0dc813f090246ea8d1c299234509de14c81050bea09da8aed15d18ea15b46205275823210f2939c47f134949c62f98614a34704148d140d581b203540d8526f8912122c23e8aa2a4db15ac511526b820a041c5bf51a38d7e06f48d152698616051c0d85267828e0b52919c1c3014602dc06150d1a1a248ca90ad215249e00ba522c2030b1a29128d8c0bb236147ee08491faa4cb0b6c0fc91eca4c715040fa52618572497486d525f837e47260fc82db0c9205048e482b924bb1d243a9522f810248e2391c58905b607e410f87230e4e451c3ab8227031e47528f3c2f1245d471e0df91c8a1c70cdc327838f1196) (ReplayFast.packedGroup 6 0x3314675873904e235fc23792bd1a8e36541068db885f30be46d4c5dd056136560638ccd1b7a35762d38dc4999b0c2c12e929888df33ac0208d9508de076c2768db9199a3572237cd951ace33ac063804108dd34ee051857a8e730104063871f1b7a103c6d88db50b5a08cc39d87390dea1e4c38b80e51b82076c0b0846709da36546d48da51b711c7e27885a703b608cc39a871083c734ec38881db097212dc119871f03c534ee38e87351a75371602084f11b8a076a36dd1e50db61d426e5c1b7247d371618587190e2e1bd43e880e5259e17326d2c6791b49370606585ad07f5336697687c49977082410b8cbb257633626dbc209257a350a6d2c4fb078a4b1a6c5c75b0fe91cf611a873d0e1d36160dd83169b071b046b5c6150fea1d6c18b4d61876a0cd26afc46707f534ee0f184bb046532ce2f482fa9953014c64d407980f2347a648c157014d320636886f08eeb04941ba917680f308b403c84f309e213b46628dd91b7a36e412b8ccd1aba3652237c7190dea03940b08db480f3324467a80791b563244237877506a601140ed87190dce34c43b386f5222a0e9c02292cb06160c346548cb3019216d4072824d02ae1ffe00b8025014d1dd62e192cb084111be1a9804503b61c643738d31190101e66d58c910ffe01149658cf51b0e11bc6f681db0e221e2c06480790b4a12741fc446f9c0a0c06185830d0b6a094c123407983b61694064832106a6073c18087110e321c5c3c586f50fa20fe41fd910d01c6172c2e685f3020e18f4243813f036a1ad430c90ff0fe6014c3ba81950da201e42374d3180a604940344c9186160c34648924d09a609546988cc51b2a34ec6aec2091a8d34c60228d311aa34b443f349a9852e0a6c4d44d4b898a134c2be4d3b86163532698c30d1922168c8228d310b963812698c30d0616493402281db0e321d9c1288c91098a1334199836d0c1a0d4c0ee92629a5f18442e547ff9b5601143ed87190ece0c6c3ff8ca29a5b0f149694ccd86161fa62a88d4c8edf119c1c543539a3e34ec3f48353199a082c6a843539a3e1dbc69d87e906a60f1c6ff820d1aa1346e03591730a5d1dbe68d8dab1a76347c3b784e706a60e9c96d8d8506621da438d8d1b1a3e1f6c3b74d1b9a3e00dc651476f8ede37e268bc5090a5d344e06480e29a17076c907833086a734ec0f883529a1305f40534ced96ca0a645e74cdd89a6081a665c62d0a8132de8a98332995b118c2d2860d0b95326e01c8d5d0665325e07b8138990f1ba403647e986160c3410092d503fd0e7e3738c8686a70e7c1a987e909ce139468947e99b6e13cc6964353873e34ec68f83531b6e011496d87e91ba1158e265857486a734ec68f83530ac60c6c02281db0e321d9c3ff8d1f008a076c38c876725b6326c1b783328ac70e7c64b87130eda34ec96d839f1b4a14242b18dc10a6116a626084cb0af1158e2b18d3a86a734ec1cf92db1b1634ec1cf8d1f0b520d4c692839f1b7a327e2f4857a992f076c01b8c9699230c2c1868c8d81a2093263dc54f227516a62d48d1318f6323422e85a91a2631ec646862f0b524b6c68b8d131a5a0dbc687837f254532361868c8d13720ac46874c8da5b6345c6898d2d06de3794685811d232e107466e4c7ba5b6345c696836f1bca342c1868d31191a202c3088d0f0562047409a919719b916a696d85a91ba2369418d804518f6326a2d4c5a91b8a01143f4c1db0e321d9c3f48332991b1a7435581ef0c6d321e02a806c98f7076c38c87670ffd1fa61b88cac8b570104092928a8b5336dc64b8509061a00dc1b9805503b61c6438986e70eda01b4298811d0c1a26e41588d7e8a8f134c2f6435386a64b6c2a38da51b6e344c2848c9706e600dc0ed87130eda14c42b1c61103de35fa296d21f0a59151e1a992db0ac6169c66585a91a2e374c2d592db1ba632343f48c9f0a8e33b46a545a9999616a46978d5f195d16a666585a71b8a321c63d850903a60c6c18085a91a3633b468485471b061c322b1c3531bf20c6c96d8c911a2e35ac6e981cd008a4b2c6e585a503b61c4438c87170ece1f443ff83350b9a35842b187ba99230dbc6488cb71a5e34960228d5a996f4b2c1b7850906360c2c1868dc51a4a169465b81ed09961334126802501a2081c66e8d09008607442a3911d066532de1b7831b06160c34027801d003e093464384d30ffe081c3af8d0903a232da6e2c04506de356e91d81da86a74b6c185830d06a637e46e28c911b9e007c12685b51b7a37546598d310072356c0ed4dcf9c1a324470c8dce9c3b0154092806c9c330c2c18681ed099a093406880c51c3234c466e825322ee343c0928c869c33011491d87da99234b6c6b38d6b1a16011464887da9c1b0c2c6f28d0b1aee3834265820d220932466ad8c909c1b0c2c18681ed003a08349744de586160c341238245099a007c0f64dd986160c346de92b51acd373e185830d1b7a344c6dc8d67042e16d412382571b29371696d8d8b9b1636946e0c373192d362e96d8d8586de0dd464d435386a636dc665cd2d1c3232b496d8dd106e201146658de507561fe496887689a9b02041034ccb99da332a1a9c3531a9a32bc6468c9f19da32123f4c045063635840e987e90e1d32361c08c8c9ac34b6c2848c9a991b1a9418586af061a3234265855d03da00740ff4c8d8616))) (q (q (ReplayFast.packedGroup 6 0x12942538c9d2322322a8b6c71d0dbd325625284a7192937ae0be8d189bc3107467c47738dd21dca6e1c03700a64a2a6aac4fd00924b026a0c65d0af531be25184a70786453a59dcb3b06592eae0e884e117552ab66378aac8e7b032c2d6873c85fb0bf469147078e0e1a4a59dcb3b22d934de2d285ca9a6b00940804c6f98de120463a42fd85fa37941058d549a3b03440804d1984b60bfa683c551040d33fe1ba8ca6992b142c2848d07232234623bbc1bf0d8e0c5c89291a685fb0bf467c46dd951a120462142fd883637dc17e8dfd082236bc18d84e5007e0edc36e87771bc237ac2d291150ebe32543dd81cd1a39325625284a70a16142469b91911b851dde6fe84e5192a0edc01f876f0eee445236ec4110dba37c264ac4111be11b766ee82fd1c1212f46fb8daf076e00fc6fe84e5222a1d7c3c5846707f60fd400487650fa202442e584e5222a1da437486110dba047409a8c9506ea01b236ec6110c1a12842528463079612842518c390df2281a007c467063e1dbc3bd86dd0f221c3400783fa99f71294253850b0a1234d48c88da699e712942538d412322375a674c0d10495338667084ac99cf15442bb4ce58d8646aa670d1a90b390bf620e91771a0637f417e871119be00f43ed42fd85fa33a410a8cde85fb1e2c27d8091033e069c0c08cf319fe19e417e825719be33941058ce119ce0f2c2098cfb2327119c6e042fd8cf21e2c3b582fd081e33ec233876f1b82152467282bb19c145de10c8cde84b316d406882590495455630987ed0f850d4602b850d06a144162d28db9221943fe1bf8462a08b06f435f84af1d0b38d430c4e81837a39ae09586fb0f6212ca719c60d08c5388636c87648ac713042b14e19966e28ec2408b349c2f0eb488a4e0d89a6102a37bc6f70ed1379625184a71bb302342ad83a49bab1fb430c4dd3894a128c6bd4dd185760bd26e7c291056137161db91149b7b17a433f4db9a32617326dbc28d051e08ec509c1eb09b914be2978db71426123450c4db78902121c50f4db5816648826d8cd7b0841368e6be83169b2b46a42cf4d7f8d8a0c426bed1c10ead32fe25284a3018a03240638cd5197e16fc2054d7b865245526b8c4a3094e35b62a7839c9acf17cc08386c105360c5c3aa86fb0f361fb40968d6588560dcc30c4d638cb6054c16a400589de1f843f287350ece00141994b478d7618f45a34d4380c2477a669c2ef22e914be4ce9273133d0d36153828e86932cec2974341832e477219fc6cd2365024e72782190416358c01883491d260d3410a80930b4a0cfc1a08049009600546698d430dea44347318207057638826a1c4f10fca173432e857d1ace350c73c4d6380620d2474984f1069a024c2d2833f0682005410c820b1ac6334e10c84f10b4a057c66980e50afa1bd432e87e50b99358e7358e63040e0acc11a87350fc2173432e857d1d2d0d36049833f0682012c10c85791c810d2602583488127012c0498349819238ea049c04b012638c410c8e410416154471940939d2635ec72784f11ada35c46b284cb0a86169419f833b0062004c19087950e1e0fe421183691ac60d341a5834903b6024c602858d07c9358e19d80130996108c1b48d6500623a046b18e849af700c47278d7789e24b423b7c07707621dba6b8c1cd03a239542a88e429adb00c46b282191c9a358c7284d659aca153c2ad8d678432082c7324d658ab6153c72a82131c85358e03b80c902be0ec423380e50de21dac3c5838b1abb12f41fd4d578aa2350a6a3c51306cd1cee3c9873a996732cc1b34d438576081a682c15d221933ae327847299cf15442be4ce38aa215e266dc54f0741334e2d280c902be4434378878b07f61194233820b1d123994662c55b074532ce1ea8cb2826f04dc09881b083cb142c02981e4998716940658ce71991330615d824a996701dc2a28cb29977142c92b4cb58a120dcc2984cb387660e2239cc7950def1bdc071446f8c1249d217cc03d006e38aa0f1cd1f00f211bc0f182f91b36011427981db0e321bd439c8cf5018e03940b08df28e7313cc0228ce31aca076c38c86f51966330217cc26b0e720be46db8d64996705846ba42f989e6011417c8d051b46031c0ed87190dea03940b08e1685f333d42d384f3008a0d4c18680c705f2076c38887190e2e1cd437a87d10466038c2e58271023a18341588d7c85f3031c2d384f3008a0be40ed47399976330a17cc7110e321c5c39a86f50fa208d43db82e30b99078e2378d1f00f20be40f18269197a1c5c3e887190dea13cc022830b061a33d417a82f702ae197407280e7018e04746bd8d63137218342e741e389e6011465a84f3008a32f438c8767222a078c67e87390752369467841e3808a32f438c86f5257a0c2c0f18cc102ae32cc17a4cc181ca03242078d70997b13cc118c04503b5078e063804506a61c4439a8d8704e208cc2d680c706a6078c118840f03f2355a65ac353197a32d466080c704e2076c3888735046616b42078cd285f3347c23784f3008a01e46628cbd196a031c6758cdb25560be2662cd1f08de01e46628cf51ada33346a14cc599ea33146b68d439c0a33ae0638d5c998b4af4279804503b61c6437a8767222a1ce417c80c71a8608346bb473999fa0ed468042f984ba0c2c18680e501c6055c08e82f888df347c03c83531ace) (ReplayFast.packedGroup 6 0xe3c23953af808e04029d6c54b0aed4eae0a382ed046e0b4a9d4c33727394e9e2f4921ca74b07540ec828aa74715543d553a18d421a6433f539f8a1e15029cec54b0af148862c79220a737393c9ccc1251e054e5e00d8029014d4e5616c8680a4e31fb430d85c324e148c635086a707fe17642e046898a561a220f2c1e5260547ee0ec83290b7e13728e0c23b051946de3c491b68d130a5c981461b8bee042435086a70f361cfc21491fb07de08b42e046178c361a2430b44ada38212b20a0c1412462482a9c9c095237d0f6e059810907b54e46173829b0ff92c865909294a6130a6c98443db868e17dc1ed5387a70e118a9c7d04b271b40fc1b79036a71703246885389881a10f29c3c3fd08dd4c561569314a70b0aec10053838d7e12ca8a1d14309594e0611b9110a6ff40141ba8ff2a55f046414841e583ca39aa0b4c169095d47068a191c08ee70154957877300d54df677886111de94c4e29593128f0b38b477883751dc50f6e3c283daa6f70a6c14a8b96a6f3123417487a4a6ef0a841365375837a4d5a9b9c0df08414dc611b8cd2a6df06841484275820a09d236ac06b0dc21b528dfc1b905be46fa623c48b188d4db61a385f308554dae36184b2a1eb43d42e653698a564d5a9b3d19106fd064e0c983daa6cb0bcc33f53639c9e3dfc1ba8f988f8f1f1c0345307808a445268bc055260e345a9a1d3431d214d86066811aa6bf2fec9898b6ca6bb0b1c0d8535b8bea0a6430c53598a562b429abc6c325f612ca9aac3390bd614029a9c5eb067a14029a8c0d703614d3e05c807f01064a2c99283e6a69b0ff423151dd8992131c8ee534b882210f29a4c119051d1d3e3a787dca68f3a4485f8373212d4d160408e60a68742141b89096a68340dc7388371207d4c8e7f98ffd06e2398293fc0d72645494e09f8b5d24a505be15d826882db05b40c5816e8e0f1264383927ea67f27d45e1829b181d4cf615d82fa96f32f345bc829513f94cee3609208a67329c464a8bf2a66f0bb40534cc184ae3302904c1bb24114cd635f8e84a66715a45ef53318ad215ac608532f82a60b5a996d15300e14cae0299300a65306ec6c5cd8b06254c6672793191efd362e6c58618a64f2c7c9868b52a64b017c21a8368a6470af412541e5806a0792990c5e505fd4c7e2fa8105221d4c7635f9119837a12ca3b8c7210ee2446298dc07f02ea029a98cc3711f154c5e12a9110a62b1a6435385e10a7618da989c6bd0b2d4c260dd9308a62306fc742530f83723a12986c1bf26114c2e0688248a24b033408047a5a34e44943d253098d8e47343d25307a2e601aa88dc64922354c1606a840a9d0b3a1425953038bea1862980c03900d6454c3fc4e359c6a12ca97fc14705a5165e2fa85970c324bf63f687d6a5f71ecc3ec85969903320407252f981a6092297bc2d524ce053c05341e580a607948b6d16d00d54bb62d380c704690d261a483308fd71fac30a52d18112080a39ec3210e791dd62728774848713641214d2f89c634ba70dc0411c35434602e90d0a4ff06e493f468b85c21a2a950c50f25a13a0e9508e82906f06e441b51cb8902472a283c4fb0a0d385e01f8e169b9313946e44d05807634126e2c03f1b89489e18492eca41702cc91341418282482a963c115258d4936304924ca5eb0b948ec434d821e0d3217cc04505f147960db91e48f4b1b1c3d250dd89464372979c1d903ae4bc617b92ef85fe051c16b51bd80920f0c8de50d38386434a118c4e504614bae28785110d614ba627c910084eb17d413a52e7895e1e1c1ed52e3829211da96fc4cf098e150296ac05f06c94b4e0d0819903014b462a584f509b94b3e02d81b0a58f07a414752c1838602dc0d84e7b9cf64b04950837321054b067418e7c9cf74b047418e7aa5834a8483c52ab9c5a4a8e74882191c9d4a861ba837121293a0e747836f1d054a66911824aa517129c05c81b0a4eb06ec095527383aa0c9428f913ea49b103c93a4837890212ba41ac835106e137291fc7a70f1d48ee16e8a40a443163426e51db871e476c25a8197033611e435090ea961f06e43638b0ea43f15a435b859ca43b1a64350867aa3bf070c0519158a3bb437c09c51cb827e47060dc816aa35306dc90e5177852e0a5450e51078d7e49c270ec041220937261b791a0952b128425284a3150a2a5423e8a969ae7119c6ee4d5f8192357a6aec2530491356e06480c71ae516ce25284a30b66102a69fc0c9255934ae2da85ec9a23010488381da98fb31f420c8dae99ff459c0724cfb89f615442834cf3a4e21e5e3cb87ea992b1afc8dd4c8b9a5605846884c7d98fa0dbc272841d19f2010c19987690e36076c691476f88ce35743b7400f8a8a003a63fc0351c3931f625284a71a7a46446e44b4186f2118a293c4e725ae00242d545078cf215da282c04103b5038e284850b0a4e33ec64580e3092f106c67c40e38a12142c63f8cf30a4e33ec63e85070a0a12dc25d8497006a32540ed87110e321c5c3c586f50fa2038c2068d3e81c703241fc80e307f6172c2e681070c1e18f45a04c9d82c2198c8824c7f8a4e106467d45278a4e010c25b8cff06661da438d8c9c98fb12942538c7f232231f2293c5090a1612dc67c8c95083a01146798d5b096e12ec29392a09b9b01040714d3f894a129c69f91911b9932760ed8c949917)) (q (ReplayFast.packedGroup 6 0x4edc2af86a10d4e1b044ca82b706fe0d041a2835507ba0d6423c8b6105b20bbc86d82010eaa1d643a9808f0f361ed4392835f054228b49ff825500990d7e16c86c127ae07d4149825b08420fbc212835f158a462441b848b18652b165dd809518690d7e9868a96856f265436094352862152c2bc84f509fa179c98a855f0b022d8416c82ef21b61d643a887b50e8e0d7c149829b052e2b7c15b8ac4945b0a340cc80c2856f0b642319111045a0954210842d07fa39ec15b883713f10d7ea1886c116c20b6486d87510e8e1d643da82ef0bce4c541af82a105b2118c888822d04aa108421683fd1cf62ed48248c37056f2eb415b8c1a86bf179ca188b6105de0d7c36082d921b61d443a387590f6a4c549f38a2d233a096c353915903ea06649eb8061237d4676360842108c610b41fe8e7b177230de41b848b18112ee65d68c1b24ca2b5a1afc6c105b2436c3a887470eaa1bec98a93e70b021a9c56f8bb901be096c93a810308c607d48df835f27ad2ee62108463085a0ff473d8bb594f229549328a2696c3179c9d04adf93322b7c4cf4a2d8eb21c143da87550fda1b045b084af287202545168a5b977207e45714a2d8ea61c943ac87b50eaa1fb436084af05ca087c04a8c0b17061a2462049958d8250d4a18854b0af213d427e85e727ce157c35786a10b021a9c04880c114b60a4c14d81f503ba2ed41bf834506aa0d649eb8cd3286e0b6486d87550eb21d443a9879b0f6a1c148a387470e4a28b406f804708224c6c23b8994976b152c2bc84f514b60a4c14b829b018250d4a1893e709fa179c98a84c10abe16043538ac519a630dca1b4adfa6d22682562c9cf13ae4da44ec4a5b8182152c04886c1286a50c42bc93e709ea13f42f39315098a13042af86af0d42160435383170eaa1d643a887530df61e6c3da8705228e1d1c39293a105b20bbc5da82a103ea07748ce837f068a0d5451680df04aa011c208828d263611dc081812b132b26540b28191027a04fc1148ac4932b26744ca9265131d28b6360826908420a041f7928b084a04ec5dd943b15be28b49f88a5aa33b130461bc463262e46a25dac2d90d8250c418b87530e4a1d6438287b50eaa1e6c060809101721abc35086ad233a46a41bf834506aa0f7421083ef01aa102c23c813b287650f42128bbb15bf122c5da8c370e462b7a212c5f308492eee57293f1177550f69868a2ea87712bc0b58a2f94ba28bc9f8c1f9043d467612d804703ea4c6c8ce51a981721abc356842108c64d3c06a843127e12d8636084af287246a45b08bad0d122ef2a1cc6c1149a29ec3448aa4a86f0a849bb81f504ca011c14093e3014d50d634c91b2a8670b945555431a80206ec0db899ea85f1004231541b8d42052ca0d82d694a3294414a89a2a85b45dc5c948e991d2211a71ac6bf1c6a441aa15c05703cd50a607e8186a21f12742f9910e8ff71fec90c53c3a7862f7aa13c47f14d950960df84b2a83b122ca0e519d8d5e1ab4a04919d03d93a1635f85f31d09508e843909906e23a4aa10c10f28114f3e11b93cf05a5362e2fa82971b154c463609310a61f1afc987541f86be018a4c9c997052e264aa0ec13d095920969e08297104923a6496829511d12c862468b20a8371abc35680d326a150665948b2b192a28e2a0bc4d109ae1642a0ac6c106254ede19293b6a82712045eb4dbd8d421a646de54118b6a09229dbc327276e503e05c83e69487290c58f540d8d7e1b045fc4d8b8d82362aa05c0b700c54dee4ec829713dd4afe9bd92bea6531b04994540980ba4f5aa03cbcd18520a6c4fe5405891611f454f54038be617d45c55401837e06e40de8996a7ff4b1c93b53fd890231b29fdc51706c54fe605b811500c54f9e26093e6a7ef008400e801303d2438403153f5a15a0ea484553f398ae02cc57553f187fa055494542778d4e10f413b83292441309653a848117ed27ee4fd829b18494fbe083810516ed090e9638242916b22d4405829b1041236e36083130eaa1fb498186190be6236a9f6c9ed036a29ba9f5c29b137d4fa627a939ea6bf2fe45e5852b26bd4f9e2618590a7cb123c2438c38a5cf13ac980523da47a0592586c0b325cd290e52182dd16194ede26793b6a7af1abc35086ad0d324f5a9f1c6af0d5a4f8603f807d0361444e35786ad278a465488953df81ae0af4122405b80b60d9a0c9c5f3068e064c21553dd87de10a29edc55504054f6604481b0a7af45e40f653d585ea19fa9e9c171014d4f46125829099a708dc66993cf83420a329a5d22718ad46fe9a58462a287450c8df53cd8026007405353658bd24d923fec29b0ff91fee3fd929488131024239511b803a0d9a87ac499223620da115c5f5061202cc91387310fe61f1411593030c2a190c32381df09c643d29e5c153225d4f26244847f16692036240813f10194f1e194928912e9185e97e8616a78b155410053c3890e2f5a1ffc5690ad62cf213bc3ff087907960de93830f621fb435f810504ee07948d153c190560a6446a53bf83b20a423c3c34709661e1c902520980420d9a6b2c4cd09a616423fec1070be606ec36082e90ffa48243aa879b0fda35929dec13d244d4b4616892d105a54eee0a7820286970d2c88b53b98d421a9c12093b3a7660a429dbc4d50b21074e0e9873ca76b074c286873ca767068416b53b18806) (q (ReplayFast.packedGroup 6 0x3ce1af854b0af24f9c27a85e7038e456c13b80f28bcf152c2bc85e706be245c493c2f301fa09b248bc54b0af24c541af808f0d4e245c66994350abe152c2bc84f50402160449384fd06fe11041a28a2f145a27b45668bd914de2e8c5f4809503f20b7c2f98107043f087c2154927924e28be4f88a7317ba2fec5308b60924f249c516d4010d7e46ac5ed8a7117aa2e9404a9142924f2fe45668bcb174614ac0fc9004922f152c2bc84f509fa4c541af808f122d248e4f68b6d0532297248bc1f527ae004c00e8061014e0dfc73d89e3179e2d945e18a6505320254767435f811e152c15681f305420aac1af82f304ee15e4051834125210d7e9db8a2f2422248c908855f0b020d7c213c9f117fe2fec0de8ce486bf157c2c0892728021afc1af91ab13dd0d7e9db835f0a96157c35786a10d5a1a642f4867f05b2096c19b928106fe0fbc22083450a2e164405c835907ba0f2c048809b0182028406a802f1116234c4778917020a07e410f8426924f48442a593b706be15cc14986a10d3216045fc8acd123e2db45d186bd061217d42f4867f04b60cdc940837f085a145c5f4859109ba127493890e30f8619245f849238abe160449189f117fe29cc5fd86c3036a46aa491c5730526157c35086990b0228b42f4867f14ba06f435f91ab04571afc0de849905de19743508581159e2dbc4928927124629c45d283090bea041409e81f921ea08ac5f98b6317c529765fc8b6d26262f2a517c2930a96157c35086990b0215e42f384fd286a19fc16c82ef04b629741bf844108420d141f78c33175a2e840de8a7317ba28bc5d34c33932e27944f689db037228ba5d0cbad037a1afc5d091ab17ab2f6c2458a7097431afc25787b10f5e1e6c37f842517aa29ac9c98ba0975b2fa45668bd914de2e8c0838427012a07e410fc7990e4a087a52eca5d13e229cc5ee8bfb16c32e9c0da8a2e94bb28b49af81bd0d7e4e0c3d987d90b3a2f6c5388ba5145f0254a0e4a2d93de278c98989cc942b27bc9b489e28e031e6c380408f811e0bcc50a80a32851208e14d82971045285604782f30a962d842bc42778d421a6417985e70cfd023e13b845b011d232e35786ad012202fc8b28164811f1a9c2a593b7011e15cc13b82ab1582071ca1a855f0d5e1a842c08a150a46143c9f485910bbe114405c915b274202441e282d905de0f9c1a2932506d204e4945802101be095409d92a10b820fbc51681bf238e2b7c3ac88cb0e0a0592516ca2d0d8a2b7c2cc81b70faa1c945174a2d97222a9463081b702ca0424380879b084d285613b82ab038e4edc04786a70a9615cc56088fb992e50240fa42b785ca0b6c52e4277811e15cc9db94350a96157c34c85810d4e50c413b8a15056e2b0447d85230a7e28b43ac87570fb230cc6398aab13064a8436387b5106e2eb49e58c6c98671b142cc4bbb8d321a9c5dac5df0c6d2eb65108983172e2bac5e08c6d020a04f4871934a96c74ec49104a15a86a50c40478573276e152c2af86a10d32160435382b7158223ec291850f27d216442ef80b90cfe0b641778adf16c646248e38755119612042218bad25424ec462e8b8d142a0a5430d4bad804225b41b4838f07cd10261c784089197471c3a9872514be28c40fc91c9043e2a7c048834111952d8e2a5820117222ef450d8ae703f20a547ef4adf8d8a16644cad1b523a923ee35382b704ee50d4a18855f0d421a642f4867f0c6e0b6451687590f6a23ea15bc277286a50c414982ad056e1d643da8dbd05b2157c47dc99515d231cc8fb8aa684ef023c2b993b70a961a9c47d8277158314649d2868911c109de47d82770d8250d4a18808f0abe16046de82d905de436c3a887570e8e1f6456285231b1616645278ac113b22d8c14d9329027a07e434682b8958b152c19b837f0a2e16441ac93d703e9284e360860d0bea45dc6b548fb84ee50d4a18808f03e64edc1af86c105260c5c3aa879b0a96157c35786ad1b7a141c12d8337250211041bf83ef068a145c212859101720d641ee83cb0122026c06080a101aa00bc4b1889b0e4623ea1afc54b0d421a64177893d04a619fa13bc6c1286a50c42af858104ee0c5c86d829b05ca2b7a13bc60d286a023c2b993b70a961a9c13b835f08c51a2604d80a121c1146615093a51b6d0d7e15093a502324d248e08a1284ef1b043ac87b5286a50c4259943506be023c2b9860d08c61d543f6868927d24edc2a5851901360284089827686bf1d643da86c1286a50c404784b306bd24f68c293bb22e90d7e2b9854b1b7a141c177824f04b60d7a344c68912790d7e30693e9276e118c1af83c71589146630684630a964fa4470827783ea075428c93d70b22018413b4ac5868223843a887470eaa1fb430693e90a961a84353846324620d7c1e0840d08f210f45dc85170d121372470c1990352030a344c6c112ee1a24470435f8ea21d1c210842d07fa39ec5dc408f8a9615e49f384f5011e071c8ad82ab01e707d4a10813927c603cc053408f8a9615e498a94350abe16043539431011e0d7c51649958d8e12ca1afc7570fb226541af86c70b3a311c5554a2da8620adc1498a2d19a629848e391d518e528b6528942d05ca471a4cac7590eae1ed43ec918d06bf31cc1aac6c50b390ade18783170d8a50ca047d4352862152c2bc93e7017213d427e85e70992) (ReplayFast.packedGroup 6 0xe1a8a8c33322a20fd62d2849b093a0fd291fc49b093a16949f4923f07e94fa624d84990cbe12429f1c07d010643aa1c3c077070d0fde24d849d01920fda9e0c17d239908ce2d68232a77715141c553b7806601aa9d8d3c5040a43aa9d3c30d0bfe1ac2662c08d198949560309254a7270bcc34153898bfa18da867d0cf03d9495628f83669e530b0c92a4f1d9e6a3c741d48f288b7716ec2db86b08b6316c42d786b0a707194416b51638166458a0c8c6c7032117ee27a85408bf317ec2fc84dca6ff17cc30c53758d9219ea235c6910b3d10a62c5830909361d543ac87510f36489c3e0846b085101c60e1818080df009c1d1400180e2000403740a581f202940c353698a9e0e929b2c36327f623d628d86b091234bac2a046498c92062a30bc52b0c2e186a395c5890b3a1cac114461b8d7a186a399c49f0612162c39982288faf224447a868b128d064e2c386bd0a56167c3eb87dd0f36064a9afc10f0271498e0ea84d10992498a0c9c78903254d5e193832309aa131c2bb83c8a4131344904534b81e2060a9a4c63f0315498626084cb0aed1cb62a685768d5b1af435642b98bd21a0a10fc6c1032306fc10f418b85b607e436285890316089c0c7819124c1062e39691470e921d4415c818b23a948966da92250f121cc2073cc7d1bf903862798d3e8007039c00180e0a62f0c9498b532d8d861ae46004c7598ce31d42438aa49c3b13c470e4d31806a34c2868c0d321a13fe62798ff893af19444eb53298d7a50328e0c603238109d614c8274a40b162c90251e38c9e478a991c60926911bf619286fc94bf297c9b553178a2e13728dfc2191e913bf635f84ae9d833b3c7ef820b1ed130f61db8ece8dbb1b7461e49939d4e264a755d177237e3bcc1058f9a9d4f3a9c7554c339f5630cc77e4ea78436084410b8ea69d572944755820d1d81294610c8a50a62b143c2c853139eee3b741058feca35b12045e4412d825a46b4187476389221e9c3b152fb87523baa946c08b08e20552938c20b1fd1342e27980451a1548c6752820f1e7147be0af80e5001a025a8ecc043008a3c0a002c5a7000a17328e6c083078a029a8e4d0b321220dcc74551bfa2ee401a8d4c1c922b133863618ce0a1ef43dc213519d846e46128c6c6c325f612ba8bbd177041a47ba8bbceaf04263d428b2c4e706e601545d64ed39eda3b4c1058fe294a3084c10d8f4a856f0adc5285143a1ee475289ed3e72739359e0dd8d66a1ef46d41aa4b8180f62e0287ac4f117a93ad610a82091d6938961048e24a1cf014c8b650e3a1be461a808c4ef1f593fe627584e51f553b7e27384ed09e6422a6dec039221536de2d385cc9b2b16942e644ad891606e42564d6b85ca2972516c2dd1459325e2c69131281d31b681b8e7106ea412a623d37f1cc130de73a906506ea414a4e9c29713a530ce105901097ab014c5d64bbb80a613b45d6c03721ee076a5d3c3dd22792e867c38ff90412415a5b4c7f900724cb25b1c0432215171e2d285c696c313b40ed4a5194a229ba562c055251928be5178a6505be2e6a4e6d43113992b0614d8a0894bf1b0c6ca4a5d8d8a35f48ec4a55a6464d0c106931894a30b7c5d14a2f85ca0b6c52a4a2d827a372a50ac1b71b1527a614c8b6893af0bbc16a49d1a712118a474c8e914a120ee361883a939b50049f649939dbe3fbc1058f7892473bcc833820f200d245e16f8b9c8e4715ac39148fb85ca0b6c52f48e98536264a465c019004e029a41dc56b235520960fc8db48d5b4dac2958d948c3714ac2cf45e7837e06ec41d45d7a2ee50b414d89d6811f023c9d34597837606dc4cc435f86be23a2230c873090225b2213c6c5062d102614b829b13a10d7e412829b278108ae5c882951435087e8e6912281e707e4112408f811e152c2af86af0d421a642c086a7276e0d7c07992110ae608ac0e38ac10812148c28785910172477c213915901220f141f383450b2e11842ef845106d219fc08682d902724a2c06f813b043e175c36185990fba1f5438287250bce06e40b245e7944a4fc452945d796de29c45f581b9021217dc21587011195087e5668b6d17462fa40fc81090bee087a2cbc45b27d11026353854b01e615cc1af93b704562b040e388fa84ef07540fa422b8d421a649b280f30ae60d7c9db854b0d4e2b040799211276e023c13b861b0a7e165c2a585730a1e164421385230abe1a842c0822b135627c44f78829132e27344ed83090d7e17d4950813d03f20b7c87a85990bae179c4f5840913d108ae34c858104561b0c2cc87d70fba1fb43da86ad106e245c9ad892b21c62fd248bc8d321c62daa115c22b17fd1ab6539935b1491109e177893d084e076491045978a46157c2c08bf917f627b45b686bd0532165a30dc50f0a4615cc9db854b0abe16049f4861b28021ab448b935713dd245e291855f0b024dd42a582010a1e16443508acf124a29c45d292a103f24ec45f9848120051ab62ef86af0d5a1a9c177893d084e0764873461ba7d2177c2a5852324224edc2af8bf9159a247c5b68a6f2542109c5d1813d03f20b7c2218be90b36179e2c087d70fa6186c8a38747044a09c415a442785de08f449e427781e60d7c562835f17764844047855f0b02109c1af8bbb01e615cc90893b7011e157c2c0892328021afc50a91ab04574afc2f4822b2741))))) (q (q (q (ReplayFast.packedGroup 6 0x441c2fa87a286271fcc3fa87b50eb620dc18993c705ba242a333c6670cd1216e08385f30d1919a62e186690d7212a424c8325064e0ca42469479103a21e423d924708e606f442d813b0342068c34f86390d420c141f6843d10ce21a408385f3109e1a362c58cd88cd31a1c1938329037e0b9c8d3912d0f5e1ee431c863d0fc61d6c23989111071199e2e186b906460c9ca37866908fe252c4b88839037a1a1c173939105361d543a987ed0fc60f2430a855f0d1a199a334c6b9095651bc35c87af0f721f8c3ad8669037a1a1c488c2e7272224444b84669a8de20e431e8fe50cd1433614d8686929711fc244894a9fcb0b9c3434ed58d8e1aec4c04e1785d2512247fc63f0c7a23fa498c309114524b6362859e9253162445149218b0e463248ec6ff0ea6471a48cc203059d24562c4895892273dbc7f2820b1da9244631e86bb0cd1243e2ff828a91e31dac3af8e1691ab38841964895828e0b3a42fc6b9101920ee3c188ba905708dc14582890d3e512a3f7c58911291436286942a8f4723b423789668d27162441d414188fa0502343c82b12421a4c498802d004600a4191801b064e1e0c48a868712221fbc446885f03721e8a446d47d00520c8c051943c8fdf1a4c4988023003600b401487830d0e2444a3e891d105624841918481287a028c42f47a3a91a0f223c1c325064e503a343c6931262523c415891512421a4c498888d08fa0e0c90581410f061e0447887a30f5a1a1c42f91e703ee4892343c7ef0d0e20da415c693242224c2384c58919c11a4e32e93570d26217ca37891d1226120c32e8929286e159c85d4693a8e222341849397219a24b4a3b86b5292e4a5c49086930e1220143a4921a8e13126c24f891d23b62452349d29712421a4c0da882b0e12112c48c47098d260634a4890cd125a1ad4a4b888d061251c4a3b8329064e23c423d891d09361f0c3cd929712424db4229890e8d2751c4194832711e211ec48e813f219a24b435a9477111a0c24a4b849b0d264a5c49094950e12235448c810728e52356192832908de112c46a8105105552461938325292151c619383290c7e51c294bd497219a24b435a9477111a0c241938329093206e424684af0f5a1ed43e2929728e1525e4468325064e16042c583e512294336a4a845512421ae4866891d088624644468309101a041c22e882aa92b2234192832701665242866c44312321154490848d0d7222341848325064e0ca423d88f108e6491c09e86a103460fb448a80b308ba433441553978cba50dc9cb5493a13a0dbc84453979226055c1918327211f4e5c89a43ab86460c94193908f20f20eac84b5491a81e2452a3fd47928fe21f2a47d47d123952362af89290b0e3382a45c32506520414083948991c6521e2378960a90b0c8c192837ea90742ec840948187564282a3fc981090225d2712ce291c4a388aa3ec327065233aaa3dc58719c951e6a3c8487091a25aaa3cc87108fe21b2a3bc325065217d42f988d508de2462a3ac0fd084151ce22b882aa8e323c431e847b123943ce0d081990305403e80790f31f4d403e1048217201d51be0a49246a8db08dc6ca546b828603ac0c1416f82de09b2a34c1c124d1519e27d85788ff70b8c3fd5465885a10820b4c1b9090205a289bc48d037244da9aec405287941462a5854d0d613fe6140935c9dbf12043d245478986151a692c3ab208533fe57d89c9052a2c7a2edcedf1ff23e1c2708f848ba317442ed84dc98f71a5416a4645840607fc2ac82d28bfb146c2fe836a8c8305f49d7446d86d6132c1d243d9878a31ea1ebc4ef09ca41421dec4e50a160d221a5c4f31a4902c602183b719fe0cc2056c383027e1fbc04a846d0d1e190432283bd02ce0efc1f983d907ae13ac02180ad01620d2aa31d2711ee551862b5848b19c14abe30492aea8bf147c0f7911103d95176046855b0405516e26684c50a810e7e1cf8718a8b30a5487b5253890e494a9d8c1ff01764ec295bc30b256d48a62529228a8af488c1265455812a372a15ac13d05694ae62d280c9257110ee21d836aa8a7072404183e90d5e163c9a754518ad60d52a27c1c30305513695f8a2088d71af43aa87570fda1f642358618a897068416954498d7604fc2438dcaa88f157c33e544580a64f662728375193502160ff808527b124464898911005d20c6418882f005d510e405829b138108ce06582328e3f032c38f54418a9e0e8aa1fc5370a7613729b0d361036150f61e5936907a550ee26884c90a8140462729010a873135c2648574a86f13542638574a6a3132c2618540a3330c3408893511b2b17fc146423984720a221edc58b07b51b4619691991a5d01d60e880750da135462788d511b2950d627a8576a86716941fd4b6b891a06e48964b5d84ae44420a8c51306c505360a8814c93d72d7433449d593d60a6c14b89d493d727ac14c8b6aa80350041f5543189f615d2a16c091079550860a9865b05a550761158bf88a930c9c27d8548829b0534017540d83864562037c06f09b950261f283e70d4e50060d4843c88f7054c23d46538ca6195c26e53fba4c217ea6e2c4ef1b894fc605c83eaa2a313bc8a853eda73e150428983ea8c03144430084dc8f2715342a784728a93153c26e43df8f261f921c6c49f093601ec2a4838c80b70f7c02d53c1808e4f021c3c49f0936) (ReplayFast.packedGroup 6 0x1a32016ceb52461008e2c3858b114d006e00d866912fa006c0168847037a1a1c3639425004645fa016c6870036115c4be86c7284a1ee43ad81bf21b6008e00d812905ca202c2b388788037008c056801b088a071c153935f01ee22f2011c0ad07e2059c00d844511ba0c4c343401b864a0ca41c1846f07e2059c0568129064e0eac96f94090d7e51f401680230052006c0f2931d095620e4240847d103a223441841e586460c9473d87ad0f021ec43f686bf105a235c49a810505324d6c8d18e81006a07943b99204875711041c1c3f102ce02b4094947d09b2131c26a8323099e0c9441a895f037a259423183f306fe2524291847d263a1ebc3bf878312a60e0c2af892087070c8c193878312a60e0c83e836d226a0eac89c809100aa0efc2b28c9a877f11f41df83830f06254a1f9c323064e0f242af878328f6254a1f8c0ad087e114c1f9893682cf02b44b08325064611040b3893e815b0fc409480ad08ae0c8c19484b111850fc605681290a52184c3438881037e0fc435688c68c2714a422d88b88a530c8c19484b18bd203dc2104319864a0c9c1f240ad825251f401680230052006c19283270cce184c4108839103a17a409f87a30f021e84294883f0d7e12040dc87870f5e1bfc3bf808f096220c405683e5106502b64088319015912c619183270652108406f942d096114a630985288f4704a4a3e88390f5a1e1c41f852988a614a23c3c6bf106d184e30986fb0eaa433434386c11b09184e09486130bd2041c1918329219a1a1c9b992748c2719a446188b50c2519a690881288ccf04a42b38821116a04a42b38613165e230a309c10706460ca435f81bd1c6a39ac2e193728acf0c8c19485e928e914a641683f386460c940b3d2df1cf504a60948167119d0fc62c488c682cf136426381290bda059c34388b5101620840dd93910eaa1d6437d87b507e6230c1918329084210fc06f83f111790fce8d3847f26f222fca37885287e3041c93a41679fca059c343436f83da07d20b3c12908ae059ca3788c32406214a0b3c4d9098e04a42f683230652059ca3f80f10841059e8c488c2825304a422b816706de0c54343436f8d0e04a41b7887d0382263422289670be6059c07b83f307e24c421f9c36f10fa04a422d894705560c8c1928523271e04a40e0898d01ee0fc614b90ed11d90dbe094845b128e11144b3898d0556059c191832507e24e341b743f1825203dc4c681c721da23b414b868687a3162c3c3436f8be64c3a189c297043d059e0b3887113020bac094816712fa116c49f831310e21a1c4bc892914b90c4e295897882cf26044be86b5025203dc191832928de25ac24d863d0842116c2e1893f12f2059c49889290a5645520b3c325065217cc2fa9488825304a4189816710e203f41b78979125226044be86b5126220fc191832928de1084220896b0b8625841af863d0be61f0c3f690cd0c290dbe4bc8929130225f435a893106460c94194893f0a5651bc210846312d6170c237849b0c7a45542fa88e28627059c189845325be10fc1b7887910c621d4295887506460c9c9ab943710ca159c9fa90c686df114c96f81c907e6135418c8323064a0c9c194946f01fa10841e8935707da170ca1888ff0c260dbc4a18817126e24ec49984830ace3c74863909d2112431485585250a5237241f8838522390dbe1af86690ace0c8c1b7908b211214ac241897086df0c94333836e8cd3253c4a487ef0a5617cc8aa4667864e120c1d489710a5642b21b7d0c706de4272309d35728de0c8c192894112de2534241856d2926431a1f9c6b70d6a26121f6c2ed246d0f46181868686bf127424d895e8627059c1918329131a21f407e84210b86114c21f894712ce26242f986bd0a56184c3f887d9226622b20b3c15706264d5c0b38950862704a4189883f12fa228c3c189570166162c35a81b5291624c4192832706520d7c4b5924708e604ec0d0869f0c7210f4887896086bf1ad40da948b12620c94194849b0c7a04fc0ca931f0f8a238c2f994868627055c014801b06264d5c05343138626131c26a8323064e0d7c1e5857c86bf10fc2298323064e0f4401680230052006c4a78831126625243fe86868627055c0b3c3a7098e135419183270afa423a094c12902ce123435c81b9095e1ee43ad91e50d0d059e18983230652059ca3a881c82cf0c4c191832902ce51d443c416782ce1bec3d8931c82cf0c4c19183250652059c23790cd28ea06f4191832910d2041c9b9812a82cf0d7c0de83230652108406f80fd0256041442b412990961e8c4c686bf037a206418984a909320c6419183250652108406f80fd10fa4c743d887af0df61e6c37f86690cce1fcc0b383ed025604a414c803311da22b4237830912ce118c406927d06da02ac05783f30da91e8e1928329020e04143d143ed8cd20c94193832912ea4f1c9238473121606840d1869f0c721a84182843d07da259c4ae885b11591fce43e8323064e122c1e589508ccf21f433481bd0122199c0b34669827604fc92389748ccf024443e84a9090251fc9e39247121604ec16f816486270c8c19385c30cce212c4c681bd0d7e0c4ca3789750cd212bc23e895101460f2a334c7b10fda433433443138cce263442585c310fa0c4c34346698d7e0c94194866886271afc0de832506520a6c18986698c2a)) (q (ReplayFast.packedGroup 6 0x13242bc856689ab13542c592111141162e30a858b239e222a343c58706a9159e0eb8eaa89ab159c44e832306320bdc343814909aa03f403845679156135426484d709a2075c2b3847f1142115422988a50aee22a444785410ad214ac61945679156222c2c585668d0f2134455831905f60c8c44e888b0b16121c2b3c6150d0e2d1a26ac6150632028c26a85670c270c8c17d44d58b16222c90888a1123a028c90888a1109a135404886150632162c44581d9239622743278323110e0bd409e816501be17a433d861304d1185644581bb037e185440f4567915622742b386878ad222922b3c88b0d7602442c592530146213226ac4d509b3132426b857689ab0c6426a884d05e621fa26ac88b114a0c6433b8671078a157c048858b02ae06dc97a875923661c1445091cb113a0c8c23c82f50346023c875947b112d0c6637f884d0db6024418c84d50acd0c660ec84d70d0e228418c88ab127a221c44586c70dfe213426c8a2c8d0f1a1c26484d7242215da18cc58b1116471c3a987e30d8e1bfc42686870abe07640eb84d5091a0c6426c863905a11bfe34384c909ae1b6c05185788db7162c0eb94630db51bee2c381bf22851b6e2c58ed88d7f3dcc346d2711db11a1e2c586871ee513562c5888b0d76512444e8323110e28b426a848d11411a1e2c58687041a419a343c1d71fd2162e44582db05ce221c455858b10fd19a60488a2c8ccf10cc1b4463f83b218d607b82688c2b115c450432382a60c8a309d21111421b2445482ab2612207a2b3c8ab10fe162c443813d0bd248444508481113a193c0dc81d904d6099433f80df052622942b3888b25ea0b6c91e456790fe22ac2c588870ace222a2c5c1d903ae0bbc8c2456791561b2c45081bf0d9222a4359887f03b20b740af94150eaa17a42b3867704d6099407b82a1103e04ac4414567915621fc2f4809103ae1a0c2b3858b04b63d241098ed28b17075c78482131e01159e04881d70432082c769825b1e2115961c7918089b3221c4268565115647943a8874709b11596443884d05ba48448c488a089b306dc16e863f2432084c8eb44d5867e22a422b843f08a6207c44d8d67111d07160e28180847f08fc16b44cf80360d0404f9234825717d408286fb0e7e1fb409582750c2a037c93d44c786e200e4029827122da1432258c42d1a85112616982cf07e715643d54029837e161c01443f1a6fe1e5c94943d18c3e18a4358435f984e29ec2438c1a8653142c2738530864f42dc2d69024864b3b64831815f1e310c8e0ec81d70cb60b5a18cc48d0cd500a63628da280371a1c1af832700360c62011c4ef0665006e194802300360c8c1928e7b0c6a00a41b890368653008c00d8323064a39ec31a8e70864f008c0c8431987e2006a014c023064a40fa011c6870652131c26a8323064a00a418c857700460b9c19389790ad24d0a193d1d10d0d008e011801b08ba212a18cc01b089200a434383290046136426384d5099e1e0c18c8833106a212c17388430b0e15a490f91430fba063c8db402987e600a40118843003611443c180290d0e0ca44bc895912ca06fc36383d1114d00a61f980288633117c00d40298052008c193883e80531a1c0df91cf0a520b9434386c5284a1ee43ad81bf239e0b6400d86c900521354101831923ce19442b388530b12177ca238ce486331a1c0df83290046006c41388891162114404788fd06320f4447c432980460d7c416832788ba006a011c3f30d0e008c19381bb118614a4458432780460c9c2b281bd0d0e0a5429488d0864f0c9c149835f00360c942ff802306460ca42588e7b0fad159e97a884e86530c9c14980230d0e06ec194852326d61ecc3ec86c5239e167c16d858911110ca634386c5120624a4194852305b635f486d4329803617fc25889810d16228a193c9790ace0d7c34381bd12820c94194846f12ca1b1c19388a707a2503c4ac45678d0e0a54472456591c60a54343452985b6473a258c6c9176912ae3a1871287e3115449f435f88b2006a011c687052a008c44288e50f0623640dd801b06be1154471435f8d8a162c8d5936b0f5a1ee48a3875b1b6a08448ea40238d0e008c3c188bb064a0ca423788bd0376006c44083f311861b1c1e888b90a7e5212011c01b05261a1c0118455003608dca3681a10bfe334c194832708f60d7c4ba896b07e251fc43682e923110d7e00d85ff19a608dca3681a102060ca4193847b064a11bc1af81bb095626041f883bf10e10fc601484d507e112ae00d85ff19a63b54a12801b046e51b40d087b90eb600a426a8203059e0b648e343f388aa006a1f8c2ed12310efe181813f0db5008e3438295064e0a4c00d8325077e17fc0118cd3110202cca0788ba80470efc14983f10046006c3c183f308aa228a1f9c01b016611544ab43f1803600a445688cf016651b411b895d03420fc2011c3bf0526006c0148023118e229ca368237016606844ac83f186321a849ed82d680470efc194832708f60a4c1f8889f08fe1e0c01191a70f661f6490f43f1816620ec2c48329064e11ec00d946d046e068448781dd0f06255423f91a723121eb416c9147059e07dc11243bf864a0c9c44280b3281e23621d5c5ff051d0e0e10182d4862717d414b861483cb40d476841678d3e19fa094c13f090a0b94a2a40238046245444c40ad893e) (q (ReplayFast.packedGroup 6 0x35546684845908a2d5a42bc4e309ce34ca42acdd31ad1214e70183af1bb90eee25184a7229e380c1dd8cd0805b00b47d98eb904163cf2428c25d16b917862f085d309b9213e02183a9065d213605d80bd0f5d190606886409097049495c433589de0ed432f8e21066921261268249049e358a423d3c9166e120c5a548459482121c5a548438b122b7a41fc71116c120ee0ec81d5054e39da41cc3691cf520de361859e906b16246724533820a041c299483380be4b3a113c587044d20c602a9116905b02f401748278132027c3c041c182920702411c3c3104313f489343fb81920fea40fc4d10a2a144c031802e903b0a84153912490372ac45898b1715e20f6c58c481997c22b345b683db17d1205e5128a4914d20f6c535481580fe4f4a409c1b928c11dc635386990c6d14d604d80c28a671dc428644b78a6a12dc29945d18a2e23d200dc01b0ba1204600d943e80df006c03746538036194a300c01b0c01053600d814c9007006c8a547fd803648d22fcc01b0bf11fd600d92068fe7006c871468980361a2228cc01b0a311fc600d93f68fdf006c9ff47e3803648823ebc01b25411f0e00d92868f7b006c93b47af8036496a3d6c01b24291e8e00d91208f43006c8b04797803644fa3c3c01b21c11e0600d90de8227006c089402f803600ba26ec01b09b91df60ec81d5054a243a3a9c481161d1cf64308939121a385c4a2412d837604b20e9c50903a51c3623b943c8e0f00fc197441f8372107a363c58912591ae6030945e8cd7193c33d422f89b608ba334d2f3002108fe0a5823e8c8f0a94a36443b8a3610ea321c4f32021185627385048473044411c45e38d8e4cb22c5c2ef2339159e0408f2888bf00ec8f7441f8d722c82191cc9727e1090e2aa9112845f180c121422385364cea0efc0bd2485072e26b81d7286a3aaa095c1fd03f222ba008c1fd002207e40eb82231fd100460ec81d7025646140e592111202241436181fd0b12004405182231d4e16743ef875b03bd072e0ec81d70256461400881cb03fa07640eb812b230a2414477858911ee088c0df82278ad6450a111c1fd0992135c0eb822303f2089c2bc9244844f089c00842238022088c113c0a3044d088e11181d903ae04ac8c284c909ae15e447b856b03ae3e6c1049006844700440ec81d70256461411180a303fa132426b81d7120a15e40fc9244844707640eb812b230a088a113c1d70ea62af4761422383fa075c48281f90ea63b0a0fdc0b921d5072e59789008157208c3c388e680230044908812a802300440fe81f9015607ec10681d903ae04ac8c2885903fa07640eb812b230a24142c481ca83f702ac7b941dfa38e23ba0e5d1f911dd02ae0ec81d7025646140fe81f910b20b94477401183b2075c09591850022077c47740118022075c16f8fe8802321bc00882db10b900460e581d703fa21cc0ea8fb30b12204c42e8e5b238e062c02987510c8e190c00891470156089a0e5c1d9025621442f482648023075c7a581d91fae07547d981cb03e63fb472d850b09ce00dc38687bd00221df4117925683bf07640eb812b230a162c7f4412b844607ec0ef812b03fa0c8c19f841f03f223bc42c8905120e06dc2c4856915be114c29588f2883f132426b8577044607ec0ef812b03ae3fbc2b4890510e6249490c925d23c90c8e111832303f604ac0fe845f03f2107a22fc859091a240220fc22303f6077c09584c909ae075c2bb8fef0ad219a44bb422383fa075c0ef822303be117c20f84c909ae15dc0ef81d70146264a22fc12b03f6075c753856d014623da20fd43920cd0c8e0ef9062844707e47f441fb83be04ac0ec81d706460b3c3c08147044607ec46f8855036e121ca248a51168d07ee0ec81d705a21a541678147064604ac0fd91b304e7107c246827283f707640eb82cf028e07ec048822302561aec09d82d10c720c8c0ef8dcb0c2a1aec8eb866b037e06ec401886f10361d6c22f8311052e21da20fc86b08fe21ba139c48712d1088e0fd81d903ae0b3c0a3809110ba04ac191891b090e1e04469819702760b4434a863903be07f418481d5096a40647f58fc5123e09cc11186b90e0d07ee0ef84c909ae075c2bb899283bf04ac0ec81d705ce0bac2b3889510b904ae0ec81d7125e04ac16d82e51212225443d412b925e077c14988cd05420aac15688eb1092262c0dd86c1282a04ac3aa41df919a07640fe879703f207ec13285e303b209941318909082e1e04475892f03fa072c0ea898b052e107c80a8f631f7a40ac81381df09e61cf23cbc92f03b207540eb8fb31fae3f6c13888eb0f0639dc4c5829b10911e1e14a829710891e0e0ec81d50552243a2f3c5e7123e06f441441c183824d2a3c0c1d903aa075c16882cf0d3e4dba3bfcfb31e7a08347e347738bd24e4a294c1bf0a511d4e0eb820f042a3d423a1d0bb1f2e083480146ffa7060bd236dc3af07763baa334c9250d8e261c48284c909ae15dc0eb82fb10e6264c246866888c311844bb46158c2a21cc4c3944912d91856362856910f625cc09f8dca8b170b6c17288588acf24bc17088ee89ab35fc18cc52b08d507f62b384d51196055c18c817d00324c6c2c588a1112622942b584d7099215e440a81d9039607540eb91af0d2a0b5c4438e911f36408c8038fd31e62014c01b81fd018e32022b3c4d509ae) (ReplayFast.packedGroup 6 0x128c37b841b02720d1c0a883c70782060424b8ca70d46377466884670699054637b841b03ce0f7c0a8852f196105461a386f708360f7c253815110a61a8c67c48538dee32846f28c6f191e084c64146a383ce04946c4452f9a0604946c743df8dee106434d86a30cf60f7c253c8530cbe380a1efc6f702ca069c20d819f094206b40f38139094614bc0c083c3068e35cc50c43478dee10346f841518dee106434d86a30abe19ec20d8165066e054425284a3094e119c6288c2118be0d1c6eb8cef0b4a357c1ef880890a71bdc20c8e08892f125c37b476f8ed61e2c3b746f79b5e1bdc69147cf9b9a03146ad825704911d766e680030192214a390c1e71b111bde37681648db3010c37b875c8163057c05842d39c1a0e920f3c1ef1a46079c0f98dfc83cf0b4c20c81e6869b057c4ce41e7869a0b4c63e81e702ca0e9c25084a50c5e118c08e8daf21e2329a1a6c72105a6079c25084a50d52129c3178463023a1f3c36c8c9904a616d41b98da706ca007c1a682488f9f139c43647219bc20b4a0f3c2d30c5e079a197c4e51675079e0f987cf19f2079c6fe886502ca0cdc1b6832f1ba61c82432c1f303ce1f3c67c8dfd06da139c1a58165066e0db46cb81611a2200245d68c9890c30db41a547cf883a0b4a390c165074e34546868c8b09ca0cb402191688db3345470d8d6883cf0b4c12e8165066e06b435481e7079245ac2da829108db116c15841e783e6059419b837f05a609740b2833703ce0074041915f07a613348b541e783e634f46fe82d31bc2116c6f2825d01c6059419b83a7094a128c253936908da013c158826f03ce1b64390876710c10cbe0b2833706da0e9c66f8d151a4e322c064804301ca459c19747158a721372376c3a710b11b6668a8dbb041a35222b7c54f286900369dd800d2865054625284a706f6054225ec4f11b6d0bf601b8d5085a707cc0b286a30d3637f442b82fd1a46219406f804105a619ec36c83370786382437684bd193a085c43a44bd82ca0cdc02083a703b61c4438b87150f161f443e786ed10e612f42d288750cbe173c2b7852b166236741278d6e90eb12942518d791af63842439c8091bd210346af8e108ddb01040ed87170fa212842528e1b0b4e047471985ca8db305941d384211ba621a40ed8dbf1b7635a438b865f0b4e1b62169cd2310ca010406f8dfd05fa215c0b283a7078e10846e9886903b636fc6b487110e2e0b4c06385a70e6a1f446cb8d11046a17340ab86ec90cb37f442b82fd1a46219467c86a30d3621cc33d8deb1b3921ce0b283c7074e21ca432c165074e21941e3887390d236ba169c2d90d46069c16987e904123522438c8691b7d219610b8e0290b7150c6a646ed85664b1217ecdfd10ae216c6918e0905fa125c22fc165066e010465f81db255a1c5c08e87d1081a12842528cad19a90bf60b283a705fa00f40ed87190dea1bb422f485b9bfa215c4328871198e0bf40af80df084234446e9885a90e321946fe885710db05941d38869a60e1da438d8cbc90cb34cc68a8cb905fa037c3fb84211ba63432430c4e50086445242cccbd09e6483c98347b9852a2e0a3cad41314cd1a1ea218b1487772f5c23f8bde82cb1e54343815702ca03dc42c41658d0e055c43488610f2a037c1dd86a30d36128425187b918723104504813f0b0e06d45ec92f505ca1d6459b87050bd2059433d887105f91ee634383bb094612040dc8c3b26d61ee43ad92f517ad1a1e3ca868710ca03f443648658f2a10741dd87950d0e03f4351869b0cf619fc2af82d910c921c6291855f15bd1a1e1dd8861152a2a2c343899b08ba2a34545819308b629da343c3bb09422a24361886910c21a8c34d81bd09661ecc3ec8a670d0e47442af93948f2b0eec0cf81a70f2a0604439887115161a8c434869b10c2161c43a867f05b219ec2af83bb10f2450c5334879877606fc533487788ba2a3243ac8690bd22162438c79510e233e2439ccf9034e067c3ca818107761284544887182be3342434c3bb0942128c4338c451872121c544486790de2a3c23f8a868f2b1e54250886710d221c48ae8e0290e3128425183bb0f2a219c4348c49081e128c1dd886f10e211fc2b48e1f0cc647445eb4871833e069c547818305b247445ef486f8902123461f486d87761284251886b908e2cf2434c6a30d36484a433c8670946129c8a78ddc90cf1e546f883bb0946119c61d8867187e15a4701486789460eec351869b0cf617a459a4859877612842518e188f2b0eec351869b0abe15ec42c867f05b21e5417988658942129c59c8b3716661bec58a479590c6216425284a30ffe102c21092c310b21ffc25184a510c6102c253914f0f29218e26984c50af11e5667c8dfd194e1e546ee48598af6128c253914f07761a8c252819f034e13ec33c85790306134c2a887ff05aa102c67c88591b32353c0b0886490b3218c35181a705aa0eec42c846709023564432ca5703f228a2431c6a3034e0b541dd84a3150e2edc570816103f23512430c3bb0942128c2538c2f186212045414859877612842518c391512119c429c1611b3d0eee42983bb1bb9214e1dd83b10752214c1d48daf06fa0eec6ee83a91b5e329c20c84971bfa0eec6ee840d0f2b38246f88467019250cc3ca871b1992348a1ddcd710775214e42988591b5d216e0638d6890b3)))) (q (q (ReplayFast.packedGroup 6 0x289612782d6943b1234a134a1993a20f2a4f5c7cf0aed147628e86370bfe07b24d6c0d50815200e04c880292f315644bc455d8aba24ea4d1d2c90841267632d932e885f10bc2314993921615448ca81b0931b13ec2a3857693131b4405349858ae615c449d4981829606c406982d6923b007448e497d81c60daa4bcc2c3040125d616b82fa92e70e4c875497189821aa24b7c33706fd25b6071836883a713840e9496b8d3e0afc148496989461aa24b3c44106d517862f0823e92cb110408d446d88b211b24b0c93b08bd178634f82bf05190a9615285e10c6d257e17d808f05e92576071836492b30aec88849578d921a8a4aad33917fd254e3ff93ae92a30a8c8fe494f9d5e0d2c771494d8a9a195426e4605a452181426e494b891a28ea217c42f0841235e46b8c0292032db44808bfa929316ec21049478cb21372315c4cb0c5525168618611217d21f643e829916cd250e2b6926c92830b040ba82fa927f39c48258373207d24ee303860309b924e62199190926f134c12649358aae117a499c6cd096918ae269860a8c431884315845e926339fc8b2907a925b182c22f49298aa21372490c3370af52476012811a9233114c367491583621e8c08d80d5084110de21b84629223117c16b85b30c15243616082f492170b040448d0692130b040d849078ce219dc22f4905826e0ac4481c6250c66117a45acedd116a3b5a480c29913d923fe17589f291fb023c9d648f9a646118a47bca7105be2e9247acac3052a26d2475c8eb1db123cea32846291df36e407248ed8afa192c26e48e79cea239c83248eba0c6417c78c803b20c117e62fc8636826704bc09981b091cf0dcc82d48e5a6fa3b3a471d0eb24aa39ea46fc43506fd237687c913491b3020422481fe91af2dcc14c89f2913b227476e48ab915615da469c1dd06a616cc14187cf09b922be457905291a307741a981b10f0e1aa2467c6c90cf923362218d42918f068c461c19b030522fe34f86950c6d229e45f88a714c922fe17382e5150122f61b98d16917746b453248b994fa0b945e648b586ea38a2458c5d904d90d262848348915f418c1d4905e915b416c73a837120a522ae2fc84a0915300d464e48a785d62f42452c43506c90d26272834891473ddc1ba8e469143014c2858d1a913f35943eb489d8c223b8244dcac7135a0a6c56d4899894607b2068c0d1005d225e06080bf0361225609f863d13d520a636487970cf502ae055892b10520a6446946538ca611ca332c6651f2e3e447ca8f7308ce0584551489381a6046a448d2bf26f65132447cbe5052a2e22446c3ab051e14442a0488b8d4a11e2444c4f10a09221e32f8d50910b15449c248838b4a4a7a440d12f07491efe2d982488ccb3e6c7cb86651ee51dbe3298478807703240af803b0ede1bc407247798cd6055225fc80f0b4235ea006c4e90a8a0c7c23385a50f7e12fc3bc8791001921fe246847f14f1053e0a7814b005d022e04583a290fb0a5414d8b8490f71f0c06148798336483243ac30d021e06c2079c58901e521ce97782d090e3070c253486d87fa4a22434c4f3260d219e02e8059036121960d1914d21aa16341f5406d80aa0dcc092803500d9215e27791a08f6f1edc8b3802290ab4b64154911090a74cc4606856d18551fbe15087ee906706c43fe885281c7038c419481d81c620722e8c0e30ba10f4607183d090a7038c89247cf81c641423e5c0e328d11f260718ff88f47038c9b047a181c643ea09bc0e3026d021607180848ebb038ca2b472181c6466237ec0e325311bde07188908da3038c9f045bb81c616ea2d8c0e30b611ac607193648d53038c86746a381c64e9a34dc0e32581190607192ea8b67038c911452f81c61bf2253c0e324d1129607187a281ab038c06a44a381c645e2250c0e30f41125e0719102819b038c06640cf81c6033a22fc0e30d6106c607181b0869b038c2dd9304846b49bc43341e7a8ba16820d6c29b0321069e2da8cc0833f16b411a4169827e05a20b2c4ef232d0546012820681cf004c8f940e39bee067c20e819f034e0544073811d1bfa05941d384a1094a215c20d841108c60db40f380e31a2a349c69985a50da1038e0f380e7023a12840cf81a7094a118c1b68411083605446fe885701c605941d388691b7e36cc30885a50359079e0cf841b08bd06b629881511bfa215c0b283a70f961f243b387d1065a34bc6df419f81ce04740d6819f1ba6054435481e70d3618dc3908dfd02ca0e9c134885710161844699840d10e106b620c872101ce33e40928c990e4205446fe80e719f204940b283a709ca21a464440e7869a37840f386a9035a05441a680e703ba0a3c6fe8d2309ce14149568719018a1bd42d98d5b0eba16d43e7434d82a237f469184e702ca0e9c1a6849701be386c210886910a9125e67c81511bfa348c24b834d0d52079c34d863709ce05941d384a1094621a46df8611101603dc07e89a3142e120450e4497869a117e0a88dfd1a46139c0f38165074e36046c98045260e35dc3b443df84aa19021a6c1e71b12054420d8cf902ca0cdc6fe8d2309ce185470d92ad0e321c5c06486f50fa2000c0af8e0908be18446aa85cf0cbe21d21a3c3750695069e0a881e70d361aa420e8636833f05440f381650d36128425286a90c6e4a04231415183ce05940d6819f034e) (ReplayFast.packedGroup 6 0x23ee0698b0a91ef23ec47b4f459c1215ea766d17d07913afe0a4807083cb40d40f28ebf07523b3279cc4fb0f9e19b42bb4f298aa60e7278ecb2b03222c4a788d4110b6a33b606b80d319da091a780c553074524d636486368aa7154c49a4eeba5ba0e8a76ec54728613b6e77183b120f93b6614d880a8943128448380109dab0bac1728b228bfb1a9c0fd85fc9da715642aa86209d8b0c342ff87ce9d7f40d47654eb989162a0275ac68f23ad17e636485f89d031b2433f4961861a2582735d0631dde05747964e65858e33741264abd84da2af41344e358d42023c5124e338d4e1a842e087e28ca751741e6462b8c56117a201c4030ca538a60c88a649c3f13142bb4e118bb215241e54e0d8fc60faa704c4fb0ce61f3c2bc4e0392761fd26fec08f120d37de11b82d0951f12a454743bf836e0efa6f5c1bb1bd536762a78d9c8f6f010c3db486f891621ba189c6c1062514d605a8534847b195411e4d5d8b6a3572582c5bd160910ee02f843a894707742514df1893a47c2056c30901590efe24d83be9bd71624a2c47c9861a1f223ded3a50f7923761d388dc9a4b34948264dc19ac635ea39dcdc10e7608ca565cacb1d0a2b425efcbdf091a299a59fcb3f03aa0a226f4d0a11dde0eb48404b1788c650bc23747f5a74a1fd20a0cab115fe2c6c58e8141162d37966168a0105362f42480d04d206e0ed482445d78bae24026f0cb1d138e0a5457c4b95943e0a545ca47b98f722822200c5110a26118c089843d0802207a585c0d7036108f611e82d0942b2c7457c880b142a2902549cb1d24762c2a519ca33240a2a4a6eed2d90879375e4d1826a9ba72b445f6cb7117da0f6c5f24dc9837a27926dfc113085a018a53ac489091629d26ddce8d21020dd485c4db9845e1372302ce8d024a3cb220fc60508bd0b8e171841e9a13011c6844db784d20bbc1264881910213726d9c099013e00ba6d7c463082211ba438c2ff10e20bda6d3c1b7062d368e350868081d703ac07c802e9b3f070c05180c29b3b13f41e0857d0686193c00a94409b331b04188485f8166217a6cbc87524fe39da37fc6ff05fd364e54f82fe992f1ff464b44a386a6128a6c7c4cb226136260ba88969b030d046c083ce9b0b01244c44d81a8ba0b5a6bec7ab010235e62658a4506d521fe1b98e4e86bf0d7c43f8a81090230826bbc1c9018505360a68474911706944454d739d62083c7a94d71842a08247624d6f9dae3dc41058fe69adb28dc1738a46899f004426781829ad30b7c51b4a5785b60b9452b4d5b8132027c6a24d59846e0b3a683cc3726c608246234b099a0e04ca582c2cb01ae0932581cb0916062c2c9418b04946b0b6c1728a349a9f3b247b1820b1fb535267f58edb04163dd26a2c30d0f0e00bc0d880d7052134f6a2e8d631ad91cce05987329a6723848c34d2797a22f9c5b98bef07b62b4a54fc0a303864514470834101861a6c54f4d238146345e1a080708a5b14b43ed4ccd89f6333468b4d1b84924bc24bec341228a45644be4d1796f6188268acee304163fca4a8c23712a1343634488e09a0f20541a04d03a366118a61ecc3d209133e67ee8ecb04163d9246ac64311a933be77a820b201133b618581b099bf17749ba4c8b991639523e3c0370f8d25d60be897505fd33669b1820d188d30ee61d8f449893312410682171f65322e6458e648d0b1a1410682171fd133567ed8f63041a40c2668c4e717a9331e265836a99830bec17f823705ad32fe13d811a997332e472182111c8d32e610682171cb532c6802820d1f3132b60ba82bd05f5329e20c837e9943095c695497584aa25d264ccef31f3608548334c97829e0bea647ceaf042e3b62425c0351095322e1048e7899130f0c9744c8389e64caa640d0070412419a63ec049066e029a637c1130f0e2e9262fc0c1112e038c21d4c5185fe0bec127899c98933ce41088f3c987f3f8c104903098773ee41048fc69867018c0a64c2f9ed208347ef4c039fe63dfc106908497af39841068e4e971308647734a63879e447a529cb8914c6294c1708a74976f2cdc3bb8b14970b156422f49039ed23b3c358c21920990b365c2830b114a0b3435883d112064e22452c0e3114a06c23a0c36306ca13043a04bb59da62ed410991be976b3aa41068ebe9767106c1364ae1840207fc2618ae09753302c6088a77091a302c8c48bc2974b14443054a6385b60b9c5314b8985ca0bac16f8ba8970b08040ff84cb22352dfe5bf8bd105c22e6a5bfc2e705b62eca5aecb5d13fe273c14b89e28b6716c42d9826a96f719c42a6857c96eb06fc6c54b6d9b9629025b3ca3909162caa5aecced052a0a6c5bd49f99402278c4cc8e1713f121f65e18191181510265bf887d081227925a3c2550d0d21f643e8b74968b0df41e54b3f92760a3259dc2bb048e134c6a64b3392760a424a4c5b1129106760ce81ab0271289617f8a2505f52c8627a89ea963313d42bc4b0f8d7a186257dc0a101361fca55dcabb15f62cfc1ed8b44928f0b5c32a894695e313d42fd92610cee19c437b4815808e2052070c12501c12b8600a8342958704947984abd846e0bea551c081266e4ac254fc0b50f592a56127825b01b92a3e556848d08fe2a7a543c6090fdd2a0e32a865910212946077802e945b195416b455d8d3e1572484c909010928a681b8611210d)) (q (ReplayFast.packedGroup 6 0x24b22c1c5830b0a1eea557caa11dc105469ed81508e2b13d438a49739daa25ca550cff104163dea23fcc71154e2abc23f8aa09d3b4f9c74e49e9853627a247ac8f515a13b561ac913e9ae73b8c6858eae9ae342046858f969a9335c46b98d489d3b4e849d641639e26058c0b08e9c9cd725cc1b54d6da0a6342c7b94d359daa35b263bc0151a6903b607d80ed005d31c663b848d090231c2124c2491f72091a192c3251cd545b60c181430292102a816c57112793c4e789902d02be3b228b0c1f306fd3b0e671868c817702ec8754d698aa224f490b415182a2117a346d1611d861a3251aca351ad22bfa8b4c6c502511e8e22087a2a2cf3c548278f691c3a411a6b8cd711a9143b68768bd89d8708541048ec2a2c33abc7a8820f1ee5457e0f89366a03f3d042868f8a97bf407c4054a9395262ac45ef8b1c9bef1a5c6fb5155954e121463449d793ae09328a6c48b08fa2a824a6c94d05a928a651490828a3324ec28c512583e24c8a846c53903d607d280fcab10536269a6f5ca3705362642622c37f169b4b640fa424591f6091257ad3e518892ad64e08af5162a2ad46f58b3885d3288c4d082e913dd2bde9e18a66956f386451fc47d091628fa2c7d0eb07ce163c1b449c5969a2c6c57b89c51bd62ada7c4c0bb1f0b1f8c8754cf38be6041c679842a9987057c9c54a9989c63e62548d0bd2162407c85c8e8d19863e5a192d1250649213642690ea8c8742343218f8909c63e12518ca31149e2a641ed8a90a0ab415442c8f74a29709f415f845ea27f02ec1f55133861609124b9c02f017625ca535c85920a52576945895c949329248ff8a6a9147228c7b8512d8bea2c3a828cf1b1e5e0dd471d4c33986611da635c7f11a8905de0bb9050988b31142428c6aa24b05840b18e9e918719b433986f690cb0fac43288c296cf0b745b3502b820a203263bd02b18ed2d0e0dc84b2960f375c2d08c64947b326c7b842e396922c1c5a182e314793c9674f83ad1e49448640784208b3b1af42ce4bdf906a2c7a5b3cb2516262cac5b387a48283050458a42dd96022c4c16e8a3894eb29d45ef511f88fa122c53c511d96622c4c59593791471444e2a38b330561336e0438cda961f14ac2cd92fd161d077e0ef91128f8b16243e251178cc6354287bc19114e228ac6724ab99572064487b8c40905b445c22f40bb817620b288dd29d097143c664c887c9b63430484383751d251d7647d875c95732f6c564883517b12a4e0c88b5321e22ae2521ca43152606446728589156131966d8826a972f1a6429041678d2e059a2fbd403172e17dc632511789461642889d1b1005d443e85183751d0d441e4df8ab3165a2c4c6f58af2a2071e5c33f4af9963a2be455c89c71bd62d4a165c1b105963ca287dc7870521423632184f109ce4232878c58921ed43b65ed947b17a543a64238b56a1c7052423a50e191f61efa06cc0d9251935966b285b29db743a42864dc184d610846e08dd69bef1a7c35386ab083d022e2a7808a99db33b41244ba98ba2137252bcedb1751155e32c8df68593155c89d41518ab20b240a8875c922f295c48b8a66a1bf517423c48bba3a222ea5fed0df17fa0bac53750df85ce0b9455450d58ada1732867c7970cf9433649d91e8a15b42b440550cb9b56342c68f50c7841a3c32856caf3052e2c4a5f7d195121111ee4ce945d08f523fe47f90ad132d23fe17288fe97cf1844271884a857b0af41444b7388663f1a569c18908411ee63dc8bd8939727cc5b98ad317de2f9c08289cb24092e565ca8bfca18b51741e550ad85ce2692645ccb9191542ae3d58652817b045c05e50a188862524925509d96264fac40540bd817a507a619c1a1034630ca5c2d2bd170a35324fdc9fb179523a64748a49132e0a64539508fa68221f25ced45d0791296e5ce91d114b52e7656481f9173942260c88794a0f736d48e2931c95832f645608c42a0bf202c58e829b138d4146076817101c600ba81cc40525c540d6208840f04da0622818c34b210940ae2438c6899ab40dc6858f68987f40e46858f6a8e0b1c1461f8cd49ec73d8c68590269b6f36dc13650238baa179426e4c8d84ca32341364d2580c21fd2255cd25206d0a7e14f84ab03b53fae92a8feaa03323ec1244845908a49bc42c50118a2625b2803c2551ba13fe622f86410b213fbe49d828e9fd74c8c1b192d50a360a3a531ca6307993f1e22f85d10c153d2649d828a987f084410b8f488bbf13dc30e86270bbe27aa5a7ca0b0ad2283a382cc3f1ed91c0e9998bda8b9f23ec12645c9817e030406645998102029a0b6c2eb0d6e15a404a848f02da1c0c38287d910022d3c2cc44b98b9e12e42e44c878eae1f647e346d98db21da40048c8694a303fc5284fe582fa254a7f1c0bf019d3f6e7ef904d041a3da27ebc7e303f53f1e2b4859a9f73035c16a4f2991f6092a25fc4bf28ba358a61ecc3d206d0f862a983a108e20f840d849ad935a1082213c427062e4ca46394e1f89a6387a76dcc1117860ba453b4de998161ddc5e14c999bd23ee476d4c8f9f323bc410c90be84373264647821904363dca1d9cf9107663e6a753c4f12195248e7538922945716242c38a2a80df154c03783571e513f1613d82bd03613ee61db92fa9eef0d5c1c884dc9ecb07643fe4f4b82f605d40d8455d8d4e1572585c4c1233d) (q (ReplayFast.packedGroup 6 0x43609b845d08b6461c0868103126e115c8bd819d10f2071c22282d90272498c26a836f0966170c20782570bd617a470682fb0d9e11ec12383bf0c721bdc73d44b3826e116c22e9187021a037449b81c7033a45ec22284d506de498c57d810b027218d46db84b314aa214c4aed0311f3524de09b80dd038e21e48c3917b021a116c22e82f506160dbc80c86ff0f56132c9a886a903e9230691c86fe916700e465b4875a2ae326c72741c191664c34460413781ba02fc0e080dd010201fc048813905561bfc03c81368ea700e488a915300d1070609a81c0855f2cac5898b290ea628e20e0c44505560bd41858457055e037409c811d08b604dc17a815305b207cc43a801301420704191858f1b1e0da243ac2f502a64f7c16c8091014e0e9c43a9419101521d69b188591da9161627d85e90b09099e4d18266848f091c1df485f90a6419a40bcabd05fd0efe1df91d116ca349c5e28ac717922994183885e877f2f2c6098ad714f6306c1df8c26848f091c8e88d2716d6205a06ec34101ba071c43a80f501d221ec20e863e90eb34cc06ec13501b9209e71294451dad206e72d94451fcd20660ff8201003a331a3c0cb1d05ca2902180c4ef1c4106be1a0914512b9037615580dd002207640eb83410dfd037615580dc830710846328471160d03760d7840f08ae060c0f9813108ba111409c804d054e0d0406e8edd10c6451482a40dd838e1e0408e80dd0d3a1a9418084770d0208d45f4478185ea0bfc185867901b906be0c181ae81bb06c43e1821b1d56374406e41af8262071c22d81f3054e115c222829302720d040d7857b0b520d8c945869d06161a949ea436386c639ec78e41af827210840c48139038e04748a28ed5100e2574741887c8307060c207915b0272071c06181a3035e02d438683d303571a7c34a8f388307456c09c804d038e030c05a87c326ba108209cc13910320264051809f01e2060c0e3845b23ba440209cc45b103201240e381830272043c0d581a1083218fc3c0809b25d244044b881f48c7f075c0ec80110c7e1bfa40cc1c70306238409cc41b02710dbe26684c50a820dba26ad0110547350c0fa42478546091a259c2bb126e4e121dfc0b3077d0a8e5f68819172614ac14b8a9703262e1a123cbed103213545c941c19036474450a8b2a830712cc07881c716de028c0e081d9104e116c88084c5017e1f2c1238183034a050c79482a30499091e127817510ea091a0e0c4b316de028c0788419038e116c22b8131081a355488084c3098a132462a8183038209ac341814710d6353475d4c55813e071c0ba80dd0f561f0c7a588750d3a1a9433d82ab1a352dbe2598b5781e2345a55bc4e709c613847d74a47948e122c5ab44b3826a12ca554d3cd0299195e58f877716a5081e55b8aa91c3108169448205040e195c23944b388b60aac206845d08ae11141498419054e2dbc6aa91bd09661a0c620cd3517d73c6473a90691ee641848319067006a221a5f1cf1920ca3dcc70d9016896702fc16c82ff05ea48748c1830b0ca243ac22f86b309663c725b7c1c722b22dbc192881b032229025b7c2d918a912ce50a930d09660f6e1ed852b1ba50f6e5f18acf16de0f6c5f54bed98a62b9c5c883db18c104a653d8bcb0252306a58dcb1b188128564058a1516a52b2e2bd85a9220512ce0c88817037212cc5f68aca9d0b08f426e4e1389960d8a6bac4fd1fe1275e2bd886319c6275a694c4fd19c533f67f88584902716244094c7383b62d847534c639f3242fc106900498ab202c40d8f1d03222aec50ac52b1429312e17f82f50ca24dd2612c1b111f637c25f4cd291aea33f470d8e1295cb3e5c777820b200516169d692610b092a5e5f48a9715ca162452e4b9398c62e4c57483db18a92fc69fe8aaa971712146334b1b98e62fe46338aa5265204a2554caa9090a2d2a41bc48517e2312c0db82268f2b12a48a686dc8c3312a43ca848b14d912ce2598e850f621ecc3f687d9260618645c58691106d28de3d28a37192a2c6a5cbd1eb11bb5174491480fa8ba3aaa25fcd7b097e203a440cb9728ba37022b2c8dd1d550e562b28471072a220250eca1d18493d7e1068fe6997332e473c4ebba01e418a3b0cebb04163ed2196c32d1a161d943b087d10eda43a47d6929b1ebd43a629884bb0a16172c7a350558b52182c7044ff18b52218c9ce860b120d3ee60d98181139916ce2d9867112923f1a2d9c5e90b6529d65918a37091a41521ddc3bb091229d252dca5b1ea20d2c7f947bfa2661efa5d4c7cf17513b5680d8f7f2106386c78d45b38b663f1c3288dd69a2b34547bf4bf7a2da10825cbc441160d2dce07e83ed1bad2d462a68b730f9d274e4e989e690d721ac8744aa9956e290254ec697172d29d61dd847d17ed21ae435884708fa2d42437d30d14e908d6437823515122aa42418a9c9ccb12242478a409bd737ac4054087810e383257ad405154929b6537847d14d927a62738d108efb43f4a2042a58efa0a92006c3af0019223e4f4888e90df21bc57a4df1811239926dfc555232903460ec80d09253075c494440189a2100246ac5c311a9244618589109ab7004c6df4c718386356a471c36d11c5133e0e184ce854b17fc1524895890e2252468c1d511a1234e0ec88d2903b0c3440e4c5f860e37c2496c6ab18bd161670f872d0d9e) (ReplayFast.packedGroup 6 0x3e445dd8e86837b09ac52c87091a2e0bec149880d107606f40f38234907715ec22d8853101a0bec159834105b20a4c6bb91b3016a1a54512919528ba47d42a1883b0db62bdc21f840d03a6250c10c926b025a0dcc773470994b209ac14980490e122a8c0dec57b101a116c8ae8943088a32c40c881bd0cbe1d3c6004a598af639ec429845a8e1346cc34c93f105b20a4c024931b154610fc44b81030af6116c429894319620f6c09683731ffa08347c546578e12195a290c2ad08c610848fd842d0a4104a688f8128948f06f40df89bc8f4b0ab406e8463084210b4218843c8e8f1d1c3d24a1381ba291c8e88b15137a284c5584a4781ba2cdc2b58af88e8f0ffc384464983220c443a88747177219245738c6724ca2ef2324c3190c9128560c88b1b0d8a1924295812910f927c606e89cd13e24ca42958bcb158e2f1445d8589161927c65f28ad117f62dc44f88bf514e602cc18486c32055186e30d8426942706f4349474f8e9e14ac43e8bcb0d262b1a3a7cbdd15a21a4c5fd461b832235fc32487590a561e2456b92051825109e06e89cd0322109c50d810517210dde295861b0e9e0dda3a0c43f0e8125c613d8970937f4abc08c897181ee06c2113c0dd16262c944df8b2d164e06ec113470981ba2be43bb89bd156206f4384493190fa091c2b589711261277e4ef8a0724be26ba235cc311b6a2b8a213c191084e314c5528ae718ce1d6409f9226854f11ac3248b7114e62b445f28bf5054e2fea324c19115d231a43248bbe88d714ac2358d7f14261a442c3933517c1284e30d86ad0fba2e8c5668be1277a29ba4fbc0dd151e2ab45fc8b910cbe284a21ec43d0361250e06e894301ba2d3a315c9790c5624224e7c071144918ae48e93db0c56080a4b8c34b12e126b60e68509001912b643e8247021608f425686b7091e372c5e549719f563e3c72a805527b124c684589311f0d255623383af16691e9658f87a516a51e563ca9154929b2bd4a028b8a85bf0b7c52c82db14d10b7e16f82e5173d252e8dc92610edd20de089940a86cb10fc1b2448b891620da49bcaed240a316236ad15d0f4a1c0a18ec31d00aa1b52486c1d1001922c69f789f70212273a456c6770af510e621c851b0b6e182a455c2191fa5227e8ac920910f51c8e5598b2d16022c4c3918b248cfb1a64350867c903f214c453881f1ef1227651788a70ca21b2c33e4383848a4c2c2de84d3070521e62e88368909b4abc942836a908b014c736483b88b63e6410c8ef0903f39e4839916520b9074e7cc8f8b1f2a074c7ae480da1723a3484991651f2d1fcea418d708f971eac46c84d319d91ebe55382e517f51d4e9a887aa8e7333ac0aa463f80a61f1a31aca6b1ee517ae39c9108896712cc69a4585878a4e8487544d583aa018401744b3a30a28d2074d40b01d1116e84b8e911f36459485f4445a01208347ce443da816325a1dfc68520cd0e467b990651cea459482d436f91ce1a0c69a436380222532157c591094104c6098889c855713d429b889f11550a9e05983071019091e5e691d1184508f661391d117a1071e0ee83530f9e19dc338882c8273095c4a341319a9e4c4c3088aa0823b00443cb8e808217042c53d410f86be3522085d1d114c903de04482c719ba3ca207acb1f23122d4a078cdf70879037622e845b01ba03d404c809f01e203dc93187f281ef037407880f5017e04e404881e302623d2c3e582ab013207fc22d81f30526115c78e81391a0d03d65ab80dc81d34efc6a240dd82160c340e3883b021e0a9c8c380f501d21f0c06e86d10f5e1fc407180f7045e07a473b8ce9058e10746cb92c702ce1a9c22d8feb009e04e408e8989074e21348e68391219a137c69a8fe919161d4c7b8820d20ad06760a9823d135904d68778e84825f2d4c59c94050cad04365179175114d042e09780f7026a0374086801115f61ffc8bd819d08ae116c2228139038e042c458826309aa0ae41269035251208d485d909321023a341b88852826b0aac097c10d048e071c22e845708b6037409c82af025e148c4058b13165628e457982e516e904be22d845d215a04bc07a813503ea07741a98989074e2c4c51c82e51ec50abe0868247083a104422b8139055e069434e830b0d4a36ac68f8a3508ee19fc4228da0855f091c09a810d08b6117409c8445055e004407a80e90f86071c06e93510f5604bc08e86d113121ebc40f83a7009e17ec1df42af83ea350c73d42478272037404881e308ba115c22d8445021a00440e3824715f621e48bd93cd09aa0abc1b790ad203211245b342afa79a02440f188ad06de40642248a34848f071c09c80dd021a111422d84570262091c04881e3023a07cc05f8897027602440f18363055e09121b1c363145e2f8a1b1c13b01220abe0a982ae848f02440f186d103e602fc44b8c371a6a28d473d82930ca2052c1238d5d05a24b445228e12848f2b4c32882d125a229142658362826f04dc7328a46826f2cf44a58b36821b116c0864133a3122552086c0dd017e043407b82f50616115c07480f5026e04e408e845d02662c240979263027601fc4868153074e1ebc02780bf05ea0c2c1238af1103e0efe2a084df18061d4c42c8e4e848f02440fa92d91cf60aba086c137021a24dc085c45d08ae461c085917b033a111406e85850c7e2bec2bd88631b6d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x43f4179921105de0b64081812d1521040e06e82f32422273417780d90abe37f42b892170bde37dc0fe8ae508c220d4587897a81b3203c1e740d584d600a403781030136030405f9211011e0bbc17982ad0542037421080d5046a225c06c815507920ff49a686770b66458211ac2ad054210c423186db22c106be1b684291cf5040e135802905de4ac403780a101360bcc90882d9055a0a4c1e383c32306040c19b840d19d61d0c096c8bb048e2f2c36286488207023c0fd82ad05420a4c2068ceb06da03743a18c63020627441a2861b13e22fe45f9848114e1040e06e836d08c627340818113086a118422d8595054d02c693084fd09b2339c4a340298052345c135806f005204b40d780b0838b0b1411a40c58e521c9c3da8757061e2f3c77e8bca816309ac32183a703de0f4c21083cb1c3e517462881c506da110420580c505860b145728f7f01623c0a162cd0b0ec2082c5ea8e5c858708d47568e2326563a9211acd0b0ec22f5471541c581ba10a473d835f15c906be1a081c5035e0bea096cd170259079e4bc824308bd06be0e4834111c246cc34a89cf13263602096c26b05f60cf409682c30e5a3aaa096c341139e339c6c0402985420ab40f7806f0052028c04d80c1017e024413582d90526079c1e2945d0842314406a81af0d9e04b48b08441069a06f628b8ba6825b0a4c15082ad04d60b640f7806f0122030404d80a30052079c1e2945d0842314405f80d5035e028406e8429025a1e920d7c643074e46cc229843f0d661a6420582d3099a4fc41b48345009e08d406e827313f20c440de81af06964f6472a4273a6c62164842423599b2300c1a5887483cf0a8415681ef00de00a413580a305f6028404d80c1017e02b20e9c0dd139504b673d873c815b10841e485a101aa387c26c840b1ab600ba014c26b018202fc05683c3078e0cac05180a10136030405f826b01ba4d4c19b840d08c600a40eb8113121100a606e846308461b3c13582fb0b42030405f8091052604b444b82c5029600a4219845f0b8216040e9835f1521074e54880dd139a11fc0e98f8904e61184356897e83a711fc1a28377151e109c5fc402985f6168421e940f00521cf2096c0dd08c60a4c0d08113086e10d471a873d280200a69a3880d01ba273423f89f704e614ac4bf895b005224ba056c0a305f60f0c2d083c70566028404d809105b20a4c05681d70f56250448485430206044c8d9869921d61acc06e8453081a229409689f9046a203422d81e70ad22a045be8c1515ba308460c81b50b0e02cc09f846918bd04b69a3880d03a613b41f8865f0b2e0f6c0968373006e3544848412d9cd238ec0968e1a8b2f40847e890b3276a42521f8ce9321820dcc84c40ada3661a540518293144a0cdc0d0813b236610fc056431194fe2f3c60f8e17185908d65e68a7d183a385c61541af87e22f1c5bb85971b1502b61e1869921d61acc05182fb0b420f1c050809101ba1d0c6318ab7035e22c411a844503ce197c5408b7d182a2f4456e8c21036e11a461685f5015908d61e390e51d222f547e941af98c60b641ed83110eaa1d643ab879b0f121f640d78235068a28cc36a92050c562baa36acc5b1c2e313a315c587240a487c5774235887a116c4c58569130506be63181af0a560d1451889371c2e313462e9201171906be21e845b19621114295865f130d04267ce90c304323bd2037c1ef04d60ab4150810900de06bc1bc823505de108422084391bfa3aac9d88818846b0de413582ef25620bcc3ff93cd06da484416c80dd0842110421c811b1bfa225c4ae80d903ce1fcc1d78a5a835f01bc908810901ba10a40d7806f04d604241778ae101ba48441568463086637f475541af81ba09ac037921102120fa4214406f821209ac15682a1035e18ac1bc8d170e121b3c2bd88070a020bec1a0836d05b20a4c210843900de168411a86d512b91c261a088e1039246cc223869512fa28942658bee80df0beca2e8c51145a01ba315c26b08a60de436780c1017e0db42bd80dd0842110421c80d50c561b6c6c486d118a208d478087f28db7017c08d41bd9f963e1c5ea8e7e835f042413580dd037a1b6c0268429068223840e481af113e10b454a46db84d606f468b81090db60bec2bd8eab28ba168411a90bb0e073bbc10c8f968db746a43a041bd84d604241f482a101ba06f4214c2ad11e50fa60249101263613049928896837b030405f91b30d3206f421483e928ba1b6c98d81750026314489884cb23351b6e06080bf01ba225c0718435122910a6452931b00260d920dec04922024c6c260843f12d9042613582ad05420a4c0de82f3011e1c0c8b08709021251744108eaa821320341a080dd242227349f882d923720ce42208ff123063aac22d89790db6117c36e9089186a1acc6188b8317b230e457185f3021210a4188470981ba03049e687ff009225944c4470381ba0bcc90889cd05de1974406874f15c21c247558e9b068216a427e857909ae153c3b7840d0e0643047cc8d5121651d3e90880dd05b239ec2178dfd12611c269589211101a03744e68d55009246f422d931b237232c4381ca150c321d3c5fc41bd84d60ab41508293037a45843818d170af60b64149880d08b621bc229915c8e0709ac0248aa30af6203422d845322ba11140c8865f0e0615ac60041e79f9a) (ReplayFast.packedGroup 6 0x304158800511f609ec44b86d1015a028401781372242054c120924b1ab610820c1cc37021e4c046858e46826f0f1c34140ad800a0374158827b0da248440488293014e012405641039f66206c7f640ad901603744e6813b020644840a98207015a1e043bb8129963e1a4c558400581ba0ac400880050d1203560b38290800b037415892af04de19749e680d50c864844231836d06fe00146be84b2800b043c1a58f59000a3dea087c1831ee1040e06e8b37162a06b44e040d581ba012405380810966484423183790721019e014801700ce0bd4328829324224dd4062c55f01ba273454940678052005c06e81ef017e030417a82b10ca23f1495780c50cee48bc90893b3133a1a9c1a682b1255e0bd423192810842012403340c581ba0ac495782f50ca2484423180c5066e460c1e4945d2765031695782f50ca24f34033801500920dfc0629183276502b64059329146e2db458e4067a636019a045c0811489019e0538081270500a600b802900ce022c1548189017e03046768e1f1881022e04580170052019c06e82b104f6225c05f80c101ee0e9c69a81171a6a0f1c1df408b802e00a404584550159022e00b802900ce037413c808b015b34d42bd80ac811734d42bd80d480cf005c14980dd00ce157c17f80110af60e9c1e381ef1a6a48bc04582a90d124abc40582910d2e1a7c8d98d0310e627344b782e308420d141f784250f3e1d6c1878a751639022e1e38c3705260374158833f08da4472033c01701ba00a40088067055234d40f792af01160e9c34482910d2e340c07ac36d066e35b2062cd790f55022e69a808b015b04dc07a83ff20dd022e69a80d480cf00a400b806701160e9c69a811681170a4c06e81ef056234d461b80d508b24472033c029002e0a4c06e8067013602fc06082b10c660cfc22c8d35223a0dbc1df8a4527b60b32033c04901ba4f343ff80a700fe0ac444b8443023500a617f8017854200a41278067002e070c0c380a328d60fb434188630499005e01480670116093c1508017021e037490881030ae615c42af81ef011e093c0ec82ad05420a4c2318df70a420f0420681fb015a23ac1928e29058902b606e89cd11d60c9487b87af154a44b452640178052019c0458103049e0a8400b80c509fa3b0a00bc2a10052093c033808f0116040c9088341002e0a8414980dd035e10a46eb93f11a7a43c200bc4fd0686005c4eb408b80ce00a4127808b2422026c0508683078e15c42b98029049e019c0b3808f03b20a8409481ef017e030491788fb005e02b46e0412981ba07bc290408b80ce023c014824f0542040c045922f279a1ffc43185a91092463c1268d2d25ee07ec02482a68117074c01480670206023c12782a1052635549e687ff10c616a48c7824d245e0b546b1808b03f60d9c73d812910f90b165e582e514f504a633f880d0d6604a2153c96706fd08761b3839083a748440334103849e1a0a033c029049e040c03381c58146061a0bfd26119ce0d8a033c10300ce00a412782a1021f0cdc062c441110102f606e89cd17fa178c3bb84af03a61ec43cd82eb149102b61ad883680cf019c0f781030052093c0ec82ad05420a4c0568341043602f445380c526c608543c240c5a4c213f4673836314a502f62af834101ba118c4e686cf074e02f4087864302fe07dc90b886d06be031410e834b03073f045ea8e7282ff35bc0e2802d1952391a087d26109fa0f043b78ce7021d02f661b88e709fa10cc4f540ad81ba118c367824f03b202fc060809b014223ec089802f112e30940318d5b017a0d8458284331aca117c42485810b22152c0564117986e35b2056c0dd139a2fac5fe900f0d0a3394547406783de040c01482ad0542114c12780671aee46a405b8365015a35dc05a9239068246cc34a82d514a60e42056c8dd079d019e0e4824f03b202fc04d80a111f600bc08b80e300ce0f141e38e1f015a0932033cdf101ba10fc0c1840d17d62274342900f11fe322c7cd80670412404c88b900c822f502c0d0811702fe48bc1e38dc082ff03746818a9d0d321a5404d935302fe10846328395160d05fe06e93531a062a741e1876f081a2fac44e9347042e199478141038052093c15081ef0206070c0bf80bf03b2070c47d8db3054e017c2538b73049a06761bc84c52201040e014824f0af6086c01482a103de02fc06082c5279a15ec12780dd02060db41bc84410c86224c44b8c25033a294c65c877f00a62f5451e410380520a8415681ef020602fc06082c50122093c14980dd08c610d444b8989184a04ec0248d07114e12b2162c57b049e0a8406e82c3103e0dfc9e684410676224c4c442c39cf64d1c02480a701021a12081c24f0392040c161817f868205fa161c24f020607240ec80bf11f636cc16180e3028e09342628b7308a64402161c1d9039223ec6d982a7a1e6502a081c24f020608d62bd821a820702fc11a8453049e040c9e688a706ca514c0538a450092341a081d3cd0392037408193cd039215ec06e881f1cf601244c4843f112508d62bd824f01a904b61b3844706d5040e223837f1126361206ac3911ee63f0c73a906717760db461b87410092514c053406f82aa14ba014c06f00520ab4150829301aa484413580dd02060f4c2108dfd08720dfc2174103a42209ac06e833d066e103423184230682)) (q (ReplayFast.packedGroup 6 0x116462586831a6a30dc42f410181ba0ab44a940d58b920402067c06b22e632d2062d21108a64fea016c1f300fa03540088a9f005902f652389c703762c72016c0d501ba033c00281ef017a03142af807d18ee48e41a080dd18ee0e9c149841b047e27340168d3522e2290a016c6430206060c01681df262508fe1a091a923661a5411ac4110e19077e413820b1c8e4cac7b84183820622d410588a281ab037406782b1000a07bc05e80c500fa03548ef88e1153e48cc0ec84d9109a48444b78dae81ab037406782b1000a07bc05e80c500fa31dc17f82f5247248442b886710ae619dc11f81010032012c4b093b90fc64c5ca1e82a7270d033e00280fd000a096c008825103de02f4062855f00fa0e9c06e80ef01fe1f0c6bb89cd11c20d0420d80cf01b2035486282cf03be0872067c25b0796517468340bd818a01f41d3800501be0a4c06e80470136028c1e283c70c8607bc05f80c1245e033c40e80cd04b609440088a51009e060c68380d508a60a9c1ac841101c63a7405e8571127a1ce205ec3450882037470f86cf17fa02f47e38a5311fe196c23f8a1d0df20b941738a9a81ab229c8168a2e818b07bc06a807d000a037406291df01fa0ac44708341153e0f4c1e784d7004e076420a83a524920a42062c0dd000a01f406a81ef046a2384062841b11ba0f32062cd1905ea0f4c328804b1a3a031211ac25b172e096c9a988dd14c5074e20d83d281ab01f4051809b000a0e9c06e81ef017e033c9a9825b04a200443418a51009e0434321818314a611240d0940b01aa229c1ae8b9d0269043620d800481ab4d8c10b827280fb07cc03e800501ba0434470834103de0ac411a857b10c603540e1940d0d362cbc06180b52472479c67492af109a106c87f40d580fa08d4431857b021a0374158800503de0d044708c772472074c8b88ce901a9074e06e8c77247215ec90885a905620d0433b86ff03a634742c0804b058a32645d3944106fe4e1a162c0dd0af648444e6855f05262ae211ac07d000a0d04470823503861a6c06180b5058a0b3600880ec858b01f411a81c3018602d41a088e10d36043406e82b1000a07bc16291830522076407642c591c207bc06e82b10386030c05a82f712d619a40764235800a01f408682c50d0608d2162c0dd1a320bd432881ef11c203148038eaa8587080c0ff855925fd09162c486168383123c2418a78821b001403e810d04b609442bd8d690d19043603e800504b6086a03ec07d048a0044002804701ba254c40a809901ba070444b407d83e6001407e8005008e0a841618251048a20542bd808f01ba4f34053807d27c6043406087a2843b23dc16f947b056d04369e685a91aaa08741b38e7b02190b0e00280fd000a030405f80cd102a225c15080dd279a046c22080050542037406080bf019a205444b93cd0236091421a82c30d06207a153c41b06fd091600280dd02fa096c4a9400583e600120e9c2f522961bfa0e0c787056104de3489334825713e41a1412981ba48444e682930d06157c5494017840e005a033cb3716a62c7452091691695005e3bb8129176d0016002812b030e005c033821b0abe03744e6813680cf484403341af8b12450a0cecb2b14722c4c76f8b28828715e42a78fd68257005c002806724220d0406e812b0abe3ee409bc293152504ae00b800500ce345c47081ef05ea194406e8eab1ba203168c193751b9d02b625f842080cf019c00b8005015a04ac06240d98c86043c0c18d0b1e7a014c72340c5830e0a4c06280d88257019c00b800508a635dc05b80b52352061c69a83410436498491c812d11ce2cc45898b2d15664d245808c7b236502b6002823500cf001400b8d1705fd00a67e98e9117aa3e6a002c01701ba001403381ef005202b415886c9231604aca27814327424282095c0a30d06059c9d085a909fa1282056c011017e026404f80a303861e1c44b84a702861a0c0b3886327a100a605f800500ce2cbc04c809f0146024400b82d902ea0bc46c492b1015a0aa4014845903861c8c73d8c47025614bc2104029814604dc19c8028826f1b2417882d9165e028c0488d5507d21c8c221866b0646284c55d40ad8526037415881c10f0d019e002801703de019c05682a9038602fc09b824519da051c32a87cb05a904de09b814b91b2051c9584137838602b449980a30af6513c0a4886b1d7502b600880bf0146026404f81c301ba0ac43c38897094e1ff49fc80ad2242070c95782910c062fda056c0ad033a3ca2056c0dd255e0a4434b91b31681019e00280170526019c154813715a60a4c0ba80bf015a25e49d18904826f02fc05181c3026e02b467684c5005104de3d584c3005102b617b82d9014621cc4ce8695235e21ac3a34067817e21c416c8099013e0a4c06e82b10f0e19a434a91af038100a622c9100800b005c0148067000a183415486c903de02fc06080ad074e4e8404d80a1026e06bc87086430022052c259802f009e060a0d7c3f3054d052e0d784b3146a052c46c41af8c8630dc196810e815b030405f86c905261ffc90880ad19da1efc431867c815b037406080ad0ffe06bc03f81d30ca24614153d22f119d074e0aa864f1d0106be3ff93cd018202fc06e88970f9645d408d84b311be30dc5b340ad8092029c4c484431239001603380110052005c06e81ef017e) (ReplayFast.packedGroup 6 0x11042fb823514e22ffc5f989ef0902411211ad1230eee1d546ea8bf081f304cc34c807d078a07ec050809b0d96037433b8011153e273419b83a70abe51ec0f8923906f608d40d0917101f108d6008940b029e03e616f863480fb0dec2af81330d2e1a5434e86c90cee1b2c431912909ea338c0088143046a01f4220837d09ea338c89488630b52157c0f880bf018209cc07c8363230a2054086c26d015903e600882cf0132027c5fb80f918d60432167c0dd139a0874457863484e703748f184790b42273410e81a1102a22bc147826d156908d603e834111c207c423c9171051e3234086413389ea07c40998863163244a467184d70a9a2b2c11a853f228a1f3c03e834108f20df41bd80dd193223841b68441088e0a246bd8273168e1082139c1e505ae33e4383847d0ed239147b386e907dd08d629f81f3026608d443184f51632135c0a18acb2252114c2af888b061a148c06e836d04e60bcc4dc8d8684e70d4c18682d901ba27346f982510812324c6c890f51a1d09464a6825114562b7c53642518916253211ac1f10266197427a853f00fa2c6426b8acb22520db41bd837d046a09441a58f031ed2393c7c88f97024a0efa128cf7f210e40dc83c8f1b158a39f211ac0dd08220f7c11a8f7f210e39f417e907e846b0d2c7b48f411eba3e2c2638e4e826707c4229836d066e15c40998235153e0b3c04d83c506f6116413982510c961c52128d40f09ea19fc32084dd0162100c12883db262a2522128c67f05b20244047894914a2013c2418f6904a20d2c5d68e6e890703742eb889111d21b0c8dd89d5171e2fd414a8a1684e7024435581a50d4a4aec03c867f0dfe1c540f982730b810b3e22c837b228a0cdc1e58341046a07c40998571074e13d432e836d0a721c5416e879728ba168c897867f059e1a9c2db85b927e250f40398d7309061c1c1a5875f0eca1cd43e884af1ede40947d1823304e23d1a257c4ef0b99120e2418f811e7e3d6c7248f7d039e032c019831c890700f41058fdd1f6a3f647fa8ffb04e21c7a167c0dd1bfa0b3c4dc83d505ae33e4383875f0da611f479d83511ecd11f610582511cb24cac7d842d79c4e3adc7548c831d9508d60f88133066e075c0ec84db002219c411a83410796451416b84471bfa0b3ca0682f4846b004433881f102660cdc1d383c509b60db41bd8447281e505c865845e8267114c291855f01ba11f400882d9090606840d488e11b3e02441e291b908b22734256823512ee118409944ad80220b64495891b123e325442e448383b207cc144447d8ae213d46868fef08d30c340584447888211645d2410d81ba26e4086443d869a4a021e0c54f0781053e0a7917088733f847b5820b1da110de2a688ec886b1ae46a1443189ee332a217c42d254910a6278803703b5109e01a8d50884b13ec39693ad0c4226321e0c4fd078215e220fc3a710d10fbe02a8371276d0fb60f7826887d317fc49a43db82fa040a1dfc3a9006a1b64427439582be000a1c1c3c322010dde00886c90a6e14ec867436f805e07a4126436590ca44ea166c67b06c219343258810830b06140a282cc86c322fc33d41838d4e1abc9d08e0903050d7e27892cd03b50d7642c8ee504163fda1adc153133a43440d8433d8f2a1b7207cc0f90fde323219cc69d0d4a19fa196c2850eb90c4641593cf0cb207ac34a8a8305490c3e2d380c711dd0bde0dd85f30536360a171c54f28cd0b768a280b0821f0d2c82c84f1021d0b4e9d2828b0b6a1372167c5531ff1009e26b802707490b164ca86c685471b1c8da91c6837f06fc5ec81bb141106fe0df8dc885230374a0e4273a5961044134425189e213cc81e423f8c26004211ac01105b2210c0fe41e78e3a20fa0efd3230811074e842907d075e42020cec3b52901060e34c8da282a34a941514129876a216208ecce70cf210840948ce7121646e433b86710aa24aec0eb811d004a48e2094cce327460f2a08ec5bb083e102a080c4350db5039e2958a6081b32a040e08a7681273a540498e2e81ab063c39540b183e604040588011153e001401682ad0552040406a80b10252037463b923901ce0e9c9308d3503da106c68380d88163001406a8101005a0aa415680b10ce2047405191df02e6367c05a841b04690476002802d055a040406a82a9016219dc338921105b20a4c06e80e705ea1164221887902060d040ef8d1d21b2012c9e58e7b0339040e06e8fe28163387c17f82f72616028c8ef81731b3e02c41e580b526d251744ce40d5820200140e98101005a0ab400280dd008e028c06a4101805a0aa415680050206079c080834103e615ec43185a92616060c8ba928f01ba039c221845906d239ec16e839082030014016810303ce00442af82a9055a03740238101038602640b8857b0b5204740c1853b017e225c06681130db6116473d815083cf0aa4156829301ba3f9447083410af6218c33b930b2366077c0e1940d0d36030c89e8cdb120e17f40f9841b06fe39ec87841df98ee23020c1c4fd0239054606e9106821b037432b8ab515f211f44e2410383e6040c0c1802d055204340e180c3016a0d04319862512460544322410d800a040c0b880990122070c0c1810d005a0aa415680bf07061f2c2248d0708b21c8a0c1c005020605f40e188e1005a18cc31281e71d55040e01682ad021a))) (q (q (ReplayFast.packedGroup 6 0x7d2044c6510cee22640fa4017a4220ce41f185510406022406e83e507d2005c0b3860900cf050c2314017867248bc90b8551040602249b883db01ba31dc1f283e307d207d40f589cd28ba46e408e84fd0ae6019c64c8687002d0906470828c823b194419c855103ae137412091750b82103408e43e586724aec05843e386724aec058922f28ba154458c8b452422075c27a893b242e1944101801d232a4aec06e83e3099a516c12082af2222163a1f1c4f503ae1f5c49489570a2a23e21edc1c3072e48bc90b82f122dd0e5e917857b19ce517427e83ca867333ec27d855103ae338c8ca92bb19ce19b433983db125217447068203072e106419c43db8b6a35a21dfceb31eaa083c989439b8a9616421c8ce2d1cc2082c727436f888a430a1aec037008238ea1adc35b1f3213947bf435b89ce13cc841435987c622145228e33003a10ba1a6c34d091e122453d434d9d72309a19eccef1f390ce66ec808107950cb6767815f1e29044e27d80610a3e0da421992db03aa18a43e784dd0b6a2152078c11301e10ca65478c74861b4e046a1828a85c318c429b910304690b768c8828a84a30454144407980f21a748d940798836024403c835303ba1a9435781a501ba0b842af830d05b205f49e082dd139a07ec23c825b03ea148c19482511be50ca668f88591b550c3620e841b1b56347c352869d0cfe1bb42bd42e1883a1a9434e867b1bfe347c0d292bd0d4a25d410b8d9a85bb4af40d2817d0dfd0b5e3068328859f13ec461423589ea4984056854082ef1abc34c86a7164104c60988b2305b62c42098c2e105ce2bfa086c3e51b7e0f9a056c6310c462c8203ec1a1034a2422037c06f026601f411a80ad068246e4086407d846a01bc03e844102ee09b409881f482ef04cc1a093a1002202e49f890eb06b209b4086839b14a104c68c882a6821b01f40bb81f4815b110403783c1026603748698341015a104463b877c80df0cdc341857300de0f2c03e8459026600441e0854f0af22a7c1a0844106fe0b5c167919100c24a041c981ef247229448b8880b146a1a0c03e81f5088204c432784770822103408642cfa3f615e428f896e82631a0c03e813302ee0cdc1e5945d0262353a141c8451f7905de0a18339016216a4099928f0882059c06e817722e245d46718d7b09fa108491c801d18ee334c0f641c78c222aba0bbd2170d19050e0999145028601f413b84590cee114c338865d06da11040fa84a3038e05dc20d8411054e457c87e897d281a06cc167945d174e241c4c2828327060b744a782df076e28a419e42dfa1723a347cb834721010b7606e82dd05be33e4489834b11aa169c7ab42df867a2b0430c829b13bd0b7621c835d1f3e3e947288fa91f0616943088dbc859f157c06e83cb193207ec2c0808f0d0e2ae20bbc07d0cee050c22c8133228a071c33881f50946238468b82cf237205da0e3c1f525b231144b78d7482ef0b7427e83371a5205dc46981c685bb457c21081fb1af61a9c14642cf8ce219dc0fa84a307825174622837f174e241c14181c787da1bfa0bbc4fd2751050e16e8133826605dc234846c826701bc19b813310c613f42bc84d702860cec98d807d08b2110443185a903ea19dc0ee81c706a6182c143889682ef01bc19b813310c613f42bc84d702860cec98d867700fa05dc12d81f5038e24b4153417780fa0db40bb827386a6347c6fc8cd1194505de0998dfd00de0cdc17987ff05de218c33b81770c1202c46db417786760cdc05380b509fa4c6c9ce845308b233f40608897065a09fc134406f82660244037817704b6078c002417780de04cc04880b1256e078a037c44100fa04cc33b806f06160bbc0fa81d50ce202fc06083db245e3114210898106b60d342058d7b0d4e218c686828c80df01f40fa844100fa0dfc0ee835303aa04cc03788630b521fa422c86770ce201848c88177278234b41ee8421120e3f1c2388405050636cc13486fe82ef464405c81fb12be030404c809f02ea2342037c1330cee19c403e85710ae6026c050837f00de07542518db925b101be03e837f0882028c1e280a1013615cc2b88459026619dc229867105b2024413b8e0300de0d4c6d5888b09063634a228c9280df174406080bf0146028404d84dd1c06100c1399281080e01ba099c07d0022059c9d080bf01820ce411a81770cfe1f3c328864f1a5a04cc19b857301360284051844106fe49cc7018273087905de11a833908a601f422c93a10d2a0b5c16f8441245e004418693f103f64f8c1ac94411ac60b3c023817723990b3e13684cf101628d4167430da45e0f648c8915f054e13f419d840d04da15e497b879302822c0c16d839085bf0b5c05f83370b0a11048af42d7846a01f40fa42cfa0524194308906884e702fc06080cd054e037436d88970da205542088cea846b0ce405841339a5a07ec00885a9159613f41bf844106d60d34009801d279a05dc21040f991f6173c1b782810da101f6099867700fa0cdc07c83cb28ba1a32087c9b9146a353a07cc07d026619dc0088a9f066e1b2c364869d0d2e0db404d80a1017e03041bd80f90022037405881f118d648e42eb8f69046a0684a05814f021d08d68b8810f856e043a07cc0f900fa0f14050809b026619dc0088a9f0ae21b2434e86b309ea148c06e85390e2a02c4201822f1122) (ReplayFast.packedGroup 6 0x11221c6c7d709ee17ec1c684dc869f0e1c1fa83af1b5a0d3c1fb8480869f1e3439b834f1949124e27d86730ae2129426e4481872633da1fac40f1bdd0f9628384d700364d421d7c419070d0e4e20e8386871b153422443879c0e0e1c7008df5071a36b41da93e90f521d941c9438d9bea0e1c7008e07075e33dc24d83f507ca0e321fad23f07190ebe2408ccf009237d41c38e011c0e197c24d8499082a37bc91f83f5074e0ebc3c78ddb0f4e020c648849489030e1c70082191a410e362068dee870f0e1c24e838d1c0e333c6ed8dad09de12021c3c49d071a381c6678ddb1bea126c24c83b109260e1a24ec38d1c0e333c24e83c11b59127624e8dfb1bea00fc6e287690e361f6c690449d8a9e50d432e8df5093612646e283b70ec5124e3bd87910f520fd42498def02be105467b4481875a23c41c343fd89de008c36b910a871b381c00b848102660e341e291291a5a124424e84991b5a48446fd8d21008a32941ba9151182e0ff46f7438d802e12042488ddb071a36b2248c1331aa90e3600b8d53071a1dec3d484810cba37d424d849907521242240c57b074e0f141e38d531bb636b41c6876b0ebe0e4e4348d20866713ac199434f893e127402a8371069d0b2e05c82cb2819013627d86a70d3213d4058863701ba02e427e84c9270e2c5c6d783e71cf634b4026940d005e0e4c2bd808f213a30f46048c0b14ee12046f443ff87fe2ce42b68b5a8c07129c2db45c980ba07a42e4460181ba33fc52f8de08a5b184429645fd81c6351a2fbc5b3005d17d62b482e7228517be2b48ce08abb1574146439f8fb631ca0b8ccc9006e0e7a006c00d02e102b600680ac81f3003407c4235801a08d2167c00d059d0b8600682e0800b003400245eb801a21e22f1c00d12e1177e00689be8557003415540f7801a03da2e8c00d1751173e0068b508b93003461245bd801a20b22ddc00d0bbd0d4600683508b7300347e345b7801a3ca22d9c00d11f516c600689ea8597003416541ab801a06aa2d1c00d1da5165e0068f4a8aa700342a944a1801a12822c8c00d1e89163e00689068b0b00344844559801a36222a1c00d131114be0068af08a4300344b444cf801a1882263c00d10cd12ce0068896895f003441940e3801a038a252c00d0ba10f4600683d0894700343e74497801a1e82042c00d0109123e00686fc8917003437b4489801a1b42241c00d0b6111f600686a888f300349a74471801a4a2a236c00d0d35117e00686408893003424b40cd801a0332212c00d08bd06c600681b0844f1eac265808103fe0b042128647033206a41134425801a030435443838ee248742a59314826f1ab4295813684eb09d493d831286a706dc06e89e4863f003421243119eee3e1200dc00d09ea189c30e85370f9e006c4f5413982720bea0e9c36d107106760e9819d214a0ea485d40b1801a02c2185c0110bfe0c42113c00d10ce07c40f7801728ba06c406192b1073a1eac1f993a30102022c26588d10d5201240508281050e0464471844908be457c8c882d9061605bc113430b8cea214c1858f371c823c248b28f2286170c2c1a5903b1cfe149c845430b9caa3eac7c38f6d1ec2031c3ba404b8096011c1e942bd83420af2139c7d70ee1078e18487c4834b185438b87d10c22197c25c40798b4a4a74697400d801a10640f1400d9c0a00342368df8801b451468f847904e6078c6aa83530a16073c0d2800d1c2a32ac6f18cc9063e1514388847d0f761694705400d84e6078c6aa830b001a4ac4238400d834a09cc0f18d5500f211f40068e0f1a02379c2d28cc925ca357a0d2c27303c61a940d2808307060f0c2618eea801b197c03c83530a1611f40068ddf084e33c2006c353039e00346f6447d881a078a23cc46d09ce335a236c46d22890e56092839488e33214657446d83c609cc6aa807906a607cc68f8ca31bfe361c67a8053024a13b43e34469911e274c508427383c60df41b6827283c7078c8a24447939a297a0f1c09100f2078a222c6c51b4d0c063088cb4842308445d0407586ea010c1804051827a4a545ac87fb100201d40288194877b0dd41de443d819217aa21cc16102ba3bea180c3010045033e1b98055019d10be3318f34880f014c01c8375114215ac98042118422085c7af42119e9a08447b8440599023e6a201cf31218e3c0a1f7c35d1e0600d47274171813205c43c3889687db26ec0fc89a680134ab400487c687cb13a42d291090f161f8486a43e3874e250a1f0c0dd1a05053e008814e80fb068c03e43db8aaa4c52157c6a5055d0e7603c84a4820701e40814397895203744e643599a56444a1a8c6a707c10ce620c8e108597070c40142af8b7a0b2a08ec01721de46142bb410d9db60d42043c3a3010e0e72044cf9910fe3e2a016cc01091a29c200bc397242e1944a2e8551257648bc19c81d7002e00b43648e8107ca022427a83db0f42188c32082af06b20432044d2170672194474085510406007495d8088805b005c19c855104060074a2e92bb245e04741ed83e30b5207b401681f487c7517491788c887b72d1458c411da4221544101801d232a517491780dd03ae118c470811d09ea2c649f686011a8e286208ed2bb0672485c917802d11c203749088463002e1544101801d0112059c08e8d6882c7058c7898ed102ba3c5a08ed0351bba)) (q (ReplayFast.packedGroup 6 0x44046aa817508361034182825b060e122c2a085130d2e4d4493182d90092148c3f780f10632115c90880a30ea60d3c7ed84030e8623a444888d7052e056c162434f8cbe1d0a18cc0dd08c50c1e15681751aaa13e4880841b0c1a10341f7830509d20c1c3f3871b16c2393c7b48f0310963e52183c4e90972172c32f85a521610c1674890e5209a3cc485a84f107e90b767bc827920d50aae78c8661085d096e0f98bb284832a0c24b41859d12083472f41759aaa322485390c3217a3e740ba8415216e119c10b906903e2095412d8fd5204a413c138873a82eb05d46aa8c89214e42f4799818504d20dbc04082bb03fd06167ce8041218613b4127902503b61c443c59193081a42da0bac17521863e7410b906882eb0f1c0b9c4910af5058e1838303060a2d7a0a2c3af0baa352a07dc673084903b615d8d4d1676134c125927f022212ca022c03f0072011471140bd8b4e2d8a052c68d002e086a04ec37b0861019e02380cd09a901360b1821e809744441b5851b05b9009e026806700960a4c0f880270bfe4b1c3c183ab08962382013c027009a019c025852305e617745978cff05260b340fe85e70b121802013c04d00ce148c17982d9004e012c3648b2f0abe2c647628de119fe1b0c2cd87dd0fbe1ed43ad9119238e26f2033c04b0bba1b2414983e9117e07d40e1852102ea0d02026c02700960a4c2ee86c9009a14ec3118377094615e2026c5dd0775009e01385730ae2012c2ee8293009a17e48ef82aa809b009c2af804b05262cbc0ea81d903fa00442f3890f05e6378441a8cfe804f012c2ee86c90cd6028c8ef804d004e0f3a026c04b0bba0a4c166404b809a028c1498319009a012c03389850ae215cc0ec88e1167d019e026804b2306070c6cf9241069d012e02582930632013403381990a69019e0a28015258e4e9404e81c3016a12bc038404b85260c6496393a5009a019c05291df017a0a3468b80d102e6012a05ec293063201340e192c7274a06843d640a591c20a3a033c01100ce061c96380ed028a4a4204ec2f3014a019c96387bd013a50a2033d22b017a059a026c04d0ee6019c026831905261a1c0c280fb04a2113c0ea839b08960902227c293063209445ef8b2f20be070c145828924a2460c0d0844f083a0602227cb2f1b66179c34988c484a307a41284185830a48ac96340fb83b2034c8c192c71eca03ec225c559022236ca07dc1c30302106c403404d809a019e04f80fb068215fa026c2930632050422582f30cee005c8f388630b5201343538067003e04540f4848f0511019e18c82930b52218c0a0844b009a1824597839b00ce06847b282888737070c0ea82870ffa15640d8924f0f8501360a0844b0cee19c40e18b2f274a163c963839b0fc61ff42388143023217ac026444b82ce4b1c0c2c1c3245a00446d98185030d0c6614989b90bd2249a14bc8f513522afa10fca67052e087c0c88a88843f299c10f84571335087e228821f150a359c2298a76852f299c228829b01ba266a10fc45114ce087c14d82971335087e22883191512087c533431994ce1144225899b05361b040dd8317089e29dc18c8a8a889f11442298a8914ce113c0d6899a88a3124c14984510322299a249ca6710ee266c228849314960a540c84493951a114453391d105b2245c1858a3a88a32a2422a8a8c852f1144546844b052e2a245258a3b0c12254448b91d0882f297c8e88bda85ab007469242af966215a4596428589e21f1a13ed06320d2418413c8f7284f726e438242798082222438c86f50e221e2c6a89109090e443202cc0590b91084602381e90232444424480d083bf077c23140f789de4452074c2530bc63c4203fc2530bba0374158827b050a03dc259807f017e030413e8279083207cc06980e90b22176c1088d071916326c0298c49187503a6129827b0b6a16dc157827d01a607641d380a1029e03a402784930bb60844683930119150a1606e82530bba0ac413e81f30b6a0764142867309f619b42e891b3249a329c231428581a6086a12cc65106820b520d3c6cb0d0103de06080bf01ee12ca069c0dd093a16d412b927f0cea19e433781d904b212cc1ef828101a61a2413d8115050a103c0d38db321fa07d406e91b30b6a076427b845f083218b426e8553082e12ac82f8a3f0e85105e343841684b316d412b927f093e096403882f4893f0aec33c8eaa893b127412b92b5057619e406e92b3176a095c06e86790cde337c4dc449d8b6a095c97c927f0965126e21985b8865b0cb48244417985e038685a8f9b209a3cc484280e11d210d963588f68828319e40a0866d0ce602f421284fb01464e7205ec0bd0cf2050620e8186817b0d9435384fb0146338c8f385dd165e34b40fd80dd0abe17a405e814116062a4c294905e86cb16bc35386790022478c86e85490a9e146c20b8187078a0d921a7c1a30301078e1a781e280a30d3c0284499869e1c2a0cac34f032912561a7880489030d3c3e041798cea19bc21241738ae219dc0b981790ce216f44c28520859b1b241664437a6a22c621ddc8bf1d010e4e2d484f50bf610dc24b4387a3a20eea1a7c393069e0dec1c383f789ee144c66543f5824a34fa1c9cdfb070e34841c98cf70c2a1c443c583f707e90d3e1a78dc6875f120433c83af00221f5a240d4390ac60e321d7c2cf0cda) (q (ReplayFast.packedGroup 6 0x56435a811f0e6a014497641d18bba0b320e7c6310482188c5c241c1a8b646920c2d313077e082410a8ec68303220c444414d8a2605320bdc4d7099215e20bac0130042007c9e6887a81f719b407d40bb9c6602ea0b9d2d906fd05ae09283ec82bb0f1489441578be218ec2e286b509021faa0a6c37b264904fe4dc82b11e2903ae99f89f5181a303c5e18c07088a041c2f982f70eaa170c3cd93dd084103968c489b1058a286a064c6c10d7631e2053c0eb030101ee04c87870b2d01960328073883202c2032c419019201ec0be81572586003c032807301ba05cc22d880d081a114c07282d905e6029a072c86b108e009c8b340c988322ecc20d92c300ca01cc229840d012621ac0b98682814f0e1c8ae40939e5a41248588e8d21722f9c85e407b80f6003c03280c101ba0124961844108320a9c04993cd0ffe150c08d80a7016209a2053c24f050207d2049c441018202fc06e826d04d616cc9e68cbf0a8501ee032845300e64b0c007807a80e7003c039840d011b4b8c87186a127e20b22039c04911964f348de840d0299019620d840d00ca01cc0ab910109be42c4796938b1f2d01ce88084c3001e106420d840d00ca01cc0ab80931aaa4b0c05388c721e6030442984a71a9a0232053d1010986003c20c841b081a019403980931aaa4b0c1ff815705da3534429808da39202241f8865f1c3a100a039c1572202131426184df1aaa197434182f105e605ec2ac8d4d035216dc1f7836f08064414187901c80cb440426484c5081a355420d84192586012400780650d064c6c8de921108ea01cc03dc207101901ce06080bf00920bbc058837701f209a2032d1bd220213242068049155201242cc80932202137c2068d5508361064961800f00ca02340398e9501ca3a6409f8e5080e716640468175011a166403d8073041a402a039c0c9006a02342cc8073041a3ffa039c1cd014e01cc18e407b806a3e7c7d48fa51f263d4c7a78f8d064203242d2850900f607444184065812610346aa841b08324b0c024800f2392166403280e502ba39447298e571c9a390c72585091219057609f820d1ccd04fe09f820d1cc504fe2d288090fc21e2c6af818481cb3ccc7188e3d1c7238fc4d68e3680cb166405380730112019420140d986e63cba032c037039a0c84064894300ca4b841cf40939aaa4b0c007845a811b023406c8487090a3042046cc0903823082007c3790832003c206841b012601246aa91010982137c992808d027e03948648f3320ee05840ae40e581ca05ac10281cf1e1205847d342059c82058474b41cf81ca05ac01b82eb1aa105ae0b58f091c820aac17e416ba7163e9c4548e5482bb3ebc9c58f3281cb41bc16e8f18811b10340078379012635540468fa081270de410284fd0686004c00c809316f622b42f5843310c61742049c27d06f2081420d8e9b063210340078419012605740b591171e6610e406480e50de61c5c3ed82151dfd05ae20c837908360c64102827d001e1034049815d1e32032413c8ee120ea057c4f4415d9f3a3dcc74d815d1e0e138c0b5415d95323272049c187064213f41a180151d36024c1838eb11eea3c147d48fa51a0a057406485a509c61bc410f878b22120fe423284232882350c7c98f4300ee0e140e743079d360d141838f1920e241b406488891aa2169427887110e2e4ab43c587d122120fe469b863d2526183c8958798860f0c1c10a8efa860f3a6c1938307042a1bcc77c871719910c9e10a8ea0860f4434175842684fb1034858840d1dda0de410284fd0686005420d8319081a106418383b121660c9c7ca8e8b1e56427c273815f1992153c1d18d110e324a2406386f5203a0e54823835d042a09f21aec24f05e90c9e2068379040a13f41a18015213e153c1d18d9d25c50c1e18c840d2166103420c90b7081a106c183821f02be3caa183c3790836061c0ab84e3060e103410284fd068600547958d110416031c8008d5720390c1e2068f94840b003c7cd808d860e003e20c808d1f3a02347cb8379001e44042609325009204fc206800f011a3e541bc910109be106c0b5c3ef1e0632747b9413fa63612ca046c379001e440426093250632106c2068419011a3cac85b8e8b216242cc32f8cc9034a1c4438b90470e3a1f4425e901d027e085c13e413f9d16093c0f78fcf197609bc59d820d200102361ae91010986137c0488345011a05ac79990c11d26032496b904f03b6344438881610f1641a409f83271abe0fec8538465226104fe88084c5049e49fc09f90a708ea255209fd101098204fa0b5c3450122440426f808d06ba221a09fc05b0b2e46f2046c35d1d1a42f479681db084e16940648d110e221c5c33092ad036a1e2c3e8910907f234dc09f92930e0205aa007c3190836103420c83af0e060e6c1dd84e90b4a08647278f991e062f9c7b4917703de02347a08f910a16003a046c08d040a33121ddcf9d1e6613b466141cf839e2d521d7c40d1dda08647ca439b9d3e3bd413c8eae86ef02c40fa434f9d4609e477f431986f213e4289812b0a82004c22192a4860f106486190bb081a106c85a82791e61079614b88e91122204c2eb404d83ca0132182c06f04c9096e12e916a82eb3c3c782820d1e6903c61be81f309f2440418380f100921a5406e809b236602fc200854081e313e4880809b09f2) (ReplayFast.packedGroup 6 0x7e00f811d01ea005c19b837f007e028c050809b00de034417d80ff09aa05cc08885e081a3007c07a8337023a3114077806f09b2007c01f809b014203d419b837f023a343408786a7051e0a340cb84d501a20c62087c01f007e0f1407a833706fe11040fd919101ff03d408e81f481df007c22980f508b201bc36784d91c3e00fc04d80a3078a0cdc1bf8441023a005c27d81ab081e49642bb93ad1fae16c423982c9232210ec2ab8239026101be01f80f5003e0cdc1bf8459026606ac3398679043e175400886a7130a126a01fc0f5003e0cdc1bf845908a604741b6801701ba157c4708341007e134428d926106ae147c28b8a9f0b1e087c14789cd22e2043c10e90271cda0a0c1eb8c9a807f007c1a088e101ea0cdc1bf844108b204741b6801701ba157c4be81c301de15cc2b8814306c60044811879709ba01bc0b385c1167e10440b18267146a0c7409f8ec9205e409c7369033007e4052077c01f01ea0cdc1bf844112fa070c1a0811d002e13640a782fb05fe0ce40ae86a10cb6078c07780ff079639ac4b9801d26d105766608b4c829f007c07a833706fe11044be801f09b2387c0e1819b068203d419b837f08821164229811d002e07d46229191062213ec0ae83cb071e06146a4814f08fd05765298d591a69053e0e38d4e821f037423485d728f6224200fc10f029e03d41bf84fb023a005c0d5857b0b52218c0bd859105c615e49ce83d10ce6050433c8fd7087624e421982c905120dac2f4801f279a0964125414f8832043e2bd8133023a1164431801701ba0c341a088e102ce434c8b8806f051a3234087404d830e013208ec0b10832047433c814f05c6060c0fd859109f615e4317801700fe19b416881410ce603d41bf82c9127210ec150884d146a4f3435f414f823a19e4008866d0ce603d42b8841906fe1294811411d89f603d408e8011063e094c12f857724c215ec70f82070a9e07147eb8ca706721104207809b06d61e4c00f805f02630554259411d84ba0c7a07ac1f301ea04c409980f50ce619b422f811d01ba48440a089cd0262057400881a3002e11648118571279a254c0a7816b0d0e059482f869317bd05ae7ef82091ed1053e0b5814f067622bc343902882d73c648148fe902d639d2098c0a5023b0d0c07ac0f5034613646c9857a81eb05dc27a872d034650d41828e1f0af6005c07a817f023a499c1a0824903e2040c99184bf250103d60d181310af60e9c07a43058a9a134c22492588347068c2f4830503460c340b343058346023c2c780fb06090c360998344834705dc93084f50a7e15ec1a980a1061a387c26c837b06ba0c5422081a3192e1fc4305435d89ea14fc48c85b086a702b4186834102ee13d418ac72d09b249842bd8017153e114c17d8cc10d9e1104488430d8ade15ec186892107950c3627a872d1c3e1364930857b0142026c1a9826d04ca034422980b706f60c3422087f10d9e0c521a9c5bb0af6114c04d80a11c3e136427a81f1017e1b3c2d88c6f09660d44017837b00c50d4607780d704c50d0e1a183458682050a1a1c67902650cb628985fa843f19cc2f285d50cf219b400885d081d703ac10f4327a422118a192cc2905362f32190c0dd13662b3c14d8aea863b03744dc41e581ba079420443118622383218dc1f322490c6606d9280862b182c2d8430f8c5a10c458585110a1e05e2186c7d7092d0c1e12b89a28603107405842f9a58e1ef2179c03907790bc6271830081931b1406442d581a6328204ec5130139065e00982d480fb065c03e42e181ba210216ec4f505c103e60ec80f8828719e40a142c989a6173a15fc23706190aae3648360826b004409a42a7846e0a220f1c2ff05f60afc13441b989ce0a7a0c9c4830a91063675a9142829327940a48a0905560c54507415985d606e424685690bde1a3c89b4149854e0aac5078a0b08aa283429589e50292087c64391e48293282c22a8a0d13ca06340e4882f087e46cc50286950d32064c50180b907d60d140a48158831b0aac1738a0e82930524971903908e2038c2088db325a5056650685f30606282c1558a0f0d6e281c31e89af03c616243ce848108561d440c681588557279450582ab165e087c1728353059227d422a8a0d0a560b144d742c988a60aae155821f1412279417291d085572794597802703222822153c45313e90a56623820b26c509f656091d117ba27945e9907b1591022610c808881b3036478f427380e6106c2bd8065068201c410f84fd0af215341e0939d03f603742af92111f720cb419282d904e643b414a829b23a22e0c4ab8c4284e7282c50189e50df62822135c6850809090627884ed218508560478178840f49846738134840b1544968820083333f24286907882cb2c7c76c89c882b3436c8ea80c882af2aac14d89a080b7018403a4045808a0be472480331d5900161e280050af636940994005878a153c2bc84c90af619c433b88630b524f046d283d91a5a016c9f881570342066423b84b501ba0014139934c82af19dc41193c11b4a34b41e2808301820d44210405b87b20f1402d932507ba165c2c793cd0ccd047e1e2912709ea13041ec836d1cf6016c99283dd0b2e4f340e9857b0866163a05ec61f0c5216c203ac367089a0daa028c1570f7500fe2d3803f06361fdc063807510ae1edc05e81650ebe))))) (q (q (q (ReplayFast.packedGroup 6 0x16840028d14808303fc82980bd01564214077807904d23dfc037860d06b6421c78d818120fe4b24176845d0d9a273404380ab210a03bc81b90831efe01e478d86150e261db438c86e700de18341ad80bd210e060483f8711008203fc0e68e7d022e01b414f907923a208ac08d883d0b06450a043c0ab210a03bc0fa4079882241fc055908501de02f404390371efe420c84380790fb5021e0438f7e817b02ac84280ff20a619e427d80bd00df02ac84280ef206e3dfc84180ff20a601bc27d82d5203604ac40582611e3639f4063c0c725ad04ae055908501de40dc7bf80ff20a601bc27d82d52036420c207907f0196107478d86150e221c6439a86f504660a646e6406f8156421407781f5015642140778f7f210628a4843835b1cfa332438b87d100de02ac84280ef206e421c5148f7f210639f466487130eda0bc483c87170fa234bc08dd08306b612ec298836d096103fe1048f7e81f703fc74040eb8cba421c7bf8e7d223610a2055c20d1efd027608b829c811b103c83f4087806e39f2018c0ef2545006691790c4801f003c03282731d1a38b41d888211d0d003e00c800f083603bc2068f991f3a3e547b48be71e050066007841b04e60194077837d081a04ac00a80311f3a3e547b48eaf1e063e5c09283b1087a3e442329440801f1034007841b04e6019404680190782021a00cc37d02560064068409384f2411a046d0b1217a1694278800f05fa10a432e87170fa2172c30690b909fa0df49a88574801f106c0778523001e1034049400f8836003c03280ef081a139c046809d0852184438c87170e261bd43e8876d1a6e0bc479083951dd1027678a827922ca4102046d04f1e66139c1fa812521360dcc0b84087810e0ec41a78ef6810f42bc79382792151018e135804d8f56086a021ce911c9e086410693451c5900d68268f691fb608640408ece805712a44e688ff00860a8c01a802a808727cc0ac8996806b05644c7402b94460b144db40218b0e45048f0401b80c600ac2ea840f083200d4908802103e6027406e862d09ee006c026804308de118c8e980a10136021c91581f10fe9021e27b82d505ea1bfc0f882bc80c710746918034809b01349a890aa809b14e4766404383e618b406e80211372006c7ed402b804207cc06e80350c5a13dc20c85ed131a136c54f83c907a60bfc041945d014208bc13d4021806a006c026837d07a6013429c837d003607cc04e80350c5a13dc29180a30142026c0f885d900c612cc2f4845308820f24367802109ba31bc2a9402181ba135c010802b047e046c02183a480c702fc04d80a10146024406e83a70342018c2f481a106da114c2208087005e325c1a84087939a0764008823f05120b6425680ab11b611fc61f404d8036013401a809b0142106404e84f70c5a4e7c9f884310a2a50ec9a880dd017e0f2420083a52366103c34a8c32809b006c8e1803583e600d40a2862d08620fdc0268b0b01ba10649088463249a26e4480908e809b107401a862d07ee10c428784d126a2133404693f109ee098c0268087227643e41d08d6311c2009428c824c809b00d4316808d028a037421884d126a2106427b80eb11c2201c0268519081103ae01a862d011a05143a9826a811b00d431681450862143c27b84d126a2133428a851107ee106418782d502f20974130828b081e023417d847b01d6122c4bc91b303ca3f6a075c0dd0d9e021c21f819d08124d04075408d81ba4d441768201011a345c07d8140811b023475f4141833a10247ed41378dbe1b8438e8713033232f480f40fb8646453a021d3f10d4e1634169403586fa03ec00f81f306da240409b841d008639f478d8001006a1b94379840f1a2641fa021c01f027e010c79683b51e6104fe86b8e908087010c00f836d00021ba43b4833306da49e47cd4137883a181408b83b5023b2b0c74841179cfa049478d40fb86f60db407d8117023a13ac20e83ef06621da43748d0b1c9e3e2c63f8f02823b045c07d837b06fa0db483c8e7d1efe015427685ab083a3c6a08bc01b06fa0db48428d0b1f35044673e8f7f1f92406c01b827103ce066207dc01b06fa0db407d81f31ce240dc01c84eb06621da438d8cbd1ed103ee0f9904c81df03bc05880fb014605042bd40fb802e02c407d8253003e03bc0d5825d05a20ab400d8d5501ba045c14989cd023a30dc64f83a71ad903ee00f80ef016206ac00d8d55002e037418f81410cf219cc03f810300220b4451a8c37026e044407d82b10c0e18244c28193115e03aa09bc0b101de0c7c33c807f01ba00440f784fb0d4e4e74050809b21f64aca09acf031d3e082c78640ef816213ec09a80ef014904d605884fb11c207bc06e81350cf215c403f8011166617a46d44135816213ec1a08017063e15dc12e825321de4a3c52986be822f01cc09b833f027e484400f8017074e498470f8235016213ec12d831f04a604d408b413f81460c0468b411794a6045a09bd2110af504ce1a38ef0826309e4776411d91ee0adc517813714c104460d584ce821f28d43288d3481ff19343258811117d006e00f801a81eb006c07a85e91241006e07a801b01fe49842fd85d3071903fe1f2801081eb007c00d862d0381006e16786790022006a077c6790afa152c12e8679199a3b72068c4f5273a0e4a037cd3720fd00fe0ff895925b1) (ReplayFast.packedGroup 6 0x13fc42881d282d7019428041678992130c26080dd09f213d400d853d03e207cc07f8163280e0594448816726463aac06080bf02d6027c9e6836914a9027e04f807a82e30374193881682d708e4051809b014234343fa81b105120a9c34b87791959059e16c945d0ea60f3408b4163806a080c7ed40ffa6a2018a073c39701ce20d49b587b30fb2166c9ac8ac681cf0e5c06e91d10322039c07f40fb8d0603bc00880fa807700ec84e415d803e355207ec0fd04da09a41768306807b0b1c0424033807a00cc7274159883200620a7c219020d04ce291836d268e0dd42588019216a106485d8279218501b6273806c82633e6c2828f30821b22ac7a04107820e04c47674107820e3abc279810d026638b40f887c700a63af2099c1071d5e13cc19580450266076c389876d0e2e1d14149810d1de22394954829d1dce09bc5a6410d821a04ce0838eaf065621641d3880705c63262086c10d02623b3c47281071d5e13cc195804503b61c5c3e887110e3a0a643068e2d02663bd492b850d0a0612ec773837b0bf63bcc4048eee821b041c1958e2d02623b3c0928e9f029e3bc43c2810700720ff4086414f9d5e041c279801b1dea10a438b87d108223bd469b8eec826707c475e413183e63abc08381331c59043620e8ef4820f3b8c20c8eaf1dea3b8c20d8e9f1dc610340988eee8077037401d82931136501c2c4815d02c637940138159029e041c8e8921113f5041e13789e314ca06d45cd81f9027a041c11682b50e961d343cd872f044a36d40ee810d26464a4c5e34107a22209445e3810701662f1404793f11a860da428d828a81670c2405988250e5e12620acc1631bca056401d8293046e162c1778cd3040a48aa0b1d40702ba1af444d85890612056401d82930cba1a2c2b4816317364e0411b93ab178e299445385f302ce2f2431e8487225612520b3c15321be26720b1d4070ad2057444d868b00760a6c17391f713ba4eac4cc415d9136501c2c48bcf13fe06ec0ae85f51bc905764ff8bcf0376501c0138a7f25ea1d643da921126d627ea0acc03b05261a7c31c86a101ba226c0ac9381046e194415f828d051637940d481dd280e15a40ae8bcf13fe06ec17381ae82bb1ad42b4815d05ce1cac0c781ae82bb2f1c2f9873307d62f120acc89b061218e401d829302b2053c0ae83250536162435e8b9b03f21a2c6f2864f179247b43a687490e5e125407985f303ba4c8c5e3415d979e30a456d818b176105664f189fd031627720a7ca2f004e2dfa01dc0dd16b9000e06c815f1cf6000c20686f523921f942d2803b1a5e428a06cce83009a036471d414586960062007c419001e355407782690682345c00b86ff0d19003e20c8337001d050e195804c82830cac8ab84eb09ca006c85f4057a26a045c5e1801900ae30148d491d11815015e5e180dd029206ec60691d50eae1f643a891470eb21e2436285872286167c56a920522c6142402b8c0b035a0cba02bc05701ba05245e18455181e4b9c2998222822f045c065890301ba44d408b8141037e238429181f104363aac4bc81df0756125c3dc8581082d05061a081c9235217f4095d3190237216400c4117803204469558375191d043e4cf8a5d13d9042e16c810f119d03fe1728dea81cf4dac41a87b3052e226c3ec858b01ce166a076c9950b3503ae5ec846b22924bd206dc8a714ae214c085823d048e0d3457e818d1795034e50f91d113e5032e00d80b0818f03741488569172902f620c800e8157455c00d85da813b032c0cf408d991e14245c49096810f00c4716406d89c23e6a026c41b003101062d28e8a806f104c7454019808242147bf804d006e3fcc7bf8019210639f466480870ab601b438b87d10102010484290810792342478d808d210e069440490370b4e406c12780ec811b00dc7f98081010e156c03680410792342478d908120fa3dfc00c90831cfa3324388878b013a034c80d91930119027673e8041210a00648418f7f07fe01bc12b9037018e406a043c0370f563fca03ccd990eaa1fb4189406f84ba02c2036c0411efe421410b9052809b08647714041806e005c7f94019806e3fcc00d80190c1a010427a80eb19cd010601b8ff3003242147bf82191dc6085c82993a30ace125a00cc0190082132c2898515009a01b2020c1f303e20102036c1f3206d010673e8f7f0036421c81b84290e221dac02084c30032421429e804d006e3fcca2e82030f5641f400e8cb31dc5013684280371fe604449c2804c80833dfc73e8019210a15040f8836d17763f2200cc0371fe6154427a80190af100de7bf80ab210a03bc81b80ff20a6010400d908709e201b401b85fb03e20db47e48e7d1b8610a408b87110e3a0dec0cc829904e2202c12a901a806f02ac84280ff20a6010401b806d8a22143c2c79260806f39f405590851efe010400d908708521c5c3e880370c1a13c427a80ad0c62188c32e84a306be171c2d3907f23f6406a020c0ab210a03bc81b8f7f210601bc30680791e36185438b874500da01048418f7f00f23c6c30a87170fa201bc306835b017a421c0c0907f03124a6c80d4041808202ac84280ef206e420c7bf80791e36185438b874500de1834036c26f01390106055908501de3dfc037860d06b602f484380791e36060483f82690b7e036c07f905303ee4b2402093890816)) (q (ReplayFast.packedGroup 6 0x94414802726ea193c2304025817e07c400d803f000603740128cff052203c48e880fd0059009606e8783121e027c1ef8816802b000c31886230a6e07c429f853b0036003c01f80dd015a128c25083831632484447e80151d8223844468cfe802b000c311853703e214fc01f80dd018211e405087f519fe4c9a007c003002a4e8c1f983d1002a1eac26580bf01164ac49d180c1002e075c01f800301ba073c0fa805b004a017402c87f10b0a129c132800f19fe40a2012c7ab09964ac405f80c103ae00fc001851d073a07b436686c902de1c845a98b1f1b6634d48e84015a8ba005c01f8003020e086c9558365006625e40318109002a125c0fd81f5191e01b445e802500c2147c03a4025991e01b47c5808d0a590056a2e81d70ee24f149ed8dbf0a760f6c15d8015003a009405d92a707cd018e00b821b12f2238401f800300360f440fa855512f2080c9c2801d1b2a4f5c1e8403f800600d606e82ad05524acc058403197ae3a42007c10b1a69000e001800f006201bc15c80350006003c018806f04d64ac4058825311b2054c09d80bf0116052c15083010122170c14980dd007e0ba451089ef00f2276201fc03f060606ec06483170eaa1d6439f87ed00c6041413a93f30329018e5278b99171a0b9444a403f97fe29c46008bf30d6a0bac0da8894806300d405f80c1001e02c401880dd056200fc16a804b00c646cc34a867525e1018e007803f05b20a4c993404b8f564e8c2c2854704fe05e201fc03f001e02c401a80bf01820a4c001806304d6151ca2e83f301024ac407481a7058631f4a1083c9025d00fe06e800f056202c401a81ef0006012c06e800f056202c42e181ef00620b5401f92af05c2260c4b182f71249012e05f80c101ba018c135854707e6177c0d38462807f037400782b1016200d405f81ef00620b5404f92af064e0bfa01ac00f03de02c40f9800300620374083808704363aac64788e10066043412e82d503ae01b445082b1255e0d641b68326801f000c01880dd001e05944488035007e501c0258eab28ba075c08388e10a3247049a88fd71fd6022422d404ba2020124931809b05f22a1c34b83e0807f00d419580dd001e22440b28003006200fc0ea81eb03d201f4026804b018202fc024807b237a02141348237047603e2042c1d5017e01ec0608257010a06841438d0d042a166409c40858b0a1572025c035007e0cac00180dd001e059444881e900fa01341f781f103aa00c408392ab1d56323c470945d00da22f48e08fd7010a095c025845b04323e2a042c031007e075401a80031d56517406e800f1122059447091c11fae07c464792ab06560134190810902de18440428a2117fe315c5e081b3038604840ab813d016500fe01a837d03e900d600c80dd001e22440b28003006200d4a03803f03aa07c40f581e91cf6044499281d300fa112c92a8435018202fc25984890a3247049c08fd70b660e640aa403f81ba4c8c93181f50036150407f9351111a14447a481a911c2045463883df02e100d6001801902820374007889104de0db401a81f5005200fc727820d1a163984a2e9138807f0db400c803910c23d04029806b06f604da01ac36d0032037400781651122000c0f881e900fa00d47cd90bf1d22149c1188f310e2609843b68945096d00d600180dd001e059444881e900fa07c41bf803f1c9e4aac10680bf006a398203ec0a504d6030405f92b10f920e74131403f83e20dfc06e800f112207a40ea908d00320c840b2800300620b6401f81071d5623841dc821328ba47047eb83cd025a09f201fc1f106fe07a40ea836d0032050406e80c1017e00d4631803f08060984023806707be033420880830176012a01fc0dd0a4e04947a88b6903f20f8c17789e0806b020401f808b22bd003e001904d1ce2003c1b68167003200d41b28fdb02c63da49ed810728ba132c10b81fb018202fc2559029190601f42c28fbf08fa04648af4167801e0db40018e71209a0d9401a8fdb02c63da408384cb042e030405f8049205201f44688bbb1f7d003e001800f01b341341b280351fb6058c7b4810703fe1d4c2658217018202fc02481f511a20b04814400f8032000c738803906ca00d47ed810727b651743a981fb0956412c63681f524aa0d2481f400381de007c00b80031fbe3da4760820902ba40a400c852f000a31b4821904907523352001c017003e03bc01880dd02ca2244a0388fd023e041c052852f02ce0cac1e0804d03f62b940078feb04ae0cf41c88003024a03620b3c01f00620374448940702ca23f408f80a50a5e041c00b8294823f005c00f80ef02ba02fc931811f03e210dc686888c823f03bc0fa8d07000a238a018c167006203bc00f801709fa00640b5811f1ed231b41a5411f81de07d427e8017003e132426080dd02ca2244a0381e91a0e39ec08f844b06d23fac0fd938112bd05ae06e81071d820a54a03403182ce130c0b5945d0f56041c6478173016207bc01884ff021a006489a82f282e7130c0b58203003a018c1008167098203740b1816511220bb4177938126aa501c1b48e7b065613fc026881682d7130c031816701ba3aac0b581731fb64d540b2416b8986018c0b380dd02e63f6c0b5935302c905ce05f84c901ba02c403782b1013e4c820b5c167098203747ed81f5280e059444881e902d6) (q (ReplayFast.packedGroup 6 0x148c00a8019004a001406e91d90012157c00f852f0b36183449987d50e4a0884279829f01da27340138d3a801300b400a8019000a00247278e910ad62162004c01b0a46009401f8f9b0012430a01fc00501ba01342b4804123a2010c01f89b68087001406e8589058a297402c4041800a03744d589f30b12484401ec44713d900b600d81f10081005601e80150286009400d81f107de01040168e4f1e8234c437286f3081a344c7ca402d803607c402080431d2600b4746404383e2006c0048fd500a61f1c120801702ba0cf2004c4f10011010671d8f031e163ccc0298284807b00940a18015007a3c0c00d8f330082041c1058f0d002e0142020ce3b02ba0474302840d0cbe0bf4795403d803604947278e930c0a00b620682791d1500560a1802503ea005401640318b66135200ac031023a00f402480bf0182019404d8605008204947478e4f034a0052020cf030806085c3d592b11e32132c16088d0807b047408392ab04324e62018c01702ba04d40928390805b050c06e803d005a041c0188eab00822b94021898e806300b4083803d03ea07740a1800501ba3aac2af868d05b201045728031132e010e0af81348063162436280d5228500b601e81f502860094016804307860192016c15d01ba26ac201803118c6016c7cd81330059016e0ae80dd04d60b640028569136e48448e889b08087057401e81f503ba050c002858900861d448a39163044a08a405783ef000a100c0188c6300d201b436f86e10ed61c4c09886150ad62e047c84043800a16240ae8049007a07d40a1805b0e62451c3da87d30085016e0028589018202fc0ee83ef01ba458c114818f015e09ac0188c6301e60b64034806d23aa1b844f389db0e2607eca07941b026213542b5809b0291013606e80270146250a021c15d007a009400280dd04d6487c16c8043009a4754a288149014601664d29211139901364cb802713e5010e01e815d0286100c00280dd25ea27cc0ae800501ba1d0c908815b26d627b201ec1f503ba050c012800501ba07dc00b945d0086162411291470ea21f4c0268049017e030404087ab2562132c46881a1007a051c160826313224bd44de404d87de0132028cf0304323cc2026c0050b1201347cd90bf0b3a0d540dc404d820e037410c83b3079e0522021c1f528ba005c0a1802501ba26ac02188e10682041c0528c8f255625e416c8017000a0374026852b23a226d44d886cd0392090c3518520809b01b41f780010dc61b843758713009a04c410c8f02809b037400285271f363e441d9856900ee26dc04b921102be46244d8404383ea050c06e8049017e030404087ab2562132c46881a1007a0b0413189a68083057468b40379a1a0a22012cf69008200dc1b6804303ea09dc636893f086a147c030925501720094060804908f217da021cf69008200dc021832b06da21641d38901009705ec06840439ed2006c8278019009a3c54824840d0125010627384f309da13c48258019209a03d482740379ed200dc81482170412413400b8fde806f01047388f69004a00dc7df81f1209607545d69165009e40fc96c844b05fe0d1c00c815d06f2036420c82cc808339c47b48025006e3efc0f8904b22ca40fc1a3801902ba0de406c82271fb500de7b48bd51ce100ce2b08050805b149c00840138392030c05b915911c209dc1bf812d0982132c28f8fee80070db40018033006e072421b945b26a2006c18d802d0f5602fc52a92a501c6004c128805f02ea205498d93770c0500b61b68437005900de1b680030066037418d8462806717fc9638003274a0db418d92a501a200cc002856b268500ce1b680030bfe4b1c18d92a50255000e1b68e7b000623340fa40038066000c20e840f003236ec1da83a901c20b8c887403382364d8a001cc6d1b6200cc9b1811b01ba0db473d8463085a000c2b58019197a1c5c3e8803706ea01046974037a1663a3c85f8d4105f900ce0198697236500ce1b68e7b032e10fc0a8402d814a3aac16c945d022d005620c8e928023004401980cb0162393c74784e7060238ec74680151cea05849c58036802b00cc058825d01de0054016403380220cac00280dd1ce200cc2af801f002e05740268e61020e38ec7468d1702be26645138a65041e048c0d740339ce2004474880331d1e010c74981431c76393c0d28e8c80871064008403fa42226c2019c0111d22393c0a78e7100363a4406e80f106fa22dc15781d1213900b606e80ef01620ac402180310b46080a012c10706ca005c76040158162021c15480c1017e012c0184011828a393a007d0e7197500360068102800b000c22c800f000a3aac05f801118c600c4135803f000600541ba80190832019419f83c30e860aac6cf82fb0b420ca200ac26b05b2000c22a8246800b00fc00881f504ee003c00180dd003e005416c8005020e3b041a08025052a091c5bc86cd1d8a07ac1528b2c804b00fc00184fd0782106c05e807115ca252c19f83290cf215c42fc400585b2007c001815d018202fc0028933048e238c73d81130ee1005600f8011001e00fc00180dd014a05746838ad9002a3fa481481f916f22ebc1858b2c802b007c5e688b905b634ec8f38bae8023003c001801b0a7e005416c801105ba09aa00ac003001e005422a801b1d5600fc7ed826b000614dc29d80dd0e86) (ReplayFast.packedGroup 5 0x1c4c65e80231f39005e1a58f40801b030405f8009002a006401280dd03aa07c41ad80170022049401c800d06fe00ec306801d0042011c066802f009e131c98083a71029008679780cf1e3d007606080dd004a00540f88017001a0dfc01d893300120044093801d0132026c06d86c90bba1472006c1f103aa030405f92d900c2147c010801f004e011c033800d04221044244808306d610749aa82811c6607ea013c021003e0094004801503e2005c008812500321814781811d076a342a010c01503e2005c01280dd119a00ea00bc0c1017e0db473d802b086a026c05080308013005400c800906b600b400b865d001207d413b801506b603741b68e7b26c600ac28f806106d2495421a80270596041c47f820b186e4cf46234017801207d413b801506b6037400b802106da39ec015851f00c20da492a802723520b2c47f80d28043037400b8009002a0d6c00c80110002280401086e1003e0f8c3898cbd1f35005e00481f5002a0d6c00c8017004e00ac016c01111660002015ce7b00064b62013c0c1017e00641d3809b014200841b68e7b0a3e10d426a80d711a100865b48010802f484400a8017004a03740138005139a00844d5883513d9008600a8017014a0b6401280dd004e001401081af131d005e083801901ba0ee400b81488043001436280a505b2005408380dd012a06dc97a81490eb248443da8017035e2d0c4d840178abe194c8bb40098036148c00a8019004a001406e81f10012238400b8021005a23fc015803f05f60a9c020803d008646a401b4043800a037406380ed13d901060d99159006e00f600f8234806f03742b283d3029100b600b8009020e148c00280dd24222734052803705b200b401e85891356263c0af80e4807b273452f810e806f008400b8009014a0b6412a8036804303740028523007a005e00480dd004a009c0e581c3018602d4470834108da005429180a70386030c054940d020e006400280dd137a270c362802107020eb41e58148801307c400a802501ba0024013804d1a763e6c7e98e91015618fa004c0150032006c0f88009007e148c00280dd007a005c47f403f9f8639d48348f7300a613bc3e3403d937a269c4c885891ad5005e00d8015004a001406e826d011e484400b826b0abe007c27a80fb0076039c08f85d6802f011c00b8b9d0b31002606e82d900120f7c0be803781be07c429180150032001406e80371356265c2c4803d0a46001406e8455242227cc2b4816d10b203147cd4037804a037401b81b7139a46cc22a8697051623a201bc025000a037407682c50abe15ac2b481fd136e052401b81d1052d002616c80c10122)))) (q (q (ReplayFast.packedGroup 4 0x5400180ab001a002406f8045020e006400292a3014a3aac16c81f728ba015c1b68d0b26561fe49808f911f363d043af8769000e01542a281f10ed61bbc04b8f8b07164b646478389002616541ea816901d500360018107002a00641dc800d076e42ea006c0150032000c08383b7074e326489482de8013000c0838009002a00640128017197a003438c87670042049400e8e928043005401280090006041c00c8017197a1c643b3800d1e6600766e28604802f00249cd8024801b006c0fa80250012005400c800d024a0044376802a801b000c00d81070012005400c802520a20864685811d074e0b8c79240038012005400c8025001a07d400d801706da007409280030c0a3c0c42c83a7076a012c08e401d802a00647278e8d10b20e9c09f83a922523a1a001c0bf018200340fa801b002e005400c837100063e5c8498cbd029a1c640d887670041000e00681f50036005c00a8019007202fc060801d197a1c643b38003284605340d88021883e2052001c00d03ea006c00a8019017e030400b8039003a32f438c8767019a0db407b8d61074e000c40a84b3009603740809342803b0db400a801926323e740a684ef0362205420883a71f2a44542d28765066a1f447cd85cd0cba08d200bc0150032004401c801700a601ac37486e10ed2) (ReplayFast.packedGroup 3 0x3f3c292803319e6003c7dd85ad013a2eac38782b310b63eda007c00300fe0abc2208b488013014c00a83ef0006037400b800f001201aa00bc37502b1005618080028027000c0778007217e3a4400983470031004e0398002801b001c00180ef000a0294647800d0a5601bc001803510150036083800301de07bc0038c8f09ce0864014400984de1ba415887cd05ad001e0658003802a00640068859000e007c00680150032009406e8e4f00060d6c0fa936300764c0402a88cd1f15000e7278007003e003400180150032006c0f8804b09ea08d47ce8f4109de4cac1e59319037a144c19686230941001e001801507a6)) (q (ReplayFast.packedGroup 2 0xc058800700023f440038e8f00a600542e183ef002613b40018293000a03740ed8bbb0e221c7431792b3101609bc12281e08003000c0028001002214ac317880a800300340018013000a16542c985c3002a0fbc27681cd0526002469c801722ca076c5d687110e321c6c00587350dce0004317840f1016) (q (ReplayFast.packedGroup 1 0x60008013000601bc00282171ce9001600180130162001c0028419003204a46dd400580060004009806f03de2eec10b8fc2800300040f780028003) (ReplayFast.packedGroup 0 0x2000c0778e4f1f36032c0588f9900da07bc7a0840702b1)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31403 : (runProg 6 (evenMask 217) (s31403,get4 s31403 0) p31403).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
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
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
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
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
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
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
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
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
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
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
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
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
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
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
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
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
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
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6265 := (m.poolC false [18, 39] [30] 0 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h26 h40 h68 h82 h84 h86 h87 h88 h96 h104 h106 h108 h110 h120
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u72 := (R (R (R u88 (R (R Z1232 u86 86) u87 87) 88) u96 96) u120 120)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u8 := (R u72 Z353 72)
  have good : Claims4 f s31403 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3878,(R (R Z7468 u40 40) u104 104),(R u1 Z3 1)⟩,⟨(R (R Z1071 u86 86) u87 87),Z5020,(R (R Z1071 u86 86) u87 87),(R (R Z1071 u86 86) u87 87)⟩,⟨(R u106 Z2113 106),(R (R Z5751 u96 96) u120 120),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u127 Z3056 127),(R (R Z6647 u40 40) u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4316 u26 26) u87 87),(R (R (R Z7750 u40 40) u104 104) u110 110),(R u65 Z226 65)⟩,⟨Z1381,Z5156,Z1381,Z1381⟩,⟨Z2352,(R Z5954 u68 68),Z2352,Z2352⟩,⟨(R Z3227 u110 110),(R Z6848 u68 68),(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩,⟨⟨Z506,Z4498,Z506,Z506⟩,⟨Z1553,(R Z5522 u26 26),Z1553,Z1553⟩,⟨(R Z2593 u82 82),Z6162,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3454,(R Z7038 u82 82),Z3454,Z3454⟩⟩,⟨⟨(R Z719 u110 110),Z4720,(R Z719 u110 110),(R Z719 u110 110)⟩,⟨Z1871,Z5620,Z1871,Z1871⟩,⟨Z2806,Z6456,Z2806,Z2806⟩,⟨Z3680,(R Z7251 u82 82),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4068 u26 26),(R (R Z7615 u40 40) u104 104),(R u65 Z26 65)⟩,⟨(R (R u22 Z1102 22) u24 24),(R Z5054 u120 120),(R (R u22 Z1102 22) u24 24),(R (R u22 Z1102 22) u24 24)⟩,⟨(R (R u106 Z2187 106) u110 110),Z5782,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨Z3101,(R Z6713 u68 68),Z3101,Z3101⟩⟩,⟨⟨(R u72 Z286 72),(R Z4354 u87 87),(R (R (R Z7799 u40 40) u104 104) u110 110),(R u72 Z286 72)⟩,⟨(R u84 Z1422 84),Z5185,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6000 u68 68),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3254 127),(R Z6897 u110 110),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z573,(R Z4540 u96 96),Z573,Z573⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5540 u26 26) u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2645,(R (R (R Z6207 u40 40) u82 82) u104 104),Z2645,Z2645⟩,⟨Z3505,Z7139,Z3505,Z3505⟩⟩,⟨⟨(R u79 Z747 79),(R Z4918 u120 120),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1920,(R Z5657 u96 96),Z1920,Z1920⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6518 u110 110),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3733,(R Z7281 u82 82),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4110 u120 120),Z7654,(R u1 Z43 1)⟩,⟨Z1274,(R Z5111 u26 26),Z1274,Z1274⟩,⟨(R u108 (R u106 Z2270 106) 108),(R Z5811 u120 120),(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨(R u63 Z3136 63),(R Z6746 u68 68),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u88 (R u72 Z393 72) 88),(R Z4406 u26 26),(R (R Z7831 u40 40) u104 104),(R u88 (R u72 Z393 72) 88)⟩,⟨Z1481,(R (R Z5440 u87 87) u120 120),Z1481,Z1481⟩,⟨(R u113 Z2525 113),Z6054,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3271 63),Z6935,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4580 u120 120),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u106 Z1758 106),(R Z5564 u26 26),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R Z2694 u120 120),Z6292,(R Z2694 u120 120),(R Z2694 u120 120)⟩,⟨Z3578,(R (R (R Z7181 u40 40) u82 82) u104 104),Z3578,Z3578⟩⟩,⟨⟨(R u79 Z785 79),(R Z4970 u26 26),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1956,(R Z5705 u120 120),Z1956,Z1956⟩,⟨Z2961,Z6570,Z2961,Z2961⟩,⟨Z3771,Z7343,Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4150,(R (R Z7712 u40 40) u104 104),(R u65 Z130 65)⟩,⟨Z1333,Z5136,Z1333,Z1333⟩,⟨(R u108 Z2288 108),(R Z5857 u120 120),(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨Z3195,(R (R (R Z6786 u40 40) u68 68) u104 104),Z3195,Z3195⟩⟩,⟨⟨(R (R Z482 u26 26) u42 42),Z4454,(R (R Z482 u26 26) u42 42),(R (R Z482 u26 26) u42 42)⟩,⟨(R u22 Z1509 22),(R Z5476 u87 87),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u49 Z2542 49),Z6112,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3352,Z6991,Z3352,Z3352⟩⟩,⟨⟨Z690,Z4680,Z690,Z690⟩,⟨Z1811,Z5594,Z1811,Z1811⟩,⟨Z2755,Z6346,Z2755,Z2755⟩,⟨Z3633,(R Z7225 u82 82),Z3633,Z3633⟩⟩,⟨⟨(R Z938 u20 20),(R Z4999 u120 120),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2019,(R Z5728 u96 96),Z2019,Z2019⟩,⟨Z3006,Z6608,Z3006,Z3006⟩,⟨Z3842,(R Z7430 u110 110),Z3842,Z3842⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3882,(R (R Z7473 u40 40) u104 104),(R u1 Z9 1)⟩,⟨(R u22 Z1081 22),Z5025,(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨Z2121,Z5756,Z2121,Z2121⟩,⟨(R u127 Z3063 127),(R (R Z6652 u40 40) u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4324 u87 87),(R Z7764 u110 110),(R u65 Z237 65)⟩,⟨Z1388,Z5161,Z1388,Z1388⟩,⟨Z2362,(R (R Z5964 u68 68) u82 82),Z2362,Z2362⟩,⟨(R u63 Z3233 63),(R Z6861 u68 68),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4510,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5527 u26 26),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2597 49),(R Z6174 u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3460,(R Z7051 u82 82),Z3460,Z3460⟩⟩,⟨⟨(R Z723 u110 110),(R Z4728 u120 120),(R Z723 u110 110),(R Z723 u110 110)⟩,⟨Z1894,Z5630,Z1894,Z1894⟩,⟨(R u63 Z2815 63),(R (R Z6468 u40 40) u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3686,(R Z7256 u82 82),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4078 u96 96),(R (R Z7636 u40 40) u104 104),(R u65 Z30 65)⟩,⟨(R Z1154 u24 24),(R Z5093 u87 87),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2212 u44 44),(R Z5786 u120 120),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u108 Z3109 108),(R Z6720 u68 68),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨Z300,(R Z4362 u87 87),Z7805,Z300⟩,⟨(R u84 Z1429 84),Z5189,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2454,(R Z6006 u68 68),Z2454,Z2454⟩,⟨(R u127 Z3258 127),(R Z6905 u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R Z587 u44 44),(R (R Z4544 u96 96) u120 120),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5546 u26 26),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2658,(R (R Z6218 u82 82) u110 110),Z2658,Z2658⟩,⟨Z3533,Z7150,Z3533,Z3533⟩⟩,⟨⟨(R u79 Z751 79),(R Z4953 u87 87),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1929,(R Z5662 u96 96),Z1929,Z1929⟩,⟨(R u49 Z2927 49),Z6538,(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3746,(R (R Z7289 u82 82) u110 110),Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4118,(R (R (R Z7669 u40 40) u104 104) u110 110),(R u65 Z68 65)⟩,⟨Z1285,(R Z5116 u96 96),Z1285,Z1285⟩,⟨(R u108 Z2274 108),(R Z5815 u120 120),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u63 Z3140 63),(R (R Z6754 u68 68) u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4414 u26 26),(R Z7851 u110 110),(R u1 Z415 1)⟩,⟨Z1491,(R (R Z5455 u87 87) u96 96),Z1491,Z1491⟩,⟨(R u113 Z2529 113),Z6066,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3291 127),Z6971,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4600,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1773,(R Z5576 u26 26),Z1773,Z1773⟩,⟨(R u49 Z2719 49),Z6312,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3591,(R Z7190 u82 82),Z3591,Z3591⟩⟩,⟨⟨(R u79 (R u72 Z793 72) 79),(R (R Z4976 u26 26) u120 120),(R u79 (R u72 Z793 72) 79),(R u79 (R u72 Z793 72) 79)⟩,⟨(R (R Z1971 u104 104) u110 110),(R Z5712 u96 96),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R (R Z2988 u26 26) u42 42),(R (R Z6576 u40 40) u104 104),(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩,⟨Z3797,(R (R Z7355 u40 40) u104 104),Z3797,Z3797⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z4168,(R (R Z7717 u40 40) u104 104),(R (R Z162 u8 8) u20 20)⟩,⟨(R Z1338 u82 82),(R Z5140 u96 96),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2303,Z5864,Z2303,Z2303⟩,⟨Z3200,(R (R (R Z6811 u40 40) u68 68) u104 104),Z3200,Z3200⟩⟩,⟨⟨(R u106 Z489 106),Z4464,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1516,(R Z5504 u87 87),Z1516,Z1516⟩,⟨(R u49 Z2546 49),Z6128,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3359,Z7003,Z3359,Z3359⟩⟩,⟨⟨Z694,Z4694,Z694,Z694⟩,⟨Z1815,(R Z5600 u96 96),Z1815,Z1815⟩,⟨(R u22 Z2768 22),Z6412,(R u22 Z2768 22),(R u22 Z2768 22)⟩,⟨Z3641,(R (R (R Z7231 u40 40) u82 82) u104 104),Z3641,Z3641⟩⟩,⟨⟨(R u84 Z951 84),(R Z5006 u96 96),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R Z2027 u104 104),(R Z5739 u96 96),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u106 Z3010 106),Z6624,(R u106 Z3010 106),(R u106 Z3010 106)⟩,⟨Z3854,(R (R Z7437 u40 40) u104 104),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3898,Z7486,(R u1 Z18 1)⟩,⟨(R u22 Z1085 22),Z5034,(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨(R u108 (R u106 Z2166 106) 108),Z5760,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨Z3086,Z6668,Z3086,Z3086⟩⟩,⟨⟨Z247,(R Z4332 u87 87),(R (R Z7776 u40 40) u104 104),Z247⟩,⟨Z1393,(R Z5169 u120 120),Z1393,Z1393⟩,⟨(R Z2369 u42 42),(R Z5978 u68 68),(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨(R u63 Z3241 63),(R (R (R Z6867 u40 40) u68 68) u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4518 u96 96),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1628 u24 24),(R Z5531 u26 26),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2622 113),(R Z6192 u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3488,Z7080,Z3488,Z3488⟩⟩,⟨⟨(R u15 Z732 15),(R Z4907 u26 26),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1900,(R Z5647 u120 120),Z1900,Z1900⟩,⟨(R (R Z2855 u87 87) u120 120),Z6490,(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,⟨Z3703,(R (R (R Z7265 u40 40) u82 82) u104 104),Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z35,Z4088,Z7641,Z35⟩,⟨(R Z1256 u26 26),(R (R Z5099 u87 87) u120 120),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u108 Z2219 108),Z5792,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u108 Z3114 108),(R (R Z6731 u68 68) u82 82),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4376 u26 26),(R (R (R Z7819 u40 40) u104 104) u110 110),(R u15 Z318 15)⟩,⟨(R Z1443 u96 96),(R (R (R Z5420 u26 26) u87 87) u96 96),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R Z2478 u40 40),(R Z6024 u68 68),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3263 127),(R (R Z6913 u82 82) u110 110),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u108 Z601 108),(R Z4552 u96 96),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1735,(R Z5550 u26 26),Z1735,Z1735⟩,⟨(R Z2671 u20 20),(R Z6230 u82 82),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3542,(R (R Z7156 u40 40) u104 104),Z3542,Z3542⟩⟩,⟨⟨(R u79 Z757 79),(R Z4962 u87 87),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1933,Z5670,Z1933,Z1933⟩,⟨(R u113 Z2943 113),Z6546,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3760,Z7295,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4134 u26 26),Z7686,(R u1 Z89 1)⟩,⟨Z1317,Z5125,Z1317,Z1317⟩,⟨(R u108 Z2278 108),Z5831,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u127 Z3154 127),(R (R (R Z6760 u68 68) u82 82) u110 110),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4424,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1495,(R (R Z5462 u87 87) u96 96),Z1495,Z1495⟩,⟨(R u113 Z2533 113),(R (R Z6076 u40 40) u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3317,(R Z6978 u110 110),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z659 79),Z4620,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1788,(R Z5580 u26 26),Z1788,Z1788⟩,⟨(R u113 Z2733 113),(R (R Z6322 u40 40) u104 104),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3614,(R (R (R Z7195 u40 40) u82 82) u104 104),Z3614,Z3614⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4982,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1975 u110 110),(R Z5716 u96 96),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2992,Z6590,Z2992,Z2992⟩,⟨Z3823,(R (R Z7380 u40 40) u104 104),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u20 20),Z4176,(R Z7729 u110 110),(R (R Z167 u8 8) u20 20)⟩,⟨Z1343,(R (R Z5145 u96 96) u120 120),Z1343,Z1343⟩,⟨Z2339,Z5868,Z2339,Z2339⟩,⟨Z3212,(R (R (R Z6822 u40 40) u68 68) u104 104),Z3212,Z3212⟩⟩,⟨⟨(R u106 Z498 106),(R Z4472 u96 96),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1536,(R (R Z5510 u26 26) u96 96),Z1536,Z1536⟩,⟨(R u49 Z2550 49),Z6138,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3412,(R (R Z7019 u40 40) u104 104),Z3412,Z3412⟩⟩,⟨⟨Z702,Z4704,Z702,Z702⟩,⟨Z1822,(R Z5606 u96 96),Z1822,Z1822⟩,⟨Z2787,Z6426,Z2787,Z2787⟩,⟨Z3649,(R Z7238 u82 82),Z3649,Z3649⟩⟩,⟨⟨(R u88 (R u84 Z1003 84) 88),(R Z5010 u96 96),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z2095,(R Z5743 u96 96),Z2095,Z2095⟩,⟨(R u63 Z3019 63),(R (R Z6632 u40 40) u104 104),(R u63 Z3019 63),(R u63 Z3019 63)⟩,⟨Z3862,Z7443,Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3970,(R Z7584 u110 110),(R u65 Z22 65)⟩,⟨(R u22 Z1095 22),Z5050,(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨(R u108 (R u106 Z2176 106) 108),Z5778,(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R Z3096 u44 44),Z6702,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u72 Z275 72),(R Z4340 u87 87),(R (R Z7781 u40 40) u104 104),(R u72 Z275 72)⟩,⟨Z1404,(R Z5180 u120 120),Z1404,Z1404⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5992 u68 68),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3250 127),(R (R Z6880 u68 68) u110 110),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4532 u96 96),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1659,(R (R Z5536 u26 26) u96 96),Z1659,Z1659⟩,⟨(R u113 Z2633 113),(R Z6200 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3495,(R (R Z7121 u40 40) u104 104),Z3495,Z3495⟩⟩,⟨⟨(R u79 Z743 79),Z4911,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1911,(R Z5651 u120 120),Z1911,Z1911⟩,⟨(R Z2881 u24 24),Z6504,(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3718,(R (R (R Z7275 u40 40) u82 82) u104 104),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4104,(R Z7648 u110 110),(R u1 Z39 1)⟩,⟨Z1264,(R Z5105 u26 26),Z1264,Z1264⟩,⟨Z2229,Z5807,Z2229,Z2229⟩,⟨Z3124,(R Z6740 u68 68),Z3124,Z3124⟩⟩,⟨⟨(R u79 (R u72 Z335 72) 79),(R Z4384 u26 26),(R (R (R Z7827 u40 40) u104 104) u110 110),(R u79 (R u72 Z335 72) 79)⟩,⟨Z1471,(R (R Z5427 u26 26) u87 87),Z1471,Z1471⟩,⟨(R u49 Z2511 49),(R Z6036 u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3267 63),Z6921,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R Z612 u68 68),Z4570,(R Z612 u68 68),(R Z612 u68 68)⟩,⟨(R u106 Z1752 106),(R (R Z5556 u26 26) u120 120),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u84 Z2683 84),(R (R Z6265 u40 40) u104 104),(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3559,(R Z7173 u82 82),Z3559,Z3559⟩⟩,⟨⟨(R u15 Z762 15),(R Z4966 u26 26),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1943,Z5676,Z1943,Z1943⟩,⟨(R u113 Z2953 113),Z6562,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3764,Z7305,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4142,Z7696,(R u65 Z126 65)⟩,⟨Z1324,Z5130,Z1324,Z1324⟩,⟨(R u108 (R u106 Z2282 106) 108),(R Z5836 u120 120),(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨(R u127 Z3165 127),(R Z6781 u68 68),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4440,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1500,(R (R Z5470 u87 87) u120 120),Z1500,Z1500⟩,⟨(R u113 Z2537 113),Z6094,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3324,(R (R Z6985 u40 40) u104 104),Z3324,Z3324⟩⟩,⟨⟨Z682,(R Z4640 u120 120),Z682,Z682⟩,⟨Z1798,(R (R Z5584 u26 26) u120 120),Z1798,Z1798⟩,⟨(R u113 Z2744 113),Z6328,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3618,(R Z7216 u82 82),Z3618,Z3618⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4988 u120 120),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2001 u40 40),(R Z5721 u96 96),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u106 Z3001 106),(R (R Z6602 u40 40) u104 104),(R u106 Z3001 106),(R u106 Z3001 106)⟩,⟨Z3829,Z7413,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4184,(R (R Z7734 u40 40) u104 104),(R u1 Z207 1)⟩,⟨Z1369,Z5152,Z1369,Z1369⟩,⟨(R Z2345 u110 110),(R Z5872 u120 120),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3221,(R Z6837 u68 68),Z3221,Z3221⟩⟩,⟨⟨Z502,Z4484,Z502,Z502⟩,⟨(R Z1549 u96 96),(R Z5517 u26 26),(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨(R u113 Z2570 113),(R (R Z6144 u40 40) u104 104),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3432,(R Z7031 u110 110),Z3432,Z3432⟩⟩,⟨⟨Z709,(R Z4712 u120 120),Z709,Z709⟩,⟨(R u108 Z1846 108),(R Z5614 u120 120),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R (R Z2802 u86 86) u120 120),Z6444,(R (R Z2802 u86 86) u120 120),(R (R Z2802 u86 86) u120 120)⟩,⟨Z3665,(R Z7246 u82 82),Z3665,Z3665⟩⟩,⟨⟨(R u22 Z1025 22),Z5016,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R Z2107 u42 42),(R (R Z5747 u96 96) u120 120),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3045 127),(R (R Z6642 u40 40) u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩,⟨Z3868,Z7451,Z3868,Z3868⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3879,(R (R (R Z7470 u40 40) u104 104) u110 110),(R u1 Z5 1)⟩,⟨(R (R Z1072 u86 86) u87 87),Z5021,(R (R Z1072 u86 86) u87 87),(R (R Z1072 u86 86) u87 87)⟩,⟨(R u106 Z2115 106),(R Z5752 u96 96),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u127 Z3057 127),(R (R Z6648 u40 40) u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4318 u87 87),(R (R Z7751 u40 40) u104 104),(R u65 Z227 65)⟩,⟨Z1382,Z5157,Z1382,Z1382⟩,⟨Z2356,(R Z5956 u68 68),Z2356,Z2356⟩,⟨(R Z3228 u110 110),(R (R (R Z6849 u40 40) u68 68) u104 104),(R Z3228 u110 110),(R Z3228 u110 110)⟩⟩,⟨⟨Z512,Z4500,Z512,Z512⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5523 u26 26),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2594,Z6164,Z2594,Z2594⟩,⟨Z3455,(R (R (R Z7046 u40 40) u82 82) u104 104),Z3455,Z3455⟩⟩,⟨⟨(R Z720 u110 110),(R Z4722 u120 120),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨Z1873,Z5621,Z1873,Z1873⟩,⟨(R u63 Z2808 63),Z6458,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3682,(R (R Z7253 u82 82) u110 110),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4070,(R (R Z7616 u40 40) u104 104),(R u65 Z27 65)⟩,⟨Z1142,(R Z5055 u120 120),Z1142,Z1142⟩,⟨Z2189,(R Z5783 u120 120),Z2189,Z2189⟩,⟨(R u108 Z3105 108),(R (R Z6714 u68 68) u82 82),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u72 Z288 72),(R Z4356 u87 87),(R (R Z7800 u40 40) u104 104),(R u72 Z288 72)⟩,⟨Z1423,Z5186,Z1423,Z1423⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R (R Z6002 u40 40) u68 68) u104 104),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3255 127),Z6898,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z577,(R (R Z4541 u96 96) u120 120),Z577,Z577⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5541 u26 26) u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2647,(R (R (R Z6208 u40 40) u82 82) u104 104),Z2647,Z2647⟩,⟨Z3527,Z7143,Z3527,Z3527⟩⟩,⟨⟨(R u79 Z748 79),Z4919,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1922,(R Z5659 u96 96),Z1922,Z1922⟩,⟨Z2912,Z6530,Z2912,Z2912⟩,⟨Z3735,(R Z7282 u82 82),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4112 u120 120),(R (R Z7660 u40 40) u104 104),(R u1 Z44 1)⟩,⟨Z1277,(R (R Z5112 u26 26) u120 120),Z1277,Z1277⟩,⟨(R u108 (R u106 Z2271 106) 108),Z5812,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨(R u63 Z3137 63),(R (R Z6749 u68 68) u82 82),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R (R u72 (R Z401 u68 68) 72) u104 104),(R Z4408 u26 26),(R (R Z7832 u40 40) u104 104),(R (R u72 (R Z401 u68 68) 72) u104 104)⟩,⟨Z1482,(R Z5441 u87 87),Z1482,Z1482⟩,⟨(R u113 Z2526 113),Z6058,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3272 63),(R (R Z6939 u40 40) u104 104),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4584,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1761,(R Z5573 u26 26),Z1761,Z1761⟩,⟨Z2700,Z6298,Z2700,Z2700⟩,⟨Z3582,(R (R Z7184 u82 82) u110 110),Z3582,Z3582⟩⟩,⟨⟨(R u79 (R u72 Z786 72) 79),(R Z4971 u26 26),(R u79 (R u72 Z786 72) 79),(R u79 (R u72 Z786 72) 79)⟩,⟨Z1957,(R Z5708 u96 96),Z1957,Z1957⟩,⟨Z2965,Z6572,Z2965,Z2965⟩,⟨Z3773,(R (R Z7346 u40 40) u104 104),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z4152,(R (R (R Z7714 u40 40) u104 104) u110 110),(R Z139 u68 68)⟩,⟨(R Z1335 u82 82),Z5137,(R Z1335 u82 82),(R Z1335 u82 82)⟩,⟨(R u108 Z2293 108),Z5858,(R u108 Z2293 108),(R u108 Z2293 108)⟩,⟨Z3196,(R (R Z6789 u68 68) u110 110),Z3196,Z3196⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),Z4456,(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,⟨Z1510,(R Z5477 u87 87),Z1510,Z1510⟩,⟨(R u49 Z2543 49),Z6118,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3353,(R (R Z6994 u40 40) u104 104),Z3353,Z3353⟩⟩,⟨⟨Z691,(R Z4682 u120 120),Z691,Z691⟩,⟨Z1812,(R Z5595 u120 120),Z1812,Z1812⟩,⟨Z2761,Z6402,Z2761,Z2761⟩,⟨Z3635,(R Z7227 u82 82),Z3635,Z3635⟩⟩,⟨⟨(R Z939 u20 20),(R Z5002 u96 96),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z2022,(R (R Z5729 u96 96) u120 120),Z2022,Z2022⟩,⟨(R u106 Z3007 106),(R Z6614 u110 110),(R u106 Z3007 106),(R u106 Z3007 106)⟩,⟨Z3847,Z7432,Z3847,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3883,(R Z7475 u110 110),(R u1 Z11 1)⟩,⟨(R u22 Z1082 22),(R Z5026 u120 120),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2135,Z5757,Z2135,Z2135⟩,⟨Z3068,(R Z6658 u110 110),Z3068,Z3068⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4326 u87 87) u96 96),Z7766,(R u65 Z238 65)⟩,⟨Z1389,(R Z5162 u120 120),Z1389,Z1389⟩,⟨Z2363,(R Z5968 u68 68),Z2363,Z2363⟩,⟨(R u63 Z3234 63),(R (R (R Z6863 u40 40) u68 68) u104 104),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z539 79),Z4512,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5528 u26 26),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2598 49),(R Z6182 u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3464,(R (R Z7061 u40 40) u104 104),Z3464,Z3464⟩⟩,⟨⟨(R u15 Z726 15),Z4730,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1896,(R Z5640 u120 120),Z1896,Z1896⟩,⟨(R u63 Z2826 63),Z6470,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3697,(R (R (R Z7258 u40 40) u82 82) u104 104),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4080 u96 96),Z7637,(R u65 Z31 65)⟩,⟨Z1155,(R Z5094 u87 87),Z1155,Z1155⟩,⟨(R Z2214 u44 44),(R Z5787 u120 120),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3110,(R Z6721 u68 68),Z3110,Z3110⟩⟩,⟨⟨(R u15 Z314 15),(R Z4366 u87 87),(R Z7813 u110 110),(R u15 Z314 15)⟩,⟨(R u84 Z1434 84),(R Z5190 u120 120),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R (R Z2475 u40 40) u44 44),(R (R Z6014 u68 68) u110 110),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u127 Z3259 127),(R Z6906 u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4546 u96 96),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1712,(R Z5547 u26 26),Z1712,Z1712⟩,⟨Z2664,(R (R Z6220 u82 82) u110 110),Z2664,Z2664⟩,⟨Z3536,(R (R Z7152 u40 40) u104 104),Z3536,Z3536⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4955 u87 87) u96 96),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1930,Z5663,Z1930,Z1930⟩,⟨(R u49 Z2930 49),(R (R Z6542 u40 40) u104 104),(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3756,(R Z7290 u82 82),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4120,(R (R Z7670 u40 40) u104 104),(R u65 Z70 65)⟩,⟨Z1286,Z5118,Z1286,Z1286⟩,⟨(R u108 Z2275 108),Z5828,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u127 Z3151 127),(R (R Z6755 u68 68) u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4416 u26 26),Z7852,(R u1 Z426 1)⟩,⟨Z1492,(R (R Z5458 u87 87) u96 96),Z1492,Z1492⟩,⟨(R u113 Z2530 113),Z6070,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3293 127),Z6972,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4604,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1782,(R Z5577 u26 26),Z1782,Z1782⟩,⟨(R u113 Z2727 113),Z6314,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3593,(R Z7191 u82 82),Z3593,Z3593⟩⟩,⟨⟨Z811,(R Z4977 u26 26),Z811,Z811⟩,⟨(R (R Z1972 u104 104) u110 110),(R Z5713 u96 96),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R (R Z2989 u26 26) u42 42),Z6578,(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩,⟨Z3799,Z7360,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z4170,Z7721,(R (R Z164 u8 8) u20 20)⟩,⟨(R Z1339 u82 82),(R Z5142 u96 96),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨Z2314,Z5865,Z2314,Z2314⟩,⟨Z3201,(R (R Z6814 u68 68) u110 110),Z3201,Z3201⟩⟩,⟨⟨Z491,Z4466,Z491,Z491⟩,⟨(R u22 Z1520 22),(R (R Z5506 u87 87) u120 120),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u49 Z2547 49),Z6130,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3375,(R (R Z7009 u40 40) u104 104),Z3375,Z3375⟩⟩,⟨⟨Z695,Z4696,Z695,Z695⟩,⟨Z1817,(R Z5603 u96 96),Z1817,Z1817⟩,⟨(R u22 Z2769 22),Z6414,(R u22 Z2769 22),(R u22 Z2769 22)⟩,⟨Z3642,(R (R Z7234 u82 82) u110 110),Z3642,Z3642⟩⟩,⟨⟨(R u84 Z952 84),(R Z5007 u96 96),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z2028 u104 104),(R (R Z5740 u96 96) u120 120),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u106 Z3011 106),Z6628,(R u106 Z3011 106),(R u106 Z3011 106)⟩,⟨Z3858,(R Z7440 u110 110),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3903,Z7488,(R u65 Z19 65)⟩,⟨(R u22 Z1086 22),Z5047,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R u106 Z2170 106),Z5764,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R Z3092 u44 44),(R Z6690 u110 110),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z256,(R Z4334 u87 87),(R (R (R Z7778 u40 40) u104 104) u110 110),Z256⟩,⟨Z1394,Z5170,Z1394,Z1394⟩,⟨(R Z2370 u42 42),(R Z5982 u68 68),(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨(R u63 Z3247 63),(R (R (R Z6868 u40 40) u68 68) u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4520 u96 96),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1629,(R (R Z5532 u26 26) u96 96),Z1629,Z1629⟩,⟨(R u113 Z2623 113),(R Z6194 u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3489,Z7107,Z3489,Z3489⟩⟩,⟨⟨(R u15 Z735 15),Z4908,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1901,Z5648,Z1901,Z1901⟩,⟨Z2860,Z6492,Z2860,Z2860⟩,⟨Z3704,(R (R Z7268 u82 82) u110 110),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4092,Z7642,(R u1 Z36 1)⟩,⟨(R Z1259 u26 26),(R Z5100 u87 87),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u108 Z2223 108),Z5802,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u108 Z3116 108),(R Z6733 u68 68),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4378 u26 26) u96 96),(R (R Z7820 u40 40) u104 104),(R u15 Z320 15)⟩,⟨Z1447,(R (R Z5421 u26 26) u87 87),Z1447,Z1447⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z6026 u68 68),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3264,(R Z6914 u82 82),Z3264,Z3264⟩⟩,⟨⟨(R u108 Z604 108),Z4556,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R Z1736 u42 42),(R Z5551 u26 26),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R Z2672 u20 20),(R Z6232 u82 82),(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3543,(R (R Z7157 u40 40) u104 104),Z3543,Z3543⟩⟩,⟨⟨Z758,(R (R Z4963 u87 87) u120 120),Z758,Z758⟩,⟨Z1934,Z5671,Z1934,Z1934⟩,⟨(R u113 Z2946 113),Z6548,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3761,Z7296,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4136 u26 26),(R (R Z7690 u40 40) u104 104),(R u1 Z91 1)⟩,⟨Z1318,(R Z5127 u96 96),Z1318,Z1318⟩,⟨(R u108 (R u106 Z2279 106) 108),(R Z5832 u120 120),(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨(R u127 Z3162 127),(R (R Z6761 u68 68) u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4426 u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1496,(R (R Z5463 u87 87) u96 96),Z1496,Z1496⟩,⟨(R u113 Z2534 113),Z6078,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3318,Z6980,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z660 79),Z4628,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1789,(R (R Z5581 u26 26) u120 120),Z1789,Z1789⟩,⟨(R u113 Z2738 113),(R (R Z6323 u40 40) u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3615,(R (R Z7198 u82 82) u110 110),Z3615,Z3615⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4983,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R Z1976 u104 104) u110 110),(R Z5717 u96 96),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨Z2995,Z6594,Z2995,Z2995⟩,⟨Z3826,(R (R Z7381 u40 40) u104 104),Z3826,Z3826⟩⟩⟩,⟨⟨⟨Z194,(R Z4178 u120 120),Z7730,Z194⟩,⟨Z1356,(R Z5146 u96 96),Z1356,Z1356⟩,⟨(R Z2342 u110 110),(R Z5869 u120 120),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3214,(R Z6829 u68 68),Z3214,Z3214⟩⟩,⟨⟨Z499,Z4474,Z499,Z499⟩,⟨Z1545,(R Z5511 u26 26),Z1545,Z1545⟩,⟨(R u49 Z2551 49),Z6140,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3417,(R (R Z7020 u40 40) u104 104),Z3417,Z3417⟩⟩,⟨⟨Z703,Z4706,Z703,Z703⟩,⟨Z1828,(R Z5607 u96 96),Z1828,Z1828⟩,⟨Z2796,Z6428,Z2796,Z2796⟩,⟨Z3651,(R (R (R Z7241 u40 40) u82 82) u104 104),Z3651,Z3651⟩⟩,⟨⟨(R u88 (R u84 Z1014 84) 88),(R Z5011 u96 96),(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨Z2096,(R (R Z5744 u96 96) u120 120),Z2096,Z2096⟩,⟨(R u63 Z3024 63),(R (R (R Z6638 u40 40) u104 104) u110 110),(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨Z3863,(R (R Z7446 u40 40) u104 104),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4050,(R (R Z7590 u40 40) u104 104),(R u65 Z23 65)⟩,⟨(R u22 Z1096 22),(R Z5051 u120 120),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R u108 (R u106 Z2177 106) 108),Z5779,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R Z3097 u44 44),Z6706,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u72 Z277 72),(R Z4346 u87 87),Z7786,(R u72 Z277 72)⟩,⟨Z1413,Z5182,Z1413,Z1413⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5994 u68 68),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3251 127),(R Z6884 u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z562,(R Z4534 u96 96),Z562,Z562⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5537 u26 26) u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2634 113),(R Z6202 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3496,(R (R Z7130 u40 40) u104 104),Z3496,Z3496⟩⟩,⟨⟨(R u79 Z744 79),Z4912,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1912,(R Z5653 u96 96),Z1912,Z1912⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z6506 u40 40) u104 104),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3719,(R (R (R Z7276 u40 40) u82 82) u104 104),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4106,Z7650,(R u1 Z40 1)⟩,⟨Z1265,(R Z5106 u26 26),Z1265,Z1265⟩,⟨Z2235,(R Z5808 u120 120),Z2235,Z2235⟩,⟨(R u63 Z3125 63),(R (R (R Z6741 u40 40) u68 68) u104 104),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4392 u26 26),(R (R (R Z7828 u40 40) u104 104) u110 110),(R u79 Z341 79)⟩,⟨Z1478,(R (R (R Z5428 u26 26) u87 87) u120 120),Z1478,Z1478⟩,⟨(R u49 Z2515 49),Z6042,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3268 63),Z6922,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z618,Z4572,Z618,Z618⟩,⟨(R u106 Z1753 106),(R Z5557 u26 26),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u84 Z2688 84),(R (R Z6266 u40 40) u104 104),(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3560,(R Z7176 u82 82),Z3560,Z3560⟩⟩,⟨⟨(R u15 Z764 15),(R Z4967 u26 26),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1944,Z5694,Z1944,Z1944⟩,⟨(R u113 Z2955 113),Z6564,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3765,(R (R Z7325 u40 40) u104 104),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4144,(R (R Z7698 u40 40) u104 104),(R u65 Z127 65)⟩,⟨Z1326,Z5132,Z1326,Z1326⟩,⟨(R u108 (R u106 Z2283 106) 108),Z5837,(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨(R u127 Z3166 127),(R Z6782 u68 68),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4446,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u22 Z1502 22),(R Z5471 u87 87),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u113 Z2538 113),Z6098,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3325,(R Z6988 u110 110),Z3325,Z3325⟩⟩,⟨⟨Z684,Z4646,Z684,Z684⟩,⟨Z1800,(R (R Z5585 u26 26) u120 120),Z1800,Z1800⟩,⟨(R u113 Z2745 113),(R Z6334 u110 110),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3619,(R Z7217 u82 82),Z3619,Z3619⟩⟩,⟨⟨(R (R Z888 u20 20) u26 26),(R Z4991 u96 96),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R Z2002 u40 40),(R (R Z5722 u96 96) u120 120),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z3002,(R (R Z6603 u40 40) u104 104),Z3002,Z3002⟩,⟨Z3830,Z7423,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4186,Z7739,(R u1 Z213 1)⟩,⟨Z1370,Z5153,Z1370,Z1370⟩,⟨Z2347,(R Z5887 u82 82),Z2347,Z2347⟩,⟨(R Z3224 u110 110),(R Z6839 u68 68),(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨(R u106 Z503 106),Z4490,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R (R Z1550 u86 86) u96 96),(R (R Z5518 u26 26) u120 120),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u113 Z2572 113),Z6148,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3434,(R Z7033 u110 110),Z3434,Z3434⟩⟩,⟨⟨Z711,Z4714,Z711,Z711⟩,⟨(R u108 Z1852 108),Z5615,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R (R Z2803 u86 86) u120 120),Z6446,(R (R Z2803 u86 86) u120 120),(R (R Z2803 u86 86) u120 120)⟩,⟨Z3666,(R Z7247 u82 82),Z3666,Z3666⟩⟩,⟨⟨(R u22 Z1027 22),Z5017,(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨(R Z2108 u42 42),(R Z5748 u96 96),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3049 127),(R (R Z6643 u40 40) u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩,⟨Z3873,Z7452,Z3873,Z3873⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3880,(R (R Z7471 u40 40) u104 104),(R u1 Z6 1)⟩,⟨(R Z1074 u86 86),Z5023,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u106 Z2116 106),Z5753,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u127 Z3061 127),(R (R Z6650 u40 40) u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4320 u87 87),(R (R Z7752 u40 40) u104 104),(R u65 Z232 65)⟩,⟨Z1383,Z5159,Z1383,Z1383⟩,⟨Z2357,(R Z5958 u68 68),Z2357,Z2357⟩,⟨(R Z3229 u110 110),(R (R Z6852 u68 68) u110 110),(R Z3229 u110 110),(R Z3229 u110 110)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4502 u120 120),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5524 u26 26),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2595 49),Z6166,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3456,(R (R Z7049 u82 82) u110 110),Z3456,Z3456⟩⟩,⟨⟨(R Z721 u110 110),(R Z4724 u120 120),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z1879,Z5623,Z1879,Z1879⟩,⟨(R u63 Z2811 63),Z6462,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3683,(R Z7254 u82 82),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4072,(R (R Z7617 u40 40) u104 104),(R u65 Z28 65)⟩,⟨(R Z1151 u24 24),(R (R Z5091 u87 87) u96 96),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R Z2210 u44 44),Z5784,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u108 Z3107 108),(R Z6716 u68 68),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z291,(R (R Z4358 u87 87) u120 120),(R (R Z7801 u40 40) u104 104),Z291⟩,⟨Z1424,(R Z5187 u120 120),Z1424,Z1424⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R (R Z6003 u40 40) u68 68) u104 104),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3256 127),(R Z6901 u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z579,(R (R Z4542 u96 96) u120 120),Z579,Z579⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5542 u26 26),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2652,(R Z6210 u82 82),Z2652,Z2652⟩,⟨Z3528,(R (R Z7145 u40 40) u104 104),Z3528,Z3528⟩⟩,⟨⟨(R u79 Z749 79),Z4920,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1923,(R (R Z5660 u96 96) u120 120),Z1923,Z1923⟩,⟨(R u49 Z2920 49),Z6534,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3739,(R (R Z7287 u82 82) u110 110),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4114,(R Z7663 u110 110),(R u1 Z45 1)⟩,⟨Z1282,(R Z5113 u26 26),Z1282,Z1282⟩,⟨(R u108 (R u106 Z2272 106) 108),Z5813,(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨(R u63 Z3138 63),(R (R Z6752 u68 68) u82 82),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z406,(R (R Z4410 u26 26) u120 120),(R Z7838 u110 110),Z406⟩,⟨Z1483,(R Z5449 u87 87),Z1483,Z1483⟩,⟨(R u113 Z2527 113),Z6062,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3273 63),(R Z6942 u110 110),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4586,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1765,(R (R Z5574 u26 26) u120 120),Z1765,Z1765⟩,⟨(R u49 Z2706 49),Z6308,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3585,(R Z7186 u82 82),Z3585,Z3585⟩⟩,⟨⟨(R u79 Z788 79),(R Z4974 u26 26),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1960,(R Z5709 u96 96),Z1960,Z1960⟩,⟨Z2966,(R (R Z6574 u40 40) u104 104),Z2966,Z2966⟩,⟨Z3774,(R Z7349 u110 110),Z3774,Z3774⟩⟩⟩,⟨⟨⟨Z150,Z4156,(R (R Z7715 u40 40) u104 104),Z150⟩,⟨(R Z1336 u82 82),(R Z5138 u96 96),(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨Z2295,(R Z5860 u120 120),Z2295,Z2295⟩,⟨Z3197,(R Z6791 u68 68),Z3197,Z3197⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),(R Z4460 u120 120),(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨(R u22 Z1514 22),(R Z5495 u87 87),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u49 Z2544 49),Z6120,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3355,(R Z6997 u110 110),Z3355,Z3355⟩⟩,⟨⟨Z692,(R Z4684 u120 120),Z692,Z692⟩,⟨Z1813,(R Z5598 u96 96),Z1813,Z1813⟩,⟨Z2765,Z6406,Z2765,Z2765⟩,⟨Z3637,(R Z7228 u82 82),Z3637,Z3637⟩⟩,⟨⟨(R Z940 u20 20),(R Z5003 u96 96),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z2024 u104 104),(R Z5730 u96 96),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u106 Z3008 106),Z6618,(R u106 Z3008 106),(R u106 Z3008 106)⟩,⟨Z3848,Z7433,Z3848,Z3848⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3885,Z7477,(R u1 Z12 1)⟩,⟨(R u22 Z1083 22),Z5027,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨(R u108 (R u106 Z2164 106) 108),(R Z5758 u120 120),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨Z3071,Z6662,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4328 u87 87) u96 96),Z7767,(R u65 Z239 65)⟩,⟨Z1390,Z5163,Z1390,Z1390⟩,⟨Z2364,(R Z5970 u68 68),Z2364,Z2364⟩,⟨(R u63 Z3237 63),(R (R (R (R Z6865 u40 40) u68 68) u104 104) u110 110),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4514 u96 96),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5529 u26 26) u120 120),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2610 49),(R Z6184 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3465,(R (R Z7075 u40 40) u104 104),Z3465,Z3465⟩⟩,⟨⟨(R u15 Z727 15),Z4732,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1897,(R Z5644 u120 120),Z1897,Z1897⟩,⟨(R u127 Z2846 127),Z6482,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3699,(R (R Z7261 u82 82) u110 110),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4084,(R Z7639 u110 110),(R u65 Z32 65)⟩,⟨Z1235,(R Z5096 u87 87),Z1235,Z1235⟩,⟨(R u108 Z2217 108),Z5788,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u108 Z3111 108),(R (R (R Z6724 u40 40) u68 68) u104 104),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4368 u87 87),Z7815,(R u15 Z315 15)⟩,⟨(R u84 Z1435 84),(R Z5191 u120 120),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R Z2476 u40 40) u44 44),(R Z6018 u68 68),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R u127 Z3260 127),(R Z6907 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4548 u96 96),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R Z1733 u42 42),(R (R Z5548 u26 26) u120 120),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R Z2669 u20 20),(R Z6222 u82 82),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3538,(R (R (R Z7154 u40 40) u104 104) u110 110),Z3538,Z3538⟩⟩,⟨⟨(R u79 Z753 79),(R Z4956 u87 87),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1931,Z5668,Z1931,Z1931⟩,⟨(R u49 Z2932 49),(R (R Z6543 u40 40) u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3758,(R Z7291 u82 82),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),(R Z4130 u87 87),(R (R Z7671 u40 40) u104 104),(R (R Z87 u68 68) u82 82)⟩,⟨Z1287,Z5123,Z1287,Z1287⟩,⟨(R u108 Z2276 108),(R Z5829 u120 120),(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨(R u127 Z3152 127),(R (R Z6756 u68 68) u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4418 u26 26),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1493,(R (R Z5460 u87 87) u96 96),Z1493,Z1493⟩,⟨(R u113 Z2531 113),(R (R Z6074 u40 40) u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3296 127),Z6974,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4612 u120 120),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1785,(R (R Z5578 u26 26) u120 120),Z1785,Z1785⟩,⟨(R u113 Z2731 113),Z6318,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3594,(R Z7192 u82 82),Z3594,Z3594⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4980 u96 96),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1973 u104 104),(R (R Z5714 u96 96) u120 120),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R (R Z2990 u26 26) u42 42),Z6580,(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩,⟨Z3800,(R (R Z7370 u40 40) u104 104),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4172,(R Z7727 u110 110),(R Z165 u20 20)⟩,⟨(R Z1340 u82 82),(R Z5143 u96 96),(R Z1340 u82 82),(R Z1340 u82 82)⟩,⟨Z2317,(R Z5866 u120 120),Z2317,Z2317⟩,⟨Z3208,(R Z6818 u68 68),Z3208,Z3208⟩⟩,⟨⟨(R u106 Z492 106),Z4468,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1532,(R (R Z5507 u87 87) u120 120),Z1532,Z1532⟩,⟨(R u49 Z2548 49),Z6134,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3378,(R (R Z7016 u40 40) u104 104),Z3378,Z3378⟩⟩,⟨⟨Z696,(R Z4698 u120 120),Z696,Z696⟩,⟨Z1818,(R Z5604 u96 96),Z1818,Z1818⟩,⟨(R u22 Z2773 22),(R (R Z6422 u40 40) u104 104),(R u22 Z2773 22),(R u22 Z2773 22)⟩,⟨Z3644,(R Z7236 u82 82),Z3644,Z3644⟩⟩,⟨⟨(R Z969 u87 87),(R Z5008 u96 96),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z2029,(R Z5741 u96 96),Z2029,Z2029⟩,⟨Z3013,(R (R Z6630 u40 40) u104 104),Z3013,Z3013⟩,⟨Z3860,Z7441,Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3915 u87 87),Z7567,(R u65 Z20 65)⟩,⟨(R u22 Z1093 22),(R Z5048 u120 120),(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨(R u106 Z2171 106),Z5767,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R Z3094 u44 44),(R Z6694 u110 110),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u22 Z267 22),(R Z4336 u87 87),(R (R Z7779 u40 40) u104 104),(R u22 Z267 22)⟩,⟨Z1400,Z5178,Z1400,Z1400⟩,⟨(R Z2371 u42 42),(R Z5984 u68 68),(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨(R u127 Z3248 127),(R (R Z6870 u68 68) u110 110),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4524 u96 96),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1630 u24 24),(R (R Z5533 u26 26) u96 96),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2624 113),(R Z6196 u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3491,(R (R Z7111 u40 40) u104 104),Z3491,Z3491⟩⟩,⟨⟨(R u15 Z741 15),Z4909,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1905,Z5649,Z1905,Z1905⟩,⟨Z2870,Z6494,Z2870,Z2870⟩,⟨Z3706,(R (R (R Z7272 u40 40) u82 82) u104 104),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4098,Z7644,(R u1 Z37 1)⟩,⟨(R Z1260 u26 26),(R Z5103 u26 26),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u108 Z2224 108),Z5803,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u108 Z3117 108),(R Z6737 u68 68),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u79 (R u72 Z328 72) 79),(R (R Z4380 u26 26) u96 96),(R (R Z7821 u40 40) u104 104),(R u79 (R u72 Z328 72) 79)⟩,⟨Z1468,(R (R Z5422 u26 26) u87 87),Z1468,Z1468⟩,⟨(R (R Z2504 u104 104) u110 110),Z6030,(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,⟨(R u63 Z3265 63),Z6917,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u108 Z607 108),Z4560,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R Z1737 u42 42),(R Z5554 u26 26),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R Z2673 u20 20),Z6256,(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3553,(R Z7168 u110 110),Z3553,Z3553⟩⟩,⟨⟨(R u15 Z759 15),(R Z4964 u87 87),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1941,Z5674,Z1941,Z1941⟩,⟨(R u113 Z2947 113),(R Z6554 u110 110),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3762,Z7297,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4138,(R Z7693 u110 110),(R u1 Z92 1)⟩,⟨Z1320,Z5128,Z1320,Z1320⟩,⟨(R u108 (R u106 Z2280 106) 108),Z5833,(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨(R u127 Z3163 127),(R (R Z6762 u68 68) u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4428 u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1497,(R Z5464 u87 87),Z1497,Z1497⟩,⟨(R u113 Z2535 113),Z6080,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3319,Z6981,Z3319,Z3319⟩⟩,⟨⟨Z669,Z4632,Z669,Z669⟩,⟨Z1796,(R Z5582 u26 26),Z1796,Z1796⟩,⟨(R u113 Z2739 113),(R (R Z6324 u40 40) u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3616,(R Z7199 u82 82),Z3616,Z3616⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4986,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1977,(R Z5719 u96 96),Z1977,Z1977⟩,⟨(R u106 Z2997 106),Z6598,(R u106 Z2997 106),(R u106 Z2997 106)⟩,⟨Z3827,(R (R Z7382 u40 40) u104 104),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4180 u120 120),Z7731,(R u1 Z200 1)⟩,⟨Z1364,(R Z5147 u96 96),Z1364,Z1364⟩,⟨(R Z2343 u110 110),(R Z5870 u120 120),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3216,(R (R (R Z6832 u40 40) u68 68) u104 104),Z3216,Z3216⟩⟩,⟨⟨(R u106 Z500 106),Z4476,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R (R Z1547 u86 86) u96 96),(R Z5512 u26 26),(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨(R u113 Z2568 113),(R (R Z6142 u40 40) u104 104),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3418,(R (R Z7021 u40 40) u104 104),Z3418,Z3418⟩⟩,⟨⟨Z705,Z4708,Z705,Z705⟩,⟨Z1834,Z5608,Z1834,Z1834⟩,⟨(R Z2800 u120 120),(R Z6434 u110 110),(R Z2800 u120 120),(R Z2800 u120 120)⟩,⟨Z3658,(R (R Z7244 u82 82) u110 110),Z3658,Z3658⟩⟩,⟨⟨(R u84 (R (R Z1020 u68 68) u82 82) 84),Z5012,(R u84 (R (R Z1020 u68 68) u82 82) 84),(R u84 (R (R Z1020 u68 68) u82 82) 84)⟩,⟨(R Z2104 u42 42),(R Z5745 u96 96),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u63 Z3025 63),(R (R (R Z6639 u40 40) u104 104) u110 110),(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨Z3864,Z7447,Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4052,(R (R Z7612 u40 40) u104 104),(R u65 Z24 65)⟩,⟨(R (R u22 Z1098 22) u24 24),Z5052,(R (R u22 Z1098 22) u24 24),(R (R u22 Z1098 22) u24 24)⟩,⟨(R u108 (R u106 Z2178 106) 108),(R Z5780 u120 120),(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨Z3099,Z6710,Z3099,Z3099⟩⟩,⟨⟨Z282,(R Z4350 u87 87),(R Z7792 u110 110),Z282⟩,⟨(R (R Z1418 u20 20) u26 26),Z5183,(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5996 u68 68),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3252 127),Z6889,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z565,(R Z4536 u96 96),Z565,Z565⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5538 u26 26) u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2635 113),(R Z6204 u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3498,Z7135,Z3498,Z3498⟩⟩,⟨⟨(R u79 Z745 79),Z4916,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1918,(R Z5654 u96 96),Z1918,Z1918⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z6508 u40 40) u104 104),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3722,(R (R (R Z7277 u40 40) u82 82) u104 104),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4107,Z7651,(R u1 Z41 1)⟩,⟨Z1268,(R Z5109 u26 26),Z1268,Z1268⟩,⟨Z2241,Z5809,Z2241,Z2241⟩,⟨(R u63 Z3127 63),(R (R Z6744 u68 68) u110 110),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4400 u26 26),(R (R (R Z7829 u40 40) u104 104) u110 110),(R u79 Z344 79)⟩,⟨Z1479,(R (R Z5429 u26 26) u87 87),Z1479,Z1479⟩,⟨(R u49 Z2518 49),Z6050,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3269 63),(R (R Z6925 u40 40) u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4574,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u106 Z1755 106),(R Z5558 u26 26),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u84 Z2689 84),(R (R Z6268 u40 40) u104 104),(R u84 Z2689 84),(R u84 Z2689 84)⟩,⟨Z3561,(R Z7177 u82 82),Z3561,Z3561⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z4968 u26 26) u96 96),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1946 u40 40),(R Z5702 u120 120),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u113 Z2956 113),Z6566,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3767,Z7332,Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4146 u96 96),Z7703,(R u65 Z128 65)⟩,⟨Z1327,Z5134,Z1327,Z1327⟩,⟨(R u108 (R u106 Z2284 106) 108),(R Z5854 u120 120),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨Z3177,(R Z6783 u68 68),Z3177,Z3177⟩⟩,⟨⟨Z455,Z4448,Z455,Z455⟩,⟨Z1503,(R Z5472 u87 87),Z1503,Z1503⟩,⟨(R u113 Z2540 113),(R Z6102 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3326,Z6989,Z3326,Z3326⟩⟩,⟨⟨Z688,Z4648,Z688,Z688⟩,⟨Z1801,(R Z5586 u26 26),Z1801,Z1801⟩,⟨Z2750,Z6338,Z2750,Z2750⟩,⟨Z3620,(R (R (R Z7220 u40 40) u82 82) u104 104),Z3620,Z3620⟩⟩,⟨⟨Z917,Z4992,Z917,Z917⟩,⟨Z2015,(R Z5723 u96 96),Z2015,Z2015⟩,⟨(R u106 Z3003 106),(R (R Z6604 u40 40) u104 104),(R u106 Z3003 106),(R u106 Z3003 106)⟩,⟨Z3831,Z7424,Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4188,(R (R Z7741 u40 40) u104 104),(R u65 Z221 65)⟩,⟨Z1371,(R Z5154 u120 120),Z1371,Z1371⟩,⟨Z2350,Z5890,Z2350,Z2350⟩,⟨Z3225,(R (R (R Z6841 u40 40) u68 68) u104 104),Z3225,Z3225⟩⟩,⟨⟨(R u106 Z504 106),Z4492,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R Z1551 u86 86),(R Z5519 u26 26),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u113 Z2573 113),(R Z6154 u110 110),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3437,Z7034,Z3437,Z3437⟩⟩,⟨⟨Z714,Z4716,Z714,Z714⟩,⟨(R u108 Z1858 108),Z5616,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R Z2804 u86 86),Z6450,(R Z2804 u86 86),(R Z2804 u86 86)⟩,⟨Z3668,(R Z7248 u82 82),Z3668,Z3668⟩⟩,⟨⟨(R u22 Z1031 22),(R Z5018 u120 120),(R u22 Z1031 22),(R u22 Z1031 22)⟩,⟨(R u106 Z2110 106),(R Z5749 u96 96),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u127 Z3050 127),(R (R Z6644 u40 40) u104 104),(R u127 Z3050 127),(R u127 Z3050 127)⟩,⟨Z3874,(R (R Z7454 u40 40) u104 104),Z3874,Z3874⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3881,(R (R Z7472 u40 40) u104 104),(R u1 Z8 1)⟩,⟨(R Z1075 u87 87),Z5024,(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R u106 Z2119 106),Z5755,(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R u127 Z3062 127),(R (R Z6651 u40 40) u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4322 u87 87),(R (R Z7753 u40 40) u104 104),(R u65 Z233 65)⟩,⟨Z1387,Z5160,Z1387,Z1387⟩,⟨Z2358,(R (R Z5962 u68 68) u82 82),Z2358,Z2358⟩,⟨(R u63 Z3232 63),(R (R (R Z6856 u40 40) u68 68) u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z519 15),Z4506,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5526 u26 26),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2596 49),(R Z6172 u82 82),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3458,(R Z7050 u82 82),Z3458,Z3458⟩⟩,⟨⟨(R Z722 u110 110),(R Z4726 u120 120),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z1893,Z5628,Z1893,Z1893⟩,⟨(R u63 Z2814 63),(R (R Z6466 u40 40) u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3684,(R Z7255 u82 82),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4076,Z7633,(R u65 Z29 65)⟩,⟨(R Z1153 u24 24),(R Z5092 u87 87),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2211 u44 44),Z5785,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3108,(R Z6719 u68 68),Z3108,Z3108⟩⟩,⟨⟨(R Z298 u86 86),(R (R Z4360 u87 87) u120 120),(R (R Z7802 u40 40) u104 104),(R Z298 u86 86)⟩,⟨(R u84 Z1428 84),Z5188,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R (R Z6004 u40 40) u68 68) u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3257 127),(R Z6902 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z582,(R (R Z4543 u96 96) u120 120),Z582,Z582⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5543 u26 26),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2655,(R Z6212 u82 82),Z2655,Z2655⟩,⟨Z3531,Z7149,Z3531,Z3531⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4952 u26 26) u87 87),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1924,(R Z5661 u96 96),Z1924,Z1924⟩,⟨(R u49 Z2921 49),Z6536,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3745,(R (R Z7288 u82 82) u110 110),Z3745,Z3745⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4116,(R (R Z7667 u40 40) u104 104),(R u65 Z66 65)⟩,⟨Z1283,(R Z5114 u26 26),Z1283,Z1283⟩,⟨(R u108 Z2273 108),(R Z5814 u120 120),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u63 Z3139 63),(R (R Z6753 u68 68) u82 82),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4412 u26 26) u120 120),(R Z7849 u110 110),(R u1 Z414 1)⟩,⟨Z1490,(R (R Z5454 u87 87) u96 96),Z1490,Z1490⟩,⟨(R u113 Z2528 113),Z6064,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3274 63),Z6943,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4588,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1770,(R Z5575 u26 26),Z1770,Z1770⟩,⟨(R u49 Z2707 49),Z6310,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3589,(R Z7187 u82 82),Z3589,Z3589⟩⟩,⟨⟨(R u79 (R u72 Z789 72) 79),(R Z4975 u26 26),(R u79 (R u72 Z789 72) 79),(R u79 (R u72 Z789 72) 79)⟩,⟨Z1969,(R Z5711 u96 96),Z1969,Z1969⟩,⟨(R Z2987 u26 26),(R (R Z6575 u40 40) u104 104),(R Z2987 u26 26),(R Z2987 u26 26)⟩,⟨Z3794,Z7351,Z3794,Z3794⟩⟩⟩,⟨⟨⟨Z156,Z4160,(R (R Z7716 u40 40) u104 104),Z156⟩,⟨Z1337,(R Z5139 u96 96),Z1337,Z1337⟩,⟨Z2300,(R Z5863 u120 120),Z2300,Z2300⟩,⟨Z3199,(R Z6792 u68 68),Z3199,Z3199⟩⟩,⟨⟨(R (R Z485 u26 26) u42 42),Z4462,(R (R Z485 u26 26) u42 42),(R (R Z485 u26 26) u42 42)⟩,⟨(R u22 Z1515 22),(R (R Z5503 u87 87) u120 120),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u49 Z2545 49),Z6122,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3357,(R (R Z7002 u40 40) u104 104),Z3357,Z3357⟩⟩,⟨⟨Z693,Z4692,Z693,Z693⟩,⟨Z1814,(R Z5599 u96 96),Z1814,Z1814⟩,⟨Z2767,Z6410,Z2767,Z2767⟩,⟨Z3639,(R Z7229 u82 82),Z3639,Z3639⟩⟩,⟨⟨(R Z941 u20 20),(R Z5004 u96 96),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z2025 u104 104),(R Z5731 u96 96),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z3009,Z6622,Z3009,Z3009⟩,⟨Z3849,Z7434,Z3849,Z3849⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3886,(R Z7484 u110 110),(R u1 Z15 1)⟩,⟨(R u22 Z1084 22),Z5028,(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨(R u108 (R u106 Z2165 106) 108),Z5759,(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨Z3082,Z6666,Z3082,Z3082⟩⟩,⟨⟨Z244,(R Z4330 u87 87),(R (R Z7769 u40 40) u104 104),Z244⟩,⟨Z1392,Z5164,Z1392,Z1392⟩,⟨Z2368,(R Z5972 u68 68),Z2368,Z2368⟩,⟨(R u63 Z3238 63),(R (R (R Z6866 u40 40) u68 68) u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4516 u96 96),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R Z1627 u24 24),(R Z5530 u26 26),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2621 113),(R Z6186 u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3467,(R Z7078 u110 110),Z3467,Z3467⟩⟩,⟨⟨(R u15 Z728 15),(R Z4906 u87 87),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1899,Z5645,Z1899,Z1899⟩,⟨(R u127 Z2849 127),Z6488,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3701,(R Z7263 u82 82),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4086,Z7640,(R u65 Z34 65)⟩,⟨Z1247,(R Z5098 u87 87),Z1247,Z1247⟩,⟨(R u108 Z2218 108),Z5791,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u108 Z3113 108),(R (R Z6727 u68 68) u110 110),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4374 u26 26),Z7816,(R u15 Z317 15)⟩,⟨(R u84 Z1440 84),Z5192,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R Z2477 u44 44),(R Z6022 u68 68),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3261 127),(R (R (R Z6910 u40 40) u82 82) u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u108 Z595 108),(R Z4550 u96 96),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R Z1734 u42 42),(R Z5549 u26 26),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R Z2670 u20 20),(R Z6226 u82 82),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3540,(R (R Z7155 u40 40) u104 104),Z3540,Z3540⟩⟩,⟨⟨(R u79 Z754 79),(R Z4957 u87 87),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1932,(R Z5669 u120 120),Z1932,Z1932⟩,⟨(R u113 Z2940 113),(R (R Z6544 u40 40) u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3759,(R Z7292 u82 82),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z88,(R Z4132 u87 87),(R (R Z7672 u40 40) u104 104),Z88⟩,⟨Z1315,(R Z5124 u120 120),Z1315,Z1315⟩,⟨(R u108 Z2277 108),Z5830,(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨(R u127 Z3153 127),(R (R (R (R Z6757 u40 40) u68 68) u82 82) u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4420 u26 26),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1494,(R (R (R Z5461 u87 87) u96 96) u120 120),Z1494,Z1494⟩,⟨(R u113 Z2532 113),(R (R Z6075 u40 40) u104 104),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R (R Z3316 u96 96) u120 120),(R (R Z6975 u40 40) u104 104),(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩,⟨⟨(R u79 Z658 79),Z4616,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1787,(R Z5579 u26 26),Z1787,Z1787⟩,⟨(R u113 Z2732 113),Z6320,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3613,(R Z7194 u82 82),Z3613,Z3613⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4981,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R Z1974 u104 104) u110 110),(R Z5715 u96 96),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R (R Z2991 u26 26) u42 42),(R Z6586 u110 110),(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩,⟨Z3813,(R (R Z7377 u40 40) u104 104),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),Z4174,(R Z7728 u110 110),(R (R Z166 u8 8) u20 20)⟩,⟨Z1341,(R Z5144 u96 96),Z1341,Z1341⟩,⟨Z2319,(R Z5867 u120 120),Z2319,Z2319⟩,⟨Z3210,(R Z6819 u68 68),Z3210,Z3210⟩⟩,⟨⟨(R u106 Z495 106),(R Z4470 u96 96),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1533,(R Z5508 u87 87),Z1533,Z1533⟩,⟨(R u49 Z2549 49),Z6136,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3380,(R (R (R Z7018 u40 40) u104 104) u110 110),Z3380,Z3380⟩⟩,⟨⟨Z697,(R Z4700 u120 120),Z697,Z697⟩,⟨Z1821,(R (R Z5605 u96 96) u120 120),Z1821,Z1821⟩,⟨Z2774,(R (R Z6424 u40 40) u104 104),Z2774,Z2774⟩,⟨Z3647,(R Z7237 u82 82),Z3647,Z3647⟩⟩,⟨⟨(R u88 (R u84 Z1001 84) 88),(R (R Z5009 u96 96) u120 120),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨Z2083,(R Z5742 u96 96),Z2083,Z2083⟩,⟨Z3018,(R (R Z6631 u40 40) u104 104),Z3018,Z3018⟩,⟨Z3861,Z7442,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3934,(R (R Z7581 u40 40) u104 104),(R u65 Z21 65)⟩,⟨(R u22 Z1094 22),Z5049,(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨(R u106 Z2172 106),Z5775,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R Z3095 u44 44),(R Z6698 u110 110),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R Z269 u8 8),(R Z4338 u87 87),(R (R Z7780 u40 40) u104 104),(R Z269 u8 8)⟩,⟨Z1401,Z5179,Z1401,Z1401⟩,⟨Z2401,(R Z5990 u68 68),Z2401,Z2401⟩,⟨(R u127 Z3249 127),(R (R Z6879 u68 68) u110 110),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4530 u96 96),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1631 u24 24),(R (R Z5534 u26 26) u96 96),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2632 113),(R Z6198 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3493,(R Z7114 u110 110),Z3493,Z3493⟩⟩,⟨⟨(R u79 Z742 79),(R Z4910 u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1906,(R Z5650 u120 120),Z1906,Z1906⟩,⟨(R Z2880 u40 40),Z6496,(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3716,(R (R (R (R Z7274 u40 40) u82 82) u104 104) u110 110),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4100,(R (R Z7645 u40 40) u104 104),(R u1 Z38 1)⟩,⟨Z1262,(R (R Z5104 u26 26) u96 96),Z1262,Z1262⟩,⟨(R u108 Z2225 108),(R Z5804 u120 120),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3119,(R Z6739 u68 68),Z3119,Z3119⟩⟩,⟨⟨(R u79 (R u72 Z331 72) 79),(R Z4382 u26 26),(R (R Z7822 u40 40) u104 104),(R u79 (R u72 Z331 72) 79)⟩,⟨Z1470,(R (R Z5426 u26 26) u87 87),Z1470,Z1470⟩,⟨(R u49 Z2509 49),(R Z6034 u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3266 63),Z6920,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u108 Z610 108),Z4568,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u106 Z1749 106),(R Z5555 u26 26),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u84 Z2682 84),Z6264,(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3555,Z7170,Z3555,Z3555⟩⟩,⟨⟨(R u15 Z761 15),(R Z4965 u87 87),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1942,Z5675,Z1942,Z1942⟩,⟨(R u113 Z2952 113),Z6558,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3763,(R (R Z7300 u40 40) u104 104),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4140,Z7695,(R u1 Z104 1)⟩,⟨Z1321,Z5129,Z1321,Z1321⟩,⟨(R u108 (R u106 Z2281 106) 108),(R Z5835 u120 120),(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨(R u127 Z3164 127),(R (R Z6763 u68 68) u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4432,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1499,(R Z5469 u87 87),Z1499,Z1499⟩,⟨(R u113 Z2536 113),Z6090,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3320,Z6982,Z3320,Z3320⟩⟩,⟨⟨Z671,Z4636,Z671,Z671⟩,⟨Z1797,(R Z5583 u26 26),Z1797,Z1797⟩,⟨(R u113 Z2743 113),Z6326,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3617,(R Z7215 u82 82),Z3617,Z3617⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4987,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1998 u40 40),(R Z5720 u96 96),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2998,Z6600,Z2998,Z2998⟩,⟨Z3828,Z7412,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4182,Z7732,(R u1 Z201 1)⟩,⟨Z1366,Z5148,Z1366,Z1366⟩,⟨(R Z2344 u110 110),Z5871,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3218,(R (R Z6835 u68 68) u110 110),Z3218,Z3218⟩⟩,⟨⟨(R u106 Z501 106),Z4478,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨(R (R Z1548 u86 86) u96 96),(R Z5516 u26 26),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u113 Z2569 113),(R (R Z6143 u40 40) u104 104),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3420,Z7024,Z3420,Z3420⟩⟩,⟨⟨Z708,(R Z4710 u120 120),Z708,Z708⟩,⟨(R (R Z1839 u40 40) u44 44),Z5611,(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R (R Z2801 u86 86) u120 120),Z6442,(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩,⟨Z3661,(R Z7245 u82 82),Z3661,Z3661⟩⟩,⟨⟨Z1023,Z5015,Z1023,Z1023⟩,⟨(R Z2105 u42 42),(R Z5746 u96 96),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u63 Z3037 63),(R (R (R Z6640 u40 40) u104 104) u110 110),(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨Z3866,(R Z7449 u110 110),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4062 u87 87),(R (R (R Z7614 u40 40) u104 104) u110 110),(R u65 Z25 65)⟩,⟨(R (R u22 Z1100 22) u24 24),Z5053,(R (R u22 Z1100 22) u24 24),(R (R u22 Z1100 22) u24 24)⟩,⟨(R u106 Z2182 106),Z5781,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u108 Z3100 108),Z6712,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u72 Z284 72),(R Z4352 u87 87),(R (R Z7797 u40 40) u104 104),(R u72 Z284 72)⟩,⟨(R (R Z1420 u20 20) u26 26),(R Z5184 u120 120),(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5998 u68 68),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3253 127),(R (R Z6894 u40 40) u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z567,(R Z4538 u96 96),Z567,Z567⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5539 u26 26) u96 96) u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2636 113),(R (R (R Z6206 u40 40) u82 82) u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3500,(R (R Z7138 u40 40) u104 104),Z3500,Z3500⟩⟩,⟨⟨(R u79 Z746 79),Z4917,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1919,(R Z5655 u96 96),Z1919,Z1919⟩,⟨(R (R Z2884 u24 24) u40 40),Z6512,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3724,(R (R Z7279 u82 82) u110 110),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4108,(R (R Z7653 u40 40) u104 104),(R u1 Z42 1)⟩,⟨Z1273,(R Z5110 u26 26),Z1273,Z1273⟩,⟨(R u108 (R u106 Z2269 106) 108),Z5810,(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨(R u63 Z3128 63),(R Z6745 u68 68),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u88 (R u72 Z382 72) 88),(R Z4404 u26 26),(R (R Z7830 u40 40) u104 104),(R u88 (R u72 Z382 72) 88)⟩,⟨Z1480,(R (R Z5432 u87 87) u96 96),Z1480,Z1480⟩,⟨(R u49 Z2524 49),Z6052,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3270 63),Z6934,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4576,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u106 Z1756 106),(R (R Z5563 u26 26) u120 120),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u84 Z2693 84),Z6272,(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3575,(R Z7178 u82 82),Z3575,Z3575⟩⟩,⟨⟨(R u15 Z768 15),(R Z4969 u26 26),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1948 u40 40),Z5703,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u113 Z2958 113),Z6568,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3769,(R (R Z7336 u40 40) u104 104),Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4148 u96 96),(R (R Z7705 u40 40) u104 104),(R u65 Z129 65)⟩,⟨Z1330,(R Z5135 u120 120),Z1330,Z1330⟩,⟨(R u108 Z2287 108),Z5856,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3194,(R Z6785 u68 68),Z3194,Z3194⟩⟩,⟨⟨Z459,Z4450,Z459,Z459⟩,⟨(R u22 Z1508 22),(R Z5475 u87 87),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨Z2541,(R Z6104 u82 82),Z2541,Z2541⟩,⟨Z3351,Z6990,Z3351,Z3351⟩⟩,⟨⟨Z689,Z4676,Z689,Z689⟩,⟨Z1809,(R Z5587 u96 96),Z1809,Z1809⟩,⟨Z2753,Z6342,Z2753,Z2753⟩,⟨Z3632,(R Z7224 u82 82),Z3632,Z3632⟩⟩,⟨⟨Z935,Z4993,Z935,Z935⟩,⟨Z2016,(R Z5724 u96 96),Z2016,Z2016⟩,⟨Z3004,Z6606,Z3004,Z3004⟩,⟨Z3832,(R (R Z7427 u40 40) u104 104),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z4314 u26 26) u87 87),(R (R Z7748 u40 40) u104 104),(R u65 Z225 65)⟩,⟨Z1377,Z5155,Z1377,Z1377⟩,⟨Z2351,Z5918,Z2351,Z2351⟩,⟨(R Z3226 u110 110),(R Z6846 u68 68),(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨(R u106 Z505 106),Z4496,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R (R Z1552 u86 86) u96 96),(R (R Z5521 u26 26) u96 96),(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨(R u113 Z2575 113),(R Z6156 u110 110),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3452,Z7035,Z3452,Z3452⟩⟩,⟨⟨Z718,Z4718,Z718,Z718⟩,⟨(R (R Z1867 u68 68) u104 104),Z5619,(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨(R (R Z2805 u86 86) u120 120),Z6454,(R (R Z2805 u86 86) u120 120),(R (R Z2805 u86 86) u120 120)⟩,⟨Z3672,(R (R (R Z7250 u40 40) u82 82) u104 104),Z3672,Z3672⟩⟩,⟨⟨(R (R Z1070 u86 86) u87 87),Z5019,(R (R Z1070 u86 86) u87 87),(R (R Z1070 u86 86) u87 87)⟩,⟨(R u106 Z2112 106),(R (R Z5750 u96 96) u120 120),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u127 Z3051 127),(R (R Z6646 u40 40) u104 104),(R u127 Z3051 127),(R u127 Z3051 127)⟩,⟨Z3875,(R Z7457 u110 110),Z3875,Z3875⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31403 ok31403)
