import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1
import Mathlib
namespace Q7.Orbit012556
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
def fstPort (b : Bool) : Nat := if b then 0 else 26
def sndPort (b : Bool) : Nat := if b then 36 else 56
def common (b : Bool) : List Nat := if b then [4,32] else [24,58]
def exclL (b : Bool) : List Nat := if b then [1,2,8,16] else [10,18,27,30]
def exclR (b : Bool) : List Nat := if b then [37,38,44,52] else [40,48,57,60]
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
    (degree : ∀ p ∈ [0,26,36,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012556
namespace Q7.Orbit012556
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

end Q7.Orbit012556
namespace Cert012556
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
end Cert012556
namespace Cert012556
open Q7.Orbit012556
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,26,36,56]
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
  if b then [7,11,13,14,19,21,22,25,28,31,35,41,42,47,49,50,55,59,61,62]
  else [3,5,6,9,12,15,17,20,23,29,33,34,39,43,45,46,51,53,54,63]
def which (s t x : Nat) := if x = 4 ∨ x = 24 then s else t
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
end Cert012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 26 36 56 = [0,1,2,5,5,6] := by decide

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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,26,36,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012556
open Q7.Orbit012556 Cert012556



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
private def s35157 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473791) (lf 57349) (lf 57349)) (node (lf 105014166282383) (lf 1112470480947937288) (lf 105014166282383) (lf 105014166282383)) (node (lf 11953868501719538221060) (lf 792718205939564552) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 13503584177088541540430) (lf 936852087324147744) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 92919001325703) (lf 107212853477404) (lf 92919001325703) (lf 92919001325703)) (node (lf 15503581351) (lf 96766553120782) (lf 15503581351) (lf 15503581351)) (node (lf 14832771277) (lf 720660612170121242) (lf 14832771277) (lf 14832771277)) (node (lf 974951) (lf 8117504250012521594950) (lf 974951) (lf 974951))) (node (node (lf 1204243) (lf 109964249792584) (lf 1204243) (lf 1204243)) (node (lf 434227) (lf 135801498501152) (lf 434227) (lf 434227)) (node (lf 16443416725) (lf 792721504877150222) (lf 16443416725) (lf 16443416725)) (lf 3178761)) (node (node (lf 10268893321) (lf 9664659552) (lf 10268893321) (lf 10268893321)) (node (lf 9224227824150620029082) (lf 135802975125574) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1144034166482518174) (lf 891816090245054484) (lf 1144034166482518174) (lf 1144034166482518174)) (lf 3342663))) (node (node (node (lf 1335431) (lf 107214867136570) (lf 1335431) (lf 1335431)) (node (lf 53330676293657) (lf 936847137911209992) (lf 53330676293657) (lf 53330676293657)) (node (lf 8486466157489772093634) (lf 103365099978760) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 202317723713616) (lf 120958091559004) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 1269899) (lf 1134993976845107230) (lf 1269899) (lf 1269899)) (node (lf 97318121808009) (lf 90169886564372) (lf 97318121808009) (lf 97318121808009)) (node (lf 14027448463) (lf 1071944681640542240) (lf 14027448463) (lf 14027448463)) (lf 16980598971)) (node (node (lf 83417800140907063963435012) (lf 117660831383638) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 134702859460757) (lf 1112503467907874848) (lf 134702859460757) (lf 134702859460757)) (node (lf 14430052505) (lf 891809492772634638) (lf 14430052505) (lf 14430052505)) (lf 3326229)) (node (node (lf 10404369013426501156891) (lf 8412499009715336232988) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 4362592303) (lf 936857586157355078) (lf 4362592303) (lf 4362592303)) (node (lf 7852564549) (lf 846764701210902554) (lf 7852564549) (lf 7852564549)) (lf 3408215))) (node (node (node (lf 10000375941) (lf 13087408248) (lf 10000375941) (lf 10000375941)) (node (lf 864779649745649816) (lf 12013830284) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 1646791) (lf 1071960074534895624) (lf 1646791) (lf 1646791)) (node (lf 811091) (lf 1071977668599988316) (lf 811091) (lf 811091))) (node (node (lf 96217938911367) (lf 107214061436974) (lf 96217938911367) (lf 96217938911367)) (node (lf 4228243471) (lf 1071955127537877012) (lf 4228243471) (lf 4228243471)) (node (lf 1080978823360118984) (lf 114361826902096) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 1139548161054572732)) (node (node (lf 7822230218758660702340) (lf 131950724448368) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1564851) (lf 108863664980038) (lf 1564851) (lf 1564851)) (node (lf 16846135515) (lf 8117504219226196017166) (lf 16846135515) (lf 16846135515)) (lf 3277089)) (node (node (lf 121506840682651) (lf 9297942731852075089960) (lf 121506840682651) (lf 121506840682651)) (node (lf 17114325151) (lf 720652915320291336) (lf 17114325151) (lf 17114325151)) (node (lf 16040911015) (lf 936845489851727898) (lf 16040911015) (lf 16040911015)) (lf 3408231))) (node (node (node (lf 13355786375) (lf 1134990678310223896) (lf 13355786375) (lf 13355786375)) (node (lf 8412526037914533249156) (lf 135802974732358) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1695949) (lf 103363623616526) (lf 1695949) (lf 1695949)) (node (lf 8121131109) (lf 891820490975920196) (lf 8121131109) (lf 8121131109))) (node (node (lf 88520417976457) (lf 900827140340645946) (lf 88520417976457) (lf 88520417976457)) (node (lf 1071961176664227982) (lf 891797393312735258) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 46734814781461) (lf 792714907807285262) (lf 46734814781461) (lf 46734814781461)) (lf 17114734785)) (node (node (lf 1253401) (lf 954848892573876252) (lf 1253401) (lf 1253401)) (node (lf 8120705081) (lf 107763951657028) (lf 8120705081) (lf 8120705081)) (node (lf 12839366271999406669852) (lf 7674566191972782178324) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 3350935)) (node (node (lf 121508719730829) (lf 9298113886230101524552) (lf 121508719730829) (lf 121508719730829)) (node (lf 12953559201) (lf 7305550239107557474312) (lf 12953559201) (lf 12953559201)) (node (lf 126459139653800) (lf 8781641055673546145818) (lf 126459139653800) (lf 126459139653800)) (lf 3252619)))) (node (node (node (node (lf 286727) (lf 107212585435160) (lf 286727) (lf 286727)) (node (lf 10671579287) (lf 1112477078017802248) (lf 10671579287) (lf 10671579287)) (node (lf 125908377247941) (lf 7674539163777948139528) (lf 125908377247941) (lf 125908377247941)) (node (lf 132507192058031) (lf 7674728328156437577760) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 92919001325701) (lf 85771236081692) (lf 92919001325701) (lf 92919001325701)) (node (lf 162731479343142) (lf 135802303660046) (lf 162731479343142) (lf 162731479343142)) (node (lf 14832738445) (lf 882790198755754010) (lf 14832738445) (lf 14832738445)) (lf 2023639)) (node (node (lf 10403094675) (lf 109964249989192) (lf 10403094675) (lf 10403094675)) (node (lf 1482931) (lf 135802303807520) (lf 1482931) (lf 1482931)) (node (lf 9003002017000365523092) (lf 7674566188674247294990) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3326217)) (node (node (lf 10268876937) (lf 783709904489005080) (lf 10268876937) (lf 10268876937)) (node (lf 139101174472891) (lf 135803646214224) (lf 139101174472891) (lf 139101174472891)) (node (lf 193520556802080) (lf 7305793440084505690132) (lf 193520556802080) (lf 193520556802080)) (lf 3260747))) (node (node (node (lf 1335443) (lf 109964250185800) (lf 1335443) (lf 1335443)) (node (lf 10625756967207516209176) (lf 1071955126732570632) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 8486466157489704943750) (lf 990882087102545928) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175194321) (lf 114361827098704) (lf 16175194321) (lf 16175194321))) (node (node (lf 918813498284261508) (lf 878304193193394216) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11342749833) (lf 96766956331028) (lf 11342749833) (lf 11342749833)) (node (lf 1958095) (lf 108862658150470) (lf 1958095) (lf 1958095)) (lf 16846250171)) (node (node (lf 83418980840616371656237060) (lf 138547794247776) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 9002857885867424759956) (lf 1071944680231256096) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14363033752) (lf 882808890587643918) (lf 14363033752) (lf 14363033752)) (lf 3490073)) (node (node (lf 8043492070650799079562) (lf 7822320292945868685340) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4228243487) (lf 990900777659367494) (lf 4228243487) (lf 4228243487)) (node (lf 16443547845) (lf 8117288053041151606810) (lf 16443547845) (lf 16443547845)) (lf 3539287))) (node (node (node (lf 13221666949) (lf 139651064135806) (lf 13221666949) (lf 13221666949)) (node (lf 1335331) (lf 12013928588) (lf 1335331) (lf 1335331)) (node (lf 14027399365) (lf 8781532959386884407304) (lf 14027399365) (lf 14027399365)) (node (lf 2007267) (lf 120958896963676) (lf 2007267) (lf 2007267))) (node (node (lf 7600842271574581174410) (lf 107214061633582) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 97318524477583) (lf 720660610760835098) (lf 97318524477583) (lf 97318524477583)) (node (lf 1080978823360086160) (lf 936856484028481604) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 14093884496544902529086)) (node (node (lf 2080579607) (lf 138551552344184) (lf 2080579607) (lf 2080579607)) (node (lf 1564823) (lf 120958292885596) (lf 1564823) (lf 1564823)) (node (lf 1794203) (lf 738675011216424980) (lf 1794203) (lf 1794203)) (lf 3457321)) (node (node (lf 103914386186381) (lf 9298113868637915480104) (lf 103914386186381) (lf 103914386186381)) (node (lf 175926223028256) (lf 882782501905924104) (lf 175926223028256) (lf 175926223028256)) (node (lf 15504023753) (lf 891816090647707674) (lf 15504023753) (lf 15504023753)) (lf 3195245))) (node (node (node (lf 13355901063) (lf 756690508633669660) (lf 13355901063) (lf 13355901063)) (node (lf 2751782947) (lf 135803645821008) (lf 2751782947) (lf 2751782947)) (node (lf 1679499) (lf 990869992743075854) (lf 1679499) (lf 1679499)) (node (lf 8389566517) (lf 936857586761334854) (lf 8389566517) (lf 8389566517))) (node (node (lf 114909770817677) (lf 107214866939962) (lf 114909770817677) (lf 114909770817677)) (node (lf 132504104607919) (lf 936847139119169562) (lf 132504104607919) (lf 132504104607919)) (node (lf 12544308438262509879364) (lf 7674512145478718750734) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 17047716032)) (node (node (lf 18143619751945) (lf 837756401773658142) (lf 18143619751945) (lf 18143619751945)) (node (lf 12953526453) (lf 114361223217232) (lf 12953526453) (lf 12953526453)) (node (lf 139103053717661) (lf 882795696850763796) (lf 139103053717661) (lf 139103053717661)) (lf 3506497)) (node (node (lf 8117414155484147122316) (lf 9298185950421209350228) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953460897) (lf 5682263782215928414216) (lf 12953460897) (lf 12953460897)) (node (lf 16846282987) (lf 891802896910827552) (lf 16846282987) (lf 16846282987)) (lf 3449251)))) (node (node (node (node (lf 9518817198302440767492) (lf 86871083409438) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 10671546511) (lf 103363220234248) (lf 10671546511) (lf 10671546511)) (node (lf 8412670170696942895236) (lf 792721504474497032) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 140203773452463) (lf 8117459193125526880288) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 6198790635083801870468) (lf 878297595452440606) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 162731479343112) (lf 1112503466699915278) (lf 162731479343112) (lf 162731479343112)) (node (lf 7449747535) (lf 1071941383105658906) (lf 7449747535) (lf 7449747535)) (lf 2056315)) (node (node (lf 7748434236364146507923) (lf 1026937276360065108) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1482805) (lf 1112496870838009888) (lf 1482805) (lf 1482805)) (node (lf 14430134471) (lf 103365100027918) (lf 14430134471) (lf 14430134471)) (lf 3260687)) (node (node (lf 12416458905) (lf 8855148809891132719132) (lf 12416458905) (lf 12416458905)) (node (lf 139101174472861) (lf 130854501638254) (lf 139101174472861) (lf 139101174472861)) (node (lf 6913024035) (lf 7674737328758622568468) (lf 6913024035) (lf 6913024035)) (lf 3211601))) (node (node (node (lf 1089541) (lf 9664815200) (lf 1089541) (lf 1089541)) (node (lf 106113677910169) (lf 98416223944724) (lf 106113677910169) (lf 106113677910169)) (node (lf 44535120453641) (lf 891809492369981448) (lf 44535120453641) (lf 44535120453641)) (node (lf 1974449) (lf 936856485639094340) (lf 1974449) (lf 1974449))) (node (node (lf 1215997190170861574) (lf 1080971124227833896) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 12416524425) (lf 882803943187972116) (lf 12416524425) (lf 12416524425)) (node (lf 62128917192777) (lf 12617908364) (lf 62128917192777) (lf 62128917192777)) (lf 1711436586065756252)) (node (node (lf 99516339658901) (lf 1080989267981631588) (lf 99516339658901) (lf 99516339658901)) (node (lf 466967) (lf 11812503671) (lf 466967) (lf 466967)) (node (lf 1794139) (lf 1071960074937548814) (lf 1794139) (lf 1794139)) (lf 3244315)) (node (node (lf 1286173) (lf 963856090218020892) (lf 1286173) (lf 1286173)) (node (lf 12953575599) (lf 1112510068198965328) (lf 12953575599) (lf 12953575599)) (node (lf 1892455) (lf 882795697253416986) (lf 1892455) (lf 1892455)) (lf 3277149))) (node (node (node (lf 1006706695) (lf 878304192119652376) (lf 1006706695) (lf 1006706695)) (node (lf 1017911383462019235) (lf 12617932940) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1712329) (lf 8117504215927661133832) (lf 1712329) (lf 1712329)) (node (lf 2023651) (lf 990899681972944964) (lf 2023651) (lf 2023651))) (node (node (lf 97316511015053) (lf 900827139937992756) (lf 97316511015053) (lf 97316511015053)) (node (lf 131403519221903) (lf 96767358427162) (lf 131403519221903) (lf 131403519221903)) (node (lf 6107619411) (lf 990900779068653638) (lf 6107619411) (lf 6107619411)) (lf 2089211)) (node (node (lf 10268893331) (lf 783709907710230552) (lf 10268893331) (lf 10268893331)) (node (lf 2023575) (lf 130852890533998) (lf 2023575) (lf 2023575)) (node (lf 68725987057755) (lf 7305604288900155785236) (lf 68725987057755) (lf 68725987057755)) (lf 3309867)) (node (node (lf 103914654638229) (lf 9298059828740921819182) (lf 103914654638229) (lf 103914654638229)) (node (lf 12953575613) (lf 1071933686255829000) (lf 12953575613) (lf 12953575613)) (node (lf 15503794345) (lf 7674728324857902694426) (lf 15503794345) (lf 15503794345)) (lf 3309935))) (node (node (node (lf 40134926082057) (lf 878300893853155356) (lf 40134926082057) (lf 40134926082057)) (node (lf 6912598055) (lf 135805659086958) (lf 6912598055) (lf 6912598055)) (node (lf 1695883) (lf 90169886736404) (lf 1695883) (lf 1695883)) (node (lf 16980549861) (lf 1071971073140834384) (lf 16980549861) (lf 16980549861))) (node (node (lf 114910844559497) (lf 107215269396544) (lf 114910844559497) (lf 114910844559497)) (node (lf 132504104607889) (lf 1112519960179884058) (lf 132504104607889) (lf 132504104607889)) (node (lf 14295916693) (lf 738675010813771790) (lf 14295916693) (lf 14295916693)) (lf 3162371)) (node (node (lf 10330320810210796666888) (lf 1080959577745129518) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 12953526425) (lf 120958091190364) (lf 12953526425) (lf 12953526425)) (node (lf 1135028616763637916) (lf 1071946881200668692) (lf 1135028616763637916) (lf 1135028616763637916)) (lf 3195205)) (node (node (lf 34636831121423) (lf 1135032458745413732) (lf 34636831121423) (lf 34636831121423)) (node (lf 581699) (lf 846758102933078024) (lf 581699) (lf 581699)) (node (lf 1024113) (lf 103365905481760) (lf 1024113) (lf 1024113)) (lf 3187075)))) (node (node (node (node (lf 1335429) (lf 95667176431662) (lf 1335429) (lf 1335429)) (node (lf 35736342749209) (lf 882803942382665736) (lf 35736342749209) (lf 35736342749209)) (node (lf 98531217821735768226848834) (lf 7674566185375712411656) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 9372026984762097385646) (lf 8781641058972081029152) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 7379454317793767399558) (lf 107212987695134) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 97318121824393) (lf 1112473780288176148) (lf 97318121824393) (lf 97318121824393)) (node (lf 7449731087) (lf 882793497290637344) (lf 7449731087) (lf 7449731087)) (lf 8523833403)) (node (node (lf 29139004497941) (lf 1135023667417153620) (lf 29139004497941) (lf 29139004497941)) (node (lf 103916265447573) (lf 1112497970349654048) (lf 103916265447573) (lf 103916265447573)) (node (lf 14430036119) (lf 990882087505199118) (lf 14430036119) (lf 14430036119)) (lf 3178773)) (node (node (lf 50031738724379) (lf 8412471988117571960860) (lf 50031738724379) (lf 50031738724379)) (node (lf 1135011022429913244) (lf 1112503470323793988) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 15504007331) (lf 8781587009179482718228) (lf 15504007331) (lf 15504007331)) (lf 3342673))) (node (node (node (lf 9463472261) (lf 126456924602470) (lf 9463472261) (lf 9463472261)) (node (lf 106113677893777) (lf 98417029251104) (lf 106113677893777) (lf 106113677893777)) (node (lf 13490512069) (lf 882808890184990728) (lf 13490512069) (lf 13490512069)) (node (lf 958563) (lf 990900780679266374) (lf 958563) (lf 958563))) (node (node (lf 9961593105864873598982) (lf 878300895061114926) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 3959808035) (lf 1112497969544347668) (lf 3959808035) (lf 3959808035)) (node (lf 1513271053890756686) (lf 120958091362396) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 16980549853)) (node (node (lf 117110136348821) (lf 1080990367493259366) (lf 117110136348821) (lf 117110136348821)) (node (lf 1564857) (lf 12617810039) (lf 1564857) (lf 1564857)) (node (lf 6107586587) (lf 8781532962685419290638) (lf 6107586587) (lf 6107586587)) (lf 3440927)) (node (node (lf 51129505521685) (lf 1035913684256079900) (lf 51129505521685) (lf 51129505521685)) (node (lf 12819325087) (lf 1112519964609069148) (lf 12819325087) (lf 12819325087)) (node (lf 13208400238163494748198) (lf 1071946881603321882) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3490145))) (node (node (node (lf 4764917767) (lf 107212585041944) (lf 4764917767) (lf 4764917767)) (node (lf 125906229436549) (lf 135802840514628) (lf 125906229436549) (lf 125906229436549)) (node (lf 647235) (lf 693632417336082446) (lf 647235) (lf 647235)) (node (lf 1728691) (lf 1071965574777389126) (lf 1728691) (lf 1728691))) (node (node (lf 114908697059465) (lf 1080971125033140276) (lf 114908697059465) (lf 114908697059465)) (node (lf 1071961176731410598) (lf 103364428193818) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14430134419) (lf 1071977666989375580) (lf 14430134419) (lf 14430134419)) (lf 17114816751)) (node (node (lf 14429642899) (lf 83572548173848) (lf 14429642899) (lf 14429642899)) (node (lf 3825639449) (lf 12617908343) (lf 3825639449) (lf 3825639449)) (node (lf 68725987057749) (lf 792721505279803412) (lf 68725987057749) (lf 68725987057749)) (lf 3359031)) (node (node (lf 121508719763613) (lf 9298185929530488422446) (lf 121508719763613) (lf 121508719763613)) (node (lf 106115557171377) (lf 738668413341253640) (lf 106115557171377) (lf 106115557171377)) (node (lf 16174882985) (lf 8117459189826991996954) (lf 16174882985) (lf 16174882985)) (lf 3359091))) (node (node (node (lf 9740205152083657170950) (lf 900827138327379996) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 15503532199) (lf 1112473779885522958) (lf 15503532199) (lf 15503532199)) (node (lf 1794187) (lf 891794099475628052) (lf 1794187) (lf 1794187)) (node (lf 16443547829) (lf 8781541999571487998020) (lf 16443547829) (lf 16443547829))) (node (node (lf 7674638247921714299016) (lf 1135012668542779456) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 1080969475564880016) (lf 135800693194784) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 16443482325) (lf 7305604285601620901902) (lf 16443482325) (lf 16443482325)) (lf 3326211)) (node (node (lf 88520954929301) (lf 116557897007188) (lf 88520954929301) (lf 88520954929301)) (node (lf 105016045559963) (lf 135805659381870) (lf 105016045559963) (lf 105016045559963)) (node (lf 119861130412190) (lf 936845489449074708) (lf 119861130412190) (lf 119861130412190)) (lf 3342661)) (node (node (lf 105014166282395) (lf 76974941724680) (lf 105014166282395) (lf 105014166282395)) (node (lf 1859779) (lf 8117233999950018412552) (lf 1859779) (lf 1859779)) (node (lf 69826572574823) (lf 990888685782925344) (lf 69826572574823) (lf 69826572574823)) (lf 3359103))))) (node (node (node (node (node (lf 155653) (lf 3506559) (lf 155653) (lf 155653)) (node (lf 10805829775) (lf 806229004821676040) (lf 10805829775) (lf 10805829775)) (node (lf 11953940559313576148996) (lf 846761401468010504) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 13503521126143398363182) (lf 990895282852692000) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 110511187370119) (lf 1026927927893983260) (lf 110511187370119) (lf 110511187370119)) (node (lf 15503515783) (lf 98418103009294) (lf 15503515783) (lf 15503515783)) (node (lf 14027432077) (lf 90170289389594) (lf 14027432077) (lf 14027432077)) (node (lf 974935) (lf 8781587036667273412678) (lf 974935) (lf 974935))) (node (node (lf 1812111379) (lf 1026930679290298440) (lf 1812111379) (lf 1812111379)) (node (lf 483379) (lf 103364830847008) (lf 483379) (lf 483379)) (node (lf 134705007206597) (lf 846764700405596174) (lf 134705007206597) (lf 134705007206597)) (lf 3211529)) (node (node (lf 101715631349909) (lf 138548129792096) (lf 101715631349909) (lf 101715631349909)) (node (lf 1126004372998078618) (lf 114361826410547) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 53332555735073) (lf 936852086518841364) (lf 53332555735073) (lf 53332555735073)) (lf 3162443))) (node (node (node (lf 1597575) (lf 105562781081664) (lf 1597575) (lf 1597575)) (node (lf 10625612834976808796184) (lf 1112503466297262088) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 7896134315035445444742) (lf 882795696045457416) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1974511) (lf 130853696209006) (lf 1974511) (lf 1974511))) (node (node (lf 112710479093893) (lf 1135014319085289502) (lf 112710479093893) (lf 112710479093893)) (node (lf 11879653541) (lf 135800693096468) (lf 11879653541) (lf 11879653541)) (node (lf 1695943) (lf 11812503692) (lf 1695943) (lf 1695943)) (lf 17114816747)) (node (node (lf 83418980732527781374738436) (lf 125357412614240) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 134702322458773) (lf 990890335050367008) (lf 134702322458773) (lf 134702322458773)) (node (lf 14295834777) (lf 936845489046421518) (lf 14295834777) (lf 14295834777)) (lf 3375385)) (node (node (lf 10404369013426366930962) (lf 783712105122873372) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 4362592287) (lf 1112503470458011718) (lf 4362592287) (lf 4362592287)) (node (lf 1603345245797105732) (lf 7231844337501482516506) (lf 1603345245797105732) (lf 1603345245797105732)) (lf 3424599))) (node (node (node (lf 11074117765) (lf 138548129915004) (lf 11074117765) (lf 11074117765)) (node (lf 864779649745649808) (lf 11007000695) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 13490512009) (lf 7305793433487435923464) (lf 13490512009) (lf 13490512009)) (node (lf 111830139851395718072385586) (lf 107764757430340) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 6420178585566483398790) (lf 1026927929101942830) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 7449468943) (lf 1112519959777230868) (lf 7449468943) (lf 7449468943)) (node (lf 941365585509941392) (lf 120958896668764) (lf 941365585509941392) (lf 941365585509941392)) (lf 2089087)) (node (node (lf 7822230220957683957892) (lf 131954482544752) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1466535) (lf 114361223118928) (lf 1466535) (lf 1466535)) (node (lf 14832853147) (lf 8781587005880947834894) (lf 14832853147) (lf 14832853147)) (lf 3326241)) (node (node (lf 86322065875085) (lf 8412553059507934543912) (lf 86322065875085) (lf 86322065875085)) (node (lf 1581121) (lf 90169349832712) (lf 1581121) (lf 1581121)) (node (lf 15503777959) (lf 990888685380272154) (lf 15503777959) (lf 15503777959)) (lf 3424615))) (node (node (node (lf 10134610055) (lf 1135014318682636312) (lf 10134610055) (lf 10134610055)) (node (lf 1026919682161262724) (lf 114358605185075) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1679555) (lf 882783601685987342) (lf 1679555) (lf 1679555)) (node (lf 8121131093) (lf 936856487249707076) (lf 8121131093) (lf 8121131093))) (node (node (lf 97316510998665) (lf 954870335869190202) (lf 97316510998665) (lf 97316510998665)) (node (lf 106114751783081) (lf 891811142845382682) (lf 106114751783081) (lf 106114751783081)) (node (lf 64327672045637) (lf 846758103335731214) (lf 64327672045637) (lf 64327672045637)) (lf 16980517057)) (node (node (lf 18143619768341) (lf 85771571429404) (lf 18143619768341) (lf 18143619768341)) (node (lf 3825541145) (lf 135802840809540) (lf 3825541145) (lf 3825541145)) (node (lf 12839492374438441861148) (lf 8781370836397368541204) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 3375425)) (node (node (lf 6936696433977169445004) (lf 1135017065582428232) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 106115288670369) (lf 7674485120582419595272) (lf 106115288670369) (lf 106115288670369)) (node (lf 131956832010408) (lf 96768030408736) (lf 131956832010408) (lf 131956832010408)) (lf 3375481)))) (node (node (node (node (lf 548871) (lf 85771571781660) (lf 548871) (lf 548871)) (node (lf 105014032031887) (lf 135800692998152) (lf 105014032031887) (lf 105014032031887)) (node (lf 8412670172896167502018) (lf 8117261021547782684680) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 140203907735727) (lf 8117450185926272122912) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 92919001391241) (lf 107212853674012) (lf 92919001391241) (lf 92919001391241)) (node (lf 162730472685576) (lf 882803942785318926) (lf 162730472685576) (lf 162730472685576)) (node (lf 990906280989720716) (lf 891797398010511386) (lf 990906280989720716) (lf 990906280989720716)) (lf 206716307161204)) (node (node (lf 14161191059) (lf 1135017070347386952) (lf 14161191059) (lf 14161191059)) (node (lf 1532083) (lf 882793492458659872) (lf 1532083) (lf 1532083)) (node (lf 1761367) (lf 8117288046444081840142) (lf 1761367) (lf 1761367)) (lf 3162383)) (node (node (lf 12416393365) (lf 837753100017549336) (lf 12416393365) (lf 12416393365)) (node (lf 139100906021021) (lf 120958896275507) (lf 139100906021021) (lf 139100906021021)) (node (lf 193520556703776) (lf 7674728321559367811092) (lf 193520556703776) (lf 193520556703776)) (lf 3293515))) (node (node (node (lf 1597587) (lf 116557897359444) (lf 1597587) (lf 1597587)) (node (lf 88521357631633) (lf 1112519958971924488) (lf 88521357631633) (lf 88521357631633)) (node (lf 1646665) (lf 1071946880395362312) (lf 1646665) (lf 1646665)) (node (lf 16175194289) (lf 120958896865372) (lf 16175194289) (lf 16175194289))) (node (node (lf 918820095555379338) (lf 878307491728326696) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 101716705222793) (lf 135801498402836) (lf 101716705222793) (lf 101716705222793)) (node (lf 1695887) (lf 114360216289360) (lf 1695887) (lf 1695887)) (lf 16846119099)) (node (node (lf 86321931657363) (lf 138551552344160) (lf 86321931657363) (lf 86321931657363)) (node (lf 9002839869819446395028) (lf 1112519960582537248) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 117661972889752) (lf 891816089842401294) (lf 117661972889752) (lf 117661972889752)) (lf 3522841)) (node (node (lf 8043618172539944263818) (lf 900805693824106524) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 8523341871) (lf 1112510067527876678) (lf 8523341871) (lf 8523341871)) (node (lf 16443547813) (lf 8781370839695903424538) (lf 16443547813) (lf 16443547813)) (lf 3178845))) (node (node (node (lf 13221798021) (lf 878287699444989976) (lf 13221798021) (lf 13221798021)) (node (lf 11208532131) (lf 11812307063) (lf 11208532131) (lf 11208532131)) (node (lf 1646789) (lf 7674737322161552801800) (lf 1646789) (lf 1646789)) (node (lf 2007251) (lf 130854501613678) (lf 2007251) (lf 2007251))) (node (node (lf 7600842271574514024582) (lf 1135014320159031342) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 131403519221927) (lf 1112477079225761818) (lf 131403519221927) (lf 131403519221927)) (node (lf 1080978823225868432) (lf 990899679557025860) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 1720444884832141374)) (node (node (lf 5838675991) (lf 139651063988344) (lf 5838675991) (lf 5838675991)) (node (lf 2023615) (lf 120957285883996) (lf 2023615) (lf 2023615)) (node (lf 16846119067) (lf 792718206744870932) (lf 16846119067) (lf 16846119067)) (lf 3506473)) (node (node (lf 121506572230797) (lf 1134999473396383784) (lf 121506572230797) (lf 121506572230797)) (node (lf 1441187619047669792) (lf 891789701160681480) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 15504023721) (lf 936852086921494554) (lf 15504023721) (lf 15504023721)) (lf 3309933))) (node (node (node (lf 13356032135) (lf 878294296783290396) (lf 13356032135) (lf 13356032135)) (node (lf 3154452519) (lf 120958292688988) (lf 3154452519) (lf 3154452519)) (node (lf 1695939) (lf 1071934786035892238) (lf 1695939) (lf 1695939)) (node (lf 7852564565) (lf 990900782289879110) (lf 7852564565) (lf 7852564565))) (node (node (lf 114910844559501) (lf 1144021520219095098) (lf 114910844559501) (lf 114910844559501)) (node (lf 132503030849681) (lf 1112503467505221658) (lf 132503030849681) (lf 132503030849681)) (node (lf 12544308438262509879316) (lf 8117234003248553295886) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 139654890127552)) (node (node (lf 31338296188949) (lf 900806796556959774) (lf 31338296188949) (lf 31338296188949)) (node (lf 12416622761) (lf 135803646115920) (lf 12416622761) (lf 12416622761)) (node (lf 1135028616763703500) (lf 891802896105521172) (lf 1135028616763703500) (lf 1135028616763703500)) (lf 3522881)) (node (node (lf 1302559) (lf 1135023662652391508) (lf 1302559) (lf 1302559)) (node (lf 7121298999747529801888) (lf 5903624711100845686792) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 137454927306978) (lf 936838893184614432) (lf 137454927306978) (lf 137454927306978)) (lf 3473785)))) (node (node (node (node (lf 1106053) (lf 86871082819614) (lf 1106053) (lf 1106053)) (node (lf 12819095695) (lf 103366106611720) (lf 12819095695) (lf 12819095695)) (node (lf 8412670172895966150788) (lf 846764700002942984) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9372026984762366017742) (lf 8781541979780278698016) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 7379382255801213173892) (lf 878307491057238046) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 97318121824421) (lf 1112510063769780238) (lf 97318121824421) (lf 97318121824421)) (node (lf 5436465167) (lf 90170692042784) (lf 5436465167) (lf 5436465167)) (lf 8523849851)) (node (node (lf 1220629) (lf 1035944475614822484) (lf 1220629) (lf 1220629)) (node (lf 1387172460663054386) (lf 891800691847618592) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 14430134423) (lf 882795696448110606) (lf 14430134423) (lf 14430134423)) (lf 3293455)) (node (node (lf 12416393353) (lf 711654511084814364) (lf 12416393353) (lf 12416393353)) (node (lf 139100905971869) (lf 891820490371940420) (lf 139100905971869) (lf 139100905971869)) (node (lf 15504023779) (lf 8117459186528457113620) (lf 15504023779) (lf 15504023779)) (lf 3244369))) (node (node (node (lf 1409359877) (lf 9664462915) (lf 1409359877) (lf 1409359877)) (node (lf 106113677910161) (lf 98416626597914) (lf 106113677910161) (lf 106113677910161)) (node (lf 44535120437257) (lf 936845488643768328) (lf 44535120437257) (lf 44535120437257)) (node (lf 16174948529) (lf 990899681167638596) (lf 16174948529) (lf 16174948529))) (node (node (lf 1216014782356905990) (lf 107213658980392) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 6789194545579406164104) (lf 891794094777851924) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 12396716473473078771784) (lf 107763951829060) (lf 12396716473473078771784) (lf 12396716473473078771784)) (lf 16980599005)) (node (node (lf 117108525703317) (lf 125357412778084) (lf 117108525703317) (lf 117108525703317)) (node (lf 516135) (lf 16577331364) (lf 516135) (lf 516135)) (node (lf 6241869907) (lf 7305793436785970806798) (lf 6241869907) (lf 6241869907)) (lf 3277083)) (node (node (lf 18143888236565) (lf 85769960816668) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953575583) (lf 1071971072536854608) (lf 12953575583) (lf 12953575583)) (node (lf 61029808365639) (lf 891802896508174362) (lf 61029808365639) (lf 61029808365639)) (lf 3342685))) (node (node (node (lf 4764803079) (lf 878307490654584856) (lf 4764803079) (lf 4764803079)) (node (lf 99517145063587) (lf 12617613431) (lf 99517145063587) (lf 99517145063587)) (node (lf 14027399305) (lf 8781587002582412951560) (lf 14027399305) (lf 14027399305)) (node (lf 2056371) (lf 1071964475265761348) (lf 2056371) (lf 2056371))) (node (node (lf 114908697059469) (lf 954870335466537012) (lf 114908697059469) (lf 114908697059469)) (node (lf 131403384938639) (lf 98418103107610) (lf 131403384938639) (lf 131403384938639)) (node (lf 14430150867) (lf 1071965572361470022) (lf 14430150867) (lf 14430150867)) (lf 2089199)) (node (node (lf 10671562903) (lf 810731505474502680) (lf 10671562903) (lf 10671562903)) (node (lf 9076653869361316282518) (lf 135805659283566) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 68725718605909) (lf 7674539170375017906196) (lf 68725718605909) (lf 68725718605909)) (lf 3391797)) (node (node (lf 121506840682645) (lf 9298113871936450363438) (lf 121506840682645) (lf 121506840682645)) (node (lf 106115691323553) (lf 5460875831733246869512) (lf 106115691323553) (lf 106115691323553)) (node (lf 16175112393) (lf 8117450182627737239578) (lf 16175112393) (lf 16175112393)) (lf 3441009))) (node (node (node (lf 9740061028098481635332) (lf 878304192388087836) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 11342766243) (lf 666610813599121422) (lf 11342766243) (lf 11342766243)) (node (lf 1794243) (lf 96766956503060) (lf 1794243) (lf 1794243)) (node (lf 16980549845) (lf 1071977670210601052) (lf 16980549845) (lf 16980549845))) (node (node (lf 114910844690577) (lf 1026927930309902400) (lf 114910844690577) (lf 114910844690577)) (node (lf 864788446912512144) (lf 90170691313696) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 121510330785989) (lf 792718206342217742) (lf 121510330785989) (lf 121510330785989)) (lf 3195139)) (node (node (lf 10330428900450345598996) (lf 98965711159348) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 12416524441) (lf 135804451422300) (lf 12416524441) (lf 12416524441)) (node (lf 1135028616360984732) (lf 103365905383444) (lf 1135028616360984732) (lf 1135028616360984732)) (lf 3227973)) (node (node (lf 10551816850933027127318) (lf 12013928567) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 1614019) (lf 7231790284410349322248) (lf 1614019) (lf 1614019)) (node (lf 1024101) (lf 882802294725836832) (lf 1024101) (lf 1024101)) (lf 3219847)))) (node (node (node (node (lf 1597573) (lf 107214061830190) (lf 1597573) (lf 1597573)) (node (lf 53328528793625) (lf 1112496869227397128) (lf 53328528793625) (lf 53328528793625)) (node (lf 98530627489893313900199942) (lf 8117288043145546956808) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9372022478413690945710) (lf 107763952025668) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 7379454317793767399556) (lf 1026927928028200990) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 11879653543) (lf 806232304161914900) (lf 11879653543) (lf 11879653543)) (node (lf 14027448519) (lf 891800696545394720) (lf 14027448519) (lf 14027448519)) (lf 17114833147)) (node (node (lf 46731190542357) (lf 1144030866671910996) (lf 46731190542357) (lf 46731190542357)) (node (lf 101716973625493) (lf 936836688792412192) (lf 101716973625493) (lf 101716973625493)) (node (lf 14430036119) (lf 1071946880798015502) (lf 14430036119) (lf 14430036119)) (lf 3195157)) (node (node (lf 50031738740763) (lf 756690507358601244) (lf 50031738740763) (lf 50031738740763)) (node (lf 1135012671898681500) (lf 990899682174271556) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 8634112179769926238370) (lf 8781641052375011262484) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3391829))) (node (node (node (lf 10000343173) (lf 131951060148336) (lf 10000343173) (lf 10000343173)) (node (lf 106113677861009) (lf 87970326437920) (lf 106113677861009) (lf 106113677861009)) (node (lf 14027399367) (lf 891816089439748104) (lf 14027399367) (lf 14027399367)) (node (lf 958547) (lf 1071965573972082758) (lf 958547) (lf 958547))) (node (node (lf 87420906365063) (lf 878304193596047406) (lf 87420906365063) (lf 87420906365063)) (node (lf 163831125229602) (lf 936847138716516372) (lf 163831125229602) (lf 163831125229602)) (node (lf 1513271053890756680) (lf 130853696012398) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 16980549821)) (node (node (lf 6641530511650192507012) (lf 126456924405862) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1515687) (lf 16577429668) (lf 1515687) (lf 1515687)) (node (lf 8255135771) (lf 7674737325460087685134) (lf 8255135771) (lf 8255135771)) (lf 3490079)) (node (node (lf 88521223397525) (lf 1080949680529866780) (lf 88521223397525) (lf 88521223397525)) (node (lf 17114325179) (lf 639588122027474952) (lf 17114325179) (lf 17114325179)) (node (lf 16040911075) (lf 103365905432602) (lf 16040911075) (lf 16040911075)) (lf 3514795))) (node (node (node (lf 9597689991) (lf 1026927927625547800) (lf 9597689991) (lf 9597689991)) (node (lf 810740302977712260) (lf 108861046964275) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 745551) (lf 720654015100354574) (lf 745551) (lf 745551)) (node (lf 9224480056518695862450) (lf 990906279042711632) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 97317584773263) (lf 107214464286772) (lf 97317584773263) (lf 97317584773263)) (node (lf 1071953480082833550) (lf 103366106759194) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 8043744303020015894674) (lf 5682263785514463297550) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 17114718399)) (node (node (lf 10671546503) (lf 711654512695427100) (lf 10671546503) (lf 10671546503)) (node (lf 8120639541) (lf 16577429680) (lf 8120639541) (lf 8120639541)) (node (lf 53332555767837) (lf 846764700808249364) (lf 53332555767837) (lf 53332555767837)) (lf 3424567)) (node (node (lf 103914386137229) (lf 1026922977675739194) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953559225) (lf 792711608869699592) (lf 12953559225) (lf 12953559225)) (node (lf 131956832239816) (lf 8781541976481743814682) (lf 131956832239816) (lf 131956832239816)) (lf 3391859))) (node (node (node (lf 9740205152083657170948) (lf 954848892238331932) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 11745419427) (lf 806232303759261710) (lf 11745419427) (lf 11745419427)) (node (lf 1925259) (lf 936830095749414932) (lf 1925259) (lf 1925259)) (node (lf 16443416757) (lf 8117504248913009967172) (lf 16443416757) (lf 16443416757))) (node (node (lf 7674638256168252850316) (lf 1135014321366990912) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8855301943827497287824) (lf 96767761080352) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 14832803989) (lf 7674539167076483022862) (lf 14832803989) (lf 14832803989)) (lf 3514795)) (node (node (lf 10268893333) (lf 1135023663994601556) (lf 10268893333) (lf 10268893333)) (node (lf 138001394393243) (lf 107764757454916) (lf 138001394393243) (lf 138001394393243)) (node (lf 139652608213150) (lf 990888684977618964) (lf 139652608213150) (lf 139652608213150)) (lf 3162439)) (node (node (lf 10805829787) (lf 135799082385416) (lf 10805829787) (lf 10805829787)) (node (lf 1613893) (lf 8781316786604770230280) (lf 1613893) (lf 1613893)) (node (lf 62129856897071) (lf 1071953479075741728) (lf 62129856897071) (lf 62129856897071)) (lf 3383707))))) (node (node (node (node (node (lf 286725) (lf 83572548526104) (lf 286725) (lf 286725)) (node (lf 12819112095) (lf 1112473779482869768) (lf 12819112095) (lf 12819112095)) (node (lf 97926681115941660810297348) (lf 7231817306008113594376) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 13503584177088541343790) (lf 1071960076145508384) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 84122371432581) (lf 1035935127148740636) (lf 84122371432581) (lf 84122371432581)) (node (lf 8486285992611741450374) (lf 96766553677838) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14832738501) (lf 96767359156250) (lf 14832738501) (lf 14832738501)) (node (lf 2089207) (lf 8781641079862801956934) (lf 2089207) (lf 2089207))) (node (node (lf 82814444134824463330082835) (lf 1035937878545055816) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 417827) (lf 103366106808352) (lf 417827) (lf 417827)) (node (lf 121510330671253) (lf 7231844330904412749838) (lf 121510330671253) (lf 121510330671253)) (lf 3227913)) (node (node (lf 10805780629) (lf 5829873772398985314328) (lf 10805780629) (lf 10805780629)) (node (lf 106115557187765) (lf 114361827221584) (lf 106115557187765) (lf 106115557187765)) (node (lf 193520556802128) (lf 990895282047385620) (lf 193520556802128) (lf 193520556802128)) (lf 3195211))) (node (node (node (lf 1335435) (lf 107215269789760) (lf 1335435) (lf 1335435)) (node (lf 10625756950164884652056) (lf 990890333439754248) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 8486430125394151096454) (lf 891802895300214792) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16175194321) (lf 107764757332036) (lf 16175194321) (lf 16175194321))) (node (node (lf 702640716170477700) (lf 1144021518340046878) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 101716168319113) (lf 96766955773972) (lf 101716168319113) (lf 101716168319113)) (node (lf 16040714439) (lf 12617810060) (lf 16040714439) (lf 16040714439)) (lf 17114816731)) (node (node (lf 83418980840616371656237074) (lf 126456924258400) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 6936804533563976614036) (lf 1071944679626792992) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14363033800) (lf 990888684574965774) (lf 14363033800) (lf 14363033800)) (lf 3408153)) (node (node (lf 102815008792731) (lf 9297942725255005323292) (lf 102815008792731) (lf 102815008792731)) (node (lf 8523358271) (lf 990900775847247923) (lf 8523358271) (lf 8523358271)) (node (lf 15369789637) (lf 7305631313796454940698) (lf 15369789637) (lf 15369789637)) (lf 3473751))) (node (node (node (lf 13221601413) (lf 138551552508028) (lf 13221601413) (lf 13221601413)) (node (lf 864779649745617040) (lf 16577233036) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 13490512009) (lf 7674728314962298044424) (lf 13490512009) (lf 13490512009)) (node (lf 2023669) (lf 108864269058118) (lf 2023669) (lf 2023669))) (node (node (lf 7600770206283894702214) (lf 1035935128356700206) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 61026049777679) (lf 720660606197432346) (lf 61026049777679) (lf 61026049777679)) (node (lf 8855378520966094717072) (lf 130854501318766) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 69827243663423)) (node (node (lf 7822230220957885309060) (lf 1135039060579942512) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1466519) (lf 135803646017616) (lf 1466519) (lf 1466519)) (node (lf 1794259) (lf 8781641049076476379150) (lf 1794259) (lf 1794259)) (lf 3375401)) (node (node (lf 103914386186389) (lf 9297996775047603634216) (lf 103914386186389) (lf 103914386186389)) (node (lf 175926223028280) (lf 96766419599368) (lf 175926223028280) (lf 175926223028280)) (node (lf 9076870067985174806694) (lf 1071953478673088538) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3457383))) (node (node (node (lf 11208351879) (lf 1144021517937393688) (lf 11208351879) (lf 11208351879)) (node (lf 1026919682362613892) (lf 114361222922320) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1794253) (lf 891790800940744718) (lf 1794253) (lf 1794253)) (node (lf 8121131061) (lf 990899682778251332) (lf 8121131061) (lf 8121131061))) (node (node (lf 114908697043081) (lf 107214866743354) (lf 114908697043081) (lf 114908697043081)) (node (lf 97318524493969) (lf 891797396601225242) (lf 97318524493969) (lf 97318524493969)) (node (lf 51132995510293) (lf 7231790287708884205582) (lf 51132995510293) (lf 51132995510293)) (lf 17047716080)) (node (node (lf 13745439023113) (lf 85771571626012) (lf 13745439023113) (lf 13745439023113)) (node (lf 8120639529) (lf 108863665078342) (lf 8120639529) (lf 8120639529)) (node (lf 12839492372788973043740) (lf 96768030310420) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 3408193)) (node (node (lf 8117288054694580748428) (lf 1135017065582624840) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12953526449) (lf 8117206978352254140424) (lf 12953526449) (lf 12953526449)) (node (lf 131956697792680) (lf 103365100175392) (lf 131956697792680) (lf 131956697792680)) (lf 3408249)))) (node (node (node (node (lf 286739) (lf 85771571191836) (lf 286739) (lf 286739)) (node (lf 10671579279) (lf 98418102960136) (lf 10671579279) (lf 10671579279)) (node (lf 7822338331541218279556) (lf 8781343808202534502408) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 140203773485287) (lf 8781532972581023940640) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 110511187435657) (lf 1135014318951071772) (lf 110511187435657) (lf 110511187435657)) (node (lf 1333096278779019272) (lf 1112497969141694478) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 1695823) (lf 936833394284298266) (lf 1695823) (lf 1695823)) (lf 1693419988264583224)) (node (node (lf 10403111059) (lf 1144024269602144328) (lf 10403111059) (lf 10403111059)) (node (lf 1466531) (lf 882803943993278496) (lf 1466531) (lf 1466531)) (node (lf 1540295949585891350) (lf 8781370833098833657870) (lf 1540295949585891350) (lf 1540295949585891350)) (lf 3211535)) (node (node (lf 101715631349897) (lf 6862900449926877265948) (lf 101715631349897) (lf 101715631349897)) (node (lf 106115557138589) (lf 120958896988252) (lf 106115557138589) (lf 106115557138589)) (node (lf 1585320401323032608) (lf 8117450179329202356244) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3342667))) (node (node (node (lf 1597603) (lf 116561319952468) (lf 1597603) (lf 1597603)) (node (lf 106113677910173) (lf 98415821291534) (lf 106113677910173) (lf 106113677910173)) (node (lf 44535120453701) (lf 103365905285128) (lf 44535120453701) (lf 44535120453701)) (node (lf 132507191877809) (lf 130854501515374) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 918820095354028164) (lf 900827139132686376) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 12416589993) (lf 103366106710036) (lf 12416589993) (lf 12416589993)) (node (lf 16040714383) (lf 120957286056028) (lf 16040714383) (lf 16040714383)) (lf 9372081034554964132026)) (node (node (lf 99516071190675) (lf 139651063988320) (lf 99516071190675) (lf 99516071190675)) (node (lf 516153) (lf 11812503603) (lf 516153) (lf 516153)) (node (lf 14362935448) (lf 936852086116188174) (lf 14362935448) (lf 14362935448)) (lf 3162395)) (node (node (lf 8043618171440365453450) (lf 9298059818845317169180) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8523341855) (lf 1071965574978715718) (lf 8523341855) (lf 8523341855)) (node (lf 15369543845) (lf 96768030359578) (lf 15369543845) (lf 15369543845)) (lf 3195229))) (node (node (node (lf 7231862348606289805445) (lf 878288798956634136) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15235063971) (lf 16577331340) (lf 15235063971) (lf 15235063971)) (node (lf 13490495625) (lf 8117459179931387346952) (lf 13490495625) (lf 13490495625)) (node (lf 2007219) (lf 891820490170613828) (lf 2007219) (lf 2007219))) (node (node (lf 79724190736521) (lf 1144021519413788718) (lf 79724190736521) (lf 79724190736521)) (node (lf 105015240155279) (lf 98417297801242) (lf 105015240155279) (lf 105015240155279)) (node (lf 5839167571) (lf 1071964472849842244) (lf 5839167571) (lf 5839167571)) (lf 1720444884563640382)) (node (node (lf 5838659603) (lf 702645114417414168) (lf 5838659603) (lf 5838659603)) (node (lf 1368215) (lf 135804451323996) (lf 1368215) (lf 1368215)) (node (lf 1810525) (lf 846761402273316884) (lf 1810525) (lf 1810525)) (lf 3522857)) (node (node (lf 121508719730843) (lf 9298185926231953539112) (lf 121508719730843) (lf 121508719730843)) (node (lf 175926222979104) (lf 936825697434468360) (lf 175926222979104) (lf 175926222979104)) (node (lf 16175128777) (lf 990895282450038810) (lf 16175128777) (lf 16175128777)) (lf 3211631))) (node (node (node (lf 7305658333200028598407) (lf 783712106397941788) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 6912548903) (lf 135804451127388) (lf 6912548903) (lf 6912548903)) (node (lf 1794255) (lf 693635715870965780) (lf 1794255) (lf 1794255)) (node (lf 7852564533) (lf 1071965575582695494) (lf 7852564533) (lf 7852564533))) (node (node (lf 97317584773257) (lf 900827140743299136) (lf 97317584773257) (lf 97317584773257)) (node (lf 106114751733905) (lf 990890334647713818) (lf 106114751733905) (lf 106114751733905)) (node (lf 14832804051) (lf 8781316789903305113614) (lf 14832804051) (lf 14832804051)) (lf 17047617728)) (node (node (lf 31337759285257) (lf 86871083057182) (lf 31337759285257) (lf 31337759285257)) (node (lf 12416622745) (lf 120958090969139) (lf 12416622745) (lf 12416622745)) (node (lf 995415378645057692) (lf 936838892379308052) (lf 995415378645057692) (lf 995415378645057692)) (lf 3547567)) (node (node (lf 18144022454287) (lf 1135032458745249888) (lf 18144022454287) (lf 18144022454287)) (node (lf 1597507) (lf 738671711876186120) (lf 1597507) (lf 1597507)) (node (lf 8389533797) (lf 990882088713158688) (lf 8389533797) (lf 8389533797)) (lf 3506553)))) (node (node (node (node (lf 1138821) (lf 107212988088350) (lf 1138821) (lf 1138821)) (node (lf 7010483411371519295630) (lf 103363220791304) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1630279) (lf 7231844327605877866504) (lf 1630279) (lf 1630279)) (node (lf 8855513644349823500462) (lf 8117504229121800667168) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 7379454313395251101828) (lf 900827138461597726) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 92919941079177) (lf 1112519959374577678) (lf 92919941079177) (lf 92919941079177)) (node (lf 7449731143) (lf 96767761809440) (lf 7449731143) (lf 7449731143)) (lf 8389615675)) (node (node (lf 46730922074131) (lf 1080980471888609364) (lf 46730922074131) (lf 46730922074131)) (node (lf 11363716797751741530132) (lf 891811143248035872) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1761479) (lf 891802895702867982) (lf 1761479) (lf 1761479)) (lf 3326223)) (node (node (lf 6789122479188201341064) (lf 7822176177757792567324) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 864795044787683484) (lf 1112497972765573188) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 15369789603) (lf 8781541973183208931348) (lf 15369789603) (lf 15369789603)) (lf 3260753))) (node (node (node (lf 4630585349) (lf 13087408224) (lf 4630585349) (lf 4630585349)) (node (lf 88521223381137) (lf 135800021942298) (lf 88521223381137) (lf 88521223381137)) (node (lf 114912455614661) (lf 990888684172312584) (lf 114912455614661) (lf 114912455614661)) (node (lf 16174948529) (lf 1071964474460454980) (lf 16174948529) (lf 16174948529))) (node (node (lf 1216014783430647814) (lf 1135014319756378152) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 483375) (lf 891811142442729492) (lf 483375) (lf 483375)) (node (lf 1513262256791076936) (lf 108863463456838) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 16980598973)) (node (node (lf 99516071190661) (lf 1135032463510175844) (lf 99516071190661) (lf 99516071190661)) (node (lf 93696104730989123072213014) (lf 12617809971) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 8255152219) (lf 7674728318260832927758) (lf 8255152219) (lf 8255152219)) (lf 3293467)) (node (node (lf 51129505521691) (lf 1026906485001322524) (lf 51129505521691) (lf 51129505521691)) (node (lf 17114341567) (lf 1112519963803762768) (lf 17114341567) (lf 17114341567)) (node (lf 61029808136231) (lf 936838892781961242) (lf 61029808136231) (lf 61029808136231)) (lf 3318163))) (node (node (node (lf 1543626759) (lf 900827138058944536) (lf 1543626759) (lf 1543626759)) (node (lf 125906229436579) (lf 16577429644) (lf 125906229436579) (lf 125906229436579)) (node (lf 14027399305) (lf 8781641045777941495816) (lf 14027399305) (lf 14027399305)) (node (lf 1859795) (lf 936857585956028486) (lf 1859795) (lf 1859795))) (node (node (lf 88520417992841) (lf 107214464090164) (lf 88520417992841) (lf 88520417992841)) (node (lf 131404458745999) (lf 96767358984218) (lf 131404458745999) (lf 131404458745999)) (node (lf 14698586323) (lf 990906276626792528) (lf 14698586323) (lf 14698586323)) (lf 17114718399)) (node (node (lf 14429659287) (lf 837753103238774808) (lf 14429659287) (lf 14429659287)) (node (lf 1515577) (lf 12617908275) (lf 1515577) (lf 1515577)) (node (lf 51133398294557) (lf 8781343814799604269076) (lf 51133398294557) (lf 51133398294557)) (lf 3424565)) (node (node (lf 103914654638221) (lf 1135002771931267118) (lf 103914654638221) (lf 103914654638221)) (node (lf 12953575601) (lf 5682236760618164142088) (lf 12953575601) (lf 12953575601)) (node (lf 16175112361) (lf 8781532969282489057306) (lf 16175112361) (lf 16175112361)) (lf 3457393))) (node (node (node (lf 9740205143286557491204) (lf 878307490923020316) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11745435815) (lf 1112470481350590478) (lf 11745435815) (lf 11745435815)) (node (lf 1925315) (lf 103364026269716) (lf 1925315) (lf 1925315)) (node (lf 16980549813) (lf 7674737355146901635140) (lf 16980549813) (lf 16980549813))) (node (node (lf 6493974569610265067656) (lf 1035935129564659776) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 1080969475564880040) (lf 98417297850400) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 121510330785941) (lf 846761401870663694) (lf 121510330785941) (lf 121510330785941)) (lf 3227907)) (node (node (lf 10330428900450345598984) (lf 954873081829687368) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 864792845361676440) (lf 130853695766579) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 17114521759) (lf 882802293920530452) (lf 17114521759) (lf 17114521759)) (lf 3260741)) (node (node (lf 88521357615255) (lf 76974941167624) (lf 88521357615255) (lf 88521357615255)) (node (lf 1630403) (lf 7305577260705321746440) (lf 1630403) (lf 1630403)) (node (lf 200119438671972) (lf 891809493980594208) (lf 200119438671972) (lf 200119438671972)) (lf 3391869)))) (node (node (node (node (lf 1138823) (lf 107214464483380) (lf 1138823) (lf 1138823)) (node (lf 53330676293663) (lf 891811141637423112) (lf 53330676293663) (lf 53330676293663)) (node (lf 98531217785703672605851654) (lf 8781370829800298774536) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1974385) (lf 108863463653446) (lf 1974385) (lf 1974385))) (node (node (lf 1155211) (lf 1035935127282958366) (lf 1155211) (lf 1155211)) (node (lf 11342766217) (lf 90169886007316) (lf 11342766217) (lf 11342766217)) (node (lf 1712335) (lf 936836692819181600) (lf 1712335) (lf 1712335)) (lf 16980599019)) (node (node (lf 46732801155093) (lf 117660831187030) (lf 46732801155093) (lf 46732801155093)) (node (lf 103915996881045) (lf 936847139521822752) (lf 103915996881045) (lf 103915996881045)) (node (lf 14430150857) (lf 103365905334286) (lf 14430150857) (lf 14430150857)) (lf 3227925)) (node (node (lf 10404224882845128286226) (lf 9297915703657241051164) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1564735) (lf 1112510067393658948) (lf 1564735) (lf 1564735)) (node (lf 1876069) (lf 738678310154010650) (lf 1876069) (lf 1876069)) (lf 3490133))) (node (node (node (lf 11074084997) (lf 131954482741360) (lf 11074084997) (lf 11074084997)) (node (lf 7084274890716363292816) (lf 135800424595488) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 14027399367) (lf 936852085713534984) (lf 14027399367) (lf 14027399367)) (node (lf 1007715) (lf 990906278237405264) (lf 1007715) (lf 1007715))) (node (node (lf 96216999387271) (lf 900827139535339566) (lf 96216999387271) (lf 96216999387271)) (node (lf 1433647) (lf 1112503467102568468) (lf 1433647) (lf 1433647)) (node (lf 132505178579089) (lf 107764757135428) (lf 132505178579089) (lf 132505178579089)) (lf 16980353213)) (node (node (lf 7822122132367603810436) (lf 1135033563021803622) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1515671) (lf 107764153352260) (lf 1515671) (lf 1515671)) (node (lf 1810651) (lf 8117459183229922230286) (lf 1810651) (lf 1810651)) (lf 3178785)) (node (node (lf 88521223397517) (lf 1134992876326813724) (lf 88521223397517) (lf 88521223397517)) (node (lf 12819226783) (lf 666609719791747080) (lf 12819226783) (lf 12819226783)) (node (lf 15504007367) (lf 882802294323183642) (lf 15504007367) (lf 15504007367)) (lf 3457381))) (node (node (node (lf 10134560903) (lf 1080971123154092056) (lf 10134560903) (lf 10134560903)) (node (lf 1026919682362613922) (lf 108863664783430) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 745539) (lf 90169484083214) (lf 745539) (lf 745539)) (node (lf 2007157) (lf 1071971072335528016) (lf 2007157) (lf 2007157))) (node (node (lf 114909770817679) (lf 1135014320561684532) (lf 114909770817679) (lf 114909770817679)) (node (lf 1071961176731410574) (lf 882803943590625306) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 1744981) (lf 5903624714399380570126) (lf 1744981) (lf 1744981)) (lf 17114833137)) (node (node (lf 14429708439) (lf 756690508969213980) (lf 14429708439) (lf 14429708439)) (node (lf 4362543145) (lf 107763951239219) (lf 4362543145) (lf 4362543145)) (node (lf 68725987057693) (lf 7231844334202947633172) (lf 68725987057693) (lf 68725987057693)) (lf 3506487)) (node (node (lf 121506572181645) (lf 954873078608461896) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115557105825) (lf 846754804398145544) (lf 106115557105825) (lf 106115557105825)) (node (lf 131956832239784) (lf 8117504225823265783834) (lf 131956832239784) (lf 131956832239784)) (lf 3506547))) (node (node (node (lf 84122371432583) (lf 954870333855924252) (lf 84122371432583) (lf 84122371432583)) (node (lf 15503515811) (lf 1112477078420455438) (lf 15503515811) (lf 15503515811)) (node (lf 8634058124478226382986) (lf 990873291277959188) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 991351) (lf 8781587035567761784900) (lf 991351) (lf 991351))) (node (node (lf 7674638256168252850312) (lf 1144021520621748288) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1080969475564830864) (lf 98418103156768) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 16443416773) (lf 8781343811501069385742) (lf 16443416773) (lf 16443416773)) (lf 3547567)) (node (node (lf 88520954929289) (lf 117657408634966) (lf 88520954929289) (lf 88520954929289)) (node (lf 855787295844221082) (lf 135802840907844) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 139652608147614) (lf 1071953478270435348) (lf 139652608147614) (lf 139652608147614)) (lf 3211591)) (node (node (lf 88521357582479) (lf 1112467182413004808) (lf 88521357582479) (lf 88521357582479)) (node (lf 55531042054213) (lf 5903651732698609958920) (lf 55531042054213) (lf 55531042054213)) (node (lf 69826572574767) (lf 882808891795603488) (lf 69826572574767) (lf 69826572574767)) (lf 3408255))))) (node (node (node (node (node (lf 155655) (lf 83572547936280) (lf 155655) (lf 155655)) (node (lf 87421577519247) (lf 806232303356608520) (lf 87421577519247) (lf 87421577519247)) (node (lf 11953940565910645915652) (lf 7305604282303086018568) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13503584176538181550126) (lf 7305793446681575456800) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 92918464454789) (lf 1080971123422527516) (lf 92918464454789) (lf 92918464454789)) (node (lf 1384489) (lf 135801498353678) (lf 1384489) (lf 1384489)) (node (lf 13758931085) (lf 103364428922906) (lf 13758931085) (lf 13758931085)) (node (lf 2023655) (lf 8781641085360360095824) (lf 2023655) (lf 2023655))) (node (node (lf 10134659219) (lf 1080973874818842696) (lf 10134659219) (lf 10134659219)) (node (lf 417811) (lf 103364831404064) (lf 417811) (lf 417811)) (node (lf 134705007206549) (lf 7305631307199385174030) (lf 134705007206549) (lf 134705007206549)) (lf 3260681)) (node (node (lf 101715094446217) (lf 7822122132363240767512) (lf 101715094446217) (lf 101715094446217)) (node (lf 106115557187741) (lf 114361826730064) (lf 106115557187741) (lf 106115557187741)) (node (lf 1585320401323032608) (lf 1071960075340202004) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3244363))) (node (node (node (lf 1597579) (lf 109960827592776) (lf 1597579) (lf 1597579)) (node (lf 10625756967207516225564) (lf 1112510063367127048) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 8486466154191170060422) (lf 936838891574001672) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16175194289) (lf 108864268959814) (lf 16175194289) (lf 16175194289))) (node (node (lf 7526974222789667537028) (lf 878297596123529256) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12416524453) (lf 98418103058452) (lf 12416524453) (lf 12416524453)) (node (lf 13893165199) (lf 107763146522692) (lf 13893165199) (lf 13893165199)) (lf 17114816699)) (node (node (lf 83418980840616371454885892) (lf 13087211616) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 9002857885867424759972) (lf 1071955128343183392) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 117661972889752) (lf 1071953477867782158) (lf 117661972889752) (lf 117661972889752)) (lf 3473689)) (node (node (lf 6862900449933387776138) (lf 837755300651417628) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 8523341883) (lf 990900781685899334) (lf 8523341883) (lf 8523341883)) (node (lf 15369789605) (lf 7674566195271317061658) (lf 15369789605) (lf 15369789605)) (lf 3490135))) (node (node (node (lf 11074183301) (lf 139647641542782) (lf 11074183301) (lf 11074183301)) (node (lf 864779649611399312) (lf 11812306995) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 14027399365) (lf 8117450172732132589576) (lf 14027399365) (lf 14027399365)) (node (lf 2056437) (lf 114361827197008) (lf 2056437) (lf 2056437))) (node (node (lf 7600842263877932630150) (lf 1080971124630487086) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 61027123585039) (lf 806232304564568090) (lf 61027123585039) (lf 61027123585039)) (node (lf 1080978823360118928) (lf 891820487754694724) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 1720444884832141422)) (node (node (lf 1237015) (lf 1144046259834699888) (lf 1237015) (lf 1237015)) (node (lf 1564839) (lf 120957285662771) (lf 1564839) (lf 1564839)) (node (lf 2056411) (lf 5903651739295679725588) (lf 2056411) (lf 2056411)) (lf 3424553)) (node (node (lf 121506572230805) (lf 954855486422417448) (lf 121506572230805) (lf 121506572230805)) (node (lf 1441187619047669792) (lf 103363489366024) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 16175128805) (lf 882808891392950298) (lf 16175128805) (lf 16175128805)) (lf 3506535))) (node (node (node (lf 13355835527) (lf 878288799225069596) (lf 13355835527) (lf 13355835527)) (node (lf 1368103) (lf 114358605504592) (lf 1368103) (lf 1368103)) (node (lf 1925325) (lf 936826797214531598) (lf 1925325) (lf 1925325)) (node (lf 8389566549) (lf 1071964476071067716) (lf 8389566549) (lf 8389566549))) (node (node (lf 97317584773261) (lf 1026927929907249210) (lf 97317584773261) (lf 97317584773261)) (node (lf 106114751783057) (lf 1112497969947000858) (lf 106114751783057) (lf 106114751783057)) (node (lf 64327135043605) (lf 7305577264003856629774) (lf 64327135043605) (lf 64327135043605)) (lf 139654890127552)) (node (node (lf 18143619768329) (lf 1134992877669023772) (lf 18143619768329) (lf 18143619768329)) (node (lf 8120639513) (lf 135802975027270) (lf 8120639513) (lf 8120639513)) (node (lf 12839492374438441811996) (lf 103365100077076) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 3440961)) (node (node (lf 8117414157133615939732) (lf 1026937269984690260) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12953526433) (lf 8781289765007005958152) (lf 12953526433) (lf 12953526433)) (node (lf 16040943843) (lf 882795697656070176) (lf 16040943843) (lf 16040943843)) (lf 3424633)))) (node (node (node (node (lf 548883) (lf 107212853870620) (lf 548883) (lf 548883)) (node (lf 12819095707) (lf 135801498304520) (lf 12819095707) (lf 12819095707)) (node (lf 8412634141899923931268) (lf 738678308946051080) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 131407411994799) (lf 7674737335355692335136) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 110512261177481) (lf 1144021518205829148) (lf 110512261177481) (lf 110512261177481)) (node (lf 1333096278779019272) (lf 936847138313863182) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 5436465223) (lf 990876589812842522) (lf 5436465223) (lf 5436465223)) (lf 206716307161144)) (node (node (lf 14161240211) (lf 116561319559252) (lf 14161240211) (lf 14161240211)) (node (lf 1466515) (lf 882793495881351200) (lf 1466515) (lf 1466515)) (node (lf 1761491) (lf 96768030261262) (lf 1761491) (lf 1761491)) (lf 3244303)) (node (node (lf 10805780617) (lf 8412426952121298173980) (lf 10805780617) (lf 10805780617)) (node (lf 139101174472885) (lf 120958896496732) (lf 139101174472885) (lf 139101174472885)) (node (lf 6913040483) (lf 8781532965983954173972) (lf 6913040483) (lf 6913040483)) (lf 3178833))) (node (node (node (lf 7158066364012550996100) (lf 117660831580246) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88521357598865) (lf 135799216635918) (lf 88521357598865) (lf 88521357598865)) (node (lf 40136939708425) (lf 882802293115224072) (lf 40136939708425) (lf 40136939708425)) (node (lf 1974481) (lf 891820489365307460) (lf 1974481) (lf 1974481))) (node (node (lf 1171471) (lf 107213658783784) (lf 1171471) (lf 1171471)) (node (lf 11879653513) (lf 135802303709204) (lf 11879653513) (lf 11879653513)) (node (lf 1712209) (lf 130852890706030) (lf 1712209) (lf 1712209)) (lf 2072701)) (node (node (lf 86321931657349) (lf 1035953271707844708) (lf 86321931657349) (lf 86321931657349)) (node (lf 466983) (lf 12013928612) (lf 466983) (lf 466983)) (node (lf 14228717720) (lf 990895281644732430) (lf 14228717720) (lf 14228717720)) (lf 3195163)) (node (node (lf 8043618172539877081226) (lf 954848890963263516) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12953575611) (lf 990906279244038224) (lf 12953575611) (lf 12953575611)) (node (lf 1099004218327990436) (lf 103365100126234) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3244381))) (node (node (node (lf 1105927) (lf 878300893584719896) (lf 1105927) (lf 1105927)) (node (lf 15235080355) (lf 12617613363) (lf 15235080355) (lf 15235080355)) (node (lf 13490495625) (lf 8781541966586139164680) (lf 13490495625) (lf 13490495625)) (node (lf 2056439) (lf 936856486444400708) (lf 2056439) (lf 2056439))) (node (node (lf 88520417992845) (lf 878307492533633076) (lf 88520417992845) (lf 88520417992845)) (node (lf 131404458762415) (lf 135800693145626) (lf 131404458762415) (lf 131404458762415)) (node (lf 6107603027) (lf 936857583540109382) (lf 6107603027) (lf 6107603027)) (lf 17114816751)) (node (node (lf 5838725143) (lf 711652313672171544) (lf 5838725143) (lf 5838725143)) (node (lf 2023591) (lf 130852890460211) (lf 2023591) (lf 2023591)) (node (lf 53332555817045) (lf 7231817312605183361044) (lf 53332555817045) (lf 53332555817045)) (lf 3195179)) (node (node (lf 88521223348365) (lf 8412553062806469427246) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115691421873) (lf 990868892963012616) (lf 106115691421873) (lf 106115691421873)) (node (lf 16175128745) (lf 7305793443383040573466) (lf 16175128745) (lf 16175128745)) (lf 3285391))) (node (node (node (lf 1122313) (lf 878297595318222876) (lf 1122313) (lf 1122313)) (node (lf 6912532515) (lf 130853897338990) (lf 6912532515) (lf 6912532515)) (node (lf 1925327) (lf 720657313635237908) (lf 1925327) (lf 1925327)) (node (lf 7852433461) (lf 990906279848018000) (lf 7852433461) (lf 7852433461))) (node (node (lf 114909770817673) (lf 954870336271843392) (lf 114909770817673) (lf 114909770817673)) (node (lf 132503030800529) (lf 1071955127940530202) (lf 132503030800529) (lf 132503030800529)) (node (lf 14295916741) (lf 5903651735997144842254) (lf 14295916741) (lf 14295916741)) (lf 16913400000)) (node (node (lf 31338296188937) (lf 900812294115098664) (lf 31338296188937) (lf 31338296188937)) (node (lf 12953526441) (lf 120958292983900) (lf 12953526441) (lf 12953526441)) (node (lf 1135028616763703452) (lf 990882087907852308) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 3178821)) (node (node (lf 18144022421519) (lf 138546787582048) (lf 18144022421519) (lf 18144022421519)) (node (lf 565315) (lf 792714907404632072) (lf 565315) (lf 565315)) (node (lf 925797) (lf 1071946882005975072) (lf 925797) (lf 925797)) (lf 3539321)))) (node (node (node (node (lf 1204357) (lf 107213659177000) (lf 1204357) (lf 1204357)) (node (lf 1318945) (lf 135802303610888) (lf 1318945) (lf 1318945)) (node (lf 56630687899719) (lf 7305631303900850290696) (lf 56630687899719) (lf 56630687899719)) (node (lf 9372026984762365821102) (lf 8781587015776552484896) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 7379454317793297612932) (lf 954870333990141982) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11342766245) (lf 806229005626982420) (lf 11342766245) (lf 11342766245)) (node (lf 5302181903) (lf 103364831576096) (lf 5302181903) (lf 5302181903)) (lf 8523833435)) (node (node (lf 46732801122323) (lf 116561319755860) (lf 46732801122323) (lf 46732801122323)) (node (lf 103916265447589) (lf 891800695136108576) (lf 103916265447589) (lf 103916265447589)) (node (lf 1761431) (lf 936838891976654862) (lf 1761431) (lf 1761431)) (lf 3391763)) (node (node (lf 1269787) (lf 756690505747988508) (lf 1269787) (lf 1269787)) (node (lf 1135012671898730676) (lf 936856486645727300) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 15772475619) (lf 8117504222524730900500) (lf 15772475619) (lf 15772475619)) (lf 3293521))) (node (node (node (lf 4630683653) (lf 125357412974692) (lf 4630683653) (lf 4630683653)) (node (lf 106113677893785) (lf 87970325880864) (lf 106113677893785) (lf 106113677893785)) (node (lf 13490512069) (lf 1071953477465128968) (lf 13490512069) (lf 13490512069)) (node (lf 1007733) (lf 936857585150722118) (lf 1007733) (lf 1007733))) (node (node (lf 1216014783430770703) (lf 1144021519011135528) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 483363) (lf 891794098066341908) (lf 483363) (lf 483363)) (node (lf 1513271052884099144) (lf 114361021595728) (lf 1513271052884099144) (lf 1513271052884099144)) (lf 139105067049149)) (node (node (lf 117110136316053) (lf 1144039662764933220) (lf 117110136316053) (lf 117110136316053)) (node (lf 1515699) (lf 12617932964) (lf 1515699) (lf 1515699)) (node (lf 6241869851) (lf 8117450176030667472910) (lf 6241869851) (lf 6241869851)) (lf 3326235)) (node (node (lf 51129237069845) (lf 9298185919634883772444) (lf 51129237069845) (lf 51129237069845)) (node (lf 12819325103) (lf 1071977669606621276) (lf 12819325103) (lf 12819325103)) (node (lf 13208400242012121219110) (lf 990882088310505498) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3440993))) (node (node (node (lf 4764852231) (lf 954870333587488792) (lf 4764852231) (lf 4764852231)) (node (lf 125906229469349) (lf 107764153155652) (lf 125906229469349) (lf 125906229469349)) (node (lf 1646729) (lf 666610819571810318) (lf 1646729) (lf 1646729)) (node (lf 1859763) (lf 990900781484572742) (lf 1859763) (lf 1859763))) (node (node (lf 97316511015049) (lf 1026927929504596020) (lf 97316511015049) (lf 97316511015049)) (node (lf 855780697969049742) (lf 135801498451994) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14295916691) (lf 1071971069919608912) (lf 14295916691) (lf 14295916691)) (lf 2089151)) (node (node (lf 10671546515) (lf 900803498022076440) (lf 10671546515) (lf 10671546515)) (node (lf 4362543157) (lf 12617932976) (lf 4362543157) (lf 4362543157)) (node (lf 68725718605853) (lf 738678309751357460) (lf 68725718605853) (lf 68725718605853)) (lf 3522869)) (node (node (lf 121506840682637) (lf 1026916380605972526) (lf 121506840682637) (lf 121506840682637)) (node (lf 12953575585) (lf 5903597689503081414664) (lf 12953575585) (lf 12953575585)) (node (lf 15369576617) (lf 7674737332057157451802) (lf 15369576617) (lf 15369576617)) (lf 3482023))) (node (node (node (lf 9740205152082650513412) (lf 900805696709787676) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 11342766215) (lf 806229005224329230) (lf 11342766215) (lf 11342766215)) (node (lf 1925339) (lf 882786900220870676) (lf 1925339) (lf 1925339)) (node (lf 16443547861) (lf 8117459212916736180292) (lf 16443547861) (lf 16443547861))) (node (node (lf 7674566190327676371080) (lf 107215269593152) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1080961229026295952) (lf 90170691870752) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 14832804037) (lf 7231817309306648477710) (lf 14832804037) (lf 14832804037)) (lf 3318163)) (node (node (lf 10330428900450345582600) (lf 109960827240520) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1531963) (lf 130853897633902) (lf 1531963) (lf 1531963)) (node (lf 139652608213198) (lf 891809493175287828) (lf 139652608213198) (lf 139652608213198)) (lf 3293509)) (node (node (lf 88521357615247) (lf 98415687041032) (lf 88521357615247) (lf 88521357615247)) (node (lf 1728707) (lf 7674512142180183867400) (lf 1728707) (lf 1728707)) (node (lf 1957999) (lf 936845490254381088) (lf 1957999) (lf 1957999)) (lf 3416479)))) (node (node (node (node (lf 1204359) (lf 102264246198330) (lf 1204359) (lf 1204359)) (node (lf 53330676293661) (lf 1112497968739041288) (lf 53330676293661) (lf 53330676293661)) (node (lf 98531217821735768159698950) (lf 96768030212104) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7584211025) (lf 114361021792336) (lf 7584211025) (lf 7584211025))) (node (node (lf 1171595) (lf 107212987891742) (lf 1171595) (lf 1171595)) (node (lf 101716705222821) (lf 98417297752084) (lf 101716705222821) (lf 101716705222821)) (node (lf 16040730831) (lf 990879888347725856) (lf 16040730831) (lf 16040730831)) (lf 16980599003)) (node (node (lf 46732801187861) (lf 1080981571400237142) (lf 46732801187861) (lf 46732801187861)) (node (lf 134702859460773) (lf 936836691409895456) (lf 134702859460773) (lf 134702859460773)) (node (lf 14430150809) (lf 882802293517877262) (lf 14430150809) (lf 14430150809)) (lf 3277077)) (node (node (lf 10404368998033204142098) (lf 7822203199355556839452) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 4362592315) (lf 1112519962998456388) (lf 4362592315) (lf 4362592315)) (node (lf 6778806341) (lf 792721505682456602) (lf 6778806341) (lf 6778806341)) (lf 3359063))) (node (node (node (lf 13221568645) (lf 9664815224) (lf 13221568645) (lf 13221568645)) (node (lf 725166411895472272) (lf 11007000627) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 114912455614601) (lf 990895281242079240) (lf 114912455614601) (lf 114912455614601)) (node (lf 1007699) (lf 1071971071530221648) (lf 1007699) (lf 1007699))) (node (node (lf 96217938927759) (lf 954870335063883822) (lf 96217938927759) (lf 96217938927759)) (node (lf 3154436111) (lf 990890334245060628) (lf 3154436111) (lf 3154436111)) (node (lf 132505178546321) (lf 108864268763206) (lf 132505178546321) (lf 132505178546321)) (lf 139104664395965)) (node (node (lf 7822230220957885309074) (lf 1144040762276560998) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 2023609) (lf 135802840711236) (lf 2023609) (lf 2023609)) (node (lf 14832853203) (lf 8781541969884674048014) (lf 14832853203) (lf 14832853203)) (lf 3211553)) (node (node (lf 103914654638235) (lf 1144000075715772444) (lf 103914654638235) (lf 103914654638235)) (node (lf 17114325167) (lf 693631317556019208) (lf 17114325167) (lf 17114325167)) (node (lf 16040911047) (lf 891809493577941018) (lf 16040911047) (lf 16040911047)) (lf 3359079))) (node (node (node (lf 11208302727) (lf 107212585238552) (lf 11208302727) (lf 11208302727)) (node (lf 1026913085091496068) (lf 108861047365702) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 181425459019842) (lf 96766553849870) (lf 181425459019842) (lf 181425459019842)) (node (lf 8389599349) (lf 1071977669405294684) (lf 8389599349) (lf 8389599349))) (node (node (lf 114910844559503) (lf 878307492936286266) (lf 114910844559503) (lf 114910844559503)) (node (lf 8781505959783715618958) (lf 1112496870435356698) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 51132995625029) (lf 738671712278839310) (lf 51132995625029) (lf 51132995625029)) (lf 17114833089)) (node (node (lf 7895918115861830975622) (lf 783712106733486108) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4362543129) (lf 107764153450564) (lf 4362543129) (lf 4362543129)) (node (lf 68725718556701) (lf 7305631310497920057364) (lf 68725718556701) (lf 68725718556701)) (lf 3522871)) (node (node (lf 121508719730837) (lf 8855392028460266979400) (lf 121508719730837) (lf 121508719730837)) (node (lf 12953559217) (lf 7231763262812585050120) (lf 12953559217) (lf 12953559217)) (node (lf 1080990369708572840) (lf 8781587012478017601562) (lf 1080990369708572840) (lf 1080990369708572840)) (lf 3539315))) (node (node (node (lf 92918464454791) (lf 85771235885084) (lf 92918464454791) (lf 92918464454791)) (node (lf 11745419399) (lf 98417297702926) (lf 11745419399) (lf 11745419399)) (node (lf 14027432133) (lf 1071938084570775572) (lf 14027432133) (lf 14027432133)) (node (lf 1040503) (lf 8781641078763290329156) (lf 1040503) (lf 1040503))) (node (node (lf 7674638256168252833928) (lf 954873085252239432) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1466419) (lf 96767761637408) (lf 1466419) (lf 1466419)) (node (lf 14295802005) (lf 738678309348704270) (lf 14295802005) (lf 14295802005)) (lf 3383707)) (node (node (lf 10805780631) (lf 126453501706336) (lf 10805780631) (lf 10805780631)) (node (lf 1126004373065261234) (lf 108864269082694) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 139652339712158) (lf 882808890990297108) (lf 139652339712158) (lf 139652339712158)) (lf 3227975)) (node (node (lf 10805829783) (lf 806225706286743560) (lf 10805829783) (lf 10805829783)) (node (lf 11953940565910847266882) (lf 738675010411118600) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 69826438291503) (lf 891816091050360864) (lf 69826438291503) (lf 69826438291503)) (lf 3441023))))))
set_option maxRecDepth 524288 in
private def p35157 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x58409e4fa78db615f27d2c6291f471b4c30b486790ce08cc43a4fa18da61bb27cfc6a106fd3e761fc865a9f370dc41f54f999eaa09127cbc44b09853e5622d8f469f2718a47c8c4811e613e3e27b856c9f1b14f4244815183ba05427c5c6230d9e185a3a0c7cf0e811eb63f987ac9f13188c3764f87813e033c7bb801301893e1606480cb00b603fa7c1c53d1eb93e0604e805b019a03127bfc3f3090e01142d6840e9efb02840848ee49ef7027c02d80d501893de6084854903513dde244809f019e3dd60eb80a69ee71a2434285809ee311942308f6f8d121a142bb4f6d88c611842218ed09ed7119c23085bf1ed3189c30a4f67827a0e340a047338f9e1cca7b2c4fb03be15ba7b1c62b0c2d3d8628a85769ebf080c7aec6d30af93d6e01f80968d6b1ad435d865a9eb31abc7abc6230ddd3d561eb83e706a53d4e187830d005d3d3e2df843908493d2e36986e49e7f080c2bc4f1b8f321ecc25a845b0ac13c261588187012d24a602484850a0a103247cc1fd04020d4a450c26d1d1121862c184ba8f971ed43e54847890e02b2421c04b082115ee2bf846d0af520fe23784770af120ae01f844d0821208e184813106da0ca21bec30b06f9204631484c6900b01d4385c70b0fe21c023c6c78d08bd1d5e3b8879086fb0ee41be439d813a32c41f0839c8e0b1144261468f8fc21c121cec015013a325200ac7571056210c00a82170dbe204200ac8231056005410b88050142027c23c84710aee057410a83b9073a211c40f883f0cfe1a641b086cb0d1e1fe678d87f89047208c415c217013e027441580fa8f931fcc3e44805802a11e4238857c802b005443082171009005610b809d013e03ec00a48618eae085c050809f0dba23e4494821d10c23c244504f0382ba08523abc2170eae20ae3178804802b0054411481188f20284238809f0afa15dc28b8f02900b11a404e8471013e1304263845301e91d5e10b80a1013a027c07d88311ea63d2c3ab8805043620447a783b307d608541c3834d103e0b5c40cc2b510311d5e7a58f53013e027410b80fb10621abc23c846901423bfc28f85210eae15ac415882703ca156479f8e5b1ca210cc61a4eff88f211c477f83b50aed3d2e04f809d042e03ec357847908d2202c2b88f4a9ea7027c04e821701f61abc41180150dd13d46154825a9e97028404e8f4b19093d3e050809f1e9b0cf419c82149e9706d465c4f498ec61fee3fd87f89023085c04e809f01f620427a3c103033d3d1638687718fe61dc27a1c4f708193d0631284c082a313ec2b640258efe1f843874015842e02840138025002a0074238809f1e8215d41e0821502a220c411088049e83204410e88309e7f005400e8f3d8312024a3aac7e90ea93cee08e831490c324a411088609e7319f43474f37877a0b5a79ac3b104ea0b8c16b4f3388e211a4798c45109813cbe0c7809286270c0433283129e5b14542bc4f2b89da196a189c67d06b60c4a794c1850275182e1df860b04ea0b82793c3bf0c293c961448eb5866a3ad43a2475b83e60cd43ad87389e47009400a825f06551d5e2348027002a147c290840c8dfb1bf43ab431586020c523cdc7f70f353c8664d8c99085a327278fc1b71b453c76184838f06d219d41944f1b8ff61f8a78cc3651e1f19f478747498fae1d2278bc7670fcf1fa43f34f1582ea3c4e37d87ec9e23182c16d4f0f851e1a34786c7490fae1faa785c30906d20ca2189c68d06261d4c3f24f0982a63c1e1e082149e0b13ec0a14f03876608523ecc1b719011dae37e876a8f8b1e943eb87c48dff1bfc3ec86428e4b1c943a9c7f70ea51d6637f875906691d1e3f487468f7f1fec3df4eb79d6e3a7a3eac7d70fa93c0634d865a9dff11e423880a1013e009c012801d002a15e40a8823104293bf62e083529df719e41954ef988ae063c04b4729885a287237dc6fb0e513bde613842d18453bd618586850d4e196a16ec6810b1e0b72193c309064d0cae184832a9de7062404b4ef188ae0252777c7bf0ff61d123cfc7fb0f3d3bb65e68bc9085a2f2a16ec4170b710b6e16d834705b93bae77381229dd3092c1424ee78eea1c7e3e7871e9dcb150c0d44ee386160dfc3278352864b0c241924ee186160df276fc6730d813b760eb8045014d3b6e02184ca9db3073c76bc09d0082029a76ac3e507aa0d4a769c48d092234ec1fa8ed18a2a108a3b9c7e10ee53b3e244804103ba029a74bc0451d2d1d6e3f4875a884b0fd42124ecd813a011424380a89d970dbc1b9824482a3054c0a8857908f200ba764c09f018d3b1e04f80c5018e0254049815d077a3b161b98e9a8997027426547518f9e1ec237bc6f70ea13b0e2a2865a8e9f1fcc3a74ea39d461d3a760c54908f93afe24f862509893af601080191d770abc04a4eb98a1a3ade32187a10fee1f6a3bdc7f10ef53ad63fd87589d670af430e82f69d630a8404a4eaf82d20892756c05701693aae15480949d53127c2624ea78fe21c2a0bec17d06a53a963f8872c9d471fcc38644cb890602a2264c4c908c2132a750c5590cce1ac23dcc7bb0f713a7e266850c825704ac097802e9d3b12a430c4e9b8d0e09e41a94e99895a032a74bc487081d3a561d1821d07953a4e34286111d230a042e24e8f86ae3a36180831285370ab414d83529d170d5c1e24e898b1e16da345c67d0d15) (ReplayFast.packedGroup 6 0x5841f48244a0e333047668e6320ee41d461e8039014a073c83880371b0541d666090771d9a398c01a9074a0ef06c405580a508ca005c02081a91b0606dc6e5507599823b34731907120e741bc052507187de33040de81cf1b96360c29b84e50de61dbc3d5905d0be61592836d06d1cdd41be0218e28a0db33040eb8e4701ce0fa4121506b8932402a834c4770c2541161269044a0cf115c29747c18f121f02832c1bb20a1418e285841e8d5711b435580c9059a0dfa830c24b005d3f8e0dd8fe2a0bf15243fa505d89ca101a81bd03706a5416e3da8602a0b307ec6e550579d4a14dc82b819e83473a9429b81a320af003c3795053807a414a82ac5b10d861802829c2a10121414608481a8a03b0f4c80e504f8b7e41363698e9ca09712942df8614a09330f4823c0510165060e16880c882f305e40c18352a08b169c821c5bb0b35410606d82d1095a032281fc051058602d281ec0510169402e1018d2c9fd714f42bc850b083610bc7c78e629fc7042409e4fa78552025a7d2c57d1f3f1a9c1dd837e9f17001c0594f83888210927bdc5bf08493db610187609ebf0a6415583529e9f129c03380c49e47080c2558f7a8b0f1ee42c34f09891a036c06480c505a2019c73884951cd13b1e02d8ec69da712647694ed1891e402a74fc3691e45204625488109d1712b47f14e898bd23e2a450c03b1e111fde2548fa48feb12a47ae47f3895a3d7a3f8c4a91f4d1f8634088a08fbf128c768457f893a15fa3eec6811d1116e634085b88b6f1a042db440187de1002202c3ef0809101e1f7840687ff0fbc1ff440387de100a286c6830a191a363418e9e8cfb19f434646cb8cfe1b2a366c67f0d991b1e33f86c68d9319fc364441f87e2107a20cc3f1083110761f8841c88370fc420d47db873e3a2a3ebc30b1f3d1ef62558fea8f7701847b6476d894a3d3a3b0c4a91f051d363b6874c8e571db439546f98ec21be239bc7610e6d1c863b087208e2b1d8438a475d8fe61d72008c7f300211e9e3dd87a68f3b1eec3ce478b8fae1ef23c4c7f70fb504163fb81048f0f1fdc3fa46f58fc21bd23bfc7e10efd1bce3f886f28de31fc437846438fbe190a3c2c7dd0c85117e3c4845e8f071e1c22f475d8f0a117a38bc78b08bd1bce3c1845e866b1d7419a41058e2e0412008c6f300211be637c80108deb1bd400846f18de20042772c1bd014e11940d44ead892e3ab2415c3f31055211e04e884690870fcc4214e9981423b920d5c0a10355069e05081a6835b02840d641af814206ba214c3f5085110861fa84208187027c0614e91813e3a62065c09f01950e0e1858382835302840d444db87ee136a055c09d015502b604e80ac814b0274052440d87e61032088c30f02210ca618483289d1f1a1c74845c58d0e1712336c66d1d1d109e1fa842688470fd4211459b87f2166a205c3f30815104e1f9841288230fcc208440f87e6103a128c30d04a1032604f80c8818b027c06240a9813a02a2053c09d014d031e25680c692530fcc4944ecf813a3b3a74bc3f31d2d40ee26e856ca073027c06d8067094e080c0625037863604ea81ac7710e0540ce31886eca063150c7c7453f8a8214fa817c441205b14542934f8f890a3e3a815c16502da09ac3ad50298a7a409e2518f2ca04b1184236856c8fa30b241a947b58f6a1f4279fc4ab1e7d408e2d285a90cb54086255853d1e7d407e25682d10c2940761f19012813703b422b809aa037011c12f50198e061c3403a80b302c207ac11f501380ba404a80bc3d3202b0b3c17d501181c24042809c05f06a53dd604e80e709123dd2792c3631e493b76242809d01ce3b72777ceef0511404604e848903ae00e4053500f80ea1c263b08708a01b121404e8edca01710c425b409b831e0abc04cc0990026026a804c3f3090a13dc025840ca00f1204263500588a214b2801c5171ea9400623b857c84cb0a9c1a9425d84ca006412e40c7813e019416980c69fff0fac1b483710275081e10383528a7f14fc32d4ffd88ae024a7fdc2b106a51d7e19a876d0ebd1cbe3f9872e9ff30dbc1f54ff78ffe1f9c3454ec58a5e179476285da9feb17942f185930b893d0e1f98485089e00fc7a14ff387e611fc2064feb813e15241068fea9fe3325c64381b519853fbe26e852e9ef30fcc025840e8f9f02847bc4459806e116c22c84e50aca10043d8c7b10f9e1dd27f6c53d0ad93fae0d4801f01893fa63148fca9fcf1154264481181ba3d7c23288109fcb016c01d80909fc71b5416a86169fc3072c10a438186160e027efc65b1f660fe423e4fdd8e82088a396c72d02461fc438c4fdb8b5a09827ecc1cf030a08fa3f4c19104891f0e3f487c29f131b4c7c44fd789a6196a7eac16102411f6e3ed86429fa716742d885dc9fa3008412f4fcf8042096a39dc7bb0e751c6e3578fbc80f71fcc38d407980f6000403c4fcd88a214ba7e5c4510991140e317847f1f9513ce28184f31f653f2e22384c09e6318bc7984fc98a3a15da38ec7e10e393f1e08181a29f8b1f9c3db4fc38e5a1fc43b74fc18f6e1e8e3f487a29f7f09d416c437f86160dfa7dec6d31f77188c3724fb980b603347644fb78a7a15c27dac05b0072033404a47438ec21d0a7d9c5e90bce196a7c2c09f1f093ec61b483ea9f5f0fcc01f844d081d3eb618d83529f57167418882629f53)) (q (ReplayFast.packedGroup 6 0x15da383d06f217a39a46608e6f091241bc04e84ab0a7a1e1438381cb041a06ac74c801f0056032c23e82d50bd20dfa383ce690a7a41bc2558f091c02452c7318c3d085e360c029803721d61c1c3a087010ef61c0c397807b198205a41f78dcb02060044091812109ce138484e8f9503d6060c723509d9b06372c08184ab2296398c01b8f091c022e0c5c3841d08361644285857903d6067c0b5853b0c861bf47464feb89ba10023c2cc3d00a6452c731842f1e1238046c1803721d61c043bd8e71092a106c285841d0b661c1c3a087030e5e01ec737906f198212ac3c28dcb039608347f547859cde14f483784ab1e1238046c18c3d02d2452c731803717062e1c081812309ce13842bc81eb044a067c29d85850f721e12837ccc120de42728a3c42b0fbd42a60f59046a13b30f469680511e1238046c181692296398c01b8cc122b639a41fa909d08c2122473784e522ba10ac85485bf0fbe008481f870d0e1e01ec3b8868f0252417403983110b3a0a1c8b2509da2b639a461e8d2d1e1238046c1914b1cc6427473784a322ba42a42df915b1cd20fd47848e01187a34b40288d83213a39bc8a58e6322ba10ac3ef80690a2a128c85485c30b6239c424c914722be372a8b2c2611c51457e2a484991e1238048ae842b006e2e145c485790aee07ac10786c3208e0d4c296870d0e260dcc3b887b520ba18042ce861d0bc945760288037206b43ac81a90c2a13b456c734915f22ba42728b1c3b9035945768af915b1cd230f46968cc1093245748a58e6308563c247008d8302d200dc08181ed208e1c3403d812309ba458628a8524a2bf30f46968f091c02360c660914322bb25fc6e5515b987a34b40288f091c02360c8a58e63006e3304217914321d6372c3818771218639bc2449158a18700dc8615159998225fe0e580ac92fb25dc4be841712fd455e255820d1f01455607180a8a2a7179c0c6515181a2391a8a7c123229b1c843c6418381a2060a8a5ccc108963a5c2d68e28a2931c543d95147820644328a2c7b50e2543f602890fca28700cc02890eb0e061c043978ea721f945060f69046a27f13dc89ec437081942ae1f8805703da0044855513b808a121c27b844b081944e60398311050e096a89bc4451ef544d622187dea26707ac8284ffb853a3fea898c19303020d4a3e8c0c50fa23b22897c36d065144b639087b2a2570ff447951298422084c1a947d1877a1f42893c1eb0b0144960e39123821206b2890c47d035a1aa41bf511f8a7a15aa88ec40d081e16940c6511b84aa00ba88cc4950f19445e031806506a5082e25580c4840f082c103479d8a7214ec275879d0f0944561368eef0fc1444e266850d09d61e6c3d051119f3e1602887c4ff0819443629b81ed20b2067a885c187202544260108260a20f3ecc760461b8c2e171c30d51058316440e0bd8352a20305bc3afc75f0f513bce0f580b2844700ec779416b82d6088c1ab8120a1ff01ac1a950fd83da3e5405950fb8206048a87cc109007613ec0c4813ca07740ec20050f78a1e136a87ac5b10bc13b060508ec0a1e70ee43eb50f182d22532877c4411cd143b60288074a1d705a403a50e98eba1c327bdc4a51ef5439e01c80e1014d43962e184268a57142c26e852aa1c7094c01750e1827619ec09e50df827604f433d8326a1bb107415e85b10c29436e1fa80670fbd43662ce8402a13b39c4252909ca1af0a6c2f150d5850e01da81fd03f1ce1434e12685bd0b354346014825ea19f0a8c2f2501ba0360ca285ac50b0835419620e80251d59051685a8074827f051400b813ea08307ec83241fd81b6410416880c7040207f447c829b07c60bea866c2a305ed432e0fb9064a01f403c3c050c9895a3e0226ac4d50a8e196a863c4e5024543162268092a187139420050c18a1614a285fc203208142f603390bb87ea11043ef503f893240fa85cc2031e9d42de062806306a51cce225840e88bf1ccc22f50b5a06a1002048c18f012142c6255857c831b13bc27e865a82fb06340be50a78ef61dba784ccc1214e3c22854c42b2115428685090489e1333047849072a0d701040a1500b808602927acc4650fe93c2666081cf1b0606c48548e6f2016116c78481eb20d608b48588e711d4a1eac7ac8ecd1cc53d662728f590ac93c2680590b51a5a3c2472350b5a016126473884971cd212342df90698c461fd43699068a0db1b4c2bb5049820606dc0cf500ba0da412480550af86a6056e0ab815b005d42b675380b2a0b31ccc38880b2a09341b4856905903d633048578e6307de1d7438690b501c2412285accc120da07ac8569059215e398c1f7878d0e6e42c483950b38eba1c3482350b1836206f40e78dcb1e8e360a857ccc1214e42ba82cc53720b142be7668cc0a15b42a473750ab8e1a02ca854ccc103ae122405590a781ce391a852c1d70912011405647c18b6e16843e050a38cee1422850cfc320b9427e33b85090caa16ba84ec42b0a2a426e2df8420a1331dbc84bc5370de51fa61a98f550fd13b062548ec0a12b12a423e5093889a1032848c061005d423e23b87f4a11b0384766508b8a2a1082844c62b210f0fa47d050858e1a02d2841c6f90f19420681a8402a0ff091483ec161024541c60c78098a0db391c8368cc101ce41c283dc3e920f318c415182fca0ef121c02280a6a0eb) (q (ReplayFast.packedGroup 6 0x6b41dc8041170a2e2472382a32176008403580691f5a096a058ce291c8e15540b581b11e1238046608511091239bc0dc8d8308ca06d46e5905103d63f9469680511ce21dbc75390470162126415e860c9ce333040b581b11e12380428884891cde06e46c18465036a372c8288109035a0ee402084871cc600d45c28b89080610042ce84dd0546097c12e813d04960db4881460d9ed639c22aace691c8e38a4660851100a605ac0d88f091c02122473781b91b0611940da8dcb20a207ac0848041090e398c01a8fe51a5a125c30690470aaa1c343ddc771080118361f7875d0de61c0c3b78fa88a233304306816b036214448a88ed68a233c24700816b1b0606cc6e5860d0f7606e47378543094e019c1fa8cc1013a11f40b581b1170a2e2422085108f77360c7848e011cd2014c3dd8e63085e00d487587030ee205ac0d98dcb037239bc2a190308c1b05ac0d88cc10c1a01040564f45806a125c21790471e8a100a306cd2d1e1238040b58d83036606e40b48dcb1cde3e0473483f50c1a1dc47fe8013228e3c24700816b0366372c0dc8e6f0a861eec7318035206306c481d4ffd82d606c40568cc08c1b0fd42a180510f76398c01a8cc1013a1c0c3868075085614542518577207e1084306847c9f0305ac7848e01037239bc0d98dcb02d234b402887bb1cc600d40d88497085e01d43808ea7208e07ac74c801722b11f3e10687ce908f011442347bb998201143dd910f1b051eee0b581b11e1238040d981b91b9640c47374717a0b61c5a0b5ce471f021eec660816b008203440524fe581a2402a354c37f0d5211f27e7c1891ff90e0635083809f032e245c287bb1f9e05ac660907309563e0410880cd1ff606247f24fcf8f7642f47e7517b892a1d728bcd0a708053f3e7348fcf1c8d45ae0b091658a1613742944fcf9c5233043dd80d122ca398c61e842f00a600d40b581dd1cde0fbc25581c31b9614dc02091790ede1de43798709092a01d403b8e7102c20a1c168916b1d9204e47e7517999821eec0688035095605ac0208b851712100c2ce82a304ba097c18d802122ef1f448bac211018945ae66087bb01a245947318c3d085e014c01a816b03ba39bc1f784ab0386372c29b8041170a2e243b787790de61c2424a80771ce20a1c0c180c705a20bcc109821106a63b241b4801f02814596660816b21670104243910e970f151c23e47bb8f7645945c3846508c605ac8598dcb021241440d683b9041206246608041013a2e145c4813b1c520c6c809906106a542ce8b590b28f7742cc386916502d634b46608b87091239bc0e18dcb0a6e33042438e6307de1eec73484970eb945ce02b8497016545c63bf8782a16745cc5c3916502d634b485980b3092e45c28b9cb8722ca34b402b91718f7639a28b2ccc1170e121c7318d2d02d6010461e805122ca1c3438787710d1e45c46e581c302123ea421791731cd1146628c8422a2e711940b581091982070c0d69051077208248b94fa9806a10047d48074a2e705ac5c28b890a2a42ec220806b06a6062c2964eb98a6a14cc01a842f083601d40a58eb8a2e345948b5c70d1a5a33045c384891cde14dc66084871cc60fbc230875d0932125c7388e690a2a110484d5165987a391c5c38d2d02d642cc82384971cd21264738805101620af47b550b39e1238040f691711b952e1e69691651cc62e1c8594fa989ba3ea25c3c16b22d6372c660804103862e1a8b8ccc122df070c0f587cea2d71644734849700ae45ac73785371e1238040f683ef21d202ca8b6c1890a5d3ae6200840308361074271858f1d7145a622b8098a16733040b580412166372c877c1c3015942ce69691651cc630f48b48e690a2a3c2470081ed22d639bc29b84a307de43bc21085bf1ce2126485950efa2d243ba8b5ccc102a205aa8b4cf091c0207b41f7816b1982125c823870d02a239bc8b3c5370eb9054629e8150a2cb33040b58041221f112c887513d889624a289bc4ff227941ce255870784263e020b5ce47198244dc244816b0e0e038c8398cc101c611942158039170a2e2415780950132007c0c99013041e06bc1db83af05e541ce6608f0903ce41ca5c3cb87014d43ce0d690f3035144de7238cc10e0e3b1e01c91548887110c2538061084a3b1c211513580c244da0b5c70702d639a42c8c06107ea44d20b5ccc10e0e05ac2c891571a59452e24481cb014d16463838cc10b222e1e0718e468b23125c02b914b1cc6360c660859108c211942448e6f21861dbc753877b0836142c5c38e711de61b4c2c04b87998216442448e6f2296398c6c190c30ede2e0e75386428dfb0d6c33e464385863ab22c8c707198200e4054416b82d634b4255870702d634b46608f81019a016c01c859102a63ff22c8ccc11f023ee41de80cd00b600e45c28b8908ae3fec04a416b9b06372c8a58e631e1238045c18b8702c707b424b8057020600dc85580b30e1a1c3c388807b0e5e1dc43bf874102d6067c20e841b0a7214ec2c8840109ce1e2432187a10dfa14340b18e8d024141be00990ba8e0f1c1c8a58e631b0641bc7848e01187a05a481a8e6907ea019c8a384e5006e430c8afc7750ef21c7c3848f959f2a048a81ac03700a610bc81a4511884a108c2de851122b715c42b686730d3a196a84ec4411ef53e5600380748f0b14f428a84290c1a) (ReplayFast.packedGroup 6 0x1e443b890c31b0201043c783ef0de614dc8778dc88aa3389c0218e29015a07746c044d19c8a37fc07391871c4d0cd625985510be905b60b381658fc21f1c3d3868c82a30544215816509a205b45aa8b591c9229546c1878f0f261dec3478eb882db05b406883351a2234bc021903514aa02b46718537038633d219ac0350806167c0298a550a620cd4380868f1d4e1dec3c98ead0836360c161850b20da39ca19ac3351c562ce459a8d83187a3ae219ac053006a01dc14390eb0802100c335859d0086097c0568249066a1e3c6c18d8517162e3c3ce81c31b990cd6029803500ea059c8758401080619ac1f7877b0de2107420d830722261a0475c416da30e38ac81a8a551ace14dc76b81c31b5d05960a88053006a0fbc215816d16aa2d646f88e49066a033c68e816514aa430c29885371ae636ec0e790b0866b00d41f78ed91ae6430c3b787790de61c2429b80751b7605848a3416d82a2014c01a83ef0856186407380d116062c1c7018d031f8205963b787790ee23a9c38487271d5a02cc03a816d02ca0afc19a4fc19c06463452a90c3008614dc6ad80ad0386368230cc053006a0fbc2159187231a1dbc3bc87731d4e1dec3848793083a106c03a8077096a3b44340816102960a1c1b1826d0c3a3f0484f8b030c323ab4059833585820cd284fc42b0ef6106c285841d0b62461c1fd8e630a52427c2ee518d9c5637948618e631acd461e02180a88c3318646814151885605448c384d180a600d43b787790ee61dec384841d083601d403b816702de13427f6c7c30f461e962db86410a19134613683ef0f0613442868fed0f49462e0b39112a30f00d42018053231617bc76841518a9a014c01a83ef085605446f881d7231a00d420084dd0ada14c452ac03508060fbc3ae8a550f22187c7684151806a0fbc215918f02a2461a8c7c54d00a610ac8c6c76f0ef21dcc3bd87090f26106c03a84b502963f0637984d10b123f04286518780a600d48c3918b8f1e1e4c3bd868f083a106c03a807704da0d8c0a5840123130a243a2879f0d19461e768803508021374201859d00a60fbc30f8a550eba14c42b681d70396356c6f28da100860a8c0819185a156097a52ac0530e061df403a8077083a0d8c88a41c1838229542478cbe94ab10ac52a51838d1e3ea252ac3ef149e294c65f8a551986360c8b1c7910f1e1e4c3b8877b0d1e43063ae8eb980a63ae252ac053006a15348b190eb00ea01dc63a816102ce0a1c27d90c10ee2100c200859d0cd629543c7877b2226106a52aca5114aa3b4430e853d0ad6177429486b90d66143c32d861f0b763312860c77d2182106a8b1c0530e021a3c3bd879308363b44285853d20da187c6624b85a2c641420e0ccb1170a070465f50738ee21d742a7840083a7036c1018244838310ac0e081d283fb189c0fe41d380a600d41f781d30226293c5298c9719861c9c3b88403080219ac26f90730f1e1e4c3bd868f083a106c03a80770b1e052c1b181730e461efc37f87e10a6a45ea839c4b51da2153c30e917b20e51c9e02980350e061df403a8077083a106c0a5836302e609b43938fed8e920a220e9c053006a325c63a8cc321861dbc3bc87730ef61c243c9841b00ea3b4428581610c3a0fa437785290dda1a6c76f41c1838213ec64b81d31fd9460629e8b88838310ac0e08c74a15316742d882870bb93d5e2a1856c8383014c01a83ef1eae1e443c787930ee21d743bd868f149e294c64b8403080214c420e807500ee167c2d084dd09c205b4136856d051207043a28c870a761bfa7abc0351da2187430f8f570ee217bc2015073a10e33127abc053006a1c0c386877d00ea106c0b0850b14aa294464b8cc507d207f47ab852918c215a47798240a07711dc2b6473b8e7641ca584c67d1e2e0f1239dc73b085602c481d844b1cc2014c24783f1161243ac6bf81511cca360c3c78ea70de614c429b8dc703861f3c82890a91a5143ae01990ea9613014c24787010d1e1dec3c9841b1da2360c2858e650a7a41b4584517f8a9245660e19050a207106c84bc50b20d9416e69684b48e7741cc81d905b089637f47318e42866b0cd439d909703e5416e82d903b01622e142258dfd1c86440c6bf5151832205fc1a951038066039c029842b22061e3c3c9868f00ea05848ac91511cca45f60eb80aaa2b30fc437951518a6e371c8a3c1bd03f608fa881ced10c3a0fa437686d31613187c7334619960a2c2430e861f1c0a12b406382d103063b240318ed505f60a6c2e883c10c3141b6254906ca15b42b438050b183f64142855c249002141ce2258c38a0b7112c730503f8956080c062503b889632f23adc3630eb540c61f48ffd83f6090a7d6c3e905f93e06856878e9e13160c0f684931c8e12d2738c7150f3139be29b8e698de61e3a731c0e71db1391e3c78ea7208d38a601980a901a202b469581b1092601448a190eb1b921a3c0e587931b0639aa700c1032155372e0f680b29b07160c25a4d2d8e121e62660c6d3095214f42bb4b8589262e1261ec77f0f252e262558578970b123c2488dff1cda391485f8d2a8ebf080c858460d8ebe14320b5c549035902c671480b1187a05ac0d88cc11c8e1556071900a8a23122405640b19c52330428884871cc602c42178e6902d606c47848e01091239bc0dc8d8308ca06d46e590510212)))) (q (q (ReplayFast.packedGroup 6 0x3de6248861f096d112622485ad1ef13aa63168ea8a58b10e40a850418a92410289fc485227d391e2498e471b053d5e2448f56a587430c0b9519b885e466a960c04509ee483295fc63301e94af62498d82a57712742635059a0b2412295cc63309914ade08481a6a0c30fd40359060a56b03a426352b38a2e15e2958c6950d614abe050809d1fe14ab633d8137225d2c0e0988b029d3f19ec09b8e9ea5570d9479c52a98ece1f9c79c528d874e4a32953c14b02e52c263328b08a54b01c414743b7876e0b5a951c26b05110c5633483149d1b199474652a186d24a7e33a8326a53b054c10a529b8542097a94cc6930d954a5e3b187fb0d914a563dc858aa5271fec36552918f0e1f92925c4992495284632f8a10a51f1af42b8528d8d321b2a945c49721b9420e33d81391e152c0e050809d16050ade15b90829607078c0f4813108f211a41b681d906522c0c33d856aa5131dcc3c14835906a20c40174ee583ee06f477280a7003e1184062528781ca132a79ec03b1e794a1636b82050af94a0e27d852ea50348ac3c7527f83c249c293ec2970b863ba293dc6b924c549e635f865aa4ef019c0175275862e0a9c12d519f81ba467a939c1c31dad1c1624180e9093a1c12938c043015949be32d8fb307f21342936c6bd03c212247db526b890603a476c52698b0612e2933c1550aed3abe0dc8eaea4cb019416c52638d66196a930c483098549160298431248a3b427c3c4ab04063e1a192c36d0649497e251908aa497492c05a525d8a2a4812838c0ed20e1496e030809497072e0c3c7525985a203446e45257802e02b292ac475005d494e1688dc8a4a339a4259405580aa07bc059524f83120262856d0ad00e949360f581610481451e16891469fa3004c7e8524b8e261ed43025249892a486a923c49300a212dc922cd2d00ed132e01c84caa48712240e591f483eb04340fa81a8a4830754052523f863a096a91ec0671ef548ee0e287cea4730a54125825aa46f00fc208523584da48c2919c3ad0d9948c62c785b89ed312b41688f68a45f07c4823522d8922187c25c522b892e48827bcc47f1ef148a624884b6a1bb015c753877b21ba02d218fc25f04ba093418f865aa44f0ddc3578398a44b120c0759186a44714dc0da819ea12700e42439092a34300d421984008e0f3ee438391a0a3d3112c27b91e8a4431dec7538057233602cc28591aca43f1204260521d893610ec261521b80a6107290cc4811e61485e062824500c601947aa521588a2195631784c88c931954324921508fe142290ac6550c92164c2078508a427033c85c47df87ea10dc3ef521186ee0af415d520f87ea1f7a52ac4391ef10cc61ac8a5482ef053c346417182ee0cc40b846c78d261b1a872c06b21c943fe03490fea41b121c2064f5783963d5a905c08b06e60652904c50b02c214a2903c51508821492902c53d094615da209c0450825480e028849320b7416c03a5201887645828ffc053085e01d28fec2a304b947ee1448f0d0cf938a618a87531c5113ae26684ea9c531f9471451f980a2124c823870b23b5449e3619126a3ef019c2538422a137129484d51f58072029a8f9c433096944260099108a3e3127426151ef987a12da8f6c047028200a413051eb892e466a8f4c4850815479e25080c4a3cb077c09f51e38cc619f28f0c48903c202b2782c309061e3c128efd08100e9477601a908123b5474609b91d0a3b710cc01a8074a3b3124c05a48058926014440280b4a3af188c2f2506b86120c3c83551d583b2474e35e856ea3a319ec19551cf892602da05cc057092e02e28e6c493096d472e01b8400a39312dc01b918c8dfb199437e47d38fce1f4a8e3c4570a59471624784b6a387124c69051c188ee11b48dfc6870d0a184a8dec05100ed46ee0348424a373011c09d51b788e611e41a2806d1ea546d68098096a367005c009815ea3630fd42c887df00ce03d27a0c49f1e8146be24886f29ec71b4c7b151ad83d615e28d5c03901c2024a8d4c2cb1da9469e8ca842d234b1e443b890c28ae7015c20e456f8ade11942b951a3877a0b628a1c1b322854686049809504ea44c28cfc4a1098546760f080aaa337015c20d51998a9207ec2bc50498a6e41223d9c7370f65465e20087b10ac146562168d82a327061c18cc3190275000600080b2a323014c20d518f87de39ba8c6c757080143f60b481b30206048c38c8ea71d4a43f28bec01312fd451e2568ec8a1df1984345469f8a9206aa13dc02f1ea609ec1a941758292086c0ba469d8d3a1a7c23e50b187561b2284fc2d50402032284ac42d09693f0624481d70ad938a6332867c9b93019c2538ec89b031a4c3644b398cce0d7c79d4b078726208a581c6751045295608e8172942b0e8c508c3610cfa3c5c1e3473b892612dc73880b48e4f03ac055461981ce02aa268c53d2129058e61e8ed082a310ac058873b02a230ec5e38163187e30b426887730f26123c6c18c1301ce15468c38c2089a3430c5f88e631826160c24784b50f1e430c5f8804107de1bcc29b90ef1805058e61681c11826308450a8a110086461c05680d10362072c0ee8bdd1806058c5f841c181ce45f20a8c1c102a21234247849109262e045bf8e451cda34ac31382d101a20324063821304220a6c1a983e505f5054621581511c8a13442a88e6b1b06) (ReplayFast.packedGroup 6 0x3e0c65a4355806a124425b87910ee2100c8d0866b0f261a3c3c7877b248a464497285b5099a052c0b782890e8a1d6436286fe854f106407f80c7178a3254524842706aa004c010806300ce32d41538f8505aa099486491950ec232e2864c0350f221dc4201859d04bd0d5606380c5054e427465a42a78bee2924247904506aa18741539195197214f47e9c6d320da3eec287927a854f00d43c8878f0ee21dec75b840324360a9c7e94355891e00d49228ed10f221e3c3b8877b1d6e100c90d835522293ee6247875c95af13743b891a08833106421393871f7200e406690c903d62d6c599927f16e602940ed81c915563f0c56b4fb9869e0d2c16c8fb8a70f293420c537f88ae178220cc419196e4dfc70f4fb989563ee29c2c0cd1f9f016c7e7536d830e4db27d3c03d08ae3e9a9c1c537235d4e068618d56a6ff115c1548fb4a6fb0c241868260a6ef12ac3834419884e4ddc20c537b88ae3ed2383c4570e0d4dde255845726ed4de60ed80a4a6ef00e4066805b013e1c1c4148f52a6eb187482644198832328a9b9cfb30c2d4dc61bb82baa6bb115c1114eb7949244a220cc2a9007a292402d8457012e025420c861f26ba32ea20cc2a900b6115c1118c73006e164465a848f1496291c21383ef262e1e443cb878f0ee21ed43bd91cb0806139c270859d0b3e3adc20c8cba9d6f0aa401e805b08ae025404b8a4926b91a5e0e281ac883317842d88059883a10643008059235e1a5c75b536f82a60d4a9b6c31b23713cbe22b8f2e9ecb1af47b243ff89ba0ffa99fc5750dd10a9601e82a5267d4dae014825aa3cb0c748f25345877e0ec43744427a68a109c9929367a6ca288c2178ba2a6cb10cc2168a1ea64b129c9924427a68a2dac34486870856016c213842d16cd431e0da803502d2040c86353118956083498881ae9e8f06cc7a353638a6e4d9a9a2d34516d210ac219842d26c642f450e53638b2229747da82a916814d1685e934526c64d929b4c31d03b60e629b3c1b50ac14d96619842f1ca94ce699c86b30d723cac7ab5355840e17049aa497f891225fa9b1c42b26a64d1465b536185aa084c748535f8f7216129aec4ab26ba3e1416a82d322614d76154805b042602fc9a09130a1eb43d4301535ba26214ba9acc29d0b82178a9abc1cd23a54d5610380bf1dd14d4e2558706a68b42f4219842d268a30c29a8c53724d24d3e8d7878ea69b122429e81e10ad94d2e38d856284cb0a5c1325349a4d24d1e82b878ea68b12ac21690bd08561c1c65a53438d8618129a0c5c11dd14cfe18d825aa67b04240e1813ca67704240e291b8a67312240e59330a60b152498253378b56196a8d1cf4f2346372299ac3b307d51c1e02d80cd00721c1a35fd3310ada1afc29f5333a6621ae429f53318ae215bc27c853ea24b150c892532f859a03241d982f8a237096488d50d1802e4342996c309061a098a995c29f0636097286ac04f21aa3f428bac06322e94ca61068e91003e06ba3e8c0650fa14c9e16680c8a64b1a1c34480670851080606d82cd0402030a7e1d0c31f864122991c3e326430ab417e415f8aea14a2083c0630422145c083817b02bd4c7e3438428a63b12548c8412182d243ac0038120a60f0a7c983531b832612ac02d80d722ed4c66187830b0359055e0ab815323714c5e21684b6a62b1f5c0d651c5885a4712989c20d1e9d4c4600f80c4a2670714899530f8856483a986c4ab04060322985c01b005a096a984c4ab01954c1e18b825ca60b04240d750b78cf20c9a47cc8f9216d4c0e344815d06a54c0634385dca5ff0c7412e4e01892e380288ec44b223944360da910ca14300dc850517d891245f28cac48f2329477621991dc942b197c50a478589461e12834c4a920d13b4e24a8ed29d77115475d430180660c028cdc49723354ad624192b4a5fb198433e50fd806643f28c9c03b232546de1a191b6820b0c1c082505d806e417221ac47f08693a361ad8e8ca47300f491c4ee5819e3b9297dc3a525314be607392408ae7125c2b9519d89124672887c049221d1c9e2418726a13f12b484f50f78a8a43da0c1c4ad030544de0249136a5ef07ec82f527f891249fa841c38d21054a861c792a0a41b01149064413890e104a8e8c36d23a12c1e33a8b06a08b179c82247578eae12da80dd01b04b94bd621584c89d63018421f8eb08eaf1d5c20152f388ae17927f3c0f11fcd43e60e390f8a5e30ec416f52ef85520262976c43b093613027e7c03b1f9d3aee0788eba8633062c18c4eb1807a3ac2793cf270c254a6e01e929a83f307e41e98242a47f011c91f46f989260fbc183830500a210cc01a84b70df21e62975c487230d0c06183830125d305a40904f7d838e3df2973c4871f5d4b9602991daa34b46946c152e3891e10c490d52e18eae12ca0d3c1bf06f207e40d352df83f615240df81a89d6303c4758521d89024872831c5b120c615e2797d131012d035602d80d51e5d4b7624d8422a5b7128c23e52d9835211b4062519f88a2467a80cc05120314b5e096802ea5ab145481052d38a2a110484d52d180ce4272967c45109893e761fb8f9ca59b070c965c1091f513e5606891469e37160c219803509ca05a40dc8f1b0e121c847ca52c988963dfa87dc1c30f9d422e0d990fa886b126c21a84c4a0ab128c28a908b20aa15ea963c0670fbd)) (q (ReplayFast.packedGroup 6 0x10ac219842d019e4a2406a9213186108fe2d88716818f041c30880c7047d25d62728974818f033c94480c6a2c713748d0509f839e0292063c0c7019e12ac101903f261a019416c83bf0afa11940544b738026005c06781f7037a4b623f4c3b10dd9031e0679289040647bc067909f018e3b947bb92e100c62dcc03387e907de2d94569848f0a6e1d743be916325c54da63c9833496e7033c5b98b6f0fd14b86067903ea5ab14c43ae52c38a6e13940db85609edb073c09e423f820e18449618f6d186e08fc0218c1e847f033c1f78ee51eee300461a93830ede430c5f78185039e080c11f4f6d820e3db430852c3819e427c0638f6d141a283c8a880cf040608fc0ea8c2ca513004c81f51ef8d121a142bd51ed839e091a8f2d289218541a68a891751f313db601c845701a9184608383fb0c2210cc7b650219ff605f404c4f6d8856436c7918eec8c23041c8f28f6d197240842468491091e32ec65a80670c2140865248a4d2042187430f8cbb04061b4c834857b0dda17048015021a04232ec25b83ef0f221e3c3b89383218632148208c72a04317dc01a84b70f221e3c3c987710ef61a3c96891a10806059465a4f6da3da408430f8f6d197547b624792d519694086810850b0a2a32d48f79190a3cb041c7918bc48f531ea439592c2a3730f847c4416580a605928b1c5b120d1184628a82030af610a430880ca82cb00d403b9191083a4b940a5816495531dc43bd91a122ca46423a8c3ef0eb91a7697090c2884f1af43774419853a115c0d0d3030a59041e2138419020e1a7470f8df71866458c72d84ab15aa35e487d8dc1036a02c401a8aa90ede1dd43bc8ea50ea21c240d05163a4fe02c28afc37103293bbe1f7877b1d721bca773cfb30b76184a0d0c537032e076c18e8ad124e2137423285650d5e4da41cd8377075e06841c181eb0d4e15f276fc1db1d170c7491f802923712dc624a86f296db1e9c0bb4ad5806a05a486184e50372457a568c31d03b6010c09f814302c200a403c8287247d2aa620184010b3a13747c14aa5a1863b9c86346ffa17a333a362c07500ee058414391ec8d3b041c65b44bb89e24e42153c4fb23c9041e20c8427054e041c25d8491091e3a2a25dc1070976378c37f83ef0d3a2a943c887712342388c71084e50c3e4d446b290fb1b591a7634e84b70c3e388a34ec6ff0f261a3c7c68d6502d24b9485e8e1c8977041c34e86c51bf637e430f84b707de1e443c787712706430c25d46c58dfe1b14552cd83096e187c72f46c5806a1e443c987710d1e100c2d0859f0d8a3b7c85e8aa521f61e443b891a10f1e0fbc3ae8aa9270636fc5688ad506a92aa65b68b710f3a370a552cd7b154a2aa41aa8d769dbf42f49cc46c58d8a3a2e85e8e588d3b1a7493f8df08d3b49fc34e84b70e7f187c725469d9f1a1bfc29e84890a9a12ac021803507de027c3c8879300f61dc434791a1080613742ce85a10b3e42f42b68f570ad606c434e93891afa35dc5528aa91a961e748bd46ff982230dc37f8c352726307a37fc4910c3e0fbc2c184b30f221e3c3b893832186300487d8bee8d8b00d43c8877108061e4c347878f0ef6014c90d92e500ee05b63f0826d02de3bba083c6c5020e4b4c0b64323857a3a720b6cde3064605b42478e1c82db05b46c18e2082db17dc0b64323813e12243b082130c4614f4836850f0d121b4c37286bd1fa60cdc1f58fa0820f4b4c36284ad020e37d424783231bf21bfc3be91912436142c2d886d320da11dc31186128dff0fbc3b8875d218614dc25dcd5921f6367a1aac3ef22c50c8e29e8afd16020d52083c4ad0dfe4e5c2478b6716ca395c2c18f1b1aee041c9cd873f0f2212ec30e90450da63ef437683c3273a15ec2be850f08ee151c35a8e8b0d823b7c1f58265064616ac0c591eca73b07ac1068227036a36fa9cdc48f1e3635dc01a87712342100c26e859d1f0639129cbc5f7272e47cc0b6c7930d1e4e643c883ef0eba05b46bb8e570a6e43ec6df416d806a1e443b884030bde05b29cccf1b02d24b9472b53978b062dcc5b790451f7a4e642a29396a7332dbc5b9906d0a1e4e5e35a8e488dff4e5c24786fea72f3e3429e939715562a9c1aa53978dfe14f40b492e50e021dec84b91908dff14f45b38b6506a91b169688c11183e30c45068a0f0dfe46543628c34a72b143c32d46ff9862123c3c883ef0eba14c49c98c35234a14dc5f786ff18014e4e93f8c2ca1931b4c86486e4a723042c87b538f83ba15b29c6c6230bb905b601a87910ee2100c8d087930d1e1e3c3bd848f248a4b948c8816d24353ea60e1810900a63ea29c5d0bd1d0948268c8920925c91e161fa8784a71305a4090807906220a1c130469d805a093423e869d0bd54e1e8228fbd0d6a49ee2a2926f8a1e41b2891d0c91f7944560219378a193122429e906d0a1e3f4e35986b924dd3e169698bf49f07010c7c147858f0a13427c1c1db063a3ade0a1802904c5045608a86f08dff08348ac46c58a7a0d568228fd28637070c89142a7949a328c2558419178a00d464a8a4b148e03fc21382a71976187c24884b70f221e5c3c787930ee21ed43bd868f2342100c26e859d0b3e1b14027806500ce476c03b90eb196a05841438c7324360d548f6860506360af475b8f848d8b124425b87970f6a292c5238ec9057a180c30285b106aa) (q (ReplayFast.packedGroup 6 0x45ae287850893f30a8c9fe4059a8ee520406b916b00b22ef24fac63120f20bdc270c2c91da9016601b80d713f227d4151842d1ef21e443cb878f0ee21ed4200840309ce13842ce859f00b216c4a0240598ef6187c24a83f100b145ae8b59476a2ef12ac8bb516b885a3de43c8878f0f261dc43bd868f23424c748b592e4971315241068b88a1ef043c87b5477a90251dc06b948d179151dea47948108625234a3b8c76a923112c9fe548fa90232642d6804b08961044277840f08ca522464f82a301ae2f042188a3d14720fc47bc878f2706097c8688c971902092c983831f22520dec0d7548d8546522e3189486a91316b48f454878b5a112c2f2548580a61e82a41c631084d42a6029842d0f221e3c3c987710ef61a3c20192e3215201daa40ccab01ae2f0c218805318e21e84649547f8896177aa3ec0cb05ca03122d4c48509ee16a2a3dc6d10cb551e600b90f6a72b18c437745a9a3d2447c2d485a50a4a1acc9ca547780a633243d0c61f21d634b49144105820a1e8428654758de21c048755473841a4c1237bc6f7282632aca38c0d100824de4058546f82121a5a37bd46f0dee504c6f546f7a826035c6138d6d085e05a401a8cab01a251c471e84ab0372139455290c31b6a1ddc3ba85492622083437b871f06ee032409182bd001a0aeaa38ccab01a24674058546fa82638c2a35c48328d551b60e48726a8d7114431984c4a8d3117c824546783921ef28d1c631234551961b28288a6f70fcc01f8f5281af4dec06b531b8d8615da06bd31b01ae016c778c2af1de14c6e06b803d148a290498d5175895645d29bdc2af26f54c6e15784572636026251aca3514660d4aa31c03d2849518664d858319a1517e22b85e2a8bb0abc8b4423d83ee08f293cc6b724f14fb634386450ca24fb2a2dc63128b3507c7fa545785923fd275bc31d008e3adaa2ac05121d54f9638f82a11fa20974829831127c9514e897825aa5bb1264856429f853e0a4c1a94f8b83da3e2c9114eb7880610042ce84dd1d6d41fe86187750e3e13947e1810303d641fa21fc061087e4b72a28c48f2129513e13d827f06a551369698c54a8970bd4a23c33b288d50dea1b8402a89318cc7f3524d80a21dbc3bc8ea70e124932a23c33905c140be0b0902ea16b42d42934f2d89363cb2a19d1bf2865487e812921ea88b07b4911544383124ceaa20d41916d950fe18e923f005250f60c4813aa49b43b4249924d0165473602891bd0926473405a82871d6550ee15e828705e9442e01d809522160262a1cd4251daa0bf2a1bc59d25e50c8e2d8832296db15cc8f591731d5a09c43ee8b6d0f8d3aee75d9435a83e017c7fa543386a6507417d9431876a185a927c457249d50be2ce942ea1bb125c25490dca83b0b2ca0e539d861e4e728b6c45722d950be31892f2a85b0714828542b879e404aa14c3df1f11509e15e9406a84b0c24186825aa84712ac10680c4a8430f7c83c541f8d0e178a213c3df084d50761678352a817018c1d9940aa82f100c200859d09ba505a803c0df0c661284803541b878215daa0ccead0bf615caa0bc047063a077c75b54158b3a4ed622893b4a827037c90a541185360bdaa05d3012815503e25092cea81b0a6c2f2540b84c24b6618492d8a75749d41a9412182d201e49d58120a8130f7c1cd54078c624feaa02c6310bb9084610894018da65002a01c20d1805500676a86eca68301949a053ff88824ff631885e4a7f70f7c17a426984d21bc29fcd2ff0ee243629fbce9d08ee170476a851720d947ee2a49026847b06fc11e43e38c620bea166c0db261a0b3410191ef207e019425583e291f30d948fd43e3a2a223e41f181d2a7eb1ed43cb8f78a7e7189c17b53f183f6409a578caef15e20d4a9f7c7750e3e04a29f6c5af0bc14fae9e080b0a25f19e489753e99fa242ea9f3c59d21a1426684c90c28a3743fc28d8428a7cb058409450ad80a242b29f1c6851d394d3e9a78f78a7c300a400c8142a62b005c98a53dfa176339a9eec51703fe15ea9edc2bd05e54f661ee82fca7ab1a1437653c7a1fe483a8ddc631094a16fc9ea91bb278e0a6a9ebc1f505354f0e36193c2a7ab18c49e453d3a2a214b29e8c61f09ba46368c684b6a4b71f5c7cf86ea888b111492d53cfa78a19c42f253cd8b5619d412e53cb89ba1eea9e4c5bf0bc54f1e16786d51d394f162f285e30b2616ba9e1c5b10c0d4f0631893bf81e63f2a263c46b08c6131a9dec5a70cb54eee0c593b98a0214ba795c4f91e554ede33f86810c014ed631785e4a6770c7499d53b387a24ec636b86eca75f016c06c8eaaa75b4c945d553298a924ca23e7c1c70f9d4eae14393a9862209728e9c1df23a51e7629b879ca74f115c75553a583123e9a9d1c3af07130e243eb53a18b3a176a08ac11500e94e7e1fc824d005d4e2622b9388a73b0c240a0539b8a2e471a9ccd33f0a4946ce28b91b2a72f19c42d753939e721fe436453918856436a301c4910c054a0e0c49282a71316748eb52d986d20d4a944c2a923ad490628585249d5700f475551a38b3a1792850c53721413b96021924096e7019c25384251b920a048d140d5807a035238bcb731dc9041e29e87f0818f041c38b80cf2512041c38b80cf018e49040584feb8ede3faa8f2c53707de479238bc0c7196d184625582030195031e0838611018e) (ReplayFast.packedGroup 6 0x297453085a895b30af4302472d8e5a412254ec12100b24b1c6674a538cf2196a527c631149e013c0328073050e3fd2527c0cb28fa515a2d4c44b0b511bfe963812180b2048437f49dfa17a310a37fc0d7217a2f2a090c55300b242f4663861f092210cc01a84b718f232a43c88f1b0ee233448d0840309ba167409081b3197e4d5c64541218c3e124425b87930d1e1e4403d81208aa7016437f41058b3a0a8c9ff405981ae0164055810501a201049bc8c13020a0164859810500b201040689379015637942a98431020a016402080d126f23b3c05583f1082a17dc7f2918703861184701900f0b3a37f46d0803514a6100a2a9c553020b035c0558bc10156041402c8c970d3a324a082c105015601644ef8a4f192d294e9c1876e949f10c430f849507e2326464f803519260a8c97f859d08061ddc3b787730f964da45b849df815601644ef81df149e324a4efc0ab192d041664e80ab820a034476680aa8f9f4e0c3c740ab820a016405587cf008203449bc849507e2035c4ef842d1871277e30f804101a24de406b89df0b0612cc3c7938321f6300a4efc04101a24de476780d7187d1f3e2a981058156016408280d7154216b45e141058156035c5e480ab0f9e041402c80d7179e2f1c8ca879107e245ec29b923b177d0ffe2ce83fe8f9f02ac02c87cf01ae2f0a3e7ca5301ae2f1a082c0d7179902ae08280592166041402c804101a24de405587cf1c4a0344767804126f212541f88fe50386187c73293511b8d1f3e0828553a8e20162082c0590f9e2a740828ad90d3a10c47bc87910f920fc427f844b154216748bd84310c3e17d465685530c62277a59ac5ad15412b6655085ad19492a8602484ff08961042082c105153b016405587cf08623de43c783f1197a329c5298ccb270648ec64449f5808e0a8c18e89f48f9f02ac02c80b10f9e32aa529c1df149f0c7402384fb054627d60a18029247d1f3e664869d854616b497f4105a27a0162055c05901560414153c0d1029b01049bc410581560164082814d054e10bc24a83f1195a360c3c8878f0f261d7434787710ef64b8c3408495147e3ae2153c49507e20a9c3b786f30a623d92153d1a109ba474a0a6c035085e3de415193f90f21041602c80ab292a0a9c01a842f00a6044c24a83f119aa0a8c91f92ff04921674201876f0ef61bcc378931d0a6614dc0a68104854f00d421794170ef21c2401a842f00a601d40b082a6815710bc02c849507e21a740688ecf016202ac7158d830f221e3c3c987710eba1dec34792e30d022cd475c40ab81a23b3c2178113092a0fc47f281c30156360c3c887970f1e1e4c30f93510ee21d743da877b0d1e4edc56c8eb8815700d45c78b8b1b9a3de43c8877101561d7234ec69d016210bc24a8cc3149e294c3dec3551ef11e762a48fa526091a7602c869d01611bde15194248d3b044c3e78035085e0fc47bc8791149e294c643877122f602ae8d084030b42167c3ce4059815627d406b8c0f0dee02ac4fa805901a2355c34e8ecd1bcd1a7621880d107e21a746f690c30ede1dec8d79383263a14c46ce850b095652043de469da33a3792055c05913ea02ac37b80d70d3a2a842188a9c9543035c02c86f713ea02ac0688aa10d3a528a550c0d70d3a187c2d98a9d81a2035c7668c228d3b1a745f6861f092a3b443c8878f0f2635bc54e8aa10ee21a3c777469d885a187c24a85b30d3a30a22d9c0531da234b487540ab93ea1bdc02c80d7015610b42188bf2815701644fa80ab0b652fce89d8c228b6703448ce80d7184102ae02c86f713ea2fcc06884890b6602aaa50c59d050e50122d9cf790f1e1dec97185b3092a187c3cb87b5276e1e4406881cb2942528e7668d68a9431dc41f880352342100c6a48a9d0b422fe63ce875c97e7521437b49f597e60164068918709123f944fa94a31fca07246ad49f580b2010c151942517e6034406b8bf9141227d25fcc6f700b2010c151942517e603449758bf929422c444fa54a1886203448c3848908ca11847f290c30ede1dec98e850b2902528a5fcc05917e603448c384891fca528c068918709123f940e48e0297e7016406891870912119423092eb1fca1bdc06b94a1294a12541f88bf317f210b430f858309661e3c3bd938317d25204a11850b009e106aa52c6f70862528402c80d1230e1224232846125d63f9424a83f10c3e3de43c8878f0f261dec34792e3263a16d428594a51b1a4d44a408d4ea94b1dc402980352342476c922816f02ce4622a50c05901a2461c2448fe525d61bdc06b949f294210b4a5181c91871528602c80d10dee461c244949f1fca125430f94a1294750840f354a181a2461c24492eb1fca035c0e48c39187e1a762c1869ca01f0a8c807549f80a610c43d0549d88564b02a4dc0d11d9952662bb86a32239477e26e920c8def477c02c80d11d9a1bdaa4bc4dd08964832a4ac3fb0ded27d68ba82a313e9477e02c80d123bd52060e4820d22224c428efd4210161403e04f8fd121a24e7c7648e8f2809016602c80d7179a31ec0198053193a05a4a40949529123324217900f0b3a477a807d481292a0164a448cc901ae2f342178c9d0546035c5e68c7b02d200cc02994050b62403c924549580b231ec06b8bcd193a3354a4a903519915256a469480a92708342be548f88564022a3bc50b0a59))))) (q (q (q (ReplayFast.packedGroup 6 0x65c10a81990cd11bde020895283bb010c37b419983da195c326830b061206648ce81e124fe3e3442383950b5e0bc40ee81b3153d07764c785ef13210666244819901c6461c59b419983da124c4b48a1300a2411c386870f0d1e06644c281dd155a05a48a191db08564b045bd4985942607b419b83451f1a2ab40ca8169130906660d98199155a1d7457e83ef0a0a2dea4b4c1ed0616284c823870d0e5e25a44c681b31f1a2ab24b4c1b103ba06740818aac8cd319a4528494f8f1e48b2334c341068a065c10a81ed092612bc185894f0cd203dc4fb881312d2411c0cc90e88cd306cc3348a30929f253c1a08345032e08540f684af12b629ec07b494f86820d140cb821503da12bc19b81df146229ec07b89f7032a05a44a74a7b8156290253bcea71d4a3e2a4c4c30b061e2622514c1eb06160c3c4c48a32940f411c8b98a0714b928762a49318940f16444fb492983d624a24c5c583006a29dc54b92bd240601043c881610ee2458c9ce497586160c3c0f581ed13122b724aac98b016524a6185830f13122bb2403c045227d144603c80bd0a2228e232cc4a91f45144653d8493100e2c3432c8a07086624a454d89550a222c8c861876f0ee61e4c7bc8b2725a612a458a91b7244125560218af48a2314440f08b0492a70774782492986160c2458281db07be0e5232cc0e3007219649bc8b048cb32c3404e8039171e2c5421680e30c9a196454d845712522c8c284897492534674582480787e602740228f5306860d1415b806d086e3dfc57a47298a62409a15bc0e31d99045e18683091fb502ae150946280f302f403c80ab095e28e40689147164e016485d8b14815701e451c8079017a12bc0338b1500b22c9c16880d10c4e433457a4079817a045c15b92c700f21ca42188a5c80f3035c257830b06120c3c4a9804900f228a450e9473140613fc0a080ab144a24a429e852120d902ae24783f11cde360a03cc95314ba01241868309061e13fc0a08161015601e41438fdb148102ae25780ab14de123c380868f0ef61e4c6c1880714d5254e52e8729095e02ac0298a3114de43ac16887010d1e1dec3c992e31da216c49ba472981ae27da15bc117017a035c15b90bd0d8a295c52e89f701ae0d1419b8195091e014c51890eb0e061c043b8877b2342459420d46c58d8a28642188b928d8b10cc39442b7822e02f452b82b701ae12bc85e89f71b9a29740558a6f09f6014c01a8309100e1df43c087710e12100c2ce86c51481201e029848f0a7a440a15bc4af024229ac52b858306860d0419b834506160fbca398a3514de14dc9688a5d091e39a484a4117817a0c2c06882b705a2060c8a38dc903d6004c08b8807154e254c55a8a971562254455f919d1559254e767937915b62dfc5bd8b8d12a3123c8ca81b5268d0d561aa9194900f526c05e4117817a034476680d7068a0cdc089819501a20adc8a3804f05a237241858aa7022e287450c848f085a4694512919d1425045e185803302d2201c4aa8951022e2b745c9810308620ae4a3a4117861605a44aa88070612254c019843323b61c0c3b891cb022e0ae400842b781a20c2c55382b703d642f406884af14522b040558ae317222ad45bf919d174e3b3478d8b92972312447678ba70c3e1bfa560c4af14520d0c1a08337068a2bc45d684311582010475c4ac194522eb402980d1158243ac381872f172241248ce8eee856f034406b84af06860d0419b834506163d3c51482b715e22eb41f8848f0862014c25580c500263ae40ca8e03158205a487589550e06066c3ae4eb981a24de475c42b781a23d3c257849101562b8c25580c5009e3b147a78a2901ae0cdc1a2830b032a380c55a803302d2040c403895503360ada777cbb701562e9a701cf4f1452035c19b8345032a253c0b48e029d8b034402081831e9e4de45bf8eb981562e42514c0d7145202ac50e4e03958202ac55a4dcd8856035c25789f70862297491e812114dd2e3e186830f07ea42425c5c1cb171519a627d866895fb07748354aa78a924c424c5c1eb131315240d74959839a2e2a334c03b03124e72030c0611e7902f605e8a488aa719a495840bd96ae02f457e8337068a154c0f08ecf09122e2c55391f515a628340ca81b321e1154e05e8553222a2cba2a9cafd16de160c05e864d0cb22a9c2a9895916be1424272897892b32bf400a830d061e0fcc83b8045005e07240278ad30206016c54184932219154e55380bd15fa0cdc1a28a0d032a05a44ac40bd95fa00542578337061a0d14185830f16ae154c5b7858314922e3c07e8a0d1b9a2a9c0ca8f1b02d22d7c4c58859008a00bc05e82b5131137360ed906b09fe031c5af4b8f86120c3c01c8b8f03b650f25c7c0cd1506124c01c8b6f0b0600545538b8f009e2fcc5698da1820644325f9c54903924c625c7caa716de193432c937b1ea62d7c28484e5121d2e2e2a193188aa72d5c257926d0aa52a760f08489251d154e07d80ff018e3d0c5af412180b2035c0908553217a2a7455085ad19512a765e5861f0922331c2198035096e32a43c882a30ee2100c2ce92ff197d293e36b8ec48dff06d49a44697801646ba2d4c10906f61a5a090c05901ae1bfc5e586ff153a048402c84ab18f216a46689461037205a430f849124d21e643a1822503d61e4c347803314c217dc2258a4e8b53) (ReplayFast.packedGroup 6 0x47c61fa849b08f920062fe86c90c421f5440051ed9dc20dfc084854b2121474e1a3833905651aa62a491590636083c56086a8a31f124c56e92bca2e3124c8c784b682cb124c1f786f3006a124c1f787010ede4684201917102c9471e28a8185088214b28dbd1731ce251428cfc549260a50b47d251838ee2460a8bdd1af129d45962a493f0a2c711fc22391f0a2b70114898c7d3090e12a45c3512180a63732881c4772515400624e84c088df11bc80050f188ca2e1a763c099012a017c8984b8787e62e1c88e47d388ce3b1a16ac2d51d210f3625892ab0fa618821e4c36b253d0cb61e6832d079119963328e28a1cf121c06691f483f32a5c0fc44439452110a14bc297268143360e18846a18b0fc48bd4f3b81a63cea5c2c1d513152ac60848b848cdf19bc55850a9890247c2083c205020d425622a93ae963b01e458e50918142448218fd37d063d41fe23b915aa0eb1274798506b9fba02c2833c1f701b63d3a26ac4d50a5940b621b818509fe40b2832c5ad1055416e028902b8586476280ac3e9030a47b27e0c53d1f812db6753877b16d9403e0f68f80a01b15240f581a89f03124c0288f8123e53fce02b86d309523fbe30b8613057a16c48324fdd81d648527edc4650af1180e30f860296e30fc45b84fb98876436a7b1c4a91ec53e8e6dd80d719e93e5e070818f1ecb115c9774f5d889e3dfa56ec79115ba1e3a7a8ced520293cf61d4902a9e7703440634f058c3e10cc777c2c30e7534b625b8d2d21d93b5e22585e29d8f17a488e4ec58d5e3ae61f493949d47073c8054e69a28e018c1688627265e5042701c44123753736247843120b5321e22a8ebe976f10bc9454bad8a16471a58ac5bf162a412a5d3c49f1e612c5617285e28093012458a4b9b88fe3e5a5c8c481233d2e3e21e8f40971b3f743884b7f888e4b025b9c03f218903be07784550ca92d2601b907e968300948f54b278042006404a4b23877a0b7a58ac44709fe3fca582c543038e15b22d4c54b0b512bf6067900c95eb06f4873411580660452578c59303192bbe06380f895db152405083f525b52b8e75182ba95bb1cbc7538f8a95b7076c76b4acd8a7a41b4369850f1fa61b9254fc7df002644fa279c09d241a13cc54f4ac1839249c255fc05b26112ad60f6917295630d6479d4aad998631d40db8c86953f0fcc24284d09537120c95d4a9781ce46720acc4d902b204420fcc1cb0a8612247ba80e70ae207e498a4a7f80f22e5a0b1c16325c513568a8820509aa409a08bc04b0546045a53dc1eb0fe929de03384a70849067e397819e93131524185830f131128ce22093c89453027c186830f07ea49da512c18f0a5d281e9688b7294073fbc200471b8e3615924ffc18f20cd264606b80c693170c2c184898a931f3a9c38480b323b607ac83a498d82c214b24c5c3dd072926260fd81ae92eb28b40f68a2881130224040802e92d33a4c2f14955806a42a2494c583006e4694272845b232d204e24791a68b6700e418683091ea1144621885b283330fc47dc40bd886243aa03cc0bd00f20664288473d813a26320ccc199145a077453f46f7813a0fcc0228f5288bf13fc90642278b0648b20ccc199044e027437b845f00722e3c055873d00ae2d0239ec4931d4e02cc0f580ab13122b3222fc6f71d4e117c0cc84930e7a289449490468e7b0664113845f10261bdc249873d039225540288a1292ab3a9c185830f12a91cf60cc82270dee3a9c04e849306860d0419b83451406014405a873d15ba0fcc0228f5300da4b4c1618af0902728745768a03108e2b7439ecf1b0866262a37bc45f044e0664249873d0f1e1eac37b8813143a2bb4501858323e6211c56e481390262bb40e48b8c9027160c95e8813140648b42188aef25a62b8a409d2bd0856160c0d8830b061e070c0e48813241a13742b08531035e07ac1128a1302d22ab2409c5830926204c55891f313fd204e2c1881312ea3abc50c48139e36284a37bc78f0ede117c113809d033200e45c786f7143a070c0e482b7102625a455a9195156125a62498b7b234e2dfa409c30d06122e9c55f8b9b006e10b4201859d055e09845a446f7813a00e45c780e315da2b8c8ca8ecd15b9117e113819906820d145c584890dee085454b845f0e02204c7638a0290272e2c028816921d6476c21592c115b9117e5c586f7152e124c753877b0a7a117c5018051016a409c571843125c616cc91585fb09522bba22fcb8b013a00e45c78ae30c861d845774227833228cc5148a1d044e07345284227943a06c4535858308be1c4475387410f1e089c91683c31f1229ba22fc493140d0666249819908be29ac0da853714ee160c3c787ab245a158c38d8a6e88bf0d041a28197042a07b42498813020625a429b910d2446002c22f4969813a07b424989691d4e45048b98a25174e263601c8b8e92d31c044b48a2501562d224b4c05102d2450c87e91db085613749068b9a902702740f68493061a0c3c4b480e300722054409802f009e02cc3868985157e4de45c649858926459a4b4c969157e254c4ff496983da124c0208969144a160c0da853714ee1cf43d582250ac2058426e939c92d301040f68493208e3a9c3c7895312d23de45db84a925a646dc7ae4969886642cc5cd4953892607b4823870d00a214dc334d10d001e1d720ccc341068a)) (q (ReplayFast.packedGroup 6 0x9ce13b827282cb09d405f8b2280c310ac8ef4015802a01846f88165016249ac658416588864b1472180611be2005425782ab238e391200acd7306aa02c400a844300c237c45ad8b57258a390c1558e4502ca3924503c53d088246b20b2cd1d0926110c616805100c237c42728164802b0d5400a80611be242e47228443055648f47214443888632c23a8c18f22d1132e04e915a8887110c98a8e42888701846f89221002a132c0588443085a4942221c0b100c237c48088e4924a2124c0308df1002a110c6b98ed92082119c6dd85370ea21e4498b873f092618747f944438926430c3b787731d4e1dec3c991731d5a47ac2b9931703d6142c2fd857b0da6392a030c21700c239245038e451f9e390c22180b1196240349888d1ca01b3f3c7218a071c8a110c1558cb1201a2d6c5ab9352a01b110c7e78e43140e391422b82aa9f9f281c0308e49090a3d0c7e7844702a13f3e0308e49258232c2503c0611c924c2480680611c92005490e9057002a0184724921d016210cc6588ecf1ae605a401a92db215a450c0f591fb1b75110e03084df1c91018603080b106ab005490a406180c2347425792c51c86085c00a844306aa391493b8a06888732c40308d1d258a390c00a80391f9e49642218d73234e391298ac0151d99201e403845e80c3018472192c5802a48f67668cb080c3124c0308d73234e3c6c722900d8b2230b2030c49300c23914806919480c3124c2c18015201a47cc95e8c2d08560182806c0150f221e3c3978ea71f1632c46dd8505808211be0e180a4802b48f42378cb101ca02c40668d1d092603846f885051c920054721842d232a469c8c7878f1ae636ec75381c3021240348b9524d8e86089291ece450b2211ba7bdcffb23690056237801501620394658401588de00543c78ea70f221cbc7bd8d1d07e614147248b5b16ae124c65880e1090e424c6f884ef09fa3e2c6dd8591220e39143218e4a802b11bc00a8df101c232c200accb1002a3dec68e846f0a0a39245ad8b5701ca02c4249926922b61cfa7bdc46f019a32c2237ccb108de02c47b6c48320e911be616846f1c863db472584af055639147bd90bd01f93dee2828e490922033c68e805102ca13948e38d729edb11bc72184af05563914616923d0a0a39240638d1d01fa0144249816509ba13947bd8d73003e004c0c28f6c88df30b492680b108de391421883f10a0a39249628e4b1ef21e3c9c188471b76070c0de8d73290a37c2962c09d16b62d5c8ad446f96b648f474b8b57241a49342779023090e0fcc04e84a30a8e11f4351884721b611bc11580fca49b121c83a523d88a249da403c487088e4b12282ccb1249a390c4038e45293a42946f893151c9648f42828d72a62b32c426f924d1c86201c2448b5b16ae13cc2278150a47b493472184df0162521491e4807996249344038e428a0b14f42448504a49b137c0588cb1249a03840668d1d24a24c466f892db091202745ad8b57085a3e346b9803726224c5c30e8acd0e7d4c463c8878f0ee23a9c2008ab509ba3d5c6dd524d99624c446f88fc1262237c46168cb1019e34740eb84df0556391401a80b1086613748d0924d046640a2988c4df1962085c79d80fca6132a7c72151ed88ca47b296dc4af0926415a95dc0c701f549de220844b1c8a0aac72151ad8a2a46b48135259891e49462c88e44a47b3d0c61652219e4634728d6c205203941c675386f3016614c48d64b59892e47ac7f9850b16ab11dc83645058a0a4e3a26fc49d24310aae1aa8c2d055602c424780351c92085c217805307e2137c83987030efa01d48c881610a1614a426e80c702c91ea62a7875c89bf123c01a842f00a651446e687910f1e1e4c3b8877b0d1e10048c8807709be052c1b187a90a190d56058848f185a2d645aa8df120e20d547245071985a0aae65880b1085e3e346b982ab239613747e08f571be236ec8a19057818e3472155c53d091e10bc02983f10ede1de43b987090f2643ac6f88f871a3a48ac25482aa9fdf015c24b8feea03b43949e94985892607b488680b3001e261438650038c463e24296935920053d7e9698c3a84e709cc0174f078bfa0eac5a4c67d0ff21b3253bc2a9249d284e33d8262896712cc9128c20896703442598c3b14ee30e49758c20896702c478380d100ce3d3ca4d8c3907de284c98781eb1e0e0344610900b230e12cc0d884890f1e30fc82b940294ef3f7453b87730f260fc40588f07085a284c61084b39e0e0344805918708c212245a48c3f096614dc2c18c03037a304a53bc3f101a248840588f07085a284c610900b230e122461f90c30a6e2fc40e18c029427034450980b114ee30ec610918725d611842448c39169230fc21692510b060b346094a77984203446e482bd1d9a30e40338f9518821bcc3b7875d0f9a402c8c38489187e180c30f85b114ee10ac92890c30b062fc40e78c129e0f12442478c4124b230ea5a4ca171426187c7348c408e5306dc5a4416587de10cc8d0876f0ee61e4c15585f725ee34746dd92d30a6e059472242ab896e1dec7538d1d016607ac72594191c8a1ca437942998a7a14549079027240a06860348f0681db063c83882ab053203b410281a081db41c40c780ed23de091480e83d3012646cc7af52238dae0ef42be503b88ce40ea910c0eb094251aa128c59504a1) (q (ReplayFast.packedGroup 6 0x8dc1298325026a2d6c139940484a708dc0608471025a020c231846904960fa41744237859214843eb823708e204b412982310b1d0ba61b682ab005e0c9401e819484ff166422085c484a70304231846906da11c4096808306aa118418480d704a63b2411d82ed05e206547b882ab1daa09f42ee42538182118c234836d08e204b4041835505d20b8c6f885dc81070b2429080c108ca118404180651c8615da041c0c108ce118404183b105d209fc26691bf05c1020e11b84db04a6020c956895c89b7030423282c90a4211843eb823708e204b426d82310af1136e16480c10a42119423080bb0af113361d8827f25b1094e16480c1046e4ab417684db05464a842b7844b08a2122a096c36d025a192a118c2311b75030606082c90a420db4193864506123b541ea90b70c9e08dc04192ad0536501477f8b5b09d6222a060c23701064ab426680c1054613aa060c54b0c9e06143eb812d046e36ec04f80c106da0c24155835504a6092c76a86312601152e060864f05921484266812d046e020c95682a309d6152c40c82ab0496163a2a5c2e705d237c42ee880b22350306151864f030a04b409a82370fae152c17382e904fe50e48f780c11b75152e9568083046e1f5c3278189030a0b24290812d0a96257431c80bb1b7518e622880f700ca163e721857a89d721ac43e84eb0cc637c447c826d110913ae437886b185a21f2266c64f046e020c3eb92ad135e269c4188e43137e133431c866b0cce26d44de8257133613ac96c86e30d0e4a344dd89b90ffe17e413687c30b6d13ae4d383b1056a268a266c23701060b2429089b11062390c4df87d7134e4ab44d784cd0766264c0bb87a710064a32266c0830fae08dc16489a71062390c4df8699136614844d88303255a26bc2668683111622240c2812d02260db496c8687251a26e43fe87ff0f361e243d184eb0b1e05dc2ac89b5132626f41aa82571b76030437180bb05ed20c604187d7046e0b244d3888b11124ab44d78521136226cc0c2812d0226092c15580651b76264c0a781770f4e200c94689bf0dbe26f43338559222508de23882c9046e04c40f3883103c60c94244808d230d20c61b68d1c8a9749c41928135015911c605087d706da0c24327812d02624adc89281ad04620ecc6dd84730a9611c476a829b00ca2d6c1aa940488e318c4322868508e1193e164836d07d2207a041c6310105136e80580a5026a0c92103c24b04bd020e41882070cf2136c3278685010611c636086e481070db44188207216e19e419484db069e04b423881b105924ab47c69025207646fc1f4853f2236020c2288441164601b229fc46308e615b226dc30906da20c410390b70b4e19e441d853f065204b416481b1255a14842b784db24c520ee1b68831040e19e4194812d216e096423881b105921f5c41d808d088221a41a38d73015a0344231806d223521a6164883106da081c85b8679065220ec046823b0a421f5c09681b11c92096423892d91db202b4068846108ca36ec2bc483b825a06c43eb81851c9520c60d887d7255a0db418482ed05460f241928327026a19142b780a51ae60a6a103c5dd260211c40d882c90fae0db46f882f7047602340ca8451088204d44188207015a0344230846308ce2d6c721806d0c2e0aac2cc85c4840f04b40d8836d06123fc407b92b7035a081c2398b5a90630db40d892ad061215bc33a929f2036092c76a4827830a2ab240fc457032911c623c8469014202740d892ad0ada0fa47f842c9a55a0b242348479160611c411d881f0ada4aba40fc47105ce0bb41648b03255a206643d886910da30b44444471859211a423887d7104e207c40c84c5107620c44b0c4b101612066174881892bf09ac47c495d92ba25844af8965185b09ac61649ad80b2305a4d5cca100b2326a4d4c6870bc1223e2e285e0859318c416486790c8a0c242f283d505350b261b68329030a0db419382c90546178c6f882f685930db419382a3255a208c164888f243e0ca41738f8d01ee4ab4411903b204a507c1b68329025a0c9c18485e50bc6169c29f856d08c60d545ad80671c86185c7fa488f86da062419443cd935226b42ac89aa85930db419382a3283e0db41948823064e0c2476a824b1c8a3b84164806505563e74443887910de21ac368888b1102223c2fe83cc9dc30db4194818906da0ca409688231c8a0c9c09a83091daa3b847e74f0da5563c34a324fcf84960bdc12f827f101e0d52770c82306da0ca419385e316b611ac2318f3124e203da722c36d064e0c2476a824b065204b409a88230fae392c724825f1c8a3b64938846316b6178a722c0e31c893b6607b8ff100ca06b423983549c97402c7224e49a44a39160b58ff09b770ecc6dd4e438d0a0ed496c4df187621a1c14092d8928325044a1911a9b7705ac10a4d7387660f4c95b8ff09a3b08dc0988194905720ac0ca464b8652192c0884b5b84fa2d6a658c55f0aba243a5adc283055525e62af855d12f125eea32865f16b51f5e1b683af12f60fac7cf87d70c621b92616c66311f12d6e786868a964728f40908a7092f708c411b897b075e2c8c8288ee0964711b423991ec930701948f340c380ca0b24061497b86da0ebc194864706fd258e4b389630ab225824b3c96712f6156c4c144439ca6187c7274355a23642da155c13525ad) (ReplayFast.packedGroup 6 0x135c0368f5308a222f234cc56f165d194e5bb8483165e010c04e863916be0fbc32b865307ea28a47a98a8309ae013c24c85eb23e214c43ae90848c731124597459988fe4004208c631165e292402184110baa50922cac0e71d99163e16c930c8adf034c76d40e9890603a48c344d98a3e103226bcb7705862a0a208c04326590e762ae86b086db03745cd42ab94fe2e145bd429583aa41da11bc343068a2a0c506823716be1bdc969806c846f124c03c898915a610cc8b884b716de1e4456b8fc084631db400984392136119c2f4840d081e134c8114135886600d402884930bde12dc39d8877026a491a09bc43100a2124c20185ef096e1cec43b9245026b1e3c13583631d4e0a24059874501070ea40a48758810310cc43b407d80a24772024c36d01060e3c1c680810cf208c403e823b032a04dc18e8237052a04d42c7809f07a2023496c8065055616543ec80ff009216ba14ac6890ca21a1429287d90d321b9211bc3df010508c604183df01060e3403e836d10f6065409a80a5026e08c41c78237197108c603e8083071a0e3c1b6856f026e0a5203ec18f0102020c1c68385071e0f7c03e895d046210441ce84d68823095c18e86790056118c239928f12be06b4208887f10fa222c446887310d618e42cc85591061135e118836d0106257418e808104b2095403e83d107be0e3c017825504ae19e418485ad0b4e4e9c22b84d90ffa1b94a0f84d7021e51ea3fec5c70c5e222495d8a5889b337c42f1862f257632ca118c36d01060f441c683850612007c02d9013046247ba046c3f307f216ba03ec0810cf2020c1c6836d013a0a3401c80ad00fa118c0468efb10d21f62046c083071a00e40568463051a01f48f08847013a020433c831d22361ff4041831d071a00e40568467070a0a3403e8081013a118c88d8465011a19e41c783090a4a1a240ac84d9035615d435693bc92bf0fdc1f984630ae2142243fc88110fe446a23cc25904aa19e4184911b107611e4442495d81020db40c48efa91130c2496c9013050922163568f9c90db1524a3748698b2a0aaa415c3f30b5d207e331868a8fb3211c2d7458f81fa23e407a4471806e417427293ee8823192c6478c7d0366327a1e6c6a51d850cae6448ccb036e31da040c081026e020c1b6829501020f3433d852306550f36041823b010204dc90591d106da065404282071fa23a7c868939f011a147c1c683850b1e08c48fb8470825b04b478f8d5c825b06d40dc8d4e8103020c1c6812d026a0c74040882b015a0f3440f823b090610440c480fd1e76386a1e6c083071a04b409a882b015a118c04e8081103e104418e82ed27da1f62174c2e9079920ae041812d063a0f7c651408181060e3443480808f1703644c84081903e04b409a841101060c74040838d070a32b4056846528de1e2c71947d9825a207c04183cf05da0bc496c8b5b0bbd1e2e0568483014a3cec3c5455f8926157a3c5c23b02c237b471e8db71a32124c0f68189185200d42afc433215904b640f808101060e341b6812d0abe0654146878b100632b23c5c12d10da020a325c64b0fb231ba325c1b9036a31b22afc12d01060e341c782370abd168e0db8c848abf020c1ee812d010232e47728e2085d30ba42af855b13c50ba64f0855d13b90a3601c80a4825b0db411d819500de20ac905881f0102020c1c68385071e17842f28df105e20a342d182e9025a17cc325866112be2212325c9ef0ab627aa2d1c5a30c961e2c4eb82b513b51e2e32f878b13861a2c418d29125611e2e32f83650cfa1f943c3878b2562273a325c9e913e227344ec86630f15168e2f985a313ca27ac1fe8e508b4720c4330836512be19f44e989d107fa168a146c8890c9617cc146899c911326644da89b71342197c3c5c26b1e31190615087d08b471fac3f2878b0f36168c32084e886570db40c488030655207e04183df103d22164ea855b13a5207e43d8083071e02041c6881f1c422224442895c903f21ec041836d063a207a4aece21183e023411b48f9890602b2444c4511c3d2216257806f046e03fc07e8f3b108e386a43dc3e1010521de2498d2c90db0e34434c38f046d04b6434812d0aba15644ca48699392272c2ad899c825b04b44cb483b88f6495223cc47908e600ba18fc31f0bc920c64e082b51389206601c91e0863f3a6c2ed408181060e341c7836d0ade04dc040829587c20652040c083071a0e3c2b791d1007a020414a82068103020c1c6838f0ade474401e813709da148c40c847908e6150c2a0811101020c7a40cc083071a0e3c2b7851f1c8615c42308576863f26a418f4081807a0204871480b81f601f406544d782b2044426b852490070aa43e8cfd11d550d3e1a787d0846f08dc4b147fd89ae14221d6c3ad25311fe634587d79f8a16222c5cfc50b151d2643b8879005d1a66046823b097e03fa327c0c12001192e330866b135d18e63318667137916661b291e28a9709aca3244eb816230e42188e6089b70c948774471a3ae223a146c28d136a17cc4de428d8d160d943f58749051a09ac4d085f3134904c609881e686ab1a2c192c7f92519020e041801485d30ba42ad855d13d10ba64f3855f13d90b2604585e084a711ac239857c846f06c44bc8966825b271c2af89ca81831184232857c81070304238812d08c611a41b6808306aa)))) (q (q (ReplayFast.packedGroup 6 0x3a9c3bd887f1bca398c6b390c30ee61e4c98b861d283220ec716487fa2822b546d792731acd1a661f18e2b1fba02c406b91f51a22124c2c88e2707e2210c712842d0abe1bcc29b8daf15ea070c6f291a51acd157e7ee80b107c638ac3b7878f21864af46b38e631bc90f8e1f18de512ba4faa1f1d06b12ae34441f180e310fe30821f1c9571a2225746f28ecf1ace0f8c6d792430396452c6109077002e00c40b4855f1c490f8e7678d6712ae34444ae8de516762cdc04e81ed1112308401c89631c4a164422b82af1d7a389c04c80951d8e10b40c9802300be25ac34c83b307c5258e4ae8de511123d0c610488992ae344418688891c4925764ab8d1109263b747ba80e703ae40447128031184210cc80c8771080213747e0495792ae3e1c6f24957a00e02c406b84b3042e01bc59d8b37095e255c712804512ba38b402c913f1c4d257624484f31f2a019c0a8495781a23b3c6b39175095e05a410b806f091210cc85e8e2702a201644ab8e2d032a0dc47c4487f90fe38947c68d6702d200cc4448daf039625fc39380170162157e74c81eb0abd22268a1842b086602c407590a890ff3e346b38045293625fc688830d1b5d21ee8b78dae90d7039c75148698a9206a2421c4871086489497580e302a23dfa421c8430162111c07592b8908716546f288691a22015c15b84af090e201c6108151108521a6257848701ae12cc403815100a6210e6b392c102d200cc71585831b99208e2548f6e8c830a843208b270132096c33c8822907712a43b791030fb120c61ae83c4897b127425e847c901702fc78847fd8b5a112c421419f833e1c323ecc42d24561dba085c10b008e077c18e84f502850bee17d8d9e8f9700d484091bc8eef4254063476d88fe2e9a17dcd9d05f63202098cfd104ba04c482942fb85f62ff40719187091236a49758da30aaa06c4150803d08ae493c3208b270132351c2ce825b02c21d6e188847085f7320417d8da3259236723acc0510f1e3a9c81542fb85f6367219ac4ad1cd10bee640875919de034417d8da7086600d41f78acb158e461c23084891b521d6c20187770ede1dcc3e58793066a36ac168862b0e790cd6248861f066a46ba3adcc810eb233bc06882fb0b3a03241518dab1fa2016485d8da48eb30bec6d38433006a2b1456480510eb247643868771026a100a3acc2fb1b4e2b145648759158a2b2409a4759892601442198035080647743b787791d4e1c2405991bd07520524135875a8a07127428142fb9b3a489464040c985a20a5c25686270546451c06482fb00260084a05473d9d92018c17b932f053d1ac608c81731e261bf2357c80b01fd1a661de90ae8ca70ef49b743c784420f1a1c5c5470aed0df60d2837c8663052410d833087030e2c1c0463f8c7e1ac231cc161013111660689186888b0abc222417d82fa017c02e902082fb024c04a829d02f910d6249849118d50aae07282ab14ad08de0b584d701ca08dc5c28a56846f135c0eec16b16f50766217921a837f03ac54d416b837e03940b580eb08223f2a0b5c1bf015603940ec816b13ee28e401a8237087a10d4201876f1d4e436c516897500a207740594435861216748fe8a40846f07640728a39015627dc1848a5d046e28b44ba8a411e8a16748fe4237837e039406f81bf08a210d40df416b815605ac4fb842f14b905ae0df842b03b202ac2088341066e0d14185830f1f72145480084651e5a08540b59005240204cc0ca41dd893208da0ecc1bf01ca10449df41d189321e320dfc1bf14ca06fc5a181dd01c906fe31c80e500f202ac4fb843314a20fbc1a18341066e0d14185830913160f740d881d903a206fc1cb8a6b146228d435784588c73039431c807888b3116484c463983ba2e1459b40ab81ca10447f380e50c7201e40554639813603922d9ca650e7a2e822ccc0f11d51135e08b80e485ff16c43014117822e0bfc5328447022e0bfc2cc8a64886b104426442ff9fba526c17f86f706860d1403680ab81562d0a17fc2ff008a121c05480eb086a2fcc0584435963a01145148a8f0e7a28842438ae9061a44dc55d430da286018487e42ff8822039c5c28435016108de9698a6e826f41f42964117822e29042ca807881cb2cbc0728b6900f204dc5418a49019e3b945ab4137965e04dc0218a48826f135c1a183450b6602bc03680e516d228345b2843100a618e44f9841105fe0c34187883b0ca62d7c01a8a49046e187c5bb8bb70ede04da329c4d706860d142d980af00da1bdc52444d78b6628340728b69165e135c215843316be3dfc52444d794920fd40728b69165e10441a18341013a010c7a98a29009e0b5c11b861f209e2dda11bc0e516d22a0c2d9873b046e135a31cc5b3141a03945b48b2f08220d0c1a0863916ca129c2528a8316ee0b7c028861f09ae25c439d80f9085610cc7bf8b5e8c73283402980e516d210c40728b69095612a45418b770c3e135c39d45b3965e16cc52440e5893a03943298411259d039631c8a0d01ca2922329c483149118e652484830ca62e3c597863900de010c329848316be0d0c1868345061e114475f8f3b00da20ec597863916be2d94217849f008600d4208834306820c341848a8305ae125c30a85b124361df43b884030b3a098a329cb2f00860274037863916be0d0c1a083450ca62d94217869905be) (ReplayFast.packedGroup 6 0x1b8c40b836f09ba11d4239846307e600b400d802308d600ac41e89e70bfe184c2e585d1098a27dc414883509622e5c74d92670a5d17fe36f88448bf717fc2fd89468bff17f42ff8938966f0d041f54ac986ca09b47874ac78cfa1f8c3fd92fa927f10bc5644845908a2b1c40b884106ca24fc79c497b818e349a49fc7e30ff624fc4bd4b2f818e32ca564c42d18652b1e4228ac9158d27a61fc83f313d1294e1fc83f70612294a591c0c708852c561618d2284f30fe41fa8278961b0d6c71449a788e600ac0d789a703590d7e1b3835f11ed2c0e2ff90b095af09d49784ad3805a006c011802b104a20d41108808926b0d841e587670fce19f432f866112692b2e1f983f51c3e38742168e1a9593175442285f3106d27764ee85f10bde24d2563c5f1107924fe1fc83f5066609ac136893f103620e44248e8f0bee360249fc3f907ea09ac136881b1d2620e22fdc5fb127d23162fc88c4958b0e7c1e248018756200219ec345067922161da8884955b00d48ff477781ae1dda405c35d25450bae175880a95370fc488c43cd8d0a0f32259c0d70965169e2d390d294ab16b452a427f84fa09fa172c041267905961728164852f0b4c14b4a8380d649f2535c16b055529760b58b5e941b02ac50640bb81764d52524c6271629106615884189483125c7f94a398c3e4d4228dc46526650cf619e851a946b119c83f4929837224a2518c03325d1048610b812094532e2c99c4a1391d20ad44644a11818e03f24fbc83710520ff44164915922a243a4f9c47308d627c60ff92b293df10cc626488588ea11cc1a583af110927b648c83fd1269246e486893707fa246a461c8c307fa22fa4f5c89b07fa225a498c9050b9e22b248ac3fd1245215e49883fd1229213e1f983f70cf6142208fc8d5023e243a08cc84f11a6046442b49db882e24e2075c3f31c66379c6d88e1b01c603ac0688c231c62276c7848d1293d319e42d749e788ea11ac4f2c3b12861278e228900093c3118c00d80ac8c13118c00d860893bb24c42f9894493b70fcc1fa8e2f1c6227662188c228c1302b411c80a8865f19cc284429187f20fd43048e8e85170a44197828a93af006c0118ef893ab1e7c0bb49d39ca60b0c68f49d18d0a1a6c7ce49cf8ab222024e5c3f31396311a4e6c2af26b9272e1f983f51cf610c473b49c98a164442449d2c32116086c824421984322264110889284f309e42e249c7907217e442449c58206125c02b910c93871c348c1870e938344ac47742198436086447849718b0625c24dfcadd24d126f6945878e9377187c77749b9a2e609ac4dbc0830e8a0a224dac18f08ae46aa4d9c4e5239111be01d80e308dd26c616191ce935f0cec19492388c6f18dc3654653859e3d8a2d1c03f089a3b1a1b9c3730ca50e762d18cb88673197c349839c85bf0ce419d80bf05be26a62fb86c6934f0ecc11683ea934b08dc0b584d71619268e1d882e7134308ec7cd499d854a00a49b64979992e25e4661499b8a9212aca494999871a3c2a1c1c1a507050e060d283b90701265e1d083c4932b09b4147472b889a3d6a31dc36702964a9c391872b0f3e1fbc286863b0cf9219e87f84288e4b3fec22b91b486b3445c06543319096219c438888d10fa0d64198811d0e4a0c52427c11f0236213a4c9cf150cf9263e343828106a5262e7a693349313184c140861692f306e463a497586a60a7c774827d04b525c62498add0971141e31386d31f124fdc7b144f589ea141c7ef496b8d1214b2236c46d08ca130a4b3c0dd281d194e13a86528d7f4cc435f84ed24f110863448687084125969698dd892c7408c8f445538ab2154a4aec1db24e1255e1ad8664911314242d58a1290ff474c7fc487b891e10c46c1479b8392211a31fc2710bfe1f72274c79b0f0e18fc274484387422842403c493016639c495e4299853245f485d455f8ee61e4c3bc87090ede3a9c8e643e3855e493a000c3e31c563f740588b3b166e000406880e301ce34446108de500a2160c2af8e25090e01144038d67006605a41868dcd1b5e389c2a485150946526457646998d4615da2afc5831e36403c7c0887b1acd00067ee80b107c638ac2af8465090e389434c8c2101ae00e468888431bca000421684451c4d00062498039234a4af48c78d670f221e3c6d781890ee23a9c99e915909ba07ac000840090871a6404d8c208d333f74058855f090e3894219846507c638ac34c8de515aa359c4218d111c8e3c240f591591b5d210e7ee80b107c638ac4218491091e38b49298e269087121c71283ef1b061e443ae853721f636ba34cc55f090e389401a8fdd016210cc1f7846708ca11841f18e2b166e1a6486191a11ace137402081cf030a3f8c6d7853710860b34688484389261d7480c469988662cdc3b787731d4e1e4c7bc8e2d059a344402884930fb2476425b8e27057a1874825455f9fba02c41f18e2b0d3230844218de51cc6359c2af8e25086621fc8618d110ede1de40288493131d157e4218de50abe389c59d8b37086e3a5c90686770a2a497c3ef859300d61352421c8431d9a3892421cfdd01621a64610855f1c4e0f8c715843315aa359c9398daf1e1242f4688455f8d3230847ee80b107c638ac20a88431c4a157c688887f1bca01648ca8e2d0c4e255243fcb370599157e7ee80b10862123c1f18e2b0abe)) (q (ReplayFast.packedGroup 6 0xa3c110821d0106104436e82170d0a029c1fc83f706b60e0c368865b0cf619dc318862f018e03f4053802d003614b4045826115950e860a9852c87074cfc28f884c86b7020c1b08f390fde1dac3f687b90fca1e1c3f187bf051e087436e82dd0b8e149499f88a3112e22742ac8585078a3a8421683330c7a16e2196c3f907ee51ea16ec0830dba0a3c10e939913d50a3e2088083051e249c1b082dd0682243c331867d0fde1dac19643578ce227421a0c92706c20fe41fb85ff0cee24ac77a865f11ca19f478b8ac485bb249c1b0841112460ff4330890f0bfe24d433e833307460e843f1889911821efc99f8291123a0b74492428f8dba0a3c1ae836106be0d5c459894910be236c1a088e90d2a0cb43b287871d42245c8e882570be624ca1a0c68507f20fdc3538ef514a619ec0ee428f851e0cb2177c9f31ff6275a147c0830ece1f0c3f387471e720a3c041893307f20fd4177893b0b9e3a4c459880b11910bbe1a0842f246a0bba1a0c99505df22cc05382ef0c5e031c30588c904e248c449f82a915950a3e36e87670fce3ce44a487690f721d1c1fa85c712760a3c1a089950baa22ca1a0c433085e18bc707428f814e1754459826d254a0a3c42f8433046a16342ae888a8107240404188ed12120d8416f833725520cb219bc8ed12120d84016801b004600ac10f821d0e9222541e08f390fde1dac56288e10d4e0e0a16fc8ed120224241b0802d0036008c01586e9066e087c10e82210e92225442a8b070702234426d82df11c10cde48683a512120d841e587630ff61d9c3f389090c6e19f2175c901121223b436e890b10aa08840538a151086225417588bc8613147c2bb42df8fde1dac3ed408385be1b7c16f86e3098a0b7c0538463005a006c011846b0056130448483b101060c2419b834111a226841f5835b10aa085c1198239112a1d240a486b08763029c231801b07220f84135c0ad2575020e16f890d120e11ac23184c1098a029c1fc801b07ee008c04184c70762507c35a80c7134609ac04b83e701f9131e1fc83f50bee17e4747890487630dbc23a83f907ee11ac13586b5237e2de2135c3b11212029c4d183eb10aa08cc1b38f39112a1f8c3fd923281070b7c486890708d6118c260867f098a11d41fc83f307ee22f430b85fd16f22dd435a80c71a4e020c14382790bb6167433887cb0b5e0aa461b40839212029c1fa88ad28b209ac1b2833b068e0fac4d0854b046621543a280831129131616f80a705ce22f49d182b511c10f2613a85e287130fe41fa833b06731b4c2e242df92160b7c37085f1120d0b7e1c488ad1216243434982df120a2424372836505223ce445e87e307564a4a16fc90b121a1a4c48080a7005a006c011802b12121b9432f82f10d161f8c3f287fb0f0e2c0c1d688bd112a4d1411982df07d64a3419c88e1070e1d221c4c90b121a0a1c1c489071262242432f8ff70d26029c58183ad0d8e22f444a85f702c90e2630e86e486970d8432f8ac683bb245c48483fd1265047618486750cb5029e42280a70d661ae435e83f303ba0e22053c0a708c6006c05440a7823a00b4015801b004620d4053884506962074184867513a240ca1a5c0a7104a21041b088450dfa1fbc3b58e950fb620544108381101e087c196411d823a0fdc05393d5108a0fe41f98a5d0d6a005208ec34b023a211436e84c50792131a26dc7eb0dfa19f433188d2898f2114239846b0faa0e042be43c9814e21141c98b070792091412b8381098d0e7e1d2839f11d5131e42088491042136c41b44c5908a0474016801b098a19d4583838f1946097c2e9852e898b00b400d825b19450e3e09c84c48697210464a8845023a029c56987eb160e20941b0882d103a478c3f287531d1904760538845003600ac1a58247071e197433986bb0cea43844bc884b10fa222c438811d16190e3e053834b15a6091c1c7884508e611ac4078f6f07f20fdc35a88170cb50e3e20884c716390d2e1a583f314ba211423983f907ee11ac7b786b486972114239802b21e60d2a1c4c47307f20fdc235881a86970d2c413880e86973fc4407433f8fde3ce2053c389108a00b400d8023005620b4053821706960cfc9568f1d1012044c42086e306ce20f441a863b105e147441484b10b163ce219fc02d0056006c0118845071220b43668673014e0cfc41a854d103a085c3eb8568869721141c7881d0626210219fc3f300360fdc0158f290a11029e4228389105a19cc366880f08c6006c0538839067e0e3c40e83f307ee1af4420850906b6044c332433f87f20fdc40b833f0cb60cdc59b433f867e0d2c1f5483988c6006c36680a70712211423983f907e60fdc23586e307d20f7c2638a6b105a203c339881710373dbc32d481788e600ac35086b3035a3fc2366c817108a1b348418673098a21040898809103a0d9c3324817908a0e2441687eb826618823eac849103a208419285688d9b0e2441646218ce613122ffc67313a115a637e8840898b0fcc1fb85690a11047e08f88808713131442286e30dbe20f4424884106ca198c7838355103620841d88388898b211440b84c50dbe09e42ff883d138e2104331868b0fc61fac3df87fb0faa1b3441b85d7108a00b4015801b004620d436f89c7105212c431046cd84f220e442286df10921f7419986cc8bff1b8c42244c5908a) (q (ReplayFast.packedGroup 6 0xa3c33c816b07f20fdc0998309283e196c34889e90bc6020c05384750036008c235802b07ea0b9c30b85c5069a099c02480971e1a25044a588c910be17f44008071085a313a148c13302720c240b5808307f20fdc14888b3116e22c433c941f0bc6196c18985f111690c4e34888b1014e1a84454831305ce22bc45384b110010c4e1d383f907ea0bd44558e8f06c217dc94b83c48613029c1fc83f305da1b9c33882a30b5d0a461f9802d0036096c9e781a4851f04cc1f9802d00360a1c12d93cf0dc905c609981710dc908861898948843f21cc43e888d09ca4ac20d2c8b50be222c20b8c13302e21bb20bac3f907ee0d141a886b482e3118c23583df09820ec209cc1390c5e11ac09c8463098104e60d281330106029c23183f907e6006c1fb83f5027219cc0b8828f0dda1044318829115de4d9c32d86b30a12073c056417182e20b24053417182d601bc10f81a5027219cc09980a707f20fcc1fb80230cb61a4435081750dda1ad435986230c621e2c2848113114206249d2832705b608841cf8a1321de1f8c3f687fb0df61b2c496817110c9088647b8957119d05d60d281390ce60fe41fb816b0cb60fcc0ba86b30a11087e0d281390ce6029c1fc83f307ee088428486b3043e0b240b58f2a85931a1c164896a843f04e40d283f30ce60fdc1108509124604cc49986b30a9a1884441808307f20fd414788f30dda0d8410f84111e72196c3f693650b0d0a3e0998139014e11d423586e30bca09e41768338844304e405384630036088414786e30bca09e4176836f13ce0ec41f58239015a2bba147c221026624cc47983611e721fbc3b5830910b623cc49b83a5051e248a184c1850dda0b7631882908443044c499806f02ea23cc1b089231e721fb437d81710312216a0b8c22102e105d601188a10272029c00d802b0dc6179413c808b05520bb44f392a1076204ec0a3c23907d504e609981a508e611ac18481330dd2051c18a81330dd2051c239846b05ba04e20a3c0a708e611ac0ee413982661ba405386e505e2188c0638ad706de0694231801b05224aec1f580ad00de1b942e786e908220fcc1fb81e103b60e1c28486450cba14b47fd815d028e04e4509868b0fc61fb43df87fb0df605d41c088cb075a22420bac92d10ca05d445243818c7e24f41d6889c8673031c79a8616864b0e1c05643158036008c04b93fd05210b761d9857c8523284405341dd846615f20d2c083034a27b42f981dd010606944f6865f12220a4425789150ab21a2c9af87ec852304cc0d281dd010627b432f831512360ce4318868b018e1f8c3fd82910d26173c4978b0305b6230a148c133034a077404189ed0cbe1a2c3f187fb12361a4c18a85e10522230c1d586ca834b0c5416e863103490b7609980a708e611ac2be822f0a5d06960ee8083062a1b8c4e08361122a04cc48d847308d614bc2be838d043e0694583838109b60c9416e438d874a0d841fa838c82cb059412f438d879637d43b4842d25290dae344852486730e340ee808306d6244433185f7062a04cc48d86e3067227021c6c1dd06d624443318ff70266020c48d89a913d90dae2fb83150266246c0ee808307fa0dac4f6869321de1f8c3df87fb0d9242c419988bf0fba0a44489436b81060c54099891b03ba0dac37189c086d719842fb833986c20e945a443158266246c0ee808308ea11ac18a833913820d841d282790bee46fc1b583fd25fa1f8c3f287fb0ea61b24348811d0cda234a1b5c3a506c2244440f87e30ff61b24348811d1612235a19cc315026611ac23184c1014e11d413c861705ce0ec44d1852e84f3179413c85da862b04cc372417586ce05d209cc93310b6248c44d83670436264a099c315026604e44ee4315827204cc342808308c60fe41fb846b09820c542ff86b510ae258448a4315826604e41fc83f506860ce42ed411d87f20fdc08e4139827205ac1ab43138be2250a09cc139062a0c4c4a4435f8276095c2974315826617c44a183130271095e2398314827304cc12b81390be223621a0c33b06d6516212bc1330d0a0fe41fa894911ba294c1a088fb0d9e0d8412b8e9304f2232c45a89971e2e4aaa12bc67907f220ac12b85e286b70bd400a43418266251404180a708c6006c235892b098212c405883df07c20e3413541338dc204ca18ac67712bd0b7647183fd11cd0a3e1af83c6834b21f41fe888282731a143688a5282671044041847308c60fe41fb83f5026623c447b828f0b8e23d41ab88fb0cbe1a2c3f287530f0e04e477a867711de15ac2ac85d50c6222ac72b842f159104e647d865f11be069434a8ea1256223bc2a6855d109e04e443a428f8266020c47983fd11de10442ff85f311f5069674688ce8267020c1fc83f7051e085c36e8133124e24ac1b0865f034a248c33e83fd0fde243c3b58ac511ca3bd433d831311a9069649386dd1256197c1b084110d0a029c1a0867d121e1f943f787530ed62b1447286a70776294c46a831516720f144cb811f10b20e8c4608899017e069494e413381061b7414782170d0a029c1fc83f5043a08841ad889f10be0f0499f8153124204cc2e3893b082e18c431780c72576395410a8a290b06395a099c35b051e087444f822110be054c10f888b042e029c16e813324160f041fc83f50c6218bc2f080c71d2608540d28a1286b7) (ReplayFast.packedGroup 6 0x57c30f8e7e823f07741fa802707e6047c5c9811d07f20fdc7ce86d10dca1ad47304147928612c4493411f88c611ac0a384c1004e0fcc08f817114fe275c0ba41718bca19dc28f811d01063e7208fc46308d6051c26080a7011605d428f811d023e09e40b88f9d0ce627720b8c0a707f20fdc23586cf0446057a08fc02707f20fcc33b85af0b963e74151811f02e2110a111ce890d6a268c3764147814e00b400d8147044619cc33b867b0dde1b9413c85db0bca17041c482ed04c60aca111c46308d613040a38175004e0fd41f9811d07f20fdc11186b509d5088e08e846308d613040ba821f9f3a1b443724175804e0fcc1fa86c5172d051e1fc83f30036008c04b8fa705620abc0ee85af004e118c23584c1023a029c23983f304f2176c7de81471f121b4c2be83b3046629fc74d4147814e006c0158345069205d42ff813921be051c37641dd8ce619dc7de827882e311d423586cf0b96184a0afc6cf1f7504e61f983f70ce614243598f9c823b04744b5411f93b6247a08ec3f307ee191408e850902360fd40138b9508c611ac0c484c1143610c45cc411d87e6009c34286e50d7a2df208dc907004e11d41f9846b0d0e1a148df8905121a17e45cf4119804e0fcc1554027804e0462046c48f28a230f420e4081891e255425a4071806a0202013c02700e218c405384bf0446115c09c81d5002901c608d8631004e088c0388027011a029c374811d045e057a08ec47308d615e429082408237023403880270dd21a1405384bf0b9a147431882230a46031c31185d9082200b401182db050a046c08e85010659047604680710dd209041e0847308c615c4342884f06ea27cc1a9411b814e11cc235822b0af10466038808d0ddd023e48b855912910236046808f004e1b84239846b1f91023e03889dd011a009c04790830cee0fe4016801b1056175c12d408f811a009c291807108c6006c235802b07ea023c33b82570276046479881dc82330fe418e882a811f01c44ee408d823a01c4047813d0232023448c89170cbe1a2c3f287872562238c1c28f9e811b04740b8826700e211cc231856b04d60ed4046808f027a04646bd83f907ee139c08d888d1116221c40f87e50bda1e1c44186791dea087a08dc11b10be217440f88630fca1e1c1fc83f70cce17b442d92b10cf23bd44284119811e04741da826704d60234038847308c615ac1e180a704720f846c281190662047a11cc2670446009a047c267004e029c11c8222811b029c00d802b011a023a135c027014e099c11d8223814e118c2358f310445099e231846b07be3cc4013846307ea077622b815082e31b8408e413d827a2464446855b125504f665889cf10f9023e00d802b0282023c7d8411d804e11cc053846b03ba029c038811d0dca0bc4111413388c6006c192411d80e2029c25f86e4811f006c0158f66811b08e409e407180e211440134071823a023c3768071023a029c239846b011a0b74115857c811f04cc03880a70472009c04782ed142104ce03880a70472009c11180a702d601c41c8802708c60fd409980e302a104ce1f283d508d6047405382e700e20e4411c802708e600b400d802300563dbc2be85772606057429082850a3a172412f8725254203dc0a0899b03c501c608e80a708e611ac015813302e21bb40b5826713c20b9c1ef90f3274601c440b8ff10d723dbc7ce42678266009c053822388ae28420b8c133011a0b72099c463003602b409941398272029a099c133004e029c22b81398c622bba099c11d014e11cc23581dd0dd904760998027023a029c047846307ea054208ec11d02671a141fc83f702d61ad208ec3f507f21b74342869b023a4c2c18485dd1d261b7c1ad408d88ae009a041c47308d61b442bb407190de0ad44394027814e118c00d8023027201c431880270baa18bc0468133012e020c583826a826704e40388631004e0234338862f014e118c00d8aef015a2c1c1c7852e811b01c409c8631004e19c42ea930b0119020e03881390baa275a013c46308d63cc40998139004e099c0b880a708c6006c01192bb1422025c0418223075e0c944d0422382661ba2041c0a7026604e40138267142205c400d8023012e064c11192bb08e6118c1fc83f3005a020c056825b0b5e19dc2b581e7134e1ba2133c0a7003600ac374823b04720d7a041c0c7004e05c403884110272029c1fc83f3005a006c011825b07320e5c2e386230b5e4fb416d823907a219dc142935b1421009e0b881390b3a04cc04180a708c6006c013802300560fd418889e904ce11e49b3809713ae088c0b092bb225e02b440c81b1052211c455e842d1571099e09c89e90cf201c42088133014e008c3748885070a0da44d083eb1f4e1824577417180e2175409c407182661b9423a828f027219c4189930b0bc601c40b88133004611ac1fa83150c2e0d04194935d04cd0c56231846b1e62031c14087e905ad0c4e14783f3279d0c261fc83f3272d0a465d8842d17550a3e147813902660fe41f993970dc90a3e03881330552099e37680a708c611ac26080c715de182407e407182d604e409983f907ee0fd41848291051e19e4a0f85e30cb61a4403886e705ea1a8474785f704ce0d9419f876b0e9a51941898333106223f2189c36528ca0ccc9c94267929623dc1cf86c91e9220c2038c1390522)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x123c21883f11da249143ab8791050e16748c2421f843e32520a4c09d0291087e092821f2592378a10fcdf9086201bc2578de31be62bec57f80c7142234040dd8dfb043a18745208467230d087601a8aff15f6086621881dd82723b420ddc48f08621ef20d2c035193105d67e182fa82e301e40aac2d10a0d050e00d80450fa6121c04e82d1095a050c23e414980f2456a0a3c051137504960928de88287121c022844b223a3a5c352861a824b049464d41298a5e029c29641258252381c01a84331bea2c5c58981431c263de409281391a0d050e6fa809d163201e431390c905462c6403c813d89523e243698fbd0a0e0f7c1f293cd283a1b0428b838a82730144249878f0f263a9c34780b5016646f487682c1057e0524792413381a20cd2094d48d1be904962fb84af135612bc02c84912936034470384331bd20fbc8059187091238446ff91150392357c84c82fa823f0a8c7e8411b81ae26b460e411984be0974126867b0cb503fe0dd92b681d7099488440cb860a0c1c37840a78cee3f5a047c7b31e8d020e01a8406805b24fc72a84331861000e0948003024900ae00d827d050600ba013c01b077e513a011c0671b92129c15e82ff0851006e01380230bb200b400d802b01d5009e0418023004e175c2e889390bde24ba013c0830046009c053847508c60fcc016801b08d6046c2e480cb127217c449e83570612184c12d808f023e046417380fe8233046c04180230b9224e42f881191279047e23a846b0c26009c1f9811f1ccd046e4ee801b005a097c08d411d8286148c09d411981960d5c37640ff9e62110a041c023005a006c041811901fe2772075c25f004e0fcc71284630036009c1f98ca7015a029c8f081d5039203aa08cc0830b6204642ee811b005a006c99682630546023c00a411b804e0fe41f983f7167a389459f86b48233020c011802d003603fe2ec863104be009c1f98e1a810703fc041408f804e118c1fc83f300360fdc35a8393015a2962041c08f050e032c01585b1004e11d41fc83f307ee11ac4a1822106ae184c041894a81ff023c1368f0c81970fe41f9801b0c9a50942d7408f8056008c2eb81a50b62008c013847507f20fcc00d83f708d6174c18485d7284a22c41ab8613116e020e2fc8b9f0d6a399a015c5d30047023c3188023011e009c1f9862f1c9d008e011802b042e023c05384af010618c407f4083895e008c0478119095e00ac047890101060b7c36e811a8107023c01380a707e60bc45b180830195046e480802b066e0552041c08f082211d423983f908d63e34041811b027a147c09c8f2b03c204cc356837d0af9032e01383f31c9e160c72840238056047401383f3011e18bc31186310c3a0fb4011846b02e2051c24a8e4f1ca249a451c87970f1e36f43da8ea702ea266c10686c315b2032a0bac02707e6347c4e98eac828f023c3188146823b11cc2358f6f011e104408e8083023615f428f813282e3009c1f9808f0c620fd47264155921a242c484834b11d904ce04786e10dba15d429782190706216410e88528237118c099911e8057023c208811b005611cc2358f6f250a0bba015c155011e00ac08cc6310231057e2188eec8057009c1f9808f02be046c0aa80a708e6118c015863101f21d7c10186e10dba0bac11a818510f206a47db832a82bf029c08d80cf02aa057c047861d02e2188c013847307e611ac1fa8e79189234e421892811da105c605380e7011e17dc067861d02e21b0c0ba8491014e039c30287b50f2e046425b4175804e0fcc4e94171814e11cc2358463003615f411580ac82bf0554013808f07e618c472741558c5e023a0a3c02707e6188c729413d88e6118c2b881390a7d0476047841108e6118c0418575023a15ac099c6b30d723e7208ed283011e104423a847307f2006c0118f2b0a3e04e43568097267e0ebc20c4083811e10441fc852501063caa08dc02707e6023c3188df28233009c1f983f5185e393c2188e4c811f009c08e847308c60dac23584c102be046c2b58119014e0fcc01183f50a4a14bc37786e502aa0dc411d86d70aea0d4c04789cb032a04f409980cb01ee076c275413387f20fd474983c8811f047408c846308d613041b5815f023611cc2b5808f0dca0fd429286d11f3a197436b852f02aa1bbc36985750092029c1fc808b12d204ca047c02707e6051c493808f1cf504ce23580230196029c11d8371004e0fcc34587e50f0e05c41ef86af0266274c45f88c11176232c2a988b882e3009c05383f307d6038c65e415f8232047401383f302ea289453f411b823a046c7ce86710a4a14bc0aa8a4f08e611ac376857d06e20ecc18f411b87ee0fe435a86470d36046a08fc5fb118e17ec46288cc8237047405383f30036008c292852f0dda05541298371047601244d183b307d60bb44ba93c482330474231846b11fe046c08f89090cc6130408c8f9d02be2744350890d06aa23820afc901023e046c483817102323e7408e88ff004e11cc23183f3121615ac2ac815f1cf5047e484865d0d16241c08f86710bde240a08fc027023a242c3f2865d11fe13a42ac8900823b047c483811d0ce619dc48585ed1205047608f811d02e204647ce81dd0d4223842ff890d251a1ffc3f380830a3e242442a83671e71077608e81710232087a0b8c46308d613020afc02707e6) (ReplayFast.packedGroup 6 0x2f047908c99192a0ac4649828f054212bc4c88c5b091e0fc4a0382bd1d5a1c34387875d0efe14c484b91ea8563046c64b428f99320a3c6504291854200f49d383e328ba0084a298fd0851f12bc4c882b518b50a2601d943e850b16c49d0840284d70aa49794131854204c208dc11b052209ac8ce8489230e0002135c11b052209ac24491f503c20052135c1151821046e1488ecd050a00e4148807905120a3c08d8b1904d6115c15786271d8e0f3c17e426b9bfe046e1478291050a00e4144811b04d6053414680a90392118423282fb05d614dc15883f109261d743868de71d5a0a8415e93f2856314dc1f884930eba1c3475682b1057a0a84a0342eba84237b2135cdfd05220a1408d828904d60baa158c42d0fb24e02135c039056202a4237846108ca10b43ec826a85d70a44142811b05120ac417d853707e2124c3ae870d0f223ab48e28de5057a187415082f6856300e41758dec851f0a4414282890236124c1478e071c22384c1f7861f1bfe05341468d5f03620724272803705f646349c1810308561c64157863902450a3e01c82b105da053414680a90392118423282fb0a6e0bbc147870d1d5a0abca1342ef85f60fc421682dd1ac61f6486142ed9bfa10b415a8e0485d7402c22b864085bf0af430e873a85bb1f3c7bc42b19c160b0470c42899bea0054144811b056237ca08dc2911d9a046c68383f11a160a14682842d05ba0b7c68694291a050b7e7bc87910f1e1dc49c190c305f611bc66e42dd82363402142c11b022a305c5eb8c1b18220a146094291822a0a4407182df05ba49fc60742df822a0a440718c1702362f5c60d82dd050b282404e807905be3074142915b18290a1616f8c1d181e10b431382a3050a430c5f581db05c74bfc1ff89f485bf0ad416f842d181e2fac34e8c1485bf190c3868771218a14dc17d879b182a10b486142dd8522038c08a8c12858310b415a42918522005493f8de2857f4cc428d86b31e5615b215ac6431ce23de2159c5b126fd0a4608d84af01fa027403c80151bea2c0468082910562456c6f942b19bf210b415882fb056618746f18ac108ce2902159c42d238a1e443c787711d4e1524861917322663562158c42d1bf2123c1f885371bc61d7484c870d1ab245cc4ae81eb1eb10a461448f5d1bc50a3e8628e0c851337d46f9842d0236340402b89bb1bf50a16216883a84f313942b0426b9bfa430c6ad42698c462902133c53721d1095e24480a88237045412b84af023601e410e4263a4de3eca12bc2571d9a12bc0638df284af04540668c1084831f04201402580a614f43b0906d03d6142c05980252321088634393e2843b3e5400984ad01a2189c19a80a908ce46fa10cc6d3048104967c48a410a0e0b8c307938c822b0454092948d043904966498115043a049496482190c3e08846f7424180a63a9c3bd91d906464b8a110caf90291087e03c814284332bdc579848700a610c4768878f1d4e526c67f873b22e60694019910f1aad06960b182710862491443b8363136d045608a8c99022a069410e8125095e087c02c8c5b147628dc30f8218843f045410f8221043a049465086270482316c51e843100f2290423d8467159909063139045052e0b442568e891f4228f403c83d507ca3b541ac930302a63cac2944235891e10c41f88ed102c61d5c8c692450f221e3c3c987e10eba1dec34787c7099e464455687a702961432111d12906b108860928221193e28ec51b81ba844308740d28125091e10c41f88079193e28f4650862712aa47cc83985070e1a0af41688ead18b5087e6498115822a122404e821d024a01e410f91871f1a03441108b11161e2c2c6ae8d050066086430e861f159a3832110c115043a087c021897f05f612248c380d11f1a153404e81250442187430f822300f208be29e88231599088e01a821d024a014c247843107e2358c686810312aa47cc11d85890b3a1edc8ee84030f961d1c1b1876f04d20a22110c0350086123c21883f11da2058c3ab918d04421e4434085a10b3e0c1c0818bf8843f045410e81251bce087c30f8def0c3a2be4244809d0445045610e812500f208bc08a861d046a2c4430f8e0d0482095c682424185a20344256873c846b049410e81150c3e049410e822f0546045430e8431046a090412982a300f229f409e42578862094e1518fbd1f1229049e683df0bd21b02120c2d101a20bda11ac2a3006a18740218053086201e45958b25165208d4686823b0b3a477420187cb06c61dbc75389b923b108ee151825f0bba09fc9fe423581a212ac8ba873d09c20bf2099c14f046a07ca08ac431091e3b443c7877b23223a9c117805307e212bc15181151c1604cc70680592706341439d91730de60b1c0a7823983e614cc11ac7390f461432099cb0b16223b443c78ea70f22058c340848f08620fc403c81331a0a1d7409c91731bfa14c429b803303d60beca168d5c822b10c42478ed10f1e1dec8c887930d1e058c021805307e200d43ab918d155a49142ce8363029609b412f828904921d2c37d811502e508be218807915f2379c10f861d0c3e37bc7c4850707ca0b44a0e8cff0a2e2d54520421f891e00d42188163248a1d5c2d894a0843b325410f8125043a44ec6f9421d891202745808079095e031c680821d0c3a187c5668dfa844701e4566422180a6)) (q (ReplayFast.packedGroup 6 0xb1c62e438799223df463f435f80c20e1c1af438981c647d21c3c38700f244ec244809d045e386a1c3c3870912027403c84af0a7a0c242548f6f0bce17a4795934d071208be313822e8713031c68843878912027403c842d0a7a12a4915878f238a18741174381891e187c2168f790f2e1ed49db80350df206921afc06106be04541c0861f091244ec7c68d690a22308c01c91551c350e0e7c6913b1ae90e0689d8e3486bf018408a8079085a0d7c15a8b531f1a35c401b837f185600e422b83810c3a388c07182af1d8e0d1ca2c4381885a123c8e2918d0f1e13747538f57156a36e21bfc057085a43ac0b487030e0247743b88b6d23950d7e2168079095e0d7c7bc87910ee23e341638cdf239613749a68d1086bf10b41fd848f095e346c5a9835f1e76031c6158ecf00a635c487581690e0247743bd859d25c646442d8850b22ea4604a02821305350df65b6878e86c309c434687c50b6d0b1e02c80c682e310b4247945122421e443c781611551050e89d8c2e80c304540b8814300c20b1c1be432b93f6141a163c07900ae26146418a451946189c1bf832b17860abc1638361059e168c1738f888657328c3138a3f14862914057843110f604e43c780310fa60caa1bfc5490b06015c257848b194e0bfc2168813236e02342f48c7103d616c4982942d1f3e0dfc1678e9c86fb05c408a81430b0601846578375970648b21b0c03f0fa6112c17f84090952185430d85c10db64d6a0b8c06118ba05c406b806119450cc606b8991196505c60308c5d022a050c030833106c2328c1ba89fb02e2328a1bac43100a621ec3c787930ef61a3c97190eb0b623da4233910f18e10d865e185f70b0621ec3c8878f0f261dc43bd868f02da329a198c4af194601646574177895e2cba0a1c061195904963a087951b05018608a8125028605dc198806106c21e6c1b2436fa2b6388a1b2c00100290d8615b8dac866305dc0a18125022a160c19882b71a1d05de08a8143024a0d840bb8e1b00ae26141b38db082ef015c4c28583102646dc0f5817706ca0d9e1ad800086cb45fc6b241779b5a05dc6a4435b81c60d6a1b0c4af06c226444098cdf02ee343a1b0cd1301ae386a1afce351322346a030c583231e018455a914926c50d6e0e4828c8663113c90684871f5e00e4066805b1f6a024c2e5833082ef038c1f14143824a050c0bb82b71c4105de7198e21085a038c01c82b51c82189c5208467015105261ea93b08287049468c80d71c41049608a812502ee050c0a48057184626145ff8c1f0f3600020a4c057086221ec7238f090f2607ac34790eb02920ad41ad435d86ba3ad4405435b80ae10c443d87930d1e43ac72387911e12027424783f100f20d6c1af8d711546456a1afc1eb25aa45621adc09d00f236e4567915a829335a48bf8db0828704540bb81250286308c0a484af17b2016460f434185a208820a4cc2b141605220a1c87b0f1e1dec97185b100a610c43c9868f21d61e4424783f1095e0d041ad814300b20b7466f90cd19e1050e43d805308621e4c34790eb00f2050a183c10915620c1a0a1c487221e337c6b88aa302850d6e1f88d131ad201640688e350c4e407c233916724e636c21a0c053086221ec3c9868f21d60d04243910f1ac90d0643d805308621e4c34790eb0f220fc46898d69068238d43d6858321f636c40da853726950d0616e90fb1b6105de092834102ed0d4625491c11edd0d2e2be93030aed0d0604e8079185238cc5a6821f22b6390210fc431056905de09284af1c662d3468c8e2100b2087c7204125891e045421681250b06204c8ca87910f1e1dc4753877b02ee0454092834b232a1e4c347878f0ef61e443b888130b060d042fb816d17da2f640c181eb12a243ec5ff416d885a014c01a912125c601dc0b68402868346543c9868f0f1e1dec3c887711026160c24783f1095e0d0402c8c2b169e2d448604125822a0d2c03c812506a10d5e7a2821b00f90d563bf919a824b10b46148b4d168e2d2c01a81a51c82189c41d84030b3a04920d2c0571ef2187c3c7873b1d4e06948b9435180f212bc5a68d1900b20554720434b885a123c7108583102646543c8878f0ee23a9c3bd834b02ef015c8c788071d5a01542b991eb03d607c4138868101962fb48bf8bfe81970fc401a91212342032c880817686971dc425780c7091e0fc45ec8cdf006a44848d0816109ba0b948b38cf0868310b41f88d1b17b2337c16e803522424684678816106810d2602c949b1cfd0d0626e82e4867f48ec1bf4339956a370a19bcd45023646da199c16922410cc628f897c865b16c4046432ba1ba3172194c42d03124e146a2811b22e61c3c3bf8bad23d5046e0f581ed22fe378208ac1150236326a193d08f1ec50c9622785ad0bc90bae16782f6858f113c157828f8c4e179208ac11b05d60454157828f2916324a099c61f00ae123c1f88f7905ba1cec3c8878f058e4314753877b0a6645cc099841a822b045408d8bc0864729ec8b940bf8c2e02fc060401b803612f20adc01b02b50c7e00d944e8113006c044431580361aa2139c01b04e50c4e00d8f528613006c268427b803609ea183c01b21210c1600d910685ff006c76042f1803611f2095c01b025500be00d802e85df093444742ed889e16b440142eb82363252158c44f1d550a3e08d8115095e) (q (ReplayFast.packedGroup 6 0x3ed468f4349886210b46174289827a04542478d830f220fc414482a922ce0d246de91571a3d0d261f8848f1b061e448b384af1322204c67983c719c10a2609e8115091e360c3c9868f0f22160c2fb83f1095e459c1448c2f1a3e014c05e83a485131e4c347878f0ef61e443b884af018e05b45ed413d822a04f4964828885df46842d08b6d05dd0a260218079051210b42188b9d188e0aa472880e302360b3c1be4289808601e41a482a90512189c071811b230e0b3c2308467237e0df622b8ec685130aa42fb82891ca235ec01b83750c3a20eca1b4375806e0ce624784b7231a0df43ab428985121874520846712ba0052144c48f096e1e3c00a8ea705120ce21a4c37506910e3e0ed82e286eb189c1294235806a08d21a4c0af0bee12bc07e83491ca230d41bf8d7a8693445400a42ef8e020e3a09ed2c900f20bbc151821d152604f2177ce51095e031c692421f8a9241b208dc2a90c4e038c17b40978a8e17a4178408d80c204541a4808d0236025c10f858306ea0454030804b074e16b45e8844f055232ec94d820705dd087e04b811b19b216b415a8431179e0aa4a488cb8812f046c0258c6918d6160c91685ad0f2201ec10f8bbb089e0aa491b84dd18c2317c34e8c571fa209740dc809706220584001421f8b5a187c28881319542315a08dc11b0262087c2c18374866f187c1c0851118ed0ca66448381177d087e02b89850b0633346488813236e31fc0f58549285a3312098ccd90582332a08dc48f07e231a46358c630b0628e4916842d102631643c88c570ee2317c63081c505c5023608a92c9073e046c2c18375073e015c08d8985011a04c46ea8e5301c60e42098c057130a023440981311aaa35f41ad8d86826346543c78ea71d5a0af42c191b703d6015c4c2808d0552010c10f80e30aaa11bc88a82f70c82174c098421fa2fe3712046c057011a31246ea843110f6391c3c981eb0d1e152405e91591b1d02362c18057085a204c8ca808d236e1e443c7868103d607bc0f887711d4e1dec75691eb04e2032c606917f17f5046e1cf80430236087c1608e5101c6155415a842b2842190210fc2c1043e311a08dce7f085a046c62a82a90652366c01b8e5f01c6461c23084650fb2100c2ce83aa82370dfc01a8d9b066e046c1ab91730b421c3438787710d1e0e3c8d0439f891e0fc41cf83ad14720ec415483c901c60f2c1ea839119ed0f5607188130722336a1e5c0e308de44547d143c99a3e204c670848f07e228e467983c7802a0a260e18288878b2ac41a943b18c3e123c2c1922d0f321d0c3c9868f0f221dc41f88a3907620f145ef8cf700a602f467281c324e211948ac81eb1a520a8c3e492ff1dbe16740b085f50eba155c11243c58c3e123c2c1922d0f2e1ed49db87930d1e1e443b883f11472204c1dd8bd314e606ea1ddc42d07762f540e18bdd05c70a8c17143bb885a014c8d091db09ba058456882e519e90ec625780fd07622f7c6948053017a445467243b1885a204c1d88cdb19c6072480543b1808644545ee8fa919e90eb669c881319da0eb45f38d2701c6445469843ada32a1e4c347878f0ef61e443b8858302d90e7e69b8d45085a3de43c88771073e349407183ad0b3a100c01b8ceb029a34ba1d6c2a907573f449d3439f885a3de43c9868f0f1e1dec3c88771091e2f9402980352342464405e91db0806052c2d0911287230d6c148423b8b3a08ea1a4c1150722160c03083490956123c1f884af073e012c2d683ab0c3e048451c922d0f2e1ed41d68bc5190a113c02d82a9041a152491b8097157e147c2c082bd26850eb624783f1147212bc090861f0a2231cc2578121190a48ec00a43ab874e2f4406b8cba874f16b4029887b0f261a3c05e8aa118fd0e7e257839f058e0484659439f8b0633348ca87770f221e3c3c98bd10ee21dec347816c872301841a48115095e33640908cb8869304541a48487073e0e441d3848f07e212bc02c80d71892204c8ca8bfb0f2243ec8b38c0c874f123c25780c709560fc41d38a390756455c61743ab80f2301456f8706874f12ac03c8c49173e1c1a1c8c39f0692121c257839100b20e8e06b8c54872312ac03c84af018e0e421cfc349022a0e8c1cf43a5818e35d487d8dbc8747121c1d1805310f61e4c34780bd0f1e1dec3c887710b0612bc02c80d102da363c0a68e66874710c4247887b0f1e1dec8c8850b00a61e4c34780bd090e0fc425780c70746363c51c8b891a9d0e8e25780c710f61e4c34787910f5a160c218848721f60e8c56884dd26c636f21d1c48f07e2371c51c8e66873f045424384af073e0e8c02c80d1284239ca1d1c4af018e110c2888d8c873f12bc1cf805901a20534739439f890e12bc0638e5086930454964834887332b045f8434988b20e5c1a48c2f019a461a1a4c459095e0e5c22183490a220e5c6ba8397091e0fc44ae90fb1ca628e46e34349895e0e5c1a48e50872f3cec8c34391988e2e74383438d986a204c5f7406180c20d7c1c6807907210e4e1f2851728390e4652286d31f7a188c66084a90d721acc2878ee70cb50e3e216837f21da086c0b3917322262d021c6c35f00c204541c6838f0c3e329c2428f43221e2f0c2888c70871f123c666848509ee3d0c225910f17a231fc2188053017a1c043bd924123210e36216838d056a32ba1c6c4af195e) (ReplayFast.packedGroup 6 0x1df43c8944123890dee1f48728867f20ec6e2433982fa0cb61028f9885db187c8c642d5882a0182098cf8d02610b260ed88468263105404681310563039c80a428f806a46843d4901882631054046823b026109ae5ed80c7185d094e25486230da63e244c493dd1ea908ee7c483e10029050e2168431188d025e2548096826308ec20a808d10d6050c098809b185508ee20a808d0262050c61b8e2302ef038477280148287105404681cf008205dc09890b3082a023411d8143085a073c1298c2e8287105404681cf00820a240a1826a8513085c099426b882a02340e78bdb04a70384146423b826242cc20a808d03e210b472841f1895e0ad469280c71e46311a098c415011a073c020813102ef039c0524131a16612bc0988177018e394a0bbd0b3026210540468e5f1ca6388c01a848f1a4e10c40e783f102da41046e285370de61cfc3b78eb682db00d421883388263105404681cf008204c40a1c0cf014904c62188f790f261a3c3c8877100a6105404681cf042e01041f8813105ba04cc67992cb1a3d04c6692811b8702394205dd13b015349fc08a80a91f1a046c0988e670c3e02ea098c42d02620ad4620413187020dfc6c3411b9f1a122422c811b1a722f7ca4f8ce48237122422c80431f1a49fc08d8bdc824b167418891fc8237014c671851102d2477430e823a8153010c2448115095e046c07e80a8823712bc0638b23028614441c140bb9afe144461c408d80c20454046811b024a02f405d8130827b18ac82640bb855216b4227828f05da12bc07d848f00b60ac414b85ad089e0aa401e858300f22a8405d872b0c960584a4382c90c3a3cbc93482d50f3207ac92640bb8b5a113c154803d00f20a5c02d82b10e56064c1648f2f01760b52098c0bd022a0494030808d0236123c03c84af0262015c09e91951b06296421592890b56122c4c28c89043e143c182413d82620aa403c878f1d4e3ab415e813d0c4e05b4215941f0a0d05b609e862702621e3c3bd85730b620aa4a2f413d82621e3c753917303d6123c56e813d085a417c644413d826202bc25780fb0b06115c4bb41318262465463180d7196504c624783f100f212bc3c8848b0196189c06b8a2f18c6204c8b38c5718b209ac2d584bb0609032e0bb8c5e817b0184046811b02620454092848f00f202f42d680cb027a360c215816c827b1e3c7538ead057a0cac5e240cb88620454092887b0f1e04c4030808d023602f42d6804b0896103c23084670c464a2a05ec0570b06123c2578985017a2f247768bbf102646548db8bbd0f1e07ac982877b0952152420d942d139102f602b8583091e10c443d8e470f221e3c3c981eb03de07c43b88ea70ef61a3c756919125c602f4138850b0d06032c6448c770a9212a42c0813d260904c608a812500c2023408d848f026221ec8ca8d83179210ac2d6816d93f22f12098c115024a0184046811b0f261a3c0b685ad04a62eec02980bd0261094e0308115011a046c092816d0b5a1e3c3bd8791091e0fc412982a305a20a242d892e322ce2efc1068fd11d210a2615186270b5a51fa129c11500c2023408d812502da2f143c9868f00c2023408d811500a602f46398b3500c105b63c9868f0f1e1dec3c887710b0617dc1298bbb02da318a129c7930d1e1e3c3bd87910b06123c1f884af02ee189c168825317923bb44098bbd22ce2efc106932924763a447cf804f065a3a72129c2d10c4e1dc42c185f7091e0fc402992e3017a05b42d88c771ed23a742f4916719124ca436d833e824b0184046811b00f204946348253179e0aa465c862706f610b4144437b8c4e29b45208325a8be183c2834289864a332a129c061011a046c0928c6908620a24768861d04a632e2144cc690862045402b84a9091e1e3c3c98ea70ef61a3c55a9173232202f464781eb0a1631f498285490b0204f6a168f9e824b0184046811b00f232e41688a6d0a0d046e2478115027a0a2408d8289027a045409292c906f50e367c482e70a0d0dee1bd887b232a50a461c437b871a0a8c31380570086123c1f887910f1e1e4c3b8875d1d4e1dec34785311d5a45cc15e81eb05ea45641bd8391039206ac0d4838526d50e4661c80bd1afd0dee2c185f710260dec0b68398871b015c4c2838d10f64654602438d8546015c4c285830bee1e3c7538ead057a501c3c9868f0f1e1dec3c88771180605b46e3437b88ce118421689bd23290a2609e8115024a015c4c280af091e01e41448f5d05520dec8ca8d8324d236f45b1842b0c3a12a42a492f30fea087c36985ab26b2143c79b937286f7123c1f887910f1e1d74753853106450c5634f886906f6043c99b90d085134b2402b89850b0617dc24783f105121e443c787930ee21d74753877b0d1e14c48b981eb062a30bc600915907190c560b680bd1b7a45646ba428990f646546174125827a123c08a807905120c5408dc0e3230e119c230855503620a842c180430c4e046c17e91bf07860e448298eab02c210ac09282288723008402e84cd04b50c56964821d062a21ec8ca8bde862b17dc15186270b06027424783f10f221e3c3c9874f0ee2459c3bd868f073e014c05e816d19ca33dc254831508ce0e421cfcbdf10260eec5e943918bee014c05e816d25c633946948cf70b6248fc436861504924842144d2c9051210ac21683490552)))) (q (q (ReplayFast.packedGroup 6 0x10c257841501ce4be480581bd017610b42754001882a02f4000817d069100060be80010e2e04c497b8d1f15022a1469381bb17b504c638b8197042e123c02b813103e24bdc4e990c309ca00dc3b7918d0c3e074a0f8c4af016a1cec386877121864bdc221413182624bdc0f9417d82e63dfc21581f082e710540b9808d02fa165404d82be82fb09bc20a8173011a10b4218842b04da00e40708a0d16c626d43a8817d031e09dc02e832c857f10b44ec426f882a0234846826d82e610c460f417384da05cc05d84151a321c5c046426d83e205cc05d8131091e105404687171a26337c01b84e5231a187c97b8d1a83e310540f8808c82e710540468173017606760de80e7206105ce10b80bb02e607c497b819d0236397a0f8c0bb037a211a0cec1331c4505ce05d81bd108e05cc0ce81f11cbd067609881f3056a02ec61b819d1ca507ce15a8d7c83a73a9c3bd81f2833b2bd4861846108ca1f620b9d2f7017704c404e8415012212240b980bb04de010c0ce811500f20afc8c3845901c6336c53c8bd50a22187430f8acd19f906767ba8f7719e502ee20a819d008602440e98f7505aa01bc05d809104da0b560ce804302e60244244841503a6461c7ba80e3017612248c380e300863dd403c809d0c4e281456641d3812209ac0cec1d3033a05cc048841500c23b7416a82ed070236e2176c2b51ba90b56048826d03a509062dd85e70b35074e0b98091082a0d7c8088bfe833b36b40b9c091091202740b9821700f2067415f824124fe116416a81d30a22187430f8d3115122b320e9c48908b204c453a806f03a50b560488173033a090493f821700f21224098809d156a450c753878f1da23de430e8d87155e2b320cec09109120afc0b9819d048211648c380e313fa074e10b8079013a10540e942bf82e6085c15f809084df05cc120c21705a906760b9821700f202442448131095e105455a81ed0e1a1cbc030927f05da49c48c381b101c62fc4081819d0606090405d81518912461c071927f082a30e40a88a1709e509060f68ab50e1a1cbc7a385390a761c3c3bf85730d023a9c3c78f790ee200dc2018e010b3e09bc12042ed842e0afe20a827180c209ae93f801482e702442448415022a075c30c8091227605cc1388091082a0454808848f095e09ac01982bf1f823e1c26e8d1f05da349a15fc1730122105408a89a5091202747e08f870612025c54385e71e5505ce0488415022a4294138817300660afc1998b6116ba06947294333857e05cc04883811c4605b493f873e85bf0c242f386be857f05cc136809082e7024420a811503ae40444d28489141e307c15a8173186d09c620a811504e202440eb8489026212bc30c8ce115fa031c6ba42718122105408a81d7091218640488415022a075c808813117de09c46be8381108e35d2138c415022a0244808813117de09b6247802483a702ec3138acc82e7411415f4091882a02340488595012200049648e20812310540468001012205cc0738e331dca39920b9c0911ca2000620a808d000216540b9419989662f72000c415011a05cc048800101ce066467b82b51baa36c431381d2833312bc53582cc800305cc04880e700023b940cc82a101ae34a424783f122ce1c343c88ead1d6612da0ccc13101ce00047728d7f1872123c1f88198800309b401c92f9000109b661183f1091e09b40ccc0530066039c8b387030f2201dc25b8287033109b609883f105ba42246c7417382e6024420a808d04da4b2424783f105ba394c29b875d0f22005425b861d0da60f84376426da59236f2119c0cf1dc908660198583066505de2c1811482e705cc0488415011a05dc70d8415211a02320bbce1b043205dc687421981ca02745968b331662307c01981a506dd05de0678ecc82e7024409883f102e60b746a54173826202746ba80e51556456c6be4091882a02340b98177012107f63188fac83a70a8c7d6409182e6024425780c71a4a0ad40e9816d1f2e30d20e9c1d31cbe085c098861d1f2e30d40408589095220ec10c8f891f7a290436987b723421c0478e84770afa1d5427387f925ca08cc337897283a704c46bd417381220fec2578e2114d605cc1668d1882e7024471081d3070205ca0e9c0911c42074c0b6861d210e39020e9c0911c4205ce04d8c288123123c1f88173012200dc86184e5231a187430f9099067e05de073907a812305cc0218131012205dc97c8d4c82ef04c46a5409182e604c424783f1012205dc07382a3033239bc8e24177891e00d41f882dd095e031c6be8ce102da187441d91a10806459c1c1409182e6010c09884af02ee039c97c900b17e202444c88ce281230a8402b809100423f4412d867913320bf416f82f2833318747d6417782e604c40bb8bee82e7085c24783f103fa014c01a8173218613943b78779231a3a9c3bd87090c3a187c84c91db02c20cfc0f983e903a609c20b9c1fd02623524247803500a6085c1f8853705ba0664381877d23b601dc8c892e306c609b40a581730e461efc3cf87a483fb085c1fd848f095e0fc41c88037218613943b7918d1d4e1dec30e861f14d6426419f81f307d24f5413880d703fa3032138cf8919f907ce8b98ead0ae647ac1d48271029e07cc7f68738867f12bc063833f19e50e461c8813117da00e497c8d66872304c46b243838e1a) (ReplayFast.packedGroup 6 0x244046854d0102042c5e8803506fe31fc27d817101f20d5c3b882ee8217042c04680cb0002024421680250542115c0a5861d27fa517c941859d0b6231fc2b9803722f1052e04680cb00020204048842d238a1e3c7539173156a07ac1ba83868217032c11c40bb8d6615aa048c09104ee0232048c0cb011a153404080250002123c0488c6318d610b430f8f790f221e3c3c987710ef61a3c05d814b18ae13ec0858457274a062402790b4829700040658c6b085a187c0a740bb8002032c635842d1ef21e4c347878f0ef61e443b8861f011a15340408217004a123c25780fb0176315c53b810b977600d48d0919125ca1d5c335918a8177020410b84af000203ec0658c6b085a3de43c7877b0c3e009424780370a221d5c5dd859d05524e9c02782b3083902460658081042e00042578091199a016405d4091811a032c0408217000212bc16380c7012208d430e8427198903e6216848f01f1032e0468277019503e6381877d2411032e0468081042e01e40128001095e14f406580f9085610b40af8a59007a0aa4085813d8c4e0c940b9410b855200f452c80af01f60df43f883b31f1103e606581a50119032e046854d0102085c03c80250002032c07c813d145e411431382710ec20574085817d059e0b2c10a8ed524b64492085c1df02160c7493c9408827b02040468025027a085c03c861d052e0d441088760827b0b4406b80250102085c03c800102962f1c0b185b1027903e6065808d0a9a020410b8079000203e4517862704e205f41c98f8881f3032c07c861d05a2020410b807902f903e606580d7010200040b680f918ed05b6000808101ae0b442fb821700f205b4288832a82db000411a8bbc829f00040408037004a0a8c24785110eae50bc5dd414b85a212a4313829705460bd41ec83cf0442088a07cc5111791023620a808d0101024602c81f881030204048841521120452040c091000202040a7814b196610b40d240cb8002032a05dcb2f18bd02060008cb9029e12bc000814b015e02ec03780f9086202442fb8415022a123c1f880e5149a32cc0b6861d010212a4129883b0da63e2423b828f045a15f20a7c14b01760244012804b208a16b422587fd1542103c27784fd086200040728a4d148e292c639865b0066077423384610c3a1b3c7f740bb8122105408a800101ca29345e284570175052e0008c5f000212bc0638cb30896009402585ad081e11943fe8091208a105408a800101ca29340c680d58db21d7a048c14b0a9a00940a782a30002024420a8115091e522404d8ccd02be2f4401a80d518d605b430e83e902e20bd401a82bd1d5a1c3438785890ee21a3c3bf87b7080646f490d87c30fc1035600080d4829700040488cd9004a053c1518415022a123c1f8809b17a210c406a8c6b029618741f49487199a00d404090730e1a3ab415e82f48297024400083f1091e105408a814f01362f4421880d518d6014c768873b0f221e3c753877b22e6052c8c84239800232ea0a7c001012232ea0a5c3a9029e1d748b3823881ab29bc1664091882a04540128001095e02444d282cd01aa052c21584312012026c776414b8c3e3de43c9868f0f1e1e443b880252912026c09982b50ef6123c8c881630b6a0004631803523424b9492283630296462206ac415022a02444d282cd01a904ce00082b51775035620a81150002026c06a815f051204cc6348381199504ce7bc87910ee2105408a800107e204cc16e826d18c50a260008bcf02662eea06ad48d0049024620a811500020354048827718be0b04659415f895e10540af409180020a242168cb3051210c404880250b5a0aa40c78fd11f4d0a2600080d519720a2462f4277a912009206ac025000209dc215843101aa2f1213bc001095e031c6598025057e3de43c7877b091e00040128bc52322142c2d6804b0956080c13b42bf889e035213bc44b1fb6103a136d0c304d909c66608c6883f32f4406b8c6a834b1d8466081eb0a162d048b9419f99723d0c659414387463512030c19f22e5009620a8061028600040129089195d00960008143082a01840fc802502a20e0462e4025828600040128caf082a4224030402583f200040128cad04e210c420a828900c10096138800103f210c424781a5004a32ba0d2c1a504e3050c20a8061046e00041668c5c834b00046538a3f148607e4218913d18e200cc0d2426f82fe07fc8d9426d98ae410462c41f9882a01840a1800101362f0a0ddc627037507ce166811483e3189c0be41d3a0c618520ddc2d102fb0d442834173855e194c2838f8905ce3b1a0a8c2370599050e0008ca28177063c80140a9831a14ba048c0011789023610b808c800312bc20a8001091202440a18a6b02e6010c8c38f7512fe038c05d8431085a05440544173882a05cc000841503ae01820b9c061012200042448389028612bc0fc80bb08623bda048c091028610c42168c2f082a000480882708287024421592c1000104c65c580bd8396150c244856d09da13e41824091800202ec0e58543091215c435e925721e50006048800102e610540468f9708563dfc0a1409182e6105404880bd011a046e07381bd201502f620a808d095e02f406380011a4a05cc7cb80bd00020fec0488c3502364bdc72f40bd800205f47284001882a02340b98f97000205f40b98415017a)) (q (ReplayFast.packedGroup 6 0x2bb4210911d025b1a8c1924031844e00c409681a301ce30e47728c22834712bc0d1805913bd068e60a8bdf0586160c248861f245a25c43c8878f187230143a78ea7039202d44d8800903d64dc434f412d8062089c257814f025a0b340d18224845318c41d4422581ce0fa483c8e24834706740738ee503aa05340d18db1036e35a20d1c491101a344c6d8826720b504b60188227051e068c0968dfd01a204547a781eb05f605346ae90490e6a1ed428a8022825b034409682291b8d04b6257805901a2053409682250453160c41982d4844b160c6e78d4f1e9e05a40f582250e821e5491641a38062068c1d28d048347089c018828f095e053c2c1922d03461e3c753905b1a51068e2c1922d0f1e3a9c3c887ad092208a40ed905b19ee344c29b81b503460c7491385628453124430f8583245a1e5c3da93b70f321d0c3c9868f0f1e3a9c3c8807b025a0d741ab8953245e015416282291a9d0d76248861f000215346998cf70dfe0c060f583aa851f0a3c18084af00b203441ae931302290d76068861f0922160c93487990e8638947f281c31cc235fc7a781eb1d5d0c060689466851f0a3c1d28d28845301440198169060201cc1ae822886af01441ab428f851e0e9602882c306af187c248873b23b210ac3898ea70f6a1e3c30192690b62497c08a428f8392000430f84910bee02746898d051a66010c560858324d211943c8879900f61d0c151828f19ca0424558906105c2501a147c1b91d5e07ac0d4810106ae0a3a018c4af029e00c41d28c48872306f425481fb0a923dcc34f8fa502e706f431380e707ba186417e817308ca4f5a1a7c4a5088210848dd4171a13a004c05683af014900c6257814f044e0e44018800102e20eb41da92d3076204540bb8e6100022e5424984a903922b0423382a30c4e411418a81eb04f2411c38887411d5e36241a7824b247d0ed600092d31a650eb600092d3022a34cc4a98dce82e3000471a83ad1cf20a8c7338043173e02740e490bb0a92007c010806b1fa221a40d6825b077205c2018c0e707220ed401883b11dca0be60008e60806345941dd80311c4a039c8c3846709520a8c31385bf26463dac80b91bf05f25072018c49301ce4be477281d5029a004c0188db11ad206dc4069167261e40621ddc0e71a263b9469443b581ce38d47728e668763000471743af88ce0bb21d6ce0d1a72254c6ea4391800208741c84227895e053c5e483ad075e318c3ac8226875718c41d542278002331c52c86310752089c64c43af800242f466343ad8002331c9698ccc8753110485d851507510eae8f78149088242ec28a9027278e01ac29685250a8a0f943779105065d0ea6035852d029245421d3d2d302290e960008c431436380a1d1c02121750e7e0908c98873307ac8fd4395a17a07ca1c9cea7129d0e4685e8e7887130a8c3138a3284373eac093419f820600dc29b81b5033e4174850821b1dd5055e18e899d285a2ac491c815706a50e1e1d783b326090e0e0008e56870300046684339891e470a046c08d069232da0c7c4911a4d03860008e76811b023420889b500ba03843a8829d08ae063c01c896b06710ad60008ca8811b0ad4846808c86ff000469e408d811a0ad615a83498002164465a42b5996e423465b808d8692063c808803908ae27fc18b896b011a193433982b48693038401c909e856b115c37783491ff60ad21bec47704c50a267d98288827f0c8409f43758002334a1b7c71501710dae0008cb486c70004632435f868a0d0c036831286af0c44518434fa20a4cea1a6c70d016d0d2637783b50dc90cfe0008cc6817713dc24280bb06d6258a19ec39501610cde30a82791df90c0e22085bf1466176c143859d06050cce63f8cd9036e3242196c49922810cae01a84330ead0ca60008e4c811b14bc8b5808c864f143c79f429988820a6213bc68504ed0c962518f6081ab151c06a40bb8a8202ea18bc1812735029e34480a6860710cc3e542cf86860b3a17cc4a306790bbe01b889285db110452442e7807a190214cd0db05310b562488a38859f0d341a742c19d0227bc73b42bf822a383a15ac3d707ce063c8da42599caa34840ee8df484ab27941444171862e095412c8170856743fc28c8352852f134c851428f802e4daa09fc501027d0a2e344931e8513262416b861684f30f041de861684ef19cc780422b845608b417e42718a2a1602136c70b016908d626e823484a7081436d857a84733b3442381bd01f908d621b920c84474b4c71c4211a38e35d20fcd09d00d20a6c51941dd8926395c4df8dbe83a7395c8c78dbe833f41743d8827882e70b3c1e982f882e3056c1a9416d8b3a10120b1c6790bc9057e0f582bd03a5053e26b8a6a82972af455d865a81ff07dc07f41339ff63cba085c0a1021200ba07cc627219d032e15e81eb064d024618f8358811b063c296408180561712012d43527490006012808d291203e404880af011a020400080cb02be3de43c78ea722e62ad40f583291efa0cdc09940cb81960234012841502160a8422b863125e6516494184270b5626ba085c0810122009403780af011a153410b8001095e03ec53b82a908ae042c216819e8217020410b84af012202bc00080fb01f2187c2478f7912de1e3c6598c7305163a9c3bd91c90e8a45cc4ea91ea81f300040658ccd085a) (q (ReplayFast.packedGroup 6 0xc400e814703fe000469941ff8002038424481ff022a08b46e781cb24e238ba116cf8d1b1243f426e934d1cc107fe54b8e60828f44ec1bf80011d0a00042ca8115028e364c1868dd90f3639aa0a3c45f0856051a00ec0bb006212bc0a7801d03fe0a648378f7483ff2e7469b8e7f03fe38cc021822d08820a8c85d91fb24be3f44010820f0b8e096c9e38369289508b630f8d371c16124c6e991410e263a9c3da878f1ef210ac90790550c6201a40a4821483ff0144073861f173a38cc8c3900b08c2119428a8577204e1b0c1e081ff045a492c14f93da803b121c022801d227e295468c401d808a44fc00e879b1ce610dc74b84870b4a08f200ed2c9003a011489f848706ae0d741868db686bb44fc89b8d6e86af011489f8dec84cf025c7b7822589ee121488e947912c502ee01880bb044a12bc0a78001198e29647014225895e053c133822509ee121488f86bd055b000465f426783f20e0205dc4af029e02ec13384af199a0b341cf4267817600c41334277888242ec28a806b1fa216ac26a852484cf332c6318435199a000466380510c3e110428a902924be48140f585b10d8602cc8a28600817700c4257814f04ce09dc1ab82cd227a112c27b8631017614942978513032a0cec156945886af12bc0008e8502420b347084277a58e099a011d1f708564fd40114267806204b41c0836300020144669861f05861ceca478ca8825b00c4a468a9f195900c6018812d185e099c13b84af141e053c00082ed1861099e018812d185e09dc1338c3717b612bc0a7800118620d5c600861f12e200746084357895e08e213bc031025a2f12133c001258e30c2113d2df06b908462259023081504b6096803106520844096803100024b2470e421180620dac096d0bd25a604b40188d1f092612bc72982111be603f42c1822703d60e4c82342278b0647ec6de81ed12d9084609680311a3e014424991651b7a089c0f580b30e1a1cbc8248210844f00c40968e530a2a347c02884af0af61b0c22189d3249504b6963812c840315341ce8c72825b00c4113812c83ef254c6e2418f8da20e2a096d2d318be32ec10083571929023e249818e806300c4096808f04ce526c0d140ff83ee432c35580fe84cf12bc0a781a304ce000450f84ca84cf000413381a3189e2f84603861f12e2045413b8c3a84cf068c000879b187508d60008c4e834700045e5417782422f02047c031025a4b1c257814f02ee068c0fc8be70872483426e8235183a160c620879b059230345fd853703da023c9b1423584ee31020d1c4af029e05dc0fc8bd082ef05dc0d182770f36187c257814f04ce124425c87910f5a0eb45ea823517ad0eb6257814f04ce124425c878f1d4e1f7c027902a834705dc257814f034600741d4c61f0759099e2c183a9141210dc92f854704cd0eb60cc8c1312e2300a0d1c177095e053c0d143a989463dbc192843724be1b4413341f3a88e0c7a0bbc4af029e2eec30f8491003a2f04934878f1d4e0b0c05a804f0fbd04b6018812d03e64b1c0bb41f383e605dc113c4af029e089a11ec5f7094614542a48aed0d3217aa113c045090e027421c84a30a2a10845c38227223907ce0bb823d03e6523462e41f383e60d5e248861f06ad07ce64981f30fbd0e963c78ea71de647ea11ec177040312bc0a7801d8872128c3ef8515084201ac00e820527a507ce2d6811e82ef05dca4d84af029e12bc09081f281870f7406d81f7047a030c8a88201003e069a1aec549154e3e7c3af4295859a01620bbc61f09220a5408a92690f221eb4000817706ba3194695879b19f2525c9b1435d8c3e124414a811506af1d649344295800252342ca8ca884ef039c14a412d806204b49638277006204b4000949b19a509de09684af05a2053c0f84219895e053c166412d806204b413b821906ae12bc0a7800119a629c40288493094640b428a801d18fe46640f590591921007625187df0a2a409c009801d107e43c21abc277095e053c31583e927aa112c37686d50d9e0d5c2d2812902fe454414d85c11dad0d5e31583e90dda1b3c36a844b27aa50342ed817f0b7602a210cc21900610a3e1438e8a84ef12bc096814f04320a3c650800119a610e44a98c9114e242ec2a4925f0a2a01ac03485bd0c620c9476a86ef0a4a13bc13b428f843204b4257814f044a04544a9800114c2322c118c5490c4e1fd47c4817d041246a210cc12d095e053c10c4225895e053c0fcc4a5086e108431385bf04623c9c0fc421998d600041a78c64825b165411284af029e08644a98115008a121c04e828f165610dc2518e97241a13bc096428f92a60a3c08a4219843234341ab8ced059234c21abc0011a7e160c0198169086e483426e9363225a422a10cc219090e00041ab910f19cd08d611a9362843312bc0a78357022a086454684ca86af12bc0a7828e85db10dc9068e97090e027492f809715e10a3e25280450872189c2df842103f21f4c79342679d2e2bc49064225895e053c11282fb0002121c133828f221e3542147d1371aaa2a6470142678002099c6ed8ae70995099e0b480330b06099c901842b241a13bc74b8045090e02742518421025b408c5c385470259099e0228a7919fa1f4c1768ecc844f1a8c1c54225895e053c3cd8001008a121c0d18e6d17021f4c17f41a38a92011424384370946) (ReplayFast.packedGroup 6 0x12240eb8fb71f8219cc29e809d018712a41848f6f04c501f600080c318ca01f49698c6a81870074257800100fa00c40a780c30c4e032c530817d1f121d8466082cb02ba3b52065c01d006201f400082230187334c81485150882030a03ec01d006a10cc248861f00023de419587930b3a1a3c0dd8c65031e3172013c685004d00c6018807d095e053c10e80ca81ff09fc0ad40cb819600c403e80d1003a10cc257814f033604e40a6946702ea03fc85e81fe81ff000421983ef05ba08a407f41758866079c0ff8f4f03d635c478d817483ff000408a89291b29079e1f782dd05f624a46a441398002034410c81ff1fca079c103800108660fbc16e813904534c945734219954e3e7c4cd41ff886607fc0008207a17a39b20ffc3ef05ba36ba0cdc07d0196000401880d1003a12bc0a793ad033607fc9c580ff806a10cc248861f1ef20cac3c9859d0d1e4c1c07f41ff800242f471c419b886603440ff84af029e0d940cd8fe483ff000487d820d28463d3c02781151d0a1e846c9419b80024eb40f38e73027300d421984910c3e3de419587930b3a1a3c99580ffa1aa45da065c21900fb03fc065807d003a04e4219908925a6000408a892919cd04e607f84af00fa053c00092d3151a345482284bb1f7a1ad469540ff803a032c03e8031033607fc07f8389000200d4219811512524af45598ab7027103fe000843301fe04544948d6a83ff007401880e700a200d421981ff095e053c10342238c4e0c0a103c0e7000210cc1c892d31ad60dec6d9419b856200d40008433026a4b4c08a918f257a2b94570813881ff12bc14a40cb800212bc03e8031003a053c0658a931c0634f2065c0ff033600d421983a725a6124c0008d9302d2201406590ac83ff157c201862705460bdc15e85ef0e75066e0738001006a10cc257814f0446461c805855f0806167423284a90c4e0a8c980932304560bdc0a9d2b3283903fe09a80ff074e00044b28493006a10cc8a0870d1d4e1dc43c784030bde12da09ac493006a10cc8bf81eb23f2411c0b0870d27960b9207fc86b0002471c71c407d81fe00c400e84af029e01f409a8433033634344948ced0082160c54a809d1a360a8c0ff845b040e1e44430861d045206c40da92711a6233f42328edf27f645fc0848ab102a607ca114c0011a7e00d4219919709ba481a103c771071e34c20ffc0011a7e00d421991f30f2242ec3b890d91fa1066e073819b19da0dec1f48cfd037a3ff20cdc0e7029a34c209ac19b092204d40ff82a30c3e00d40008433231a0cac272859d1fa24f7a0ffccdf1e3633fa09ac19b026a0a8c02080350922000421983ef05ba187c7bc918d06561e4c26e859d0d1e3e0c86a932b040e07fc2a4917f063608241078ee283ff42ec67c4135892210cc67f8d830f221e4c3b8868f000210cc1f782dd1a2a33c485d804f0269066e21982b1006a1244000861f231a12dc19584e50f2616746738cdf0d1e063e86a90ba826b0104966407d803a00c407f8135095e053c0cd81bb006a000421983fb0546063c20190c300fa16749f48d94831f124c0c7407d854600d4219840108060e3c26e859d1fa207fc114917f00fa0b92114d0bb1bb507fe4a98e04833706ec2198def1252254c7238d7122de36e20c7c76f0ee63a9c3c99047257a07ac1d58114826b12bc0a780e7006a000421981bb026a21ac8c3855f08ce430c6ca8ac30546066a09ac0011c762d4c11440ff81fe0072082c293040d03fe08281350546063c07f8d450c3e0cac2ce93e881ff0a8c01a8433095e053c0dd8bb92176110403580691fa2497c2ce85c708061dc476a80fe8377014478241359a3200d42198e4116962d1c09a419b8b4e09da0c7c035000210cc7428d3d174a2ea409ac1391ef1041624984911a8900c62578031029e06ec09a801d00620414000803508664b4c632811514be296c09c92bc826b4224018410580624b4c1c04071806a10cc8c6807109ba40ba07fc0510e061c348de943b23b1030e296807d83d605848fc4031803a12bc0a7807d006200d421983ef095e00046688cd314c2124430f812105ba463408a8c8b09ca036c06180ff18f100c621a8035086600046698a5b14be319430f803080fb42f400e8135020a31ac151844127fa16740c7807c820b007421a8035026a10cc30f81050ead04d615a90bd003a10d409a8cae831f14544c64135806a10cc30f8c5d147e290c018c1350ead00760c7801d006239440cd8329095e2d8c0a781cb940e0a620cdc18f003a32ca0c7c18f2276007401880011cae063c2438a551c41063e00e818f00022a7c65a418f8062007465c412d839649c200ec12d003a00c4623818f0336000414c8c428337122407391871845063e096801d179104b600e8031025a063c89d801d025a068a0c7c001189904b600e8031095e053c0968045227e289c0228487223a128c28a818e81c30b0c30f84931ef21cec3c8878f00121d3c75386970576066c05b40bb977605dc5e8401d806212bc0a780bb003a07fc17c80e1000212241168d3308b238ba116c489045a04540739187076108b65ca822d017a373a17cc4af029e44ec0008bab09950a560a7834e83ff12bc0a7834f0039051e0f08170803b02ec01884af029e00740a3949b01a207fc8ce82f883ff12bc73f82951ced051e85e801d8176))))) (q (q (q (ReplayFast.packedGroup 6 0x21a20b8c491022a0b0c92f920f0b62013c30191450169038630f92290f221dc4861878f1d4e008c09a80bd018607240008071095e053c01880e117ea28045f68ac1054626c423381eb0b4e0c52070c61f24521e3c7538023026a030c0be917e804702f40618023000212bc0a7803117c227f48fd90bb041e004c01090ff24ea2f62061c023011e00c40b880c30856038460d8c0b00023134248925f217616c40278dcb0e261ed4161860281c300c404780c30856008c0b8861f000212441f780e105aa160c9348c0722f61e5c3c7920f0946497c28a85310f6a3a9c02785b10166449c30040e18186023c011817107de10ac257814f00e212441fd811505f6483c8b3804f0e1a0c0405940c3811e008c0b880310186038460540c38c3e48a43c887710f1e02f40388031026a0fbc9c180c3071e2ffa0b8c0310bee0fbc5eb817517c9008e05e813500e20344a33808f026a01c406880bd233a000401883fb07de12bc0b88023022a0b0416a8c0682e304d403880d1017a05348ce80010062030c62680238a2a008a09ac00100622f2c05dc0bd00e2520c04780bd00e200c400e83fb095e04d42458bcf25a610ac92f920f009e02ec5768597047a2f4205dc4af178202ec4c28bbe82bb483c0358013003e128c210886d038a0de418c82b2826b4b4c5e784af17822f4405d8177257a04d40ae8791178607143b882e2826b04d45df415d978224a45de408f817a01c4257814f011e039c97c81d50c3209bc7b883dd0486081414d81fc811f023c01881a2811f02f40388031003a12bc0a7808f25f2004c98792f90026075430c84610516119400b80e71dca053454b83dd02ba419c0d381f5035205cc1ee828b08820a6c212842305e6170ca23930282bb039c0c7817102b9063e0618c2882bb303462a872917f5023e018808f00e202f40ae86bd1d7105769698071006200741f78bcf207205742158bbf177610d45e885370586497c30f823e82bb0fbc5df82dd17a104b62a181c7060d02f60188001187604b40ae8299017905760188c3f006201c4000815d095e053c1a78c3a830708340c1415d806231040188071025a057405e8c130b0600040cc8c3b245a1e3c75391fb02fb07ac4d8415d806230fc000815d00623d7a0aec031180600741f78031025a01c405e84b3182605d40ae918e82eb2f5416a8be682bb10b421583a9181a313c5f38c1d241e013c4c241398856436c62741359776463c5e0412d825a01c401880bd01ce12242a8412d806201c405e812d1806046c610412d80e200c405e8199092630fc00e83ef0a6e1bcc3d5812d17e206dc2728ec50ac904b603882b10179041e7c28bfa8187187c24883ef05ba26cc5f4408f8002023a05ec031178d023e8b28bca80e300c4038808f141e12bc0a78001039630c2047c031186a007425780c700622f6c24980011862023c215920f25a6013c61b861f017a30444c29269074a300205ec031000230c4907804f0a2a128c249801d07de45948e3907118022fbc38c803709ca06dc0818136811f00c40008c3100e20074257808f1802459460880fd125214145f7408f80620004618801d07de0b749698c3680e32f14018c071006212bc00e80c7011e04b4244809d029e14f406180bd09521d8466086d306123dbc0ae84d30bce3f4c3748a3507663f82061c0710a7a12bc0968489013a053c2b586b9018602f6038812d0062007404782990179023e018801d00e2023c257814f0a7a032c05e84a31ede072a047c01d095e00c40638071006a10cc0a7813509ba023c66081070c3a463428a8338820f3304269853d09523dbc36981071e961ae4144413580e200c48ea8014817b12bc063800102e9023e25780c7197606ec62f407180e204b4018801d095e0004063808f1cae34940dd80bc811f12bc0638433026a063c0cd81bb25a6023a09ac4af018e000409c817d034204d469092d31a4d068625780c7000210cc0d092d303a634820d0c4af03ee25ea0bec11525a637ea09cc4af018e000401a8433029e17dc2488139026a45fc5438d2102fa083c16d91051506343a09cc5f7086606ec09c419b9a0224a4670418f800204544948d76811f37ec4948d7c80e3023c018812d0002395c9098d25092601c400e417d895e031c09c8d2727a20b92047c031003a08ec25780c70002023c0bacd2103763962047c43322ca04e425780c7011e01c209cc4af018e0fbc4bd82dd19e501c628a84a3095e053c85d8071088201ac034861d084214b47aa93b122a104b625780310002007465a80c718be06ec9698cba817b4b4c72f407d8d0e191432885af0bb900c6018807d017a42f4068919d091211640008e26817b01f4257814f017a04b400084af0242334c1688a610a0d04b685e807c817b01f4257814f072901f609684af029e0074018807d027214f4244809d031e00040cd8f6f034202f40ba817d1a29068614c8d3e833712a42518d3e831f3e3409c84890866124414c81150002339c30f8f7902d20cac3c887931a2a0a8c2ce807b0d1e49c412e91db03620c440038a30825b0074018807d037612bc0a781390a7a122404e8f8d025a12a404b83091ede179c05e8f2b269a05d40008e2702fb0e348c341758a7a409c3c281a124b904b60008139091210cc14c81151b2a450c71d812d1bb504e624481c08197) (ReplayFast.packedGroup 6 0x127c096438f893e150c4ac8f6f071d0e4e1c082de8723262479b41af8a9212a436986230cb2262479b83b7035d0e3e240849f01420e3a175c1eb03da50b416f4187830e0baa1c7c0970a86028427a8b04830f18b415080f1093e115475592ef190e017c02e818708ce50ca175c62d01e2115415793ed05d6442a1c5c1b505bd0e260b58a1884db0b0c1364293852601b21bfceb1054200f41bf4383839202c21c0d1670e1a372a1bfc4550c663aea1bec08d05590cde0ea8726851f0584147422184420cda05fc4ad017d0c9e2a28326859f0cec16740a9889602a2094c96b025104669be811885df1394177437b80ae01445fa437588ba00421b5cae3016d09b6136945486d305f4105830d03350d9e0b58a56867b07ac0f68f7d05bd0006000833c829700040a5436580022c521b1c0010b650d760008a2086af0004511434f80022baa1a4c001176102c600080b0867f000453243398002298a195c00119ad0ca60008a66860f00045d043038002385a180c00115750bf60008bb285f3000458d42f380022c7a171c00117990b860008c9c85bf000464642dd80022ed216dc00116410b560008a908597000472742c18002397215ec0011cb50ad60008b6a8567000466a42b180022eba156c00118890a660008e74852b000473d429180023822145c0011a690a260008d8a84ff00045cc427780023662137c0011b2d09ae0008bf684c7000463d425d80022af212cc0011ac1095e0008d78847f000473e423d8002314a11dc0011d0d08d60008df6845b000470a422980023742111c0011aa508760008cfa843300046ef420b800236d2103c00115d107fe0008ddc83fb000460441f78002375a0fac0011b81079e0008e8283c300046c841dd8002312a0ebc0011c6d074e0008cce8397000474041c7800239520e0c001174506ee0008c50834f000460c41a3800230ca0d0c0011c61067e0008e1e833700046134199800237aa0c7c0011c7905f60008d6c82ef00046554175800238fa0b9c001168505c60008b4482af00046644155800232da0a3c00114d1050e0008ce8827b00046a141398002342209ac0011a2d045e0008d40822b000454740c3800234ea05dc00117c5023e0008c6680f3000469140718c6a4ad2033c1db007245fc0848549156208248c98f7a80630df435d86ea8047019c17e401d81c60b9c2aa4001804601c4018808f003a115c2c884af018e023403c800116ce02ec15480c30c3a187c72c84a91f121b4c8eb80e18b560df412a40c3803a164419c838300022d9c257808d022a160c03c825924d215243c887ad0ee200540e481571aee13940dc905d0be6159a047c01d00e20d22018c01d0b2200c41944071803a01c407180c3011e007403880e30072008c15784450136115c1f18115012a013c08b801d01ae0384494842d1a2a26141b38db2822f00740718039088a000471c410789ca067a070c0011ad5023e00e807101c6023c061d4210521023e00e807101c600e40188445076101c600e80d700460004047807101c20a842c88115070231940618c7926ba06240278985020e322a061c01d08ae164408a8583000232fc06187910ee2468c82e4107a67632fa070c001003a164465440c3803a1644916942906e9023e04d801c80e300742c8808e8047008c038826b017700742c880011c3901c60388023a906008c00e80bb055a02f60718489230d02ee00e80bb01c6329205dc01d194a00e412b408f867e00c605d80bd000200740478b67095e023403c84cb006102f6000808f196902ee00e91350061023e00e844d022e00c401f82af0c4e507c09e4031803a3d0c00080310046007406b808f090e03348c38e1c811f007406b8cb48063008c01880011cae008c000801d056e3342018c03100460454257801d01360232018c0310046000472c80010062008c0478d210c3e000400e8f5d108e07740e48e26811f00c4038c02306d500c60188023003a000415b8cd28063187c01882b7003900c6011803080cf0f64a15403180020ad4632801d089e16b415784910b0612e43cb87b5058643d2011c591003b0074018800100e2287c01184af029e02f403380c3013a12240f082de80e301c401180bd00ce051c05d4023811e019c01880230002313c14c80ba80cf00c40338001189a008ca26406781c202f40388107085a10ac047807900ce02bc0188023145630746278515241e43940278069130a30348fd820f05c20a6ca034107800204d405e80c300e2023c033803100464b4c08a92bd12521e440838771071e309209ac0bd018601c404780670062008c60e92bd12521e445fd8771071e30aa061c0c301c301c4a1480bc818700c40118bd080cf12bc011803100e202f4061800100ce053c070821d17c103860188071004602f4061800125a6019e6278be70272019c0689467041605348ce8c0d03d62fec7e18142818700040188071004602ec11a84af029e2f8450f8154804702f409a926d000202f401881350186072401180e1189a0b0c0b8842b0922497c90785b102e6451430141718586187c1f79229269e1cec3c8878f0a6200243a78ea7057626c41bb81eb035503860118135017a030c0e4861f011e12441f780e1085605c42c1926922f61e443c785310e9e3a9c16189b123b207ac0049371035505ce00f804f1de6)) (q (ReplayFast.packedGroup 6 0x1b4c7c4862313161fd423b825481e344540784067815e019c94381a480cf008c03381a308ae06247c680af02624ee40964131808202bc0ed8f8907a202b42328112825b3ef47c486c11316151c3fa40678046068c0e18a1d0312115c07882b500cd03c61c38f888197017406580f102a9044e8368f030fe903c601180af034a3fa45d3801b08ca04b40788112825b0d1410a87f4822706247f48ba7003618941a884510226145c80240f1804602bc0d28fe9174e006c23393a500be0b5c3fb40cb815e008c2a4805d095205540d28625174e3fa42288351045e119c00d80cb01e22944089c18900763fec8da93bb278903c601d854902120284254886d038a50b48c9830b063e0882065cba71fd2006c2338023015e06942548549045e1894a2193a50042017c154803b09520b5c3ce9425054a0882039c42f092e00d40ff81ed156a3d14856870d0e1e16840b3877100e502ce882903680fb014421789c322e5017602e8fdd073d017617b807d00ba0b84159805107de4b4c0e984970726051c0b5823080fb0174011815f02260b8419e854d006a4b4c31381d3026210bc03e8f4522e61dbc0b385a10e1e01ce200911306a901760b5802300ba0b840c38bc080bb189c0b5802300ba01cc11592d307de074c159849700ae0e4a039c4fb02be45b4171405d8c4e008c02e822b0212189c25d82e3028e122c01d818908ae0abc182850102c6050202ed0f9025a0b8a011c023019631dc065802304f20a22011c02300ba09e406582cb01960aac13f815303410176065802319664f040ab402380e6008c065806f015e03c40d28051052205a4148805d052a06e49698299092e368411485491f121fd41e181eb171a02ca078c0730046032c03780af034a055a039c315037e008c065805125a60a6424b829100ba0a546d082290a9205a4155827f006612a411783230e025154039842b01e10c8e24b83f10c4e12a40288ea70ef641c491590470a1610ac0f5841f0fe216c486b405d855609fc04e805c862b032c0ab82f994ae29641c68fe8826312a4217838e81970be40658023006a4b4c5d384510c4a120c0988c7885f3032c01192d303c210bc311826916b211dc3c08715064508be10492b281e30a1c11740cb819603c4055428f974e1194233828e826310bc098807d0ede058450141a59fd22e9c24180f4819703c401180cb034907be753870903dd032e25492d302aa032c0e381d9885e430c3b7877b2336142c24b805107de41c2065d2d303b20c1c06581ca83b310bc2548035057a14f47e0922b1fd5069603785f725a60be40d2854d09ca076415f915d21fa10ac0fb927b043e3ef47c48517065e457c29741d98bee076411a41a5813a4b4c0d281cb03820c1c89141a58bee10bc0ec81a504590be617081d903a503c607882f782d6189c115cfe906a20e32078c0f10046422411542f38e520f74058422b89ca4b4c11582bf22ba43f421581f703ae05ac151822f8a92189c10f87f51f1207c428b820f07ca263c2f1422b806a17dc24b842f03b2430c17982f90ede1de4753870923ca07be8b98ead21da3cf48de40f1804603c49e0815f04f217dc64f92d303b23342078c16b004617dc07882b306924b4c0e581d9045a063c0a9c0e70c4e12a4151918720164c8c17b822b08ca054a0ecc42f092e00d40b49455215a1c0c38081ef0ee23a9c3bd840308023ab48cd81d90b3e0d82078d0890c4e008c0788489013a05ac117407d895201f2078c4a905c24b4c0b481d300fb10bc556838f0e01008e011807d17920ab40df8c2e80fb01f4078827989062e9a0c9c103036607b403040f181e2008c5e2415f893e3e4a078c07d00464b4c1c481bf0c5a127c5e58bbd1f222f3c316815f0ef603c45ac415f8c5a1dbc0af92f5218503c621580f082bf27ec1c6407d80460b8c0d1802325a601f40d380e701623b940cd40f98da618ac2548989280101f60ee826b00fa06ec1f7849702e607f42a487f503d645cc386877120ba430c0cd859d085603e203ec09d06ba0d5c02ec4890612025c2f38f2b269a02c2011c07d00ba008c055c625093e02bc4f18f890da60e7202ec07d0156008e165815704fe0aac22b80e30072189c157805d1de2008c00e40f1893e03c48004131893e18944f180f188ca119c098407d80fa02ac078413180ae125c753877b22e6057c75640f18c4a114c26484531e82189422980af08ce006c3fb935905ad02ae31680f1093e114c2cc846701560abca2e819303024d64a1940e181de325203ec39f02aa01f412b92d3033e04c4254808d163a0b6c05782a90da6188c0704131826209e405840e1a5e603847c4427983820c1c9c34131857a04c405841738a6e07b4a344131856a015c24b8da103ea072407282a9208a0c540f591730e1a1dc49c4905c80fb0554098807d09120274254853d06124d3404b8f6f0bce05cc795413182aa49fc03ec08d015e12a429e8f6f026209e47c4405d829e189c15784571de201f4763805f00ba3d421cfd42901610e762338254872306ec07182b2861302742448308851f12a431186d30fea0e4432c41cf839e00d475b87790e1243b414791bc872b4be4058438fa45611dc5db41bf8c5a06fa096c38f02590e1e0208109070e070c7ff427993161d8200dc6db08ce1194234849f003609e4060412d8902) (q (ReplayFast.packedGroup 6 0xb0c8b39084805b03b4065802f0346008c0988043005a07d48209165037a095c0e381d908c202b2016c06d005e03b4065849900460fbc29b916703a21e0c37987cd0e6e1dcc3d5813704ae13940db905d23ca41242b2842b005a07ac2f69054826f00bc07680230196068c09891c7005a073c0584131805e067c076c02f01da02c40ce80e71dca082a076c0e7005e03b40588ee5029a05f2076c3e901d903ce2518421278d03b601184e5006e06dc081853701ce01b424c83ef01da09140b0914e81db008c29b806d09320fbc0f59468814706dc08180e703aa0f74121824703d60584396406d804605ac017803f0582039c03681e7014609dc076819d05e60862076c42b085e03b411e40a381ce0534058406d805e00fc0e682c080cf14c498d8606805f1c1424e8023005e00d49e08067093211440368cb5085e028c6429041233231cc28590c3214e466a051c3ef0a6e459c8f287830efa31cc3b991eb030a14ac200406d80460fbc28a9165238e32141008c730a6e139408181d10e4204da033c02f007e29c45378023006a12742a6845100ce334c28a91c722ca439463f8333192213940368407195e167405182050261028e228925f0b7a42ec01080130a2a3cb42bf8465079a4bb42e792010cf60982036c1030eea1c7c09b4067807e008c1f7849703b231fc8208c9100ce459c3be4067807e008c0ec8c7f030a51dc8cd402fa78203bc5e240238046140c011802f02aa019c017c5952592067a011c1b500460df404d82ac804706d4079815708c211944f88f7102be15e48138023033a0b2a011c29907e2142c028806f0046055c24c8469015e08a429b91670f061df4165841f263a039c2d8842b1fb20a240ac803302061bd412481bf068e0f4c0368243014600ba0dfc2ab053618c42f1415f836a03cc1558f7103d608140fd822902be0a6428a84412039057e29b815f004506d60798483036903ce0df845103be06fc24e84c301e632ca0efc705037f06fc16541cda0de0e520dfc15701ce461c0d041b5a78232ca0d7c43b24bd0696251827082c7083c0b1418d831a11944f1418d88a2127428a8f2d2836058a0c3c141257e458a0b1c51521ca058a07ac0f50ca9058e882852c82bf0b0c1b78a9a829718cc4f1414188fe111c8004087a42a4ed431780f50bb60a74043808b0b8a19247e64023804608fa098d151200904b62ce875b04b503e61708121065503c6195805903a502ae06b823d00b2077204bc0db207e007c1134091837203c2046c09f0121018610581d70a6e2a6a022c0d1233900fe011876d01f204b404e8023090e025c022803f011a02ac057844b25a644ec887920d1d2e0d7c27784fd0b4a132c0a58349069e07048f78103036e14dc030412d81f20552030c1eb00c103e6844803e81574bdc01f4067a91a05da01fc0230eda008c0968023026200fc96981c1060e132a01fc13100ce02bc01f80f90a9a008c0e982df07161f7c28a81ed00d202ac0c3413180ce03e40118131008a112c0c6413180ae125c1f8815f00cf02bc033803f004608e4098403f8046164401f836303a60704265403f8282008c226803f01f2058c0c6c02308be015c24b81a5031a0c046d08206834b0d3c6d0825c831b008c04e913082c7015c24b83f10282057e1c980f8828304c4011848700ce0ad426b81628263019c0aa40f981f21db401140f9804603e4096c2db163a132c17040f9825a008c07c814102be04c4159834905620bb40e5413180462a7c098415f81f205040968023082a0634098c023015e14f40af8f8f0262078c1a2834300da1bda0a0c0af00ce04b407e8023034a0acc158848715b605020d2c02309ee057c9a6833f0261063615983490562132a050c79b01420aca096c06700463d0c15e40aba26e119483640318da618ac1ef8031015502862a481cd1f1d019e01180a100ce04b4170416782061d743c1878d0e1a1bd439b80b505723f1a096c0a109ae0b6c26540a188fe111c316900080cf04b405081670162008c15b84d70592063412e822305da019a0c6c023089612a4011818d08420bb20c6c023031a0c341a784ca80cf0dec03381e0831b07f44e281dc82cf0284096802309ae059c0fc81d2830f03dc171826303ca05a44a6895b1e9a06520b3c057092e0fc41c940a18142059c344821e82cf008c26b84ca8143051c050802309ae059c17f80970bce063487b821082cf008c26b8467028e02ae055821e82c7113401f80a105fe103404b9152825b008c26b80f9025a05040af82b3059202c20afc0230a7a3e3c0ef80b08283008c09882b303fe06ec186826e826312a401184850a7a13dc88f8f6f026202741848413012e179c338927b0cb504c629e8f8f090a13dc88f81e30d6e0892096cf43056e0aca07cc02309ae03e41598349099503e62a480a10952008c242826681e306d411140cb81de0232055c51701f1017628093c48047008c02e80af27820a3a02ec023237202c2011c0230156008c02e82ca804701740118fdd05f1019e1f884970701008e02e81570162008c0a682ab04fe0e3202ec0af00ba032c033806f034a03c4057806700de008c0a081311f7a3e24311887f13164f3c3fa842b08ee09a40964141815e008c033806f142204249398467035d04b696981c681e3019c0378a110046445425480af01e2) (ReplayFast.packedGroup 6 0x14005802904b2001c11140058162002c017802906b61e6c00282590522152402f400580160724017835b0f3600a424c8549001e06a40d5801706f202b423080051ee610ac0248289026e0144136404980520014215810d0a92053c03a826b001200d43b8817d08060a7c9f3400f801600bc1ad802903d6015402484dd09ca003c1358161000a00d421592dc8093002c017835b009201d62a4802900bf001421590c30ee2002202ac79b005212641448137006605a4002842b2159003e104820f001600bc1ad8549029e00a400784e504ba09ac0028035001210ac3b8817d0806010c2ce9307020a0d4a007c00b039200bc1ad80490372003c4c340498a9200a41358005006a002421587ba801f1524017835b005205a4002842b21861dc4076400b8162002c02a809d008200bc0ed80ad08ca119c02f9159021206b41bb80751562053c014803f015e0014041800f09760124190807c810701040ed80ad08ca2ac408481ad08ce027409f82e5027613c41c2807d9ee216a4084865b019607cc139802b049e0bd42e9859a80eb07ac014849902b60924161836a80bf00a4003820a80ab002c0588055059200a40038229005200bc0a680070082076c05680e303fa0c7423289f523fa13742ce80090ee2020a02ac0b10082076c18e800f821200a408e8004801702c40ed802f029a038c164802909320a440d38051006a066416180b50e1a1dc403a8eb708560012003c007001612640078006805f02bc017804100be070c820805500db03f4052405f805202bc1b2849903ea017c03640078a6e12641c081d1000e1cdca22402f805e02c202fc0eb0016003e007910c805f00a424c825700be07240ea81f5005e08d202fc05f00db00b411a405f833e211c16583ef0052402c24c80af042e05cc07e81f500ab00a422b8004805f14dc08194450e6e07440058054805300fc0ba803f058200fc0148219065601b4181802f00be09dc1c180430aaa211c11e823f02d22b5481a842b03ce483c01082a304b6097c188859d08e1017e01f832b0a92010c04e82dd05fa45fc08481c308de2ac40f58209108e08f411f807d03ce4184059402f807e0cac0368303005208642a4804305fa06c40dc8555108e09dc058823d047e45fc0848ab1063a07ac03e8319023a03cc0f34029807e00a413b8537065601b4181805f007e0c0c0f68537005209dc7a387310e3a065c195823d005e431c11f4029807e03ec24b81e70a2a123405b8029032e0b7417e832b015e043c0858578821f010c04e80ff07820c94085c46512ba02c207fcf4d0a2a03cc10a80ff10cd03ee01f80b7060614dc07d823d00a24504334870c81f700fc05b83030b22079c02b83f1070102de01f802d0655017e2c8819303cd00a601f8174803b18c40a4400580060014386801d0b22190c058835b038d0076002854900131c341618499207a03b2002c2c30006008c3a7877101f60024002819904b20a44861905d0b3a00a40d3801d046900a602182db163a10bc15f920f23f60084034820f04ca097a004c549015e01048bf831b0212070c0f5820f04120c2c1bb82bb0492042c05280b102ba0c640049443247e0a4c07e400982e206840eb901300fa066a002c00305861d3c07d8549000a0a240be80430162095c0e4835b04d60a8c004859d04be43441249371035900263b88035010603dc26e916103c1001605881b900060b0c3a780fb0ee201ec24c8549007e00140d0819f09ca0d6c02f819a800b07240dc854d0086402c00282bb06ee06b40d580290202043c0f58889016e1c3c3478009026e0144006c03302610026272905d133e16740b24005808606e40028009001a092405a870f0d1e04c409b84e50436417209bc2ad06b60b2a098c169227228c207dc383108d017e019816900bd00761ad801c81ef10bc20140ed8586126438687cd016a190c05b804f03ba07ac251851508524f0c0d240eb83da459c1a6407585220bec1f7916680bf1d3c03d81230202003415d8377070606b202ac1f51b42095a017c303047a09dc18682188007000c0ab8177291a0552001c02f007e0cac24c802305c2139400187030e1a0154171805121d610bc87e904700be074a02ac0030e1a164402a81d2800705dc017803709ca008c17081b9015e1eb403d872f0ee20bbc200840705be10ac2ce807505c60aa4001816125de4ff407d40038552139401b84070b3a4ea400140758856051c19f842f02d2074c00191fb241e0c44107820901d5017e1cc82de80ab00fc321832a805f098c017815709fe1ff40bb402f805e14dc16f8147067e01540e991fb0882058a02ac05f05c600d401180af01ee00bc29a8533007e0cac19c832905c210bc02a87710802100c271854f0b3e1e243f290ef13010156217803500a21264381870d0efa01d402a8ead245e466c0b782c50c19017e0aa8591007e273402f8457055e516a065c109038a0c641e2402f87de00fc195849903a21cdc38a802305c200bc16f854901960b8c82382eb0161032e1f7803f0656074438a85910c86074a017c03f065612640118f8b05c1008e017802d02aa00b4017802301960b7c820826322ca074c01b83390652085c04d82e3085e430c3b781ef0ef1032e017802d004603b4171859103a6015c06540ed805e00b40118051019700fc195849907de)))) (q (q (ReplayFast.packedGroup 6 0x7da04dd2d1010500362a68099001a020c111809b004a40d485e81f68137003404c8991010500362a6800d004a00ac030c9910131003604c8035013a00340508169218e2a9438c87211d4a41240f5842b0a9a0fbc04d80a30076074c1cb80608147436c7698051204e004c010854511124582050c099013a0284033400d81320274272800d014342f40f0409d885e2a941638066813714dc8a6908a81330b2c04c808b00b242f414c4099847e022c16882ab03e1000e0018c568123000c16a408f800631a2045c0030515021e0018a8a810b000c62c40838006087203fc00318c101f60018c6480f7000c687407980062f5a03ac00318d501ce0018bba80df000c62f406b800628ba034c00318c5019e001814280bf000c09e4057800604e202ac00317bd014600181348093000c62e40478006045a01fc003022900ee00180c28073000c05d40378006023a019c003145900be0018078805b00bc0168331005500be0158991005a00ac13f805b013e00e41899376805b4194849802b01ae328a015c00300f2000c0478003026a000c071803905424bac05e85550516045c0d8802b08561f44593809905ce167412d8161029a0c4423881428057000c2aa81b1017a045c07192eb051600ac058814d0392050c006821d218600dc08387750b3a4f92015c003013604e2012c0030176004415680c706ae0d740dd802b04d60b8c0688025005a069c08381fd26260cd4055402d800600dc27280bb0e2e07f405180b0804b000c05d8011055a031c17180d106ba16740cd80c9059a000c01280ba80570b8c008800301760ab406382a70161009685e80aa8023000c1ae80bb00224b1c0d182cd0155005e106919e80230b8c1ab835d09950036001814309ca0a2a004c09103fe06cc13740038006002424490750019003e93f80b0801b000c29e8009153a02c2004c00902aa127490c80028013002405894830005002600184810295000e01f8003001208ec72f8fdd19b1002600180091972000c6568003058600345e782b3093a126422886330892332c81e83ef0e1a1c4c007875d0f6a33440d785150b62019a006c00328920aca004cf6d0162000c004800d1fba1c146fc400d8012000c15e822d01ce3b940c740098006002494382bd06b607fc0f6818f00060adc14a806f07220534012803706b607fc08185910396015c14681b1002e00e415082c301721c3403d80110492096c1888fd51ec90026001800d001230d4a3681ba801300345f981c90932000c01583490142152414a82c3001240f43b8818f0e1e010c347802d085e072c85d91fb004201ac034820f275500b601a80031d6e5154137402b8392000c241946d24e23882006c003001a07fc7ee8dc2801b000c015800d186a48940dd400d8086000c028832d0e1a1c3c347802f057a00b4243829507de00d4151800d04de01cc91f83a30395003603d8103036642ac006402d8e5e01ec028804303da000c4ae9271005a09ba017c72f00f6014402181ed0006120c91288f912ba35ec016c1b1020600cc0068f4704920dd2015c003031e3f747104025800631f4943826e803b461c0be400f8e1e1dfc02b8497085e10748cd85b10a1600d4386870f0ee21a3c876807702c2149c14384dd02da177a003c62f0bc500162a386a305e1000e0028f6d0005001600185030006001ca248cb30006001c002944901c10016002800f000e00ec0c483fb000603bc229803f015e18bc90a8fcd12d63ccc280849d0b220c5c4f18465003a4f1414e807f062604cc36b93b30afa1bb4107898a803b0aa4012400f800a31cc0038591000600141fd80ef08a600fc2a680af006e13940dc800f20ba1dd438f862f242a021c799802d02c20214045812328be5164080802a801f001c2c88005000603bc229803f0a9a02bc2ce8086800b0014003400b841e467a003c00b001e0d9c01f80030a9a02bc014800f000618cc22890011ee2002c1b3801d093a1194017829b0bc650342c98f332782001c01f80af042a3cb4327857928b21b4428780a706760a0c13e81290cb60654338812b0dde0ba41ef8cbf085e32f2017c51707424aca014c01d0c6611448008f7108ca12749e0822f05365034014802d032a0dc419d86ef0dda51649e786710da2483c3608013004249d2016d005052e3f32014c63308a240047b8801d093a1194117829b0bc650342c98f33278206340848081008e4f3c9e286e50dde4ee41ef812f1f3e36ec8cf4007801e000c9e08bc10c66114400589fb007e2f441b380af093a40042328007177e08bc00e829b0bc600a417a9447131d00a61ef8bc68047505407b400f80061144057802301e9002e00180af0046061a002d4490007000c016800b00920a44243800507e20afc52a8198800b003c005802f000a012414882b7034e00cc028802905f606dc29b849902cd0126014800b001e001417d8103036e14dc017849907de00dc27281d10de61c843b78199024e049482e400b8052001c02a80050092002c964836880ab0014007804903fa0d3c005802f029e00fc057822922ba40d421581f7241e004c0348055003a0a6a02ac229206a07dc251834f029e02742a693fd003a03fc81391610a8a428a024c005001e00bc0a78029093200e407182b7002e05cc1a78457055e0074763401787de0fc42c88298801f) (ReplayFast.packedGroup 6 0x9e02d8000804b001c0cf4021818a000200fc007197500760038c728037001c65a4019800e055200ac0071929004e069800080231284000400f800e0052006c011029d001e00094130c6200340028001000e03440a784ab22ea00a4167835301620f64990400d801e00141cf800c801f000400780db25a203e2007c00124a6000400280f8801b03c400040078002018402c834105b9000e7dc800180063db40068003000a02c4015800700ce076c020806d000202c4007803f012200c2007c0b1000e019c00784650162000408983d11f11003e02081db0159001e007808b00ae000400392d30039003e0098001800600040018f6d00bd002e0058bc50016000c002801b001e037c319800500363f2c007400b8016007c00c8afd00362dfc007401f8032007c0d18483005a3cec8c38c1e803f007c7ee8024803f006402284b3002900667b6800680173db40124007805600e2002c019000a001c001800b002900669e08007800a000c00380050002017c01f809102a60142009c03f0122132a003c02f000b085c4d2820323de12ac00c80050a3e485c0678151000e328a002c00502a2004c00380c703410016193820323de12ac04f844b0a5e007c1088547000a1d7a00fc19108960c9c10191ef0956119406092850da245441ac902304ea0a042f040198032004c0a8852d0896010a00cc019040615ec36b84ab0af215142a381512332001c8f78f23013e05fc8a88185032201940888359131e3efc970827b009a112c81185e08027080c8f784ab01ba4c3490b801324460efc01b857a8027037410191ef130612ac8344007840647bc255809f0042001c06e8b91207e260c8ba930d003e004c00892171eaa090c01b875f250a009c0bc80331d9601c431a93d9012e07a201bc52108d900ce06e930d0406260c00c82d8800f085c4d280330042147c003820323de3c8c2559217019e036c57782ca800f012c01980210032027c28a851d0b5a001c1878657082202042ed40078406001c06086d10956119494285ad0066008428b804b09a647bc132811880671ff40198233016100ce0a88b2e80430544010903f01ba4b840aa4021840612ac2bc84650af61b5c010801924ca4c3406e81548043019400c80cf08b2163a00cc237008e00cc01b86d9040647bc0238019064e008201bc20323de011c00c875f0182151c2a2803b004300dc0104047902242fc021c0c7059500ee31289668033006481f80dd217e031c97081568033080c19380d5046e47bc9b0861105a6454400c911d08ca1fca00cd1ef0032408c12080a8806f018c009801f040647bc2558191006e053c04640378db6094c060852109b10086010801320461f4c82180a88013119c004403389420db2016c2ad00aa00b40698bc8805b00b41568055094249845e4402d88a20ab2014c213264d006e5e081a700f215bc6074011882205047e580e501be05ac04340098da602fa003c5ad00961cca000cf6d01623db40288009000e00fc048831d03b60a8c97f8edf247e16ac0c5817b049609349f0835309e20f3c32d80010d420e6a004cf6d005d001e7b6802f1eda01449648f6d0012011c003803900ce0144008811b00ae05a40dc804301160a8c00d80a0803b40d401d401b804204b47e840119eda002402380510086001c01c801125f24b2402b808300ce022c083809d154a167400e40119eda02c2004cf6d00a2010c2448f752276002402b400b81d20cdc03d4007a50e00aa001c01b009200dc001807306fe01ba001c049006e00b4014807d085e00d40278085000e1df43b88002800f013c0428549006e1274117802900fa006c03a842f01120124019806b24924c742d8850b0aee15e41e08265000d000e2a48037093a08bc03f808f009200cc03590c30806000c2ce800b0021013e014807d003601d401a842f011212541f8807f011e00dc29b916716e21df43b792490c5e0a12014c049006e00a4016c44900d100a628a8037087e01cc01a843d0936108c02780290a4a14b426e8161028900a601b849b003601fc0248033085616440398515089201a479892150a5a11941928579005a1b5c94e80292361006e00d80368113114401b401b88a2006a03fc4df006d006e01b8f4108ce119431484c9093e00cc369801b13120d2c37683db00fd00b6019806b085e46b403e401184ca4ed2007c21701620044015802d00b6027c04d80cd001e26440ed81c90132113427792c925ce2dcc7da829d04a2060408880888137004401580d702a9004600880390162009402282e28023085c01c80c700220262030d3250381003e01590e700c10026004800d808e0144007803680130024006803701360142050d03515aa4c3c01d409b958202c200ec03b0856047c907400d81320024006801d0136031c79d80592626075a04dc099072e007604c800d0242031a006c099001a098c00e8066801b002404c854d001a026c050802b007640d401240a18a9a26440638025206a060c0e9409b83ce40d402f854d13220092006c0990a9a4b4c00685910049003602f939115a900262a680990012003404d80a30056019c02f92d30141028e0518263003b3cec00e40a3813615340048991004a02849c88aa48143139429b854d004a431c552871d085e1ebc38d81e681371534041822304322644012809b206a)) (q (ReplayFast.packedGroup 3 0x6c0068b71003e18a49c38287004a00241fd845100ba3f3200bc287004a00241fd81c5267604fc228862f278900060128013000a007400d8015005a005c0158537004a1c04009801116e23cc43178001003d005e0128011002d005626f8024800b005400280250022486401640159eda0092002c005002a00947b6801a802b009400490351eda0052018d215004b00e4004c0090a0600c496480248063140c00c40098066002400980308013485401940018012000200bc0170001001e0038ca28073000400380c6806f3b240004033800e0b2a018c007196500be0038a4c805b001c65c402b800e3212014c0d90001) (q (ReplayFast.packedGroup 2 0x540078003004100160088009002600da001c00306e6001400540038006002a00ac4550015004e014800a801f00f40054009804e002a002c0270125000e01380948003000c018800f004a004c00d8053001210bc01a800100ee0a1c5568161000a007400a802d002e1dbc0114017802e00ac29b8025005e) (ReplayFast.packedGroup 0 0x128f6d005e003400c8007000200440048013000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35157 : (runProg 6 (evenMask 217) (s35157,get4 s35157 0) p35157).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [24, 58] 1 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [58] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 29] [24] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [58] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 23] [58] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 12] [58] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [58] 0 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [58] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 29] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [58] 0 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6235 := (m.poolC false [12, 15] [58] 0 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 23] [58] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6259 := (m.poolC false [12, 34] [58] 0 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 29] [58] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [58] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 29] [58] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 29] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 45] [58] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 54] [58] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 29] [58] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 45] [58] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  intro h8 h21 h22 h38 h47 h52 h54 h85 h108 h111 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u86 := (R u22 Z1095 22)
  have u24 := (R u54 (R u22 (R u21 Z1099 21) 22) 54)
  have u18 := (R u54 (R u22 (R u21 Z1102 21) 22) 54)
  have u30 := (R u54 (R u22 (R u21 Z1104 21) 22) 54)
  have u6 := (R u54 (R u22 (R u21 Z1105 21) 22) 54)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u112 := (R u128 (R u111 (R u108 Z2467 108) 111) 128)
  have u53 := (R u54 (R u37 (R u21 Z2710 21) 37) 54)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u128 (R u116 (R u108 Z3095 108) 116) 128)
  have u64 := (R u128 Z3264 128)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s35157 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3884,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z758,Z5964,Z758,Z758⟩,⟨(R Z1734 u38 38),(R Z6767 u24 24),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R Z2827 u53 53),(R Z7436 u30 30),(R Z2827 u53 53),(R Z2827 u53 53)⟩⟩,⟨⟨Z175,(R Z4164 u112 112),Z175,Z175⟩,⟨(R u91 Z980 91),(R Z6121 u24 24),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1933 101),(R Z6917 u6 6),(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7770,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z406,(R Z4564 u112 112),Z406,Z406⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z6304 u24 24),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2159 108),(R Z7070 u24 24),(R u108 Z2159 108),(R u108 Z2159 108)⟩,Z3351⟩,⟨⟨(R u108 Z600 108),(R (R (R Z4886 u8 8) u112 112) u124 124),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1496,(R Z6500 u30 30),Z1496,Z1496⟩,⟨(R u111 Z2434 111),(R Z7239 u30 30),(R u111 Z2434 111),(R u111 Z2434 111)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4004 u8 8),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z796,Z5998,Z796,Z796⟩,⟨Z1812,(R (R Z6795 u18 18) u30 30),Z1812,Z1812⟩,⟨(R (R (R Z2884 u24 24) u52 52) u64 64),(R (R Z7506 u18 18) u24 24),(R (R (R Z2884 u24 24) u52 52) u64 64),(R (R (R Z2884 u24 24) u52 52) u64 64)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z4246,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1027,(R Z6179 u18 18),Z1027,Z1027⟩,⟨(R u101 Z1988 101),(R Z6944 u6 6),(R u101 Z1988 101),(R u101 Z1988 101)⟩,(R u121 Z3138 121)⟩,⟨⟨Z480,(R Z4640 u124 124),Z480,Z480⟩,⟨Z1352,Z6320,Z1352,Z1352⟩,⟨(R u108 Z2258 108),(R Z7109 u24 24),(R u108 Z2258 108),(R u108 Z2258 108)⟩,Z3420⟩,⟨⟨(R Z642 u5 5),Z5109,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u27 Z1558 27),Z6570,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u54 Z2558 54),(R Z7296 u30 30),(R u54 Z2558 54),(R u54 Z2558 54)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4040 u8 8) u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z826 u112 112),(R (R Z6046 u6 6) u18 18),(R Z826 u112 112),(R Z826 u112 112)⟩,⟨(R u116 (R u108 Z1852 108) 116),(R Z6837 u30 30),(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨(R u57 Z2926 57),(R Z7555 u18 18),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z343,(R Z4396 u112 112),Z343,Z343⟩,⟨(R u21 Z1162 21),Z6226,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R Z2058 u112 112),(R (R Z6984 u6 6) u30 30),(R Z2058 u112 112),(R Z2058 u112 112)⟩,(R Z3209 u118 118)⟩,⟨⟨Z509,(R Z4710 u124 124),Z509,Z509⟩,⟨(R u91 Z1383 91),(R Z6366 u18 18),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u101 Z2310 101),Z7146,(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3472⟩,⟨⟨Z701,Z5338,Z701,Z701⟩,⟨(R u91 Z1598 91),(R Z6716 u6 6),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u116 Z2627 116),(R Z7335 u24 24),(R u116 Z2627 116),(R u116 Z2627 116)⟩,Z3786⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4114,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z933,(R Z6068 u6 6),Z933,Z933⟩,⟨(R u101 Z1889 101),(R (R Z6890 u6 6) u30 30),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u57 Z2948 57),(R Z7688 u30 30),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z390,Z4476,Z390,Z390⟩,⟨(R Z1200 u85 85),Z6257,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2126,(R Z7041 u24 24),Z2126,Z2126⟩,(R u128 Z3299 128)⟩,⟨⟨Z565,(R Z4759 u8 8),Z565,Z565⟩,⟨(R u27 Z1401 27),(R Z6455 u24 24),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2351 u38 38),Z7194,(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3613⟩,⟨⟨Z717,Z5759,Z717,Z717⟩,⟨(R u128 Z1648 128),Z6739,(R u128 Z1648 128),(R u128 Z1648 128)⟩,⟨(R (R u116 Z2697 116) u124 124),Z7386,(R (R u116 Z2697 116) u124 124),(R (R u116 Z2697 116) u124 124)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z3976 u8 8),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u111 Z763 111),Z5972,(R u111 Z763 111),(R u111 Z763 111)⟩,⟨Z1755,Z6771,Z1755,Z1755⟩,⟨Z2839,Z7445,Z2839,Z2839⟩⟩,⟨⟨Z181,(R Z4178 u124 124),Z181,Z181⟩,⟨(R (R (R Z1011 u18 18) u24 24) u52 52),(R Z6128 u30 30),(R (R (R Z1011 u18 18) u24 24) u52 52),(R (R (R Z1011 u18 18) u24 24) u52 52)⟩,⟨(R u101 Z1940 101),(R Z6922 u6 6),(R u101 Z1940 101),(R u101 Z1940 101)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u65 Z437 65),(R Z4580 u124 124),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z6308 u30 30),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2168,Z7074,Z2168,Z2168⟩,Z3359⟩,⟨⟨(R u108 Z606 108),(R Z4972 u112 112),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1530,(R Z6504 u30 30),Z1530,Z1530⟩,⟨(R (R (R Z2458 u44 44) u47 47) u64 64),Z7248,(R (R (R Z2458 u44 44) u47 47) u64 64),(R (R (R Z2458 u44 44) u47 47) u64 64)⟩,Z3666⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4012 u8 8),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z803 u8 8),Z6022,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1817,(R Z6800 u18 18),Z1817,Z1817⟩,⟨(R u128 Z2893 128),(R (R Z7514 u18 18) u30 30),(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R Z296 u86 86),Z4268,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R u116 Z1031 116),(R Z6187 u24 24),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u111 (R u101 Z1998 101) 111),(R (R Z6950 u6 6) u18 18),(R u111 (R u101 Z1998 101) 111),(R u111 (R u101 Z1998 101) 111)⟩,(R u121 Z3149 121)⟩,⟨⟨Z485,(R Z4666 u112 112),Z485,Z485⟩,⟨Z1356,Z6343,Z1356,Z1356⟩,⟨(R (R (R u108 Z2272 108) u112 112) u124 124),(R Z7118 u30 30),(R (R (R u108 Z2272 108) u112 112) u124 124),(R (R (R u108 Z2272 108) u112 112) u124 124)⟩,Z3437⟩,⟨⟨Z666,Z5148,Z666,Z666⟩,⟨(R u27 Z1570 27),Z6579,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u116 Z2581 116),Z7301,(R u116 Z2581 116),(R u116 Z2581 116)⟩,Z3724⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4048 u8 8),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z830,(R (R Z6054 u6 6) u24 24),Z830,Z830⟩,⟨(R u116 Z1856 116),Z6846,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u121 Z2932 121),(R (R Z7637 u24 24) u30 30),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z350,(R Z4412 u124 124),Z350,Z350⟩,⟨Z1180,Z6235,Z1180,Z1180⟩,⟨(R Z2062 u112 112),(R Z6993 u6 6),(R Z2062 u112 112),(R Z2062 u112 112)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u27 Z518 27),(R Z4724 u124 124),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1388 91),(R Z6378 u18 18),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u111 (R u101 Z2317 101) 111),(R Z7174 u18 18),(R u111 (R u101 Z2317 101) 111),(R u111 (R u101 Z2317 101) 111)⟩,Z3512⟩,⟨⟨Z705,Z5388,Z705,Z705⟩,⟨(R (R (R Z1630 u24 24) u30 30) u64 64),(R Z6721 u6 6),(R (R (R Z1630 u24 24) u30 30) u64 64),(R (R (R Z1630 u24 24) u30 30) u64 64)⟩,⟨(R u116 Z2676 116),(R Z7344 u30 30),(R u116 Z2676 116),(R u116 Z2676 116)⟩,Z3811⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4126,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u27 Z938 27),(R Z6072 u6 6),(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R u101 Z1893 101),(R Z6895 u6 6),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u57 Z2953 57),(R Z7697 u30 30),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z394,(R Z4504 u124 124),Z394,Z394⟩,⟨Z1236,Z6262,Z1236,Z1236⟩,⟨(R Z2138 u44 44),Z7045,(R Z2138 u44 44),(R Z2138 u44 44)⟩,(R u128 (R (R Z3313 u112 112) u124 124) 128)⟩,⟨⟨Z576,(R Z4772 u8 8),Z576,Z576⟩,⟨(R u91 Z1421 91),(R Z6462 u24 24),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2374,(R Z7205 u18 18),Z2374,Z2374⟩,Z3618⟩,⟨⟨Z722,Z5805,Z722,Z722⟩,⟨(R u128 Z1652 128),Z6748,(R u128 Z1652 128),(R u128 Z1652 128)⟩,⟨(R u101 Z2740 101),(R Z7402 u18 18),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3982 u8 8),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u111 Z768 111),(R Z5985 u30 30),(R u111 Z768 111),(R u111 Z768 111)⟩,⟨Z1762,(R Z6781 u24 24),Z1762,Z1762⟩,⟨Z2850,Z7455,Z2850,Z2850⟩⟩,⟨⟨Z188,Z4200,Z188,Z188⟩,⟨(R (R (R Z1015 u18 18) u24 24) u52 52),Z6140,(R (R (R Z1015 u18 18) u24 24) u52 52),(R (R (R Z1015 u18 18) u24 24) u52 52)⟩,⟨(R u37 Z1961 37),(R Z6930 u6 6),(R u37 Z1961 37),(R u37 Z1961 37)⟩,Z3105⟩,⟨⟨Z455,Z4600,Z455,Z455⟩,⟨Z1307,Z6312,Z1307,Z1307⟩,⟨(R u108 Z2198 108),(R (R Z7084 u18 18) u30 30),(R u108 Z2198 108),(R u108 Z2198 108)⟩,Z3386⟩,⟨⟨(R u108 Z610 108),Z5069,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1542,(R Z6526 u30 30),Z1542,Z1542⟩,⟨(R u57 Z2503 57),Z7257,(R u57 Z2503 57),(R u57 Z2503 57)⟩,Z3690⟩⟩,⟨⟨⟨Z35,(R (R Z4022 u8 8) u112 112),Z35,Z35⟩,⟨Z809,(R Z6034 u6 6),Z809,Z809⟩,⟨Z1825,(R Z6820 u24 24),Z1825,Z1825⟩,⟨(R u128 (R u116 Z2903 116) 128),(R Z7523 u18 18),(R u128 (R u116 Z2903 116) 128),(R u128 (R u116 Z2903 116) 128)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z4300,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R u116 Z1035 116),Z6194,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z2028,(R (R (R Z6971 u6 6) u24 24) u30 30),Z2028,Z2028⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨Z497,Z4680,Z497,Z497⟩,⟨(R u27 Z1365 27),(R (R Z6355 u18 18) u24 24),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2276,(R Z7126 u30 30),Z2276,Z2276⟩,Z3445⟩,⟨⟨Z671,(R Z5169 u124 124),Z671,Z671⟩,⟨(R u91 Z1584 91),Z6608,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2594,(R Z7310 u18 18),Z2594,Z2594⟩,Z3746⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4076,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z878 u85 85),(R (R Z6058 u6 6) u30 30),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u116 (R u108 Z1861 108) 116),Z6857,(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨(R u121 Z2936 121),(R Z7646 u24 24),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z382,Z4432,Z382,Z382⟩,⟨Z1184,(R Z6245 u24 24),Z1184,Z1184⟩,⟨(R u57 Z2076 57),(R Z7003 u6 6),(R u57 Z2076 57),(R u57 Z2076 57)⟩,(R u128 (R u111 Z3240 111) 128)⟩,⟨⟨(R u91 Z541 91),(R Z4737 u8 8),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1392 91),(R Z6395 u18 18),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2332,Z7179,Z2332,Z2332⟩,Z3524⟩,⟨⟨Z709,Z5549,Z709,Z709⟩,⟨(R u128 Z1636 128),(R Z6729 u6 6),(R u128 Z1636 128),(R u128 Z1636 128)⟩,⟨(R u116 Z2683 116),Z7354,(R u116 Z2683 116),(R u116 Z2683 116)⟩,Z3824⟩⟩,⟨⟨⟨Z161,Z4140,Z161,Z161⟩,⟨(R u27 Z954 27),(R Z6096 u6 6),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1897 101),(R (R Z6903 u6 6) u18 18),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u121 Z2977 121),(R Z7710 u30 30),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z398,(R Z4528 u112 112),Z398,Z398⟩,⟨Z1247,Z6288,Z1247,Z1247⟩,⟨(R u108 Z2147 108),(R Z7054 u18 18),(R u108 Z2147 108),(R u108 Z2147 108)⟩,Z3317⟩,⟨⟨(R Z587 u44 44),(R Z4822 u8 8),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u91 Z1426 91),(R Z6471 u24 24),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2379 u112 112),(R Z7213 u18 18),(R Z2379 u112 112),(R Z2379 u112 112)⟩,Z3633⟩,⟨⟨Z732,(R Z5860 u124 124),Z732,Z732⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z6753 u30 30),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u54 (R u22 Z2768 22) 54),(R (R Z7423 u24 24) u30 30),(R u54 (R u22 Z2768 22) 54),(R u54 (R u22 Z2768 22) 54)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3994 u8 8),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z783,Z5990,Z783,Z783⟩,⟨Z1786,Z6785,Z1786,Z1786⟩,⟨Z2857,Z7477,Z2857,Z2857⟩⟩,⟨⟨Z192,(R Z4228 u112 112),Z192,Z192⟩,⟨Z1021,Z6172,Z1021,Z1021⟩,⟨(R u37 Z1974 37),(R Z6936 u6 6),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u57 Z3118 57)⟩,⟨⟨Z471,Z4616,Z471,Z471⟩,⟨Z1345,Z6316,Z1345,Z1345⟩,⟨(R u108 Z2205 108),(R Z7089 u18 18),(R u108 Z2205 108),(R u108 Z2205 108)⟩,Z3412⟩,⟨⟨Z628,Z5082,Z628,Z628⟩,⟨(R Z1551 u86 86),Z6540,(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u121 Z2529 121),Z7270,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4032 u8 8),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z817,(R Z6042 u6 6),Z817,Z817⟩,⟨(R u116 Z1847 116),(R Z6829 u30 30),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u57 Z2916 57),(R Z7533 u18 18),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z326 u5 5),Z4372,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u21 Z1053 21),Z6200,(R u21 Z1053 21),(R u21 Z1053 21)⟩,⟨(R (R Z2035 u8 8) u38 38),(R (R Z6976 u6 6) u24 24),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,(R u128 Z3196 128)⟩,⟨⟨Z504,Z4696,Z504,Z504⟩,⟨(R u91 Z1379 91),(R (R Z6359 u18 18) u30 30),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u37 Z2294 37),Z7135,(R u37 Z2294 37),(R u37 Z2294 37)⟩,Z3463⟩,⟨⟨Z684,(R Z5184 u124 124),Z684,Z684⟩,⟨(R u91 Z1591 91),Z6668,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2618 u52 52),(R Z7318 u18 18),(R Z2618 u52 52),(R Z2618 u52 52)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4096 u112 112),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z929,(R Z6064 u6 6),Z929,Z929⟩,⟨(R u37 Z1878 37),(R Z6885 u6 6),(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R u121 Z2944 121),(R Z7658 u24 24),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z386,Z4456,Z386,Z386⟩,⟨(R Z1196 u85 85),(R Z6249 u30 30),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u121 Z2106 121),(R Z7025 u6 6),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u111 Z3251 111)⟩,⟨⟨(R u91 Z554 91),(R (R Z4744 u8 8) u112 112),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1397 27),(R (R Z6451 u24 24) u30 30),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2341,(R Z7190 u24 24),Z2341,Z2341⟩,Z3572⟩,⟨⟨Z713,Z5575,Z713,Z713⟩,⟨Z1643,(R Z6734 u18 18),Z1643,Z1643⟩,⟨(R u116 Z2692 116),Z7364,(R u116 Z2692 116),(R u116 Z2692 116)⟩,Z3833⟩⟩,⟨⟨⟨(R Z166 u8 8),Z4152,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u91 Z971 91),Z6108,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1902 101),(R Z6908 u6 6),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u121 Z2981 121),Z7739,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z402,Z4546,Z402,Z402⟩,⟨(R Z1251 u86 86),(R Z6296 u18 18),(R Z1251 u86 86),(R Z1251 u86 86)⟩,⟨(R u108 Z2155 108),Z7059,(R u108 Z2155 108),(R u108 Z2155 108)⟩,Z3327⟩,⟨⟨Z592,(R (R Z4869 u8 8) u112 112),Z592,Z592⟩,⟨Z1476,(R Z6488 u24 24),Z1476,Z1476⟩,⟨(R (R u111 Z2430 111) u112 112),(R Z7230 u24 24),(R (R u111 Z2430 111) u112 112),(R (R u111 Z2430 111) u112 112)⟩,Z3641⟩,⟨⟨Z753,(R Z5955 u6 6),Z753,Z753⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6758,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2811,(R Z7428 u24 24),Z2811,Z2811⟩,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3885,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u111 Z759 111),Z5966,(R u111 Z759 111),(R u111 Z759 111)⟩,⟨(R Z1735 u38 38),(R Z6768 u30 30),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2829 u53 53),(R Z7438 u30 30),(R Z2829 u53 53),(R Z2829 u53 53)⟩⟩,⟨⟨Z176,Z4168,Z176,Z176⟩,⟨(R u91 Z982 91),(R Z6122 u24 24),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1935 101),(R (R Z6918 u6 6) u18 18),(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7774,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u1 Z411 1),Z4568,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z6305 u30 30),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2160,(R Z7071 u30 30),Z2160,Z2160⟩,Z3352⟩,⟨⟨Z603,(R (R Z4887 u8 8) u112 112),Z603,Z603⟩,⟨(R Z1499 u85 85),(R Z6501 u30 30),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2450,(R Z7240 u30 30),Z2450,Z2450⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4006 u8 8),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z798 u8 8),Z6000,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1813,(R Z6796 u18 18),Z1813,Z1813⟩,⟨(R u128 (R u116 Z2890 116) 128),(R (R Z7510 u18 18) u24 24),(R u128 (R u116 Z2890 116) 128),(R u128 (R u116 Z2890 116) 128)⟩⟩,⟨⟨Z291,Z4248,Z291,Z291⟩,⟨(R u116 Z1028 116),(R Z6180 u18 18),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u111 (R u101 Z1995 101) 111),(R (R (R Z6947 u6 6) u18 18) u24 24),(R u111 (R u101 Z1995 101) 111),(R u111 (R u101 Z1995 101) 111)⟩,(R u121 Z3142 121)⟩,⟨⟨Z481,(R Z4652 u112 112),Z481,Z481⟩,⟨Z1353,Z6326,Z1353,Z1353⟩,⟨(R u108 Z2264 108),(R Z7110 u24 24),(R u108 Z2264 108),(R u108 Z2264 108)⟩,Z3432⟩,⟨⟨(R Z643 u5 5),(R Z5112 u124 124),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u27 Z1559 27),Z6572,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R (R Z2565 u18 18) u52 52),Z7297,(R (R Z2565 u18 18) u52 52),(R (R Z2565 u18 18) u52 52)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4042 u8 8),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z827 u112 112),(R (R Z6047 u6 6) u18 18),(R Z827 u112 112),(R Z827 u112 112)⟩,⟨(R u108 Z1853 108),Z6839,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u57 Z2929 57),(R (R Z7633 u24 24) u30 30),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z347,Z4400,Z347,Z347⟩,⟨(R u21 Z1164 21),Z6228,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R Z2059 u112 112),(R (R Z6986 u6 6) u30 30),(R Z2059 u112 112),(R Z2059 u112 112)⟩,Z3211⟩,⟨⟨Z510,(R Z4712 u124 124),Z510,Z510⟩,⟨(R u91 Z1384 91),(R Z6370 u18 18),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u101 Z2311 101),Z7150,(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3475⟩,⟨⟨Z702,Z5357,Z702,Z702⟩,⟨Z1606,(R (R Z6717 u6 6) u18 18),Z1606,Z1606⟩,⟨(R u116 Z2630 116),(R Z7337 u24 24),(R u116 Z2630 116),(R u116 Z2630 116)⟩,Z3787⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4116,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z934 u86 86),(R Z6069 u6 6),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R u101 Z1890 101),(R Z6891 u6 6),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u57 Z2949 57),(R Z7689 u30 30),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z391,Z4480,Z391,Z391⟩,⟨Z1232,Z6258,Z1232,Z1232⟩,⟨Z2134,(R Z7042 u30 30),Z2134,Z2134⟩,(R u128 Z3305 128)⟩,⟨⟨Z566,(R (R Z4761 u8 8) u112 112),Z566,Z566⟩,⟨(R u27 Z1402 27),(R Z6456 u24 24),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R Z2353 u38 38),Z7200,(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3614⟩,⟨⟨Z718,(R Z5772 u112 112),Z718,Z718⟩,⟨Z1649,Z6740,Z1649,Z1649⟩,⟨(R (R u116 Z2698 116) u124 124),(R (R Z7399 u18 18) u24 24),(R (R u116 Z2698 116) u124 124),(R (R u116 Z2698 116) u124 124)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z3978 u8 8),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z764,(R Z5976 u18 18),Z764,Z764⟩,⟨Z1759,Z6773,Z1759,Z1759⟩,⟨Z2841,Z7447,Z2841,Z2841⟩⟩,⟨⟨Z184,(R Z4180 u124 124),Z184,Z184⟩,⟨(R (R (R Z1012 u18 18) u24 24) u52 52),Z6130,(R (R (R Z1012 u18 18) u24 24) u52 52),(R (R (R Z1012 u18 18) u24 24) u52 52)⟩,⟨(R Z1957 u118 118),(R Z6923 u6 6),(R Z1957 u118 118),(R Z1957 u118 118)⟩,(R (R (R Z3073 u44 44) u52 52) u64 64)⟩,⟨⟨(R u65 Z441 65),Z4584,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6309,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2170,Z7076,Z2170,Z2170⟩,Z3382⟩,⟨⟨(R u108 Z607 108),(R Z4995 u112 112),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1536,(R Z6509 u30 30),Z1536,Z1536⟩,⟨(R (R (R Z2460 u44 44) u47 47) u64 64),Z7249,(R (R (R Z2460 u44 44) u47 47) u64 64),(R (R (R Z2460 u44 44) u47 47) u64 64)⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4014 u8 8),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z805,Z6024,Z805,Z805⟩,⟨Z1818,(R Z6804 u18 18),Z1818,Z1818⟩,⟨(R u128 Z2894 128),(R (R Z7516 u18 18) u30 30),(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R Z297 u86 86),Z4272,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1032,(R Z6188 u24 24),Z1032,Z1032⟩,⟨(R u111 (R u101 Z1999 101) 111),(R (R Z6951 u6 6) u18 18),(R u111 (R u101 Z1999 101) 111),(R u111 (R u101 Z1999 101) 111)⟩,(R u121 Z3150 121)⟩,⟨⟨Z486,(R Z4668 u112 112),Z486,Z486⟩,⟨Z1357,Z6344,Z1357,Z1357⟩,⟨(R (R u108 Z2273 108) u124 124),(R Z7119 u30 30),(R (R u108 Z2273 108) u124 124),(R (R u108 Z2273 108) u124 124)⟩,Z3439⟩,⟨⟨Z668,(R Z5150 u112 112),Z668,Z668⟩,⟨(R u27 Z1571 27),Z6580,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u116 Z2582 116),Z7305,(R u116 Z2582 116),(R u116 Z2582 116)⟩,Z3742⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4052,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u65 Z859 65),(R (R Z6055 u6 6) u24 24),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u116 (R u108 Z1858 108) 116),Z6848,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R u121 Z2933 121),(R (R Z7641 u24 24) u30 30),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z352,Z4416,Z352,Z352⟩,⟨Z1181,Z6236,Z1181,Z1181⟩,⟨(R Z2063 u112 112),(R Z6995 u6 6),(R Z2063 u112 112),(R Z2063 u112 112)⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨(R u27 Z522 27),(R Z4728 u124 124),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1389 91),(R Z6379 u18 18),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u101 Z2322 101),(R Z7176 u24 24),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3514⟩,⟨⟨Z706,(R Z5401 u112 112),Z706,Z706⟩,⟨(R (R Z1631 u24 24) u64 64),(R Z6722 u6 6),(R (R Z1631 u24 24) u64 64),(R (R Z1631 u24 24) u64 64)⟩,⟨(R u116 Z2677 116),(R Z7345 u30 30),(R u116 Z2677 116),(R u116 Z2677 116)⟩,Z3816⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4128,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u27 Z941 27),(R Z6078 u6 6),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1894 101),(R Z6899 u6 6),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u57 Z2954 57),(R Z7699 u30 30),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z395,Z4512,Z395,Z395⟩,⟨Z1237,Z6264,Z1237,Z1237⟩,⟨(R Z2140 u44 44),Z7047,(R Z2140 u44 44),(R Z2140 u44 44)⟩,(R u128 (R Z3314 u112 112) 128)⟩,⟨⟨Z577,(R Z4774 u8 8),Z577,Z577⟩,⟨(R u91 Z1422 91),(R Z6464 u24 24),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2376 u112 112),(R Z7206 u18 18),(R Z2376 u112 112),(R Z2376 u112 112)⟩,Z3619⟩,⟨⟨Z724,(R Z5814 u124 124),Z724,Z724⟩,⟨Z1653,Z6749,Z1653,Z1653⟩,⟨(R (R Z2748 u85 85) u118 118),(R Z7403 u18 18),(R (R Z2748 u85 85) u118 118),(R (R Z2748 u85 85) u118 118)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3983 u8 8),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u111 Z770 111),(R Z5986 u30 30),(R u111 Z770 111),(R u111 Z770 111)⟩,⟨Z1763,(R Z6782 u30 30),Z1763,Z1763⟩,⟨Z2853,Z7459,Z2853,Z2853⟩⟩,⟨⟨Z189,Z4212,Z189,Z189⟩,⟨Z1016,Z6148,Z1016,Z1016⟩,⟨(R u37 Z1962 37),(R (R Z6932 u6 6) u18 18),(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u57 Z3106 57)⟩,⟨⟨Z459,Z4604,Z459,Z459⟩,⟨(R (R Z1329 u18 18) u30 30),Z6313,(R (R Z1329 u18 18) u30 30),(R (R Z1329 u18 18) u30 30)⟩,⟨(R u108 Z2200 108),(R Z7085 u18 18),(R u108 Z2200 108),(R u108 Z2200 108)⟩,Z3388⟩,⟨⟨(R u108 Z611 108),(R Z5070 u124 124),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1545,Z6534,Z1545,Z1545⟩,⟨(R u121 Z2516 121),Z7259,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4023 u8 8) u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z811,(R Z6038 u6 6),Z811,Z811⟩,⟨Z1831,(R Z6821 u24 24),Z1831,Z1831⟩,⟨(R u116 Z2904 116),(R Z7525 u18 18),(R u116 Z2904 116),(R u116 Z2904 116)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),(R Z4304 u124 124),(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨Z1036,Z6197,Z1036,Z1036⟩,⟨(R Z2032 u38 38),(R (R Z6972 u6 6) u24 24),(R Z2032 u38 38),(R Z2032 u38 38)⟩,(R u128 Z3187 128)⟩,⟨⟨Z498,(R Z4684 u124 124),Z498,Z498⟩,⟨(R u27 Z1371 27),(R (R Z6356 u18 18) u24 24),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u37 Z2281 37),Z7128,(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3446⟩,⟨⟨Z672,(R (R Z5175 u112 112) u124 124),Z672,Z672⟩,⟨(R u91 Z1585 91),Z6622,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2606,(R Z7311 u18 18),Z2606,Z2606⟩,Z3749⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4080,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z911,(R (R Z6059 u6 6) u30 30),Z911,Z911⟩,⟨(R u108 Z1862 108),Z6861,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u121 Z2941 121),(R Z7650 u24 24),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z383,Z4436,Z383,Z383⟩,⟨Z1193,(R Z6246 u24 24),Z1193,Z1193⟩,⟨(R u121 Z2093 121),(R Z7007 u6 6),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u128 (R u111 Z3245 111) 128)⟩,⟨⟨(R u91 Z544 91),(R Z4738 u8 8),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1393 91),(R Z6396 u18 18),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2335,Z7180,Z2335,Z2335⟩,Z3564⟩,⟨⟨Z710,Z5557,Z710,Z710⟩,⟨Z1640,Z6731,Z1640,Z1640⟩,⟨(R u116 Z2685 116),Z7356,(R u116 Z2685 116),(R u116 Z2685 116)⟩,Z3828⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4144,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u91 Z964 91),Z6101,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 Z1898 101),(R (R Z6905 u6 6) u24 24),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u121 Z2978 121),(R Z7721 u30 30),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z399,Z4532,Z399,Z399⟩,⟨(R Z1248 u86 86),(R Z6293 u18 18),(R Z1248 u86 86),(R Z1248 u86 86)⟩,⟨Z2148,(R Z7056 u24 24),Z2148,Z2148⟩,Z3319⟩,⟨⟨(R Z588 u44 44),(R (R Z4835 u8 8) u124 124),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u91 Z1428 91),(R Z6472 u24 24),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2381 u112 112),(R (R Z7227 u24 24) u30 30),(R Z2381 u112 112),(R Z2381 u112 112)⟩,Z3635⟩,⟨⟨(R Z747 u47 47),(R Z5907 u24 24),(R Z747 u47 47),(R Z747 u47 47)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6754,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u54 (R u22 Z2771 22) 54),(R Z7424 u24 24),(R u54 (R u22 Z2771 22) 54),(R u54 (R u22 Z2771 22) 54)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3996 u8 8),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z784,Z5992,Z784,Z784⟩,⟨Z1787,Z6787,Z1787,Z1787⟩,⟨Z2858,(R (R Z7502 u18 18) u24 24),Z2858,Z2858⟩⟩,⟨⟨Z193,Z4232,Z193,Z193⟩,⟨(R u116 Z1022 116),Z6174,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u101 Z1985 101),(R Z6937 u6 6),(R u101 Z1985 101),(R u101 Z1985 101)⟩,(R u121 Z3132 121)⟩,⟨⟨Z472,Z4620,Z472,Z472⟩,⟨Z1347,Z6317,Z1347,Z1347⟩,⟨(R u111 Z2214 111),(R Z7093 u18 18),(R u111 Z2214 111),(R u111 Z2214 111)⟩,Z3413⟩,⟨⟨Z634,(R Z5085 u124 124),Z634,Z634⟩,⟨(R Z1552 u86 86),Z6546,(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨Z2537,Z7281,Z2537,Z2537⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4034 u8 8),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z820,(R Z6043 u6 6),Z820,Z820⟩,⟨(R u108 Z1849 108),(R Z6830 u30 30),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u57 Z2917 57),(R Z7537 u18 18),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z331,Z4376,Z331,Z331⟩,⟨(R (R u21 (R Z1068 u5 5) 21) u53 53),Z6202,(R (R u21 (R Z1068 u5 5) 21) u53 53),(R (R u21 (R Z1068 u5 5) 21) u53 53)⟩,⟨(R (R Z2037 u8 8) u38 38),(R (R Z6980 u6 6) u24 24),(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,(R u128 Z3197 128)⟩,⟨⟨Z506,(R Z4700 u124 124),Z506,Z506⟩,⟨(R u91 Z1380 91),(R (R Z6360 u18 18) u30 30),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u37 Z2296 37),Z7137,(R u37 Z2296 37),(R u37 Z2296 37)⟩,Z3465⟩,⟨⟨Z698,(R Z5187 u124 124),Z698,Z698⟩,⟨(R u91 Z1592 91),(R Z6713 u6 6),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u116 Z2621 116),(R (R Z7332 u24 24) u30 30),(R u116 Z2621 116),(R u116 Z2621 116)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4100,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z930 u86 86),(R Z6065 u6 6),(R Z930 u86 86),(R Z930 u86 86)⟩,⟨(R u37 Z1879 37),(R Z6886 u6 6),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u121 Z2945 121),(R Z7661 u24 24),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z387,(R Z4460 u124 124),Z387,Z387⟩,⟨(R Z1197 u85 85),(R Z6250 u30 30),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2112,Z7037,Z2112,Z2112⟩,(R u111 Z3257 111)⟩,⟨⟨(R u91 Z555 91),(R Z4751 u8 8),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1398 27),(R (R Z6452 u24 24) u30 30),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2342,(R Z7191 u30 30),Z2342,Z2342⟩,Z3575⟩,⟨⟨Z714,(R Z5695 u124 124),Z714,Z714⟩,⟨(R u128 Z1645 128),(R Z6736 u24 24),(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨(R (R u116 Z2694 116) u124 124),Z7368,(R (R u116 Z2694 116) u124 124),(R (R u116 Z2694 116) u124 124)⟩,Z3835⟩⟩,⟨⟨⟨(R Z167 u8 8),Z4154,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u91 Z973 91),Z6110,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1903 101),(R Z6909 u6 6),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u121 Z2982 121),Z7742,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z403,Z4548,Z403,Z403⟩,⟨Z1252,(R Z6301 u24 24),Z1252,Z1252⟩,⟨(R u108 Z2156 108),Z7060,(R u108 Z2156 108),(R u108 Z2156 108)⟩,Z3337⟩,⟨⟨(R u108 Z595 108),(R Z4874 u8 8),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1483,(R Z6494 u30 30),Z1483,Z1483⟩,⟨(R (R u111 Z2431 111) u112 112),(R Z7232 u24 24),(R (R u111 Z2431 111) u112 112),(R (R u111 Z2431 111) u112 112)⟩,Z3642⟩,⟨⟨(R u111 Z754 111),(R Z5956 u6 6),(R u111 Z754 111),(R u111 Z754 111)⟩,⟨Z1712,Z6762,Z1712,Z1712⟩,⟨Z2813,(R Z7432 u24 24),Z2813,Z2813⟩,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3974 u8 8),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u111 Z760 111),Z5968,(R u111 Z760 111),(R u111 Z760 111)⟩,⟨Z1736,Z6769,Z1736,Z1736⟩,⟨(R Z2830 u53 53),(R Z7442 u30 30),(R Z2830 u53 53),(R Z2830 u53 53)⟩⟩,⟨⟨Z178,Z4172,Z178,Z178⟩,⟨Z985,(R Z6123 u24 24),Z985,Z985⟩,⟨(R u101 Z1936 101),(R (R Z6920 u6 6) u24 24),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7785,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z429,Z4572,Z429,Z429⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z6306 u30 30),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2161,Z7072,Z2161,Z2161⟩,Z3353⟩,⟨⟨(R u108 Z604 108),Z4904,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1527,(R Z6502 u30 30),Z1527,Z1527⟩,⟨(R (R (R Z2456 u44 44) u47 47) u64 64),(R Z7242 u30 30),(R (R (R Z2456 u44 44) u47 47) u64 64),(R (R (R Z2456 u44 44) u47 47) u64 64)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4008 u8 8),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z799 u8 8),Z6006,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1814,(R Z6797 u18 18),Z1814,Z1814⟩,⟨(R u116 Z2891 116),(R (R Z7512 u18 18) u30 30),(R u116 Z2891 116),(R u116 Z2891 116)⟩⟩,⟨⟨(R Z294 u86 86),Z4252,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1029,(R Z6185 u24 24),Z1029,Z1029⟩,⟨(R u101 Z1996 101),(R (R (R Z6948 u6 6) u18 18) u30 30),(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u121 Z3143 121)⟩,⟨⟨Z482,(R Z4656 u112 112),Z482,Z482⟩,⟨Z1354,Z6341,Z1354,Z1354⟩,⟨(R (R (R u108 Z2270 108) u112 112) u124 124),(R Z7112 u24 24),(R (R (R u108 Z2270 108) u112 112) u124 124),(R (R (R u108 Z2270 108) u112 112) u124 124)⟩,Z3433⟩,⟨⟨Z647,Z5113,Z647,Z647⟩,⟨(R u27 Z1560 27),Z6577,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u116 Z2570 116),Z7298,(R u116 Z2570 116),(R u116 Z2570 116)⟩,Z3721⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4044 u8 8),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z828 u112 112),(R (R Z6048 u6 6) u18 18),(R Z828 u112 112),(R Z828 u112 112)⟩,⟨(R u116 Z1854 116),Z6840,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u121 Z2930 121),(R (R Z7634 u24 24) u30 30),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z348,Z4404,Z348,Z348⟩,⟨Z1167,Z6233,Z1167,Z1167⟩,⟨Z2060,(R (R Z6990 u6 6) u30 30),Z2060,Z2060⟩,Z3226⟩,⟨⟨Z511,Z4716,Z511,Z511⟩,⟨(R u91 Z1385 91),(R Z6372 u18 18),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u111 (R u101 Z2313 101) 111),Z7161,(R u111 (R u101 Z2313 101) 111),(R u111 (R u101 Z2313 101) 111)⟩,Z3508⟩,⟨⟨Z703,Z5361,Z703,Z703⟩,⟨(R (R (R Z1628 u24 24) u30 30) u64 64),(R (R Z6719 u6 6) u24 24),(R (R (R Z1628 u24 24) u30 30) u64 64),(R (R (R Z1628 u24 24) u30 30) u64 64)⟩,⟨Z2646,(R Z7341 u24 24),Z2646,Z2646⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4120,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z935 u86 86),(R Z6070 u6 6),(R Z935 u86 86),(R Z935 u86 86)⟩,⟨(R u101 Z1891 101),(R Z6892 u6 6),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u57 Z2950 57),(R Z7691 u30 30),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z392,(R Z4488 u112 112),Z392,Z392⟩,⟨Z1233,Z6259,Z1233,Z1233⟩,⟨Z2135,Z7043,Z2135,Z2135⟩,(R u128 (R (R Z3311 u112 112) u124 124) 128)⟩,⟨⟨Z567,(R (R Z4765 u8 8) u124 124),Z567,Z567⟩,⟨(R u27 Z1403 27),(R Z6458 u24 24),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R Z2354 u38 38),(R (R Z7203 u18 18) u24 24),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3615⟩,⟨⟨Z719,(R Z5786 u124 124),Z719,Z719⟩,⟨(R u128 Z1650 128),Z6742,(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨(R (R u116 Z2699 116) u124 124),(R (R Z7400 u18 18) u30 30),(R (R u116 Z2699 116) u124 124),(R (R u116 Z2699 116) u124 124)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3979 u8 8),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u111 Z765 111),(R Z5982 u24 24),(R u111 Z765 111),(R u111 Z765 111)⟩,⟨Z1760,Z6777,Z1760,Z1760⟩,⟨Z2843,Z7451,Z2843,Z2843⟩⟩,⟨⟨Z185,Z4184,Z185,Z185⟩,⟨(R (R Z1013 u18 18) u52 52),Z6136,(R (R Z1013 u18 18) u52 52),(R (R Z1013 u18 18) u52 52)⟩,⟨Z1958,(R Z6924 u6 6),Z1958,Z1958⟩,(R (R Z3076 u44 44) u52 52)⟩,⟨⟨(R u65 Z443 65),Z4588,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6310,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R (R Z2193 u44 44) u47 47),Z7080,(R (R Z2193 u44 44) u47 47),(R (R Z2193 u44 44) u47 47)⟩,Z3384⟩,⟨⟨Z608,Z5061,Z608,Z608⟩,⟨Z1538,(R Z6510 u30 30),Z1538,Z1538⟩,⟨(R (R Z2461 u44 44) u64 64),Z7251,(R (R Z2461 u44 44) u64 64),(R (R Z2461 u44 44) u64 64)⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4016 u8 8),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z806,(R Z6030 u6 6),Z806,Z806⟩,⟨Z1819,(R (R Z6818 u24 24) u30 30),Z1819,Z1819⟩,⟨Z2895,(R (R Z7520 u18 18) u30 30),Z2895,Z2895⟩⟩,⟨⟨(R Z298 u86 86),Z4276,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R u116 Z1033 116),(R Z6190 u30 30),(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u101 Z2000 101),(R (R Z6953 u6 6) u18 18),(R u101 Z2000 101),(R u101 Z2000 101)⟩,Z3155⟩,⟨⟨Z488,(R Z4672 u112 112),Z488,Z488⟩,⟨(R u27 Z1363 27),(R (R Z6353 u18 18) u24 24),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R (R (R u108 Z2274 108) u112 112) u124 124),(R Z7120 u30 30),(R (R (R u108 Z2274 108) u112 112) u124 124),(R (R (R u108 Z2274 108) u112 112) u124 124)⟩,Z3441⟩,⟨⟨Z669,Z5155,Z669,Z669⟩,⟨(R u27 Z1572 27),Z6594,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u116 Z2583 116),(R (R Z7308 u18 18) u24 24),(R u116 Z2583 116),(R u116 Z2583 116)⟩,Z3743⟩⟩,⟨⟨⟨Z87,Z4056,Z87,Z87⟩,⟨(R u65 Z866 65),(R (R Z6056 u6 6) u24 24),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u108 Z1859 108),Z6850,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u121 Z2934 121),(R Z7643 u24 24),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z380,Z4420,Z380,Z380⟩,⟨Z1182,(R Z6238 u18 18),Z1182,Z1182⟩,⟨(R u57 Z2067 57),(R Z6999 u6 6),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R (R Z3236 u47 47) u64 64)⟩,⟨⟨(R u27 Z528 27),(R Z4733 u8 8),(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u91 Z1390 91),(R Z6380 u18 18),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2329,(R Z7177 u30 30),Z2329,Z2329⟩,Z3515⟩,⟨⟨Z707,Z5406,Z707,Z707⟩,⟨(R (R (R Z1632 u24 24) u30 30) u64 64),(R Z6723 u6 6),(R (R (R Z1632 u24 24) u30 30) u64 64),(R (R (R Z1632 u24 24) u30 30) u64 64)⟩,⟨(R u116 Z2679 116),(R Z7347 u30 30),(R u116 Z2679 116),(R u116 Z2679 116)⟩,Z3820⟩⟩,⟨⟨⟨Z139,Z4134,Z139,Z139⟩,⟨(R u27 Z945 27),(R Z6080 u6 6),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1895 101),(R Z6901 u6 6),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u57 Z2955 57),(R Z7703 u30 30),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z396,Z4516,Z396,Z396⟩,⟨Z1244,Z6270,Z1244,Z1244⟩,⟨(R u108 Z2144 108),Z7051,(R u108 Z2144 108),(R u108 Z2144 108)⟩,(R u128 (R (R Z3315 u112 112) u124 124) 128)⟩,⟨⟨Z579,(R (R Z4777 u8 8) u112 112),Z579,Z579⟩,⟨(R u91 Z1423 91),(R Z6469 u24 24),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2377 u112 112),(R Z7207 u18 18),(R Z2377 u112 112),(R Z2377 u112 112)⟩,Z3620⟩,⟨⟨Z726,(R Z5841 u112 112),Z726,Z726⟩,⟨Z1659,(R Z6750 u18 18),Z1659,Z1659⟩,⟨(R u54 Z2764 54),(R Z7405 u18 18),(R u54 Z2764 54),(R u54 Z2764 54)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3984 u8 8),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z771,(R Z5987 u30 30),Z771,Z771⟩,⟨Z1765,Z6783,Z1765,Z1765⟩,⟨Z2855,Z7462,Z2855,Z2855⟩⟩,⟨⟨Z190,Z4216,Z190,Z190⟩,⟨Z1018,Z6164,Z1018,Z1018⟩,⟨(R u37 Z1970 37),(R (R Z6934 u6 6) u24 24),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u57 Z3112 57)⟩,⟨⟨Z463,Z4608,Z463,Z463⟩,⟨(R Z1330 u30 30),Z6314,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u111 (R u108 Z2201 108) 111),(R Z7086 u18 18),(R u111 (R u108 Z2201 108) 111),(R u111 (R u108 Z2201 108) 111)⟩,Z3390⟩,⟨⟨Z612,Z5079,Z612,Z612⟩,⟨(R Z1547 u86 86),Z6536,(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨(R u121 Z2523 121),Z7263,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3692⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4024 u8 8) u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z814,(R Z6040 u6 6),Z814,Z814⟩,⟨Z1845,(R Z6823 u24 24),Z1845,Z1845⟩,⟨(R u128 Z2905 128),(R Z7529 u18 18),(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z4308,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u22 (R u21 Z1044 21) 22),Z6198,(R u22 (R u21 Z1044 21) 22),(R u22 (R u21 Z1044 21) 22)⟩,⟨(R (R Z2033 u8 8) u38 38),(R (R Z6973 u6 6) u24 24),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,(R u128 Z3188 128)⟩,⟨⟨Z499,Z4688,Z499,Z499⟩,⟨(R u27 Z1377 27),(R (R Z6357 u18 18) u30 30),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u37 Z2284 37),Z7129,(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3447⟩,⟨⟨Z675,(R Z5180 u124 124),Z675,Z675⟩,⟨(R u91 Z1586 91),Z6624,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2613,(R Z7312 u18 18),Z2613,Z2613⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4084,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z918,(R (R Z6060 u6 6) u30 30),Z918,Z918⟩,⟨(R u116 Z1863 116),Z6872,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u121 Z2942 121),(R Z7652 u24 24),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z384,(R Z4444 u112 112),Z384,Z384⟩,⟨Z1194,(R Z6247 u24 24),Z1194,Z1194⟩,⟨(R u121 Z2096 121),(R Z7010 u6 6),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u128 Z3246 128)⟩,⟨⟨(R u91 Z548 91),(R Z4739 u8 8),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1394,(R (R Z6449 u24 24) u30 30),Z1394,Z1394⟩,⟨Z2336,Z7186,Z2336,Z2336⟩,Z3566⟩,⟨⟨Z711,(R Z5570 u112 112),Z711,Z711⟩,⟨(R u128 Z1641 128),Z6732,(R u128 Z1641 128),(R u128 Z1641 128)⟩,⟨(R u116 Z2686 116),Z7360,(R u116 Z2686 116),(R u116 Z2686 116)⟩,Z3829⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4148,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u91 Z967 91),Z6104,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1899 101),(R (R Z6906 u6 6) u30 30),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u121 Z2979 121),Z7733,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z400,Z4536,Z400,Z400⟩,⟨(R Z1249 u86 86),(R Z6294 u18 18),(R Z1249 u86 86),(R Z1249 u86 86)⟩,⟨Z2150,(R Z7057 u30 30),Z2150,Z2150⟩,Z3321⟩,⟨⟨(R Z590 u44 44),(R Z4859 u8 8),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R Z1446 u124 124),(R Z6485 u24 24),(R Z1446 u124 124),(R Z1446 u124 124)⟩,⟨(R u111 Z2427 111),(R Z7228 u24 24),(R u111 Z2427 111),(R u111 Z2427 111)⟩,Z3637⟩,⟨⟨Z751,(R Z5953 u6 6),Z751,Z751⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6755,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u54 (R (R Z2774 u38 38) u53 53) 54),(R Z7425 u24 24),(R u54 (R (R Z2774 u38 38) u53 53) 54),(R u54 (R (R Z2774 u38 38) u53 53) 54)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4000 u8 8),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z787,Z5994,Z787,Z787⟩,⟨Z1788,Z6791,Z1788,Z1788⟩,⟨Z2859,(R (R Z7503 u18 18) u24 24),Z2859,Z2859⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z4236,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u116 Z1025 116),(R Z6177 u18 18),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u111 (R u101 Z1986 101) 111),(R Z6938 u6 6),(R u111 (R u101 Z1986 101) 111),(R u111 (R u101 Z1986 101) 111)⟩,(R u121 Z3136 121)⟩,⟨⟨Z475,(R Z4624 u112 112),Z475,Z475⟩,⟨Z1350,Z6318,Z1350,Z1350⟩,⟨(R u108 Z2251 108),(R (R Z7107 u24 24) u30 30),(R u108 Z2251 108),(R u108 Z2251 108)⟩,Z3415⟩,⟨⟨(R Z639 u5 5),Z5086,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1553,Z6548,Z1553,Z1553⟩,⟨Z2541,(R Z7293 u18 18),Z2541,Z2541⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4036 u8 8),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z824,(R Z6044 u6 6),Z824,Z824⟩,⟨(R u116 Z1850 116),(R Z6831 u30 30),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u57 Z2923 57),(R Z7540 u18 18),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z332,Z4384,Z332,Z332⟩,⟨Z1148,Z6204,Z1148,Z1148⟩,⟨Z2053,(R (R Z6982 u6 6) u30 30),Z2053,Z2053⟩,(R u128 Z3200 128)⟩,⟨⟨Z507,Z4704,Z507,Z507⟩,⟨(R u91 Z1381 91),(R Z6362 u18 18),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u111 (R u101 Z2304 101) 111),Z7139,(R u111 (R u101 Z2304 101) 111),(R u111 (R u101 Z2304 101) 111)⟩,Z3469⟩,⟨⟨Z699,(R Z5190 u124 124),Z699,Z699⟩,⟨(R u91 Z1596 91),(R Z6714 u6 6),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u116 Z2623 116),(R Z7333 u24 24),(R u116 Z2623 116),(R u116 Z2623 116)⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4108,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z931 u86 86),(R Z6066 u6 6),(R Z931 u86 86),(R Z931 u86 86)⟩,⟨(R u37 Z1882 37),(R (R Z6887 u6 6) u18 18),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2946,(R Z7665 u24 24),Z2946,Z2946⟩⟩,⟨⟨Z388,Z4464,Z388,Z388⟩,⟨(R Z1198 u85 85),Z6254,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2117,Z7038,Z2117,Z2117⟩,(R u128 Z3292 128)⟩,⟨⟨(R u91 Z557 91),(R Z4752 u8 8),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1399 27),(R Z6453 u24 24),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2345,Z7192,Z2345,Z2345⟩,Z3578⟩,⟨⟨Z715,(R Z5754 u112 112),Z715,Z715⟩,⟨Z1646,(R Z6737 u30 30),Z1646,Z1646⟩,⟨(R (R u116 Z2695 116) u124 124),Z7371,(R (R u116 Z2695 116) u124 124),(R (R u116 Z2695 116) u124 124)⟩,Z3840⟩⟩,⟨⟨⟨Z172,Z4156,Z172,Z172⟩,⟨(R u91 Z977 91),Z6112,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1904 101),(R Z6911 u6 6),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7746,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z404,Z4552,Z404,Z404⟩,⟨(R Z1253 u86 86),(R Z6302 u24 24),(R Z1253 u86 86),(R Z1253 u86 86)⟩,⟨(R u108 Z2157 108),Z7066,(R u108 Z2157 108),(R u108 Z2157 108)⟩,Z3339⟩,⟨⟨Z596,(R (R Z4876 u8 8) u112 112),Z596,Z596⟩,⟨(R Z1494 u85 85),(R Z6496 u30 30),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R (R u111 Z2432 111) u112 112),(R Z7236 u24 24),(R (R u111 Z2432 111) u112 112),(R (R u111 Z2432 111) u112 112)⟩,Z3644⟩,⟨⟨Z755,Z5960,Z755,Z755⟩,⟨Z1726,Z6764,Z1726,Z1726⟩,⟨Z2815,(R Z7434 u30 30),Z2815,Z2815⟩,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3975 u8 8),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z761,Z5970,Z761,Z761⟩,⟨(R Z1737 u38 38),Z6770,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2832 u53 53),Z7444,(R Z2832 u53 53),(R Z2832 u53 53)⟩⟩,⟨⟨Z179,Z4176,Z179,Z179⟩,⟨Z989,(R Z6124 u24 24),Z989,Z989⟩,⟨(R u101 Z1938 101),(R (R Z6921 u6 6) u30 30),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7806,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u65 Z434 65),Z4576,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z6307 u30 30),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2162,Z7073,Z2162,Z2162⟩,Z3355⟩,⟨⟨Z605,Z4912,Z605,Z605⟩,⟨Z1529,(R Z6503 u30 30),Z1529,Z1529⟩,⟨(R (R Z2457 u44 44) u47 47),(R Z7246 u30 30),(R (R Z2457 u44 44) u47 47),(R (R Z2457 u44 44) u47 47)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4010 u8 8),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z801 u8 8),Z6008,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1815,(R Z6798 u18 18),Z1815,Z1815⟩,⟨(R u116 Z2892 116),(R (R Z7513 u18 18) u30 30),(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩,⟨⟨Z295,Z4260,Z295,Z295⟩,⟨(R u116 Z1030 116),(R Z6186 u24 24),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u101 Z1997 101),(R (R Z6949 u6 6) u18 18),(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u121 Z3144 121)⟩,⟨⟨Z484,(R (R Z4664 u112 112) u124 124),Z484,Z484⟩,⟨Z1355,Z6342,Z1355,Z1355⟩,⟨(R (R u108 Z2271 108) u112 112),(R Z7116 u24 24),(R (R u108 Z2271 108) u112 112),(R (R u108 Z2271 108) u112 112)⟩,Z3436⟩,⟨⟨Z665,(R Z5135 u124 124),Z665,Z665⟩,⟨(R u27 Z1566 27),Z6578,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u116 Z2571 116),Z7299,(R u116 Z2571 116),(R u116 Z2571 116)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4046 u8 8),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z829 u112 112),(R (R Z6053 u6 6) u24 24),(R Z829 u112 112),(R Z829 u112 112)⟩,⟨(R u108 Z1855 108),Z6842,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u121 Z2931 121),(R (R Z7635 u24 24) u30 30),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z349,Z4408,Z349,Z349⟩,⟨Z1168,Z6234,Z1168,Z1168⟩,⟨(R Z2061 u112 112),(R Z6992 u6 6),(R Z2061 u112 112),(R Z2061 u112 112)⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨Z512,Z4720,Z512,Z512⟩,⟨(R u91 Z1387 91),(R Z6377 u18 18),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u111 (R u101 Z2316 101) 111),Z7173,(R u111 (R u101 Z2316 101) 111),(R u111 (R u101 Z2316 101) 111)⟩,Z3510⟩,⟨⟨Z704,(R Z5383 u112 112),Z704,Z704⟩,⟨(R (R Z1629 u30 30) u64 64),(R (R Z6720 u6 6) u30 30),(R (R Z1629 u30 30) u64 64),(R (R Z1629 u30 30) u64 64)⟩,⟨(R u116 Z2674 116),(R Z7343 u30 30),(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3791⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4124,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z936,(R Z6071 u6 6),Z936,Z936⟩,⟨(R u101 Z1892 101),(R Z6893 u6 6),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u57 Z2952 57),(R Z7695 u30 30),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z393,Z4492,Z393,Z393⟩,⟨Z1235,Z6260,Z1235,Z1235⟩,⟨Z2137,Z7044,Z2137,Z2137⟩,(R u128 (R Z3312 u124 124) 128)⟩,⟨⟨Z570,(R Z4766 u8 8),Z570,Z570⟩,⟨(R u27 Z1404 27),(R Z6460 u24 24),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2355 u38 38),(R (R Z7204 u18 18) u30 30),(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3616⟩,⟨⟨Z720,(R Z5796 u112 112),Z720,Z720⟩,⟨(R u128 Z1651 128),Z6746,(R u128 Z1651 128),(R u128 Z1651 128)⟩,⟨(R u101 Z2738 101),(R Z7401 u18 18),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3980 u8 8),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u111 Z766 111),(R Z5984 u24 24),(R u111 Z766 111),(R u111 Z766 111)⟩,⟨Z1761,(R Z6779 u18 18),Z1761,Z1761⟩,⟨Z2845,Z7453,Z2845,Z2845⟩⟩,⟨⟨Z186,Z4188,Z186,Z186⟩,⟨(R (R Z1014 u24 24) u52 52),Z6138,(R (R Z1014 u24 24) u52 52),(R (R Z1014 u24 24) u52 52)⟩,⟨(R u37 Z1959 37),(R Z6926 u6 6),(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R (R (R Z3077 u44 44) u52 52) u64 64)⟩,⟨⟨(R u65 Z450 65),(R Z4596 u112 112),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6311,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u111 (R u108 Z2197 108) 111),(R (R Z7083 u18 18) u24 24),(R u111 (R u108 Z2197 108) 111),(R u111 (R u108 Z2197 108) 111)⟩,Z3385⟩,⟨⟨(R u108 Z609 108),Z5067,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1539,(R Z6511 u30 30),Z1539,Z1539⟩,⟨(R u57 Z2490 57),Z7255,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4020 u8 8),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z808,(R Z6032 u6 6),Z808,Z808⟩,⟨Z1822,(R Z6819 u24 24),Z1822,Z1822⟩,⟨(R u128 (R u116 Z2902 116) 128),(R Z7522 u18 18),(R u128 (R u116 Z2902 116) 128),(R u128 (R u116 Z2902 116) 128)⟩⟩,⟨⟨Z300,(R Z4288 u112 112),Z300,Z300⟩,⟨(R u116 Z1034 116),(R Z6192 u30 30),(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z2011,(R (R Z6957 u6 6) u18 18),Z2011,Z2011⟩,Z3158⟩,⟨⟨Z496,Z4676,Z496,Z496⟩,⟨(R u27 Z1364 27),(R (R Z6354 u18 18) u24 24),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R (R (R u108 Z2275 108) u112 112) u124 124),(R Z7122 u30 30),(R (R (R u108 Z2275 108) u112 112) u124 124),(R (R (R u108 Z2275 108) u112 112) u124 124)⟩,Z3443⟩,⟨⟨Z670,(R Z5162 u124 124),Z670,Z670⟩,⟨(R u91 Z1580 91),Z6606,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2592 u118 118),(R (R Z7309 u18 18) u30 30),(R Z2592 u118 118),(R Z2592 u118 118)⟩,Z3745⟩⟩,⟨⟨⟨Z88,Z4072,Z88,Z88⟩,⟨(R u65 Z872 65),(R (R Z6057 u6 6) u30 30),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u116 Z1860 116),Z6854,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u121 Z2935 121),(R Z7644 u24 24),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z381,Z4428,Z381,Z381⟩,⟨Z1183,(R Z6240 u18 18),Z1183,Z1183⟩,⟨(R u57 Z2070 57),(R Z7001 u6 6),(R u57 Z2070 57),(R u57 Z2070 57)⟩,(R u128 Z3239 128)⟩,⟨⟨(R u27 Z531 27),(R Z4734 u8 8),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1391 91),(R Z6393 u18 18),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2330,Z7178,Z2330,Z2330⟩,Z3519⟩,⟨⟨Z708,Z5526,Z708,Z708⟩,⟨Z1634,(R Z6725 u6 6),Z1634,Z1634⟩,⟨(R u116 Z2680 116),Z7353,(R u116 Z2680 116),(R u116 Z2680 116)⟩,Z3823⟩⟩,⟨⟨⟨Z141,Z4136,Z141,Z141⟩,⟨(R u27 Z951 27),(R Z6094 u6 6),(R u27 Z951 27),(R u27 Z951 27)⟩,⟨(R u101 Z1896 101),(R Z6902 u6 6),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u57 Z2956 57),(R Z7706 u30 30),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z397,Z4520,Z397,Z397⟩,⟨Z1246,Z6286,Z1246,Z1246⟩,⟨(R u108 Z2145 108),Z7053,(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R u128 (R (R Z3316 u112 112) u124 124) 128)⟩,⟨⟨Z582,(R Z4789 u8 8),Z582,Z582⟩,⟨(R u91 Z1425 91),(R Z6470 u24 24),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z2378 u112 112),(R Z7209 u18 18),(R Z2378 u112 112),(R Z2378 u112 112)⟩,Z3632⟩,⟨⟨Z729,(R (R Z5850 u112 112) u124 124),Z729,Z729⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z6752 u24 24),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u54 (R u22 Z2766 22) 54),(R Z7409 u18 18),(R u54 (R u22 Z2766 22) 54),(R u54 (R u22 Z2766 22) 54)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3988 u8 8),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z777,(R Z5988 u30 30),Z777,Z777⟩,⟨Z1773,Z6784,Z1773,Z1773⟩,⟨Z2856,Z7466,Z2856,Z2856⟩⟩,⟨⟨Z191,Z4220,Z191,Z191⟩,⟨(R u116 Z1019 116),Z6170,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u37 Z1971 37),(R (R Z6935 u6 6) u30 30),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u57 Z3117 57)⟩,⟨⟨Z469,(R Z4612 u124 124),Z469,Z469⟩,⟨Z1344,Z6315,Z1344,Z1344⟩,⟨(R u111 (R u108 Z2203 108) 111),(R Z7087 u18 18),(R u111 (R u108 Z2203 108) 111),(R u111 (R u108 Z2203 108) 111)⟩,Z3403⟩,⟨⟨Z618,(R Z5081 u112 112),Z618,Z618⟩,⟨(R Z1548 u86 86),Z6538,(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨(R u121 Z2525 121),Z7266,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3694⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4028 u8 8),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z815,(R Z6041 u6 6),Z815,Z815⟩,⟨(R u108 Z1846 108),(R Z6827 u24 24),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u57 Z2915 57),(R Z7531 u18 18),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z4312,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u22 (R u21 Z1047 21) 22),Z6199,(R u22 (R u21 Z1047 21) 22),(R u22 (R u21 Z1047 21) 22)⟩,⟨(R (R Z2034 u8 8) u38 38),(R (R Z6974 u6 6) u24 24),(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,Z3194⟩,⟨⟨Z501,Z4692,Z501,Z501⟩,⟨(R u91 Z1378 91),(R (R Z6358 u18 18) u30 30),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u37 Z2285 37),Z7131,(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3449⟩,⟨⟨Z678,Z5181,Z678,Z678⟩,⟨(R u91 Z1590 91),Z6666,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2616 u52 52),(R Z7314 u18 18),(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4088,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z924,(R Z6062 u6 6),Z924,Z924⟩,⟨(R u116 (R u108 Z1864 108) 116),(R Z6884 u6 6),(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨(R u121 Z2943 121),(R Z7654 u24 24),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z385,Z4448,Z385,Z385⟩,⟨(R Z1195 u85 85),(R Z6248 u24 24),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u121 Z2100 121),(R Z7014 u6 6),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u128 (R u111 Z3247 111) 128)⟩,⟨⟨(R u91 Z550 91),(R Z4741 u8 8),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1395 27),(R (R Z6450 u24 24) u30 30),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2339,(R Z7188 u18 18),Z2339,Z2339⟩,Z3570⟩,⟨⟨Z712,(R Z5574 u124 124),Z712,Z712⟩,⟨(R u128 Z1642 128),Z6733,(R u128 Z1642 128),(R u128 Z1642 128)⟩,⟨(R u116 Z2689 116),Z7362,(R u116 Z2689 116),(R u116 Z2689 116)⟩,Z3830⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4150,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u91 Z970 91),Z6106,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 Z1901 101),(R Z6907 u6 6),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u121 Z2980 121),Z7735,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z401,(R Z4544 u124 124),Z401,Z401⟩,⟨(R Z1250 u86 86),(R Z6295 u18 18),(R Z1250 u86 86),(R Z1250 u86 86)⟩,⟨(R u108 Z2154 108),Z7058,(R u108 Z2154 108),(R u108 Z2154 108)⟩,Z3326⟩,⟨⟨(R Z591 u44 44),(R (R Z4861 u8 8) u112 112),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1447,(R Z6486 u24 24),Z1447,Z1447⟩,⟨(R (R u111 Z2429 111) u112 112),(R Z7229 u24 24),(R (R u111 Z2429 111) u112 112),(R (R u111 Z2429 111) u112 112)⟩,Z3639⟩,⟨⟨Z752,(R Z5954 u6 6),Z752,Z752⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6756,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2806,(R Z7426 u24 24),Z2806,Z2806⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4002 u8 8),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z793,Z5996,Z793,Z793⟩,⟨Z1791,(R (R Z6794 u18 18) u24 24),Z1791,Z1791⟩,⟨(R u54 Z2862 54),(R (R Z7504 u18 18) u24 24),(R u54 Z2862 54),(R u54 Z2862 54)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),(R Z4244 u124 124),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1026,(R Z6178 u18 18),Z1026,Z1026⟩,⟨(R u101 Z1987 101),(R Z6940 u6 6),(R u101 Z1987 101),(R u101 Z1987 101)⟩,(R u121 Z3137 121)⟩,⟨⟨Z478,Z4636,Z478,Z478⟩,⟨Z1351,Z6319,Z1351,Z1351⟩,⟨(R u108 Z2253 108),(R Z7108 u24 24),(R u108 Z2253 108),(R u108 Z2253 108)⟩,Z3417⟩,⟨⟨(R Z640 u5 5),Z5106,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u27 Z1554 27),Z6564,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u54 Z2547 54),(R Z7295 u24 24),(R u54 Z2547 54),(R u54 Z2547 54)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4038 u8 8) u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z825 u112 112),(R (R Z6045 u6 6) u18 18),(R Z825 u112 112),(R Z825 u112 112)⟩,⟨Z1851,(R Z6833 u30 30),Z1851,Z1851⟩,⟨(R u57 Z2924 57),(R Z7544 u18 18),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z334,Z4388,Z334,Z334⟩,⟨(R u21 Z1160 21),Z6210,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z2056,(R (R Z6983 u6 6) u30 30),Z2056,Z2056⟩,Z3203⟩,⟨⟨Z508,Z4708,Z508,Z508⟩,⟨(R u91 Z1382 91),(R Z6364 u18 18),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u101 Z2307 101),Z7143,(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3470⟩,⟨⟨Z700,(R Z5191 u124 124),Z700,Z700⟩,⟨(R u91 Z1597 91),(R Z6715 u6 6),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u116 Z2626 116),(R Z7334 u24 24),(R u116 Z2626 116),(R u116 Z2626 116)⟩,Z3784⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4112 u124 124),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z932 u86 86),(R Z6067 u6 6),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u53 53),(R (R Z6889 u6 6) u24 24),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u53 53),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u53 53)⟩,⟨(R u57 Z2947 57),(R Z7676 u24 24),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z389,Z4472,Z389,Z389⟩,⟨Z1199,Z6256,Z1199,Z1199⟩,⟨Z2122,(R Z7039 u18 18),Z2122,Z2122⟩,(R u128 Z3294 128)⟩,⟨⟨Z560,(R Z4754 u8 8),Z560,Z560⟩,⟨(R u27 Z1400 27),(R Z6454 u24 24),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2348,Z7193,Z2348,Z2348⟩,Z3579⟩,⟨⟨Z716,Z5757,Z716,Z716⟩,⟨(R u128 Z1647 128),Z6738,(R u128 Z1647 128),(R u128 Z1647 128)⟩,⟨(R u116 Z2696 116),Z7375,(R u116 Z2696 116),(R u116 Z2696 116)⟩,Z3841⟩⟩,⟨⟨⟨Z173,(R Z4162 u112 112),Z173,Z173⟩,⟨(R u91 Z979 91),(R Z6114 u18 18),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1932 101),(R Z6915 u6 6),(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7757,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z405,Z4556,Z405,Z405⟩,⟨Z1254,(R Z6303 u24 24),Z1254,Z1254⟩,⟨(R u108 Z2158 108),(R Z7068 u18 18),(R u108 Z2158 108),(R u108 Z2158 108)⟩,Z3341⟩,⟨⟨(R u108 Z598 108),(R (R Z4884 u8 8) u112 112),(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R Z1495 u85 85),(R Z6498 u30 30),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R (R u111 Z2433 111) u112 112),(R Z7238 u30 30),(R (R u111 Z2433 111) u112 112),(R (R u111 Z2433 111) u112 112)⟩,Z3645⟩,⟨⟨(R u111 Z757 111),Z5962,(R u111 Z757 111),(R u111 Z757 111)⟩,⟨(R Z1733 u38 38),(R Z6765 u18 18),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2824,(R Z7435 u30 30),Z2824,Z2824⟩,Z3883⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35157 ok35157)
