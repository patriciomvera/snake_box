import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s15291 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8117459201921619902512) (lf 155653) (lf 155653)) (lf 5436416071) (lf 16980599003) (lf 990890336124108848)) (node (node (lf 48930482233353) (lf 1071977664975962192) (lf 48930482233353) (lf 48930482233353)) (lf 66526963769431) (lf 3326235) (lf 999873890375827464)) (node (lf 1384489) (lf 140752589652128) (lf 3391859) (lf 720660608143589402)) (node (lf 16711622837) (lf 8855513644349823500462) (lf 8855446060660679245876) (lf 8781442900588476366880))) (node (node (node (lf 73735) (lf 8707854091473201627184) (lf 73735) (lf 73735)) (lf 12175328519692063703106) (lf 9335178535360133824700) (lf 1062970470351863900)) (node (lf 1548443) (lf 16846135515) (lf 3178813) (lf 6936696429023057936404)) (node (lf 1941669) (lf 7449927751) (lf 1135039055815114819) (lf 8191147086930162090010)) (node (lf 68723839311925) (lf 70926084186161) (lf 9150593983432754987092) (lf 1071944679627030560))) (node (node (node (lf 385055) (lf 990895278289256508) (lf 385055) (lf 385055)) (lf 7449862223) (lf 70926889525313) (lf 8781343808202534502408)) (node (lf 999887088878043286) (lf 1135030266232520916) (lf 3342667) (lf 8781442893991406600212)) (node (lf 4362477615) (lf 8120999977) (lf 9298113859841822457880) (lf 1062934181703188506)) (node (lf 70922862567457) (lf 2023635) (lf 98415418146824) (lf 8117414159328276348964))) (node (node (node (lf 10182836929063844724740) (lf 1153030364848586822) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 16443482325) (lf 3326211) (lf 792708306576998408)) (node (lf 10773348921001831055364) (lf 53332690051105) (lf 3211615) (lf 1062930883168305172)) (node (lf 93696104730989123072213014) (lf 13429734148749317144652) (lf 8486529186987256873000) (lf 6493992592248802672672)) (node (lf 1867976) (lf 16443416757) (lf 806241101060374560) (lf 8191345250811324891172)))) (node (node (node (node (lf 286727) (lf 96762929479728) (lf 286727) (lf 286727)) (lf 13490512009) (lf 70926889492573) (lf 103366106153020)) (node (node (lf 720660063086346376) (lf 1153043558988234832) (lf 720660063086346376) (lf 720660063086346376)) (lf 66526963769429) (lf 3227941) (lf 1062924286098604040)) (node (lf 92919941079177) (lf 15369789603) (lf 3449251) (lf 6493992588950267789338)) (node (lf 16711622825) (lf 1974385) (lf 8855446063959214129210) (lf 846764696781946912))) (node (node (node (lf 13355786375) (lf 8781713125362212110384) (lf 13355786375) (lf 13355786375)) (lf 15705260238) (lf 115457138711704186634616894) (lf 6936642379230459625480)) (node (lf 1810593) (lf 14698569883) (lf 3547567) (lf 8117288049742616723476)) (node (lf 401455) (lf 1108016365720846534) (lf 7822131139562495524888) (lf 846761397710192666)) (node (lf 1581245) (lf 141303419363565) (lf 9298239994716249522262) (lf 8707854082677108604960))) (node (node (node (lf 1216014783430770694) (lf 1153024867290513468) (lf 1216014783430770694) (lf 1216014783430770694)) (lf 16040714439) (lf 9482770506747171700960) (lf 720650712538939400)) (node (lf 2214846489) (lf 123710025162911) (lf 3260753) (lf 846758099712180244)) (node (lf 106114751783081) (lf 7449976939) (lf 9298122867041077215256) (lf 999883785980543002)) (node (lf 141300197695665) (lf 1859795) (lf 98416223453204) (lf 9445579732637779984420))) (node (node (node (lf 10182981059645284720644) (lf 1153030364848652358) (lf 10182981059645284720644) (lf 10182981059645284720644)) (lf 48934106587207) (lf 3326223) (lf 8707655911099364409352)) (node (lf 125905424130211) (lf 70925010329681) (lf 3309929) (lf 1062930883168370708)) (node (lf 1515671) (lf 16175177957) (lf 9150620980841263448104) (lf 738678305724858400)) (node (lf 98530627489893313900199942) (lf 2023655) (lf 135800424103968) (lf 8781713118765142343716)))) (node (node (node (node (lf 548899) (lf 1071953475720052784) (lf 548899) (lf 548899)) (lf 745549) (lf 68727329366077) (lf 108863664291910)) (node (node (lf 1269787) (lf 1062970465587003480) (lf 1269787) (lf 1269787)) (lf 103971162662587912732344344) (lf 3162411) (lf 8781713103371979554824)) (node (lf 163831125229602) (lf 7315693605) (lf 3408255) (lf 8117306067439661121562)) (node (lf 8254873627) (lf 8657969263) (lf 8855401031261475225664) (lf 9445579730438756728864))) (node (node (node (lf 79791760605869319544422404) (lf 8707755018878469062716) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 1695823) (lf 9445881521099734106334) (lf 6051225685288554807304)) (node (lf 990895282853200020) (lf 12839366271999406669900) (lf 3260743) (lf 8707601874500905631764)) (node (lf 7449468967) (lf 7584145509) (lf 9297870665461944008728) (lf 8707709964190497603610)) (node (lf 12953575583) (lf 140753663525040) (lf 9372026976508780085344) (lf 7305703376888051138596))) (node (node (node (lf 401441) (lf 9445723861019995635772) (lf 401441) (lf 401441)) (lf 101553901350691461298487368) (lf 9482770504547611443392) (lf 6493992579054663139336)) (node (lf 12953329823) (lf 9371954918371161194654) (lf 3227993) (lf 9445579723841686962196)) (node (lf 483379) (lf 16040960235) (lf 9298275989428408090648) (lf 8191345245313766752282)) (node (lf 9445602264933595545760) (lf 16980582645) (lf 806232304564568090) (lf 90165859713060))) (node (node (node (lf 14429659287) (lf 8781713137456840015942) (lf 14429659287) (lf 14429659287)) (lf 122609976533143) (lf 3277077) (lf 846751502642413576)) (node (lf 1026919682362613922) (lf 70925010313297) (lf 3260781) (lf 9445723839029763080212)) (node (lf 1564839) (lf 1957999) (lf 8855446057362144362542) (lf 8781388857392947822624)) (node (lf 118210990497927) (lf 8120901689) (lf 135800692539428) (lf 846773492874969136)))) (node (node (node (node (lf 1409359877) (lf 1062946276331159600) (lf 1409359877) (lf 1409359877)) (lf 876623) (lf 141304224522429) (lf 135804450734160)) (node (node (lf 1270064576834265106) (lf 9445732885811436437596) (lf 1270064576834265106) (lf 1270064576834265106)) (lf 6241869851) (lf 3309867) (lf 8117261028144852451348)) (node (lf 1450149) (lf 16443547813) (lf 1134993975838007326) (lf 7305703371390492999706)) (node (lf 1126003273486450842) (lf 8657969261) (lf 9298239982621621616704) (lf 87966836457504))) (node (node (node (lf 109961364447366) (lf 999902477678149692) (lf 109961364447366) (lf 109961364447366)) (lf 663631) (lf 70927023841345) (lf 693629114774667272)) (node (lf 6375612447) (lf 12839492374438441812044) (lf 3195211) (lf 792714904183635988)) (node (lf 130853696299174) (lf 7584145449) (lf 9150449835259330035736) (lf 8781541976481743814682)) (node (lf 12819226783) (lf 2007267) (lf 9150666049822886068324) (lf 8781442902787499622436))) (node (node (node (lf 5436219425) (lf 990900775847329862) (lf 5436219425) (lf 5436219425)) (lf 14430134419) (lf 3227907) (lf 8117306057544056471560)) (node (lf 303139) (lf 1843297) (lf 3244381) (lf 8781541973183208931348)) (node (lf 1466515) (lf 1941613) (lf 8855446048566051340318) (lf 8707863086577828479002)) (node (lf 680003) (lf 16980549861) (lf 135800021450778) (lf 1071946878650286116))) (node (node (node (lf 1253401) (lf 130849266401360) (lf 1253401) (lf 1253401)) (lf 1108007568553853078) (lf 3195163) (lf 8707754990291166740488)) (node (lf 15503532199) (lf 141302345490593) (lf 3244399) (lf 9445795896623801139220)) (node (lf 2023591) (lf 110621361578709332567638062) (lf 9297996781644673400884) (lf 792721501253402656)) (node (lf 1035945575462789254) (lf 140754200477880) (lf 96762392371248) (lf 8781496952580097933360))))) (node (node (node (node (node (lf 286725) (lf 8191246178216592326704) (lf 286725) (lf 286725)) (lf 5973286983) (lf 17114816699) (lf 999897535378866224)) (node (node (lf 88520954929289) (lf 1153042459476590672) (lf 88520954929289) (lf 88520954929289)) (lf 53332287348761) (lf 3277089) (lf 1062924286098538504)) (node (lf 3288670245) (lf 6913024035) (lf 3424627) (lf 720660608680460314)) (node (lf 12953526441) (lf 9372026984762365821102) (lf 9298239976024551850036) (lf 9445525687243228184608))) (node (node (node (lf 581639) (lf 8781641067768174051376) (lf 581639) (lf 581639)) (lf 1794255) (lf 9445872510601273245884) (lf 5682263782215928414216)) (node (lf 1810587) (lf 14967070931) (lf 3244349) (lf 7305631310497920057364)) (node (lf 1941693) (lf 6912794663) (lf 6641539518842936737816) (lf 8707655920994969059354)) (node (lf 1423172670715281460) (lf 8657969233) (lf 9298167936022699835476) (lf 1153009474127659040))) (node (node (node (lf 647199) (lf 999902477678215228) (lf 647199) (lf 647199)) (lf 778319) (lf 70926621089857) (lf 6051252706886319079432)) (node (lf 999903581619609754) (lf 1826911) (lf 3178833) (lf 9445525680646158417940)) (node (lf 4362477609) (lf 8121098281) (lf 9371900836136794882072) (lf 1071941381092147226)) (node (lf 70922862469153) (lf 2056419) (lf 806232304161914900) (lf 8191201135623248773156))) (node (node (node (lf 10182981044251920580612) (lf 990900775847395398) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 14832803989) (lf 3211529) (lf 792708307113869320)) (node (lf 10773348927598900822020) (lf 53332690018385) (lf 3277151) (lf 1071938082557263892)) (node (lf 1515699) (lf 13429788193594314408012) (lf 8855464068462118993960) (lf 6936714450018637217824)) (node (lf 1867988) (lf 1040503) (lf 1112485875721568288) (lf 8707854084876131860516)))) (node (node (node (node (lf 548871) (lf 990888681219424304) (lf 548871) (lf 548871)) (lf 13490503816) (lf 70926889492541) (lf 103362079621180)) (node (node (lf 828750302635278484) (lf 1071986461069115472) (lf 828750302635278484) (lf 828750302635278484)) (lf 53332287332377) (lf 3260709) (lf 8707854069482969071624)) (node (lf 97318121808009) (lf 15772475619) (lf 3187075) (lf 6936714446720102334490)) (node (lf 16711622809) (lf 7584211053) (lf 9298167921729048674362) (lf 8117414157129253093408))) (node (node (node (lf 13356032135) (lf 891816085681651772) (lf 13356032135) (lf 13356032135)) (lf 6241787981) (lf 141304358887647) (lf 666607517010395144)) (node (lf 1548437) (lf 16846119067) (lf 3162439) (lf 8707583860102396117012)) (node (lf 7449485359) (lf 1108016365720846502) (lf 7895918115857467949080) (lf 846761398247063578)) (node (lf 4228341791) (lf 141303419363505) (lf 8855464099248444571744) (lf 8707863089876363362336))) (node (node (node (lf 270345) (lf 8191345264005464424508) (lf 270345) (lf 270345)) (lf 16040845519) (lf 9482770506747171700928) (lf 8117288043145546956808)) (node (lf 35736342749209) (lf 140202833862815) (lf 3293521) (lf 8117414150532183326740)) (node (lf 12953460905) (lf 8255283307) (lf 9371909843336049639448) (lf 1062934181703254042)) (node (lf 141300197695649) (lf 1859763) (lf 135799618797588) (lf 891802891542118436))) (node (node (node (lf 14295441557) (lf 8707854103567829532742) (lf 14295441557) (lf 14295441557)) (lf 52232775721031) (lf 3178773) (lf 8781442887394336833544)) (node (lf 15369281699) (lf 53332555800657) (lf 3178861) (lf 8191345242015231868948)) (node (lf 1564851) (lf 16980517101) (lf 9150666016837537234984) (lf 8117306070738196004896)) (node (lf 98531217785703672605851654) (lf 2023639) (lf 1062947929088426016) (lf 9445795905419894161444)))) (node (node (node (node (lf 9518817198302440767492) (lf 1153018270220681264) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 876621) (lf 68726792364093) (lf 135802974240838)) (node (node (lf 1270046982769172498) (lf 1153042459476590680) (lf 1270046982769172498) (lf 1270046982769172498)) (lf 103972048137830297449857048) (lf 3195179) (lf 5903651739295679725588)) (node (lf 163834346455074) (lf 15906676963) (lf 3441023) (lf 8707601877799440515098)) (node (lf 855787295844221082) (lf 7584211025) (lf 8855446067257749012544) (lf 891800692518862880))) (node (node (node (lf 110511187370119) (lf 8781541995173441486908) (lf 110511187370119) (lf 110511187370119)) (lf 5436465223) (lf 9445881518900173848766) (lf 6493947543058389352456)) (node (lf 1302559) (lf 12839492374438441861204) (lf 3293511) (lf 6936768486617095995412)) (node (lf 7449600047) (lf 8121016421) (lf 7822257240352062128152) (lf 9445579727140221845530)) (node (lf 17114341567) (lf 111830139851395718072385586) (lf 9298276029010826690656) (lf 792723699739787300))) (node (node (node (lf 663585) (lf 8707863105269526151228) (lf 663585) (lf 663585)) (lf 102157552558725185994768402) (lf 9482761497348356702400) (lf 6936714436824497684488)) (node (lf 12953329817) (lf 9371954918371161129118) (lf 3277145) (lf 891794095449096212)) (node (lf 1482931) (lf 16040943843) (lf 9372062965723380514840) (lf 8707854079378573721626)) (node (lf 9445602264933595480224) (lf 16712114405) (lf 806241100657721370) (lf 990882084149657636))) (node (node (node (lf 14429642899) (lf 120952453791824) (lf 14429642899) (lf 14429642899)) (lf 1108007568553951430) (lf 3293461) (lf 8117414143935113560072)) (node (lf 11342766243) (lf 70925010280529) (lf 3309933) (lf 8707863083279293595668)) (node (lf 1564823) (lf 62129856929895) (lf 9298194936729743179822) (lf 6936768493214165762080)) (node (lf 1035945575865450695) (lf 140754200477940) (lf 1062947929356861476) (lf 8117414165925346115632)))) (node (node (node (node (lf 2483101701) (lf 1071953475720118320) (lf 2483101701) (lf 2483101701)) (lf 745539) (lf 9445872513900345131196) (lf 129754385449040)) (node (lf 981886983952621714) (lf 6376087579) (lf 3326251) (lf 8707556838504631844884)) (node (lf 1548465) (lf 1099008066820260004) (lf 1080959575597277230) (lf 792718202181648410)) (node (lf 35738222026805) (lf 7584194641) (lf 8855401035659521736776) (lf 990879885126402080))) (node (node (node (lf 109962438189190) (lf 1062952873400860732) (lf 109962438189190) (lf 109962438189190)) (lf 6375989319) (lf 70926889590897) (lf 693629115311538184)) (node (lf 6375596059) (lf 14832853205) (lf 3244363) (lf 8117360107336654782484)) (node (lf 130854635831471) (lf 8121016361) (lf 7896161310237346398232) (lf 84668301574170)) (node (lf 1581121) (lf 2007251) (lf 9150666050922397696102) (lf 7305757420083579682852))) (node (node (node (lf 1204243) (lf 999907975236288582) (lf 1204243) (lf 1204243)) (lf 1744981) (lf 3260675) (lf 8707601867903835865096)) (node (lf 1017911383462019235) (lf 53332690051161) (lf 3277149) (lf 81369766690836)) (node (lf 33538661720085) (lf 62129722712165) (lf 9150593953745941037086) (lf 8781650062872800903194)) (node (lf 811075) (lf 16980549845) (lf 1062947928685772826) (lf 1153011673150914596))) (node (node (node (lf 18143619751945) (lf 140746079010896) (lf 18143619751945) (lf 18143619751945)) (lf 53332287348821) (lf 3244315) (lf 8781541966586139164680)) (node (lf 11745419427) (lf 123709958095008) (lf 3285391) (lf 6051252716781923729434)) (node (lf 2023575) (lf 140203773452495) (lf 8265006135112823734324) (lf 8117360113933724549152)) (node (lf 1035945575865442438) (lf 8523849851) (lf 98418102501424) (lf 9445579739234849751088))))) (node (node (node (node (node (lf 548869) (lf 8707755012281399296048) (lf 548869) (lf 548869)) (lf 5973352521) (lf 16846250171) (lf 1062947930162167856)) (node (node (lf 88520954912905) (lf 1062971565098647632) (lf 88520954912905) (lf 88520954912905)) (lf 66526426882073) (lf 3178789) (lf 1071931485487497224)) (node (lf 3825541157) (lf 15504023779) (lf 3539315) (lf 8117288053041151606810)) (node (lf 16711688377) (lf 9372026984762097385646) (lf 8855301948771138011194) (lf 7305757417884556427296))) (node (node (node (lf 10134560903) (lf 9445723854422925869104) (lf 10134560903) (lf 10134560903)) (lf 1925327) (lf 2089087) (lf 5903624711100845686792)) (node (lf 1319061) (lf 16846151899) (lf 3277117) (lf 720657309608706068)) (node (lf 129754989985956) (lf 131407143526599) (lf 6862900447727854010392) (lf 8781442897289941483546)) (node (lf 1423205656265465914) (lf 8657969201) (lf 8855446079352376918102) (lf 990879885126467616))) (node (node (node (lf 647215) (lf 1062952873400926268) (lf 647215) (lf 647215)) (lf 909391) (lf 70926084087873) (lf 6493974564656153624584)) (node (lf 999903581619609750) (lf 53332690034775) (lf 3211601) (lf 7305757411287486660628)) (node (lf 12953460911) (lf 13282196226605524254760) (lf 8265105198911463276568) (lf 1153006175592775706)) (node (lf 141300197744817) (lf 2056403) (lf 806241100255068180) (lf 8707709969688055742500))) (node (node (node (lf 10182981059645284720658) (lf 999907975236354118) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 1098999269653364884) (lf 3162383) (lf 8117360100739585015816)) (node (lf 10773348927599102173188) (lf 70925010329689) (lf 3318163) (lf 1153002877057892372)) (node (lf 1564857) (lf 13429788191944845590604) (lf 9150611973642008690728) (lf 7305649331493499338784)) (node (lf 1630279) (lf 2040055) (lf 846775146974248992) (lf 8781641061171104284708)))) (node (node (node (node (lf 286739) (lf 999895880608383024) (lf 286739) (lf 286739)) (lf 647245) (lf 70926889361469) (lf 135802303152188)) (node (node (lf 828746454143238280) (lf 1153051255569743952) (lf 828746454143238280) (lf 828746454143238280)) (lf 66526426865689) (lf 3309861) (lf 8781641045777941495816)) (node (lf 101716168319113) (lf 15504007331) (lf 3219847) (lf 7305649328194964455450)) (node (lf 4094124059) (lf 62129856946257) (lf 9298239979323086733370) (lf 8191201133424225517600))) (node (node (node (lf 1122313) (lf 891816086218522684) (lf 1122313) (lf 1122313)) (lf 7315529805) (lf 141304358887615) (lf 8117233999950018412552)) (node (lf 1810581) (lf 1810525) (lf 3211591) (lf 6936714443421567451156)) (node (lf 7449485359) (lf 1108012517094375590) (lf 8264852997332330070040) (lf 8117414153830718210074)) (node (lf 8523341883) (lf 132507124990128) (lf 9150666047623862812768) (lf 8781713116566119088160))) (node (node (node (lf 401417) (lf 8707854098070271393852) (lf 401417) (lf 401417)) (lf 7583965257) (lf 9482770506747171569856) (lf 8707583853505326350344)) (node (lf 10625756967207516225560) (lf 9371954918371161194702) (lf 3227987) (lf 8191201126827155750932)) (node (lf 16174817457) (lf 893035) (lf 8855446045267516456984) (lf 1071941381092212762)) (node (lf 141300197630113) (lf 1728691) (lf 1062947928283119636) (lf 8117459195324550135844))) (node (node (node (lf 10268893331) (lf 8781641079862801956934) (lf 10268893331) (lf 10268893331)) (lf 48934106488855) (lf 3195157) (lf 7305757404690416893960)) (node (lf 12148088997) (lf 70925010313305) (lf 3195245) (lf 8707854076080038838292)) (node (lf 1466535) (lf 16980484325) (lf 8486313017503677579310) (lf 8191093047033168429088)) (node (lf 98531217821735768159698950) (lf 2039929) (lf 806241101328810020) (lf 7305757426680649449520)))) (node (node (node (node (lf 1335431) (lf 990888681219489840) (lf 1335431) (lf 1335431)) (lf 647235) (lf 141304224719085) (lf 12013207632)) (node (node (lf 1270064574955216914) (lf 1153043558988234840) (lf 1270064574955216914) (lf 1270064574955216914)) (lf 1794139) (lf 3244331) (lf 6493947549655459119124)) (node (lf 163834346553390) (lf 15369789605) (lf 711652308504789016) (lf 8781388854094412939290)) (node (lf 1126004373065261234) (lf 7584210993) (lf 9150593972437638709312) (lf 8117459193125526880288))) (node (node (node (lf 110512261243017) (lf 103359999246396) (lf 110512261243017) (lf 110512261243017)) (lf 6376005711) (lf 2105473) (lf 6936669400828223897608)) (node (lf 2214846491) (lf 12839492374438441861196) (lf 3342663) (lf 7305703368091958116372)) (node (lf 131404458762415) (lf 6913040425) (lf 7896044216647034552344) (lf 891797393983979546)) (node (lf 12819325087) (lf 2023669) (lf 8855473108646722584676) (lf 792723700276658212))) (node (node (node (lf 663601) (lf 9445795918614033694780) (lf 663601) (lf 663601)) (lf 14430150867) (lf 3162371) (lf 7305649318299359805448)) (node (lf 15101075617) (lf 9371954918370892693662) (lf 3178845) (lf 8117459186528457113620)) (node (lf 1532083) (lf 16846282987) (lf 6862999530218191224862) (lf 8781641055673546145818)) (node (lf 9445602263833815416992) (lf 16712114389) (lf 1112485875318915098) (lf 999889283538616356))) (node (node (node (lf 14429708439) (lf 122052099637328) (lf 14429708439) (lf 14429708439)) (lf 1108007568553951382) (lf 3326229) (lf 8707709954294892953608)) (node (lf 11745435815) (lf 70925010280481) (lf 3342701) (lf 8781650059574266019860)) (node (lf 2023615) (lf 110621361578709332567834702) (lf 9298239972726016966702) (lf 7305703374689027883040)) (node (lf 963883583378350214) (lf 1153058410315284664) (lf 846775148047990832) (lf 8191201142220318539824)))) (node (node (node (node (lf 2483200005) (lf 1153018270220746800) (lf 2483200005) (lf 2483200005)) (lf 876611) (lf 9445872513900345000124) (lf 999920069864292403)) (node (lf 1319067) (lf 14967087323) (lf 3424567) (lf 8781343814799604269076)) (node (lf 1941681) (lf 1892455) (lf 1135002771931029550) (lf 792718202718519322)) (node (lf 68723839311931) (lf 7584194609) (lf 8265105231896812109908) (lf 999887084515360800))) (node (node (node (lf 900812294652502150) (lf 1071960072789819452) (lf 900812294652502150) (lf 900812294652502150)) (lf 7449731143) (lf 70926889590849) (lf 8191047997842755108872)) (node (lf 122606352326811) (lf 15101305045) (lf 3260747) (lf 8191147083631627206676)) (node (lf 1450033) (lf 8121098341) (lf 8265096191712208519192) (lf 990876586591518746)) (node (lf 35738221944865) (lf 2007219) (lf 9298276037806919712880) (lf 846766895268331556))) (node (node (node (lf 1812111379) (lf 1062958370958999622) (lf 1812111379) (lf 1812111379)) (lf 51133264076821) (lf 3293443) (lf 6936768480020026228744)) (node (lf 1351717) (lf 53332690051153) (lf 3293533) (lf 990873288056635412)) (node (lf 6936804533563976614036) (lf 68727060930667) (lf 8855401018067335692328) (lf 8781713113267584204826)) (node (lf 15369674953) (lf 16443547861) (lf 806234503990509600) (lf 990882084149723172))) (node (node (node (lf 48930482233365) (lf 999920069864292432) (lf 48930482233365) (lf 48930482233365)) (lf 66526426882133) (lf 3277083) (lf 74772696924168)) (node (lf 15503515811) (lf 1153045214564941984) (lf 3309935) (lf 6493974574551758274586)) (node (lf 9076653869361316282518) (lf 9372026984762366017742) (lf 8855301945472603127860) (lf 8191147090228696973344)) (node (lf 1646665) (lf 17114833147) (lf 96765009854512) (lf 891809488611885104))))) (node (node (node (node (node (lf 155655) (lf 8781541988576371720240) (lf 155655) (lf 155655)) (lf 5973286921) (lf 2072701) (lf 103359462211635)) (node (node (lf 101715631349897) (lf 1071978764487606352) (lf 101715631349897) (lf 101715631349897)) (lf 53332287332425) (lf 3195173) (lf 1152996279988125704)) (node (lf 2751766537) (lf 15772459235) (lf 3252619) (lf 8707583863400931000346)) (node (lf 12416524441) (lf 9372022478413690945710) (lf 8855401027962940342330) (lf 846764696245076000))) (node (node (node (lf 11208302727) (lf 8707863098672456384560) (lf 11208302727) (lf 11208302727)) (lf 1925339) (lf 70927023726687) (lf 6493920521460625080328)) (node (lf 1548449) (lf 14967070875) (lf 3350935) (lf 720657310145576980)) (node (lf 1433647) (lf 131407143297191) (lf 7084261376612771282968) (lf 9445525683944693301274)) (node (lf 1423205656265465908) (lf 7583965233) (lf 9150593984532266614870) (lf 1062937480238137376))) (node (node (node (lf 3154370567) (lf 1071960072789884988) (lf 3154370567) (lf 3154370567)) (lf 14966972615) (lf 141304224751809) (lf 6936696422425988169736)) (node (lf 1318945) (lf 105784551419033653416149022) (lf 3244369) (lf 846758099175309332)) (node (lf 16174686383) (lf 1925227) (lf 9150548914451132366872) (lf 990876586591584282)) (node (lf 141300197744801) (lf 2056371) (lf 1112485874916261908) (lf 8781496945983028166692))) (node (node (node (lf 10182981059645083369476) (lf 1062958370959065158) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 1761367) (lf 3211535) (lf 8191147077034557440008)) (node (lf 11342749859) (lf 53332690018337) (lf 3342687) (lf 990873288056700948)) (node (lf 1515687) (lf 13429788193594314358860) (lf 8855473075661373751336) (lf 738678305187987488)) (node (lf 98531217821735768226848834) (lf 2089207) (lf 98417028759584) (lf 9445723847825856102436)))) (node (node (node (node (lf 548883) (lf 1062946276331094064) (lf 548883) (lf 548883)) (lf 630851) (lf 68727329366109) (lf 1062952878165819452)) (node (node (lf 828750302635262088) (lf 999920069864292440) (lf 828750302635262088) (lf 828750302635262088)) (lf 66526963769369) (lf 3326245) (lf 8707863076682223829000)) (node (lf 828759099802173604) (lf 1876069) (lf 3416479) (lf 738675006653104154)) (node (lf 4228341787) (lf 62129856946225) (lf 9298276008120105762874) (lf 8707709967489032486944))) (node (node (node (lf 2751668233) (lf 8117459208518689669180) (lf 2751668233) (lf 2751668233)) (lf 7315628109) (lf 140203773386943) (lf 8707529810309797806088)) (node (lf 1810621) (lf 68725718605909) (lf 3227975) (lf 738671708118220820)) (node (lf 909359) (lf 1108016365720617126) (lf 9150296712871999160344) (lf 8191201130125690634266)) (node (lf 12953575599) (lf 140753663541424) (lf 9298240000213807661152) (lf 9445795903220870905888))) (node (node (node (lf 663561) (lf 8781641074365243818044) (lf 663561) (lf 663561)) (lf 7584096337) (lf 9482770506746634698944) (lf 8781370829800298774536)) (node (lf 10805829785) (lf 8265145767599913156766) (lf 3211609) (lf 8707709960891962720276)) (node (lf 1080969475564880040) (lf 909419) (lf 9150593950447406153752) (lf 1153006175592841242)) (node (lf 7121298999747529801888) (lf 9224480056518695862450) (lf 1112518860265586708) (lf 8707755005684329529380))) (node (node (node (lf 10268893319) (lf 8781650087062056714310) (lf 10268893319) (lf 10268893319)) (lf 122609976631495) (lf 3227925) (lf 846751502105542664)) (node (lf 15369314469) (lf 53332555800609) (lf 3244397) (lf 8781641052375011262484)) (node (lf 1466519) (lf 1135039063399416036) (lf 8486340039101441851438) (lf 8707601881097975398432)) (node (lf 127008023060679) (lf 8658034777) (lf 98417297195044) (lf 846773492338098224)))) (node (node (node (node (lf 10872832134) (lf 999895880608448560) (lf 10872832134) (lf 10872832134)) (lf 745551) (lf 141304224719069) (lf 120958292295760)) (node (node (lf 1270064576834289691) (lf 8781650099156684619868) (lf 1270064576834289691) (lf 1270064576834289691)) (lf 6376104027) (lf 3260715) (lf 693635711844433940)) (node (lf 163834346553378) (lf 16443613413) (lf 1008893184392585246) (lf 6936768489915630878746)) (node (lf 9224227824150620029082) (lf 70926084202577) (lf 9298167925027583557696) (lf 8707755003485306273824))) (node (node (node (lf 92369178402950) (lf 990895278289190972) (lf 92369178402950) (lf 92369178402950)) (lf 7449747535) (lf 70927023841401) (lf 7305604282303086018568)) (node (lf 52229017165851) (lf 12839492372788973043788) (lf 3162443) (lf 792714903646765076)) (node (lf 104465417232550) (lf 8121098343) (lf 9150422813661565763608) (lf 8707755000186771390490)) (node (lf 17114325179) (lf 2056437) (lf 9150621013826612281444) (lf 8117360116132747804708))) (node (node (node (lf 5436088329) (lf 108857557385286) (lf 5436088329) (lf 5436088329)) (lf 14698586323) (lf 3195139) (lf 738665111048454152)) (node (lf 1335331) (lf 9371950412022486253726) (lf 3195229) (lf 8707754996888236507156)) (node (lf 1466531) (lf 1126030764565946594) (lf 8264952079822667284510) (lf 9445723842328297963546)) (node (lf 581699) (lf 16712114357) (lf 98416626106394) (lf 1062939679261327396))) (node (node (node (lf 14429642887) (lf 129749620555856) (lf 14429642887) (lf 14429642887)) (lf 1108003719927611542) (lf 3162395) (lf 8781496930589865377800)) (node (lf 11342766215) (lf 141302345490653) (lf 3211631) (lf 8781713109969049321492)) (node (lf 1368215) (lf 110620845065368920025317422) (lf 8855274923874838855732) (lf 792721500716531744)) (node (lf 1035941177416278150) (lf 136905708437688) (lf 891811144321777712) (lf 8707709976285125509168)))) (node (node (node (node (lf 1105927) (lf 8191345257408394657840) (lf 1105927) (lf 1105927)) (lf 876635) (lf 9445872513899808129212) (lf 999920071542030428)) (node (lf 1269909) (lf 14832853203) (lf 3522871) (lf 6493974571253223391252)) (node (lf 1548453) (lf 6913024071) (lf 1135012667535679552) (lf 8117360110635189665818)) (node (lf 68723570860085) (lf 70926084186193) (lf 9150548947436481200212) (lf 1062937480238071840))) (node (node (node (lf 109962438312073) (lf 1153024867290447932) (lf 109962438312073) (lf 109962438312073)) (lf 647239) (lf 70926889525345) (lf 8707556831907562078216)) (node (lf 855771900802187414) (lf 16980353237) (lf 3293515) (lf 8707655917696434176020)) (node (lf 3288719401) (lf 7584129065) (lf 9150539907251877609496) (lf 999883785980477466)) (node (lf 70922862567473) (lf 2023651) (lf 806241099449761800) (lf 846766895805202468))) (node (node (node (lf 7748434236364146507923) (lf 1071965570347958342) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 14832804051) (lf 3318163) (lf 7305703361494888349704)) (node (lf 10773132748219717271556) (lf 70925010329693) (lf 3342685) (lf 999880487445594132)) (node (lf 9002857884217955877012) (lf 13429788193594314408036) (lf 8855446054063609479208) (lf 9445795899922336022554)) (node (lf 1736904) (lf 16443547829) (lf 1112479278651703328) (lf 1062939679261392932))) (node (node (node (lf 48929945329673) (lf 1062970465587003472) (lf 48929945329673) (lf 48929945329673)) (lf 48934106603545) (lf 3293467) (lf 990866690986868744)) (node (lf 15503581351) (lf 140752589668512) (lf 3342703) (lf 6936696432321592819738)) (node (lf 12416622761) (lf 9372026984762366017710) (lf 8855401024664405458996) (lf 8707655924293503942688)) (node (lf 48933703852103) (lf 16980599019) (lf 135801497845808) (lf 891809489148756016))))))
set_option maxRecDepth 524288 in
private def p15291 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x63e41d883d11f2063c3f7809d0e520294363812d027206441d6851a8323017414c812d045e0d24303860b096e06d422d84b909ee120424d84eb09aa0ddc1bc8505114e227c1b183610a1a10940c881ad10720c0c204840f061e088c1f181e304ce144412d82530999063e47c883b013a029439486c7053208bc1a481190f7a007409780d9031e044c005849b0369063e02e822f0692181c30581190f7a04bc06c8113092a125c451849308b211f427584f703b6076428288a706c60de40c781910812103c1f184a70a2523e6054883691ef089c1be48f5871620ea214c24b049210a2479c12f022510a641c882b052e10a246ec02911b923c620488e705f220fa477c299012d23b626a834d08b523ae10f82b491d30a9c14748e7880e102441f81cd07562396215844e915f0b6c41a450d85b21432287c02911c9141e23b82990a0e0252286c2b10a17097441a450988ee0a6404c8507801e116a282c2990a07017404c4501864207aa27dc1eb06ee13ce27284b289a709240fa44d1869a12ee09481148853075c22d43f387ca0fca01ac25500690a3e12588ae85030a3c14043e387c610a20f6c1d703d9079e0eb81e683d7075c0f541e983ae07a2120c241046613ca169c24b05a5129e28484ba82c314240b04461894e118224dc4a70935123e253848e8903129c2404475894e11d2234c4a708d112de28684b688af143422b44878a1a121a266c50f0a0112fe27d84d284a7141c12944598a0e116225ec50709a112be28384ae88b7142c22d44558a1611521d9c505076512ee28183b284a713341294221897a088225cc4bb044112de25c8220893b12fc110445b896e08820b0c49d02c1004e22d801288af115c009446188c2004a22ec45d0025116622c801288ab115400944c184b21302238c3e908e122961f288a48a7b0f9429e443187ce10c20ccc155033110ce1f3843280bf056402f432d87d20cb2194c3e9065122761f4889c86570fa4195432f87d20cba06dc15701b509ce1f5827284eb0fac13a427987d609e2271c4fb09c5097e014820903c200e401d81df04c2097c18d8305006a07e2085c02902162396104803a91c70984470c31903c5237e124822891ab0a8446a48dd841200e227ec26b044207a425c850d0959139627284fc804f082c0f04025804a009c0be42cf84960b3a46dc201040620d21ecc3d90835236620982b48d8b085c36248d787b2108246ac29f079d0906120823b047a221a469c2a5117912a624c847e893f0584254849e917b113c45e845088f3143423c48d184ba210a0cbc155032d233e2098362916b086410b820d082622d20cac1550329124611f849084ef0fac13b48cd84aa0f3a45ac8b506c5140628083b2919706343a248c9831a1cf2463c30f06c1231615888c389ae1312276c4ed0a1a1312248c491047220aa460c46308db143423648b391660b0245cc26104be22ea459c2610c27097c460454787d6151a237c50708dd124624884070472217445c840b1166218414e82f705820bdc14e86130462091442f82d30856151c16648c1917608a21fec3eb07f922ee1aa8353079d22e642e841310b122ce121885a8d8b22cc0c6849708fa025a120c4f310be090442d44f3846e08d443744918432085c1068491106201443c280a50d8a02a441788b9056e137427284f306c5124611c88bb0432083442e8363008a13ac28584911166027439a48af85f222ba45fc42b070522f61e884209177014411c87929173097441648b3843222ca45bc8a309d502160428038894b13ec252448389f6120a26bc50d09ad22d627884db056922ce0c6811485a70a7421582f705a522c61f583e705ad11f627d847c915f10ac16948ad805208240fb48ab85a2137244cc15902ae005a2b4c56911560b8c1758898915715a444182db111115a617282f305da21f216ac56902fa07dc0fc80f3048e005c12c827484c7098c0ef42d189ca13ca111c2d504460b42260c07304e9064e0aa819287ef0f941fb41b5898208820c9c1b503250fe628684ec8317062c1f283f8915305a40b280be87e70f541f948a7853602ec04a455381aa074a2a7c05d0129152e25584ea8a8f01d41fec25504ed03d607a813702ca043a0dcc1b9026d05260d780f5029204da1fac3e507e9057e1f383fd0861030e0a9815e818303040b980c28a8b0f941eb818107e911c6182832c82770d341b14139827205c409d442389f611c20aec15302b9107e21183b7083d14fe1f5807104aa09d21e9c3e507a614f229dc3d908420f0e1e1831a89d305540c9430d87b610820eac3e50a7503f61f480fd061a0caa047c3b7078a0992044c08f02d202220e9c1d502ca074a22fc45f09d106261f2818907f114f60c483f685130a2429f854704f6153a29dc18b07ed0a26140854504fa14f2140c281051214ea2a1c5530a9609f42a148a587a60fca451c50b0921136e27d84da8933117c24c448d89ca1232249c50d092516ee2dd849291430a9c114489f869e04ac0894187830e043a255c50b09551196285846488ef142c23b489b88f216ee28684668913141c244456b84960e122b4c3e901f205f20cbc1b70806065a046c0e9002d00d60c3807104ee226c0468247005200d40fb4331866216ec19f856886630cc419a856a913b03e4195489b80e209d2073c0e7002d) (q (ReplayFast.packedGroup 6 0x1446244847a8a1b01cc00b4049804608fc024428d846a0b8c1284289844e0ea41b7428587d20f9c1be428185120a04142828304fe1682142c59f0516169a140c28d05020a142ce450b804607aa27cc26b0863008c0f440e78532153a022c25d01cd010e02280430d8910061a6811687eb10cc2188165076e0fd21ffc3ff080208a2228c12b02290f46228844f07a214f227bc29d09eb092c11444e385ba094225cc42b0ad50e5e178839704a112de17b8100891f099c080c24b0201120e0f4827b0506018a23ac04f000910a622d84c2835b017414c81ac87db123c27a40e181b2038216bc4af098d0a1e14c84b683770c24182801703f207dc12384c08323091c29f418f848e07da089c18f0131020e04182c681f70a94151825e81af0d341b082d10939004e1a684b6800b00143c384f70026027c00980050f0e1ca405a8475023a02b408c883b106e1ef414c822f069a036407d80d7105503ee10488dd00d6077a06bc31103ae008c11f88db08b606d425b84eb090a12042568361012a07ac19c800101c103361a68112806b01741ef401388ea00143c3860d002600a410481e103be0f7402888dd00761fbc08c811d06360c1401a40138d8e004c41b850b000a1e1c41581d7004608fc02887ef0162046408e87bd10760d3406c822f09c603340f081df07ba12e40028787028e035c1438838819b08bc00e850b000a1e1c0fe883500fa0bbc0c88429090612fc26d829105260ac415c80fb04ce0fbc41c883f08560eac1f68295080e0b5c22580b303760332214c31109e2122c25884f88323089421480d70321138e0098837000a1e1c02887ef023a20ec11781190f7a0d344158023107a021c24a88a3095e13ac27181e1061e14061c5836089c707f40db44b986a20c1c22bc11906350a1e11084db01f5097e1898317079d004e00287870c1a097c271882b0d8e20d400984b90fdd09ee143827b03d1004e002878700fa047441d834d02321ef406c801d00ba075c0028787004608fc05a801308ae1174211847d095a0b442468063012a096c10881df03c607f418784f983d6038419c836088eb11d4337425f809619bc12f84f780a21fba12fc119023a097a271c0a30e511336135859a897300140288786894f12bc23d4475800a012c3c3446788fa004a131c20904c5113603a8278880711d426f40fb85c203ea1efc0b70536025216ac34f022506de11e8500832b06dc201819481e3005407842cd86a2051a154c35111bd08c6237847a83cf09ac11e832103cd08561ef80c283e312bc26c41d984d607a2043c34f01b223ca041c4b709c100e615483ce800b0014304860d03b2048408e81f1105600a410480390076021c04182d502e2043a106c49908e507c60eb800502421ef406c811d0fde0294363801d013a1ca402e80a9106e0a64304860d047e008c094846108aa116425a84df08d611ec24a88a7113e044c41c883d04260d1c12581f103c2077c1148313062e095c15283ce83e307f40f4850b00c60ac4141883480130ddc27b84f9092612bc44f800903d507663378005023a07620f7c3050655063e23e8220828b0a6404c40fb852e0ac2073c297031d00d601a81f8819f0b1c005c4e30961001604e8729014a1b1c02e8005042e039c05980cf001611ec10a823f1056237433780190042116406c87bd02320762073c005048620e4122883d014a1b1c05488370432085c106883b01f6002c23f847705a21354073850d0f7a0494473831106c903ee021800481cf20ec0028243107208fc4158245107a08c408c87ef073a029404e80a9106e0864106814506c20d8c41f830f080e0a3c21582f903c6078411382a30446099413881ef03e20f541f0805f070e039c22680f1035e03ec09b410188560b32023c2d108b9002e04e80a50e52153c363400590760d3447c822f008e02cc05286c7013a0344394829900ba141c04a84eb090a11f41108011000a002c222812702521fbc08c87bd06220d8407083890202053a222c0490b76044a212c0d90225063e16d82b0828f092c45040d7852a0a5c114824b1071011e0c781470cde011c06b801f004620ac124820903ee078401d8039064e03bc0c3440f83be0de61ee831a83db00740728067061e096c0f141db8052005a06bc0470fde051c33788f9013a1ca414c80a5107608bc1a6812903b6119c2568049017620e406b801103ae044c41588a304120e7427588c703c1035e41d834d11f21ca414c86c7045e063c0da845b093613ac26a81130a1a035c0a2883f0856088c0f68303844e0a3a0f6c267049608a415181ed105600a4138825380be005a0f6c1e903da07f418e81e106fa0c3c1c48360828b08bc20483a106c5011e0a3866f013a1ca405286c700ba23e414c883b045e063c08c87bd003a0d3406c8145035a06d4240849b012a011c089414582321ef406c81d7028a20ac12482090052077c01c853f03e9051e0ec80a50d8e0064010809d0e52017447c8299107608bc0c781190f7a0d340d680d9028a20e405d850709aa14344578516828b20ec1a6822f055a23c4129883f083e146402081130a3a125c0a2814709b6147c29084450569094e1d5828f039a0be421588d283b7124c1a68129096e004408941d9809a1fba0d6c34d01b211840da418f907a23d40c7419189aa0ac2012c025006d) (ReplayFast.packedGroup 6 0x138a2f3c5c30bcd186e00f861a8a33006428c4621800a188402786748807097430684031135188602a87f70c42183c418462180aa1fdc08c87c501b2014c3c780a50d9e007404e873100ba02a4426829903ae008c22a84d5108a183611582eb0c19183e08c85dc8c17140433783dd04c9181605d829b05c6033a2f9c31d04ce10ac080824b11ed141e28385eb02321fd2283c0050f8617cc429822d0472014c3c680a5013a02a4366872f10960a6428388d1000a0ac417588428a0f0d3426e84d50932141c02080cc8be704743fa85eb80aa00121e4c3c90635070e0e1860889e704bc1bb43b987920ee413243778a3e13cc1c58321069208f41bb45e585320b6c2f0c0bb019d17763378209005206ec1bc400b83b2002c30542d785ae13e22edc90d09a90c1e0f081df07ba0c1c18d438184960e1c1c0842b0761151e123802903ee0c1401d438f869208bc1c788ce89370be4472448183be119e45c84f686f319bc1bc850085d306341ea84a103450b7e4758364819f090c13580cf06cd096612c889305ba21ea12cc2df05d221ca0bec569112a21d4178888e80e70a74080854705a5017e12c807300bd0266240849b013105b602e80d90bb9007e2e1816d02d6058c0b7846700aa181405480a71132027408c80a50c42183c00f85db0be605640be45dd88b211ec0bf4467823a119a2e2c47711ea0f52233c5c31132048404e80a7014a02a400f80550bda174c2fa85c50c02056606c818d003a017400884670a09026e153815502b2026a2e8c24b117d15de1a884f6834309940f1409b817a026a0cec1a1033a15da2e1c0550bc2014c08e81190bd61774188811b0bca243c06c84eb09de228c2448401031a174404f85cd0b85245e10f82b6922b122406f40e381c60d92489c0d90b9b00742e64911823602c2487c22d023217741a681db86220e6c1b0415782ae05640ed45e180a61782486c47702fd085e23b822f042e1422485c0450cf9009e187802692130bac1284907823a1932071c3ed01c51b1e06c86c6920b096c0ef402f805e037a10dc22b04351b1e02e818d08b2125436340cb82b601740c686c7092a125c237847d094a032c47e454b831a1b1a0dbc1b70a960d820d6c22f0359240e20982b8858f0fb41b0420d91fa08342004035858e00d2078c34d06220e6c0788250920308b4115886a91ff0c443e644e7853208bc11042c7858e106e24084e683cf08041c9841b0406079a27fc34f09fe0b5241dc33f01bd106e257883a878b0f1420d48fd803a056c03048fb80e209e2363c0d90d8d173e14d818d093f03641a7849f0a0517360ad80e282fb173c2e6817c91f30b2413a40978126025c006821f022d23d602088ee891f0b64247421982ee059c0454217831a085c10c80998132003408b48f3847e08e43e54521863a14820d9c1b3070523c608380e091d30634200800d0125069e20581c1034d0d5e1ab822891cf00a40fc48db87ce0892469c2f3073e0942460c349071a0d8a45dc349071a0d8201cc039013522be0598048915704d4216822491430b9c3de489f831a0f5244ec4d5056d226e03f806290ab22ac1af485189da0942424c8010642208a41fc41306bd20f6206818d0b15138e11a84e29077131c146483989da0d7a1efc1bf0f45020623c83de80f7020403d86da886706cc2194521824e089220bc4170a4120de14a848e880b10140cc42ab831a0aaa41ac41306920d8a415c29b04411fee14b860a8fdf08cc11a88028f9305a4087410d815e0492084c10d021205f23dec26b058d1e4614c82208f0f0d34070851787da0d921d9c5a109aa145a163c0b705360b1a0a8c1510765020e14b82e101051cce14c82970c791ca611b82330cf51a9e17586a683f70fa40fd42d581b20b521dfc62b0c7200d4340439785320a5c39f42ab853602dc04b4039855600e2072c01d01c906ee1df81ba843708dc1cb417f853205fa008c011043513e611f84f88a1708fc28546d1817a23a2260c3eb09811b1e1a781168d8b0a5c1634305860a2272337c20903c1182e173826b04760b1a304c609109202a4428800505d608ac305873305320294368825d0562137426a849908ee039c02a80410ff6047408c8855019a1f22306c25d0561182e04e86098f22181e02980048b4f122424a45a183ae0a5c11d845a8a0308240ef43fb84aa09ca1c2c201036d0dfe1a48500844b0e14112837e822706341a7811283b308ec0ec43e380e2022a023c34d01b2011c1b043d787f60f8a0d6c01d03590f564518477022a044410f800d013106061eb818083a306c40e8418183020fda0eac3d503a9167e0b982748b3b02ec453889b0091114614c818d02fe12a4228456b8352074a29ec0d9113d148645d84f6834b06fc0d24451869e114228fc023036d14260c6834f0a11032e04980cb0345147646182b4885310a41284015802a03f40fb44ff86ee126c27f451b860a0ca228cc0311182018210ec299016a025a0d2c40d0349086e10d800f043a05fc0c6849f88fe06ae24c811682ff063404c415d82fe05720a8c1510356127a110c34d031a088424e847d0932026400684008a2f0b8414b8431845e2362078c4ed06c1033606c80cc806f03c401b4367847e10c20c7c05d114d01be13b818f04e901b6037806d002d0d7e1af821306cd0396081815b01c9))) (q (ReplayFast.packedGroup 6 0x104c1168363116a2142238c09f03ed03e607c8470881f103c0f044ff809e19c216fc3dd11990b3e11782de80d3104c167406590b20b6c42d400180d2000403244fd83ae0a5c27e44fb80a61932266c18d0e35126e3fe8321102111d60298644887b01540268682819f0a5c05c80ce836f08bc0db416f875605ba0aac1d702a903f601480fc885f08ec4504403817a1fc2015c24900550fde11680f0842f228c10b43e7823a183a1c3c22f12050b5e11788ce836702ec0fb41af835e06ca152c479092623a20bcc3e902ea05e41f38137070d050600680de827f063406c813f0286050406f83d509090a0e1528282851b0b5c14643c587760f121e6c2990c190df61d186c2865f03fc238837c865b03ec0f0430b865a0cbc185842f04960e0a1e5c22f03be078412d830f10aa0ada0e8c8a903a10f1e11e84fa86db1dec3bc82eb0eed073e03a88f883070db446b415d857e0c32076c0ed02b9052e0c1814b039d03fe1be80ff07050cce3b0877f0d3e15940fb42cf8532215415a42c58b5a16bc21e8592855f22941f981e28527080c27c41f387d60fa40f9416984b60a4a0b2c8d50c2503160b48165018903ee07d84f480e70a7417b8073058106b61a6836081bb06b43298005058a06b432980bd000a03743e080a5013a1ab4201870a835b0b3c00280dd0f8202f4175822b023a188411c860f069a1eec0eb81ad04a210a426284c3098e0a641fc84ab097a1c2c1b083630a16027404f83c3055e0ccc356832780fa0a4a167c0bd040a0012162c0570ec508a602e83f681bb001405480530ec502f6002811d0c4202f442381190f7e03740f0830f010e22dc36640dd823202f44238005009e19c408e862103fa1774279882c817b02f408c87be817b02f4002804f0ce20474310831101ba06b411682390bba0c1c416834d03ae08041b080f109d612ac22d8367052a0b14114824b0a0d02f6002804f0ce20474310831101ba06b4116823903fa1774416834d01e2075c05e836105b213ac255845b06ce0a541628267059e141a0d6c3a707360dcc08e8620817b0014116823303ae0e6c10080530f1202a442080bd0a0e0b7414b834d085102f600280530f1202f439580230466075c02a83730152046405288410f7e06b43644255840613320fbc2550e0100ae015832703ed0ef611588c504a10c6e190812b09fd095623a82550d26046437d8701023a1c1c11683110736046c37f82c781b20d3416385cc84ab1c04381820502321bec11c811d015a1c1c382822d05d603c2045c06d011506de1a688ce836b0af415d82bf116506861a4838b040606da03bc0770a1901be12a806e82df073424d4155869e08f40da4153885622f2071c09b06360f1c1de815502a6038c08e80a701520464052861b000a185c21085ef0b920274209815b0bae05ae0c6857881c70f2c30881d70232047411f85ef0c36036408d834d000a05ac051809f0c2e17240d0822f082600740ad830f01c505ae2f3816b02de05540a985d7017e02d4273818d0c2e1554056815b0b910f2e1e581570b82012c2f343cb87960ef408e83cc8137026c2b185be8137055c2fb809b0bf60d3400f409b8bf6007c1cd8239045a170c2d085ed0152047c300809b0be9168606e85fb0b86007c1ac873088af04bc19084fe879b115c1e6456780460e1218dc119003e0d642e183cb077a0c6c1e6409b8826026a1e6c0a9014a06861de83cd034115960eb823f0f1d158e02785fa8ac307fc128409b83ae0d8c27585a108b6180c14c809b0ba5151e3be85470ef50f061e082648a93013c332454785c20b743bb44a38f3a01543be447580aa1bf21f2c77b00aa1e6a19cc04d00aa19fa12cc5eb06e505f612c817c81fb239c0fa824901f90cde1f283e708910cc619b83310b720ce42db40f787de16ca079c0f701e5106e27182b103fa24121fbc01904ba226a1b9c37308ea19721b9c6070ee6029405487f106e61fb4014860b0412140401dc66f007609540fa88e704920c121b9c6070ee602a43f9809d0e2e0a6405286b303ae08fc1aa8507000a08ac17581ff0c1a135426d84ab08b61324285834704a20c741c483730ff2092c1be842b074618221aac23f01760b6c20d42e98a8e1cba155c0b905c20a5c10180ce85070d5411441a385060ac2003c2e7000d03ce0798016827f03640c682e9034604fc48a84a28103063415580d909521002005c0490b760442003c29b016e080c11d87bd00161384003808087870c443b143b7876e0f0a184c30901b506160c283f685bf135c1fc82de8a83006c47843d1869a03641b288b7022d0d0e310818d0e0d0cee2a8854104fa15220a7c3d1029d0ce619c8564866f0cdc19d85630666159a19dc341067616d219bc343066e0cf42b046c5817604a43c641258156049226fc09909bd1b0e36286c3014a1f1227ac35109e91e0e36286c30f8602943c14727813206d2362c7f510260274393805d0152209414c80a70c1220742ed860c883709ac20d41f183e2011220dc0e708361b12201c05d0532006420147f7921a11aa3fac8130f8b014c3c147c380a6204a3c7c02303591e3647784a902211cc605381248ad315a43108409108115a6205840d11210966161856904b11cbe014820911ba00ec29f830511cd1b3e104802900791b3611688ba8ceb08b446044e38456) (q (ReplayFast.packedGroup 6 0x12b40ec8798819f0bbc067442d834607940e2c053008d053e09a842d038a053a0d2c1a5113e12820d1c1210345121e243862a834704740d143e585c608ac14b825d008a0ef426e848d01b2056c00e83e4882b176c1e643df81860f8418b81e2879f03642aa40978082025a0d1c0a5014e02a404e81d706a20d6411f80230346026c1b9828907b608ac1ef8201082a175438480d90aaa0e8c3c183a9079e0804115872103e21c7220ac3df06b2075c04e80a9014a008c053837307b610a40c685c509aa0f343da43df86b2075c04e80a9014a008c053837307b608ac04d823f06a2171c34a818d0402171426183a30f060ea41ef83cf879e03ec20a43df84021af430286b887b71aec2f1801d08b90a263d986b708521c6a0d1c0a5014e02a404e8055000a17ac2e482890e1e040c00e815b025203640a080df095a121424588a30846136c2128213043e1cec101825d06ce068c000428980aa00142e485cb0bde17c41ef8129031a0f3c07d84f5113e078c25083db034a0a243ed45cb80aa16d400245c98b92172c357869701b204a40c686c5113e1b7c25083cf01f613d40d281e30dca0f6c14445eb8fa6202c36e85b50e79120e115840d0a3a0e8e17883a304a1088e09388af04450ac624182b0890f195c00e848688530074214416d803a05b22f1c71f085211722efc5df009a014432445df8cc2012c3bb45d38f6601443b345cd80a204fe09f81f68b871adc02886a4890f056c330813f0c7106ae00e805d031a03640d541b3817206ca1fec7f700cd0f7e38787d50fa208c610185e483e307c427c41b988e21a920a0c46d090e05020b4c16903c505ce0dc8137044605cc1fe40e78462039a0dec005037a0f7c3bb441d83c60dbc1ed83ff08390f3e27a8283054603ec1e785a38772078a2bcc2f902a50d1614c88d8864f09741934105820a0fc41a242d787f2135c209891705ad105620a836e86070c0c2e845118cb618fc02e89130a2205fa2aac15b003a131426184870bd5151e08e86f68a430d340ed45178422140a25cc3210125118608e81190fc5117641081210f6d06ae01181aa82a70a0c0a9442980ba063406c81ab8852117410f81aa88b30a0c0e683ab02a507b61cd83931051050600e815b0282056c0f6442980ba03640c6845908f6140a1f9c11d0eb10f1e16e88168507092c141417b875612e20bac17b02ea02fc45843c388f2124c04b41bd837a1e0c0e08372867f0074363433588260b3a199c0dd06e5003600685cc8387056c12e807d000106f60de81c2865f049c2e840938046024a166c34d06660332095c42b05f503c62db84ed036d024e097834f078d0026095834f0011011e0498239008e04743cb822d0232046c3b28785069a03c435183110bc2076a078c0ad013e1e542dc81f6808f024c0eb80230232046c19780f1015a028c0fb834d059a0364023818d08020cce45184eb03b708b40ed4047845a1a841e1805d003a0e6c02342cd869a08b42e187630bbe174c0c6839b040213cc3b8824b036a078c187836109d611dc45183d5008223a2078c11b023208e4199833f059a0cd41008413045a0db411682390d4e03c219ac22d0472080419a80f0859b0d343b1839b04020b34286433f845a046c08c878b0ed61aa41a6839b062217841b04333845a046c08c81d7013e07dc1998299073608041a6822108520cd617580bc866708b43c5876b069a063406c8117114613ac0ed432f8126046408e811b0046075c310876f01b20cbc05680a30d5607dc3d3805d02b600740ff846108ba12d42468334865f024c08e8119023608e43d4832f0d56080419f83330ede1aac00e862102b603643d3825d0c1a0ef426e848d07cb20ec489433f8ede0d0c3d68201003a18840ad87a901b208e410f82970f561e9c175825d07ca0eac21583f3090a130c48980df067e16da1f9c8a309561094290850a87cb1e9c3d486210f5e107c180840d07de168c1f985b2868708e41c98456865f024c08e87a90aaa046c31081d70472027c0fb83430f4e17b414c80990b8a07fc17587ad09861354128824b056a0ac41c4840d04b61ebc0f1842b065e0d1c393436d8622093a199c2eb0f4d0b361758768849f0d3428b4155810e22dc33a40938bee0554057825900aa1de40ff80a303ee18143be80ad0d3e01742f1802303ae170c0c6824f045a0d341cd84f30f02092c0da81e3061e0d84275847707aa0104049424f815a1a7c3bf85790aee0074363878082ab01541f281550246047c05580a10665055612c83e500aa093c1a6839b04020552127c25907ca08ac02a877f0af20364100836d013e1a7c00e815b0bf6151c12783930f020b3425182970562137426a848d0bd5151e10083e500aa08cc22b8781059a128c2a38297077917ee34f825d0ef10db602a82010456178c11985c303ee0a6404c818d0f0217143bc836d06a2130c26a85e504a20ad43be8389080e03ec1b745f780aa1dd22fac0550c8917b63d385c10f5517ae25583359226037c19a850a8bc30fb448945d38ed21db42e0c1ff0c0916fe14d85e08b770a5c16e82b48b7300443c845b7845624222dac01d02b604fa28bc517122516b626c85a188de00020aac36d0a1902661a78299031a02640aa45798efe04843b04419883201ca2b1c3e911b512de14e84b68aab08ac11687a88a1b) (ReplayFast.packedGroup 6 0x6a416e822d056a136c264839b09c506a60fe824d0795068e0548548808b068c330880901520294405809d0d6e08bc022871b09b211bc11441a38152202c053809d00720dcc38d87fd03ae08ec27340c98b4a23ec226854d019215620cac3e903f1063e10282010ffd061643586d70e6e001c433414386221f7207dc3b5078103b617182dd10c503ae0f081e304b607f41de40e783ae20aa042c19b0b11019602a806480ef138c461808480cb019403b80510f3d0396014803a80ef019402f80770072217405286e1013a1d0402e80a7000a02a443f88770526129c0bf4077887a01961ce818f015201dc0c7811f00ca017c026867f01ca13c426d80e7014a18aa073c22f1215039600281b70cfd0236073822880ef1cc40c740698fa6056c36e4065873a01942ee866f041200a4280806909a603ea034c029098214fc04686ce80cb063c02f80a5013a02a405380050922019403480d700ee078c04781a30332035413585a90b0e104c46440d590e605c439d4077861e0c6407780d500ed035e42c81710e690356101826b0b3615740ee81430b2203540698185050101de4398857045e035a034c3fb04f2078c075807680cb00140d481b903c6023c18680ed032a0394135885900ca1cd4188806881cb0c4407241b9800a0c3c29d80e501da09ac42c806500d21cd2076c0050b52104c3e986dd0206056c2ae80ed0afd039643987d10db620fc1f680e4835f077c1dc840e83530fec13981a503c5035e11d81d701ae21ca0d2c3bb0791063e0c785de81af0a5c06b418f873a063c01cc5010cde143c01c80fa831f017c0d281fd00a203a43cc84f9095a11e40c7879b045e07c42f281b8831f028c05681f7031e1a920d2c1df07f6014407482550f3100e60778038833b01f403d867c832b1f2c13587d080bf017c0d28195009e199a0cac82707360654052809d0152029c35e8721103e141c14c8413079607f410487ef033a205a0d2c05500bd0676175825d07790656029877c801b003447e416382c609ec15b405f80be203402880a90f39017e02f8195110a203443e8507071e13ac10b873f00a202743ce4195910a21f4117880d023e1f54188837f09d6228c29e405f80be20344428195110a141c43e839d00a206743ce41a388420c344704195880e20341ce811f0faa0c441af84eb11461f54406834d0252109202fc8871112017c43e8195101a22141ce8507033b06dc27588a3013a1cfc0c684d0832b221443e8507082620341ce879d05f621d417785ae80bf017c05382fa80bf047c053880d0faa040c442839d0f3a22143ea831110fa21d417785ab0abe0f4c0d4805e82bf19bc07d850081f310d42d8843302be0fd407c4187872e0a6c39e405b80b60e441d2881082fb08ac1d1417985de0c9a0b9c1ff051905c611785b882c708bc1a2414187d60b7a09bc3ab115501a6117806882570e5418d410f80020e02084c171061503fe11688d281f7077417440e9808e1e4a000c121000100ae0d7802a819f092401480cf007a134c07480770211017e229812b0895007e00f85850afa067c2cc401780be005a07cc2c501f216cc221859681f3110421f843b0b2903d602a8782819f0fac0fd402b81fe04dc1c1401f833a160c0cd858c8003048c000802b019e001408e801f090e02942ef40cf82460004002811d0056007c2ef80a50042013414480110e35007e000802b023a02742ef4001803e00ac000811d009e015432f401f86a2033c08e824902f20d6400f82a9053e0a84124825f036a078a067c123019d03ce3c183ef1029033e027811d0056033c12c8059014a015433286330cc6001c31340cf809e0474015809d00b311d402c85f4818b1e0c17882f3102902c6029864a810b08ac2dd403f8532120a015c03f02ae00ac124820903e60cb2015c35111be047401485010412095c269802b00ad01e603e8290807f047401f800100f21ff4028879280f3071401fc0a900f2055c01f4079814e0294054809d000201e43e580050e6a2164369885702b6017400e825d07f901e605380a50152027408e800100aa20041b987190d6a001c3ff405b874e0df202bc53f04ea1f24367403f8cde1404104802909a60c4c12481f305be0214047403984122374287802b030d001e02e8414800304840d18001000e04742ef400783ca011c02c8057023a11d2000c1a303ae0004216811d0146048c05682590046174c2e1828902b600742e64001824610b408e80010346174c06c803f0346027c00280070506066401c83a906d60c0402d805110121c6c3c182ef1079016e3bb81f70f4604a40c681a48073092c04f800506a20a1401c805101361c6c07d80b5031a1074197800a80730d44125828503ca068c27a8295013e00142f3877703ee03ec09481e306de107444f825b080e174421584d501fe05cc16c82b2800f00e4028880d1012001c38d40398eee128c0fb818d0d8900061a881a3085a0474058814707be00142e185d302b600e4000803f8f36014440540398752074c0de82fd02fa15ea000c1a3085a04740f285d30b86008c1a880b1028e00140eb80cf03fa07840ef83170626096c187801d02b60364489848509161154211805b000201e401f80f501e6043c07c8563044a058c06281950071033e0a08051101a033c404414180461ddc25181030282)))) (q (q (ReplayFast.packedGroup 6 0x2084402881904021c8c01586be81070004037808305f208e411680f5102a200438f802303fe075c0c68221052a04041478267016607a41e184ac81eb08e40a2408381ea208440288190106209a07ac22d01ea20544008173103d03d6209818f01ae0f1c068406f8002202c3fe8809101e1adc38d8023082608bc101823f04ba0a641aa8163056e20341a380f480cb082401488e700de1402001c03900aa02a4002800900060eb404e80a5024201941ef813906d20dac0f1808f033203ec369885f0e6a0174228885881f708fc07d81b9025a0c842b9856d033e15ba07dc1d90dc5000e02a800281af104c17580d0800702a400140d380ba031627c84a7114d000e00280090712000424880c510fe217443b809d014a008c10187410dc20a6402e825d025205fc0c6889f08fe11ec23584d5093212bc08881150006084c15840c5800a00241c4800109220294004838901ae031400f809d01a61b7439e820300ba04a41a6818d0b3a045443e8495092e0be4257847d06ce20dc28140d383ae104c117820301a6079c12e82d7095a0d9c133810f05f210ac07d410f845e0e5c110873e81eb135417c842b01e903ee0808227052a227407ac4650956142c1b3831d04ce088c08740d7813a035a069c5e503e21a5a062c09d01f5016e102802a803f0ec400083ae80130314000815f018a048402d80c5001200041ac801f0152027405280a706e6034c40388010e321ad411c822b05320174008811281a703cc0eb802307b60e1410080d281e7075c3dc872503561b02069c4af098e086a02dc009018a000440887fd0936007c21a805b1012080c049400980aa034c054800881a704840624009814e03140698245000a027405280090bd5034e000809d014a029c37181b90009031601c80a9003e0314069880f10420bc44028233103207fc04e80a70e4600fc31040d585e20bcc44840d380aa007c1d280a9018a007c21a887f014e188420f840d037e16642a985af05da21da062c01f086a1cc4054809d0072047c01b841f01a60dcc20580d5073e03142de80f3031e034206ac80b10121ff438d82ed0732075c45a84e681a71cc4054801f086a047c20f8037007202741d0849100aa0e84002840b01aa0fbc2de4037831615140c488a5006d0346116850d116a087c28e8250810b08cc1008084813308cc2b04085862200961cf8409107205f200fc01f01ea026417c80a70072029404e80a9003e00940698359000204841ef8085100211741a18822810b0dcc042839303e61b02042c13906e608e40a482eb0b0215c4020855901a2064c042859282931ffc3da84571035034e053802506e6026400f823905f200e404e80a901a6205440088210e3e07fc0eb822d09e60884411829502a6034414740d38132007c012823905f200e4052809d0292206440287230d7e07fc1e6802b09aa034c0f64149803e0e6c053802506e6007c11c8039013a05160c780f102e21c72069c4ab0a1617cc1b3402b85d6097414c83bc804b015400fc0a9003e202c0128001013a04840538811014a1c6c3d98005099a152c35b805d09520512012c0a70152202c4078005013a00e438d81970ff9007e00f8121014e0014052809d000202a401c81d3048a05da004c0090e6a02dc369401783ea005400b401f8152007c4468883013a00e4053874510c2065c002401f8152026417c8039014e007c43f86170c3221cc42c820309e622040a98025030d007e0538005014a027417c80a9003e1d04370805d031a11440bf888b08fe092c2158153093200ac1a384ba803f029c0028039014a0274054822f0826079c06981e3061e007c14c80fb04ba0adc26e82d1073a20fa07dc857047e035200fc30f05f2176439a873b003e008c0d0818305061d0a069c005082608bc17c825b01f6023c186801f053201742ed82b6803f00142eb839d0252007c2ba8025838e072c06981490049079e3698697032f08fc0b84181872a080c25c401f889e114c0cb8181003d058e20981d705320a1c22d84ad09aa058a0f2c12d03bb080c1bb4187860603440a940998072061c02280a701520294090809d00020d6412081dd06e6026422e881f10461aec2e7871e81330dcc11581e503e6026440187ff0f62063c1f240998456026439081e70e3907ce40d80070e49079635e86b90d82079c35a41dd80aa061e02280a701520294090809d000200140c3803903b9061e408880d0f661c6c35b84cd030e127a0eec04500020904053800501520294090809d03a605de0bb86d30e6a16d43e54177801204ac3e9400982ee0e5419082030011076609586ae83a71b8c0dcc7430b6a1f620bbc6db0e7602de02e8450810708ac0b9403b841214043378029062e00ec13240658a36168c194405782ee015a024c4b508d20122022c04500ca017e02f877f00a6203a02fc0a9101e2084052809d014e1afc3918819000e0dca022c05f008a071401c8059809e016202fc04500ca017c0418777015a1adc051871b053602dc2a7847909c2177c4048039085e1ff2041c04500ca020c02f40c9867a05e2041c77710160b8411785df048602e401c87fd03ae0bec404826b0ff6032404184e106ba0d6c167404580ca017c02281b903a600e40d141d3845a08d4054809d014e200438f80e706e506e602f8065008a0a5c05383730826) (q (ReplayFast.packedGroup 6 0xeac0e685790026188404b80070fbe1d2c0d586e8800f1884119802b00e2001c310407187e60f9434d4007800e1704379402b8e26001c3584013846604f4009802b0806104c1cd807701e100ae1cd82eb01ae01c406e40138026210428385c10e59004e0eb80130fba1b9c0d58746802708b411980e700260b8c30f87e10c3a00ac3a84013873608b411981d704a213140a980130e220a6c3f0403f80020214310809701320354119817d007e1c4c1e7869a8133075c3f586f903561d7a04bc1d700021bb43f181ab0ea50216119813d012e0214201841301320e7c17880d0813305c43a740858736035c06e80850c11025e116813d012e026420187dd0ad2050c12786e6813308cc17980ff09da0e7c11682330276102c0a987c0812f075c30487e70de206ac3ab40958232002400080270bba044a038c23302a61882033c2630a0219bc36783150029018623b88a3012e0f52020c18d069a124c1528041022900ae00e815b073608b4102805d0056142c1b3831f064609b4134807100ce09fc030407180ba0c441cd820508e611ac168845f08ee076c1af8105043e0d2c208850302a20252015c4ad095e11b4263809900ba00ac0304065842a030c13081e280af1b3c18288e700ae019200ac209002a02c41f1807102ce0cac03240b191ce05240f74009801205140894015802a064407e405581d6021a004c14500120574058886d109e075c011805300aa011c411809d014a04643aa86ef08521f92075c5a7122502c60a2800902ba02c40758027000605a404e811908c203743888349025e063408a8495095e159a0b4c145001202c41a180eb804e000c08e811910d603ac3e6415d814e02c207dc11d0005002601380b10006047400440b1828a0712004c145004e014c0238003001202c443881d70046027405280a702321d742a3862108521fa2058c009028a014c02380a7028a011c0138003047202c404e811901f502c60a2815d013a02c442381710e9903ee07d871482bb027408040b185d6054a004c14500a6011c0588237004e000c115809d014e0464310800902d21cda058c0b1046e05140298047004e000c08c815c82d303843e7415d81d603d20aac51307ad054e10083f68293059c045414582be009a035c039004d00f61048029048e07d413788ad03c2077c1ee830504ca01ac01e402780aa009a09cc29d049605d417b84b705a60eac215827104de02fc20b81b1089d039e07386ca811f0d340474059819618ca027c30f068205a2013c04f004e068c02c411381520712058c20109e5013e0278027016202a4089800109f6046402980ad023602a43128643028a191a089c027009e02c408981190271051618881448273014c08d80a90c9e18943218647120e08b418885e106fd044e013804f015a02c608c811300021a2c32c81390c5a02c418880a70ce605162f0852082730294058411382321964346811d0d1603ae09782cc81cf1b5434c80e70dd500be0ad80d900ba0634200849508de1224017806080b7041c02d40b387d6065202dc05d02b61462013c027009e02cc02c809d014a029c11c80010cd2016c33140b3804e013c335823704560164053809d06e618cc14c80eb0cd2104c0d480b30cc503ae09080e10ca102ce1c680d6811f0a640594027809e023c013800101d604e408d811903ae008c0298047014a044c0a286290c6a15941994145804e000407581d70232046c09c802300a6011c0528113046608ac20981710c460db431841138c7e196c310816d0c5d03ae09c863701d619b405381c481d708e400081710cf1009e09c814503ae046408e811b02261ca40a980eb025e009c06e84e70c61051633d811d023219e432a812f004d04e604e81c480130e4c004408f809e023a089c22b0d2208dc09c408f811e044c00081190236051427d8149013e054e11c80530c8e05c40fb41498456014c32386430c4a104c1b641458236000404e80a5028a08e40a4805b8736081406b863500b618a20a2c001013a029c052863f0c4218bc0038688822708e4029811d0c9e1a44075c0a70cee02740b88640811f047408c811b011e13ec02986470c86104c0aa408f846e0dc411582ad013a029409c838d01d6091c0a281490b6e07f40f081df07ba0ee4132808f05460d5a075c23702260b74399822b01d60c3c0a986cd09e20b4426d84cb0835054e31085110c5d052634484ff02e218ea0a2c2370456131426b81450c5218d41e68670828b13141fc84c3106a142431f41398c4218fc070865a8227141c34781710c79044626e82d1036d009e16a88b7004d03c628380f102e21d22013c38d069208ac013836081eb027405380f50e19043e2d084948203040439c410387fe057429d81e2816702cc218410182e220ca07dc1710f8d03d60b887ba81e716b41c340e185320d3c2a5849900221272059c18d09bd024e066812702f5000e0538002810708f4095406f82060c4400e84250b4e0382015c28b00cd000e01c80a90005002610084b8800700ac001837300120e241d6806f04720274052812106d2024c40087ff0106201a049c1e103fa08e4079814901062124049408383c207f417585b701d6131414c8493010e1c22037c009075a1ff401181d7013a02940908288805702a4000800306e600241c4801f013a029403782390106) (ReplayFast.packedGroup 6 0x31c05880dd02fa01ec12e811b021e0012063c11d00aa0dc40af811b000a031c07a81bb038e086c07f40f5855a03f40d781fd01e906ee03e825d021d03d627981da818f0dc40af80b78132072c10d80e880d702f41b880eb02be04740354091809a054203bc37100ed01e621e805e80ab029c02a804d00aa03d405280c700a601e40be80b70009015605280a701ea015406380530376024404e811d021106ee08e816c812302440dd822908d611dc2828005023a08120ddc11d01a9015602a81bb041f029c00241bb809a031c02980f503c208bc1c7841309e2136c052817d04ba0adc14c8079813a044a02ac0a7018e014c122800500aa046402f8171013a042202ac0050376008402a81db013a0294103813b00f2071a104c3110036041c3c34055818e014c07a809d014a104c117834907160d8c277846f00aa025411481348377031c02980f5048a03540f0809d014e08bc08c8113000a038405840f581ea058e08c800281eb031c0298003023a029c002837102be029404e8163015206bc0fe80f482c7083c11781db0276071c0d581d881eb091407a81db01c204ea07ac24506920e2c209836309d612ac28f80f501c2042a0abc22f02c500261778008808f08bc023402782ae009a0cec23b09f902ee11783b2811b05c4002400f84ba01fc007406381760232007c22f08260adc26a84d908b611bc007806282470adc13d82b481cb0ae410882b2817b0054029407b80f606740be408780960352033c0b9025901660518108802b0054014c029018e015e08c82008053014408c81b902320dc4063806701e2048410184f300bd005605e8014802f02b40b64015802a043400b805102460dcc02580ad014601643134017809601443284015845a089405180c706e2021c01482090cde140407282630376005c00a824700ad021e0438495095e087c115422d80a206e2115c05101e1089602880ce817b047405e8224844f012c06b4225815a046c00280cb04460156043849509120c442a0805502f9088e02581e08197012c05840bd8236028c0568223017a07bc0b480cb01d9088e05680a302360dc4002815f0442042c07f80cb01f9088609781dd009202d409d40498092087e101851e843709141c58456821f056c0878086842f046c00280ad014604640b981f708520262034c087019d001e0038068833b001c0ce4205800e1332100c0070bbd06f600381bc83ff001c1cb41fb800e126a03dc00700f507e600383be83eb001c46541f3800e222a002c007000907be003873a83db001c3d041e9800e18520f3c0070bd10786003868283b7001c3eb41d9800e21720e9c00711090736003888c8397001c3cf41c7800e1b820e2c00710ed06fe00388108373001c40441b1800e202a0d4c0070bf9068e00385f88343001c2ff4195800e21fa0c9c00710e506460038882831f001c43e418b800e22220c4c0070f39061e0038680830b001c36f4183800e1b8a0bfc0070db905f6003862a82ef001c3724173800e1a920b6c0070d6d05a600386da82cf001c43c4165800e221a0aec0070d09054e003888082a3001c4064149800e1dda0a2c0070f45050e003879a8283001c3cc413f800e1a5a09dc0070e8104de0038742826b001c387412d800e1cfa095c0070e79045600387448227001c31c410b800e1cd2084c0070e350416003885e81ff001c36940fd800e1f2a07cc00710b103ce003885681e3001c3fe40ef800e2182076c0070fa103ae003867e81cf001c34340dd800e192206bc0070cf90356003866081a3001c3ea40cf800e1eca059c0070fb502c600386568133001c3b34097800e1f4a04ac0070d5d021600387d880f301fc02d407785ca109c07c40678cde03bc0334053800e014c05680a50f35014e03b813d00a601e400380a90072177a03bc085000e202c3cd86dd000e046408e80a70fa601dc43f4085800e02a43bb86a5010a04743cf4085800e04643b380af00ef0014038c31100a9014e00380710f3602940294071815a014e029807100ee01e6003813d0672000c3cd4077815e048403b80a90d461d943c2801d02b6028c09f40778152001c11e812102561d9a038c05300e2001c42c80770f4a07943d44077827a000c19c407180a602a40038799025a01e2029c05300e201dc08e880080ef0d640eb811d0ef61aec22e8023014e02741b9833f0e3d01c60388053024202bc0eb811d06e602a434f87610046028c19f81f680a701ac03880770406014a035c00710e62164035887e805f00640174079800e01c405481dd0f3d01de00380a90f3101c605480e880d704bc0ee4053800e02a4279879e801b01f4006404784ba240a01fc135021204da015c4f708ce0d1c46381e2804f092445683250052082426981e103be050407282830a7e167c067400780a6009c003800300d6011a009c0290412092445683250166238c0b28500800f046c003400984ba01e2003c007004e002408581c48013009c00380090002004c0e2402584ba056c03e80f2800f00240008027000e042c009c249115a0c941bc4007813a029400380950012000400981850c41004e0038095014a08e40048119000206bc0fe89010736004c07a831107ee009416c80ed05d621a422c8864802720bc36a87cd11fe0b1a003c0950232027405281d7001200040d781fd007e))) (q (ReplayFast.packedGroup 6 0x3da006c00b001200340f6401580ba080c062400d815a003400585e703ce05cc00a848100fe00840fe802d014602bc0fb800500b6015c04c40158aee03742f381e7039605cc01280e903ae008c05180af042e07dc0028149031a0e742688061092e13ac23e851700550036056800d005a0804006800b02e601fc01680890146062401080c10366145410b400d800202b400580dd031205cc01280e90406028c06981f68017002c006811d00a20052006c00100170144006800b002b00240df400b801a021c005800d0136017c0d0801509ee120401281fd01e2028c08480b5015e0dcc2028205054a12b41b38267096e1e0c2b5801f037a0e642c24015801a002c0a8802501e2005c135824305ce00d402c400d801600340048119015a02bc05181f3010a060c0028137031a036403e805d0419003600580ad0016038c00680af000a028c08c83e700ca00540608067003a01f400c8219004e00e40f181df034a0c24019804080730eac10c82bd057e0aec0ea814f08a60cdc22488b3029607241bd808b06120cc2013c06701820bfc157802700760bd41f7855a804f04b409a82e702b6155a00ec1c7012a04fc0408184803302bc00280390a4600740f183b7034a066413985250032009c0cd84470a4d00761d582bd057e053c2748018802b0464057806507ce0014051829d04960a0c27b801d02ea06d40cc8353060e0abc0f183d9034a0b0401f807d002a086401980db008301b4129403f838e04fc0bb818d08160fbc2c74015800a005405a801903a2073c165833b0a8600ec21c84370a7100ee0bb80ef016600a60eb81aa8033148c298819f0a49005600c813a801b01ec044800b0236001401480a30182019c00a82e7009614b40fc817d057a11fc23d81e3091a11bc08c830f001a032a01cc2ff0a5a0b9c17a818a8053002c08d800500f60224071829d04960a0c051822302ea0664240846703c6082c09c82af07b20b0400c80b5031a14dc292853304fa0b2429a4019822a102c00c40278a5e14a413e852a8027004c2ee401d875612dc20c82d300e601d405f8277007e0f12005c00b0362002c00e4025804e177200ec05f05de080400e809f015604240478004803b00240df805f045e0bbc0b6801d004e03c4101811f000a011c209834d007603d200ec05f02da0bbc06785dd004a03c400280a10aca042200cc3ef0aa1002e0048019001606540a981190236025c1f3800501b20d3407c823f0046007404f812b016a01040c6808104061114256818f024e07ac141824b063a0664081817b00d60c040c8840b0b1500761f380f9004608fc08d8005012e00240a9817f000e080c1888913090a122c45184ab094a033427c81eb034e049c0c7831d02f60642005c019001200a40f981190236076c1f3800501b2076411f8023003a071c04f813b016a0a640c682ab040608741e1800b03a6018423f84ad024e135424c81eb022e0c74109817b024610340e6401d87ce076408c81db01b2046c00282ef00fa00740ad81c308e611b424684cf0406244c02780de80530064014822f05de046408d83e7000a00e404f81ff021e10c40eb823f11d900e61778049069a02ec0688025030900a617780090232046c1f380050072027c014808f026d00a61778005021e104c12582830206066401483ab029a0c042cb858b038207d2014c2ef0406008c11f8413008a0d3404780290269011618085af0b160e640fa4039823600141f3811905de002448881af03fa012401c8085004a060a01cc00508260bbc125814702060d1c022830100720e240a680f50b2e07040bb404985de03fc01280fc808b08fc0118413045e0bbc014809501ea011c01dc4dd09b20b4425e80c906c900a6209822f062200a201cc41305de0c042d7839902ee00940594029866a0d9425684eb03d6228c18e80928033088c02580eb05de00640be811b000a009408c80b08033046c002809f011e044a00ac04b030d0026004805300aa002400c8149018600a400a82ad0076060407440298186002402a81cb0012006402a8149007207940744015802a0024063801900aa037401481210132020c01c80e88053072c122809f03ee05c40558004802b0154004801902910026083800900a2031c00c80d500ee03c410f84ad092604840344009808a041c02882c3018e0064122837101aa068c0d4816d00be0d241c5802901e207ec101821f095a12cc25884d709ca12fc1ba801503ba00240bc82ef04ba04c4099826d07de0fc4072816102a9005600a81b080530dc42ee802900790116083804500a2031c00c80d502a202e4024807781c200ea022c051003201541b8805f02a20eb4022838b086a0bfc03b410780a2041a033c0b500cd041e00c80c701aa027c08480b500720126097804901e1038615680bc818f00b4061c01900aa0802035c2f505de064200cc11d00d6015400c804b03950066035804b003102de10a80c307c2078a00cc06b00aa014c00c80b7023600141178055048a027c07081f6806300140ab81f68033046402a81730042026403f8019045e081c1c58311020e00c423183f9035902de08c809880d7046403580c7016e091408d8005013e0474089817103c102de02a8371023a046c0af809f000a02dc1778221021f0764047810a818f046406340f58222011a063c06b00aa) (q (ReplayFast.packedGroup 5 0x2b407981ef005205a200ac015000e04640014015800e050402881190371000600081c4800706e4001804d01ad003e08d8004801b001c0b4400b800e0712004c007037201440a040078012001c005815d001e0474006400b801e03ec005400f800e003c00481f2801f001c004800f03060294005400f800e002400e815304ba08bc007800b003e04dc14c822908de136415b8413041d003e007800700160024054815d007a054c052809d02c604140c181370aca0212007c0070012002c00780a50305003e00e80070012054c0b2800f0016018c04e8136801f002c04e80a50012001c00780a9002a1bd436c869d04621bba00ac00b013a029c0048007001e02a400a80070012005c4378507032e1d6a00bc22f000e00241218017020100560038009112e21b400a8754801f057c0ae400d809a06fa003c00100160294003801d032a002c0e3800d03c2008400781db003e04ec05381590009003e0068007023201e2006c0070016000c0538025013a046400281d9027600a40ed400780160294005801b0152003400380190036002c003800d013a02a4002822f001e00b409a4019800a025c0bf809d005e04aa006c007009a002c054800d0016047c08c8005013a003c084400d823206c2003c007001a002c09e80030046002c09e80030036001405480eb073a002c09e800301ea06dc17684eb01ce006436881128037029c00540198252227a003c00b0032029c04e800d0506066408c80a5016e0014054824b020605bc0138007045e006c007836d027d006e0588135004a23cc0b84007800e05ac095400f808605c2006c00b014a003c0068091001a003c00e800b013a01340d8810900c605b2007c00d001602a404e80a7014a0464002800f01a204b40178184801f090c015801b006204ac09f81ff069a003a018c243005e05c40bf402d8256104c104402b812a025c0318134804f102c2098190804702940be401f813a002a006c00b001a061c121801d01d6027408980a701190076054800a801b002c0548003013a02940538025023206bc00281fd003a08bc209800d01a20db40c2400d845e090c16d800d03e205c4085401d831e03e409580d302fd006600180d4802f080c0f8400d81fe04fc10185be8017002400581ed003208040058019029204a400081cb069a003404c812500de05ca006c00b001a050c000802501d2008c10181cb045e0d340ce8189047e00640a4839d023e001400b8031036e027c15384eb02e612ac07a848f06cd0066005800d028600040e5822f0232046c04c80050622104c12783d102e6063423840178396050c0028413028a0c0401b841f05da) (ReplayFast.packedGroup 3 0x3000e064c00180bd0001000e001811d001600141078005013a0004122800700210016002800900060ab4488400580120034050800500060004003811d0232071403880ec8013000c0078001013e00241228007001600460b881ee80130474001c009000e000a000c00702ce001c0008013002a001c0768003000e02a40c9809d014a029c00b81ef02d2001406b8011004210a2009c015000e050407680130326006400b822c8033001c1138140802f08bc1ac80070236009400280f3082608fc0b881ef013e0db40b4401386b2043400380ed02820d64113811b000a001c0f480130146)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15291 : (runProg 6 (evenMask 217) (s15291,get4 s15291 0) p15291).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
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
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6655 := (m.poolC false [45, 46] [58] 0 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h7 h8 h21 h52 h70 h71 h85 h98 h102 h104 h108
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u98 (R u70 (R u65 Z68 65) 70) 98)
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u7 (R u1 Z207 1) 7) 37)
  have u69 := (R u101 (R u70 (R u65 Z227 65) 70) 101)
  have u78 := (R (R (R u70 (R (R Z295 u66 66) u69 69) 70) u72 72) u102 102)
  have u86 := (R (R (R u70 (R (R Z296 u66 66) u69 69) 70) u72 72) u102 102)
  have u14 := (R u78 Z671 78)
  have u22 := (R u86 Z1095 86)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s15291 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z7654,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u52 Z1824 52),(R u121 Z3137 121),Z6470⟩,⟨⟨Z583,(R Z7806 u104 104),Z583,Z583⟩,Z2229,Z3449,(R Z6858 u104 104)⟩,⟨Z989,(R (R Z2487 u104 104) u108 108),Z3835,(R Z7299 u104 104)⟩,⟨(R u91 Z1424 91),Z2855,Z5634,Z7432⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z7675,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u37 (R Z1888 u5 5) 37),Z3209,Z6662⟩,⟨(R u78 (R u70 Z705 70) 78),(R u101 Z2310 101),Z3598,Z7191⟩,⟨(R u86 (R u70 Z1140 70) 86),(R u52 Z2600 52),Z4715,Z7338⟩,⟨Z1513,Z2874,Z5799,(R Z7466 u104 104)⟩⟩,⟨⟨⟨(R u8 (R u7 Z308 7) 8),(R Z7712 u108 108),(R u8 (R u7 Z308 7) 8),(R u8 (R u7 Z308 7) 8)⟩,(R u37 Z1972 37),Z3279,Z6777⟩,⟨(R Z772 u71 71),(R Z2376 u102 102),Z3670,Z7236⟩,⟨(R u8 Z1209 8),(R u52 Z2662 52),Z5027,(R Z7374 u104 104)⟩,⟨Z1622,(R u121 Z2937 121),(R Z5998 u104 104),Z7516⟩⟩,⟨⟨⟨(R Z480 u14 14),(R Z7775 u104 104),(R Z480 u14 14),(R Z480 u14 14)⟩,(R u98 Z2160 98),Z3327,(R Z6821 u104 104)⟩,⟨(R Z906 u22 22),Z2439,Z3752,(R Z7269 u104 104)⟩,⟨(R u27 Z1377 27),(R Z2776 u22 22),Z5403,Z7399⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u102 102),(R u121 Z2982 121),Z6302,Z7552⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z7660 u104 104) u108 108),(R u1 Z10 1),(R u1 Z10 1)⟩,(R u98 Z1848 98),Z3172,(R Z6502 u104 104)⟩,⟨⟨(R Z613 u108 108),(R Z7811 u104 104),(R Z613 u108 108),(R Z613 u108 108)⟩,Z2235,Z3491,(R Z6866 u108 108)⟩,⟨Z1018,(R u121 Z2523 121),Z3861,Z7308⟩,⟨(R u91 Z1429 91),Z2859,Z5689,(R Z7437 u108 108)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z7685,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102),Z3234,Z6753⟩,⟨(R u78 (R u70 Z712 70) 78),(R u101 Z2320 101),Z3620,Z7196⟩,⟨(R u21 (R u7 Z1151 7) 21),(R Z2641 u116 116),Z4928,(R Z7345 u104 104)⟩,⟨(R u86 (R u78 Z1540 78) 86),Z2887,Z5833,Z7476⟩⟩,⟨⟨⟨(R u7 (R Z326 u5 5) 7),(R Z7717 u108 108),(R u7 (R Z326 u5 5) 7),(R u7 (R Z326 u5 5) 7)⟩,(R u101 Z1996 101),Z3311,(R Z6785 u104 104)⟩,⟨(R u8 Z782 8),Z2415,Z3692,(R Z7241 u108 108)⟩,⟨Z1232,(R u37 Z2703 37),Z5034,(R Z7378 u108 108)⟩,⟨Z1650,(R u121 Z2942 121),(R Z6202 u104 104),Z7521⟩⟩,⟨⟨⟨(R Z485 u14 14),(R Z7781 u108 108),(R Z485 u14 14),(R Z485 u14 14)⟩,Z2172,Z3390,Z6826⟩,⟨Z913,Z2443,Z3799,(R Z7275 u108 108)⟩,⟨(R u91 Z1381 91),(R u86 Z2792 86),Z5409,(R Z7404 u108 108)⟩,⟨Z1787,(R u121 (R u91 Z3040 91) 121),(R Z6320 u104 104),Z7564⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z7665 u104 104),(R u1 Z17 1),(R u1 Z17 1)⟩,(R u37 Z1875 37),Z3176,(R Z6570 u104 104)⟩,⟨⟨Z618,(R Z7820 u108 108),Z618,Z618⟩,Z2245,Z3517,Z6881⟩,⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),(R u52 Z2554 52),Z3882,Z7314⟩,⟨(R u21 Z1467 21),(R u52 Z2864 52),Z5728,Z7443⟩⟩,⟨⟨⟨Z165,Z7702,Z165,Z165⟩,Z1958,Z3258,Z6765⟩,⟨(R u78 Z720 78),(R Z2351 u14 14),Z3647,Z7212⟩,⟨(R u7 Z1167 7),(R u52 Z2648 52),Z4935,Z7350⟩,⟨(R u91 Z1585 91),(R (R Z2911 u104 104) u116 116),Z5849,Z7503⟩⟩,⟨⟨⟨(R u8 (R u7 Z361 7) 8),Z7722,(R u8 (R u7 Z361 7) 8),(R u8 (R u7 Z361 7) 8)⟩,Z2032,Z3315,Z6794⟩,⟨(R u78 Z806 78),Z2431,Z3727,Z7247⟩,⟨(R u57 (R u27 Z1267 27) 57),(R u101 Z2729 101),Z5054,Z7383⟩,⟨Z1655,(R u121 Z2973 121),Z6234,(R (R Z7539 u104 104) u108 108)⟩⟩,⟨⟨⟨(R u91 Z548 91),Z7794,(R u91 Z548 91),(R u91 Z548 91)⟩,Z2214,Z3417,(R Z6832 u108 108)⟩,⟨(R Z933 u66 66),Z2449,Z3814,Z7282⟩,⟨(R u91 Z1387 91),Z2806,Z5568,Z7409⟩,⟨Z1800,(R u52 Z3072 52),(R Z6372 u104 104),(R Z7636 u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z7670 u108 108),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u37 Z1880 37),Z3200,(R Z6608 u104 104)⟩,⟨⟨(R (R Z643 u5 5) u14 14),Z7836,(R (R Z643 u5 5) u14 14),(R (R Z643 u5 5) u14 14)⟩,(R u37 Z2285 37),Z3524,Z7182⟩,⟨(R u86 (R u70 Z1133 70) 86),(R u98 Z2587 98),Z4247,Z7334⟩,⟨(R Z1498 u85 85),(R u52 Z2870 52),Z5748,(R (R Z7461 u104 104) u108 108)⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u72 72),(R Z7707 u104 104),(R (R Z189 u66 66) u72 72),(R (R Z189 u66 66) u72 72)⟩,(R u37 (R u7 Z1962 7) 37),Z3268,(R Z6771 u104 104)⟩,⟨(R u7 Z733 7),(R Z2355 u14 14),Z3663,(R Z7231 u108 108)⟩,⟨(R (R Z1197 u71 71) u85 85),(R u52 Z2654 52),Z5009,Z7368⟩,⟨(R u91 Z1596 91),(R u121 Z2932 121),Z5857,Z7510⟩⟩,⟨⟨⟨(R u8 Z373 8),(R Z7770 u104 104),(R u8 Z373 8),(R u8 Z373 8)⟩,(R u121 Z2106 121),Z3321,Z6800⟩,⟨(R u21 (R u1 Z836 1) 21),Z2435,Z3745,Z7263⟩,⟨(R u121 (R u91 Z1296 91) 121),Z2753,Z5294,Z7389⟩,⟨(R u37 (R u1 Z1677 1) 37),(R u121 Z2977 121),(R Z6264 u104 104),(R Z7544 u104 104)⟩⟩,⟨⟨⟨Z565,(R (R Z7801 u104 104) u108 108),Z565,Z565⟩,(R Z2221 u108 108),Z3443,Z6853⟩,⟨(R u91 Z971 91),Z2471,Z3821,Z7291⟩,⟨(R u91 Z1391 91),Z2830,Z5596,(R Z7427 u108 108)⟩,⟨(R Z1815 u97 97),(R (R Z3103 u108 108) u116 116),(R Z6461 u104 104),Z7641⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z7655,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u52 Z1826 52),(R u121 Z3144 121),Z6474⟩,⟨⟨Z596,(R Z7807 u104 104),Z596,Z596⟩,Z2230,Z3472,(R Z6860 u104 104)⟩,⟨(R u52 Z1002 52),(R u57 Z2503 57),Z3837,(R Z7300 u108 108)⟩,⟨(R u91 Z1425 91),Z2856,Z5648,Z7433⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z7676,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u101 Z1895 101),Z3210,Z6748⟩,⟨(R u78 (R u70 Z706 70) 78),(R u101 Z2313 101),Z3601,Z7193⟩,⟨(R u86 (R u70 Z1141 70) 86),(R u52 Z2604 52),Z4924,Z7340⟩,⟨(R (R Z1521 u14 14) u22 22),(R u52 Z2876 52),Z5800,(R Z7467 u104 104)⟩⟩,⟨⟨⟨(R u8 (R u7 Z309 7) 8),(R Z7713 u108 108),(R u8 (R u7 Z309 7) 8),(R u8 (R u7 Z309 7) 8)⟩,(R u37 (R u7 Z1973 7) 37),Z3282,Z6779⟩,⟨(R Z774 u71 71),Z2382,Z3689,Z7237⟩,⟨(R u8 Z1218 8),(R u52 Z2665 52),Z5028,(R Z7375 u104 104)⟩,⟨Z1626,(R u121 Z2939 121),Z6174,Z7517⟩⟩,⟨⟨⟨(R Z481 u14 14),(R Z7776 u108 108),(R Z481 u14 14),(R Z481 u14 14)⟩,(R u98 Z2161 98),Z3352,(R Z6822 u108 108)⟩,⟨(R Z908 u22 22),Z2440,Z3754,(R Z7270 u104 104)⟩,⟨(R u91 Z1378 91),(R Z2777 u22 22),Z5404,Z7400⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u102 102),(R u57 (R u27 Z3012 27) 57),Z6304,Z7554⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z7661 u104 104),(R u1 Z11 1),(R u1 Z11 1)⟩,(R (R (R Z1869 u104 104) u108 108) u116 116),Z3173,(R Z6503 u104 104)⟩,⟨⟨(R Z614 u108 108),(R Z7815 u104 104),(R Z614 u108 108),(R Z614 u108 108)⟩,Z2236,Z3493,Z6871⟩,⟨Z1027,(R u121 Z2525 121),Z3866,Z7309⟩,⟨(R u91 Z1430 91),(R u52 Z2860 52),Z5691,Z7438⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z7697 u104 104),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u37 Z1907 37),Z3245,(R Z6756 u104 104)⟩,⟨(R u78 (R u70 Z714 70) 78),(R u101 Z2322 101),Z3642,Z7199⟩,⟨(R u21 Z1152 21),(R Z2642 u116 116),Z4929,(R Z7346 u108 108)⟩,⟨(R u27 Z1565 27),Z2894,Z5839,Z7480⟩⟩,⟨⟨⟨(R u8 (R u7 Z358 7) 8),Z7718,(R u8 (R u7 Z358 7) 8),(R u8 (R u7 Z358 7) 8)⟩,(R u101 Z1998 101),Z3312,Z6787⟩,⟨Z783,Z2418,Z3694,Z7242⟩,⟨(R u86 Z1238 86),(R u37 Z2708 37),Z5035,(R Z7380 u108 108)⟩,⟨Z1651,(R u121 Z2943 121),(R Z6204 u104 104),(R Z7531 u104 104)⟩⟩,⟨⟨⟨(R u78 Z498 78),Z7784,(R u78 Z498 78),(R u78 Z498 78)⟩,Z2175,Z3412,Z6827⟩,⟨(R u86 Z916 86),Z2446,Z3810,Z7278⟩,⟨(R u91 Z1383 91),(R u86 Z2794 86),Z5412,Z7405⟩,⟨Z1788,(R u121 (R u91 Z3041 91) 121),Z6338,Z7565⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z7666 u104 104),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u37 Z1876 37),Z3178,(R Z6572 u104 104)⟩,⟨⟨(R (R Z639 u5 5) u14 14),(R Z7822 u108 108),(R (R Z639 u5 5) u14 14),(R (R Z639 u5 5) u14 14)⟩,Z2249,Z3519,Z7173⟩,⟨(R (R u21 (R Z1065 u5 5) 21) u22 22),(R u98 Z2573 98),Z3883,Z7317⟩,⟨(R Z1494 u85 85),(R u52 Z2865 52),Z5734,(R Z7453 u104 104)⟩⟩,⟨⟨⟨Z176,Z7703,Z176,Z176⟩,(R u37 Z1959 37),Z3262,Z6767⟩,⟨Z724,(R Z2352 u14 14),Z3649,Z7227⟩,⟨(R u7 Z1168 7),(R u52 Z2649 52),Z4993,Z7352⟩,⟨(R u91 Z1586 91),(R u57 Z2929 57),Z5850,(R Z7504 u104 104)⟩⟩,⟨⟨⟨(R u8 (R u7 Z362 7) 8),Z7724,(R u8 (R u7 Z362 7) 8),(R u8 (R u7 Z362 7) 8)⟩,Z2086,Z3316,Z6795⟩,⟨(R u78 Z815 78),Z2432,Z3729,(R Z7257 u104 104)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R u101 Z2738 101),Z5055,Z7385⟩,⟨Z1656,(R u121 Z2974 121),Z6246,(R Z7540 u104 104)⟩⟩,⟨⟨⟨(R u91 Z554 91),(R (R Z7797 u104 104) u108 108),(R u91 Z554 91),(R u91 Z554 91)⟩,(R Z2217 u108 108),Z3418,Z6833⟩,⟨(R u91 Z964 91),Z2452,Z3816,Z7284⟩,⟨(R u91 Z1388 91),Z2807,Z5579,Z7423⟩,⟨(R Z1812 u97 97),(R (R Z3099 u108 108) u116 116),Z6390,Z7637⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z7671 u108 108),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u37 Z1882 37),Z3206,(R Z6618 u104 104)⟩,⟨(R Z670 u69 69),(R u37 Z2291 37),Z3525,Z7185⟩,⟨(R u86 (R u70 Z1135 70) 86),(R Z2589 u116 116),Z4407,(R Z7335 u104 104)⟩,⟨Z1501,(R u52 Z2871 52),Z5764,(R Z7462 u104 104)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u72 72),(R Z7709 u104 104),(R (R Z190 u66 66) u72 72),(R (R Z190 u66 66) u72 72)⟩,(R u37 Z1969 37),Z3275,(R Z6772 u108 108)⟩,⟨(R u7 Z739 7),(R u78 Z2362 78),Z3665,Z7232⟩,⟨(R (R Z1198 u71 71) u85 85),(R u52 Z2656 52),Z5021,(R (R Z7370 u104 104) u108 108)⟩,⟨Z1606,(R u121 Z2933 121),Z5863,Z7513⟩⟩,⟨⟨⟨Z406,(R Z7771 u104 104),Z406,Z406⟩,Z2117,Z3323,Z6803⟩,⟨(R Z878 u85 85),Z2436,Z3746,(R (R Z7265 u104 104) u108 108)⟩,⟨Z1324,Z2754,Z5295,Z7390⟩,⟨(R u37 (R u1 Z1678 1) 37),(R u121 Z2978 121),Z6282,(R Z7545 u104 104)⟩⟩,⟨⟨⟨Z576,(R (R Z7802 u104 104) u108 108),Z576,Z576⟩,Z2224,Z3445,Z6854⟩,⟨(R u91 Z973 91),(R (R Z2483 u104 104) u108 108),Z3823,Z7293⟩,⟨(R u91 Z1392 91),Z2849,Z5601,Z7428⟩,⟨(R Z1817 u97 97),(R u57 Z3106 57),(R Z6462 u104 104),Z7642⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z7657,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u52 Z1835 52),(R u121 Z3149 121),Z6482⟩,⟨⟨Z602,(R Z7809 u104 104),Z602,Z602⟩,Z2233,Z3488,(R Z6861 u104 104)⟩,⟨(R u52 Z1004 52),(R u121 Z2516 121),Z3841,Z7301⟩,⟨(R u91 Z1427 91),Z2857,Z5659,Z7435⟩⟩,⟨⟨⟨(R u65 Z116 65),Z7677,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u101 Z1896 101),Z3211,Z6749⟩,⟨(R u78 (R u70 Z708 70) 78),(R u101 Z2316 101),Z3602,(R Z7194 u104 104)⟩,⟨(R u86 (R Z1143 u85 85) 86),Z2632,Z4925,Z7341⟩,⟨(R (R Z1524 u14 14) u22 22),(R u52 Z2877 52),Z5819,(R Z7468 u108 108)⟩⟩,⟨⟨⟨(R u8 (R u7 Z310 7) 8),(R Z7715 u108 108),(R u8 (R u7 Z310 7) 8),(R u8 (R u7 Z310 7) 8)⟩,(R u37 (R u7 Z1974 7) 37),Z3284,Z6781⟩,⟨(R Z775 u71 71),Z2383,Z3690,Z7239⟩,⟨(R u86 Z1229 86),(R u52 Z2673 52),Z5029,(R Z7376 u104 104)⟩,⟨Z1641,(R u121 Z2940 121),Z6186,Z7519⟩⟩,⟨⟨⟨(R Z482 u14 14),(R Z7777 u108 108),(R Z482 u14 14),(R Z482 u14 14)⟩,(R Z2166 u108 108),Z3382,Z6823⟩,⟨(R Z909 u22 22),Z2441,Z3756,(R Z7271 u104 104)⟩,⟨(R u91 Z1379 91),(R Z2778 u22 22),Z5405,Z7402⟩,⟨Z1765,(R u121 (R u91 Z3029 91) 121),Z6306,Z7555⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z7662 u104 104),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u37 Z1873 37),Z3174,(R Z6504 u104 104)⟩,⟨⟨(R Z615 u108 108),(R Z7816 u104 104),(R Z615 u108 108),(R Z615 u108 108)⟩,Z2239,Z3495,Z6872⟩,⟨Z1029,(R u121 Z2529 121),Z3868,Z7311⟩,⟨(R u21 Z1455 21),Z2862,Z5703,Z7439⟩⟩,⟨⟨⟨Z141,(R Z7698 u108 108),Z141,Z141⟩,(R u37 Z1908 37),Z3246,Z6758⟩,⟨(R u78 (R u70 Z715 70) 78),Z2329,Z3644,Z7204⟩,⟨(R u7 Z1158 7),(R Z2644 u116 116),Z4930,Z7347⟩,⟨(R u27 Z1566 27),(R (R Z2908 u104 104) u116 116),Z5847,Z7486⟩⟩,⟨⟨⟨(R u8 (R u7 Z359 7) 8),Z7720,(R u8 (R u7 Z359 7) 8),(R u8 (R u7 Z359 7) 8)⟩,(R u8 Z2030 8),Z3313,Z6790⟩,⟨(R Z800 u14 14),Z2429,Z3701,Z7243⟩,⟨(R u86 Z1242 86),(R u37 (R u21 Z2710 21) 37),Z5038,(R Z7381 u108 108)⟩,⟨Z1652,(R u121 Z2944 121),Z6222,Z7533⟩⟩,⟨⟨⟨(R u91 Z541 91),Z7785,(R u91 Z541 91),(R u91 Z541 91)⟩,Z2179,Z3413,Z6830⟩,⟨(R u86 Z920 86),Z2447,Z3811,Z7280⟩,⟨(R u91 Z1384 91),(R u86 Z2797 86),Z5516,Z7406⟩,⟨Z1791,Z3052,Z6354,Z7634⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z7667 u108 108),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u37 Z1878 37),Z3195,(R (R Z6602 u104 104) u108 108)⟩,⟨⟨(R (R Z640 u5 5) u14 14),(R Z7826 u108 108),(R (R Z640 u5 5) u14 14),(R (R Z640 u5 5) u14 14)⟩,Z2276,Z3521,Z7176⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),(R u98 Z2577 98),Z4055,Z7318⟩,⟨(R Z1495 u85 85),(R u52 Z2866 52),Z5735,Z7455⟩⟩,⟨⟨⟨Z187,(R (R Z7705 u104 104) u108 108),Z187,Z187⟩,(R u37 Z1960 37),Z3264,Z6768⟩,⟨(R u7 Z726 7),(R Z2353 u14 14),Z3651,Z7229⟩,⟨Z1183,(R u52 Z2651 52),Z4994,(R Z7362 u104 104)⟩,⟨(R u91 Z1591 91),(R u121 Z2930 121),Z5853,(R Z7505 u108 108)⟩⟩,⟨⟨⟨(R u8 (R u7 Z363 7) 8),Z7731,(R u8 (R u7 Z363 7) 8),(R u8 (R u7 Z363 7) 8)⟩,(R u121 Z2093 121),Z3317,Z6797⟩,⟨(R u78 Z819 78),Z2433,Z3742,Z7259⟩,⟨(R u121 (R u91 Z1293 91) 121),(R u101 Z2740 101),Z5235,Z7386⟩,⟨Z1658,(R u121 Z2975 121),Z6248,(R Z7541 u104 104)⟩⟩,⟨⟨⟨(R u91 Z557 91),(R (R Z7798 u104 104) u108 108),(R u91 Z557 91),(R u91 Z557 91)⟩,(R Z2219 u108 108),Z3420,Z6836⟩,⟨(R u91 Z967 91),Z2454,Z3817,Z7285⟩,⟨(R u91 Z1389 91),Z2827,Z5582,Z7425⟩,⟨(R Z1813 u97 97),(R Z3100 u116 116),Z6450,Z7638⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z7672 u108 108),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u37 Z1883 37),Z3207,Z6653⟩,⟨(R u78 (R u70 Z699 70) 78),(R u101 Z2304 101),Z3575,Z7186⟩,⟨(R u86 (R u70 Z1137 70) 86),Z2594,Z4415,(R Z7336 u108 108)⟩,⟨Z1504,(R u52 Z2872 52),Z5789,(R Z7463 u104 104)⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z7710 u104 104),(R Z191 u66 66),(R Z191 u66 66)⟩,(R u37 Z1970 37),Z3277,Z6774⟩,⟨Z754,(R u78 Z2368 78),Z3666,Z7233⟩,⟨Z1201,(R u52 Z2658 52),Z5022,(R Z7371 u104 104)⟩,⟨Z1620,(R u121 Z2934 121),Z5869,(R Z7514 u104 104)⟩⟩,⟨⟨⟨(R u1 Z411 1),(R Z7773 u104 104),(R u1 Z411 1),(R u1 Z411 1)⟩,Z2130,Z3325,Z6818⟩,⟨Z883,Z2437,Z3747,(R Z7266 u104 104)⟩,⟨Z1354,Z2755,Z5393,Z7395⟩,⟨(R u98 Z1752 98),(R u121 Z2980 121),Z6294,(R Z7546 u108 108)⟩⟩,⟨⟨⟨Z578,(R Z7803 u104 104),Z578,Z578⟩,Z2226,Z3446,(R (R Z6856 u104 104) u108 108)⟩,⟨(R u91 Z977 91),(R Z2485 u104 104),Z3824,Z7295⟩,⟨(R u91 Z1393 91),Z2853,Z5604,Z7429⟩,⟨Z1818,(R u121 Z3132 121),(R Z6463 u104 104),(R Z7652 u104 104)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z7658,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u52 Z1838 52),Z3158,(R Z6501 u104 104)⟩,⟨⟨Z608,(R Z7810 u104 104),Z608,Z608⟩,Z2234,Z3489,(R Z6862 u104 104)⟩,⟨(R u52 Z1005 52),(R u121 Z2519 121),Z3854,Z7304⟩,⟨(R u91 Z1428 91),Z2858,Z5683,(R Z7436 u104 104)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z7679,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u101 Z1901 101),Z3219,Z6752⟩,⟨(R u78 (R u70 Z711 70) 78),(R u101 Z2317 101),Z3613,(R Z7195 u108 108)⟩,⟨Z1148,Z2639,Z4926,Z7342⟩,⟨(R (R Z1526 u14 14) u22 22),(R u52 Z2878 52),Z5820,(R Z7471 u108 108)⟩⟩,⟨⟨⟨(R u7 Z317 7),(R Z7716 u108 108),(R u7 Z317 7),(R u7 Z317 7)⟩,(R u101 Z1995 101),Z3303,Z6782⟩,⟨Z777,Z2404,Z3691,(R Z7240 u104 104)⟩,⟨(R u86 Z1231 86),Z2700,Z5033,(R Z7377 u108 108)⟩,⟨Z1642,(R u121 Z2941 121),Z6188,Z7520⟩⟩,⟨⟨⟨(R Z484 u14 14),(R Z7779 u108 108),(R Z484 u14 14),(R Z484 u14 14)⟩,Z2170,Z3384,Z6824⟩,⟨(R u86 Z910 86),Z2442,Z3757,(R Z7272 u108 108)⟩,⟨(R u91 Z1380 91),(R Z2779 u22 22),Z5408,(R Z7403 u104 104)⟩,⟨Z1786,(R u121 (R u91 Z3038 91) 121),(R Z6318 u104 104),Z7556⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z7664 u104 104),(R u1 Z16 1),(R u1 Z16 1)⟩,(R u37 Z1874 37),Z3175,Z6522⟩,⟨⟨(R Z617 u108 108),(R Z7818 u108 108),(R Z617 u108 108),(R Z617 u108 108)⟩,Z2242,Z3496,Z6875⟩,⟨(R Z1037 u116 116),Z2541,Z3875,(R Z7312 u104 104)⟩,⟨(R u21 Z1461 21),Z2863,Z5705,Z7441⟩⟩,⟨⟨⟨(R u8 Z158 8),Z7699,(R u8 Z158 8),(R u8 Z158 8)⟩,(R u37 Z1913 37),Z3257,Z6761⟩,⟨(R u78 (R u70 Z717 70) 78),Z2335,Z3645,(R Z7207 u104 104)⟩,⟨(R u21 (R u7 Z1164 7) 21),(R Z2645 u116 116),Z4934,Z7348⟩,⟨(R u91 Z1584 91),(R (R Z2910 u104 104) u116 116),Z5848,Z7487⟩⟩,⟨⟨⟨(R u8 (R u7 Z360 7) 8),Z7721,(R u8 (R u7 Z360 7) 8),(R u8 (R u7 Z360 7) 8)⟩,(R u8 Z2031 8),Z3314,Z6791⟩,⟨(R u78 Z804 78),Z2430,Z3726,Z7245⟩,⟨(R Z1252 u72 72),(R u37 (R u21 Z2716 21) 37),Z5039,(R Z7382 u108 108)⟩,⟨Z1653,(R u121 Z2945 121),Z6224,Z7536⟩⟩,⟨⟨⟨(R u91 Z546 91),Z7789,(R u91 Z546 91),(R u91 Z546 91)⟩,Z2207,Z3415,(R Z6831 u104 104)⟩,⟨(R u86 Z922 86),Z2448,Z3813,Z7281⟩,⟨(R u91 Z1385 91),(R Z2800 u102 102),Z5527,Z7408⟩,⟨Z1799,(R u52 Z3069 52),(R Z6370 u104 104),(R Z7635 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97),(R Z7668 u108 108),(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97),(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97)⟩,(R u37 Z1879 37),Z3196,(R Z6606 u104 104)⟩,⟨⟨(R (R Z642 u5 5) u14 14),Z7835,(R (R Z642 u5 5) u14 14),(R (R Z642 u5 5) u14 14)⟩,(R u37 Z2278 37),Z3522,(R Z7180 u104 104)⟩,⟨(R (R u21 (R Z1067 u5 5) 21) u22 22),(R u98 Z2584 98),Z4227,Z7332⟩,⟨Z1496,Z2867,Z5736,Z7458⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u72 72),(R Z7706 u104 104),(R (R Z188 u66 66) u72 72),(R (R Z188 u66 66) u72 72)⟩,(R u37 Z1961 37),Z3265,Z6770⟩,⟨Z728,(R Z2354 u14 14),Z3661,(R Z7230 u104 104)⟩,⟨(R (R Z1195 u71 71) u85 85),(R u52 Z2652 52),Z4999,Z7367⟩,⟨(R u91 Z1592 91),(R u121 Z2931 121),Z5854,Z7506⟩⟩,⟨⟨⟨(R u8 Z371 8),(R (R Z7769 u104 104) u108 108),(R u8 Z371 8),(R u8 Z371 8)⟩,(R u121 Z2096 121),Z3319,(R Z6798 u104 104)⟩,⟨Z830,Z2434,Z3743,Z7262⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z2748 u85 85),Z5240,Z7387⟩,⟨(R u37 (R u1 Z1672 1) 37),(R u121 Z2976 121),(R Z6262 u104 104),(R Z7543 u104 104)⟩⟩,⟨⟨⟨(R u91 Z558 91),(R (R Z7800 u104 104) u108 108),(R u91 Z558 91),(R u91 Z558 91)⟩,(R Z2220 u108 108),Z3441,Z6837⟩,⟨(R u91 Z970 91),Z2464,Z3820,Z7290⟩,⟨(R u91 Z1390 91),Z2829,Z5594,(R Z7426 u104 104)⟩,⟨(R Z1814 u97 97),(R (R Z3102 u108 108) u116 116),Z6458,Z7640⟩⟩⟩,⟨⟨⟨⟨Z88,Z7673,Z88,Z88⟩,(R u37 Z1885 37),Z3208,Z6655⟩,⟨(R u78 (R u70 Z702 70) 78),(R u101 Z2307 101),Z3579,Z7190⟩,⟨(R u86 (R u70 Z1138 70) 86),(R u52 Z2597 52),Z4547,Z7337⟩,⟨Z1507,Z2873,Z5793,(R Z7465 u104 104)⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u72 72),(R Z7711 u104 104),(R (R Z193 u66 66) u72 72),(R (R Z193 u66 66) u72 72)⟩,(R u37 (R u7 Z1971 7) 37),Z3278,Z6776⟩,⟨(R Z771 u71 71),(R u78 Z2374 78),Z3668,Z7235⟩,⟨(R u8 Z1207 8),(R u52 Z2660 52),Z5026,(R Z7372 u104 104)⟩,⟨Z1621,(R u121 Z2936 121),Z5982,(R Z7515 u108 108)⟩⟩,⟨⟨⟨Z455,(R Z7774 u104 104),Z455,Z455⟩,(R u98 Z2148 98),Z3326,Z6820⟩,⟨(R Z904 u22 22),Z2438,Z3749,(R Z7267 u104 104)⟩,⟨Z1358,(R Z2775 u22 22),Z5399,Z7396⟩,⟨(R (R u98 (R (R Z1760 u66 66) u97 97) 98) u102 102),(R u121 Z2981 121),Z6296,(R Z7549 u108 108)⟩⟩,⟨⟨⟨Z580,(R Z7805 u104 104),Z580,Z580⟩,Z2227,Z3447,(R Z6857 u104 104)⟩,⟨(R u91 Z980 91),(R (R Z2486 u104 104) u108 108),Z3825,Z7296⟩,⟨(R u91 Z1422 91),Z2854,Z5628,Z7431⟩,⟨Z1823,(R u121 Z3136 121),(R Z6464 u104 104),(R Z7653 u108 108)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15291 ok15291)
