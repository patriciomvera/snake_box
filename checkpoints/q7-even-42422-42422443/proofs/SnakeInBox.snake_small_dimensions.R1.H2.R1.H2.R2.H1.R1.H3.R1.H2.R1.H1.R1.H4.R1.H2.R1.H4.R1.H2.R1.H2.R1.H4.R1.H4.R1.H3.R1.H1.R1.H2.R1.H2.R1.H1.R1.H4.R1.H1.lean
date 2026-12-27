import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s43034 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16846250171) (lf 8781415872393642328084) (lf 57349)) (node (lf 1319071) (lf 3506557) (lf 1319071) (lf 1319071)) (node (lf 9224218816401005428890) (lf 1117015862219309152) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 16980353237) (lf 1035933474928508992) (lf 16980353237) (lf 16980353237))) (node (node (lf 92919001325703) (lf 70926889525345) (lf 999920074293493792) (lf 92919001325703)) (node (lf 57727112241161) (lf 1134993976845107230) (lf 57727112241161) (lf 57727112241161)) (node (lf 106115691323553) (lf 9150395792063801491480) (lf 106115691323553) (lf 106115691323553)) (node (lf 7852564517) (lf 14765416588) (lf 7852564517) (lf 7852564517))) (node (node (lf 117110136316053) (lf 3326235) (lf 129757137469488) (lf 117110136316053)) (node (lf 131403519221927) (lf 1008913530592428078) (lf 131403519221927) (lf 131403519221927)) (node (lf 1695883) (lf 1026913080728453160) (lf 1695883) (lf 1695883)) (node (lf 128108474212521) (lf 81372987424776) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 12684894363) (lf 3162439) (lf 12684894363) (lf 12684894363)) (node (lf 516153) (lf 1026927930309902400) (lf 516153) (lf 516153)) (node (lf 66526426882133) (lf 954873077803057196) (lf 66526426882133) (lf 66526426882133)) (node (lf 1859763) (lf 1153030365654286406) (lf 1859763) (lf 1859763)))) (node (node (node (lf 1204363) (lf 141304224719085) (lf 129757137240084) (lf 1204363)) (node (lf 123708011454617) (lf 837753102903230488) (lf 123708011454617) (lf 123708011454617)) (node (lf 11658900736126696718380) (lf 126453166243942) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 140202833862863) (lf 1026930673720262728) (lf 140202833862863) (lf 140202833862863))) (node (node (lf 148437157003279) (lf 141304224555201) (lf 1062958374717014052) (lf 148437157003279)) (node (lf 128104447402121) (lf 963877533915988008) (lf 128104447402121) (lf 128104447402121)) (node (lf 9445602264933595480224) (lf 954846691403137048) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 108203214782563847118798886) (lf 12013830180) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 14429708439) (lf 3424553) (lf 127556637229126) (lf 14429708439)) (node (lf 8781505959233624260750) (lf 954862086377865268) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14698586323) (lf 8265042157312772997160) (lf 14698586323) (lf 14698586323)) (node (lf 139104127639781) (lf 108860778528776) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 14832607373) (lf 3342681) (lf 14832607373) (lf 14832607373)) (node (lf 1564823) (lf 1008916280780783688) (lf 1564823) (lf 1564823)) (node (lf 66526963769369) (lf 7379508373079091216430) (lf 66526963769369) (lf 66526963769369)) (node (lf 16712114389) (lf 140753327194240) (lf 16712114389) (lf 16712114389)))) (node (node (node (lf 10000375941) (lf 70927023726687) (lf 14765211674) (lf 10000375941)) (node (lf 55528894341157) (lf 83572212760600) (lf 55528894341157) (lf 55528894341157)) (node (lf 8523358271) (lf 1144050657881211000) (lf 8523358271) (lf 8523358271)) (node (lf 53332690018337) (lf 1008923971792142422) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 11879587977) (lf 3482023) (lf 1153051257985826852) (lf 11879587977)) (node (lf 1400875) (lf 107214463729708) (lf 1400875) (lf 1400875)) (node (lf 118211393167559) (lf 963857187447603230) (lf 118211393167559) (lf 118211393167559)) (node (lf 62129454243941) (lf 14496981080) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 84628054252200188107194376) (lf 3391797) (lf 140751984918616) (lf 84628054252200188107194376)) (node (lf 11216124835161333678120) (lf 1144013270727770164) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 121510599237781) (lf 8486529186987256873000) (lf 121510599237781) (lf 121510599237781)) (node (lf 140203773452463) (lf 1152999579328708622) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 52228882915343) (lf 3408231) (lf 52228882915343) (lf 52228882915343)) (node (lf 8120639513) (lf 1008922877850550356) (lf 8120639513) (lf 8120639513)) (node (lf 123709622493337) (lf 9371810779537410097204) (lf 123709622493337) (lf 123709622493337)) (node (lf 2023639) (lf 8560054940210190172174) (lf 2023639) (lf 2023639)))) (node (node (node (lf 11208351879) (lf 9445881518900173848766) (lf 8560054950105794822176) (lf 11208351879)) (node (lf 1026919682362613892) (lf 864777999202385950) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 17114325151) (lf 756688307798474776) (lf 17114325151) (lf 17114325151)) (node (lf 1153045214564942040) (lf 666607519627640840) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 14161240211) (lf 3178773) (lf 129757137420330) (lf 14161240211)) (node (lf 33538393350181) (lf 13087146028) (lf 33538393350181) (lf 33538393350181)) (node (lf 7047159881) (lf 8265006123018195828766) (lf 7047159881) (lf 7047159881)) (node (lf 66528037642313) (lf 1112516665805701208) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 7969822186296669536392) (lf 3195197) (lf 129757137797208) (lf 7969822186296669536392)) (node (lf 93089501971846011145191444) (lf 107214866874426) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 119311441748119) (lf 95665028186156) (lf 119311441748119) (lf 119311441748119)) (node (lf 958547) (lf 972867688861466660) (lf 958547) (lf 958547))) (node (node (lf 8191075032088930599054) (lf 3391859) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 67624059232299) (lf 1026938375871692886) (lf 67624059232299) (lf 67624059232299)) (node (lf 16846135515) (lf 9298023806540972556346) (lf 16846135515) (lf 16846135515)) (node (lf 9445854497302812360920) (lf 5903651739295679725588) (lf 9445854497302812360920) (lf 9445854497302812360920))))) (node (node (node (node (lf 286727) (lf 1711438235534573684) (lf 108861583835156) (lf 286727)) (node (lf 106113677910169) (lf 3408255) (lf 106113677910169) (lf 106113677910169)) (node (lf 35738222026797) (lf 1144037459983581280) (lf 35738222026797) (lf 35738222026797)) (node (lf 53332690001951) (lf 9298276011418640646208) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 13490266249) (lf 70926621089857) (lf 6936741473815424745508) (lf 13490266249)) (node (lf 57727112224777) (lf 107213658357800) (lf 57727112224777) (lf 57727112224777)) (node (lf 106115557171361) (lf 8265006119719660945432) (lf 106115557171361) (lf 106115557171361)) (node (lf 134706081112293) (lf 12013649934) (lf 134706081112293) (lf 134706081112293))) (node (node (lf 7822230218758660702340) (lf 3522847) (lf 108864268189756) (lf 7822230218758660702340)) (node (lf 96218744414351) (lf 107214061568046) (lf 96218744414351) (lf 96218744414351)) (node (lf 1794187) (lf 8412499016312405999656) (lf 1794187) (lf 1794187)) (node (lf 1049465172316979368) (lf 84671522357256) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 12684845197) (lf 3342663) (lf 12684845197) (lf 12684845197)) (node (lf 516135) (lf 107215269527616) (lf 516135) (lf 516135)) (node (lf 53332287348761) (lf 1117002666804314156) (lf 53332287348761) (lf 53332287348761)) (node (lf 8389599349) (lf 15570403432) (lf 8389599349) (lf 8389599349)))) (node (node (node (lf 1597587) (lf 141304224653501) (lf 8191075029336124031002) (lf 1597587)) (node (lf 11208532131) (lf 900803497686532120) (lf 11208532131) (lf 11208532131)) (node (lf 12685107381) (lf 1135033559263707238) (lf 12685107381) (lf 12685107381)) (node (lf 140202699612319) (lf 9150620998433449492552) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 13892837519) (lf 9482770506747171569856) (lf 127554355527716) (lf 13892837519)) (node (lf 101716168319113) (lf 1026927928699289640) (lf 101716168319113) (lf 101716168319113)) (node (lf 1728707) (lf 8486511163792654336024) (lf 1728707) (lf 1728707)) (node (lf 131407277777095) (lf 16577282090) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 18143619768329) (lf 3195179) (lf 9445705852119044259910) (lf 18143619768329)) (node (lf 62125695688749) (lf 1008905281906409524) (lf 62125695688749) (lf 62125695688749)) (node (lf 14698569875) (lf 9150485872852442087464) (lf 14698569875) (lf 14698569875)) (node (lf 138554371817700) (lf 14765064200) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 990895282853200012) (lf 3277151) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 2023575) (lf 1035937878545055816) (lf 2023575) (lf 2023575)) (node (lf 123709622509781) (lf 9150449847353957941294) (lf 123709622509781) (lf 123709622509781)) (node (lf 16980549813) (lf 8559955861018387841038) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 1006706695) (lf 115457138711701987074490430) (lf 130852219371546) (lf 1006706695)) (node (lf 88255274414894044026257412) (lf 1134990678310223896) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4228243487) (lf 711652306961285144) (lf 4228243487) (lf 4228243487)) (node (lf 12987084341976450662432) (lf 1144037459111051360) (lf 12987084341976450662432) (lf 12987084341976450662432))) (node (node (lf 96767761825932) (lf 3178761) (lf 103365502009386) (lf 96767761825932)) (node (lf 1342104577880981547) (lf 107215269134380) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 8486466157489772093634) (lf 1144001175226777630) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 66528037642343) (lf 1802359) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 119307817394327) (lf 3522869) (lf 15973711982) (lf 119307817394327)) (node (lf 12953460911) (lf 900822189384204346) (lf 12953460911) (lf 12953460911)) (node (lf 990910679573217428) (lf 9150620980841263448104) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 1144045712696787118) (lf 10335911962) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 86441664369572614550765582) (lf 3309929) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 16711622837) (lf 1035944475614822484) (lf 16711622837) (lf 16711622837)) (node (lf 136904298930377) (lf 9371900851529957670964) (lf 136904298930377) (lf 136904298930377)) (node (lf 113643749955258445950943288) (lf 108861181181966) (lf 113643749955258445950943288) (lf 113643749955258445950943288)))) (node (node (node (lf 7305658333200028598407) (lf 70927023841393) (lf 8191201133424225517600) (lf 7305658333200028598407)) (node (lf 6912598055) (lf 954870333990141982) (lf 6912598055) (lf 6912598055)) (node (lf 35738221944865) (lf 864774695634173976) (lf 35738221944865) (lf 35738221944865)) (node (lf 1153045214430691488) (lf 12013600776) (lf 1153045214430691488) (lf 1153045214430691488))) (node (node (lf 46732801155093) (lf 3293461) (lf 103365904662576) (lf 46732801155093)) (node (lf 34637904994319) (lf 138551552344108) (lf 34637904994319) (lf 34637904994319)) (node (lf 128107668906183) (lf 900806794409476126) (lf 128107668906183) (lf 128107668906183)) (node (lf 108807751488355205487820872) (lf 129757942186035) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 1270046982769172498) (lf 3350935) (lf 129757272047710) (lf 1270046982769172498)) (node (lf 93091568025196665124454420) (lf 1135014320964337722) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 122609976631495) (lf 954862082686615596) (lf 122609976631495) (lf 122609976631495)) (node (lf 2023669) (lf 129753781731370) (lf 2023669) (lf 2023669))) (node (node (lf 8191210140077751713934) (lf 3408249) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 94905178124558541550665770) (lf 117660831318102) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14967070875) (lf 8265042170506912530496) (lf 14967070875) (lf 14967070875)) (node (lf 9445854497302006923448) (lf 6051252713483388846100) (lf 9445854497302006923448) (lf 9445854497302006923448))))) (node (node (node (node (lf 1138821) (lf 1711436586065756220) (lf 122055723565076) (lf 1138821)) (node (lf 1319065) (lf 3539327) (lf 1319065) (lf 1319065)) (node (lf 68723570860077) (lf 125353654616164) (lf 68723570860077) (lf 68723570860077)) (node (lf 1576329145255452702) (lf 8265105225299742343240) (lf 1576329145255452702) (lf 1576329145255452702))) (node (node (lf 1171595) (lf 141304359002361) (lf 7305703376888051138596) (lf 1171595)) (node (lf 89464347790445215167578120) (lf 878304193193394216) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 141300197728417) (lf 8265042148516679974936) (lf 141300197728417) (lf 141300197728417)) (node (lf 1099008067021611234) (lf 16577101844) (lf 1099008067021611234) (lf 1099008067021611234))) (node (node (lf 5838725143) (lf 3277089) (lf 122058407919676) (lf 5838725143)) (node (lf 131403384971407) (lf 1135014320159031342) (lf 131403384971407) (lf 131403384971407)) (node (lf 16040714439) (lf 7379535391378320605224) (lf 16040714439) (lf 16040714439)) (node (lf 15906726115) (lf 8191093033839028895752) (lf 15906726115) (lf 15906726115))) (node (node (lf 12684894357) (lf 3359063) (lf 12684894357) (lf 12684894357)) (node (lf 1564857) (lf 1135014321366990912) (lf 1564857) (lf 1564857)) (node (lf 53332287332425) (lf 1008923970718318636) (lf 53332287332425) (lf 53332287332425)) (node (lf 8389566565) (lf 120960775716952) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 2483101701) (lf 139104127525053) (lf 6494019610548032061466) (lf 2483101701)) (node (lf 15235080355) (lf 963853892469833752) (lf 15235080355) (lf 15235080355)) (node (lf 139101174472885) (lf 136352529055856) (lf 139101174472885) (lf 139101174472885)) (node (lf 9371954918371161194702) (lf 1144024264971518024) (lf 9371954918371161194702) (lf 9371954918371161194702))) (node (node (lf 10805698701) (lf 3162371) (lf 8191327236412815376420) (lf 10805698701)) (node (lf 128104984289417) (lf 1116985075893731368) (lf 128104984289417) (lf 128104984289417)) (node (lf 6778691657) (lf 756691601769955358) (lf 6778691657) (lf 6778691657)) (node (lf 127008828350631) (lf 1112519961656279088) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 48930482233365) (lf 3326251) (lf 8560289158177139441734) (lf 48930482233365)) (node (lf 35737416605737) (lf 1035926879670681652) (lf 35737416605737) (lf 35737416605737)) (node (lf 7852466261) (lf 8265096200508301541416) (lf 7852466261) (lf 7852466261)) (node (lf 62129856897071) (lf 130851011411976) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 18144022454287) (lf 3440993) (lf 18144022454287) (lf 18144022454287)) (node (lf 3825639465) (lf 1117002671837872200) (lf 3825639465) (lf 3825639465)) (node (lf 123709622509769) (lf 1144009971320356910) (lf 123709622509769) (lf 123709622509769)) (node (lf 9298276040562678857908) (lf 7969714093854136991758) (lf 9298276040562678857908) (lf 9298276040562678857908)))) (node (node (node (lf 1543626759) (lf 141304358887615) (lf 9445732849527552720922) (lf 1543626759)) (node (lf 125906229469349) (lf 878294296917508126) (lf 125906229469349) (lf 125906229469349)) (node (lf 12953575599) (lf 8412426949922274918424) (lf 12953575599) (lf 12953575599)) (node (lf 123710025212065) (lf 1117018059967430756) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 1543675923) (lf 3293449) (lf 118758665027626) (lf 1543675923)) (node (lf 837765199679471754) (lf 116561319460908) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 8486466157489704943750) (lf 7084360459103108497438) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66527500754985) (lf 15570722920) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 119309428007061) (lf 3473719) (lf 130856782774366) (lf 119309428007061)) (node (lf 483379) (lf 963872584167505978) (lf 483379) (lf 483379)) (node (lf 1098999269854716052) (lf 9372080988917983051816) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 62129856913457) (lf 846764700271607840) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 87421577519247) (lf 3309935) (lf 87421577519247) (lf 87421577519247)) (node (lf 12416524441) (lf 1117009268907638868) (lf 12416524441) (lf 12416524441)) (node (lf 9150593986187843240136) (lf 9371972909123995729972) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 141303956283625) (lf 122055320911886) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 9740061028098481635332) (lf 70927023808609) (lf 14765260832) (lf 9740061028098481635332)) (node (lf 15503532199) (lf 1008913529518686238) (lf 15503532199) (lf 15503532199)) (node (lf 96716463925156082222497824) (lf 1134990677302935576) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 15369789603) (lf 98417700339754) (lf 15369789603) (lf 15369789603))) (node (node (lf 10182981059645083369476) (lf 3424537) (lf 122057602613296) (lf 10182981059645083369476)) (node (lf 61026049777679) (lf 878300895061114926) (lf 61026049777679) (lf 61026049777679)) (node (lf 127557845983430) (lf 9150593953745941037086) (lf 127557845983430) (lf 127557845983430)) (node (lf 136904835916005) (lf 738667313829806088) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1270046982769172498) (lf 3506497) (lf 1071986469256413288) (lf 1270046982769172498)) (node (lf 103915996881045) (lf 900827140743299136) (lf 103915996881045) (lf 103915996881045)) (node (lf 9076798002144061571270) (lf 900822184887795756) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2007219) (lf 129754184384560) (lf 2007219) (lf 2007219))) (node (node (lf 53330676293663) (lf 3506553) (lf 53330676293663) (lf 53330676293663)) (node (lf 138001528627387) (lf 1135024766928781398) (lf 138001528627387) (lf 138001528627387)) (node (lf 139103322218715) (lf 954868681635692608) (lf 139103322218715) (lf 139103322218715)) (node (lf 8523833403) (lf 7969732111551181389844) (lf 8523833403) (lf 8523833403))))) (node (node (node (node (lf 1138823) (lf 141304224768189) (lf 140747421515796) (lf 1138823)) (node (lf 1843361) (lf 83572212203544) (lf 1843361) (lf 1843361)) (node (lf 68723570810925) (lf 1135032459752079460) (lf 68723570810925) (lf 68723570810925)) (node (lf 123710025195679) (lf 1008916275210747976) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 1171471) (lf 141304358969537) (lf 103365099356196) (lf 1171471)) (node (lf 97318121824421) (lf 900827139132686376) (lf 97318121824421) (lf 97318121824421)) (node (lf 141300197630113) (lf 9298059816646293913624) (lf 141300197630113) (lf 141300197630113)) (node (lf 1099008067021611172) (lf 16577151002) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 14429659287) (lf 3260709) (lf 140750105870396) (lf 14429659287)) (node (lf 8781505959783715651750) (lf 864790093830291508) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16040714383) (lf 8265006128515753967656) (lf 16040714383) (lf 16040714383)) (node (lf 16846282987) (lf 8191120055436793167880) (lf 16846282987) (lf 16846282987))) (node (node (lf 14832607393) (lf 3490135) (lf 14832607393) (lf 14832607393)) (node (lf 1564851) (lf 954873085252239432) (lf 1564851) (lf 1564851)) (node (lf 48933972287513) (lf 1144037459110920236) (lf 48933972287513) (lf 48933972287513)) (node (lf 7852564533) (lf 140752253452416) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 303109) (lf 9445872513899808129212) (lf 103364428267546) (lf 303109)) (node (lf 29139809902627) (lf 1026904287253135384) (lf 29139809902627) (lf 29139809902627)) (node (lf 1564735) (lf 139651063988336) (lf 1564735) (lf 1564735)) (node (lf 9371954918370892693662) (lf 8265105231896812109908) (lf 9371954918370892693662) (lf 9371954918370892693662))) (node (node (lf 11879587983) (lf 3293443) (lf 129757137371172) (lf 11879587983)) (node (lf 8560081976655523119240) (lf 1144006673658003496) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 56630687899719) (lf 783713199668428830) (lf 56630687899719) (lf 56630687899719)) (node (lf 9076843046387410583718) (lf 1112516663926652988) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 84628054144109948558278664) (lf 3211569) (lf 122060286967896) (lf 84628054144109948558278664)) (node (lf 11215908654132681343016) (lf 1116991672963498036) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 121510599237843) (lf 1008898683024703528) (lf 121510599237843) (lf 121510599237843)) (node (lf 1648386740367253550) (lf 1071986462813962248) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 34636831121423) (lf 3375461) (lf 34636831121423) (lf 34636831121423)) (node (lf 4362543129) (lf 1144024269602144328) (lf 4362543129) (lf 4362543129)) (node (lf 119311441666201) (lf 7896071253637961613364) (lf 119311441666201) (lf 119311441666201)) (node (lf 974935) (lf 7969732108252646506510) (lf 974935) (lf 974935)))) (node (node (node (lf 10134560903) (lf 140203773386943) (lf 8560027928508030550048) (lf 10134560903)) (node (lf 1026919682362613922) (lf 810734803673841694) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 12819325087) (lf 6641584554839210524696) (lf 12819325087) (lf 12819325087)) (node (lf 141302345474265) (lf 1135043453861691504) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 10403094675) (lf 3244303) (lf 15839084586) (lf 10403094675)) (node (lf 8633913991695749628042) (lf 123158389325868) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 4899528713) (lf 7379535385880762466334) (lf 4899528713) (lf 4899528713)) (node (lf 62129454227497) (lf 16577839214) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 119309428007049) (lf 3391803) (lf 140753058660456) (lf 119309428007049)) (node (lf 1466515) (lf 1026922978950807610) (lf 1466515) (lf 1466515)) (node (lf 103367511405016791359471638) (lf 900815587817930796) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 13577380161132323209264) (lf 1071944681640542240) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 122608365592731) (lf 3457393) (lf 122608365592731) (lf 122608365592731)) (node (lf 1531963) (lf 1144030866671910996) (lf 1531963) (lf 1531963)) (node (lf 9150593986187843141784) (lf 9372080995515052818484) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 136905641107641) (lf 140747018862606) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 9740205152083657170950) (lf 70927023611969) (lf 130852622024736) (lf 9740205152083657170950)) (node (lf 15503581351) (lf 86870747643934) (lf 15503581351) (lf 15503581351)) (node (lf 96718788228421268019740704) (lf 9150368770466037219352) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 8634112179769926238370) (lf 1146931) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 14295408787) (lf 3195163) (lf 140749300564016) (lf 14295408787)) (node (lf 105015240155307) (lf 900827139535339566) (lf 105015240155307) (lf 105015240155307)) (node (lf 127557845983368) (lf 810740295393443880) (lf 127557845983368) (lf 127557845983368)) (node (lf 136904835915945) (lf 78074452492296) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 120409073901723) (lf 3195205) (lf 120409073901723) (lf 120409073901723)) (node (lf 9002857885867424759972) (lf 963877535526600768) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9076798001593970114710) (lf 1008911876090232876) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056419) (lf 13288702022) (lf 2056419) (lf 2056419))) (node (node (lf 10625756967207516225560) (lf 3375485) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 138001260044443) (lf 1026943873429831776) (lf 138001260044443) (lf 138001260044443)) (node (lf 16980353243) (lf 9150593972437638709312) (lf 16980353243) (lf 16980353243)) (node (lf 16980598971) (lf 8781388850795878055956) (lf 16980598971) (lf 16980598971)))))) (node (node (node (node (node (lf 155653) (lf 16846119099) (lf 96766955749396) (lf 155653)) (node (lf 12953329823) (lf 3539325) (lf 12953329823) (lf 12953329823)) (node (lf 9224227823600260169882) (lf 1117015865977405536) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1135030266232520916) (lf 1116998268758130752) (lf 1135030266232520916) (lf 1135030266232520916))) (node (node (lf 92919001325701) (lf 70926889525313) (lf 129757137338400) (lf 92919001325701)) (node (lf 26940786647049) (lf 1135014319085289502) (lf 26940786647049) (lf 26940786647049)) (node (lf 141300197744817) (lf 9371756720948718764056) (lf 141300197744817) (lf 141300197744817)) (node (lf 13134604255219359170596) (lf 127555362455656) (lf 13134604255219359170596) (lf 13134604255219359170596))) (node (node (lf 14295408773) (lf 3359007) (lf 8560289146082511536176) (lf 14295408773)) (node (lf 105015240155279) (lf 1026916381881040942) (lf 105015240155279) (lf 105015240155279)) (node (lf 1794243) (lf 1035920280117411880) (lf 1794243) (lf 1794243)) (node (lf 136904835670185) (lf 990873291008933896) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 14832378011) (lf 3211591) (lf 14832378011) (lf 14832378011)) (node (lf 466983) (lf 1035933476740448320) (lf 466983) (lf 466983)) (node (lf 48934106603545) (lf 963880277192015916) (lf 48934106603545) (lf 48934106603545)) (node (lf 1728691) (lf 14496661592) (lf 1728691) (lf 1728691)))) (node (node (node (lf 1335435) (lf 141304224719069) (lf 8560289130689348747284) (lf 1335435)) (node (lf 15101075617) (lf 878304192119652376) (lf 15101075617) (lf 15101075617)) (node (lf 106115557187765) (lf 126456924340326) (lf 106115557187765) (lf 106115557187765)) (node (lf 140202833862815) (lf 9150611991234194735176) (lf 140202833862815) (lf 140202833862815))) (node (node (lf 1215997190170861574) (lf 141303956119745) (lf 118758262374436) (lf 1215997190170861574)) (node (lf 101716705222821) (lf 1008898684836642856) (lf 101716705222821) (lf 101716705222821)) (node (lf 9445602264933327044768) (lf 9150539907251877609496) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 108203214782563847118569510) (lf 129754385907748) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 14429642887) (lf 3457321) (lf 15839313990) (lf 14429642887)) (node (lf 1450033) (lf 954870335466537012) (lf 1450033) (lf 1450033)) (node (lf 14295916691) (lf 8412616109902717845544) (lf 14295916691) (lf 14295916691)) (node (lf 138554371817700) (lf 8560181037701221892104) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 846764701211852940) (lf 3162463) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 2023615) (lf 1026930675532202056) (lf 2023615) (lf 2023615)) (node (lf 66526426767385) (lf 7822284274044454305838) (lf 66526426767385) (lf 66526426767385)) (node (lf 16712114357) (lf 5903624714399380570126) (lf 16712114357) (lf 16712114357)))) (node (node (node (lf 11074117765) (lf 70927023726655) (lf 122056126218266) (lf 11074117765)) (node (lf 88253503491431971867082756) (lf 107212585173016) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4228341807) (lf 1144052853146370172) (lf 4228341807) (lf 4228341807)) (node (lf 70925010329633) (lf 9150593984532266614870) (lf 70925010329633) (lf 70925010329633))) (node (node (lf 792721504878035080) (lf 3514795) (lf 96768432144426) (lf 792721504878035080)) (node (lf 32438747504683) (lf 102263909990444) (lf 32438747504683) (lf 32438747504683)) (node (lf 127008023060679) (lf 1008893184392396830) (lf 127008023060679) (lf 127008023060679)) (node (lf 66527500755045) (lf 16577658968) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 84122774184073) (lf 3424565) (lf 14899970142) (lf 84122774184073)) (node (lf 11216124835161333661736) (lf 1144021519816441908) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 134704738771093) (lf 1026913081534218280) (lf 134704738771093) (lf 134704738771093)) (node (lf 1144045712696983758) (lf 9933258772) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 52231030431771) (lf 3424615) (lf 52231030431771) (lf 52231030431771)) (node (lf 12953526453) (lf 1026937272601968724) (lf 12953526453) (lf 12953526453)) (node (lf 136903762026697) (lf 8486403092794760036404) (lf 136903762026697) (lf 136903762026697)) (node (lf 2039929) (lf 96766553096206) (lf 2039929) (lf 2039929)))) (node (node (node (lf 13355835527) (lf 9408965512754617893054) (lf 96767761055776) (lf 13355835527)) (node (lf 1368103) (lf 878307491057238046) (lf 1368103) (lf 1368103)) (node (lf 1581121) (lf 783709901133545496) (lf 1581121) (lf 1581121)) (node (lf 1013431976714764448) (lf 806229004821676040) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 7748434236364146507923) (lf 3195157) (lf 1062977066817617962) (lf 7748434236364146507923)) (node (lf 1433647) (lf 136348770959404) (lf 1433647) (lf 1433647)) (node (lf 5973286921) (lf 9150449838557864919070) (lf 5973286921) (lf 5973286921)) (node (lf 66528037642281) (lf 15839494195) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 7969822190145161576584) (lf 3244349) (lf 1062971572346404952) (lf 7969822190145161576584)) (node (lf 93091568025198314593337380) (lf 1116994971498381370) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 122610110881991) (lf 837768490630152236) (lf 122610110881991) (lf 122610110881991)) (node (lf 1007715) (lf 129753379078180) (lf 1007715) (lf 1007715))) (node (node (lf 8191210140627843104918) (lf 3424627) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 67624059232283) (lf 1035945571368353878) (lf 67624059232283) (lf 67624059232283)) (node (lf 14832853147) (lf 8486403096093294919738) (lf 14832853147) (lf 14832853147)) (node (lf 9445854497302812360888) (lf 84672327663636) (lf 9445854497302812360888) (lf 9445854497302812360888))))) (node (node (node (node (lf 286739) (lf 14020102025499227619388) (lf 990900779605344276) (lf 286739)) (node (lf 123705863954585) (lf 3441023) (lf 123705863954585) (lf 123705863954585)) (node (lf 68723839311931) (lf 1144037463741677664) (lf 68723839311931) (lf 68723839311931)) (node (lf 69825498701855) (lf 9372062987713613070400) (lf 69825498701855) (lf 69825498701855))) (node (node (lf 110512261243017) (lf 70926620958785) (lf 93469494558756) (lf 110512261243017)) (node (lf 31339370061833) (lf 878297596123529256) (lf 31339370061833) (lf 31339370061833)) (node (lf 141300197728441) (lf 9150449835259330035736) (lf 141300197728441) (lf 141300197728441)) (node (lf 130307766132901) (lf 16577052686) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 1237015) (lf 3178785) (lf 8560181066288524214332) (lf 1237015)) (node (lf 131403384971431) (lf 1116988374428614702) (lf 131403384971431) (lf 131403384971431)) (node (lf 1925259) (lf 7379508369780556333096) (lf 1925259) (lf 1925259)) (node (lf 1117020816129196200) (lf 87970057289736) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 14832328845) (lf 3391829) (lf 14832328845) (lf 14832328845)) (node (lf 516119) (lf 1116998270033264704) (lf 516119) (lf 516119)) (node (lf 66526426882121) (lf 1144024264971190316) (lf 66526426882121) (lf 66526426882121)) (node (lf 8121131109) (lf 1933452) (lf 8121131109) (lf 8121131109)))) (node (node (node (lf 1597603) (lf 139104664527069) (lf 90170288537626) (lf 1597603)) (node (lf 11476967587) (lf 900827138058944536) (lf 11476967587) (lf 11476967587)) (node (lf 139100906021045) (lf 1135033563021803622) (lf 139100906021045) (lf 139100906021045)) (node (lf 140202699579599) (lf 9371981927318366765128) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 13892968591) (lf 1157564759124213952) (lf 15839035428) (lf 13892968591)) (node (lf 128105521160357) (lf 1035935127954047016) (lf 128105521160357) (lf 128105521160357)) (node (lf 1859779) (lf 1008889886931681304) (lf 1859779) (lf 1859779)) (node (lf 131407277777063) (lf 12013928496) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 48929945346057) (lf 3244331) (lf 1044956073117417542) (lf 48929945346057)) (node (lf 35737416622121) (lf 1008913530995081268) (lf 35737416622121) (lf 35737416622121)) (node (lf 8043744303020015894674) (lf 9298059825442386935848) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16913375460) (lf 122054918258696) (lf 16913375460) (lf 16913375460))) (node (node (lf 990895282450497676) (lf 3318163) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 9076653869361316282518) (lf 109960491827272) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 119311441764553) (lf 7822320302841473335342) (lf 119311441764553) (lf 119311441764553)) (node (lf 16443547861) (lf 84671925010446) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 1543577607) (lf 141304358985967) (lf 140747824168986) (lf 1543577607)) (node (lf 88255274414894044227608580) (lf 1135014318682636312) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 8523341871) (lf 6641539518842936737816) (lf 8523341871) (lf 8523341871)) (node (lf 1585337444088872992) (lf 9372063005305799114848) (lf 1585337444088872992) (lf 1585337444088872992))) (node (node (lf 96767761825928) (lf 3211529) (lf 1062952877561446442) (lf 96767761825928)) (node (lf 1342104577746755618) (lf 109960491499564) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 7896134315035445444742) (lf 8486285987109820284958) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 62129454243913) (lf 2023644) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 119307280507017) (lf 3359031) (lf 17181671552) (lf 119307280507017)) (node (lf 12953460905) (lf 900827140340645946) (lf 12953460905) (lf 12953460905)) (node (lf 9003002018649834406036) (lf 1116985074618597416) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1144045712428351662) (lf 129752707989530) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 122606352326807) (lf 3211631) (lf 122606352326807) (lf 122606352326807)) (node (lf 12953526441) (lf 116557561593940) (lf 12953526441) (lf 12953526441)) (node (lf 123709622395033) (lf 1008905280094470196) (lf 123709622395033) (lf 123709622395033)) (node (lf 113643749955258445950812216) (lf 8560181040999756775438) (lf 113643749955258445950812216) (lf 113643749955258445950812216)))) (node (node (node (lf 1122313) (lf 70927023841377) (lf 108862389141536) (lf 1122313)) (node (lf 11342766243) (lf 963857191004717086) (lf 11342766243) (lf 11342766243)) (node (lf 70922862567473) (lf 954846689523761176) (lf 70922862567473) (lf 70922862567473)) (node (lf 1859683) (lf 16577003528) (lf 1859683) (lf 1859683))) (node (node (lf 10182836929063844724740) (lf 3326229) (lf 108863462883376) (lf 10182836929063844724740)) (node (lf 61026184060943) (lf 139647305891884) (lf 61026184060943) (lf 61026184060943)) (node (lf 119310502125705) (lf 9298059819944828796958) (lf 119310502125705) (lf 119310502125705)) (node (lf 108807456308923179341512744) (lf 129757942308968) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 155033153003538) (lf 3375425) (lf 129757943136360) (lf 155033153003538)) (node (lf 103916265447589) (lf 1144016569262653498) (lf 103916265447589) (lf 103916265447589)) (node (lf 122609976631447) (lf 1135006070465789996) (lf 122609976631447) (lf 122609976631447)) (node (lf 2056437) (lf 1153014972491497514) (lf 2056437) (lf 2056437))) (node (node (lf 1318945) (lf 3424633) (lf 1318945) (lf 1318945)) (node (lf 94905178124558541550665754) (lf 1117010364661170262) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14698569883) (lf 900825486107148352) (lf 14698569883) (lf 14698569883)) (node (lf 2056315) (lf 87970862596116) (lf 2056315) (lf 2056315))))) (node (node (node (node (lf 1204357) (lf 1711438235534524476) (lf 127553281785876) (lf 1204357)) (node (lf 12953329817) (lf 3178881) (lf 12953329817) (lf 12953329817)) (node (lf 35738221977645) (lf 125357412712548) (lf 35738221977645) (lf 35738221977645)) (node (lf 1576329145188270110) (lf 9150548940839411433544) (lf 1576329145188270110) (lf 1576329145188270110))) (node (node (lf 1269899) (lf 141304359002337) (lf 96768029491236) (lf 1269899)) (node (lf 89464347826474012186542088) (lf 864783496760524840) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 106115288670369) (lf 8412616101106624823320) (lf 106115288670369) (lf 106115288670369)) (node (lf 1062977070778040484) (lf 120958292754452) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 10268893331) (lf 3178789) (lf 127555966140476) (lf 10268893331)) (node (lf 131403384938639) (lf 1144009972192886830) (lf 131403384938639) (lf 131403384938639)) (node (lf 13893165199) (lf 8264979106917989695528) (lf 13893165199) (lf 13893165199)) (node (lf 16846266603) (lf 8560027915313891016712) (lf 16846266603) (lf 16846266603))) (node (node (lf 14832378005) (lf 3408215) (lf 14832378005) (lf 14832378005)) (node (lf 1515687) (lf 1144019867797536832) (lf 1515687) (lf 1515687)) (node (lf 66526963769429) (lf 1144031961552699436) (lf 66526963769429) (lf 66526963769429)) (node (lf 8389566549) (lf 129756868739160) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 73733) (lf 9445872513900345131228) (lf 93468823470106) (lf 73733)) (node (lf 15235113123) (lf 963877532842246168) (lf 15235113123) (lf 15235113123)) (node (lf 16980123837) (lf 138547794247792) (lf 16980123837) (lf 16980123837)) (node (lf 8265145767599913156766) (lf 9298276015816687157320) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 11879440525) (lf 3195139) (lf 1062968270321811492) (lf 11879440525)) (node (lf 128105521160329) (lf 1116999921246863400) (lf 128105521160329) (lf 128105521160329)) (node (lf 827477) (lf 7084306415907579953182) (lf 827477) (lf 827477)) (node (lf 131407143297191) (lf 1112497972228702268) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 48929945329673) (lf 3440943) (lf 9445777909713082318918) (lf 48929945329673)) (node (lf 62125695672361) (lf 1035935128759353396) (lf 62125695672361) (lf 62125695672361)) (node (lf 5973385237) (lf 9150539916047970631720) (lf 5973385237) (lf 5973385237)) (node (lf 69826572574767) (lf 140746616209416) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 34636831121435) (lf 3490145) (lf 34636831121435) (lf 34636831121435)) (node (lf 3825639449) (lf 1135017066589290568) (lf 3825639449) (lf 3825639449)) (node (lf 136904298930391) (lf 7084387492795500675124) (lf 136904298930391) (lf 136904298930391)) (node (lf 991351) (lf 8560009904213916385294) (lf 991351) (lf 991351)))) (node (node (node (lf 2617368583) (lf 141304358756543) (lf 9445777885523826507802) (lf 2617368583)) (node (lf 125905424130181) (lf 107212987269150) (lf 125905424130181) (lf 125905424130181)) (node (lf 12953575583) (lf 9150296712871999160344) (lf 12953575583) (lf 12953575583)) (node (lf 141302345490649) (lf 1144039658134306916) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 1812111379) (lf 3326217) (lf 14765342762) (lf 1812111379)) (node (lf 1053937981793255562) (lf 117657073008684) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1646665) (lf 9297969747952281223198) (lf 1646665) (lf 1646665)) (node (lf 57731273269289) (lf 16577790056) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 101715631349897) (lf 3506487) (lf 140752387571806) (lf 101715631349897)) (node (lf 1482931) (lf 963877535123947578) (lf 1482931) (lf 1482931)) (node (lf 1761367) (lf 810743593928343596) (lf 1761367) (lf 1761367)) (node (lf 70926084202545) (lf 891800696545394720) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 122606218076311) (lf 3342703) (lf 122606218076311) (lf 122606218076311)) (node (lf 16711622825) (lf 1135023663659057236) (lf 16711622825) (lf 16711622825)) (node (lf 8265118743802991411352) (lf 1116991671688364084) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 141303956283609) (lf 127552879132686) (lf 141303956283609) (lf 141303956283609)))) (node (node (node (lf 9740205143286557491204) (lf 70927023808577) (lf 122056528871456) (lf 9740205143286557491204)) (node (lf 11745419427) (lf 1026907585788018718) (lf 11745419427) (lf 11745419427)) (node (lf 96718788228421268288241712) (lf 1143997876691894296) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 15772475619) (lf 135801095684138) (lf 15772475619) (lf 15772475619))) (node (node (lf 10182981059645284720644) (lf 3473689) (lf 127555160834096) (lf 10182981059645284720644)) (node (lf 91277957943850287122169894) (lf 878304193596047406) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 118760746303624) (lf 9371954882630858309662) (lf 118760746303624) (lf 118760746303624)) (node (lf 128108608659657) (lf 9396355080) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 12550660251) (lf 3522881) (lf 1153052362329292910) (lf 12550660251)) (node (lf 134702859460773) (lf 954868683447631936) (lf 134702859460773) (lf 134702859460773)) (node (lf 9076798002144061571222) (lf 102262098051116) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056439) (lf 12617613372) (lf 2056439) (lf 2056439))) (node (node (lf 53330676293657) (lf 3539321) (lf 53330676293657) (lf 53330676293657)) (node (lf 103916399583387) (lf 1144031962425442390) (lf 103916399583387) (lf 103916399583387)) (node (lf 15101305051) (lf 9150539929242110165056) (lf 15101305051) (lf 15101305051)) (node (lf 17114833147) (lf 990882087907393556) (lf 17114833147) (lf 17114833147))))) (node (node (node (node (lf 1204359) (lf 139105067180253) (lf 990910675210141716) (lf 1204359)) (node (lf 15101075617) (lf 107212584615960) (lf 15101075617) (lf 15101075617)) (node (lf 11658630518499585720364) (lf 1135032463510175844) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 123710025162959) (lf 9150593976835685220424) (lf 123710025162959) (lf 123710025162959))) (node (node (lf 1215997190170861574) (lf 141304358772929) (lf 1062952877158793252) (lf 1215997190170861574)) (node (lf 92919941079177) (lf 954855489308098600) (lf 92919941079177) (lf 92919941079177)) (node (lf 7121298999747529801888) (lf 9371846792941266337816) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1892455) (lf 12013797408) (lf 1892455) (lf 1892455))) (node (node (lf 10671546515) (lf 3309861) (lf 118760544075846) (lf 10671546515)) (node (lf 8781442908838841073806) (lf 878307492533633076) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1071978770998018190) (lf 864783494948585512) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16040943787) (lf 96766150443016) (lf 16040943787) (lf 16040943787))) (node (node (lf 12684796045) (lf 3539287) (lf 12684796045) (lf 12684796045)) (node (lf 1466535) (lf 963880280748900424) (lf 1466535) (lf 1466535)) (node (lf 66526426865689) (lf 136347495825452) (lf 66526426865689) (lf 66526426865689)) (node (lf 7852433461) (lf 129757271392350) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 9463472261) (lf 9335178535360133824700) (lf 108861986488346) (lf 9463472261)) (node (lf 29140078370853) (lf 1026927927625547800) (lf 29140078370853) (lf 29140078370853)) (node (lf 4362592315) (lf 1135043454868357240) (lf 4362592315) (lf 4362592315)) (node (lf 9371950412022486253726) (lf 9150548947436481200212) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 10805682313) (lf 3318163) (lf 8560289139485441769508) (lf 10805682313)) (node (lf 8560118005452542083208) (lf 1144021519011135528) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1468229559387750471) (lf 810734797835304990) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 9076870068535266164902) (lf 13289021510) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 84628054252200188107210772) (lf 3244337) (lf 127557845188696) (lf 84628054252200188107210772)) (node (lf 91882494649641645491191848) (lf 1116999922052169780) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 119311307530389) (lf 9150593959243499175976) (lf 119311307530389) (lf 119311307530389)) (node (lf 140203773485287) (lf 738668413609869326) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 52229017165839) (lf 3391845) (lf 52229017165839) (lf 52229017165839)) (node (lf 8120705081) (lf 963886877818667092) (lf 8120705081) (lf 8120705081)) (node (lf 136903762043033) (lf 8265006135112823734324) (lf 136903762043033) (lf 136903762043033)) (node (lf 2040055) (lf 8191093037137563779086) (lf 2040055) (lf 2040055)))) (node (node (node (lf 11208302727) (lf 9445881521099734106334) (lf 1062939682750627872) (lf 11208302727)) (node (lf 1026913085091496068) (lf 878300893987373086) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 17114325179) (lf 7379454317788934766616) (lf 17114325179) (lf 17114325179)) (node (lf 123709890961569) (lf 1144050653250650224) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 14161191059) (lf 3260687) (lf 130853293113386) (lf 14161191059)) (node (lf 26941055131685) (lf 125353654517804) (lf 26941055131685) (lf 26941055131685)) (node (lf 57730333745223) (lf 9150422816960100646942) (lf 57730333745223) (lf 57730333745223)) (node (lf 66527500738633) (lf 17181335680) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 6789122479188201341064) (lf 3440955) (lf 15973843054) (lf 6789122479188201341064)) (node (lf 1482805) (lf 1026927929907249210) (lf 1482805) (lf 1482805)) (node (lf 103367511432038939215052822) (lf 954858784151683116) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 13577380161132323209264) (lf 1153009474933358624) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 122606218043535) (lf 3482023) (lf 122606218043535) (lf 122606218043535)) (node (lf 34638710399019) (lf 1008923973604081750) (lf 34638710399019) (lf 34638710399019)) (node (lf 9150593986187708924056) (lf 8265006138411358617658) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 141303956185305) (lf 8191327224318187470862) (lf 141303956185305) (lf 141303956185305)))) (node (node (node (lf 9740205152083657170948) (lf 70926889590897) (lf 140748226822176) (lf 9740205152083657170948)) (node (lf 15503515783) (lf 107212987826206) (lf 15503515783) (lf 15503515783)) (node (lf 96718788228420168508112928) (lf 7379508360984463310872) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 1876069) (lf 1466508) (lf 1876069) (lf 1876069))) (node (node (lf 117110136283283) (lf 3244315) (lf 8191327243009885143088) (lf 117110136283283)) (node (lf 97318524510351) (lf 954858787842981934) (lf 97318524510351) (lf 97318524510351)) (node (lf 1695939) (lf 837761893560320040) (lf 1695939) (lf 1695939)) (node (lf 128108608430249) (lf 5682263782215928414216) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 8043618172539877081226) (lf 3227973) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 9002857885867424759956) (lf 1008911878976176192) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1777753) (lf 105560632983596) (lf 1777753) (lf 1777753)) (node (lf 2056403) (lf 972886380559138886) (lf 2056403) (lf 2056403))) (node (node (lf 1297089473536073758) (lf 3391869) (lf 1297089473536073758) (lf 1297089473536073758)) (node (lf 7010609527555859234970) (lf 1035951068926492768) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 139103322218709) (lf 9371954901322555981888) (lf 139103322218709) (lf 139103322218709)) (node (lf 17114816747) (lf 93468420816916) (lf 17114816747) (lf 17114816747)))))) (node (node (node (node (node (lf 286725) (lf 9372081034554964132026) (lf 1062946279015186452) (lf 286725)) (node (lf 15100813471) (lf 3359103) (lf 15100813471) (lf 15100813471)) (node (lf 1548349) (lf 1135030260728823904) (lf 1548349) (lf 1548349)) (node (lf 1826911) (lf 1135012667536048192) (lf 1826911) (lf 1826911))) (node (node (lf 11342651529) (lf 70926889394241) (lf 1062977066146529312) (lf 11342651529)) (node (lf 57727649128485) (lf 1144001176099864606) (lf 57727649128485) (lf 57727649128485)) (node (lf 141300197744801) (lf 7379535382582227583000) (lf 141300197744801) (lf 141300197744801)) (node (lf 130307766132963) (lf 130853897338990) (lf 130307766132963) (lf 130307766132963))) (node (node (lf 14295670933) (lf 3440927) (lf 8781695110963702595632) (lf 14295670933)) (node (lf 131404458762415) (lf 1026927929101942830) (lf 131404458762415) (lf 131404458762415)) (node (lf 1925315) (lf 92366493286440) (lf 1925315) (lf 1925315)) (node (lf 1117020816129425608) (lf 8191020976244990836744) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 10403094669) (lf 3227975) (lf 10403094669) (lf 10403094669)) (node (lf 466967) (lf 1035935129564659776) (lf 466967) (lf 466967)) (node (lf 53332287348809) (lf 1026930672914726956) (lf 53332287348809) (lf 53332287348809)) (node (lf 9224480056518695862450) (lf 1802380) (lf 9224480056518695862450) (lf 9224480056518695862450)))) (node (node (node (lf 1597579) (lf 141304224719037) (lf 87971265249306) (lf 1597579)) (node (lf 1335331) (lf 864774700667502616) (lf 1335331) (lf 1335331)) (node (lf 12953559227) (lf 1117019160754192486) (lf 12953559227) (lf 12953559227)) (node (lf 140202699612375) (lf 9371972920119112007752) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 11745222791) (lf 1157564759124410592) (lf 14765293604) (lf 11745222791)) (node (lf 97318121808009) (lf 1008913530189774888) (lf 97318121808009) (lf 97318121808009)) (node (lf 9445602263833815416992) (lf 8265105198911463276568) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 131407277777123) (lf 846775147645337642) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 7895918115861830975622) (lf 3522857) (lf 140750776959046) (lf 7895918115861830975622)) (node (lf 26941189365801) (lf 963869285632622644) (lf 26941189365801) (lf 26941189365801)) (node (lf 14698602707) (lf 8486403086197690269736) (lf 14698602707) (lf 14698602707)) (node (lf 15906717924) (lf 1062958372837965832) (lf 15906717924) (lf 15906717924))) (node (node (lf 990879889287708812) (lf 3211615) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 1368215) (lf 1026930679290298440) (lf 1368215) (lf 1368215)) (node (lf 103971162662587912732344344) (lf 8265006131814288850990) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 16980549861) (lf 81373390077966) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 11074183301) (lf 115457138711704186634747966) (lf 127553684439066) (lf 11074183301)) (node (lf 88255274414894044227608610) (lf 1116976279800709144) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 4228341791) (lf 1144052856904466556) (lf 4228341791) (lf 4228341791)) (node (lf 70925010280481) (lf 1035951067114553440) (lf 70925010280481) (lf 70925010280481))) (node (node (lf 87970460827784) (lf 3547567) (lf 990888686453653546) (lf 87970460827784)) (node (lf 10994520702001000833058) (lf 107214866432044) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 127007083520135) (lf 86868935147550) (lf 127007083520135) (lf 127007083520135)) (node (lf 57731273498697) (lf 1802291) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 119307280507029) (lf 3473717) (lf 15571058792) (lf 119307280507029)) (node (lf 106114751783081) (lf 864793392365174842) (lf 106114751783081) (lf 106114751783081)) (node (lf 134705007206549) (lf 9150611973642008690728) (lf 134705007206549) (lf 134705007206549)) (node (lf 1144045712696983726) (lf 129752305336340) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 86441664234464075638292494) (lf 3457383) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 12416622761) (lf 1026937276360065108) (lf 12416622761) (lf 12416622761)) (node (lf 119311307448473) (lf 9371846808334429126708) (lf 119311307448473) (lf 119311307448473)) (node (lf 70926621024345) (lf 103363622961166) (lf 70926621024345) (lf 70926621024345)))) (node (node (node (lf 13355901063) (lf 2105473) (lf 1062946279820492832) (lf 13355901063)) (node (lf 3154452519) (lf 900827138461597726) (lf 3154452519) (lf 3154452519)) (node (lf 35738356162593) (lf 810731499300421656) (lf 35738356162593) (lf 35738356162593)) (node (lf 1153045214564941984) (lf 806237800914829320) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 1220629) (lf 3227925) (lf 9445777894319919530026) (lf 1220629)) (node (lf 26941189349391) (lf 136352529055788) (lf 26941189349391) (lf 26941189349391)) (node (lf 7047028745) (lf 9371810767442782191646) (lf 7047028745) (lf 7047028745)) (node (lf 62129453998121) (lf 15839494323) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 7969822190145161560200) (lf 3277117) (lf 1062977069904625752) (lf 7969822190145161560200)) (node (lf 93091568025198314593337364) (lf 1116999922454822970) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 122610110881943) (lf 864790088797028396) (lf 122610110881943) (lf 122610110881943)) (node (lf 1007699) (lf 846770197829746730) (lf 1007699) (lf 1007699))) (node (node (lf 8191210140627843104910) (lf 3252619) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 34638576050203) (lf 1035945575126450262) (lf 34638576050203) (lf 34638576050203)) (node (lf 14967070931) (lf 900822187572265018) (lf 14967070931) (lf 14967070931)) (node (lf 9445854497302812229816) (lf 990876590349172756) (lf 9445854497302812229816) (lf 9445854497302812229816))))) (node (node (node (node (lf 1161947396767268868) (lf 14020102025499227619388) (lf 118757188632596) (lf 1161947396767268868)) (node (lf 12953329823) (lf 3473791) (lf 12953329823) (lf 12953329823)) (node (lf 33539064504365) (lf 1035953267949748324) (lf 33539064504365) (lf 33539064504365)) (node (lf 69825364418591) (lf 9372081002112122585152) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 7379454317793297612932) (lf 70926084087873) (lf 990885387516067876) (lf 7379454317793297612932)) (node (lf 57727649128457) (lf 810740301231980584) (lf 57727649128457) (lf 57727649128457)) (node (lf 106115557105825) (lf 7822320290746845429784) (lf 106115557105825) (lf 106115557105825)) (node (lf 134705812644005) (lf 738671710735466516) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 2080579607) (lf 3211553) (lf 118759872987196) (lf 2080579607)) (node (lf 105015105904783) (lf 1116999921649516590) (lf 105015105904783) (lf 105015105904783)) (node (lf 1053962173398139018) (lf 7822230227550390878248) (lf 1053962173398139018) (lf 1053962173398139018)) (node (lf 1117020815994978472) (lf 90169080578056) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 14832607387) (lf 3424597) (lf 14832607387) (lf 14832607387)) (node (lf 93696104730989123072213014) (lf 1116999922857476160) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 48934106505241) (lf 1008922871206674476) (lf 48934106505241) (lf 48934106505241)) (node (lf 8121131093) (lf 15973056622) (lf 8121131093) (lf 8121131093)))) (node (node (node (lf 7158066364012550996100) (lf 139104664527037) (lf 990882088310046746) (lf 7158066364012550996100)) (node (lf 15235063971) (lf 954846693215076376) (lf 15235063971) (lf 15235063971)) (node (lf 16980091067) (lf 1144040762276560998) (lf 16980091067) (lf 16980091067)) (node (lf 122609976598687) (lf 1117002666804641864) (lf 122609976598687) (lf 122609976598687))) (node (node (lf 7600842271574514024582) (lf 1157564758855778496) (lf 130852890460196) (lf 7600842271574514024582)) (node (lf 128104447385737) (lf 92368305782824) (lf 128104447385737) (lf 128104447385737)) (node (lf 696393) (lf 9150593950447406153752) (lf 696393) (lf 696393)) (node (lf 128108608413863) (lf 16577331248) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 18143619751945) (lf 3260715) (lf 129757137649734) (lf 18143619751945)) (node (lf 62125695688745) (lf 1026919680415924276) (lf 62125695688745) (lf 62125695688745)) (node (lf 1744981) (lf 9371846801737359360040) (lf 1744981) (lf 1744981)) (node (lf 1957999) (lf 127552476479496) (lf 1957999) (lf 1957999))) (node (node (lf 990895282853150860) (lf 3342687) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 1515577) (lf 109964249923656) (lf 1515577) (lf 1515577)) (node (lf 136903762043093) (lf 9371846805035894243374) (lf 136903762043093) (lf 136903762043093)) (node (lf 16443547829) (lf 7969687072256372719630) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 2617319431) (lf 141304358985951) (lf 8191327230915257237530) (lf 2617319431)) (node (lf 125905424130211) (lf 1144021517937393688) (lf 125905424130211) (lf 125905424130211)) (node (lf 8523341855) (lf 7084261376612771282968) (lf 8523341855) (lf 8523341855)) (node (lf 123710025212121) (lf 1035953266137808996) (lf 123710025212121) (lf 123710025212121))) (node (node (lf 96767761809544) (lf 3227913) (lf 108863060230186) (lf 96767761809544)) (node (lf 1342104577880973346) (lf 109964249595948) (lf 1342104577880973346) (lf 1342104577880973346)) (node (lf 8486430125394151096454) (lf 783713204097630238) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129454243881) (lf 14899634270) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 101715094446217) (lf 3408183) (lf 127558247841886) (lf 101715094446217)) (node (lf 105564995961000) (lf 954865384912748602) (lf 105564995961000) (lf 105564995961000)) (node (lf 1098997070630109332) (lf 1144006672785473576) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 9372022478413690945710) (lf 1153006176398475290) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 122606352326799) (lf 3244399) (lf 122606352326799) (lf 122606352326799)) (node (lf 12953526425) (lf 116561319690324) (lf 12953526425) (lf 12953526425)) (node (lf 136904298930329) (lf 9150593965840568942644) (lf 136904298930329) (lf 136904298930329)) (node (lf 113643491687329514818043960) (lf 118756785979406) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 22541666164743) (lf 70927023841345) (lf 8560181050895361425440) (lf 22541666164743)) (node (lf 11745435815) (lf 963877533244899358) (lf 11745435815) (lf 11745435815)) (node (lf 70922862567457) (lf 1008889885857513496) (lf 70922862567457) (lf 70922862567457)) (node (lf 6913040483) (lf 1112516660436992008) (lf 6913040483) (lf 6913040483))) (node (node (lf 10182981044251920580612) (lf 3375385) (lf 118759067680816) (lf 10182981044251920580612)) (node (lf 61026049810471) (lf 139651063988268) (lf 61026049810471) (lf 61026049810471)) (node (lf 128106595147913) (lf 9371846796239801221150) (lf 128106595147913) (lf 128106595147913)) (node (lf 108807751456828358694338600) (lf 1112519965414375528) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 155035032076315) (lf 3408193) (lf 1071984269427851368) (lf 155035032076315)) (node (lf 101716973625493) (lf 1144021520219095098) (lf 101716973625493) (lf 101716973625493)) (node (lf 118211661586583) (lf 1144013269854748716) (lf 118211661586583) (lf 118211661586583)) (node (lf 2007267) (lf 846773496364630064) (lf 2007267) (lf 2007267))) (node (node (lf 35736342749209) (lf 3449251) (lf 35736342749209) (lf 35736342749209)) (node (lf 105016045559979) (lf 1117010368419266646) (lf 105016045559979) (lf 105016045559979)) (node (lf 16846119067) (lf 9371846814931498893376) (lf 16846119067) (lf 16846119067)) (node (lf 8523849851) (lf 8191075026037589147668) (lf 8523849851) (lf 8523849851))))) (node (node (node (node (lf 1335429) (lf 141304224768237) (lf 15838904340) (lf 1335429)) (node (lf 15100813465) (lf 711652313336627224) (lf 15100813465) (lf 15100813465)) (node (lf 68723839311925) (lf 1117018061242564708) (lf 68723839311925) (lf 68723839311925)) (node (lf 123710025195735) (lf 9371909869724328706120) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 1400971) (lf 141304359002305) (lf 990888686051000356) (lf 1400971)) (node (lf 89464347826477860678582280) (lf 878307491728326696) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 141300197695665) (lf 900803495874592792) (lf 141300197695665) (lf 141300197695665)) (node (lf 1099005867797004452) (lf 1044916485397217300) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 10671562903) (lf 3195173) (lf 15839232060) (lf 10671562903)) (node (lf 131404458745999) (lf 1144021519413788718) (lf 131404458745999) (lf 131404458745999)) (node (lf 16040845519) (lf 8412553059507934543912) (lf 16040845519) (lf 16040845519)) (node (lf 15906726059) (lf 6494019600652427411464) (lf 15906726059) (lf 15906726059))) (node (node (lf 12684894349) (lf 3424599) (lf 12684894349) (lf 12684894349)) (node (lf 1515671) (lf 1144021520621748288) (lf 1515671) (lf 1515671)) (node (lf 53332287332377) (lf 123152819290156) (lf 53332287332377) (lf 53332287332377)) (node (lf 8389566517) (lf 15839494284) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 2483200005) (lf 9445872513900345131196) (lf 8560054946807259938842) (lf 2483200005)) (node (lf 8338730055520019054755) (lf 1008889888743620632) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 16980091061) (lf 138551552344176) (lf 16980091061) (lf 16980091061)) (node (lf 9371954918371161194654) (lf 9372062992111659581512) (lf 9371954918371161194654) (lf 9371954918371161194654))) (node (node (lf 10805698697) (lf 3227907) (lf 8781623046772594769956) (lf 10805698697)) (node (lf 6789194545579406164104) (lf 1134999474403246120) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1459221260487163908) (lf 7379454321087469649950) (lf 1459221260487163908) (lf 1459221260487163908)) (node (lf 9076870068535266394310) (lf 12616958003) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 31338296188937) (lf 3457327) (lf 1071986466974711878) (lf 31338296188937)) (node (lf 62126769446957) (lf 98965375549492) (lf 62126769446957) (lf 62126769446957)) (node (lf 7852433429) (lf 8265105207707556298792) (lf 7852433429) (lf 7852433429)) (node (lf 69826438291503) (lf 1062968268442763272) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 52229017165851) (lf 3514795) (lf 52229017165851) (lf 52229017165851)) (node (lf 8120639541) (lf 1135017070347386952) (lf 8120639541) (lf 8120639541)) (node (lf 123709622509721) (lf 837768494254080052) (lf 123709622509721) (lf 123709622509721)) (node (lf 1040503) (lf 6493992582353198022670) (lf 1040503) (lf 1040503)))) (node (node (node (lf 4764852231) (lf 140204578824415) (lf 90170691190816) (lf 4764852231)) (node (lf 125906229436549) (lf 783713205909569566) (lf 125906229436549) (lf 125906229436549)) (node (lf 17114341567) (lf 9297870665461944008728) (lf 17114341567) (lf 17114341567)) (node (lf 123710025179297) (lf 1117019159479058534) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 5570207763) (lf 3162383) (lf 122057199960106) (lf 5570207763)) (node (lf 1053944579064422538) (lf 117660831105068) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 5973286983) (lf 9371756724247253647390) (lf 5973286983) (lf 5973286983)) (node (lf 66528037642341) (lf 1933491) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 119307817394313) (lf 3522871) (lf 15839592552) (lf 119307817394313)) (node (lf 1532083) (lf 1008908580441292858) (lf 1532083) (lf 1532083)) (node (lf 52232775721031) (lf 837765192095219756) (lf 52232775721031) (lf 52232775721031)) (node (lf 70926084153393) (lf 10738565152) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 105014032031887) (lf 3375473) (lf 105014032031887) (lf 105014032031887)) (node (lf 16711622809) (lf 1135023667417153620) (lf 16711622809) (lf 16711622809)) (node (lf 9150593986187843240088) (lf 1144013269855240244) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 136905641238745) (lf 15838855182) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 9740205152082650513412) (lf 70927023743073) (lf 127554087092256) (lf 9740205152082650513412)) (node (lf 15503515811) (lf 1026927928028200990) (lf 15503515811) (lf 15503515811)) (node (lf 96718788228421268288241696) (lf 7822203197156533583896) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15504007331) (lf 103366106644540) (lf 15504007331) (lf 15504007331))) (node (node (lf 99516071190675) (lf 3490073) (lf 15839133744) (lf 99516071190675)) (node (lf 91277957943850287122137102) (lf 864786795295408174) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 127556839325832) (lf 1144001175227334686) (lf 127556839325832) (lf 127556839325832)) (node (lf 128108608659625) (lf 1044912088491556872) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 12550627475) (lf 3547567) (lf 12550627475) (lf 12550627475)) (node (lf 134702322458773) (lf 954870336271843392) (lf 134702322458773) (lf 134702322458773)) (node (lf 9076770979996205891734) (lf 1135009369000722476) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2023635) (lf 972880883000999996) (lf 2023635) (lf 2023635))) (node (node (lf 1297071879269629976) (lf 3187075) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 138001394393259) (lf 1144031966183538774) (lf 138001394393259) (lf 138001394393259)) (node (lf 139103053766869) (lf 8412724209487914467392) (lf 139103053766869) (lf 139103053766869)) (node (lf 16980599019) (lf 8191093040436098662420) (lf 16980599019) (lf 16980599019))))) (node (node (node (node (lf 1335431) (lf 139105067180221) (lf 1062968269248069652) (lf 1335431)) (node (lf 12953329817) (lf 810731505138958360) (lf 12953329817) (lf 12953329817)) (node (lf 11658900736126696767540) (lf 1144039659006836836) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 140202833862871) (lf 9371954905720602493000) (lf 140202833862871) (lf 140202833862871))) (node (node (lf 148436083138566) (lf 141304224751841) (lf 108862657576996) (lf 148436083138566)) (node (lf 128104447402149) (lf 954870334661230632) (lf 128104447402149) (lf 128104447402149)) (node (lf 9445602264933595545776) (lf 7896161310237346398232) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 61029942616135) (lf 16577200160) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 14429642899) (lf 3375401) (lf 14765572166) (lf 14429642899)) (node (lf 8781505959783715651726) (lf 900818890849321012) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 5839167571) (lf 9150449844055423057960) (lf 5839167571) (lf 5839167571)) (node (lf 15772442795) (lf 990888684171952136) (lf 15772442795) (lf 15772442795))) (node (node (lf 14832279693) (lf 3211609) (lf 14832279693) (lf 14832279693)) (node (lf 1466519) (lf 963880284506996808) (lf 1466519) (lf 1466519)) (node (lf 66526963769417) (lf 139646433361964) (lf 66526963769417) (lf 66526963769417)) (node (lf 16980582645) (lf 1153043559793819742) (lf 16980582645) (lf 16980582645)))) (node (node (node (lf 10000343173) (lf 9445872510601273245884) (lf 8560181047596826542106) (lf 10000343173)) (node (lf 55528357437477) (lf 1035911486507892760) (lf 55528357437477) (lf 55528357437477)) (node (lf 4362592303) (lf 1135043458626453624) (lf 4362592303) (lf 4362592303)) (node (lf 1843297) (lf 1008922872280514644) (lf 1843297) (lf 1843297))) (node (node (lf 11879424137) (lf 3416479) (lf 1062971568856743972) (lf 11879424137)) (node (lf 8560118009301034123400) (lf 107214061027372) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1468220762355195910) (lf 837756396002181150) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 9076870067985174806694) (lf 16577511494) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 84628054252196339615170568) (lf 3309873) (lf 15839461464) (lf 84628054252196339615170568)) (node (lf 11216124826914795126824) (lf 1135006071473012788) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 121510330785941) (lf 9298167911833444024360) (lf 121510330785941) (lf 121510330785941)) (node (lf 131407411994799) (lf 9530605582) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 52231030448159) (lf 3457381) (lf 52231030448159) (lf 52231030448159)) (node (lf 3825541145) (lf 963886881576763476) (lf 3825541145) (lf 3825541145)) (node (lf 123709622493385) (lf 864790092018352180) (lf 123709622493385) (lf 123709622493385)) (node (lf 2089207) (lf 1062939681542668302) (lf 2089207) (lf 2089207)))) (node (node (node (lf 13355786375) (lf 9445881521099734106302) (lf 93469226123296) (lf 13355786375)) (node (lf 8412526037914533249156) (lf 837756401438113822) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12819226783) (lf 7822176175558769311768) (lf 12819226783) (lf 12819226783)) (node (lf 141302345474209) (lf 1144052852273938544) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 10403111059) (lf 3293455) (lf 140748897910826) (lf 10403111059)) (node (lf 33538393350187) (lf 125357412614188) (lf 33538393350187) (lf 33538393350187)) (node (lf 48933166964745) (lf 9371783745845017919518) (lf 48933166964745) (lf 48933166964745)) (node (lf 66527500738601) (lf 17181892736) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 7969714099905612644488) (lf 3522875) (lf 17181802624) (lf 7969714099905612644488)) (node (lf 33538930286613) (lf 1035935129162006586) (lf 33538930286613) (lf 33538930286613)) (node (lf 122610110882003) (lf 1008901980485435436) (lf 122610110882003) (lf 122610110882003)) (node (lf 1657395039200673840) (lf 846766899294863396) (lf 1657395039200673840) (lf 1657395039200673840))) (node (node (lf 122608365592719) (lf 3539313) (lf 122608365592719) (lf 122608365592719)) (node (lf 34638710399003) (lf 1008923977362178134) (lf 34638710399003) (lf 34638710399003)) (node (lf 14967087323) (lf 864793390553235514) (lf 14967087323) (lf 14967087323)) (node (lf 141303956185273) (lf 1062968268845416462) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 11342520455) (lf 70926889590881) (lf 8191327234213792120864) (lf 11342520455)) (node (lf 8486285992611741450374) (lf 1116979578335592478) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 106115691421857) (lf 7822230218754297856024) (lf 106115691421857) (lf 106115691421857)) (node (lf 6778806309) (lf 1146999) (lf 6778806309) (lf 6778806309))) (node (node (lf 12147957909) (lf 3277083) (lf 1062968271127117872) (lf 12147957909)) (node (lf 131403519221931) (lf 954870335063883822) (lf 131403519221931) (lf 131403519221931)) (node (lf 1794255) (lf 864783491727196200) (lf 1794255) (lf 1794255)) (node (lf 136904835899593) (lf 6051198663690790535176) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 10805797013) (lf 3260741) (lf 10805797013) (lf 10805797013)) (node (lf 9002839869819446395028) (lf 1008913531800387648) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53332287348821) (lf 1135012667535654956) (lf 53332287348821) (lf 53332287348821)) (node (lf 2056371) (lf 120959567757382) (lf 2056371) (lf 2056371))) (node (node (lf 1297089473536073752) (lf 3416479) (lf 1297089473536073752) (lf 1297089473536073752)) (node (lf 9224227824150620029098) (lf 123154631360608) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15101305045) (lf 1026926275673751616) (lf 15101305045) (lf 15101305045)) (node (lf 17114816731) (lf 990885386442326036) (lf 17114816731) (lf 17114816731)))))) (node (node (node (node (node (lf 155655) (lf 2072701) (lf 103364025614356) (lf 155655)) (node (lf 10805829785) (lf 3383707) (lf 10805829785) (lf 10805829785)) (node (lf 35738222026805) (lf 1135030264486920288) (lf 35738222026805) (lf 35738222026805)) (node (lf 69825498701911) (lf 1144019866925006912) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 13490135177) (lf 70926621089889) (lf 6494019616045590200356) (lf 13490135177)) (node (lf 31338833158153) (lf 1144021518340046878) (lf 31338833158153) (lf 31338833158153)) (node (lf 106115557171377) (lf 7822284261949826400280) (lf 106115557171377) (lf 106115557171377)) (node (lf 130307497681061) (lf 140749501988992) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 117110136283269) (lf 3490079) (lf 1071986465498316848) (lf 117110136283269)) (node (lf 131403519221903) (lf 95666840666158) (lf 131403519221903) (lf 131403519221903)) (node (lf 1925339) (lf 8264925063722461151272) (lf 1925339) (lf 1925339)) (node (lf 1117020816129425576) (lf 8559955857719852957704) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 14832328853) (lf 3293511) (lf 14832328853) (lf 14832328853)) (node (lf 417831) (lf 105562445316160) (lf 417831) (lf 417831)) (node (lf 66526963769431) (lf 1035937872303685676) (lf 66526963769431) (lf 66526963769431)) (node (lf 2007157) (lf 14899314782) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1335443) (lf 141304224653533) (lf 7969714100451206758426) (lf 1335443)) (node (lf 2885984291) (lf 878307490654584856) (lf 2885984291) (lf 2885984291)) (node (lf 139101174472891) (lf 1117019164512288870) (lf 139101174472891) (lf 139101174472891)) (node (lf 122610245099679) (lf 1035937872975020104) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 11745353871) (lf 1157564759124410560) (lf 122056797306916) (lf 11745353871)) (node (lf 128104984289445) (lf 1026913083346157608) (lf 128104984289445) (lf 128104984289445)) (node (lf 1630403) (lf 9150548914451132366872) (lf 1630403) (lf 1630403)) (node (lf 128108608643271) (lf 12013879338) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1253401) (lf 3162411) (lf 1062968272603512902) (lf 1253401)) (node (lf 35737416622125) (lf 963877534721294388) (lf 35737416622125) (lf 35737416622125)) (node (lf 14430134419) (lf 900812291967615016) (lf 14430134419) (lf 14430134419)) (node (lf 16913375466) (lf 118756383326216) (lf 16913375466) (lf 16913375466))) (node (node (lf 990895282853200020) (lf 3244383) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 2023591) (lf 1035937874786959432) (lf 2023591) (lf 2023591)) (node (lf 103972048137830297449857048) (lf 864786793483468846) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 16980549845) (lf 990873291411587086) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 1105927) (lf 115457138711704186634616894) (lf 15838953498) (lf 1105927)) (node (lf 88255274378863047984037892) (lf 1116999920173121560) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8523341883) (lf 6198817661073102192664) (lf 8523341883) (lf 8523341883)) (node (lf 1585337444088922200) (lf 1117015860944175200) (lf 1585337444088922200) (lf 1585337444088922200))) (node (node (lf 96766553849992) (lf 3383707) (lf 8191147095726255112234) (lf 96766553849992)) (node (lf 1342097980676988962) (lf 105562444922924) (lf 1342097980676988962) (lf 1342097980676988962)) (node (lf 127008023109831) (lf 1134993975837818910) (lf 127008023109831) (lf 127008023109831)) (node (lf 57731273498665) (lf 1802419) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 88520954929289) (lf 3506485) (lf 1933532) (lf 88520954929289)) (node (lf 11879702697) (lf 878307492936286266) (lf 11879702697) (lf 11879702697)) (node (lf 1098999269854716114) (lf 1035920280788975656) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1076488969238724782) (lf 738675010679635994) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 86441664369572614550798350) (lf 3211625) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 12416622745) (lf 1035944471856726100) (lf 12416622745) (lf 12416622745)) (node (lf 136903762026649) (lf 8412670159695316156468) (lf 136903762026649) (lf 136903762026649)) (node (lf 113643749955258445950943320) (lf 8191201123528620867598) (lf 113643749955258445950943320) (lf 113643749955258445950943320)))) (node (node (node (lf 13356032135) (lf 70927023841401) (lf 103364830920736) (lf 13356032135)) (node (lf 6912548903) (lf 954849991749959710) (lf 6912548903) (lf 6912548903)) (node (lf 70922862583841) (lf 837753097467297816) (lf 70922862583841) (lf 70922862583841)) (node (lf 1153045214564909216) (lf 846775145363636232) (lf 1153045214564909216) (lf 1153045214564909216))) (node (node (lf 29138736029715) (lf 3277077) (lf 1071986465095663658) (lf 29138736029715)) (node (lf 61026184060971) (lf 138547794247724) (lf 61026184060971) (lf 61026184060971)) (node (lf 57730333745161) (lf 8265042151815214858270) (lf 57730333745161) (lf 57730333745161)) (node (lf 66527500509225) (lf 129757271015475) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1269787) (lf 3309885) (lf 1071986468182671448) (lf 1269787)) (node (lf 93091568007182266614972436) (lf 1135009370007896122) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 119311441649815) (lf 900818886352863276) (lf 119311441649815) (lf 119311441649815)) (node (lf 111830139851395718072385586) (lf 11409653802) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 8191210140627843072142) (lf 3375481) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 67623924883483) (lf 117657073221718) (lf 67623924883483) (lf 67623924883483)) (node (lf 16846151899) (lf 9371846811632964010042) (lf 16846151899) (lf 16846151899)) (node (lf 9187586568371679461560) (lf 8559982885914686996500) (lf 9187586568371679461560) (lf 9187586568371679461560))))) (node (node (node (node (lf 1106053) (lf 1711438235534573628) (lf 14765162516) (lf 1106053)) (node (lf 15100813471) (lf 3506559) (lf 15100813471) (lf 15100813471)) (node (lf 68723570860085) (lf 1035953271707844708) (lf 68723570860085) (lf 68723570860085)) (node (lf 1576312652513853470) (lf 9371900862525073948744) (lf 1576312652513853470) (lf 1576312652513853470))) (node (node (lf 1155211) (lf 116061638510494949099438144) (lf 1062942981553995812) (lf 1155211)) (node (lf 89464347826477860678582308) (lf 878300894658461736) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 141300197728433) (lf 7896107267041817853976) (lf 141300197728433) (lf 141300197728433)) (node (lf 134706081079461) (lf 12013699092) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 5838675991) (lf 3244321) (lf 14765490236) (lf 5838675991)) (node (lf 131404458746027) (lf 1135002772938129454) (lf 131404458746027) (lf 131404458746027)) (node (lf 14966972615) (lf 9297969753449839362088) (lf 14966972615) (lf 14966972615)) (node (lf 16040960235) (lf 990882087102087176) (lf 16040960235) (lf 16040960235))) (node (node (lf 10805747853) (lf 3490133) (lf 10805747853) (lf 10805747853)) (node (lf 1515699) (lf 1135012668542779456) (lf 1515699) (lf 1515699)) (node (lf 66526426882073) (lf 1117009263874179116) (lf 66526426882073) (lf 66526426882073)) (node (lf 8121131061) (lf 17181016192) (lf 8121131061) (lf 8121131061)))) (node (node (node (lf 1409359877) (lf 139104664395965) (lf 8191093043734633545754) (lf 1409359877)) (node (lf 11476983971) (lf 954870333587488792) (lf 11476983971) (lf 11476983971)) (node (lf 12953559221) (lf 136348770959472) (lf 12953559221) (lf 12953559221)) (node (lf 140202699579551) (lf 1135017065582559304) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 9597722761) (lf 1157563659344150720) (lf 140748495257636) (lf 9597722761)) (node (lf 128105521225897) (lf 107213658914856) (lf 128105521225897) (lf 128105521225897)) (node (lf 827465) (lf 9371954879332323426328) (lf 827465) (lf 827465)) (node (lf 131407143526599) (lf 1112516663121346608) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 31338296188949) (lf 3309867) (lf 1153042464174506054) (lf 31338296188949)) (node (lf 62126769446959) (lf 1026927929504596020) (lf 62126769446959) (lf 62126769446959)) (node (lf 5973385299) (lf 7896161319033439420456) (lf 5973385299) (lf 5973385299)) (node (lf 69826572574823) (lf 15838806024) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1302559) (lf 3375457) (lf 1302559) (lf 1302559)) (node (lf 4362543157) (lf 1117002668079775816) (lf 4362543157) (lf 4362543157)) (node (lf 119311441764505) (lf 9371954891426951331886) (lf 119311441764505) (lf 119311441764505)) (node (lf 16443416757) (lf 87970459942926) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 4764803079) (lf 141304358887647) (lf 129757137289242) (lf 4764803079)) (node (lf 125906229436579) (lf 756691608145297438) (lf 125906229436579) (lf 125906229436579)) (node (lf 12953575611) (lf 8264852997332330070040) (lf 12953575611) (lf 12953575611)) (node (lf 141302345490653) (lf 9150621013826612281444) (lf 141302345490653) (lf 141302345490653))) (node (node (lf 1204243) (lf 3260681) (lf 8560181056392919564330) (lf 1204243)) (node (lf 129205167055019) (lf 116557561364524) (lf 129205167055019) (lf 129205167055019)) (node (lf 8486466154191170060422) (lf 9371729702649489375262) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66527500755017) (lf 16577708126) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 119307280490633) (lf 3424567) (lf 15839510622) (lf 119307280490633)) (node (lf 434227) (lf 954870335869190202) (lf 434227) (lf 434227)) (node (lf 1098999269653364884) (lf 9298275998224501112872) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 70926084202601) (lf 792721504743063584) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 122608365609119) (lf 3285391) (lf 122608365609119) (lf 122608365609119)) (node (lf 16711688377) (lf 1117009265149542484) (lf 16711688377) (lf 16711688377)) (node (lf 136903761928345) (lf 9371954894725486215220) (lf 136903761928345) (lf 136903761928345)) (node (lf 113643749955258445145505848) (lf 14765113358) (lf 113643749955258445145505848) (lf 113643749955258445145505848)))) (node (node (node (lf 40134926082057) (lf 70927023808625) (lf 118757993938976) (lf 40134926082057)) (node (lf 11342766215) (lf 1008893187278503966) (lf 11342766215) (lf 11342766215)) (node (lf 70922862469153) (lf 1116976278525018136) (lf 70922862469153) (lf 70922862469153)) (node (lf 15504023779) (lf 1153019920025387016) (lf 15504023779) (lf 15504023779))) (node (node (lf 10182981059645284720658) (lf 3408153) (lf 14765391920) (lf 10182981059645284720658)) (node (lf 61026049810447) (lf 810743599766863918) (lf 61026049810447) (lf 61026049810447)) (node (lf 128107668906121) (lf 1008893185466564638) (lf 128107668906121) (lf 128107668906121)) (node (lf 108807751488355205353373736) (lf 666609719791747080) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 155035032051730) (lf 3440961) (lf 130857723199598) (lf 155035032051730)) (node (lf 134702591025301) (lf 900825487919087680) (lf 134702591025301) (lf 134702591025301)) (node (lf 122609976533143) (lf 864793387331960876) (lf 122609976533143) (lf 122609976533143)) (node (lf 2007251) (lf 11812306992) (lf 2007251) (lf 2007251))) (node (node (lf 53328528793625) (lf 3473785) (lf 53328528793625) (lf 53328528793625)) (node (lf 105016045559963) (lf 1135024763170685014) (lf 105016045559963) (lf 105016045559963)) (node (lf 9224371956933029675162) (lf 8265096213702441074752) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8389615675) (lf 90169885884436) (lf 8389615675) (lf 8389615675))))) (node (node (node (node (lf 1597573) (lf 141304224768221) (lf 130851816718356) (lf 1597573)) (node (lf 1581217) (lf 878294296514854936) (lf 1581217) (lf 1581217)) (node (lf 68723839311917) (lf 1117018065000661092) (lf 68723839311917) (lf 68723839311917)) (node (lf 140202833862875) (lf 8486511190180933402696) (lf 140202833862875) (lf 140202833862875))) (node (node (lf 1155205) (lf 141304358969569) (lf 1062946280088928292) (lf 1155205)) (node (lf 89464347826477860678565896) (lf 900812293779554344) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 141300197695649) (lf 9150485864056349065240) (lf 141300197695649) (lf 141300197695649)) (node (lf 1099008066820260004) (lf 12013748250) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 10268893319) (lf 3227941) (lf 130854501072956) (lf 10268893319)) (node (lf 7010555477762724118670) (lf 878304193998700596) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14966972559) (lf 7379562412976084877352) (lf 14966972559) (lf 14966972559)) (node (lf 16040943843) (lf 93467615510536) (lf 16040943843) (lf 16040943843))) (node (node (lf 14832377997) (lf 3473751) (lf 14832377997) (lf 14832377997)) (node (lf 2023609) (lf 954873081494143048) (lf 2023609) (lf 2023609)) (node (lf 66526426865737) (lf 1117015860944044076) (lf 66526426865737) (lf 66526426865737)) (node (lf 7852564565) (lf 130856648802414) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 172037) (lf 9445872513900345000124) (lf 96767358402586) (lf 172037)) (node (lf 1351717) (lf 1008913529116033048) (lf 1351717) (lf 1351717)) (node (lf 1135012671898730676) (lf 139647305891952) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 9371954918371161129118) (lf 9372081006510169096264) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 11879440521) (lf 3260675) (lf 1044956070835716132) (lf 11879440521)) (node (lf 8560118009301034123428) (lf 1135014319756378152) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1630279) (lf 8264898036627138740254) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266394278) (lf 12617441340) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 48930482233353) (lf 3178801) (lf 14765719640) (lf 48930482233353)) (node (lf 62126769446953) (lf 107214464221236) (lf 62126769446953) (lf 62126769446953)) (node (lf 12544308436063486623764) (lf 9150548923247225389096) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1648379043718676526) (lf 1044956068956667912) (lf 1648379043718676526) (lf 1648379043718676526))) (node (node (lf 18144022421519) (lf 3539297) (lf 18144022421519) (lf 18144022421519)) (node (lf 4362543145) (lf 1144024265844047944) (lf 4362543145) (lf 4362543145)) (node (lf 136903762043081) (lf 9297996781644673400884) (lf 136903762043081) (lf 136903762043081)) (node (lf 974951) (lf 90169483231246) (lf 974951) (lf 974951)))) (node (node (node (lf 9597689991) (lf 140204578824383) (lf 8191093047033168429088) (lf 9597689991)) (node (lf 810740302977712260) (lf 878297595452440606) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 12819325103) (lf 756688303235072024) (lf 12819325103) (lf 12819325103)) (node (lf 141302345490593) (lf 1144040757645934694) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 10134659219) (lf 3211535) (lf 127554758180906) (lf 10134659219)) (node (lf 1053944578863022218) (lf 123154631229484) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 7047028807) (lf 7084387480700872769566) (lf 7047028807) (lf 7047028807)) (node (lf 62129454227529) (lf 15972810803) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 119309428072601) (lf 3359035) (lf 130857453863016) (lf 119309428072601)) (node (lf 1466531) (lf 1008913531397734458) (lf 1466531) (lf 1466531)) (node (lf 103367511432038939215151126) (lf 864786790262095916) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1657395039200723048) (lf 129753110642720) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 122606218076303) (lf 3441009) (lf 122606218076303) (lf 122606218076303)) (node (lf 9150449853405299277976) (lf 1144030862913814612) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 9150562459341049888920) (lf 9372062981116543303732) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 136905641238713) (lf 130851414065166) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 79791760605869319544422404) (lf 70927023743041) (lf 15839002656) (lf 79791760605869319544422404)) (node (lf 11745419399) (lf 1035914785042776094) (lf 11745419399) (lf 11745419399)) (node (lf 96718788228421268288176160) (lf 8264925054926368129048) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 15772442787) (lf 108863664783430) (lf 15772442787) (lf 15772442787))) (node (node (lf 12147925139) (lf 3162395) (lf 130853695766576) (lf 12147925139)) (node (lf 97318524510375) (lf 878307492130979886) (lf 97318524510375) (lf 97318524510375)) (node (lf 1044953874296258696) (lf 9372080983420424912926) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 136904835915977) (lf 5460875831733246869512) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 14698373275) (lf 3178821) (lf 14698373275) (lf 14698373275)) (node (lf 6936804533563976614036) (lf 963875882702389312) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9076798002144061472918) (lf 900825483422728236) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2023603) (lf 129754989690940) (lf 2023603) (lf 2023603))) (node (node (lf 1297089471455674392) (lf 3219847) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 105015911211163) (lf 1026943869671735392) (lf 105015911211163) (lf 105015911211163)) (node (lf 14832853205) (lf 1008911877164236864) (lf 14832853205) (lf 14832853205)) (node (lf 16980599003) (lf 8560027921910960783380) (lf 16980599003) (lf 16980599003))))) (node (node (node (node (lf 1597575) (lf 139105067049149) (lf 1044956069761974292) (lf 1597575)) (node (lf 15100813465) (lf 878300893584719896) (lf 15100813465) (lf 15100813465)) (node (lf 11658900736126696767532) (lf 1144039662764933220) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 123710025162911) (lf 8486529204579442917448) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 148437156880390) (lf 141304224751809) (lf 7969885242734605287460) (lf 148437156880390)) (node (lf 128104984289447) (lf 963862688562855976) (lf 128104984289447) (lf 128104984289447)) (node (lf 9445602264933595545760) (lf 8265096191712208519192) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 61029808365639) (lf 1112516662047604768) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 10671546503) (lf 3408169) (lf 122059079008326) (lf 10671546503)) (node (lf 8781505959783715618958) (lf 900827139937992756) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14430150867) (lf 9371810772940340330536) (lf 14430150867) (lf 14430150867)) (node (lf 16846250155) (lf 103363220307976) (lf 16846250155) (lf 16846250155))) (node (node (lf 14832607381) (lf 3227993) (lf 14832607381) (lf 14832607381)) (node (lf 1564839) (lf 1008916277022687304) (lf 1564839) (lf 1564839)) (node (lf 53332287234073) (lf 1144050653250650156) (lf 53332287234073) (lf 53332287234073)) (node (lf 16712114405) (lf 130857722544238) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 11074084997) (lf 2089087) (lf 118757591285786) (lf 11074084997)) (node (lf 55528894308389) (lf 1035935126880305176) (lf 55528894308389) (lf 55528894308389)) (node (lf 4362592287) (lf 1144050654123114616) (lf 4362592287) (lf 4362592287)) (node (lf 70925010329689) (lf 9150593983432754987092) (lf 70925010329689) (lf 70925010329689))) (node (node (lf 11879587981) (lf 3449251) (lf 8781650068370359042084) (lf 11879587981)) (node (lf 8560118009301034107016) (lf 98965375057964) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1468229558448218118) (lf 864777994169057310) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 1908841) (lf 1112516664597741638) (lf 1908841) (lf 1908841))) (node (node (lf 84628054252200188107210760) (lf 3375413) (lf 130856380121176) (lf 84628054252200188107210760)) (node (lf 11216124835161333678124) (lf 1135014320561684532) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 134705007239381) (lf 9371954888128416448552) (lf 134705007239381) (lf 134705007239381)) (node (lf 140203773485231) (lf 129751902683150) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 52228882915351) (lf 3359079) (lf 52228882915351) (lf 52228882915351)) (node (lf 8120639529) (lf 1008922874092453972) (lf 8120639529) (lf 8120639529)) (node (lf 136904298930389) (lf 9298023803242437673012) (lf 136904298930389) (lf 136904298930389)) (node (lf 2023655) (lf 93468018163726) (lf 2023655) (lf 2023655)))) (node (node (node (lf 10134610055) (lf 9445881521099733975230) (lf 8191120068630932701216) (lf 10134610055)) (node (lf 1026919682161262724) (lf 878304192522305566) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 17114325167) (lf 8264898033328603856920) (lf 17114325167) (lf 17114325167)) (node (lf 141302345441441) (lf 9372081032898448162936) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 14161207443) (lf 3326223) (lf 1062968270724464682) (lf 14161207443)) (node (lf 33538124898341) (lf 9329049644) (lf 33538124898341) (lf 33538124898341)) (node (lf 57729259986953) (lf 7379562407478526738462) (lf 57729259986953) (lf 57729259986953)) (node (lf 57731139051561) (lf 120960776036440) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 7969822190145161576596) (lf 3178813) (lf 140753461313646) (lf 7969822190145161576596)) (node (lf 33538661720085) (lf 102263910432826) (lf 33538661720085) (lf 33538661720085)) (node (lf 119311441748167) (lf 1026916379263352876) (lf 119311441748167) (lf 119311441748167)) (node (lf 1007733) (lf 11007000612) (lf 1007733) (lf 1007733))) (node (node (lf 7010483411371519295630) (lf 3359091) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 33539064422427) (lf 1026938372113596502) (lf 33539064422427) (lf 33539064422427)) (node (lf 14832853203) (lf 9150449853951027707962) (lf 14832853203) (lf 14832853203)) (node (lf 136904835801273) (lf 129757137190926) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 13490004103) (lf 70926889590849) (lf 1062968270053376032) (lf 13490004103)) (node (lf 1384489) (lf 1116999920575774750) (lf 1384489) (lf 1384489)) (node (lf 141300197744829) (lf 8264952076524132401176) (lf 141300197744829) (lf 141300197744829)) (node (lf 7047258149) (lf 2023564) (lf 7047258149) (lf 7047258149))) (node (node (lf 14295441557) (lf 3293467) (lf 1044956071641022512) (lf 14295441557)) (node (lf 97318524477583) (lf 963865987097739310) (lf 97318524477583) (lf 97318524477583)) (node (lf 1925327) (lf 900812289283031080) (lf 1925327) (lf 1925327)) (node (lf 136904835899561) (lf 7305577260705321746440) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 10805797005) (lf 3293509) (lf 10805797005) (lf 10805797005)) (node (lf 9002857884217955877012) (lf 1026926277485690944) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48934106603593) (lf 1144019866924613676) (lf 48934106603593) (lf 48934106603593)) (node (lf 1859795) (lf 1044943974597197894) (lf 1859795) (lf 1859795))) (node (node (lf 10805829785) (lf 3441021) (lf 10805829785) (lf 10805829785)) (node (lf 9224227824150620029082) (lf 123158389456992) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16980386013) (lf 9150611986836148224064) (lf 16980386013) (lf 16980386013)) (node (lf 17114816699) (lf 8560054943508725055508) (lf 17114816699) (lf 17114816699)))))))
set_option maxRecDepth 524288 in
private def p43034 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fcc42e87410e1613bc06252518122493e04780c8a49b0244047834d0191492e925888d11022e3a925cb7b11063012924cb8b111a3002923c7a50cde1efc2858501004600441a487490d7a0e6c1cf8785093e2074218924584ae1a5a908c12507552306049808f0042004408481a9085e0d3218ed2110a16140458388c1185e1d1c37b86f10639486e46188f4863b30440088bab155a008c00c8adf04b608f490d8a41011a0c7290dc5c7243523064608c2ea48718bc0f4431d80de0c7290ac3550f7a1ffc3c248c1a42a4844460524183d6031291fcb7f247b12c45b9523987321e1291bc091011e08440624abf957e08f411d8b2c957f2b6c11f8abea46b2dfc11e8ac6a4670d4c1bc48c186462ab413288c12466170c2e38bab00de2902919c08f012201ac06281eb179648cc5d5806f04222902919c7d50fbe1eec35f857b0b921bdc2e785b717fa30845208be70f6e043c91988c71322467430286090c0e29e461b846110c148ce1de88ed123a04ec14780e501d208dc59a837d86a60df2460caad04ca0c8c35f8019002215ec91992370b9a290404683bd052a248c46088f3246948de04792390b8e48dc060922f1f0a48ee2848093011e180c0d18433069948e600c8011011a48de04a80911e623be41778f16a46b024404780c503d604fc086820114f148ce35f857b0b921bdc2e785c30b6e2ff46108a4117962f9c3db83bd0a3a043c14a891d1246231c460899111e6155c321813ea46328d45248885144948be00c8011245b053c046522b811e3dc2914cc3b187e21b45c5522788860b0c3f783e986a20fa2908d21124294896277808ca44302440479221018d4856048808f0032004490a921f24470234910c1550191487e048921d811e031a90ac091011e13bc0635211a4221cb428485010122023c1828aad185e1eec90a806b243a2eac0378a410b7617341a48bfd170e031443c8885040e30dc61986330fe6217a90ec3230d7e1bdc37e85cf1842304452087b704ce0ef48ba89bf118e2b7c48e823d051d485655683230e5a1afc90a8bab0dee1bf42e78c21182229043db8267077a45d414a89bf140e247290ac7bb155a0c14191872d0d7e142c280857b242a1bc43a18c210f6e099c1a48b87076e0a5448e8923118e23044df88f30d4612e45f385b30b762ff4520888503e630cc09f87f3021a486642f862f14f1485626987090e82485290bc879170d485661b921517fa21e490b5215a43a3042908c0950122486490a87bf04f20c842288c2f170e1bc49088c1117fa48762df921b89622f2a90cc09501220c6c6178bab0f7617245fe9211242f0d245c35215812a024418d83230d7e15ec5568c2f1842099c3dd87b706922e1c1db921117fa17342df85b314822f2c5f3806f021e12e428e82950ab22474909ca07132148464428879186630dc22f8ef18fe6217218ec08f1de10c6e18d839f0639483e38a920d812a08ac169520ba40a03b2903c3d1240d4826637859318d5481e08c8160a40b25f4473c9cf11cd20f628f854c86ef0d4c1bb4839907a1dac41c520386aa1fe420052018f761e7c8f151ad86aa0fea7d3c7bb240134c623c838d235a25aa34cc7bb1a611a4e3df82750cea1ada252c6930eda1a620b2c5331f4d05760b2839502b9128625283910941347e68f8d1910e23472900c3d30f421f9a8ffcdfb1c92222472551fd87a2058c1d282ba9cb3380c72c886d1cb547ee3d58690a3f3226c22a885ea3ef0f4415e51f5879a08240b151f3892a120c1d549c98ac6132a45dc8bb139125ee4f2897aa3e30f2c15e91ef873e12722adc7b90ab547b61e787e885eb0bd41c6893313da253a266c4a7099947ae3dd91e987a61fa22a8cc3f180221e45c545498a921dbc2a851e78ed61dec2a34935941a276c49a51e587a204640b142bf84e21aea15cc2b907260afa8f1c3d30fcd34de08a81130c6614240164ca3a3c6328c653857d195934d6080854c9a670f543f44d3187aa1f9a697cd2f1a6e34ec2be8d329a5f34bc69a85811a6134be2c385931a5d478e64e8ca50b02327a64ec5870b2632728f0c2790cde1ada8efc79f0fc14776090862f08c215cc3bd885ea3b70f448cc51b989be46e28ecc9f5124d475e17e8746a3ab0f0c24f51d38362474602a809ca39f1e943c251cd80620a2403a492f917624ba8e5c70f0a19246e4d5891aa39317943c251c7a3460b1a494c9f712514716024809ea38701548e0c2eb013d46fe04f91a3a34624a28dec5e90a1946ee01c828309b246e60278074a36f0b9c16351b58f3a1f928d9c039050a19fc12351b1879a128a4c0c9f5130146be1c6893f235b281c4a551ab80aa027a8cdc4610fe6466a8d4c9f511a9051e0a383aaa34f27d447b409b8136469647c91a393ee235a48bc9e5122d46863c9880c936726d44d9519f88760d44161840907d1467628e8556a3371ef4311889310bd46663df82710755465e22d87ff07fd465628c80aca3270934129802ca3230f34109815ea31f10fc0f88478a31b1ef43a0918b84f21af28c4d1891caa1b646a451898d821b1c6a551878d821b14716518584e21ada8c1c5b922f546062b885790232176a8bfc6c10cda1a0a8bec3af069e09042098362a2f704642b95179855e0a7c1d55177875e101c23951758cda1a823e3c7b30f8d32061d783b91901) (q (ReplayFast.packedGroup 6 0x28e451486df216d2bfe0748ff294ef1e745588bef14ee2f6c4408be694ef1e7c5ef823f0f422eec01187a30022097401080190b9a17240848a31011a2e6c074806f1df928661e78a190b5a16fc535cb7717b622345f34a1994d60f3c50c8bbb16e616cc5df888d179529ae1e483cf16322c942d98b291443223459a4a19804200441e483d502120f3c558831d004600642bd879b14322f8c0748e95144216dc0468e610512095c7464a21869e0eb41ca8391012602445bb8a77080e0d944a088bd11de04ec0f581ed03be29aa50cc3cf07260e44558831d012a02445108ef716ee29dc50c826515fe0c843a08be710ee2fca77bc31d156228845f180e9004200441e483d502121f641e78023003216dc0468ef716de01bc78386df16fe3bee33782570d293bde008801907aa16dc04685b3063a2ac45108be301d21e6c01083c902120eb41ca839307221eec2808093012200942bd92350ef21ae44e481e91dee22344428a3d0fe630ca77bcb9f1dee29ba51ec88510f249743fc8c4294432884010801107920f5408483950722024c0488efb03d228f291ac391071e025404984030b662f8c074879b075a15ec91a925d24cf302443b8bfca4bb0d3c43c81f316d604ec20388f506ca230c4a3523587220e3c04a8093080616dc2d987d90f762ac442e885f0e8215743c2866f246a22345af8b0704ca28625f1c3d5079e289451885b316a328d44468a409443008400883c907aa04241e78391071e0254049826724ba28645108a7787220e3c04a809316a2100c3ff87f917e621b45f74a3d8032004451e8be314ee03a42db808d174e3bde0378ef69df7008400883c907aa042400c8efb147a2f8c07485b70ac602345d3926580de3c1c77fc4d71dfd3bee010801107920f5408483cf07220e3c04a809304ce497450c9265144316cc77d8a2124621fe42014efb81d23bea932c39507220e3c2848501012a024c0488b5108061ffc318863b0caa077a77dc3d507220e3c04a8093003200442db85b3011a3bec5cf8b4910f2100c3ff8bb6a4bb0f541e7801900222ddc51285b701d202345b78efb80de1b4c7834a198f360d3c1ea83ad0876101c1c6894b118e24fc1b2836301d208ec50c4ab1863a2ac477d8aaca48f23c44f6896e9df71eec00c80111df62a8c2e685c9011a3c149238a93079e1f8c3b5879d23f22ad44348ab8a48f1eec4418877156a2ae43ce87f30fc60e4442f4f058122023c32a80c49df71eec446888115262ad41e78ea38f3a1f8a18ec31d1d462ac478292471df527664ed89d8a48f1eec2e685bb154622344408a93156a48ee22a87f3244b496c42f4efb9e0a1f543ef850b0122023c91280c5018e3bec551888d11022a4c55a8455069212343f9925d106a1bc43924efb804200642d982230caa3bea782c091011e2ae443a887715462a4c2e692251e093a8e18e8ea3247630fc43a887710d230045c58c3b0a121404048808f004a008400c8223018a032427792250e161c341e685c10b6a14ac2659246a4770244047923b24be499c43b926516f5499e048808f181249962e6922524c70864062525f911a21d45c9523ba4c617342e785c70126023c910821d24be0d24917923b0349498e048808f244a085c0625261886606a292ec7bd0a16140401180190e8e09f4430885d24ba49563be83aaa49b0ef414a813f11e7248c4ed88f29d4749349128ea3042e495292ec021003215940e58124a4af1fcc3c2522580320044912524da49a3a8c22a831d079a49840a581550946127c1a4925d24ae30044409262a4bb1ef4285850110be21843be925d0e8d498e2198c3aa4c33a8c92fc091011e0874062525b8a1214040498091004a008c00c80110c6634dc10481dea49b3a8c22a85010122023c0128019249a172c11083cd0b9a17042da870b0e1a132c2518beb179e19bc191918d1616099406287b90f7a1afc04980910af601ac917814b03be29f4088925b123a231c4c8919d0c0a217c430877d24bb1aac1d5525b852a0a441d882371672494e3d6837ca49b006400892251d4602440478f0584460312751c7bd063a142c2848501004a008492681eb24a63a8c32a821f1e0a17242d885bd171629145f5852b066e220c1db87b9021e30ec3f9885f10b60e6421c845f08b61d1c3528b0b16c61e1413283510f520e3459c894b080e231c78ac96b08e13c1618e924d24a63a8c10f86551e2a1f7c2d9921f0042006477dc20f024a49641a64ef78126024477b8f0503823bea92cc7bd08be217c430877d06020eaa78ac7bd012a2e2c5228baf066e220c0378c3b0fe6217c22f845b16162d8c1a68ae305863c52929c019002213bc925c15501193a8e18e9249249a487c751834ca46b2efc5fb84b1173d3a8e92587f30f7a117c42e885f0e820c043ef85090a02494c751888d146a080431985b70aca2e7c1d5806f1cd13a8e3ea87df0a16142401280230042004451292590dfa170c2db825b0e4a19e491a852b1d461e1292ccb830a0200642668b6f00de39a479083ab097215945bb52538a12140410385bb0c6549363de831d249a117c929924924961fcc42f925524af142428080930122006400884ef011a052c2dd81df0c654956048808f0189494e9268091011e006400892530b9a172404680c4a4a7117c3de831d0122023c5c588831876) (ReplayFast.packedGroup 6 0xd4c4408875249230ec61f83c308621fcc1bd8541106d119e18e87bb08ce19ac50c87a10b7e1f8c5108b2894330c742338a19156228743358b290f7628f43f18a21879e288458c4a3d8f3a2cf44408b34945b265c4e2c9db138928763358b210aa614040128019002217342e4808d0996287458e806f1dfa2cc451484b1165928a63dd879f1cc20e4c3f1466b8f761e8c1e487e288cf28642a987bb15620c7428080250046008400c801106b619ac3f1879f0f42097423385cd0b92042404684cb145a28a451c8a6b174528a611f84b1145203a47fb86d91755119e011835b00220c743dd866b0fc61e7c12e87a10f3a2ac451e846717a622045e54467863a2ac450c87bb0cd61f8c3c3879f0f3a1e84011835b0022097451e84670a12180c3b5855300422d3460c886b183a115442f925b021228e455f8afe969b142430185530f7612c45a685cf176621ac5db845524492d3611f835b004200440848aff149222045204a3d8a12180c008835b00422efc5fb823f09622e7c2e7810915fe28d2233c01107620d6c1a787b9004215ec51e8b4d177e2fdc602823f082a0d8c4a088bd11de12c45cf85cf021248c408780e91fee04ec09e846717752d3651e83b10af622147468c19047e2d3491885cf09622eca5a6c34f021e03a40f9836714cf3bec09d4a3d8a12180c008835b00422dcc5bf823f09622dbc2e7810915fe48c2335cab107620d6c50c87b90aa61eec18e85090a02024c0488021002215ec1c78391072a0f3c3ec83d517e617242e1810914ce19ac5b98b7b144a1e6c074810f147a2d145a68b9316a21fcc42f86050c6646740ef899103d6231c476813a96a32dcc3cd8509012a024c301901f1fca3ff41f2c3e517752d363dc85530a12140441f8607088e18c45dd9022947b025404984030ff21ffc5c7886b172519ae2a9802500421424295801106b604241ca8391071e1ee45a8810f147a2efc28e879b01d219ac3bc8b4d16aa1fe490a8c0510da30225a6c79b07620d3c3dc8093012210ec2038bbb06ca3ea47f3893f118e26448ce8605038207a4537466b87620d3c04a809308061e145aa866b0876101c5dd83651ffe3f9c49f83e713bf231c4ef8766947b043c1ca839307220e3c1d887b90aa6025404981f3111a21e451e8b4d08062f2c0f9810f0f721e6c074813b24ba23b442f88c70c0a26448ce4b4d821e1ee43bc8e950d72147407484b70276156457dd21311d928f643c80250042142429583b115f61de474a879b01d22d3490a8a3c9d2b3a343f98bd6969b22140f983b1069e1e6c074813b24ba23b43f988c718522d9c4a582671e452bee28088790a120ec404a809308062bec319885f1ded2bee04980910402077a533ca190aa600945f985c30b920f541e78ab107621eec18e8501003215ec74a84d11e0e2d441c98391071e0ec41a787b9012a024c0878f03177e2bec5338e8d10f204fc5eb88ed0fe6231c201894b169a3c8e21d838c9e0f2dcc5128f038a3a1e6c074810f027a23bc45e8eff931614da74acbf30b8617241ea87d9079e2ac41d8835b069e286418e8023002215ec610825d1d2a2dcc5128b7f0f3603a4087823f027a0d9c77dcbdb11dd3a56010801106b604245a8810f1d293bde5eb879b01d2497274ace95177e2ff45fb80e90db208fc7fb4e9587620d3c0f9888d027e2f2c60888ef0f3603a411f88bd12820d9a610c02300223bea5f9c3d5079e28642a987bb15620c7428080250032004404684cb17e616fc74a8ef700de3bf403785010032009426583931841398633786b8984330843728f2c98430d6c011801118421ae4337825d182208fc7304efd8da612e47914ef796de2e7c4468baa9d2b2d445124bf39432154c00c801107aa0234048808f24c6174a5edc9fd12812f1e3ff885e94cf0e541c88093012207ac0f681df14cd2bee1338265178e2bec35d8741179621dc5eb4bbb87620d3c144828114ef46bc1b34a31918e252c1c64a198f762ac418e8501004a008400c801114ee1f8c1ea83c9143216fc2d985c902122eec5928a3109962e6c0468a6b81d2499250cc31d0f7629dc3f183cf143216dc5354a19863a1eec53b87e314320f541e78ab1003200440468bdb0b5a29aa5f1c96f124327b44904bdb8f761f8c1e483d5072a0e4404980910042004408485d317b62ca45df8a35173e03a4086806f1e0e2fcc5374bdb8f761f8c1ea85d307920f3c1ca8391012602445ed8be31632287443c810d1682490c52c4be3802200843dd87e307920f5408483cf072a0e44049809117c62dcc5128b6f01d204340378ef714c12fce74a81e897c7004401087bb0fc60f241ea8109072a0e440498091111a21e45f1810d17e6299c9218bd6937f281c4df4bf38126024408680e917e62edc542806f1def07a47838e958ac63bfa5f9c7f324312f6e01080110212142404980912462180c0868bdb1d1a03a45f98b8f150221e40f4862f18852fce4428bf316dd3a365e9888516e52f6e59e8885163129de558831d0a120064008879f0f3a1e843d18a77164a2cb42db85b30b76023458e8603143a01bc36f8f3694ef008c3d180110f3e09743d0879d15620c742848021003229dc2db85b30b760234301810917b628b65168bc3172e08fc0378e618dbe3c4a5edcbdb047e28e45d180e917e701bc7814bdb95fe))) (q (ReplayFast.packedGroup 6 0xf0c24f8fc188aa2efe5df8f23981221bc5fe4bbf910e21c461b4bbb88e22bfe44388f191162e1a238cb7b11122ff21f2c87115d50a060f2831d0a12180c049808f05020f940d1821715fd0f962198afe850307943e1831d0baa14243018093011e008c008857b0502068c5dd8405086620c412b8ab107ca222c58c8b73152628945c9823b01d228747f4846783de29821f2c0230022095c2bd846685030a0410b8ab08503024c2848603012a066490181eb0f660f945518bbf146a30245aa83bf0f1a28741a88a6f021a111410b8b7b06621024238896b12de231c45f894b11e227ac1c6813f05021f32610d21b13e10f96443888b042e2e1a1bfc35306fd0c760f2857b0a8214fc1f2819906392ac6438887316f5119e5588aa2863b30842338c291fca3c8c43e8871063a180455a431d8c023f0418e4fe5812a024c535c35514d53f0604a8093167a310c2068455235a2d9a791caa316aa2ca420686010639119e30084669843308456b4f13852a1f3461dc92313b627ba610c87d184130a61a983c306f530863008ae687cb024c04783e503452fee4458ac687cb18041f24aff958e222c56b4ab19652288435f86dd094a2fda1f2c40508ce0f94558842f06392ac6551887d15690c76558831d14412ac6594887d167928861df87b3069e1e3c11d8a198f9a0d8c408cbdb13d1119e2338c0510fe2dea233c87d11162e3a1f2cad710fa2b9a18ec6bf0da21b7418e887d17ee30845fd431d9832308461441e58126023c558846714322ce41a783b107ca079418e8a2118022bfc2a08601034630ec2028795110a2e2c2128ae316c608ec3f78363128622fc4ff881095ff30045228b390a12024c0478023004200445e781090c0603a40d1843317162b8c12b81f304763fa2510ca4516720d3c0498091011e0084008857b0c9a17fc2fe81e118762f3c0848a7d0f2a03a40d1810d080a0d947918940863b2ac42338a1916720f940f280930122023c18e81a3029e031218ec3e515fe119c50c8b3918761e5455881e507620d3c18e8509004600442028ae304ae08ec1b1893f118e26447898c010c0621ac442853f0b5e171461f8b8b175e1154510925b20b2190c85d4f13812602442bd864d0b82172c2da81e1179e2ebc5f58a7d0f721474088855909ae42a257fcab108ce286459c83e503ca0ec41a78093012217fc3008c01179e1e6c57f8405086610b45c5855116c62b8c21d823b06620d8c4a088bd12da11c40f88a7d1e070454746c46103bd2bfe23380931562286459c83e503ca023c0d1814f012203120f2c2110cb6300452281e501d22f3c3008afe83cb196c60081e515ff30ec44282171715079652281990cb607ac1d8834f012a024c2bd860124062f3c2ea8b630f362bfc53e810d027623bc45e894106ca103457141e183c20e840f24a218da61b7c6128c2118290f96049808f1d1a0694781846714322ce4558831d004600441f28baf245e03fc5228ae304ae01bc11d8a211e253bf63de923a87cb03947818e8d1562119c50c8b3907620d3c18e80950126023c01180110af617142d58a4517d606a43dc810f080a3bf4219842518762b8c12b8b630f2a08ec1b28941117a23bc09e90b7211a0f948164efd8b7a3bf2781ce8d1562119c50c8f0316720ec459c8bcf0f360d3c049808f004200442bd81a50352039408484050b720d945f58fb3928e1474461898f0a6d3c0e2338f029f53008c00882569e072ebc2568bce9d1b119c10c82171df92bfe1018551143b118450e4a1988ce024c0478e8d143206940d58435085e30ec5c588850432300250cce8d08ce2bfc5d78a1906a62ac418e85091e06196c0cc86030f520dec1e18efc9e072f3c0498091011e15ec0d18bbb080a10d4214842f0b9616c43268ae318762d8c5c58a4517d60cc41a887ef076e10ec43687b9021e30fc7818a7d03da11c44b5896f118e22fc4a58957132223c41c683eb233a04fc14081c11f653c0e049809108c20792746c46715fe2ebc50c8bcf15620244047857b01ca03f452283bd1d1a067c0c98f030b6217fc5f58c3b0a3a043c3c9853713163c8e45e88ef027a3c1e03580c49e07142404a80930c06480c5b18ef51dfb49246174ef598021424280809501260f0c24f845508a630fc31b8a7d0c1607bc834902907be417a746cab108ce03f45228aff175e28645e78e8d0322086410b8ef49def1ea441b4ef598022e2c2a8888518763a563d487f3106d3a361de8093011e15ec0d48405086a10a42178ae318762d8c5c5833110da10ec4428c3f180216c43328beb0c0a188c3dc810f14fa46740f68bb3933611c45a8c8c512e52bfe2338a1915620c742698aff148a2d44917815517662eea5f9c45509452eee2848093011e06940d184350c052ece233831d1562286457f8a4516a2052c2698155245e0f1c04a80930122023c9108bb3187628840d281a3085e19342148b8b03c22b8c5b1886d14fa30fc92c8b0b05863f0483081b120692ece1a987a9086a0dea5a8c467063a2ac450c8aff246e291257fc01109a60064093806f011a176c57f8a211e6d2d364f688f095ff02440478a3d8cb6031250cc46715620c7400c8011143217042de8a45175e023451e4a6b889e0fea51ec06f011e3bd4510c6e5185d28662338a19185d287604980910242490a50ccc010f5e) (q (ReplayFast.packedGroup 6 0x127424f834504261d1c2ed85d504e21bd42618e6092972ac44a5888711162ae45c383cb1f8212724a5c50b0e4a2d8c59c8c1512962b8a55ccab1012a25044438b3516be30445c38adf04820d14206908905862c1a558c50b0e4a2d545948bf715ae252e120840d21352506444888b17f915464a58550917f024c04787a70c0220dc41c81a90ee61fcc45f8941042e252a45fc1e50a1622fa54dca9b24ce2dea54dd25f242e30da549c091011e0ab4540c2a7018d25066008c3f10ea30ba1f2cc2f07ca4922461c7bd117f0f4c3f184718dfe1c921f2c3cb050311541a5849c83cb15ec0f287b30502230c5408471111622fc1f28a93077e2a6c5568b190f1e1f344f488bd12821e3c4458093012a480c5a2835115260efc04781a301ca2fec11d8366955b0d4c3d48a9f878e03f41bd4a9b918607941f2847111162a4c45f8f07080a15ec56343e5917e07942388a8111860a042bd8a9f153621c455c83e5168210145754aa38f661e348ce87cd151b23044c848bf83ca11c44458871110e230c45f8281151a2e1a54fc3cd08aa10cc24f4a8d955a30dc57385b91df90f9604a8093240621c404a802300220f3424f845508a22ae45a08b6b07ca2c4c206823b0586095c84444719502230c45f828103ca2a8c2388a8d1e452a6e07e8bd2951b0f342bd8efd08aa16e424f8b9f080a10c43738ad714422ca2238c1e5117e11c2540c21105012966088919c92972ac457f48c383ca2eec45fc28103ca024c04785cb042a230c0d285ff129622fc540494b811e02444a580c4949f0994524494b8af601ac9108323167a1e3c4a58a8115ce0d245248265161d252622d8c089187024c10a8091129207842da85cb0b8215ec07280fd029e230c3c6878f1641230e54687b311862a6c54b8a9f149e14740888eff117a264c4f485591317135c3e648c3951a140400c802509961ecc048808f118629645908b1d164a0444373851d0f9a279c4638991233a156430684d9097212c45a08b31165a19bc8c68aef04ca292419180c291872b3c1a787b313160d9c4a08947117a230c4f4898f0f9a14dc373851d1735262e3d9823b15a6147429b898b117a27a43e686e715952b3e1a787b3172e1b9c3e689e9117a25041b3823b159d252610a8093011e19340d2814f1e090d961a7878f0f9a20441b248c5918a2522546c3bf076a2a32619c34f06c930863de87f310b523d64fe898a917f024c047821b085e068a140c1e5117e0a0447a8c4310f630da602cc2102792bae5108aea91eb0794140886f10ce30ca140c8f505020c7611185ff06392f4e1a9843107861ea41bd4ae78dc61b9c5d548f58502086445f828103ca17fc57380e515ea23d44448873186d23d65c98a2511ea2a4a57ac093011e00840088109086a06a247ac3c10f66024c048857b0b7a16a45b78b770dce01bc087813d11da23d446388c3132227c43e687610aae181430681e114c12b9e2ff8f12917f0a0445f85ff03ca0a0445f8093011e2bd430286550c3a188c5738bd324c22a4a5e9c1e5050222fc2bd8af50caa188c302861d15ce2f4c371831d1e2630147f94f138126023c0d24c059e0e1014563ca21158d0c76219831c97a7201c41f8b8708663fa2573c7b30122023c00c80110af6118c44483bb17a629045f38ae7021a07b409f80c511da023446385bd132246745e54af58fe61ef48fc885f10b610e422d846108be1cb45e98c0515ea28944448a40980b2a4c4448aac95eb04341e087b3012a024c1a68af511122d7c5838adf06a2099419582c305ea40c40e090c695eb2d1457a8c05158d3c1e21a8b1897a729844448a7896cf10d45964ab5812602447d18fed03823f82499c3230191230650389e6917f1ef41408ab508aa22fc604865b0c9a407c8fc87eb05020794048808f16ce2f4c7838c3303ca252c37182810122023c00c80110af623040628265065a023452485bd0f1a24ca5e9c35112960efc3d9887b148229e40868445118209941c68adf129a104416188bd12b20fa2573c091011e3c1a55ac1e515032a0443f887b170d2a066198889171d29261df87b31e25248e4ed8922917f079445f8ae710f62b7a45fc4550502079445f88c092972ad443d8aac92672f4c43d8bca9183088c587809501220d242518393062d22fe22a8c0903ca29241e087bd05021ecc460887b06522d9c55a8a8106a20b0c22182650dc60e344a5894f118e22fc48e8933052a0bcc035872d1e0a2182460c2811492088c80f82e311822ab453c810d1e31230611180930122023c2de80c91182069278cc32504ca0a04111901f08aa30240f283c10f7a1ecc04a8019002215ec0468f0510c22d9c53c8bab0e5a0d4416184430dce01bc78c82f50376493280fc0930122188c0f04c09812a024c5f7c3550ffe100a524c1e5149221ec5204b3d967a21ec59a4b0f960e21ec5874a81821e04345f78a1d15012bfe5c9888b18110a060f2828115fe11c27ffc96f13d727b44f54aff95fe07927fec4610aba18ca140c1e505022eea602c095064a0b0c8624bbb97762ff443e8c32977721ec4438c0496cf2d9c43d8b5e85030a042198bba9fef1d041904ff3804200443f988370f4e1ea40844fe98a1630dc61988390fe61c947f3c7a5106d2eee10b831d8126023c0d4428183ca0084008831d0502067c0c981091776) (ReplayFast.packedGroup 6 0x2c945c7886717252c96439887f18852c8604e807311ab23544fa88c887f711641fd4b1d88aa127245ec2171179299e3dd85c914cd2c6603a8b1393ca23323f4c7bb0fd12c3e18b82790e8522f604788bd1e9d281628485010c6e0de431848c19182281251ac87714692c2e3dd91b4946b222461f4a2587aa46d2233c23b210d0de6049809108a604840ef436586f22dec1b28a3486f3119c1bc8a2488cf07cc2334b07804a008c00880190a02046469b4aff84760b0c84343eb86a20faa57ac09301222bbe1ca839103bd25ce4b9897515d7280c4054a858876110452e894915092b9e4b58ab5940e2812558c7bb07a61f8a54dc1c102d529e610d84a094df085c250497993ee25e2533c70323d129861d281de948b26144f288d894830274003816a942b25cc4ba8a02928727b44a1498b81d230ca4abca0712ad22f60478091085707ac064437983e228521b2c1ed03e629ba18ec095012610ac901428184e21ae210ac28103ca142c049808f0af60d9418e8b87042a16fc3d385c10bf616f42d48c2f14822f9c1e08873021e30dc3f9919b106e20cc53c840503da10d459a87250f1e0de432a81a501ca299a1bcc7f30f7a217c54d8399073e1bd45874215850217fc1b28bcb05020c745c38093011e15ec1bc81a5035607ac1028215080a10d453c8a41166a0ee4086879b01d2299a1bcc36503ca0a0418e8b870a16008400888bd042a0644084883906a60f143d4837904a21c9245ec0e51796024c047857b03522bd421a85cd0b9616d459a8c2f17562f9c1d7879b0f6621cc28e8eff186e22f48cd899313d229e44c58a4486cb0a0418e836494b3114457349418696128a463c3a102b50f963d283cb06a610c4128837886cb0f9414081e506ca231c530919b172621bc4a048c786ca0f9414081e5118e25065c587030b7e1bfc91f8b6e918f0d941f2828103ca142c4378b930f7a1fcc46387a70bf620cc4a0865515361bd439249418b522ddc2808019004a16f42658b6f0bf61e9c419850b1e2614ec39286f50d0a2e0c3c284b915dd231e3f987bd0d7e142c2848025004215ec5b988c716ee14ac08889410c0a193455183b516321ea4419872506a62646342878492832dcc54d86f50df629645bf48c78b6218745b78a9b0dea12c45bf436587ca0a040f2857b11862e2c3d9886f17261ef43f9919b14c20d943b687870f4e1ea43d28b7316322dfc1da86d50f9a279c46389911282217c54d839f0d7212dc5228b770b6229662588b6e948b044428e85589283181430e8a5916ed0d963f987bd11862e2c2858a4516de1b841b2885f15360e641cf8b0f12822dfc2fd923c86cb1ecc049808f0af6193432a8837080a069421a80e516320ed41b24a7d902230ca522c5bd0b962ac42de8025004214242d8852b15d5230e3dd8b0687cb0a040f28509004a00842bd888907ca1ef43f9894911862c1c5b1843b156a16f42e585b1179e29145f5852b0772043c3dc851d1562217c54d839f08c2117c53e8b0b03da2bac197876d0f521ae459c84b7080e2ecc2ac4ab18126023c5584aeb8f7a1fcc285885f15360e643c2866f0bfe25063f98940956b1ef44618b070fe6142c57f8271156a196c32a885f07322bac4198725161f140401280190cde39843c2855f09952bae5d787a70f4a2baa55acaff0fe61ef4280802500420064008901f14fa2c3c4e484cb10be30842d485b50abe0e643578bcf148a1e140f687a9167204240748ab4961f1ae4730876d0a1617fc4a04aff9536195430e862315fd2c1e1e98ea295ff006428084cd012602445d78c2517d629f436584b920da40f40d88fca91871fcc3de85090a02024c04780250042006446187a50dfe1bd43808baf184a133454d864d0caa18744198beb0d0a12e457787850a5614ec0d24aef811e39da461c093011e230c2de85cb0df62a6c558c64d0caa2bd40d24a9b8fe61ef428585011561230e2858509004a008c01088c30df22ebc60a8aef0f4e2a6a577c7f30a162bac2fd894094cf299c6194aeb982a2a6e2588bce92831c9441948c38fe61ef433c87050f3a16fc2d9852b11861e1441983990c9a217a1f2c87711120a040f28c3f0f760f4c3ce87e30e0616fc57183e485030a0454d850103ca0a0447883d30f761e743f186f9004a142c0118ae30cf2025404889410e8e117c1368347062d2b9e1368345062d2b8e3dd86ff0fc52b7e3dd8ea295a70f44567c08502b52b1e29c8784850310cc1404ab98422176a50cc7b3076a28624a0c7f310ba250491c4a93855a031a4a0c7f30a1214046108ffd10b922fe3bd8836850307941408353078a1ea41bc825106f6024c04a92030a161c9441c88350fe62efc07e8193117e23c45b18ef5148922fe549866a8503079445f82810f760f4c3ce87e30e061bfc4a08bcb175612c46084ab190be30844a5c45f0e8d25060088093012a480c28580230e4a097c41a8ab10fe621d41f2cc1d176e12c45eb428183ca23c41e5894107ca300443a8281187d0f964a088bf0046004455c825f07c9250645f802300220f94563825e91e325045fe88f1185d25069248941110e2dea1f2c8bf0126025490181e512962b1c55c8c0110ea0f9461f4ab983ca142c2808bbf1282221c3de87f315722dea563c1e50a1614045fe8c2f11162efc5c387bd0fe62ae61e5845510ba)))) (q (q (ReplayFast.packedGroup 6 0x27144a7528d8a3e15ca945cf73032e443a944c67b0e494a1e3878724a50b0bec907414782a6051a941c56f024925de4c08976a5031a2c392527f84560b5a93ed20f219149ee22b9030a4f308cc3c252778f4e20da93ac981119149ce26984e30992158c886411f90060ffa08dc3ab0236047c0165271a3520272937c8fd11b60272936c0d302d549ae46b809ca38f471c05152698f56153a933c227058d499635484c8a37b14548de526180ba00b292fc2d305aa08941ec88b511f605ba92ec8c9130212f292dc0492381496617782c6a49b25644b65249845200b2921c6ab0e8d48f6069816ea4031a7425f51db8e6e27444c3519d8d521d1a8c3c0490139460628884caa2ef2724271910ca2eb144c03180aca0db021c2654eff8e360b5269ac2ad011932760e08a9b000e0272604c6a909992fee04a805d094e48f2551c7c1230128663c78a18940f160455149fd8a3241b24fdc0951689053601e814c93ef145460446398f6e18e24fac2db1ee1272628789c893db1ebc69a49e58b4232724f1c7b722e91a8e3db86a28d431edc35045578f72155a4f0c7b923391f2e3d987ca8f9f1ecc3e747c98f661f223e6c7b30f9915663dc8558908f1ed442348498f6a2122422c7b51089276e361918686d30d3c1b44361869e0d821b1c34f06c50d9e1a78366937b10ec8bb49b586aa2fea4c6c51923b525d604a8efe92bb25d44ae492592ea2492484c97512111d9e4f68766929b27b44a6496993da2632498c969126124064b4890091d725a447548df92d2237a459c9f7116524564fb8914933326d44cc498f936a263a4ddc9db137926ae4fe89e0934727f44fd499f93fa26ea4acc9fd12b1240e503890292cf26ac4b348b593ca22d24c2c9e5133d254e4f28984916327d4458495193ea268a3b3c9e30ecd0e364a9838c929f25441c6494d929e0e3245bc94d0719003645b800c916722cc00648b99172003245ac8b5001922c6458800ca3f3024c04881e0944b1eec5124b3588962cd2140c7bf05012cf62938b3c9de31ef47784ae387a62b8a514c6f1145139863df8e60a3db1ef48fc51dd8f7a4772699c7bb1a65477e3dd91dea3c71eec8f651e18f76478a8cac7bf23c10afe3df82be82f7024c0bd42d7812a0b5a168c09505a1134625384d08993129c264518b81224652056c0910159216e3de885a99030eec640440386aa100a200c3550801218e3de886290bb1ef442e43fd86aa0ff216ac09505a90b6604a82d885a70254169452b895214aa3f3c7bb0fcd1f8e3dd87e28fc31eec3f048618f7a2182071c35901c51f963dd87e486f70d4c1bd46b98f7e1ae28c2c7bf23151af63df86bc8d6b1efc35a517d8f3245f28c1c7bf23091ade3df86b68d771efc35d44cf894e133a265c4a7099519e62558678846b0d5c11a517b8f82460a612c7c122f515c63e085708af31f042bc45738f8215ca2bbc7c10aed2e1e04a8c248eef1ddc5c3421590ca0852542c43f1509079643281e4939f1bfc90049a9939e26a291fc5110a1948a62f09228a47b00fc115802c93a326ac4e8523b90821ce25afc5170bba19445af52398a320c1c3a35237808a096a5c9c09517251ba634e86e8a46b00bc099807291a725a44695231812a1c6c17e82d2a11b013c8464261855a096a12cc261002a0962917c1d1075548a62ef8784a44b0024038521985660eaa90bc109034d47d649788fea3d30b8c19c4955871a25d44aa48f993ee23e28edc3111f4546d61e5849a984b1c7461251978bb61c348ed8704a18f1c34385866f0d7942ee01f82ad04c142de1468078a13712a4286508d826e1374039508986aa465a6a8c7fd10bd353e6a78d3d10e23542843c30d075541b642883150e9140b6229902d03cd41861e68f0702b50ffe1aa845907fd417e1ca81e2a0b304dc039503595122b241958abc8aeb1f0428f85ab0ae940c61aa83fea05b0e5424d50298f8215d2811c91103e923de47b80ed13ea23827fec469067d3fce38f87849fdb023c11582d6938727b44e14fe98a3e1e127f0c7dd07553f0614691b893c327843b34fa38e361d227a7c11508ba077a791c01d04b53c6600e8256920f26d44834f1381da238e465807b93ee238a03cc07b000201e2783c3a1093523361a188cd13ca24ea782c11523e923964f288e4932b27b44ca4eff89561c742864efd8e3e1c743c24ef583ea3a8e47b89f5121539de3ed88a49a6f1c6438b8784988711a40fd4c3f8786126a61bc0d301d5309611982d89813216431b4c01909e1d225fdc7f907f92fae2868be789561e125ebc71b0a19107e1ef841e92c327dc4b04bcf879a126a493c41f124e27d44af4bcb879612725e3c043177f08ac12b4965939e2592488c9cf12212eee49389f5126d2ece2ee8636973f015c0664b9b86222e5e38d920c97271c6c16c4b8f8f821ef431d4b8b8f821ef43184b8787361e0435b47d78fae1e125c1c42f021123f64e788fc90332064412878496ef08ac12d4b738fb622ba5b5c485092e0eaa5b1c35906ae00b249ec9ab12792d7e0e6863296ab452c31f9142829b0acc0a6808c968b1c54286463984ce45d231ac63909fa18d25a0c4ff0a0e18ca59ec11d0ae52ce63de845b178d217e3de885e966b1fb43da88690e66211254fc353153d2cc6049809507f70d541fd4b29833206442a54b25a452) (q (ReplayFast.packedGroup 6 0x6ec05050678e3646f281cc70f0e91401e38d92c29f8b47d40b74f7389ba497275bc66f0f093ad62f3871f0a1933ae2b384ca80a7443c7b9819d00a50ba61d281e68473237c979405380a63dcc057823880a73f140298f73095a445488782e92222062c945906703763dcc11c803b017a43a402984d3200e00dc047903901a605ac47d88fd11ca236c07692d725e6049c17182eb05ca49f40238055011a445c864910918121c3c169822f25c20b5415b85e1072240c2174cf73237e08e480380372516419c06981b102d623ec47e88e511b64bc404e910d00aa4d2c884412f85d60282029cf73047202bc7b9910f03164a2c8338fc51ee608e488a80bd21d2443c937910900ba401c01b808f1d6a3adc81c80d3036205ac78f88fb234e23f447c910d11ca242c46d89a509d64d2c09792db013a0284265911103c2014c02882eb05d2154c4aa91170c1e184c50892e10c8621142fc87ed19d54d2e02e84a709d627229a3c00b058d49be7b9926f0316443a9a2c3b50f914d0e17791aaa4df3dcc11c926f015e3f12937d00720724a2c83381b100aa034c937527391ae23e40b551778bba158c889850d0ce6134278fc0d3006e3c7a889c56326921adc2684f1fa5e223848d3816a87cf0f9c07642399ee6443c11c91be88cb13a460443e7800e01ca11cc23924e6018c8878f1f200e4a2c83380d307ce45dc888934111f6469c58988e51216119426984e51812444a8bbcf73011e17749709114929b17742b1864d09a21cec31843e7a00e034c94590671e3e04b401b83e722224d0447d91a71626239448580ed095a119680380372516419c78f812d01da14d411c8f731d6a3adc0398079009601349a3846505064d121f3d117200e034c11c927300c6144c253910f1e3e4d0c465890d13960f9c269917687cf08e493985131ee6443c253808f0bba1434302900701a6018c94590671e3e04b401b8eb51d6e01cc03c8009009601349a391132692443497888e911c224bc8d3816f222a05ac38a81af0366432405683e701660b8c87482c705160cc4199894d03fa1ce45058645108d4d2625384e913914d1e7b9828d268b02cc87453438bba4a2c8339007025a00dc03d92f101da443429685630c9a18c4301863308c23bc44139114a4e74424887934324e644429a1d28b20ce3c7c26c9007009e00dc97388cb11f23dcc8df934181a64c42939cf1f009e13649459067200e00dc97388c9130212f42a988cb11f201ec8878f73237e443c2ee82390a2e4a2c8339007006e034c978910d0c9a18cc0d7816a84733c7c11c800f002e443c7e2927322123dcc8df90072516419c06981b1266a461c26984e311ae443447c89c915364442939d28b20ce401c7b984d9266a46fa11cd10f26824d0c8848f1f1f8a3dcc11c91bf831640e284cc2ef237e496211cc4e52226138c88684d300924a2c8339007025a00dc06981b1230e235c46c88db00f623e44598b13122203b40758a9b044a01c40fb852d06b6444413f82390c7a143c939856321321744378825ca6833c7c7e2928b20ce401c99a934120714d0e78f8fc52516419c80384d9266a40e4887934183163dca99fc6dd0b4d4cf617791c6a677013c01784df240249d497353398e6e4cde4e888dca66b00bc02492e7119246a497b53338362461a998d2ff014149ae02a81b1116649aa997c07106b609fc12b532d8c9a180a995c35b04854866090857682b30a8490c414b82b2052c1d54beb90364b545f5532988de4462993c52b0f094c961e3837aa64712c45c0532183de03b2189c313062a0eaa98fc53d25a94c761ec8168a10f0c24843531b8b0607da98cc1db03ba0eaa92ed08d009e155492e53178ad214aa98ac3ab0fbe1c32989c24f0059119609680eb00f20ec41b1893f128a28c449181bd051e11940fa5311836a05aa987c6590c054c3602f8061075548be0ea922e932714742ab853711ea264a984d30901194c2e22d87ff07f949be937816aa6130ac4064530782a205141d5530592aa266a981d1a3014141662719058a5c3129c9705301a5e607dc97fc91111b54bf646491a925e54bc629992f0a45b00f4916412f825e07d41d780eaa5f700fc04682a501914be603383aaa5ef06c404e52f581a603b2979c1bb01394bc609880eca5df157429552ed8e1e46f604991bca5d708cc33c52e9851246e2973c12d00e54b9613683189813144460452e385ca027a073c22705b6090c07388b4a5c31c3c91f52df8d5a133a96ec8e511f54b6e288850f222e444417592d6a5b31e8c1e487e485ef0bdc16952d78382028225dc69d09754b5638992d38e221e12968c7ad06fd4b3e1198694a59b095c12d868f06f54b2e4138726a59312fc171869b0e8d4b1e2aa84bca4b3089c92c52c5a4521e14389850ca5870c4416c52c18abe14aa8cec70f0a22467295fd25b11aa01c295ec0db0a554aee013825aa46f48dc1bd52b9897e29148d552b78bc2178c81852b58e2a0b4a959c81b0f094ac6390850ca55f17ac3c2527d85c60b9493e52ad8622483a955c9c1133e1a0a954c723254f20ac84dc81b2452426c3c252a583820272951c92f11d14a8600484bea53f209c391529d8fb6197c457529b915e22b494cc7f310c54a5e22d87ff10c526463448990a52b19bc35b529385ca46aa948c891106d4a3e27f8724929f) (ReplayFast.packedGroup 6 0x23744e88738a837007434984cca5d300c497451dba3b64fe24e9c03f16ed24c649889d2a833017426654178cde1ad203bc07711c7238c0755275a4ea01da8dcc04f09be46e493a9200a66306c499881faa82b0f141bb541386e2095aa08c29b0452095aa07c0d7028604229fdc71527f5503634786870f09502e1da836692ab0d442228954a81311344245407837635d20dcc1b9230d50161f982d4a8071a3c3439228a8031c3c9a88d510a194ffe3459286a7fb01548d489812592027a11cd39b00aa08e44c453fb84560fcc16b53f9809e12fa9fbc46f0c8a07f29f2c83103454f6e11582d0a76316a42b953598d161caa97cc0e10a554b9e414872aa5bf17743279110a32f17744fd49e187664d620a0c11113c104e60a08385027144561da87ca9bff019c96f4dfd80ca4be26facad3074a47da6f9c46102f537be0eb817a9a1b0f7c6b748239056208c567d3f51e5d208e41593db1a1a20ac89e879d0f4e20ac2ff93e5159e37bc83b812d276211b46fe81fd00d603943d28823105e37d42ea88c71be537f64878b1324e2012488a4df388da37f44438dff096637ca6fecdfd096637c26facdf5222b3e2c0598fd49beb154c01b804925ce23248d4898125e612f48918563229d37be415882f22292b3e41780530f3a20bc41187a50f4e20ac9d885ff27ca34342698def159e3cbc89e85db010a4e8a567c79d105e208c3d287a710564ec42ff93e51a1a37bc3b88acf1e5e030483b4acf89a603940f5913d22aa176c2e88119232e1c341c88ace9bdf134c072806b09b24f6c83b846d227a448c2ed85d1118e158c8a786431bea12c46f74d69810e08440ae4d0da7ca17fc9d8882b0f4e208c4178d0d00a614cc5378d6920ee371e0cb8f8a9a1b20bc3d3882b276217fc9f285331a1a0d2c0298d6927b641da686c82f0f4a1e9c41587a91a1a4f926b4c46d0c8a37ba686c533222a0964855835f1ad2371c11e8d0ca7eb02f47c553f3843a021c0ae53f18bba143c31853ef817a13ca5e5c34b17954fb602784d900e54f9641593e4a7d7009c00a8108a7d30a3c9f3cc3b0f994f9680a93e3833a3e2a9f0c51d0a6d4f7e22981e3072a127a9eec0bb1f154f6e05f8f8aa7ab4f5489e523f894e48fa9ecc0630a26132a932c51124c94f5e2368052a7ab138c79753d3879a127a9e8c11920514f3e1d0839102c54f3602792c6918f0f34463849ea79720441b353c9836205a29e3c02704b94f160698a9aa787002412153b19056208c8ae526b8382461a7b8c59b0f1a1f2a419c5fb0f4e20ca512c5cd144935f6311846110c134969d88d290d9234926bac04924d601d266cc1c107be33626b5c6a90e8e0c5c03184d1099a13a42b94c97992e3dc26b1cd631afa35ac2038d749ac7358c6b7840f1ac9358e20584151ac5449e26c911a9e6b449c26c8f34932718244c953c19e5a138c89d53bf8222281a653c101194d045e7e581c12079044e08b811300594ef6185830f075532768d391a919394eee142835f04953d2e48b88fa9e8b1a149144f3f9e7e3d147cd8e3b1e953dde08e802c9c870d5c11992289c2708cc1694e118d5e1342653c7af06f9325e7bb82e11ec532463f69365101a268c5044c8f994e323c7088c910b0e325a708c58f0b12386a647cca71c22323c2d08e12994f4eec7218ca50b3a329a721c5a30b3e390a9ddc5850b16163465653b98c0e27829dbc4d71ef14e9602a80a2a7474e949d153458f1e4d129dac8c514054ece4ab89f8a7631b8c3668e289a931b2c37086e51a914ebe3ed84ef0bb14eb63df87bd0e854eae0248074a75301942664e3f8dee170c3f34e3b81a638e696b8ca3a34a2a6a4f2cca313ca38e42c485831c7d38e671d85951c8527962cd89e50b1e38e29d3c6f31cc14e969d293a70dca1b5c6a253a7a74a352c36f8e50a74b1b8437386db1a854e8e9d193a51c421b7471653a58db21b8c71153a39a4e34a436a8d22a743018c4e4539f80aa12fa5ebc09517ad4e764208610a73715549ccc05509794e5e38a82d6a72b013c25e5393825a034c07688e123524cca5f1c3b717c54e46275808d0b76132a9c7c3671df604f29c6c7030b8647829c5c78b0f8d4e2626c8f26a70f09e435b5385874a1ae29c1c06f0dce168c52453818fe647b630e91eca6ff09b437f82b6984b18748f6877b184916be28f85af20512f8e14a8be308f14df608681ef027d4dee3fa87f70a194de61ea85bb02c5081e10380a703cd4dde2258844a6eb003c00e825ea6e70b9c164537189da0174604536f8fe6224c419536d8f1e1f329b5c77f074a15b435e53698fe20faa9b3c44f2061086e10d842f093d4d963f68844a6c71e4c1dc841513154d86436844108e94d7e21f8474a6bb10d454f527d8f1a166c439927d0f954d6e2c987caa6b303a409d43ff82e60ffa9abc87f07761f2c7ff8474a6ab1c3c39353538fe6217a9a8c5dd0a2a14329a7c7f905ad4d3629591bea60b196488852db89fe4b4e5a0863108c22172961c9231289267e147899f0d0544362ee910ca517141c392499f933e247a93ecfff08e549c601792e6a4df14e40abc53f25a905260ab8149075549ae93888c8a4bb1eec38351bf8e561c943fa92d2a37b089c459511781a649aa888c8270c05443e1138246a21b145c31951098caa18ca2abd3050aad43a68d48936a193))) (q (ReplayFast.packedGroup 6 0x142c3928c110b22083c2808a8515262a9c1a583470df22dfc5818c0d0e8e220c398917295272a1435f8adb1822083c96c8b2d0f2a106428587250046004412f859106460ec455f836321822514441892316fe0a3c1a4826516052a16608850b0e4a008c008820f25b2097c8f591e3154e2dfc55f88832181164628587250b222dfc508c21724a1164656d836124550c760378294841f083c5ac8093011e025456d831d1fca480ca3d8b7f18322c0c20b83271eda083c5ac831d1fca2dfc56d947b16060c9c04980952406306420b8b31150a252460e88650b222cb41d7882588e61fa6608896b156a2cd22c8c20f16b2024c04a831d08021dac8d6839100460044412825b24650c761078b5912923074a498865012a024420285910646123c5bf84410fd20c7460c8825154e0edc239896b156a4d943968a1108ae3044190872f04f23032508c20f16b2524c2c8848f069a20961078b5912923074a49850b011e14041a38c110e922c0c3998f9e8fd3083c5ac8949183a524c2c8848f16fe1104191840510ca2cb41d7847312d62ad43f4834718222c0c59a842d18311fa61918b7f129230742208865165a0ebc239896f1286024c04a8aa7157e0d8c3ca8c190ff2100c22b834c8b232b6c9158361084a2dfa1b0c3351821083e0478091041e2dfc1b0837d892216421b0d493041e2dfc1b08adb0046004404a837d06960d2412d8b03291a0b0c865437da9260d8456d808f004600440488c9704b651cc0634361841e2dfca49808f004600440488adb04be0d841be8591891e03221bec0230022097c56d808f192e3d941a48b0286c3023c24c8491192d083ea49837d06c2164451c8219165a0ebc56d84090876219404780911eae07b45398a11041d16461b0802300220df412f8b2d15b6524c432808f0122087c2c88f5714e61fa455f8aa7010a03123f4c093011e024479d436197ee1fa410883d908c62b6c204837d17ee1fa41008a7308762cb41d7886503d611d44b78b4d128628e4086882518660d8409d87870f1e1e6c55f859f182a2f0c553938d1745209659680e91786209455f8aa728c216842cf8c1517462a063d0938c904b008c008825f011e3d747b08437104a2ca42c4851f17bd1fa61be8b2d15b6524c4328f5703e207cc5398a390b230ebc204843b012602448fc8af50c0a3d3ca438115160601ac042815f03be0c9c55380e508c226f413287e918390df656d840908762194049809128c22a042c88aa7076e0cc4239896b12da2ad44d18a9317ee0df4539820123f21814a2e8c1d143a11845ef81df0b122c1c51c437d97ee3d44108837d1472513c2d08c149ea32fdc0f884091ea20df6204846310ca10d460c87ef23422f0c3d7810506fa0f244574a9388120864a2d8c190fde5214608420f841e407c8fc946918391646540808f012216445fb8a930112498a549d46117462a4c51c85a30b32163460a8bc317be1e8ca27851f107a067c2a34a938b222fdc1e29461010a329c10f8bc323ca15fc5ef4591878a51848f08ba30b22167c5e18ca714712a06008802304b651cc540946115b6102421d886518220cd4239896b12ae2ad490f8bf7152647841538fa71745487e90f8347160651f48cf8c1d0fde224c60c5473878a51841568089010a2e8c51c85a329363052549d461011e02445fb91e117462a4c7d351e1a8e647843818c149503023c04883bb0772305451c87a3010a2a0434c549b8f461f9a45cc91b117152663c486e30f91525e132828ea92b1e5461954938a161c92a48c3bb0f12102c3f7897308e9523e3c78362a91b0f0ca45c7a92465522644f83cf1615521e57a811502c53d96596808f012a2b6c161840d1ec9432e60c841121955216441880e9ea3023c7a84f478126023c07281a28fd325bc4b5894312422ad4619829528ba1e3c35f88650fd2305279dcf3b03623d1a7abc08f1ead3d3e04980911e9d3e9e2ce8591182a3e9c5e154838b4252063c79114a8ff0a9412d547d8e6621dc3f89376a8f7024c04a8fdaa8f3117c430547790da51d63f68846a3c351cc60a87a323c151ce2c385930b422f7c5e18a390202022c903547188ae1d22a37c02300224b648f5825ca8db25ac55a884494ab070452a546ba3b20b22508ca1101922d441918472a8d31814a2e54678f9651964069463934627a2981d30324b151860478f82a6af1e249ab4379812602440f085090a020de445088950c61517e1d28320a8bb1fc4423504d83764132a2dc093011e10d42ff81a8a8b31ebc41e5457878a1eb4128837ca8ab1fc43058846a8a7114c24f436583d647e41b2545187920deaa27c3c90f4648caa26c2270485512e3d78105185141f6490828e9fb7115c8d64fb1a0fa3ec40da8fdaa0fb07040d8907ca89320c43935447894e12a49e8544591222c2a58ec3cf11322c72a21c18b03c1510642981cf0c6d50fe8e18055148a4802a1ec8df135950ee05090e9067d50e601f836b0552095a7fec2e11ff950de11391b6905f20bc3c254358b5a20f2a19c063005950c61b582ab04ad50be11382caa85b43a419e53a1894e4e828edc69d05ce476aa15c0d311f205baa14c3a50569509e1e38376a83b507404f54258ac64fc2a11c3f705a150861ef82caa83f015490041b78a0a00b2028c051036e0272699c5cd1a653c8e0078f22a83b) (q (ReplayFast.packedGroup 6 0x2dfe031846496cf01249794b5980c64d22598c4a917cd2cb602492fd20b12ca625385130bba19342b1850d168218c4301894d03ba3bc2587c12d25e92c0e3d087e095eb00241234adb8e36475a556c7470e8a118438c81798c46217a08fc179023d2a9e141804900622a1403a4a9389b24e62542c8c923524b8a539c227267928e60dd9300942308249e9474b8a1e145435a47458e9613fc3a24a05a91e20449a249f9894e019c92449698aca18ca499c2fd172d22f63c887998fde202a061c799081a030a412c60902811fa63d781012649192e134873113c516e620b880a8b231e2c36e8379877e1f2209fc419018709041b1408b812602542c888650116306409f840524062d6456d8409081a2dfc596889f0186512c5568c1514162f0c51c89eb06c30f047b8420f877e1b8c3e740c3812602540458c19027e10149018b590b22030c24c8360827f022c60c859110ca083c2bd809501220de45bf80530b7230744a4889116b23054608813f077625bc4b589eb12ae1f2c3e7875f0dc61b245538c0d04e22b6c8cf8b0308be3fda2dcc08b1832014c2dc842d16b116e61bc8b7f088216440458c1900a620a44328093012a024409f87f112d6255c55a936928ba2114302872d0b722c0c3258a7308ba517c0f4464b8b22083c30581b517ee197c7ab45b98fe20de45bf844100a604fc4b5895715260fa21bec54106f50de60458c190b220244450889517ee30742dc8b59088e0df4508849901860de45028a0914e6256430593691f8e06c4834437d8b22023c048837c8b73024c04a842724050d862c8808b1832225460e8c1110ca030c22387f1090a211455f8733160504fe09f836115b504fe0458c190b2221944de8b668187022c60c859110ca228444a837917ee3074539844728a9022e2c88865041e15ec06187bd027e2dfc22a8899182a30443c487e90c9627fc4f589690f961f1c88a83c1077e1afc36486e1165a28e45538c0d17460d4c138808b0b8a16e48fb814917862f7c2478f4727c11fa6061894916b2104456d464b8186164409f8b7f113230543c4894916b21fbc432880a827f030c4a48b590fde1644432840b08761fa45fb813f1606192c51c83b903e611d44b58957233e2b6a325c7e917ee030c4a48b590876102c107857b012602443258c1526ae07ac0f88f0314e5192e4038591041e142400c85010fb6171c2dd85cf0c06132c5d1911d09ae451209fc7e9100e083c28480190a02209409f864b1472171c2dd85cf02aa180c2658ba3223a1364794464b8fd22fdc45e80c30b22083c4a48b590876102c432857b077211d44b889b30c9504fe3f48bf7117a030c2c88825041e1f6c4a48b590876102c3f788650af60064280893314720ee423a896f12da2d344d191a1178616b42e18bdf09962e8c087813f20ea137c835493397ee201c10785090a02171c2dd8f4f0c062f7c53986330c12420245ec1eb03e607c451c8f4f14e520963f48463100e22bc2c847e9818625245ac843b08161644432820f0af6225c4fc87e9182a25bc3c489eb0f95030e45e8b7f01862c0c412840508162a12412c8bd100e164445580c31606307445e8b7f08821fb42c88865041e0254048865f0ca627e48fc8a730fd225ac55a884528ee1cb4306831b17be0c8c2d485b50b662f0c51c927d18291fa610785910cbe27e4432808f012224ca061cc1d117a2dfc220859110ca083c0478091104a030c32f89f90fd224ce499847293f3083c1dd83b9182a173451c4825882e2b6a061c591117a201c4548bf716fe30743f68865041e15ec0618385077228e42e385bb17862f7c8d093b9242627e2061cb0f17ee209445e8b7f183a2bd49b0832301852c3e2c888bd100e22a45fb8c1d16fe1104107896b16522ad45e194770b5a181c5ef40c3811e02440f581f30186021451c4af58b2222f440388a917ee30745bf84410fda219457a8bc3165211cc8c78b0e9653307445e8b7f08821fb42c8886512d625b455a89a328ee46843058b0f880a102c5398b3116b12bd65fb8c1d16fe11042c88865041e142428085ad0b8e2f7c31883650c0e11e45738846904b22f45bf8aa7076e0cac60e84410b222194107882503d6197c23c8bf712d62ad4a3b860b040229ca412c8bd16fe0cac1db8c1d0882201c2c88865041e2bd4202882495eb1424049808f0352068c32c85410c0522f657a88bd16052bd62288349157f142c280809501222c3c18d48bd983a201c285850105c630443a487230e662afc45e832915b52afe2c88095091e2b6c7f28b590586439a549c2c315b516461078591042a306455f8a9318392afe107859103ca2afc1e5845515ea2c1e10b84a295eb083c2c881e506962afe1078591042a30645bf888318212a4e4348c10950b51ec5ac45918a161c940478fa0841f142c280820f15b616445428c1515262a9c1a5834716fe30443928b0311122afc1618b59129230743a4873322e52afe5428c150b222a4c553834b16fe3044444820f011e02547b54a93841e142c0478a930e4a3e82549c50b0e4a30445428c15077e083c444887b0dc6221c4378b7f18322fdc60e9381233611543f9935317be29cc41986050222281c5e14a85841e142c011801125b2097c6088725150a3064a44879d16162dfc1e98aa7157e430443b888d183a2fdc2ff936e950b) (ReplayFast.packedGroup 6 0x541e228849ca8df1eec2ea48e3a8de51f47c588e321e930de096835f186d238e4719076a0f711ac83d4ea3836a07d24b4cea32971238e79788e312d154168db8bbb255525a64b4914eaa0323e49a0950292d325a409691470342014c23495031deb06d477a9340a91b1eac2a35485826e04b4806494d87b205ba471cf2f20ee253447191472a0600cc89e813721560a0c03c88cb00f64234a49542b8a3e40a2846c53325e9238e797894d0122238c594d48d208d238e89e907711c625a680a819d228d238e09b80330a66034c931914711c2239c0d091a712fa233c029816f096a423491a83df0cf6448c02390d9094e238a4a6cf2f0066451c83b864d033a4054096894d22b625a4855828300f2232c464807b13022ca482381d7221a154c2b1939522452ca683b819d202a04b4069950101da013c2968b29224525a60c5819d202a0684029904712d2436417383df05ba5214a358751119245549388b59009e448a4a6c19d202a02444a69271119650ac85582832a02540e0c59046aa0304b4069807706be5242a15c19d202a2e6c0d090d900a6062ca159046929b011c027894d224553fe09881fca9fb115443054ef8a7653baa7dc801080153e60da8610a9ef180c2d688a4a9eb1acc26854f387be4e4aa78c0d903c553be06d90caa9db1f6c38354e592aa266a8bbd4e509f12ca62ee851300c6129c04885630c9a2ca48bb93f1221a180c1d283931122056ca0848e3808608aca70825f005a09fc1ad80cf11c601e2a75c22d0cf153a61ef816c929b129c4a654e785ce52d2a15c3df285553962b184d0a9c71aa426854e180862dda955c2e705ba0cfa4a6c94d26a11a8633692ab0d41537e27484cca9bb26ac4e08638a9b720ec45354d98a321ef43df83110e361d32a6bc469188616540fa54d5807e13bc69a54d387420e9418c54d181ba00b2a67cc3b0f91533616d910ea8ff1a74a3f54cb86a60d5c3b887810d220972a64c39f03c5531e154829b07555316277922ca9871554a434d0786620c9c68354c189de3032a5fc22b1e8d52f601680d7210d52ee0a180d7024952e60da8c42a96f089412e54b585ba5212a59c62f1151527601f82a9293952c6013825683bb0774a57c31522e952b673584d91d7951062899440a9572cf401654a99d76135c768546fa8de51f4a51521fa24e487c79054a781d623944b154a585ce1ce2a51d12309b23cbaa50c00b01e1527e8d39340a93711bc32181fa92d317740ce864d0a2e0244021822b0342526c886863712d2157484480e31fda141416880a50059526e11580a7241a0b4438f83fea93303740bd546fa8de51f47c5949b293152761b68256a937018c9a493d4a93352348a390471e5e453c83b8033095a23dca49c19d202923de096934101a623daa48c1a100a5523e16e83df26e647d49c9548d8316451aa43c1b50c1d521623483df067e51ac49b547f85ce1cdaa3ec0af1f1551ee229849aa8ef51dc26b84e51e4151de89084d91e594ede9db8f88a8df3e2c057946f22a951ce2378342a8df1394797532d8e1e4cb2a34c46d03f551860488057007e2d8a989c25526254aee00992baa8bf0d4c1ab825ea6f306b49bc81a8a8bb16dca44545b83ae51568c5801b02f5512e2838726a8831efc3e0806309a13b7e28f85469d273a4c2998edea82720c439554118c4618bc2ea41db80be076c2b280d7028a0492a07c7bf09a14ec628f93b0a8171c8c2838602a7773c0478493411e554ee60278f9ea72706d40b653918e2a0bec16a538f845649ea957c5ed255d49ee16b927b05a54e362838728a713157c3c25381802e00ac12b537f8a2e02b29bcc0d902f54dbe27f8728a6db1eb491953698ed61de434a53618f8204841d5535d82e610da9adc82926a549763df925ca6af0f0ca29532d8d5248e2981c8b111914c0638a82d7203e4b3a97ec7a50d294bc61b88258a5df00d49dd52eb87664e3a2dcc7910b714a0e1779302a4ff21fca48527d80ba4e42931c03725e1444e2879112929b143c4a6505980664162502c3b5140904fe3c8813ea493477ca3752378cae5102915c87b2931449e2719126a43f13549c44d49805e4e4a692cd491a49086e1e1821aa3f30f4c9bf51e58f1a4d6a103c45d040d4786032928294330d3c50c4a1188a62842412c57d1049192e360864aa3af00f4a0751a1876a523a8b9c03f282138fe3c7940a9c2314447084c258f4238fa2dac5b5184944561da936ca1cf04649bc50cb8bca4bba31cc6c70c71430628b81dd08be02b2840c42f289541a6218948ca03f1c5493f4a25913a289238ec71d25d5329e1e38ca69fef1ea49ae45af823216ba59ec7c116792b8e3cf8ae29fcb13fc3934fc7a34a05c27d3d23704b13e862f1923e9f3f135c9004f71856200fc940868b04b24a1c12d8229045a13fc39588271f3e00747b84f9f89da13bc35e92d90e0d3dc604687090e1a0f5435e939116153db6228831e9ecb1c543934f6185c6483a7aec9510c213d5e3d686909393129c4e4494b92961d0a7a8c03f28fd3ad604a8eb49e9f13ac9164f47808a504a79dc8e5121d0036473800c9e0704b40754c1d922647641654c1991c2469c0b74c158bba4cb2608c71507da0b52606c14b01192fde06982eb1c712f9e287850c97bf245c49545f18be214325e1c7150e492e8e2b184e924c9))))) (q (q (q (ReplayFast.packedGroup 6 0x22ac3ee885307554d1e090857281db4d1c07646738ce61ada9e6c7ad0f094ee61a49542a5e3152463552d38abe39ca942c4e91f0531ce4208c729e8b02cc7aa80d1816603425f5c6891e89034606895d0857f0afca0b869304b51bae048851717d50a1e16f926681a302cc06882871f164a147b3428781660a1c3759275833e3e1273ec2a725e10a1e05982871f092fae2ee864d17162faa143ce7d0dd639fc1434e7d80a600cc26c804f0dd612dc05b80911f16061c73f8e7b1e920f7c73e8f870a2e2fac2798f83026e01cc464898127724fe47c4869b054e1a2c3844e7d9cf639fc7c584d9272623ec4a993b9272a4f347c485531f060a9c9ac868b2a7e1504ac24beb8bba1504a778c1510562faa143c2871ebd39e632c854c87b7089c1ed46eb816602dc7aa8ef31e861bac99d8f888dd7034425b872d1f0a1bac7c54e7381c25672721cbd3069931660eb80ac8ddb13fc326855d25a51bae153868b26b2504c12c87250f522f4c1bd8711069a0f24ac4468181c2432a068cf5f1cfe034233ec659104e502c93787228a6b209c395441d836a56d49a043e18a2e465a068c0b301a10f6e06983df116a24aca1742ed85be5082068cf8501a257440cf82879f163d5426c8039096e02dc14384f51f1219fc34e8289277249d44c38127026e22ec7c186eb0dda15043a787c32a623e3a143c05309b212dc05b82871ece56dc0c38f4907be50bc495892d12a623f49ca816d2726154c0d78f87221a145c2ee864d0c7613cc9858d70850f014c39693911ce61c545e1802b0e4e1a24413881b1c863e3c4fd846d0a2e02a47c39297030e21047a49367036a3392068cf852ba23e2c0688f55050e3d0c113804f09b200e40c68f4901a622c44649270850f564c7b340d19eaa014c02784d90072107411382df1e8639e473e8e7b025a0d7c93a8f89001a034c7a485e3050e0924489891923b22604473942f24ce4fe407983d907b60f84176869f0a6a0342143c35f00721a0433e84b3050e4a8c079428786be0b7ca17926707b20f6c1f082ed01a1003600695c081a302dc06780d501a205ec4d581d103aa22dc8bc83ad050e0ddc0ad8c58883b014c02784d91e863d9c1af93910e2a0f643938807104e49c47c788cb08da258420e55d1816e3bca8dcc031051246e2ae7c00b059949d626f804f051249d490055cd877e0a3aae5c7a906fd4a8639b89cb139a24a44a992a1058d572696a9572920324049a055c7a3ea48f24d6c35f1b9d2406a4389011359571627f92caab872b0411f8adcab8300d41af80eaab7f0d7c12452c78c8215540da9487134a269c47c8953258e05aaaded1f502d156ee8aa84d7224539ce17d92b49ce339cc73883aaab7300fcab555b79ece0b7c02955b591f2269430855b380723d7a4d0c5330cfe12d22d2c5a511d723ac4d048bf8ede22faad8c5f90e5156be9b6948b0e55494e9298436ab5b1504982482f8ff210b4818481f903e20ba92ac77324a956ae1e6815e9a4f34947168e270da2349aabfc715241a0be4115957f05ad56a63bf8694ab4f1b049cf4f4f80ba3d3aad2c46d0c8a07eaad1c04924e156862999020ab3f14cc8b0559d8a7214aaacdc5dd2a81566615182990755508e17c9422ab2f10940bd5595874a0e4c0af55938e2a5122963c007258d56460998533191901b6121800700da03aaac7c34d2b0f0e4cac3558d80ba13ac0468ab10bb54d3e9a7927aa9d306c4a74558b8b3616546cb5589a30a1c1aac3c391064156168df80db2699560e48a8242a843089ca105581836a3eaaabfcbc328260ff44da87130e4555f680f871504560f643938257100e0d6c20e557b8d7a1c1aabcc67b17854d36945934caaef13b426552f18d164bc2abac8150f0955ce4188728a73b07049ce4d3f9a7234fc43b8d18aae307644fb4a2d945a2092ab7c4550e91559e1809566aa4f0d64a93556d8f7e1eec385556b86a60d5c12b55698bfa1522ab3c305075555968d58731273d4c568bc9314aac7201c210551786a6545aab0c2fd17253e8e17e8fa2aabf123c1a6555d822a056aa6dc7690ee61ef4a6d555b8bde1432aaccebb09b239a29f4c3bf27d1555e88f84d5227155561cf86bcaaa71eb4992555180ba133aaa7c6a70e39274e15289d2aa9b37f42b784d0aa97166c3e64b2180922c82aa4c7bd0e894cde99b923aaa7b54f427084d7223554f689d84d5224154ee3dd87bd11594ea628886a92a7a4ea4a9d9178aa8f4abc0bd554591b2254c9cd5543936a4c2c45555418ac6143c3195539aa721e94386553f8d1a1ea412c553d8a221aa4604870b2752019c3ee83ab2a770c144288744aa731c34385866f0d2d2b6e28886a915b554de3e185a6aa6b05442a185da958f14fc5634ff380c6132a5c3c2d9170e3fcaa61c64129854c6e2be931a81eb0ab401f84ed17f603d4046553387be51aaa2dc5e928b553c63ed865f1159035e06b94f0aa6319642ed552f851a46e2a96d22f22e954ae255822d005954a62bc85d6aa4f0d4c08455258622462aa91c5e302f554863d28696aa3f09fca62551d8f9e2304422551b829e15042ed55198e3e0b4aa8bc3c3075554563ef85d8a7834f0427084e51e4d544e1ef937291c7238ca88c0b11f15543e28b81cd01595436814863a8c6b1f043de8634a9bf144ca6f550b84560b62a84c26d056d) (q (ReplayFast.packedGroup 6 0x350633d91891a81387e0d6952303451b2e70f86cb1c9a1b8472746cb8d9e1b2c7284e1f9c46387c3648e20acc71b5c36d8e54a3131b7436a8aae9a832acc61886d9182d33366a091891ca233347275661878e597e10e849a93a7274cb2ec0fd284d274e22783c7043a274c24d565b89360d2c7d349d3878e2a7c07e876b0f5a056c4e983fca7671fe49b3517b8e621a827a8d17b099a15e2137c3c706f6056c3d68f5084d709bc13543e98fe20b6c40593b307d1587613680a72c3950a61e88ad3010a50a28cfc43d233d22e611388b9221d596638c850cacaf009caa355418c4a1d0a0e7c4c9099619bc13d8785252a17b438c923e8293158c4e49541039e0522b2ac94b26a5593e04a8715203e08ac39287270d1e1a1c9a787f916621e142f5850ca573015495c55158fc2477c3ce8722829337fc6fe81492a2958d60dd812ea83b0bbca0e557596721d12926c2fd1dfd09ae135802ca33f0c9c8cf924d08e5230613d931290931ccc437844b0f92230442451cb8ff6216a826c26d063d409e048851923953a3632685dd0ac62724aa093f100ca3a327d8c85308ba18da7d6cfb1204e41347d654218bfe10cc41c50ff8f1e51949a250958e2a0b5279bcf3725aa2084344872a9e6f1c9439386890d0a55d2125c03100e10916125800504893c76401927a9e1f3c7484a96351e1d3c7678e90ff05063cda78ec28505123c7290cd4f311fe24bca10461f8c3e4862aadc77f0ef217ba6a2d6552109350e3b5964e8cef00ac11a877f0ef219dcaad4ccf822a188c0f14ccd8d9a3512665c2ef199e332c3978ccc9a833504b2b8d430d86351ab2bc6dd0da239326a0c6e30d921b546a056558cfe416ab29c6f9050159463978a0cac9f1de434b50e58e662836422875b13b22832829d11920a60f7c872564d84ea19d411a564b8dbe592611f90a8ac8f0e7c1c882b4a3470b9497182db234535d60e08d74a3b71d448ed497792ee12d29cdc4d52735591629f8c14ac87009c0bd4315862a462a50ac883081611cc50a88bcac831de43bd8579074a1af2b1fc3c52915203e407875f10250df696c83c906f934c63db83b704ce34c2b1ec353078a0eaa94cc45f253111ee379929488ef11ec1c084769b7337046dc860d19a136ce20c84111b6558ee111849a970f0fe45c34a7d8f1e29f49a24d9388e63ffc9a24d9190e621dc6a54b5596aa44da660ccc11b22330c3068d989983364c66086071991364e304860b1b2539762048417082636da72cce091cb239747035639832e032ab1bc2832c6b0a348544e09907e3822acec40f2b3957ee1dc95fa81a307ac06855358fb254d27d0c0931f4123de01788f6a4ff10ec93f543785b650dab12c6872c4957de3cd95f687d3111c1f44e738bbe39ca969c5eb25a552ee02c94baa9bf018ca6f522b877e48aa103c115040d402e090900a9ad714446b54077805e01da1f3c02f07cd58ce3fd850ca87f136ca1f563183622c82b17c1b11e3d58b60969616ac57212c3a1562980aa213c28a92b98e921d0c171869b2571589e018828300e9550e3429542ac4b08b435795eeac4702cc47153a989d24ea2874c75121d158863a1894b1aa151ce3aa9472a76308ac9a75023a046236a85bc4e5216d402e30f93b09b0714cc8054d819b0236242c08d82ac3f117c42e4117822e44c2b0dce5d1cb2397e72e8e5e9c13382472c8e5d2c353826437887710d23822b0ec45d063d397e4418e5e9cbb22244398e5cac3721bc4338e049cbb21fc72e5619873a1e0c2b9542da85a027a73ac2e51cea4b8ab0bc1bb16411cf639e82790ce558569b68722ac27157c2f7561191c6031ab07c0b91e892f9e2f48093094e2f9ab06d3690e45582e49e833eac133f1c050560783ae18da75bc5e50bce141c28a884f26aa1c943a188211d6d58163298a78a8d720a49aa537f80ae4dfa4afc3df28d6257c20d560384ea19d435c54bd812208aca5e56018dc64d12affc5cd25b157f61e7879f11461f92afdc1ed26bd57e61b192c3052557de1d980e906cd53763db866d29b957d67f28748abe71e0c3b88546abe357c4af98df910ee392aaf9c875111a382aaf8c889110e21bc6fd55ef8e2219e2af6c4d7287d0fa63f883e88c430cc423946178c42185c28655eb904e4d52af4c18f01950476293811d01c5579e3d087e4abcb11542278804abc7018c28984cca347468c933409787360e3caee80970d160af2600c51518015786153868b04b1025e1ab8353012e097aaefc4e90d521c2aaeec35706a6010c12b543381220d5c1ac84a72865576e387935080db002403650e9a36e0b9c5ddcbbb0679401e1ab8355200d020e43188a481030d5c1ac8083010200b25cfcb9f231539d687483389ce30e6c1cc838f073a39c416e8e74a1771a2c85d4ea585c20b6c75255d987360e641ab835505a20b5c38d831eaba7023cae955d786aa0d64a9155d5844e56fe01a95beaba700ec930556186ae0d54ab055d187be32f29cbc35706aa4e5aadcc2a52b71265650589950ab156de18385190e1e1d1a930c35706b2129c93055b5894e0d5c1ac803d24c156763ca8798ab130a9c3459359086a0962ac2d1bf10561caaaa1c689258954c61c9839f093d3fce0318513094e02447f954ab80c6144c253809109f23fce7f9941b29554a6e231929aa85f002403947dd915e) (ReplayFast.packedGroup 6 0x5bf66fe84d0adf71ee41c689990ab54c3698680acadf30ecca4a56f7843a46c2b7ac10d12a95bce3df8279075551ee577947aade31d0c13c8748addf386469086cd1c2d37966f58e2f08163792b76d6030d7212ac01656eb8e1e1d0aa82c46b05ba5412b74c8270cfa1c9ca25868f25aa14e498256e78072443ab72c039268d3da63f790fe93eb3da44fa8f62929f0ecc4a756e38e1e14649d68b312452409ab70d6d7204d5b7e27586af28315b763e087bf09915b6e38a89fb2dae55ca94ec49110524a720a4c65b0bba0522b6cc3950722079a711c3c71c45567643e959ca33304542309198840b0e441ca820502e6078ab6bc5df0a1213f4aa14e55896e1a74a0b8e54adab0f0c1e5825cada71414b67872694fb0ed453e562b8a0a12ac25484fb0d1a1bccb158784ada320544108b30ad9f20744168b30861308bc18492b4a36b591c8da56cd8e2a023c28c8311256a0b5400e802b015a047c5a256cb8e2a1ca4021920f203e08aca70830d085a20bc12f8185078a5b263d4837aad8f0e7c1c882bca97f48341a394bea68f19fc88746278c4e4d1ab62c265065a57327a8c2690e6a278a4cac1191ea11d9622981e68ec3160c507475f8eca279c3e5875f0ec226544224765956a484c42287650ab15b0e23582e1067d5b0620196bf8e2a1ca2746c18b1d1922e606988b8ad7b0174276808cab8b57144fd56bb8a4a18942f756b9a69e1c9a310c3b70c415ade44c885cad6b0f2c13682b4ad67103c4054fc783823f1c9355273a4d607040699272a977048ca5d56b191ae5abe47c816cad5b1494a0644cd8e2a407c907868b08ae20bc394406780ce1acc26656ab85c64ad2950c2e725415aa646a809e97772eeca1b56a780924eac46a91c0ad4b044c0af56a38e1e5122b50c4f927b15a7e40e8784a97b0114a5e51af869e10fc8d79692ad3b113c4508427093d5a6e22f87f326a63bc441b95db10695a664489352a8cf0f042d0878928cd5a5e45085fb24ed2a363c6858102822a343e55695879e1f8ab43c3cf11465a1a0bbc80302ee4d9a4d5c78d0a3a26aa08dc45d02355a4e3ca841506c53e9e1e487a31f4e513a581c5c316055a463d083d50b8e1f9277dc7a10b5a1f924f0d5f71df62782b47c75f0eca14da9abc42f26ad5a361e89429010a2b4c11b83a5140a1afc15e4a0f8c1a11340a094751332283ab3ac3d52ce951463d19450ad1705cc05381e09eef05cc1fd412382463dda992c0fd085e1e8c992568993762512b43c7a10b7e1f92a1ac595021a07bc4f04afb821e160c09e4a03821e1474074855915f604f2462c7a1286920363c98c33128e23144c78a030a6e1d944065685a3963084393537385ba4dcab41c6bf0e5a21943a78841184238c472b86cf0da6396c5588d4c9a2b0bec8ba4d098bfa151a3c0c7811cf5340626c93f88f035a1475596831daa1e0473d8e8906a6578475080bf1d3600cc763818b0342067474b80531d1e4ccca918c368f035a0c0198eab1da2139473d96851d121e0405f95dd1d3609fc9d588c923524ccc763818b1d2d1e0676a8ed11cf65a149cb8ea72d06353c3c0877107360e641c783551d421a5415d82890cfe4a1c68a8d0106420b0c684568581663aaab41cd4f1cd15a0676084d51d75353e6a78eaa999707046654def86aa0d642f48dee974f1b245d3567f8b8659f62de88aeacf7210420e54cb87360e3c15e94caac373824b0d8e0c9a07085c24d4d019a0a0e6c3928d010e1e19cc3608d02acf3025c73d567785b63a9a725c5170ca207345d94d4f817a39ea68fcd1f1a9e21b443f88851c9559d62e687e4ace73aecae98e7aabb30baca165007a00e5762b38c6cf182d5866b0c84d086af0d5c1aa82e317263a241728ea6acdf02cc7c2566d8c4a3542b35c4ab0a0a5992b34c255049e1eb41a99313036e4fa4b33c805166159963938696acc711441a484a2a8cb1fb4a325463a8c6203ab30c7ad0d2d3e5e0598f7d1e8a3e5ab2fc45510bd57d622a88990945554638795f4aa4746a447054f5a8c61e62a13c0cd28fa03220dbc50b036d4fa628485030059464638691990e09357e9f48d5e841310bc1044e21823a038c29185d084271c3c3944209878e0824109839f2cbd282635b8e210d71274e3999376845328244d18808842708a410489d304263fdc54f80fd09421e8c8c88659114939361928e4c93b71b8c1bc49d38412274c4ed53e791c6032a4e9c9d306a64f9c1d18b6b01fa069a4e9d3e708a6274ca7a850702f6084c54f80fd0f5a509c56992baa9eb08a410482131fee2a7c25087a3114a08241e380fd0426057c54f87ad0f4612847fb85cb0cb21c8c569870d274645aa9f4c4b11ab5276e10e84a08d97276c36553e78412598233ac6750d2613a435e518988a6078a7acc0670a2253d27a9c5e30c05394626884f49c9f3c241ef8f169c9b09949f44e2984ca57341df878d27cd0dd67ac8f451ea50826104965c828318340a04209953e1eb41ba89d3078e0874569815b2576082405e8e1e9c4f554426585110d25352e3dd87bd1149351e345870c9a4f352c6938d250d9e1b9c6a3426f93f21ada114c7bd08aa545a104c3c706f61da41a98a11041247cc114826e985f30bc61893129a97349c6928e550da6352a711c0fd02b5388628887490a0e4b0469b49db93b6598c71486d51c4d))) (q (ReplayFast.packedGroup 6 0x224441a48c18c0249da412c0e92df11d8e440880e8dbb1fcc21996968b7308f43c886dd0b2227bc4f489bb13461a0c3b185b890273ffcb8447f588a20d2437cc21d179d1a663fc883a8b8f48242ca85a11b1d12cea67829680b3024c02c94d0827f0f04602813e88ef17a428b9606868b10941ff428f8de6505a135c3bf076a343a09fc78d2a9504e6086843f1461041e1de8293258657da061c78910fa1f2a040c139027e5a5435f8107042e020464d83cf1b16014c1358ae30df238c47128e2b068a36b4325828f138238dc5ed8431084e37146f383b301850d16228834509450a3e3c882690c9645ec4e0824112b23714913828e84d7020464d8d2d077a0f3c10b8107027e014c6c581392d2a1afcb318dad086638dc13583698f2a08ec1b192c3292d0a3e2118de684d710bc6e2413f8102326c135842f1b8a0ecc09f426b80a6041e0408c9b080a041c14783491b1609ac44f88a31c6e387420c841103de37146f38ced289e3ddc1ff8801241909ae6c58107080a085c0408c9b079e04e4b4a9453093e33b422781ef1bce38742088e370bfe09aa147c107080a085c0408c9b079e128424d88a308a638740f78cec820f020464d83cf0272041c2bd94890fca38dc4518e1d0b2a383c6c5841921023712083c369113e38dc08397011b89041e1b4889f1c6e101410b83cf020e126c2278de70822362a083c34b06d21014a2880e5113e38dc4328d2d069236b4147891f210223d44d18e0f0f26041a147c08119360ef41918405289e08dca2883531c620f3c09c87bb17722edc1718265051e1afc36c86cd0fce3894715866f210203dc4608a0886d3101410b808119360f3c09c96950942514c24f86bf064633b4228810d1b5a0da46e29451289e039411b82a71a5a0ef4132813b11e60a3a1b4c3cf080a085c24f844f1bce10346c5426b880a20e441b87f52502362c834840d1b8907fe2178c2882030d14b5a4081843a02049928dc4810304e413580811a5a0ec408081ff113e04fc71b8bcf0f2a0da434c86bf2e0230cc4a2834908ee248c6c594971b590da643283b10af6171c7079701101907fe08080811a5a0ec41358139079e1f94b48849f0af616ec70784051c2a1e6c7d98c328203020469683b102720aec70e83cf08a2114c2278dad19da379c13281ff0fca5a442dd81011c1e385441287b929c907fe2278de70762227c09f8e37081e014a040c3cf06d2020409f81fe86d304e471882bb1c3a0f3cb4a87e52d222b8c37c85bb1c1e38947158e15128211442298dad19da28b4325408184d60f3c04081ff810a0d2c24d93cf0fb65b1a040c89f1c6e5c043ca886502722ee45db847f03fe33b4040857b0b76171c70a8e0f0a3a14dc4c78a011025020608a87bb0d323c14040815883ff227c71b97010f2a0e1409c8e31057638742598699139e1be47128e2b03fe45fcb448368896715ec2dd85c71c2a264c707426b81ca09ac2e3815d0966021469644b384d6171ca448e372d220ec409f970100a509ae072813905763874707826b2912227c21985bb2d2a28449e988c7094238546768451089e0ac43dc8101104a36b46f38d2d133609941d8895484d703941e78e3704d60ec4696808506962b4c0ae83a1074a128c3ed82bc84d70394135823708ee50a4b87447786965c3a135c1391c620aec70e88811c1e1e6c13542bb914659d2135d701101e4ed41b1425586c65a248bf41ff8482362a0f9c883066e11ca09cc79f1c4a1e842598e0e820f5a3c4044101821a044464d85bb1c2903ee6c581011c6a07fc6e280fb13d2268c6f68e1d1116041c7fb880f1c6d041e20b8ff71c6d040671a81ff1b8a03ec4f98b511bda387444583bb020234b40838d8b066225748c78cec820f04046968e1d1bda326c0f98e3503fe371407d89f316a2222c4de8476820338746f68c9b03e638d40ff8dc501f627cc5a889f12436222c1e28d8b020247e423b41018776101420b895d1c6e33b43d4810d15d60dea07dcded1c3a222c1dd8bb9176e47947078101193616840f987cb0f9e1e243c586bf1c6e3894b008d2d28ae0f1412880e501f6041ca45826b080a0aec15b806b064604e49238476820337b41dd8e1d111647947078bb9176e0f1c6538101240e34b42c88e25049e0954b00857b04225a92b00c20f1c61481e6f683bb11164794707810128ae38943c587cb0af6161c9038e1483ff38d46f68e1d11160eec0ff960123ca383ab00ce351c3a37b444581ff2902161c70a857b2e16326cb008d2d01fe481e0429206ac0338d4b008e30937b0cc46c541ff9bda38744f98b511c6a5c2c64d970511160eec0ff9709231e11dc23989bd1b5a33b40f584391bce0454b8641ff9c6a0eec3c7970513d22f6c61980e506c627cc5a8970b1936222c19181ff03d65a34b87cd2d0476362a0ffd35f08ea33b421c843d087607fc08a8dad1bce5c360b980a703bd5c2eb82888b290607cc4f98b5108ee362c8fcc3351c61257620b895d1c6d2bae07281050276166c707495d8812379c4a1c17308b220ba09fc48f10ca101444f8e370f2a362c4ae8dad084a379c3f7880b13fe250c09f83631c4a08dc11d91f91a5925763ca8405084a379c91387ef12ba2baab84c43d08e55c1e371823b14095c162098d8aae07099c14a57018832362aa4bc325292d5bfe4a289bb0d05) (q (ReplayFast.packedGroup 6 0x12a42fe87a10b7e151ab7acb0509622bf2b5aca75096229a2667cdad08c621fa105c4610416333a0bcc46102f15ab62588bf8ad2f304c2588bccace3129cb3856938f5e153ab47d683172a21d45c44885910a30d44468c06910b220c4428bfead1317044f64f5789563d5ab41d683111a21dc605509b8056005c84d825e9cc75a247318bfead1322344458c30ad0730e443c8bfeace31724278518f8952129c8c75659895608ec11e8b3f2cc2306ab25c4ab0f3e1a5ab03c4ab0d221a5c37f9380ac0330c461c8867186957964388c309bcf00ac00b87a51bcd575e1ef8d04ab872b644438ae4a3ab10c48ea55778a0a13ecab7c4512add5596574954b95ca21ec57054e594420ccc6184b0195b22a945808b2b06d2301aa68c6231671350655b8bb51836592c59f4d2d9a8234b2a67c4ab0056005c252869106e6095a843c4ab094e0e4c1e586b9210d0e0e2288318852f2cdc59d886f16850a4614b83830521515eae1823b047a2cbaa0bcb911b5a12a4253887f171228a44408869170a2df45ca84b9231e2de29e7c87f0dfa2eb2733ce6717694e163d38546a64716045ee53098056005c345825c88e31eec01583532d9e513c34584711f4d4b0e2308ef0a4ef141437f872288e31414238524785b62a22904d23124122ada918caaf07962e22904c87b156547be1c991eea40f088c25146df8dbe1b9c60b51f98956129c60782811551463e2d9861d0ae1383e61386d5181d1b4670786d1186145ee36086c7155d45ce3de87f31661432e1d796928d8b1b14b388ba48d8b1b14865515d894e022427a50cb8d862ec284dcae304ad421e6188c230da31b445574fb396122c3443d8b109e0b0e3c3b887e29dbb2ec43718a989cdf39bc61c8c3110e62e22743c5050e4d39962828503079e579424f487f9cca30d4618887f17113a1643e8c03180e21ec5ff487d90fa30d44438c3c90fb220443e8c309d072e845da888117593a065768ae110de2b92738c50500560b5a737ce6f10ee2224620486d90da21dc4418c4490db30e44368c349cdf2e544378b8c9ccf01bc5254e659cca2e4443d8b8c9ccb22244418c3c9cc722246014e518796598a715c85528191616715859d0b0a2fb2715cbb10b0e2e72712ca2b0b422ec270ec017003e4c2270ad1a913025592707c6c90d9a2aca6f6c2710d79379e3d4825c9b5b457476d8edd0a0a12ac01284fb0e4a1c9c3d2909b2295367e19a8331175a1c045574d9d884a0b5a6cdc7af06fd363e58d840f168d362e9918b749ae717f407f85c10a9134b66098aa90dc6305a687cd0f0812102c5744d0f959210445c84d0d9a1a2b242068b1a9a1b10242038ac09a0b297c5ab81ef1445310e2088abd15c22a245608a5304ca513cb2e8ae51886286a676cca715822cfc2088b16994f326c562841916d1326e206840f15d1310e3d983bf24565bd44f94c298f7e0e8c1d387bd062e1d32602c99110361c9a5dbc19722952bae5c88b3f080e2da251ecba10afa16545ce9447145528b65e08bd1142312a425385a10b0e28bc9e88bbc941316042cd8a329403145c04885e72cb1278e843930c939f043c1e0858f180a1f2a4e1c05d2aed26f61ce838f02c1266e04985e325c1027602a81bb013a4bfc6214993820a180a070c35901c250324aec39306f645ca47ac0551f3d2306b788e610e851d2e3df87bb1a4d005600a80431f0917d644f9694898f1794a0644c18bce5032129c533201d005634584c10bfe094c00a88f51a4e1efc40d8045007e010c00b80110d0e1c843d28e7b245214342fa8ac70bb6174408c84c70d720e4c108815a8beb206c418882704a6130400a88f51a4e1efc34387a500861a2c73d922900221c8400b850d0e9623042fa4955958e432a3fbc68b1f1117c64ae89931b3221bc6cb40158bfe17c4260881b104e00fc0218017002a004400986870d161c843d287bb15be54541c783d52452503456385d30a1a432c2af882715be0e4440d883128ee146c06380c5040248c40c183fd00a63d247b38f8719b23cf22fac7bf0086004c343868b0bea14ac73d940c8beb131c9c285768be3209c34585f123be130412980430bea14642899417133517d6413868b0be2477c26082530086005c00886870e421e942868e7b24521efc4cd45f18982010c00b80110e42255428685f11cf617d434387a50fee48a43dd85d09337349c7c449558a321a2c28994170982145c41380430f4a23d47c78f872d063e3247ac68b00863e22260c045007e010c00b80110d0e1a2c39087a511ea13044ac850d2452510427a44c180261e94390868b0022005c021803f008a23d44aa800f0d0e130427e87f724521efc72844c19336206c28684f909ea031426089bd1cfe2b1a4dec2110ba9266e51e84f8932721d44438d9e92bb366c6ce88711b29256628984f492ab206c41386870d161c843d287bb16065454a0692290b6e14aa4a2cd7319f60cdc6b748f5904e20c41aa838f07324e5c56f89450f020c8c47a8e71093a399c7378e651cc611ac6864945871e1e0c1ce95d70bc6060c28684f90c0217fc0ad85d50c5a13042bc49418a32031a47ac06b06460e3c1cd9397012e0af4741828d11ea39c4a248e8091eb34143a887551d0a3a1caf58e808fef1f043fb96ac8d271a4c94a825c870f19b44e18767070e278a479c7f30f3a) (ReplayFast.packedGroup 6 0x2abc1df86e70f9a279c4ab893f2cc63eca49fcdad2a960da49138b37127e2d824cbc5591b5a21ec5d6834b0b99210e2ac8dad020e020412a878910f62eb42e683231486210c1a58aae908712ac253884290db12ac25383cd2462290c421d38304ca099c7d9918d184517366d6887b0ab2041c040825508aa277c09c84a1094610141e683c32462290c59b86e70b4615fe510956484ab310443d8c38810315fc2df8559079e1eec4ef81070956129c0408e65093e0e641cf8455089e55dc598886d16862db435e87870f3e103c78a8a6704a902062bf8559079e277c083850509f61014040967114ce172437b86fd25b21f943c3876b04aa1154b5b96630e8d0aeea2b8aa9151e0904544425598722aec6168c1f16860ec411f8254810315fc2df8559020e129c15d886d01023c545ec8b432bfa2b8c514857b0b66173455d8c2d17ea29341d88842857710142bf85bf0ab20f3c3dd89df094e1154afa83230f025b4c1a582bb0342086cb3180bd2136592c4cb86bf217251dc33f8ba48577277c2ac857f080a0f3cafa87bb06461e04b69834b0576277c2ac83cf0afe16fc00f84fb094e598c06280ad1afa05e4556876b14525a549ab86bf132f26644dc84b1159a2be454c8997163d0aee2df83cf002e007c04682bb2bfe34ccb31879f04b21afc4cc89b909622b3454c823d1ec526e65828aa915ba265c5974999953a2bf45688b23132f0ec41b4457f8ab20f3c4ef81071b5a2664afa834b0ab2280c3d096950d7e5a442bf89df079e36b408389992bea1eec22a849f06461e04b6984050956129c21789971372581c384918d160222045218aaf16120ecc1b44b01946e0ecc5804a039b5a15fc74189df0ab20f3c08389992bea1eec22a849f06461e04b69802b1406592c5718f4721361e7c0ff4a039b5a5a5c44089c1ad5a2f022bfc9df0ab20f3c6d68107133257d4191878108aa1eec2828503095213ec253857f0b9e478c9e887e50dee1dacb2f885d0c661d1c08a95668aff15641e786a113be36b4083899908aa127c2bf842f132f2cac4408b368d43170caf3457f86b6277c2ac83cf1b5a041c4cc95f50f76115424f83230f025b4c2028503002e00a430181090afe2f0451b80e9204115fe1ad8017005204243ca8881179a290c41280e90b2a251c80d898f0b6e4f845f44559827236b44e089970272156458d87951b5a2e242bf8b712ce2299c37e86bf0dee2a545c08b85076208fc133866d133e1d4c350457f8272041c5ca918f16f216fc5ba84b10afe2e04571879f282e2a54b3a83b1144e01bc50149c5838240922acc559132f21fc6d646a3895204142fe96928ab3041c09c8b951b5a129c33592d90d7e15ec5c4888116fa16fc8c795ff0b922dd45bc8a2716e212c428e810f17022b8c5149417152a2e142ac83bd04ce265c4e289230d461d4c18e49df8272085c6d6821913832df44408b8893732b644408ae0933330e44408c0a8257106402941079b5a20fc083812b2c01119e5728b3b0056005c5598257064a119a49fc3c3089e108c24f491d884659a2435c5050a060e8c22796668f7312a4b444683811a51da095c86f10d230f2083c83f1b5a00ac00b87b910d616fc095886d0d062cfc3cd888523c657f435f8c1b0962041c5da4885894e15ec2d985c90b9a2fc45da8a4b09620ecc60d8ae314522adc4218c2a90db0d4c43646839b5a21a443585bf0256129c59b86830af616cc2e485cd17d22eb4521969707662b8c5148aaf1846210e03784b914051a0e6d6886b0b7e04ac3c988690f7200ac00b91e32bfa1afcb4b8bad020f299c37b825d020d04ae5ea88691799041e41f84fb0a0a1d0c6d68107183630d459f8ab718560ec411f872f0c7242d44e0853317b60d9a083c83f09f614143a187b510d21fb459b8c13155e308c1a7823f0cda099c083944717d214744ef89b90d05041e59b83b1069e14b43da80170052042452180e92bee041c7fc8ff1127e210c0958a3090d72214434886b17fd221661a8875180d220e5d085bf173121b63dd85050a061e8c5988805089e086a3dcc1391b5a2e444348b88827336b409c883f10d91e5e5ea84b1183504e62318dad027221fa1c6c4a9094e18742d88570827304e46228dad095612a4253838d15c61e7c5148ab7242a30ac4428c35076e0cdc1338b690f6e1b348c7967506a210ec5f88a4b021e28c448e82951cce1bf4b38438d827236b460d8885186a16fc5ea879709622ed4b388a670b921afc37b8ab725b230ac1db833704ce2cfc336823f133d04e66d688850272333c2df838d1b5a220c25584a710da2f346099697231a1e4c5d68c2314ce17248bd866d155e4b6459b823f2dfe432a1c6cdad1106118c25584a9094e2b8c3cf8a292cea21b45e68aaf1486308c8c792150f260edc3db826717d22d8428e810f0b060d4421d840b14620e3449f89991316156459b84b9279e19aa09ccccf1b5a04e43dc85bf10da36b4441850509f6129c6be9701235e28a43a3570189f659c437b8aaca35f5a5c5d64f159772307c2588bd88f7322146d641399b5a22146678dad110612ac254886d161229ec2df918f087a2f345f487b9022246bc6098ae30f3e2abcb3a9215076e09941958a4316c207b41a8840b02723c528d7cdad110612c45d68a670b922abc96c83b704ca2cdc11f91ae8b7f)))) (q (q (ReplayFast.packedGroup 6 0xd4c3d48784a3cf1f243e7878d0af6479c5e64b858bf64e124e9c7f1088e12ac25389d3108a2e1457b561d88262b12a37c7c128dd4a463f9879d2521581e2bd9421270a2f02b00c4ab094e274c4228af10e5a1cbc8c28b32abff1f6c27a55fda06e0f7c86155f99676104c572554b96da10245765447888210ec5b6532395ca2bb45688a5315aa0eec5464105820a552a731ce6316fa2e344438b889ccb3994b418b7c970b1cb439791851709164e2bd8a11145a511c2c99322a70b12a49c255f5872e0e8c24d55e5abca21d44378c02abcb57945ff559b8866141428184ab004a13ec1d1844f08a64a9c9bc55918f4e552aab2c7a722e5553626c8f2aaa9712a4300854e9373141483492811371544e25584a90da234b43df94db0f4a495aa7bc86f110e302aa6dc4ab094e479435a54cf96c221bc5b644278ff2113c21383fca18f533c8638c38a99f1ccc39a8c22a9671814305860715064fb45f84639937e1cbc31c51b189521ebc2a349ed8952305c5f093570b0227b45e24221844246c29e5c78f2795425e015801704ba141439190969b1f141439394ce8da31b445558c230dc6309a575cd8f15d517362e686d11555425e15d9096a3cb141400b8025003e13ec01484a72de25bb43a15115850244528d0cae108322cda408cb3717fe30c45e683b5234220448f25495895659829e6c4ab09520d4c9e642058c46081285acac9082a2b026c7d0b51b1d515e3dd87bd114d505e6188be914862cdca0b8bcc9c1f383c88a8c30a6af305c51d858f17c144567078c230d86304a707ce0f0d821b2460b46ff8dfe4452977d2ef05d60b9c7df52efa5de3f0a6f6c4ab094e37b2977c2ef21851bee13886fb0d7128de1ca83a5057928465168a110b3616546014a118af628dc5088a4697832f0451992ef145d2f069ab92ef0b122f029abcbdd0b2a2ef22c3c58726ae2f742d08bec8b0f28dc52385871465508628184a909f6129c2b89029024218daa0bc0e9139d4f2e1da93cb29014fb625484a7024215e29f0c4ab0f0e1e243c88691182d1f2e1e087caa79f0f041dc8b8ca7071e543c48b3aa6af163c2c48c02a5df160c2be8a36a5b70c6c22b901ea4631b148fc8ba90db6309a913c73526ed476e1368f6ca35f0eec23c896f13d61f243c4878b183546661369647063d463e09c84a9094e048481485790ca652ca09cc13901022e42083c081020e311288ac50509561e7c3938690a1cb1dac42e4a4980d62922865c60917e930ee1df8c3aa18f1cc461650b993e62d4480d50b5882a102c58b5087874a0e4c0b14c3b852a30ec915501b876e10ec20581f2941b1afc04088650956129c8c2872d1419401e21d840b08e508f611e8acc9ff3304c3668c0e8b9b173436886e318453fc622590e49e0708dcb2c46ed8bbe1bb2741c50725b5263e1ce898e90d711544354e658c7a5a3a72fc79f2c0d28f62bd8a3c945b15ec5164a118b262842713c03327d936ce1e891989a670b74a894ccf84025a2a61bc6e32d89262e1d9898a968b023c5a24b0180ba389a57fc4df23b50df63d7837c95fb105c6d94add90ee397a412c13110492ab628896de8407080c9ab4a67879e57d252bc411244d19d613a867494071934acd49df868e58724dcc8a1284117d63ce85f482ef10940bb46278a4a189a033c51100cd1f76ab090068103201c040400d806a0032073d53b0fb901b648b80e68003000403643db85be0f6a4cbc65929ed1bb63bd86ec931f0e54aa64947aada431a49fc02f1e0521f6271959090db1eeca6d40f580ba03d2421c031186d209601b908c8b6b0b84977457f810204e45c883491b5a0204603887d0a0a00ac00b84fb094e1d1c5148c1b0e46095455b8ae904b608f485542558956129cb2940819b5a020412a8e848ab3129c2e5808709e514de471831688cf2d945728b0d0586119a1b4c02b002e095c28282d914a2294c52b8a5b14be0c9457f4255810215640838dad04aa11542da887b06d2086c59b43698b6a0da46d6887b094e14dc52185cb09e636b42da887b0a6e290c04383688a6f16d41da83691b5a041c0408255071a21ec5f4855913be11542bf849f080a1e242c78825128e2f6c4c789e9222a210c2de8bcd0a3a03a429b48438d7e129c2784825a92a20940728bcd0b7a55a22bfc5b506d236b4083808104aa0e3443d8be90afe15641e18487166e014c20c95648aff36b443d8559020e020412a845513be04e425084a3080a0f341e1923114862cdc2c7857f0d7e421a2e6c4ab094e1afc36886b9184d16d66d680810b6a3ecc08382550ab2141401585cc8b6b15641a480810ab236b4083825508aa1ef44ef84a109460e3c2da806b019a032cb6996228b6b02042ac8dad020e095422a89df09460f0c59d8795094e12ac8c68c2702720f2c90482670da20eb425084052bf208ecab24369810215644ef8107027236b42558017003e129c12a84550b6a2ec4618884309460f2c1e69209011a1b941b48b0d231a1c2ca3b4369810215646d6810704aa11544ef84a307862cec09c83cb24120eb4250840506d25592421c0810b6a36b408382550ab2141401583491f661736aa5872705a617342128b65058643622e6d30b00a610445b245b58ab236b4083808104aa11544ef81390f1221ec5d685cd064621b424f8405108616d45f4858b132e) (q (ReplayFast.packedGroup 6 0x1c9c566832921e904565da8081045222645d88bad03e611543de84ab094e04545d4918d15f2161410e834515323b74915832d04ca279c3c08c3b12ae01ac31c80cb179e5b4c471463995f20204282802b091e2b341698a5726162d2a2c2c4a70956463457c8bb5010222645d0858517621e245d688650a0a00ac2ec8a2b0f9627bc491863915320cb461b90ed091e1c9c56682d300a60b7c86f4639976a020444c8bb10f1221943e589e91346115431c4115976a0204114889903e62e842c28bb10f122eb422a88650d921f1c4f489a3022a18e61a583cb042e2ed4040886509361606202880e868b0d2c2828085043a5a3a08acbb5010208a444c8bb1175a1b2434d81f3174216145ce84550056007c38585810c0a1824532913b0bb20f3408a8345040e09f492a45818d362ed4040822911321c2c5d881f3174216145d686c909f6140c8a68633109a0d142ec913a868b2ed4040822911322ec43c48865175a1b243e389e91346045410485810fde0d145a54581976a02041148899068a2c7c5d8878901022194b598b4a845307cc28184fb04522a6431c8631173a16045d48bb91742181c28284fb175a1d0c39791508b032ee45d08639173a181c28184fb0c6214142c094db0de21c8c8a74639976a0204a108639175222943ed94da8c7350845dc8bb50102141428184fb0d3616043ed8bad132e1d0c366872f22d916065da88a5010108a65d68bb9176a02040f9850509f6229412a86ff17521d0c39182058e5e456a0f9cbad03e608a45d88205177221bc6d6863907760f041da8b7114562c7c45087b904122ed45cc8119022a2e745328581141d18e65d88bad177221bc6d686d50c722dc41a5822311420f2c5da87890fda1f244f389e9156a268c59a8af908a2126c202880a8c732ec45d68bb910de36b436a8505095612a423188a7170a27cc5a88639080a1e645a583550ff25a2458f87a9078a522c4418785068e0e8c90689b491072eb45d886d5095612a43d483c529161e14566825107520e8c19a91911d5d1e662048acc8c73110443784730b730cd45664205975a07cc1148bb10daa16e4432889311362ed45b8878907761f244f389f312ae2d443cc82190c720e541c883c507a22c7c51584152bf62994311820503c62d2c0b387ef08760faa3ccc323068e2b3457c84172e111b5625584a70d7e1b241408ba88c732eb40f98229176216e444d8b710a0a12ac27d84a70c72021436a828123ee2ea413686c90e8e2be4197873122091b565d681f304522ec42dc8893176a226c5b887890776219435f87c913d2268c5668417101d18e61148bb1175a07cc2dc889b16e20eec4498bb50f12219431c8b990daa1afc3e489ef13b2220c1148bb1175a07cc2dc8893176a1e2444d8b710776219435f87c913d2268c25584a90f5648545a5840b0f311b565da8789175a141425584a705022ea436487c913ce27bc4df89bb0daa2e9439391fa8dab129c25582811752192c8bf8af9046e542231cca2b16e22ed44328bb1175a141429683610b3627bc4f489d917b64d8c58f8639174a1c8c44186d5210a45940f685d7231e2992441cbad0956129c35f8705231a37b457c872d065e1d6231cc7ad04a259aa2dccdad11122dc41a5822307962fca114c63d04522ee444b80810b7e220c5da8a250c7108a60f9825517521edc1e98bad04522ed4512889d16162b7c5158dad15c616cc35f8877174a2e745b8810f0696088c72889b909462be458f843904d23d441a7894e845307cc12a8bad17521cbc403808110d21fb437f88a3174a2dc43c8844104524d920f9cbad153216e45d89001176a020443288a3112e2dc45dc83370fda11040f994db17521b34b2841f38b722ec48008bb50102228c5b88897177211043f68a99175a0cdc1db8865203607cc4b58ab5166a211457c872f141a2ea280dd001176a16e45d880811146599c5b850018b722ec45d6863d0a0a00ac00b84fb0052289444e8a2b1b5a16fc4418639177221dc5b88223079e17d44dc96632d3a2c7c084874915f20b645a580e90e6640041618acc8c7328ac3ce801722e60d4ca938b1f01d23a3a2dcca99175a00ac00b87c30dc6406c3868ba50b722ed431c8dad111221bc5b88bb9044611548ea9171963e0974b244639975a219444985911772536c4f38639175116e65d28bad0dc61414403808110f61c8c8b8889b0b7145c65d68bb929b647945d4872f22e1406e80d8bad1b5a0204444886f176a2dc45dc87a5044611548b9838f2d271e0419184a2a0372eb454c886520362dc4450889b176a2ee43c4922b0fda279c4f48ab513462cd4b498af8ad5b11343069474ad2711441a48bb51016088c2828017003e101437c808d2d1f032cb45c72711c5406e4328a99077e2eb437184ab09520cdc3c0901b176a1e944498bb908822e144f98b5108e63bb4b688785102e10143d28699159a10245a54eed975a141427d87bf275a55b4776872f17515a262098acc970b1f243e7878d0af62e145cc501b88c621943e18bad100e48aca2b88a713e62d4480d8b4b0ffe4f3458f84152e0e2b32b41cacd0812014ab38c433094145f68be8accaccf105c5664d0989521eac68445b996e216e4566566197a22ec42588c16acb328ac2588a3aa22b1afc25584a70ee21e9488a95128df712ac25386faaca7) (ReplayFast.packedGroup 6 0xed461a86e10a0a12ac302861d17e2162c0888a19140e08dc5ea87ab2cc90d8e44d8081095612a43ff9215167253448f687ab0c0a2a0c5f893bf17a904ae32381151d0a36b4457812b186a30f4370934513e2486c3258c3d0f1e3a1461a81150dc24d144f48bdb076a10141b18dad115e301c2ce8ae92e0e2adc1a286d48c97301c28284ab005612a40298ca70ffe48549b3930b0f5605cc1698bd515061fd4a1a8a4a82573a146d688af0c8e04543258c0317fe1b843ae812b15b11d7620284251ed22d5a325c6471d0a36b445781150eba30c41da859d018627a44d1864b084a56745b0464b8eba30c408a859d0c8e0ed406189f12436192a3aec6470eba1d8c029841915c91d8e7428dad115e123c24885050e4e509c0d091468ebb191c74281150dc24d144f489f12436192c4d184050ec51b5611b8e851b5a22bc248848f0a0a12ac3939665284e1eac0d086c18bb644da325ce851b5a22bc323805308321414255802b0952329c3ff921526160ffc3d582d314a62b443fa94351435191e08a8505095612a4253864701022194325889b0d822cdc9c18b2b1676167437087c713de27a44ec89a30daa014c3938ac1082256ec3ae8b1705c2485434690aa8dab02042028865101610943f78b168d83191c040864b11361ef49e6884d109610bc1e187ad022a12ac00b801f094e48cc74382510d221b044a39641074a082404685d9243d192e32387bd0daa2c6c9e687ff168e1b04687864a8dab191c36a87bd279a1ffc360864b082e102c56246ff87260f144a346d58c8e1b54560841700a51b5632386d50dfe2c6a3acc505094e1c9cadd46ff8102219459b811516761b849c183bb0f9227bc4ec8ac1066a1d7236ac4050d82192e04087bd279a212c43284ab094e463435a8ded0d7e1b545c48c3116122abc195864a8dab02043de93cd109637b425384ab231a1ffc36a8af7161a2bcc54590b924551b5604087bd279a212c6f686d5065e0cb454a46d5894e12ac04087bd279a212c35a86bf1bda1ffc3f588650daa2e3454a922b13de27643ae46d5810221943258b6515660edc8cf8ae48c971e241dd88130f91191e3de81150956129c61a8c3d167e4f34323813910fe2e44426884b0776192c20286c1231a59046f68b1117e22adc19797090b163ffc10746c18f5a141425587272cca1a44128870a8c971ef49e687ff16d2343c02946478f5a30d408a8c3d0dc212ac25383c30c8e10149198e87046e09443488ae9156e1c2c199918d162242045ea85971c51191e21780528c73135489145b9a8c652022c2c1f126bd10f65a784b116b50bce59f841315d108f62e88aa30c0a191a0f9c5d1226d07be3d29172822b04545b88bad0b7207cc5d0811516e22eb44468dad03de22ac456879d2a7612ac254878110321e143fc9683169507be08a81f317422dc45d6888d1b5a141425584a903de2ed445782f3047a1c8c37f879f153248541db8b4b0816401c12ac96d1346203a11ec2f3022a07cc5d08b71175a22346d681ef115e2ed425584a9047a1bfc3cf86912c962a6490a86bf0de208dc1db8b4b1752401c133907d12dd08f617981ef022a07cc5d08b71175a22346d688af176a12ac01580170952129c5d2879104aa2a641db86d9047a2ea48c68af9087a28545a592150f461f448b8423d974a2eb454c86d90cda099c11e899e84ab07bc5d682f3022a07cc5d08b71111a36b4457825517521b0487a834715f2192c39889bf13aa1d62179c1ef05e604540f98ba116e22eb44468dad115e54ec28284ab09520c8c19b832f15322be412a86ff08be2ea45d287230d82238c826884b0f0a1f4c3d087d1173228f48b242f3822a07cc5d08b71175a22346d688af0a0a1e0419b8a990dfe08a63918ed483df07bc08a8b7103e62e845d6888d1b5a22445d891730f4a1ea488a8ba5163e4d144f48bdb22f907be08a8b71175a16e43c0411583e62e8408a822905e6115444a8bad03de0e3c58342f38452045421982f3071e0e6468142f397722eb4179858515f20ca45664585822a08a40f98ba1175a21d46d68433113e2ec43dc863907961b542c24639975a1ee408a81f3174221d46d6889f045212ac00b84a9003e1fc2179c115177207cc5d08bad10ea36b444f82290956005c254801f05e61ee431c87f19dba3bb4b68881911c61fd42c2808d092e032a3dcc4ab094e1cb43979185175118e65d688751b5a227c5d886d50796141425584a909f6161440c93ad1d6116162288bb10fea126c5158e25041a0f043e78a6513ce182c55a940885e72ee45d684fb0452141457c87490e6643da114c11503e62e84282802b06460d241a58781175a2be454c8acd05a609942138b4b0586110c0f78bb910ea1ccc3f89377126a0bca0f7c89522e636b43ce8887176104565da8081045222645d68bb1022a0d241a586391532256c4f5922a822b04545da80810452226427d81f30f7a2e8428284ab0056005c254801f094e161457c918d110612443dc884f10962a8c2bc93ed132a0e745328a2b0f0a07bc3d587af0e4e097c5d287051a891ee65da80810452161457c889917622eb425384ab231a2ea43648505129e09b43dc494f8a0a5a2c7b64883976a020444c8bb1175a129c255918d17521b2422a8505042e126c1e587b98e161c9c8aa4799909e1af22c2cbad0a0a))) (q (ReplayFast.packedGroup 6 0x56447183450e920ecc6ce8a58875f04ac4538106841704ac083820b114d0a8632c914684170a84105840502f2045428284a70e4610f447183b30196170404283ae887b141425143b38956005c00f84a711c6032c046827f0796126c1cf957702b21af49189154854304ac4528106841704ac0838219042e22a2103c4a7276e04520bcc115095e04542568bc482e7129caab41598e1a37b4382412b822a04ac0bc843d02e604ac0ac9661022a5a5c37081790956129c3868705231a082cb5a82a110ca226c6c5843f2dea0cbc8d781ed06c602141034363acb228ba1a2c21f010a032a150c13906c611541a59206841705cc31193ed02561c143868159022a129c15085d7010a55646d9417382560564b3081790a063a140b986030b2636b445783450d810566095850502f21c8c3de8115095612a425381591d0a36b4457820b08aa05cc1e583450ab61afc38291911bda1cb442587850f0e1ebc11494a30af6176403581210766300c5ff87c713de27643ab43b38b0230c459d8a7f148e1d5c1d9937d169a275a2c0c7c713de27c44ec921b0eae290c53d83c126f9156e09581790a0a1c8c1ffc3ff022905ce095850502f21c8c08a84a702e5128e3918115094e0d2c0b9c70d2b7505660bc812b022a05646d68081027230d461e8c1b08aa088c370878b06c6481cb318323069605cc7d98ab70af617047338a4e86c704e4040802b002e0f2c1e196d50e1a35020acc115025605e425584a706c605641cf88510d7a1c1421ec5050e460ffe25395ba86c704ac28281790e46045425381730b82197c10380b7017a3874add4207825614140bc8723022a129ca514173825614140bc8723022a129c0b98f3509aa138c792417382560454253953d05621c320acc7bd025605e42828723022a081c0b98159094e487c3de812b02f214143918115040e05cc0ac84a706c60ebe386953c86c7045425382b32a7905661ca8115002e007c25385c10cbe238c065808d02b256ea150c115025605e428287230453129c31c913c82e708642fe81730256045425584a72a7a487c331870d0e0a0a843cc41739ae61a8c10c889b022a04ac0bc82070a0a1c8c00f8029094e16a432988e32b76464409281e126ba05cc5758052840f14141144179825614143f98207112605e4392883282f3081c4498dad02f204ac08a969711125982103c17908c61fcc09587bd022a12ac25484a71cc636b4103820b2aca2064b4b96611382164c370934513e2014c4d98407082610f41ff96b503e21924302860915462b52105c12b022a12ac25484a7073a0e6ca54870d0e0a1af44278579022a129c75d84d509b23b0473480850bb1081e0bc87bd0fe608f409581150956129c5978b3709622c8cab2878129520cbc382918d15e105e63de87f3047a04ac08a8179040e2cbc58d84b116461b7444a820b1b5908f625584a92ca5082e59b8887165505e609585052cc205e4ab242078fe604ac08a8255040e5594b4b8d8b08aa22546d68887138247b41058223112a04ac3de8115095612a425386692a7a487c40f870d05621282105c22306b615ec2eb93d3044210141a582bb1431081e095850502f31c9476a412b825607bc1c783990f020c8c103817917122254219849c82f304ac0f78355040e2d843de87f3279a2cdc08a8179080e118c12a81ef0f020e643f984a71d761354760820b1b5a217c731846f0caa3a6a103c11502f2095409581ef0f021ef43f993cd040e222419a8dad158204542538ebb09aa0d5410584071589082e3d284ab1432014c11b88290d2d081e103811502f2095409581ef06aa1ef43f993cd0f4a12a42538b1b168e1e3c1da820b1b5a4d1444989e913e22df45ed89b30b3a3b041b1959104790d8e0728d0d1865082e12a83990fe612a44328e6310be466c30e860514c62de42c581110f9a281c4f389f116ea484c90d85fb2be6156c2a785c109b2039409e8a26840f04ac0f7878106460e641c78895240e082c6d64179825607bc3c0832307320e3c61882071b5a05e45c6920704171e041aa8115094e52a476a868b1ce2570cb3b8ea0840f30c444a8b8d02f30cd4572412b822a12ac254864706b604ac0bc8363040e082c5e887ab242a10da105c20706c6101408a8647025605e443f81390952095453e820b01ca2f543d58e790a9d095625584a70d7e1b9c36786e109462aba105c1150c8e04ac0bc887f06c64d144f489a30b01081e1b18405022a191c095817910fe082c10382551719081e08a8647025605e41b1820b080a21fc10382551861081e3238115025605e41b1820b080a21fc3b1820704ab165c2dc4207875e10142cc8a4704aa1d742398b0d087e29fc31182068b330ebc2cc80e910191d8e08a8647025605e41b1887f06460cdc19a8ae5080a1b8453e80e501d22a2450d821f2d19082e202887f186a30f45c886e114fa03940748a4b043e082c19183372d1a2ada105c3b5172210141ad8d93087e2a0c9ae820a8ebb0cbcb8446d5895252321b1c1150c8e04ac0bc836300a6192e1ad84192169128e1408c2286c72e44574841300a505e622a889b0446020461a8c3d0dc20ed41b18b6902f24f4c5e58ae91936292c55b85a3144105e644d8081044611541ad8505080a1c9c251965f02f2192c54144a389561dac6a1869127020aac15384a28c97) (q (ReplayFast.packedGroup 6 0x12a42538537114a0d1422386530f560e84a9445378862053425583b30f4a1a5c4138ec708e73b2cb68444b8766053410f8205086204ac08a84ab094e591c22387a50d2e52b4b68838f07360ad2223c8a7114a0f2cb1d43b384aa087c218814d02560454253868b055a0e240ac93e70cbe487a1c4c8e3042e032a1a2c8a7114a58ec158c39910d509560a681150a0a12ac12a87270d220ecc25242558862053408a84ab094e1e94348825529525b4212ac4ab029a1e9434a8691040a04540158017003e129c1cb82550e964b341a28ebf245a13547704255874e0e5c3e084ab029a1e9434a821f040a10c408a84a704a20af4042825511421764a9e42559da6129c26b82551d6657e45c6421f8862053408a850509560c8c3c083890e4e5b443d2844705621a54152821e856310c419187810a0a0e2439396d1088e045425382b12959111e3a5956d1da50e261918781086221940a6812b022a12ac25484a70a6e111c22587ad1eae525435f956d0e1608dc3c287eb08e6229c1a688170ff2461439684a3077e156c5a889252b9a153c1c48b9515da552c310455b93e627743ad91e68a9f0efcae682910712138ca8e44a398822e345728b65288e10244228ae70c4111ce0a6844708961eb41918781095612a409584310a6e3d5cab687850fd6525411b870b0d7e219408a8505003e13ec01484a706921d2435e83a504c608242398c2f18823fc458644738952129c1df95cd124a27cc3e7857b0b46162c8148a32888f04ac0a684310a6e0c8c3c08865022a141425584a909f6128c5598abb155e1eb47ab956d0e161e1422388a706921d24545873322b5111e3f58255155e0c8c43287f91522111c1a48ff11515111e2238a89064612ac253834d152a46141dd84090e5a51b4239453789560d2c45387a50d2e0a9c34844a38056005c544825715662a3c25282552a722adc20c854e88970814218814d0256045428284ab0056005c27d84a704fe095c25286970e1654e43d588a7114a088c1a484950e921af41d2844b0452140c25484a7261e194c2bc85d702b611fe05e81ac88970454114827f022a007c253922d29450fa628184a909f6129c329950c86f30e4c1cf963a8527141425584fb094e1fd45e787492aa9087e2539476840b10c40a6812b022a087c14988a7091e1014432850509f61c9c1bc87870f5a0ecc25286f50e860fa423f8205186a30e458490c708963242102c6bf080a21941028c2b185a128c59942058a0a1c9c27d85050e86081427d85050e862c5457690c70652441a23fd1db28fa04021f4c4fb0a0a1d0c3938c411862081461343b38d1a1d621bcc5050e4e12ac27d84a72cca1a4411b82510d7e0ab437a8743076628146208c3106f2309a1d9c4fb0a0a1d0c2538b43166e2ccc1bcc72f226a136479c4293843e053428284ab002e0de414987712ad659921bcd56d1b1d0a4e218812b043e229c247848b08fe10140a681150a0a12ac2548d8f1e6e1c2c1d994952cca1e1c3d584250d7e12a479b8505095600ac27d84a705ae0a4c1d286bd0a6e1d22149c02b0a0a0b5c45288a70446219425383ab2de6098c233854f077e0de44f7855b124616042cb82930b3a0fa4570832d15790fa6a728f0307d22c5a2cecc3915da5c1c5a1459993322f522cbc4d9050642722c0ca4927cd156e25484a70af6165c2c590291779153e55b8abb151e128e3f690fe8767009400f8029123a4e0210fc431029a12ac0158017094e1e9441486970d220ecc10f8323054e557c3c0870b2ada50c4ab39184843f04ac218843302b205343d284ab10521a4410f8696876712ac254839d0752206210fc829022a005c00f84a70766197c10f8d35243d0ece47180cb055a0eca218c12b1b5a041c7378179044610c41a59670886304ac6d68e6f02f2088c21e814d020e1e9408a84ab002e007c25384310d2a4e048ea83a104121a0a218cdad02f239bc11181070a0a13ec253956d086212841a487492a62251a218c7a5095600ac00b84312d9e491221ec38f07325a4a1d9c435270105ce1d78172868b3afc26c8e6c84170aec854414d822a12bc0a64179abca3104a7b8c3882b3398c2ad414d841605e4ac8820b07660534386815906960f2c251414d894e04540a6921f0af6039409581790766305c21e8dad183e0d145c0844107761f3c4f8921b0a9e28ec2ad85a902b22f84396810f0ebe136409e455b915a36b22a7c4a7243e1704456414d81ca04ac0bc820b0766305c21e8115029a305c5c083bb00d636b41a2870d115a02142fd8a3b270a168c2d487cf17c227c4087921b0279053600f83b3029a082c38681590696128eabb84331a0510f62518c1e876705e410587a7022a0d1409584ab0952007c253953d28ee52a42bd806b1da61e143f587f907662d6c60f8c17088e10f42a780e5245a053c13f8a3b23f2128c1e087cf13ce27c455a921b108a489c09e872d160a04344ef8a74894721bc609443d8bf6205c5fc88711b590ece2578114868b12ac25386bf0765082e08a84ab094e0d1410583b38dbe1b1491891f905021b6c559420b868a082c0958115095e129ca9e857b020e219460f8c1718361e24a3287c6868b04ac083834511490ebe1d78c0b21962a1a1d7c3af14e2181c53643af8c1618345ee43458256141401584fb04320ebc21e87230e1a) (ReplayFast.packedGroup 6 0x2bec5bc841315a90f4e25583d30f360ffc9e780e9086223bc5ed8367046e4bf415d43ff949a291c1ff8a2687a72f441e99480886310c45c68a2716f20ed457d4431990210c457d8a4d07fe291a218cbf517da0ffe439948087a72f645e8887316e9059628284fb094e059495c8d8287671e94255802b002e1a4434a882925990d1625384f109e60224383427990922bc20f7c7bb0f3a2cc20a6c14d03de17fc8a3414d868a005c3de87f3047a00ac0a6806f04f21c0412f808903de0ecc47180532c22032cb23817f042e20bc1c443b38a0a00ac1a5834705a64c2c1d8c053071334345a3961d162d0d16037814d04f21c0c04481ef0f7a12ac254834506460d2c3c08e63103236b21a2c8e32c220bce0ca80ca84f31ef43f9823d03de4e0410f82bb215508ee76a8818843f12aca9041ef8a0a087c191878103de1c9210fc14d00de141410f87010e49087e0a6806f094e087cab2839d071e15d412a823b09de3b04a2295f30bf6161a11dd565029a1ef43f9823d261208ec7504255894e021c2e284f2843f05343de87f3047a4c2403784a7043e021c27985cf0b9609e475096d104a909e610f806f010e1ef43f9823d047708ec15d42559b5a398c22a96f68477053428284ab005612a434481ef242a1e0473482d70506491c753421f829a1ef43f9823d0a0a12ac0158017095200a4084821f04761a240f792150f023a3c16b8ea705b62b4456080e9143508ee10f87bd0fe608f415d421f8f7a1fcc11e814d26121414255802509f63a8495390a4829b1ef43f9823d00de45740a682071662379c0f78d2d0415081e00b8025003e00a4253839b2dda1734768414d8f3a2244782917280df129c08a806f029a51da037c06f0176081c0a6c12b03a61e740378115002e007c2538217042208640a68dad043e2b8c0468e652ab245ca10fc14d1b5a01bc10c82010422085c09581d30f3a04542818017003e13ec253823b011a487c3ef955922e618dc1ff83af1df6270410f8d8a847736b4095879d022a140c27d83d31cca45cc1cc96990c663bec1d9414d80de086410081d30256045428184fb094e22443ed8637284205320e9c06f0256045400b801f047604e40e98211011a0954037823b0272074c05d820684ab1f6c93b822883a704ac08a84a703a508ee10b806e83a751dc3ed921e80df04ac08a8505002e007c253827905e601bc083813914ce0d2c0468727294501be17982790256141428184ab0056005c00f84fb0052129c3ce806f079e598c21e85f508660b4c8b9849f28a61284213839f02f602b41a5808d0e92031435e870903a608ec72f8839033a0dea11dc7bb0a0a12ac00b802509f600a49538471242d074e0378279086612841a5812b0bea129c25583cf093e0e7cb3184fb0a0a1e7421e91730e921af43849489022a16fc08285ad0862397a037c2790a0a01bc0e987250711074e03782791b5a04ac12a85bf1cc901be13c82f31b5a04ac08a8017003e129c5718a29011a487c0e9823b1cca16fc037423b8f3a005c8b988f32ad60d12037c4a728ee1f7c2bd8dad1cca16cc03741d39b5a1eec21a8e5f21360d14b67406f8a0613ec6d68e650bfe199431d89430c0a129ca3b879d0f76005c014883710721df42388109034e074c0ec83ab04c60ec45138b7916ea2c6c54a8ac9021e03a43cd823b00de4baa1d8d447076221dc5578b6117d2308c52183bd06a2111a1d8cc2d168629345fa8abb069e0ec4223c10f09725bea1d9c9c11b162234b4b42f385e604ac28283b30f3a1e7c39443b387660bcc09583d504f2045428296750fca16ec3938431887a140c27d84a7086645cc24f9453094218c4acd83af017a0ffeaa6911e87670bcc13c812b1b5a04e43ce8a251fee426c1a291731cc90d163c08e9b272e3a9c750846f05b62b22179c27902560d141d9813907121e7417943b382565a4404087bb022a12ac254843d264a1e1472f879d0f2d0e2609581390f3a3b548b9434584f204acb488081022a1df43b582f322e604e43cb93251cbd0bce09582792cea5a440838ff71cbe36b408a8f15138221d4b4b427982561eec08a84a9094e09e417987db1e6e08a2179c4a7022a04ac13c87bb07fe5b4474342b3a76a202a149c2931722192c58d429385e6105c85a4279a9521f6cb404255822a362cb4b88771e29087e43c8f1482e712947ab9380829b0ebcaab412b886204ac2828017003e081410f825502e61c2c0a688a7114a1c9c1118293011a4f9a0a6c173040a05343d282b3270209e408a8017003e129c90f8a9f011909e6015850504aa05ccab6814d0f4a12ac2548017056655ac3c287f905ae4e046a3870b043e0814218812b003e13ec25382790e921bfc1bd94c507124f9c32f815884f3238c00f8279062e0e44228837b02b2531432f93e6856709540b9870b2ada087c10284310256141428184ab09f600a425395390a6e5b441aa839b0f024e5c35e8749062e029c0bd8ea100a63a9c74b8ea507be2b120b9c255043e0814218814d0256045428184ab09f60ecc22582b326da0d1422387a50d2e209c36a85370a9e0564a10849b0c6208340b9454f810a005c0148109104e22842a796d10f023a4c5e68b75066a2b422a7c8271d9514de1d183992da1111e1a28505022a1c9c114434584aa112c1598085043e0814218814d0256)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4140e98105020e080c04381ad1149080e082810704062292103c3951e0d080e0828107094e085c10187d30fa213c2101c105020e06b40448203040e0f3c3dd85050a060ac424d8e87084a201476a8b30840f0414282802b002e02f4393820684071eec282850306a61e8c59888050846514410b820284773fe4554421f802e00a45c14203879e00ac00b80292a4e04243d18e87289e080c435965a840f397c12f82bb1ec507be25584a71c1e0a0469641d9943e286c1208a3a835312a42538593145a2844601857d27a22fb20bcc3371a6105665ff8b7d066e2a920a6c08906960af2082c14d020a05e40ac8e651b5905660bc8105029a0564a9d81a903b207bc40a823d076107be082814d02f2056403781ad011207bc00b802b0f3a096c101c4ab0dfa1a420f7c105029a05e40ac81d90352513c1d841d986aa1fe40f741ad894e57fc27941a982f20414a9d84ab095220a411d417982f210cc10b806f01120d2c1e593e7094214dc24d41798866085c0bc8323094257d40d4853702ca5b420d4c217086605e419184a1113e57d4082814d00de12ac9f388e3010e06b40d487a50d2e1a449c084ef047a205cb0391368353021c281802b002e13ec696825b215213bca1086310b0e40b41d790b082f310cc10b8105029a01bc2698505095600ac00b84fb094e1e040bc84a12bea227cb6893e711c606a40d6849b07260f0c12b821f1f6a424469692b92af642a20bcc7810866085c082814d00de134c28285030056005c00f84fb00520d24169842703b236b40bc87bb0f3a52242fa83cf28ba170c2e784ef0dfa514c318934d04b63e9c0bd80ad075e06b47888fbb021240bc82b93351fe907663c081d9104e11ca0ecc49509061414015834905a6109c0a687810866085c082806f0956129c0d68f8b2c4602f427984f500a6076410187a50d2e1bcc9c08ff717a606140ce81e1040e341482083df21a5081e0f0850509f61d247d7902520e641e4665905c8407141427d83490e9212ac01580170952129c12d94ed0d7a0e942bc8765075e429a0ecc4a709e6588c282802b09f61d242818017003e18dc318856526c2077c13e818b051e096c85241ad846e087c83482ba8353022404381590a0612ac25484fb094e0e841cf84532aee18dc35e85790da2161c1d7910309de43ea0b2c38f0f020c8c24d414186ea3e340688f78820b05943d4806f0ab2053408281ad10ca228444e81a9172a2dd45c68a271712166c1b089e7156a484c4e98b4712861fe4531823d02821f045bc41a9835a2274450886502ca1ea408285ff043210d40378559029a134c282802b002e12a4253820310da1a6441d82d7288e1fac10384f109e6198c35f806b011251f430281a9284e0764814839507420e949198317046e096c14b80532a96211c50589eb12420a445598a9d07761f3c29887c883b3181435f850500560b5c43287a9020a10d41a984d30a06005c27d863b03b208dc12d962b06360a5414bcd9f20690a56a2380532a96211c50589eb12420a4414b41d9886a1ea41bf948b030a2bba0d4c60500d6511c10c8503094e0c8c05e834d03524de40b381d90c3e0a54505895b108e2db4aa583ea852b141401582d713d6248414b83b705220a5411b8263292a0c8439684a30f9e16444f6429795662a7450483bb0f9d081e2ff8165086a1ea410c81ad113a080c41d87eb0a0a00ac34c82d7114221b4432810506a601bc2ac814d094e16c4329820709ea4f9c02983b3069a0a5ca4a962b07a6117405382e906410f4eaa5932308122d945a78a5f16a62a441df8a8c87670a9cb1f4297aa96511c43284ab0056005c25394ed069a096c8c2830729161cb4b6c88452646282c20489eb16ca2d3c1b08a22840f0d4c037808909de544c8b5420386a601bc28284a72da21c941cb936d0d16094427a95131d3e3ae43fb8469017a3aba0d6c1650bfe0864037814d0a0613ec6d686690cca17242d8863b040639ba0b2c06f029a140c27d84a7043217fc0b284f30b9216c40d68dad0cca18ec10384331cdd081e4a18dad00a60a5c740840d299e2d920d6c06f094e059427988a10b9213d42ff82190a0a06b43808725228d06b6253806f09ea12ac1d99381035a1e9434b88151d8e3b2c59841ad894e01bc27a850509561c1c39293e700a60d341c48457230a0bf44da41658bfe08640378559029a134c28285030956005c27d8029094e01ac044820709e24e1433486630d7e042443288a1113a0ecc0d381ad27020f4c057817b171e0fa41aa87f92da20e94598821f0f0e1c1c15d86bd07fe059484f92b91f710ffe5178bd116ea2a745e693cf066e12ca1e9c06f011217fc1038219094e13c433483b31142250c1d843b3895612a44149381043e497415d8ea11031081e037808900d617fc10c8559029a005c014857b0b9216f42d884ef0212081c1d988a1086611fc53c43b387662c6c5a18b2316762a3c50f8c8110e61e343e589ef282e536ca898923066e5c0c59943b387ae00a400b8109069e0f4c4f389e913e22f6c90d83ff08621e6c0748a4d148e289c50b8873076a36b41d98a432a2628ec19b823f096510c65ec8a2f16ea2a745de87b508824f3c0878a3104ce536c5e443ff88624f3c09e83ff021e2ef2218ca4d148e289c50b88731c7e08fc6d683b314750ffe3cd93cf1316) (q (ReplayFast.packedGroup 6 0x3942a687ab0e0e306c8c6823f186e2c4207ec4a9094e18bc2b840e9804a1a8c08280252d0e04ac25385bd09e60224074855901fa02049c188651136041c5a18b37143e2a3c59d87ed13b6163c4f38b27156a402cb00844d14b5041e08280252d0e04ac25385bd09e213cc035808901d203f4040889b0d7e043c20c810706460d2455e91a115ca2a241328c3a821f020443293830ab216f40878c41148e1fb40d482b32df1043e0408865094e16f427886bf28c64d12083c105004a5a1c09584a70b7a13c4279808901d203f4040886527061afc2ac8223080a1064103857515ca0ed43e489e917b6041c0d48366820f043c2c78107142d043e5508107847e34249ab40fd894e16f427884f301121afc2ac9687044612a461a8c3d14962cfc135858f0f1e2fc41c690290ae2041c62283950742181432788651092152458880e5069229f4202849a81d30094b43812b094e16f4279808900d6156408285050056005c074810701fa30c46208ab3148e0ef40878b3b1a121c8c12e8c17047e42ca087d687035230f443282230952129c8d8864f0ae22fb4087813d11da2ad459a96ad161a29fc1a480a703c2062c06441a981ca55a207ec105004a5a1c09585bd0ab2129c27886bf01d2041c43284f3011201ac07e87890f8e279c4f88ab52436041c4328223210217f468485490cc6039430281a907020f041da9475190506a60d482bb279506a65a18a1f28ea0e2c09e40fd820a0094b43812b0b7a129c074810710ca13cc0448ab7210217f46848b3f0a92306c11f80e5279503a6111889b0bfa19a2012c463020a080c22a80250d7e03a409580fd0352088c44d8221071a481c2508dad01022ba45f883c3079648242028c3d167e292c2c78a20840b21344c841a981fa06a40748a11020a140c301812b004a141410b8727029a45820d4c0e90256087401280fd020a3a146d685050406115437c82050e4e05340d485030c06066c7c8420581d204ac04380fd04060f3410e80250f7a12a49f9815b029a0e7479b414d89de4f9a07ec0e9004a1afc101810506960d2474380fd029a020444d8499091e014c282802b05a64c2c50881050a06180c0958209040a00a4281817b21064384aeb904e8413129c27980bd1f0508162ea941127d9053613e8c3c81fb1414015834905a60d2c074812b0406041400b84a7079a021c2ac8e851b5a123c985805309e633b4104814506ee554c12d40e984060414282802b11320204074834b06923a1c55b82d316222ba478180fd029a3d1c212908f05862da20a6c1050406009435f8899010203a407e814d03a6173c9f9414d95d23a1c1a58ab71e060d245888bd514960ef4a4b891f17b657dc2178b3e81fb085c0a640e9842e299a012c203042e03a40a6823d020a14140158017004a0c8c1a5834905a64c2c0b9825b03de3ba47758053210a438c854813f05be0f0c5748ae115122b9455e8ac506ee0efc9158265088603f44f38c3b146204a450d414d88aa0f3c44c849e804b03a410b823d0406115400b8025003e00a42538b1d09360e4c1e183cb2dda173409fd381094a082a074c23d040611543de81050a0a140c01584a7080a04fc10f83cd01d2020443288991136123c0958603010e13dc0a28209084a066c16b814d13ea0ae47878a88829b1414015801709f608dca65825710220eac37d8291050103a60828bd5027e039410b823d040614140158c35029a2cfc07484250336090457482d710ca22642478c3d13ea164c11b93ca829b04fc07e821e827f080c22a8105029a226c0408bd5186a03a410d8b3e81d3226c040810501d222148f140e9820a129c0958c3d071a15645048bf109ea4574525810f00d62adc07486e3027d05362028217047a080c08285050a0613ec301824110ca2264247848b040a10bc1478c35187a2ba459f82812e0e2adc37d814d052309b43a3428f885e1094247889910ca140c301840508c64f841478291167645ac81081ef01d2363c52380891be90a4643285030c0610142c985b916562cdc58b82810fde213c8b490212106519c77a904f03123e52147cbd1145a2c8c5a794f529010a068b591010ea245ba120c455020a36b47428a672d2a15fc8724203820a3a1c1018105020e228c095824122ba536c3689154848304140838203114604ac11e822305024f9c277808911c6509c2ac863d0a0a005c27d84a704821144147829104f2193c0d0837900a6126c7b6831707861d0c5df86f30576425c85e905b214202747de4291979a28bc5688a9d066643f4802813120c90a3e00b80290212087c61f4241820a041c10188a3025608f4111828127ce13bc04488e3284e1afc2ac828f0cc60904202821f085e166413cd59f2b424072120c10704821814282802b05a613ec3a488a3044612ac00b84a706f2014c35e834509360e541d683c307d2095c7bb9665194e119c3c38b4304f22cda147c1070a0a13ec3a48ed50d7e15644518223095612a4253864f0342062c81685712bea0de402986bd068a0a3c227886b194e1a343d68b3f18862c5a147c029003e0494282802b05a6041c43291ad2a2e119c653836904fa2d0c50f8b230ec22c9a140c23d0406041408388a30256140c2539147261e4fd4279427d956e2f545258b1115d23c0c3c6859b1c9909061d0845307d108f60828e868407) (ReplayFast.packedGroup 6 0x21943c08b310fd606a41a881c3081606fc803879112e506fe21f8017020a009409c886517f206fc60741c3887e0414012813910ca30ac60381bf83e234c20d4c43f0222141400b81050e46009409c886516ae2d740f886091dce34c20bcc02b020a009409c810f0fb612a425381730ae212ac3e8813d1156485400b8be916f22fc45508be116a60cdc21f83b7142905ce0128105027204f445581af0056043c3ed87d128ae140c25484fb094e18cc4269029073a2cc209ec029005604140128139021e1f6c3e886bf0a0a005c391945710ca12a4253889700de1bdc2ac81ad1daa01ac59881730fd6113409e85710c0a193c423854714162a7400f8b75179224841db9702827b04140128139021e225c015817900de1bdc2ac81ad00d605cc22686bf10ca2fa45bc8aa117ca04f45194179820a009409c810f112e140c27d81af0aa618ec0158505002e1c8c0e981ad0dee156403581730c1a453a0b9c02b0d7e0414012813910ca2e5461c8abb185a293421f813d866e099c0f68be2805304f401480e9027f141400b81050e4600ac0128139021e1f6c89e40e9820a009409c810f112e00ac3ed8505002e1c8c25484a7027e03a42b8413f8a6214bc087802b0d7e005c0828025027221945f48bf117c22fd425887b50fda045440486f713fe2f943978386805304f429681af005604140128139021e1f6c3e88505002e1c8ca2b88650a0612ac2548029094e01bc45586030dee48540bd8ee51dc6413c598884d0ae245a45f48b7915422f940df81b5038605e209ec51d0aa614b40d7802b020a009409c810f0fb61f4428280170e46515c28184fb027a225c31d806f04321bdc2ac8743035a51f476a8b310fd604fc2c185311486285c51f8a4d147605363978ed729b904fe83f916303763f7209ec553005604140128139021e1f6c28280170e46140c27d84a70c0618cc8b0912d0aaa45a207fc02b020a009409c810f0fb61f4425480ff0a9904ae2ac81d2821f00ac00b87070d36043c09e812b020a009409c88af09a6141400b87231e5e51f47ea8055273e262446f8f8b228e02ec327907725e6453a09ec1050a0a005c39184a72245043e0828025027222bc09584a700d613cc32c8505002e1c8c8a3402b8a0a005c0828723004a04e4281810f022a00acb3f930f027a1724696916a827b00ac08280250272515c00b84ab094e22bc45587d3027e04f435c86b50736212c598413f820a009409c802b0a06043c08a967f261e141400b872322d504f611d917b18461b64555410f820a134c0e940e98c9e451a040c0e900a5005e0408017021e041401281390fb659f4095410f802e020408280250272074c37e8d09115d007e5e6833716e9005e0828025027202040e986fd114e515c00b93cd109a12ac3d688af0e02141428187272cca007c1b88219021e4c3c8a3410f820a141439381d3004a04e445784a709e6198ca3e818d0342509caaf82e31e7d007e2558105004a04e404081d30dfa229c25480170f5a48540298025020a343c5a38b69082e2b1200bc10503a6009409c80810dfa22bc45385590de61c0425584a907ae043c90a8689002e04f41498052802f0414012813928ae02040e987010dfa22bc4538559071a0f5c08784ab09524854344878708b60d54014801702121afc432801f094e194c327862309e6049403583ab282e098c13c8bd517a22a745688333187504f622d87ff020a074c1c680250272515c28284fb10c61d1c6678355020a074c2ac801f00520494ab393bd080608640c49426821f041401280e9020f10dc02940e9804a0e22040c06f020a4574282872702e500ae08284a709e2074a012c107010203a401281050a0a00ac037810f114a04f410b908103521c8c09f81d9029904fe00b802b04be07bc09f808906960ae20d4c02500de420408287ab0a0a12ac01580170e4e59948fd870104ad04f62828105004a04f43d5872301d24204083808100de043c4528455005606a40ecc34b0692557c1698053261633b20d4c0170056097c10b85050352122c21282d704063d8c7c989f505762b9456c8089056a168484381d8840706840cd85488353005c015825f094e1be424d8207079615d415d8587216504f6082802501d24204083808100de043c45284550f7a12ac25484a7242a151c2a6819f033a085c07f8165166221342b8858719da3dd2087c1070102009408285050a0600ac25487bb0f420f3c44c85c30562151c2a6819f030e085c0b2849b16620d2440282d32359041e0748025020a1414281802b002e13ec6038107187a1e841e78c3500de1a842e18c25150222643f3908118562adca108c450c621d0c37e8b3f04ba52cc3978c1b047e42fa083c7c3025603a40128105186a3a14083857b0b8a292c1e0810f0f9e083c3648ab70df630aa087c105004a27bc0879081167d043e49181050f8604ac01281070b8a292c1e08c3506b6085c0878ab70dc6041455b85050e4e2ba409f8f03292e05341a48b10821f041407487c31d0a04ac08382170af636b44528455186a141437d808906960f2c61586c90936101450c8727046e053415c4107820a00940748c070f8604ac7428dad114a420459f83b50f1e30d43e184ab0952129c278825509e61afc525806b01124d142d08ab713de27c4491921b26fa2a0c07e8bf1139e))) (q (ReplayFast.packedGroup 6 0x57aca2491188b17034c0784589911636f22c3c0d30a390abe93c934e828f051c908429f8a2e0a7c15781c28b07034c13545818bbe180a2bfc70f1801129e1ec84a68afb08ac01d82ad04b62f1c346837b12ba0e4418f951920624f6a2adc8dd05ca582a2acc22b241e407c0ba83f700b700b402d831e8a9f010c115920f203e005c22b94c72af914de0ba802c8a631c3cad88360883f11a416e841e84f31a7413c452f8e2a51241044503809e140a11dc51505761c6c11d451d806a46f2286c42d2d811416115820884d701541354503805e0f6a27dd1a9044a5aac8d544f78456023c906823b01560a3a25cc2e100a512ce17e924d21121d1212ac255106e129628a84a48957179c14744a98a2e3162253c8f902d10c961928da4891f145c24744a58bce1c6414744a387520e8c0ef8b8e84df146438793ad04dd12665e18beb0525119e32c8466892b1c54ab9448f8c9a17745c5828f07ff106410283fe89171c3c94f4473904e19646a5847288ff19f45f5930488e719f473b868517d6212c563930488e31c3c0bc85192759119e4138d4b0cf9117e03580990195116e173895e87630ec49eb90f88897023c223c5dd0887145c14744418cb2209ca2587271a9610f69378602886300d41ed442385ce50dc498923a883320acb2243ff8dda4b52102c64d104e4b7c3ed8d4b114a14e4102867c87d70f0c1bb43e98e36145414a83ae81df00d417080ee87c301548d143d3801656fa1e2c30704050ede28a82a1075d0ed670a88c887671a94af743b188d24ca2169c31105a50ebe28a93ad23920a3a1c6c81d26a90e261fa82d680b30a842f74017802e01621c3c01714010de600b96da86eb005c9584123802e048a1b4c0172d350d9e00b96a486c7005c5a24113802e044a1b0c017204d0d5600b92ec86a7005c1f04351802e185a1a2c0172bb50c8600b9542861b005c989430b802e5182174c01725890b6600b9196858b005ca0042bb802e2f5a159c01720cd0ac600b8b628543005c9bd4297802e4d4214ac0171d690a4e00b89fa8523005c8c9428f802e1432016c01700590a061f6830d05a909f600b946b012a1c3c28c90270622304477f92b507ea08ccb0187850e9a1794015411f802e1c3c02b8519204e0c44a92811f1726580c3a3427b8bd2565a13cc2dd254109d600b80570456483ca4e94bc84e30b7c92c426f802e409cb6b928a84d7328c952423f85ca05c61ef81c125ae235c47c8929047e05c2131c37f289e597429f85da84ab1c3cb1442418bca264208dc017241e08aca4e830b277a046ca5d423f80160b1211ec45d14c20c7a11dcf1d05ad08a6ade82ca8447200c20042219a660f7cae3421f802e010c047920f203e08acb6580ab014a2d140168803043714a4a06420f91ca000a105d2dd02d1082638a96b882f3005c38790270a32023caed81792dae1a94391929f2caa5baa101c7bf2a9107c638785192b6e4eb4352817883df0b7c84c41d985be57520e9c3d927b5070e98c930c82b357849ac82a702b20c1c72141bf88d60d0a0d6d23d23ea34ca0d4c25b1a8e19d43834179802e1c3c28c80912dc24aa20acc5190e1e578418382a70e920d343f98e7d112a3bda0a6c2e705060b6c5dd413f84b6096411687af0f0904f638a82d88273117c3a08ef0825709c437a8e60822b005cae2410f8a4a149c970826e81e71eac7f440ef86be5284adf400381e6000c0774105878a09449b640ffa3de3db207ec01704ea09ec01640e991223bc2040c34b236901be6939195274500ae00b8d512c66217a014d3a31cc2349a012c2d3241a4b3a00fc3c10f9d005e082801f005204140e98105004a04e400b81ad115d005e2828017020a1c8c0128139094e0a8427940298112074a00fc105004a04e4087806f003e021c0d6401f804a041409c801f115600ac08787db0fa2141400b872328ae12a42538ed5166221342b88029178244f2014c4ab020a009409c802b021e1f44254801f115648543ed85030a8e15344c9819f0101007e0158105004a04e408787db0fa2141400b87230952007c2a3864f0cba04fc0e98229035a51f425391231faa41dc11c914e803f04140958105004a04e4087889701fa00ac282801709f604fc00f8a4306c6292c5268a3b145e1bdc3f687930a5e1d0c0a68a3e803f04140128139021e225c07e802900561f6c35f8865094e03a45348bd5003e2f345ba8bd90c3e1fb42208bbd0b1a045437b9651179103a62c180e881fb00a40158105004a04e408787db0a0a005c39184fb094e2abc5548a5101fa225c30f8abb154203fc54e84b1022a1bdc2ac87431556285c397858322cd03fe08785bf01fb041455b801715521e440148a51004a2a540158139021e1f6c3e88865095612a403788ab0dee485407e8aab15222a843db866d06a21fbc2058053117a27fc3b3851d153a151c0cf854c805300ac08280250272043c3ed87d1095612a4014813d1156485407f8159156e2a4454e840b0a8e15340b9c19f00a503fe0bc8173027a00a40158105004a04e408787db0a0a005c3918b7516fa03fc3048a270b12458a0acc17902e604f4014802b020a009409c810f0fb61f4428280170e4612a40d4801f02b2151c2a68609033a3e6a0d4c3b702f204440b984ab020a009409c802b021e1f44254813d1156485403786f728ae) (q (ReplayFast.packedGroup 6 0x3d0a0b2c09903ca059406586cf032e3e1a367c1930d6b065c7798f4924e63d0a0f2c70f0a2a0a5c16c808f1ebe39ec7b3847305b64a4c7c788d703ca085448a827f0e4619ecb7341658e1e1ad40b295eb2892014c1709055214e42bc321809c82cb1ad40b2809920e63b348218f8708e606c40d086ce82cb026438786b50d725124367882708e619645b9839902c91b3e0f086bc8d8b39ec7aa84730d87526c7c746c1abd61af653782c3197d1ae60dd89c48d6b02ec0c98f871e92160c7a146a380aa1a8a350c3610bc2122c343868f2dc51a669248bae8a9f025414b43e984aa43bc7c2854f2bd2153c7e7811b27fe42940cd805305c2023c76380bb20e200e434c90d3030a2f0c10490410cf61a143448225003a474c1f488d711b2450c48a89532736091ca8f91368d3302ec838854f1f9e01540cd805325c6235c47c94e9030a41022a7c19b00a614640589071015e3ca408d93ff214a0a0c027846905c21c3c26c91bb11a2232449e898125920ce225fc641226d01b614192e3150a01b446c425584aa43bc8078f8502364ffc85284bf1e5200d402a870f2376136446588c9150a25e48d4898127fa434c39291ab15264e7c27e867b0d0a1a2417185530d3612d495a8eff0e8a14b4013852b242912fe08d93ff214a023c763870f097e4104069854f0d0a1a241d7826b22850ebe25283ae8a9f2f0c1f090d2897f046c9ff90a51d963b1c02a870f01760d540c490712286014c97981bb08d20b841af88d711b602744b089110c7a190c320842103ea452c89b8807024e13bc3ed87231cee4ebc2ed8685109603ca036c06d00e1095608d870f21de403c7c28fcf27fe14648528035015e3ca402784d923760a0c46588c9122a2604392867b097e1a6c3a38311299a434a08dc6b5201e451434c8f2909be153c877811b1f0a023c0cd80bf00a64a1c9aa9071030a1e9412a90410d1a450c0d888d711f205b4a7986a08d6b1a64794802f228a137c2a790ef0e1e046c7c286b5214a0a2497488c927fa14548a19407017e41c235ad355250e1e94047802f1d8e1c3c05f868720e20edc096961722851a8eaa292a48d430f6492690d28d33153c8778697817a3e12348d0f325d23c6a346c05525e6474c821467180aa46a49fe92f30a2a3e1a2ccc8fd11b6474a2a7cf85228a153c08d870f214a00e433f859900a60b8432590d317864d549b487a50d2a009433882e324f646ac0c288d7201e24542da4599a14a0a1408d80550e1e51ac392935522961e943aa86950d1a19c4869842d05ad153e8a2870f0e4a1a1c3479355011e046c04c83231d8e135c1db91430a9e032c794817f051a00cc6ba90408a9f4d5438787250d1e023c3438ec7076e450c7658055017641c497981bb11ae236c4b089112936452ca35805308d2191c869854f0a09156e2ad92e281af27f428c80910e8e300405680d70b31182e51b96c70c151a3617282db28591a0e14782a1271919de9b486628c8f0b7432346759a3e452a336c5ef0cee14a40164663aab617bc3b786948cbf08549aa40d981b603642f7435186a200aa32ec7f3112620da32ac09301b200b2325c28500aa4b8c17288d711b224544a9910f285a1b5cad3464780aa4b8c1728e7511ba236449e8953067e1b349cf425f8e8e252c18b41f38682354208dcfcf0236451a0dfc755037d046e08d825f2cde07ca30bcef31f123d9c7af828925d2232c48a96e48587185c02941f383e63e1405784b7058518be31786471e5907ce3878519012212dc0228f8503360d84057861f09ea51dc9d6872526aa1a3c34388c1054220dc3c29291112614842928d8103e5185e1d8907b20c5097e30b811b04be3e12323c62f1e360a1478645cda15243cc79690d7202641d48228283006a013c113812d01a64c0c125425f896e097c2e683610e1e146404880b1015e1c949aa80970d1e0a8430488368b9b02bc161c4f528ee173212fc70f096e51ac05784f528ee173402182c30e523614416843504b2097c55896031b12361c3619144858702bc04b82c28b9b0ae47878cfe858702c4a3581890b9a43bc765900f20e2452c8208387025a11bc77a91428237185c08d427d85ba0b84845411b858609f47ef82c304fa3cf47448fc31d16023c020819b0b96014c0c780cb05c2046c7db427d91c612dc7c2827d033618e631080528c5f58dc87982892125188686982dd21dd187e1c7839b057a55aa1c3c361070e131a161c2c30c2f59bc7e742c385863f3c25b8f8521de185c13e96228c2f429416d90d284fb0d84387851906221f74b6694d905a609f4a02801d2c061dbc3b585ef2a4a18a43a6460bac7a097a161c60705863f3a1a0c39f1cc2252a161cf8511c601ac25b947717361464048804f012e1c3c058828f0c12434c8779145201e41c48a582dd051a49c43aa846f00a6232c468818911f224f4820923d05860d02304c70f26aa2054a3593ad0e4a50342f581a68c0f3f3c2e6cf29015e3e122e5cfc31f7e0b7402945c581b6042207ec0fd0d79170e96a828e8b830ffc94045bf902e4c3a2ddc545263d16e62ee85a986c203222d1cb131f81168601f80950235167600993c689571c4c255459b8e2253aa2ccc0fd2dd9165e38a94048b27327448945918e1e0bf45e192b526aa57ac3d296030466163e04a82fd249a0edcaba458d8e1e) (ReplayFast.packedGroup 6 0x27638783e9052e02442ee8515052602721f4c05300ee0c8c3c084b707d2163c2c88f5f1f0e3d9c7aa94f305be23f430b88db016e474c79e458f80a60fa403b83230f0212dc2c181f11f0e3cf47b38f550b3253ca2c1c70f178655842c143e980ee0c8c25b878107d2164405c8f49032602721f4c19307d1160e9aa95eb0d121a1413544d79f0e3e0c26a86a287d33d2403b83230f0207c425b870f250e4d54af586890d0a09ac04ecf3d00a6015404e426ba49a163c17e817da76604ac1a6409d9ebe3d0c2188f6680ef1c3c03b817d011e4ffc08d818b0342065c14b95eb00a614c41358e99206e410c812904b09ae190c04e8faa84d701dc0be853127fe046c0cb81a12bd61284161819d0e1e023c14b818b07d209aa298c043011e577404b807d05610fa602987c107520e5c1d187690ee61ef474e8ecf03c60dec81881b51b7232fc2068cd684d701dc0be93ff0236065c0d095eb09420b0c029819d0e1e023c14b818b04aa09ac26b83e91f5d135e1b094030a610fa67e881e10b9606d465f426b84d643c42c1900284d702640f0826b23a606c446d8cbf12220b7432590d484d741d482e84d70c8d09560d0818b0a0905f612a835502f9095612a817d0b720fa212acf4904aa064c1f4425582fa14547b780770e1e095414b82d901223d9c79e929305ca235c494826b00a616860cc80c884d706fc16e82c882fb0fa40be8e7b1cfe01dc387826b2ae61a1c26fc68f245216a2135cf8704d605f403b81871e923d540da8e7b1ede014c0df816d11fa469c46d890b23a6526c79e86a11f1d09ae0be8f551f0e3dbc03b84b704aa3d0c1358f490bc60d8479e805525e606ec46b88d911b625e44a9891109be19ec345803727364edc25a8f830a5a4c1436144df89161b0a135cf4304aa05f47aa8f871cf63dbc03b81b501a64d0413591a71e7a242c35086c282fb05f41f441bf87b20f7c80f8f6682fb05f47798033037e031a0becf8709be39ec7b78e7f00ee168405a8f671e7a0b940be8f490322014c16e817082fb05f426f454fa7363e0a26fc2551e86153c779802f09be06fe73d8f6f1cfe01dc387826f06c24ab43508f890bbe17847b38f8f051a3f04a0688d12ae624f402982dd037d153e12a8f43016a137e79e858308e3060c7a4407780ee0fa20b2c4d5258d035e2528991250d01de0b280770bc60d840c58f3c80ef059438780771d563dbc8498fc3206e11c422580af01621a448789063119623e42a7407782ca1c3c06b84df011e0a5c35e80771e1a3a847db90a72056422c23890a9016200cc82a8fc1119623e49a094f31fde066c02940778d7a1c3c0b280d709be023c14b84b70d8a032c1b085e10342014c20086dd00ee0a0c766904321aa11c42d1c3df05721b6a03bc16501ae137c362819d096e035c0b284df0d7a032c36e828300a60b8403b8e991d2e05e415c86d080ef12dc06b816509be1af406580530dba013c141807700620f6c7f58e8f1d2253cc0bc88fb0b46173203bd0331d4e3aa47fd905d02f2034c1af812d28ee01da36ec3610bc210040298e6b1cd23c2478b817907be0ae431786dba8ee13d468846c58d7a1c3c0b280d709be02c477c8fab1f7e013c018828305b61b140c895731f4a19ec45c46c59f56014c0c983db1f491af6387816501ae137c04782972bd6067436c8fd10d7a1b1236cc1a12d991b1677c8faf1f563f647d2812d08de3bd235ec16501ae065c26fcf3d1ebe3bcc73d803104de3e2426f8fc1119226049fc869b0d7a3d9c16d86168d7b146438783110e8d035e0b280d7023f0684029870f011e0a5c05d80af1f5e3edc7d581e11fa257ac0da82e10d79035e25b870f1e7a3d7c73d8f49012209bc14b8f87023e3d9c16d8f89050a015c3878039016a3d549a38913122e469c8ec893b2682499ca398f4305c63e3c01e80d6823f1464048870f023e0c44a35849518220c241628e610e9905960b28f6f031605943878f6f011e0a5c8788055013240dc95288d711f258e405d90630a9f4d0427dc19d200505960b284fb06aa1b140c1818b0a9d1b5e3d595a90a99153e7c18f5509aa08e227dc09909f6032c387816509f6065c7af8ef31f063d2426e86a3154e3e1c2a78f6689f7059404c870f09f6023c05d829703c21b5c35c91d111b6244436a46d782ca13ec0d080530e1e023c14b809901760784853904320e60b840d886c08dab068402980bb0d8257ac36b44fb9ebe3e0c7a484d50d463e1c28a82d907c23d9a0b2c16506aa13ec0c5818700aa3d7c7c38f891e8619fc0c18f5525e6235c48a85b50d9f063402944fb82ca0d5427d86c583163e1a27dc16500aa062c27d464ba0ba526c86e44fb83063d540dd92f311b62444362416581321c3c3258165243a0a5a0b2c64b0132032c325816500aa064c3678f2b214e4534821901100624ba4069806d1196232445984fb21a91b3e32586ce8da351dc27a8cfe8c97059438786d10a2a0a5c16c808f1ece3d7c7c482db0072192a368c16500aa026436881e10daa429c8218f8720e606c40d0805305c21b0236ac09900aa059436886b923a2236c48886d52bd61b5c02981a101911b5e1709055293642ba36ac05502ca1b4436a81a10132032236ac05502ca1b4435c809903c21b02368c0bb1ebe3e1c7a48f89254a19fc46b89150332014c0f2c1930b6a)))) (q (q (ReplayFast.packedGroup 6 0x3dbc1d982e12d46014a1d9c5111de6266c7a48239018e1444779899b1e9208e403183b31ece549410080cc87670a241d980530332033211cc2892d46014c11c8f6707970b7c1d9423985b208e21d9c039044e4d1c1ef8c1c862b070452e4313800e028a162c70f275a0a3c1628beb09150ade3c289550ad213e48c0426b8a221c3c9d6919d0d520c14b75898f09a221548bc95670ad2264438383b30fad07ee288870f275a0244adb86af254e1c9a08fc511060e45d481c862906c1046e23280651bfa45e43ef95de8117022c0578f8503e2022c0488345013a047ca209371016e146473d8f5f1ede3d2408d8f4304d63e1c7c18f8903f60b840b9426ba5c2177c9b884eb155a3d3c03382e9056e17cca9a41fb836a19fc01c84e10c8209ac0b5800b2366244c48c891b12a224444bf81fa84d7190447d91a711f225ec48589a503f709ac25a411b813a3d2404883451f0e06d497080b71ede39ec2ef81eb2882015c28c926d11f6469c472890b104a3e0c2758aad2302019c174856702361b0a08fcf55016a022a08dc53f0e1e27f432c81e300ae02dc5cf83150626052c3ec85da8117046c23981fb13360f2c045808f017a0d140f0811f20563edc85390930362166436a411f88e607ec4cd808b017a126c08f8fc28937046c23981fb13360f2c045808f068a126c0f092e10bbe068402995d3017a144438781b10afe13ac55696dd05d24a9c0ce86c12bd61ca417084a107621eb4801835f19a115fe0d881a100a6023c1a280bd0d8257ac0ce82e1076243c480190ed02623bd224dc08f068a07840d08053017a3eac81b904305c2126a25fcf891f061f147c7408b88e607ec4cd93710a2212fc16c8f5f068a3e247a48f670cfe022c9b496a3068a014c20083df05be2b0a25fcf5f03f65a8c08d80c908e607ec1e5899b0a2208e40298f491f0e3d9c1f4c2df243108e6af58238879711cc0fd899b02363ebc82a90250796023c05e81a1068a418c029907303c20b840e086c08797046c7aa41fb88e64dc42d48f85017a3f3c852914521de00e433f828503f641040d8858f269644dc2708f1f201e066c02982e108d21664a6b95a5096a452c4bf857f127a47a20fdc11b1f9e429401c847326e2451433f8f85017a43bc14285a906aa062402982e107d2450c0dd84690e1e023c91f85eb0bda3b2cae9803b00ba07eca4d81f50c7a12fc8a5812709d62ab404680670f0a0adc3e98821079622ba1f4c90d121624548d4824700120fa22d4c11b20e11666486890b11f246a4520458f811e163a2c8c4eb2301163e387923f0cee4a2a2a7c03d0ca911ce08d8077213a3f2483581f1011e02f4875847303420d14029911f05c206eca2186c08a075b64a2940d7811e1c3c28a93ad051e179406b44b399de330c19a8ce0893706ec360447380ee44721edc393093509ae98d860e823702ec08d41e58cda17bc2928f58823707c49b881e526963e144cd819301820664029811b1edd07967c2819903e23e149b88053018257ac7af8f891ede3e0c7c7867f09c20a143e287550dde271c48a81e48473493459c8fa283e301dc7bc417d9cc21d120acc70f0a2a3adc147411b9e7a3d7c7a48f891f0e3d0c33f80d30b6a3d2c54d409d8bc60d8203bc70f00ee0c8c3c0809d011e02f4059928726aa1e940be893327fe02fc343811b03420edc0ce95eb0316014c0ac8ef91fa23ebc7d28fd91f5604b42368ef482fb01dc04e83230f0202cc05e808f096e1c3c0be811b0b2202fca24819d052e062c02981591f6e3be47df8fa50a063eaa0acc4b700aa11cc0ac88d711b223e458993bb03e251dc938417d813a01dc059870f02fa3edc11c94491f9d08e603b809d01663f3c0298077013a02f40598ef9009e00e425b819d03163e942c18fab07b63efa0bec09d00ee1c3c0be9449033602fc259417d847209ac04e817d030a12ce04e807726aa023c94387a506461e043878685076e12cc26c803309af41c48a1962d201d12ce03b809d017a3ca20bec053013a01dc9aa808f250e1e9419187810e1e1a141db84b702fa11cc46b88f920e2450c86994f3208109ae04e80bf00ed08e60298055013a01dc9aa808f250e1e9419187810e1e1a141db80bd096e02fc0ce95eb031609ac23988d711b223e45898159277607c426c927083e340447f194f31ff505668128f0b20ba41cc7f583df01a63f1a04ec07706461e0425b870f013a08e479e8091060e146481c8159023657ac1628341250d05660f881588473027425b870f0a9e3e0c26a84b302363e2427895eb1f1e1f1434c82971f0e135c11c8f4903063d522a7c077096e1c3c259811b276e5124af5935500a63e3c10a82971f0e153c7aa846d0ce206ec321890b03f5153e060819303061ad2259d3ff013b1c3c04e94491f0911ce8e886b90d1a41ca04ec09d1f090fa683892f32285027604e809300a601dc1918781096e1c3c2f1829706c23d7c7c38f3d00aa0fa42c88f891ece0b7c0c18f5525e6235c48a81871e8619fcaea43e9813a178c1b08f3d00aa1c3c04982971f0e014c0c18f5525e606ec46c88db12a624441f482fd1f1d0fa603b83230f0211cc2a742fd8c8651a204ecf49013a3e120bec2fd096649348448fa32aa205f4947409d813a1c3c1f482970122177428a829300a63d9c79e83df03263d540d896b123a5) (q (ReplayFast.packedGroup 6 0x174264803f24c200b410d92e08b7b017427585db2302147c934450980ba00fc34780db0212148429d8edf06ea132c011808904ad130e34796250a221c3c1d785090b7a50321d3c51100ba1324049926104ed003e2888397074e130c264837b057a003c5df45cd8446200c9c745bd8ad218ca2dcc56d024903de07b8013802652c22d4c2072b55168e6ee8dbd081e38122ccc11d0059163e2888315295d162698594712359160e6e985891b9515fe43488811b9d152e6898d191a7649fc69e402b88c200aa286d0f922320b747b544c98f82503a261c511288230a2245c3df1bb90fd62068ddc876f5bc418b87488767104c2048db486df14443a082810a3e13421a8cabf0e910c56230845d0e910c4626582d38b7a13e2140c7a724ad09de04983b284730d3418380c481e75034079853b09f2132a0f2c217043257c470c41ddabe247fc72388731bed076e182903910a23a520bcc04101160a940624159a60e13e204ec09d1ac62bf46df840d1bc1035e704961b1cb22b7443d8e0a81170c14045409d88c639746b1408ba07211541a6406d861a5b2439540418472035c0d080d700ee010475e8ebb011608e404e817900da58e40c5858280db01dc0208ebd1d7608e406b809d02f23f24029808f068a447c84e90cd03b6056487582e500da05c481d409d80a601dc0208239011e035c1a2911f01163c8484e803122420a2404e8fc909ca501c83580bf21d60ae417086d083b7014c03b8041213a433416f8fc90472023c06b8345223e02fc9aa818b0d72480c81d81e12ba1027603b8041213a022c79091210512014c06b8239013a0d8436c80b32076088c2d190cc80db010403b8239219a022c7908fc9213a0124018806d030a402206bc077223a010611c808f0e1e4b84020834501ae4b2c2e640d7847201040d0808b0472010402380d72c71073e1ef8fbf1ff649cc86a40d780a6022c11c8041008e18bc15c870f1f42023c97086d90446035c849908b205609f430740d78472010436c80530116011c31782b92bd6035c0acc27d02b1035e0cb82c3094233f2023c3230f0216e2020c239011e4b84288808b0e1e010435496eb1296011c0cd946b250e1734b3683510d122e8c06b85e524ca152c4de8ec10dfa2792023c2390082011c04792e1039e122c0318276839f144438786a91296023c97085e90bd607941ce839b272e35aa023c0530472023c970851100821c3c9d6919d05c60c8c996928715b61e0406b86890d0a4abc85290411f9e450c86982df02e101060458f29214a08e4023804101160bcc0ed81cf00c608e4020946b0116011c31782b9011e4b8438782d306220a04a928233212a163c1fa89430a1a109431486190d2a1e7c33a41cf8472011c0e7804083b701040c48238839f066c05890d321de0b6c0e74041808242920acc2df2185010611c80471d8e01041db808b011e4b8438781db0196080410c81dd094a18d40ac42c599fe345c2098d0a83bb023c97086771785076e0ed80470082014c045862f0589076e11c80470afe0106031808b03ba01040ed84d313924f020eec239016208e402396cd06de014a0edc239008e3b1ca20808b0c5e0ae404792e10a2202c402084a503ba0c542f2849b0586128435986af1a2e1e1427c84c303b5010611c96cd00810ede1db8239008e05fc2cc42c5899200c42728fd321ae43cc1629012899300c47e793ab119624548a290d30c425b921dbc23900a6011cb6680b1030a0dbe86982df21de073e11391452366246c838900f11a204b485b4047a14a08e4191878101664a1c9aa87a5011e4b84288870f039e16a41db83af1f9e011c35787470e860b8c31284c909a64514b5491cc839f08e41918781011e14449aa82a1250e4b841b7866304720c8c3c0836f01664a1c9aa87a50a221c3c9d6808f25c217ac957817f0d5e1d1c3a1883f25223f3c02482e3030a0c8c3c0808f2286027c46d89a90c2a134c0e785530c260d1c0dd8d2720e9185601884d6847f0b7411f460f87be33ea2dcc08f25c214441a2870f26aa4eb4af592a70d5e5882118c80307f907960f2823104ed079604792e100c616e4245404180c608e404792e10a221c3c02081850cee1a0c0f243b78e1e023c28a828f26aa20b41db86af2a8238422e6c5110e1e1aa4b1045a9811e4b84288946b0e1e4a1c9aa9621105a1aa4357869486df1c3c0478515051e12942d441db8a86076c1d587d906de05442ea960507ad09de04792e10a221c3c13b919c8463023c97085eb0bda144438786a9275a58844c88bc30e46208411892ae8b73023c97085eb0bda51044c8928a8b534eb40acc15908e509de354848b04ee0074104825e8b33022c065457f811657a20f2c51103c9126e03191772bc5122e28886a92dd613443fe96ba88e71c947f3944a862b08e404792e10a22022c387884f2dd61abc1d788210e461e7c45286530c2a5a82162c04900d908c628886af0cf208c412f423984723d7a137c511060e047c8ba903904d711849a9423980ee3de4045870f0a2208e435496eb129639ec779826f1e7a3e144cd82c51e92025400c802312923d9c60484d109a628745538f6f2d4609ac0298f8707be0c52137c2391f0a1aa4288809100c609bc5bf83452c310ece95792e083f70c8c3c081fa8473022c7c285111de63e244cd8f490472) (ReplayFast.packedGroup 6 0x266c04581cb02aa13e4af591df2c4a1444387832312664d543c0858910364a9c9a9940d003246042b6959927822eac5a48baf16de2a5c51a86e320a5072e288870f27590556020800f014e59e405380410d1e58949148361032e031a053c0410d1e5894288870f06464d543c0881b254e48a4a068ac700424b02045c199001f003c0458155014e072c020805d011202148c081ed0a4a4b841b0808f25f507b6020803f28be144402e84c92c4a0bcc10941cb8082022c0078259086a084a0d2c66b23d609620aac0a702a702ec7c2411f98da562c6c640df80ba13ac925408b8a22029c02e84c9008200fc007946b023e022c9a591df0cd2054c15280410a220174264870f01be0dbc188924f247d054e387956b062248fc011808f04ae10bc1c6414789ae452a088c6b92b023eba045c00f03da022a087c51100ba132427580671819022e020800f023e029c04582a504a20934087811124a2086a088c81d07e210da087c041054a0934288870f26aa20749ad83510435037eae9830b0191022e020800f28d6047c3329625014e1a3c01f83a70a2201742648405046e1c3cab5814723be2d5406f808b26aa2074a0683150b1e252c0a988f125c2086c0878521049e132c04389e5091a04420a9c51100ba132401f956b281a477cb12868f074e43e419884b31f5a054c5bd833515ad054e01f9625046e4b8410d810f0a42093c6978337070d037e02096250d1e00fc1d381532ad6144402e84c90e1e4d5440e935b281a5bc43a483ab0ada037c2658bfb02aa072c1db8abf06c20c3429091d70349072e06f805d016e078404385b882ab1c3c05e80af076d054e02e803f0a220e44a1c836b00460f5c15492e1103a17bc292906c828f010401f956b0a22017426484eb1e9e019c8c0808d0abe04740a5940d0116207442b83f1244259a421b411f8082029c347800f28d6144403b81530fc6055408f847d028e59cc288805d09921c3c10e8311298e48fc0e5802123c1051e23e934b018251ac288805d099200fc387956b0622064491f8549240e083401093171c5618da08fd34b0082030405d803f0a220174264807708061224b39829b0a22017426480b50e1e0c4491f82bb00424d5440e940d0ad2047c0a38623076d1226a35870f2ad60c4491f802100463d1c2a49317281a207442a8b251f31100e020803f0a22017426480bb071a0934a35870f0e4e207410d88f122950e36a35870f2ad60c4491f88f11f31055610b821902a90aa612b8bbf086e008c201880325c10556020800f28d6029c0aa8b550d1e14440a987e301821c3c393881d0552093410d8bfd15ae2dec478833521f10aa6007804128d6029c0aa8b55018202ec8a58f6f071a0cc20aac68f0a22054c3f18155032216f20a9c03f0552054c93e91de82a70aa41b5848902a60f5a246d0ed0eaa44ea1c6c75522890cc66fb8d95066234e21c3cdf91b7634646fb86e31409029e38780a70e490bce416969e823f0c5442c863a814f003c08f80a7070e0104298836f05e50e1e020811f014e39ec063836fa8820e1a188c5e50981047e053800f00825894288870f06461e049d6836f023e0e34943940d0d1e15a42f283af00420064188852a86df144438793ad011e4b8425284c7250d047e00780a70a221c3c9d683230f020104b12838d250e4d5408f940d0d1e130c2b485e5075e0c543188021003214ac1b780c5091a072cacc834c84ef00cc01b8eee814f029c00781ed88664d52053c0a7001e51ac0f640d98e1e48fc1b0921c814f003ca35914b0e1e1c9406c8041001e51ac288870f26aa207400a861f275a09dca0692e10a521494290826f00c6163c9ec8291061a4d6c3a482371f0a065405384c509af450c3219070898b13e42bd81dd1a7e173c08890ef066633048a14473866e35e2137c26f019509de32f924911e109be0ca80c681b3003ca3580d903db086433240d9801e51ac8a5804106461e04288870f275a4a1c007838d281a3e1404792e10a4214949aa80bf03365894347827728d609bc0f6847309ae148429285290e1e1444b1081e103ba4d4c1d0808b15a60a4406c89e5098a3eb467341ed95be1f841ea85d309a607b226bcf29228600cc32184d71f5d07b6794904120e23f3c99a900e822339046fb8e3d1b9633bc655811103da2782239c4d30ba24f021b6c66b156209620edc0d71f1d05666fe8ceb0755003e7c28041001e02ecae9808f25c2144438781590c12069c2f6847282b30104ae9808f250e4d54288805d09924b84150821b281a093c2848525010e460206cc5250a421752007c0410e1e3e1404792e101b205fc2e68fed017e14440c792871d8e1a3c00787270542503429085252c4a0ebc10882010432056494880532286188466041598baa279489b40f3876637aa06cc041250e1a3c7c2962503b614c4065944104ee069c0209441070e018c04792e100865894288870f0e4e163c150940d01b203cc29289f927d20c349ec815927d5076e02092870d1e3e1404796250a221c3c19193550f024eb415082770f0a3f9c0d380db0c1e0db418681db1bf9183e020808f00861a3c288935505420c8c3c096250e1e4eb43c280db13f24b8429085250212183c14884cb01160562307c5110e1e4eb4021801d00ca095cacc834710a240e22edcd771ace101c6b8421b8a22))) (q (ReplayFast.packedGroup 6 0x10403b800f1d764d5400a870f0d0e1a3c00c83af0046095c3358515118221540bc8047106e19444788f80808f20c47be401980ee003c9aa8041002a01fc0a58069008e230c126812b010e03ec064808f00fa02240428291022e00642ff8c8f0bb2446a07dc24d1186005426991252a7a085403e8085052200642ec85ff0cc903ce59c84570e89036e07d80db03b9011e007807726aa052c03f8041002a1a3c3878047010e03cc0a380c904aa43ac892812300a6433423582dd1af5051e41b8665028e1fcc0ee912481e720c43328147224a43ac0918330810f003c03b806901763de2034c00f26aa052c03f80410e1e021cb638a37049a04ac9a98745157e09b415e831700d20e5c80f82910ff20384137927a810f003c0a5807f01961c3c020800f00ee4d5400a807f008e052c04380f282971c3c28c836103e62302079c4f528ee03cc59c87f326a6118480f8fe7073e060c0149131219e3f2c8858cd9207903ce27a9477018e08640cb80fb225e079406dd5f110f237aa043c70f0082003c03b9355002a011c27a8831032a44ac014839f26a6250446040478cd62b7c5148bbf07260e449a9804680ff01dc0078ebb26aa010400a870f1266036c06080bd016e0a941a6830506024d4c46084fd0a0203cc278807f010e05844da814b02aa206c75e85ff0d0e2b1ca0685d50ac2149c0f3830d0212387a0aac665028e05520a5c4f1002a1a3c75d87bb15be052cb6c881b26f1058603b800f1d764d5402080db054a0d3418283010e1e4d4c46084fd01e601fc27885010182005434796a3103a19940a38ebd029605560ee912e829719ac58185b700260552079c2a5016e02f406080151d7605c47c4874b0052052c3358f1925f5036e03b800f26aa51dc27a816101e6230c09581170bfe01dc0078ebb26aa0104a3b84f502c203cc461812b022e206cadb8299049a0054387819107420e8c1a0830500d2503428087450522036c5698461003203847108c8f1f5a44a46738cdf111a33a208bc665028e37a470b8e191c361b24444913281e70584020800f09ea51dc499807726aa08e41a683050602398408b89b5224200a433580f2822f01dc00780b32d460624332814703c25bbc08b8ce682c34d540c081610bfe19820b0c181008207a414c800f02560a8c03b8ebb26aa230c05f80b909ea1c3c0c883a107460d0418280690aee14043a282910fe6503406d8161191e3dea0c8c00f02564d4c0f641818302003c0f4812b00824d5434781910cb619740f64191830201dc0078ebb26aa07a4461804109ea1a1c0f887bd0fe63f9c5638ab88303003c0f4812b00ee4d5446180bf28ee3dfc27a96a3030219845aa8e1b1c2e1b2470c4181843201040f48299001e4d5446180b909ea1c3c0f8935303220e841a081811c4201a4280829083e3003c09581ed868e1d120f4c077001e010405f94771efe13d44999355069a0c141808e61005219ac0f489b501e7014c2ed82c501e61b346f1840d1b8507a603b800f2d4644720e5c1cd221105f601f8f23244505e6387808f075d05c68ef80291efd0556a95932682870e7c22a845102f9048e3aa912081b311ac2d1408b801e07c2023c8c10e8a146418b40198a4e048c2bc40118cd65a5404e400f80824ffc03b80112ce6003c00c8345002201049aa8511103620ac01085dd00ba1324b1287850c024c5a00cc041002200fc007899b0032011c1ac839d07320e6c6a7830b24c23b3474b8e8906ae2fec0f4831714a9011e0238019001e022caf58511002201742648041001e589438784a12ae6068426f408b842e011e00c808b0122023c02380c8812f064cb6440478a22004402e84c9001e4d5441580412c4a206c023808b104e006401f80d9001e010400c88272492014c4cd85ff011e025447890f90a1a025a06cc65b24422b1cac640a78c06264ca2c4097811e02540488f6b1e823d347ce8171011e02540488f6b05ca3d02045c511002201742648041001e589438792a7247e17842ef940d0e51011e00c8511002201742648041001e5894387957303421a3c91483610b410066288801100ba1324020803f001e266cb12870f017a5a8c05b82a52b7203049439355008e05e405395eb069a0784347881b254e4d4c33395150f0a008401185510032559c96681430b71006601f802304ae0f1c1b28f5a8023003c00883450122023c0638511001e00441a2801909920084020962506464a1c9aa87810d1e206c15b40478a221c3cb519287275a55bcaf5868f093e0a8c0aa401180220104023808b012e0332045c0470022003c02096250a221c3c0e5808b24a24a9a045c00f008e004438787290082072cb12868f24524b841b0924e808f0044007804703f60312008d2870396003caf5801101160104347962501b247c40aa849d2a0e0e642299175245248749704155ac4a0e3c1e192291f524b8206cc0110082003c288870f064612042499355014e1e046fe881b26a613e4a0696f1230215b41d5401181160104347800f1336589428880d907420e8c1cc922925c20a4c00c801109f246042b9877b08020104af5868f07221f8c9aa85ff09f223c49e0858d16922b2c2048b6e8023003c1d180412c4a1a3c1cc922925c2008c0088391014e064cb6392cc81b30104347800f2c4a072c0aa80d92cf248a20aac041001e) (q (ReplayFast.packedGroup 6 0x6a41af8d6d1b82375c16f83cf20ba127c38a8451089e0b520f4c04326b20a9caf0809707925b220acc865001e41e40599685108207a47d7815920ba1c542ff872682b302f47858049001e41e4177815903e3062c81241e9833a003c83c874f20ea07a4059868b2afe07c20f4cfeb00a607a482a41f19f5e3664029800f20f2417417782df1b5e4154ac39359054e5784a9f837a83d306a44d641e783423d520e7ccf50a06381a0bec4a1076237da07fc0ff02fa02c47c3417d81fe219400781cf1082079c3a9817d03f60664029846b03da07c428281e902fa07ec0cc81f283f7060c0be41f382fa219407f81cf1082079c3a9805308d6003c0f681f10a0a381c029819703263d7c7a1835f07d637520f8c0b11ecd07a6430929729fa216c610839103d107b619182e703da51e470391ef06460b0417383831b6107a63b5923301b1079e07f80b901623dba0e7c00f01fe02c47c6417d81fe04160588f8481ff03fc7c38197228503fe082817d03ce07a40cb87531082219407f82e325de06540e740ff90ca003c0ca805308d607b4a3c80ff1c0d07b66d894fd1b4d07a60be8105032e43ba0f3c17d032e0796007914882fb3cf40ee81e51f0a079c3a9884105d605f47b3959300a611ac170943b03830704238417d82fa50da0f3c8651ebe39ec00841e5820a3dba0eec00f1f19073e38a8bc30e4e42543fc8fe6820b02fc06081048303014c7af8f4306be3e1c0078f8d108221947c481810cfe1d3c72992d11ba904167c281930209072e0c38f48820b2194191878100223e140078199020a3cf477980491f0e3e344208e7f1ebe014c7a1835f0396073c38a8bc32d0a126439386890a360dfc6e292850c7e14cc6e785fb1b91073e7a180531ece10c423841cb801e06640298f5f1e860d7c7c38f8d1082219426984e309b23e0c7bc81cf039637541bf944f282a1a2438641cf801e5a120e5c65b09a6014c7af8f4306be003c7c688411cfe0c8c3c081a91b9e15fc443888d1bb2375c6e0881b0fbe12046fe81cb095e37420e5c6f11322157c26741a986ee513c1e195f0820b3bcc7c3800f1f1a21047af805310ca3e240c0867f0e9e0a247298d4d020a064c6ea81a586be3d0a0c8c35f1ba906068e5885b184258320bec9310e7105e694b9479212905660e0939d287a028a0aad26b287a4e7208fcd1b1b22353208bc17902aa43ca00ac5c7023d004600a8bb7002a0654008817f0a0a480c05f800f032e22fc0c782170176086461080190f761e748df868b15c643bc31c894500a6393c23581cf1af61d5482240159f1e3e140c982170029037e16e8f66802b003c0088c211f0a00542ff8019abe2077400c888b10f2396a00cc1dd2be2381c4388e02802b0044418811728a2005415688c2802b045c00c801101be1a2c00a40df8f7620ac01f800f15be1f841c9821501be1a4c28d808524520dd41b641558ea6455a00ac2ad002a13bc0be41178032031a04bc68b035101be27484c902b10066008800f003257847c2806f03262f4a037c68b178620c415395e1069a561c04b40199f1e00447c288310032060c2824019842e00447c2882b1062206c00780c1022e01bc94787250e22055414c82a323063e2436584f909ea006404b937482ab05547c4406f801e045c060883118420694029806f069a04142ff85f12be20602037c00f022e3084ac381cb032201ba0e5d5f10cb601be27c806f1f110696418818324050646418800f1842196c2f88053012e06062c183b307e905561a693871999045e461958f15bd006635b801389924e242684011a6b200640cb82171f1e0044007968501ad004600c8155001e1eec009851b2c9e1cac393868f022e0042009c0191fca1caca2587270d0e1a3c28587130025045e0c194fa80df0d1c03740138f7619ac08b8ab105d2004c56392c08033085c00c40db9c5a38c44338e2e803300640aa800f1f0a010c10c80bb2d0a1c9c15f817f28ee1cac38a871308021a3c27a801101b6014c04e8de5020a34948ac41798e9e1d5487b4171a5b6413200cc15503d6003c7c28219017e5a14393821702fe063c100872b0e2a53ec347831b0022035c02990f9013a04141bd839725aa00645aa855f21ba0b744a28cc107be414200cc54b0662006423940118022014a0b0c231235a024c1474155833206547c241238aba048a0a5d4412a5905263a8947e828f0acc11d406f8d7e01ba0a1c30b04e904ae9cb821e80fb1e0c03e406989d201a2023c77b008d048e28b81ca822f477c0d240fb8f7a0a0204ac5e10b7d022e287898e810f1c7c1c440858d0e166a03fc72d1ca901f63ba895480ef13a40a44069a7423a32023c773170d01069cb837880531d4ca8240238f6626aa010c3bd0639003e02093ff001d005696c8b0b05560962007c077001e4d5400a88272239005603b800f26aa00542fa808b0866085c53780bd250e0d2c27a8143093e44841c98028802b005494340199a0e0c9468c401580ee003c75d935500821c3c343868f003214541d781790122025400a88c302561d1c136825f054a51dc27a8baf1efe2e9c5d540158e1e01dc0078ebb00821a1c3478019075e02440bc80470192010403b800f1d764d5400a870f0d0e1a3c00c83af0046095c28a88c110aa4eb4a06802102f20d341808435106e25542788170808f) (ReplayFast.packedGroup 6 0x23e449482bdab9e05a2008d359104e0042157c8271ec90aae40d82ae84df17741378a032b5a150415541ed8a2e018c2b18b5903da45d215bc5dd0896145c32684190dda2e2c96a42aba5863052154c28907950906287808f09562f0c12083628547158c31d4077832e0a52034c07700d10a560c5829485370b7c941429990864a8c1764295811e143c2b185dd0946280c1378069051e2bbc23096fd03be0e9433942919932103c642428186be31920acc65902b109d641f826f8c9a5092136c63d03f9097e1d294c881cf193c8f980e683f71f040fd42538a1e0a52107c80104a505861fe880102c1046e107892a81e72e8c28880f309d25b72079c6a90a22119408d93a900360c14079894b0e8a141c6f9425390060a3a07bd3970e2a165c1f982d7004e08bc119831f1eda0e8c1c8845d2a8e20b49298728812f1f6c04b40178456407c01f83f9002e0384a638b7680b7023c01f920f045615640b892db034e03dc02d425197f60fdc08e4245855a4aea0a9c4b1048903fe0078f8a81e3097c12993dd01e203fc28780b5001e09443a9815303320b64029831b25de11ac10b8da684a309449ee425384a6097e05d8f6e84ab14b460a4253817602d479e80f127ba054c0cc805308d602ec12981dd0ea63de402a91c311ba236449e895325563d9c5e18f9f0fed094e07893dd02a6066402980bb04a21d4c1758253126e46a48e18f7884a75b0c7af42518176077210ac253226d0816403935881e302ec07841bf8996506c2cc40f19ede08547c78f8b1f0a209c0c18f490bba064c7a192df0a5a0664029800f1f1a02d479e82eb006e08147c180f11ef2143c16c923706363d9c8d681ad85ba0f7c6aa40f181a6014c0078f8d09aa03c47af81bf1eca06b47b34205a5be14b40078f8d1cf64d2c23382051ef24edc33d8f8912ee507a127c50f05b109363a89154842b02ec10a40f1806e0d7c39580f10cf6239c4be84b4842b04447b7800f1f0e3e347c28193030602d47a18f4917ee3cf2041c2150105044608890f4847700cc596423980ba16420fdc7bf099d043ea63810e8223238c8a3914f1faa08c47c58239208e04440fd8e3901a6524a088cf8b03423e2c855803911c608e48238fd520ee014c25c8c9d1226067408890152682034c1af88fd1c72236c19693c325e508e60c58f8a8463371c8a3421f8c8252e210ec2ad2d7907ee0fd82eb22b5086e11594e1178e06242a7955284331444a714215915e1154452421387260c7a106c05d0a46147c580802c840304b477a41fb85c60b945cb90d883e742941af900e8223062c08881e1198907b639e84d083d3235491a41e78a320aea0f2c131290a3c9a0e7c3bf0f9d06a61e995c081b31efc3dd8704804b219400780ff004a03640c0915120e643c43a9846f22860684250818b00a6003c8a881a90a0a35ec17090a68353410c02990d505ce0f7c6ee8fdb1b4d036601280ff01b206040ce907320220684029846d031641cc05e8f2b025a410c0e781f520e606c40d441cf921646a499981a981663f420c0c0251f0d05f638a8c05178505664189449289610f206cd143004b03fc432802501b205640be81a10942062c43283b100a6190c432800f2d0a06740c088411c0e1d4c81b841d2005060632190f72092405c4b4934082fb056406c802501fe21940ee88410302063425083b110ca003cb42817c830303fc01281cf01b105f670387531edd056606c80250c8603fc432800f02b2014c2368181017a06a442080b30316014c007811103c207940be41a99e6206440598fd68303036407f80250352073c2f180b70122003c0ac80531f1a210423683230f02190c43296851cfe05047798513051e061c3898f43025a079c33392d32b0a5034190818083cf37ec4638cae839f056400780531f1a2104236864310ca5a140e78f49036a18440f289a527be23e46bf93930bfe104470641cf801e5a146fd93df19e606d47a441a9801e009406c80ff02b2014c7c6884108da21940d4874f001e5a140e781bb1e7906a60d481e710ca003c0ac80531f1a21042368f3d1f1206ec062800f2d0a014c7b881871ebe3d0c1af81e92db256bca298dc083d333941f58cd483cf003c0ac80531f1a2104432811103c20796b428cc90bfe1c9c67b871529f6104466e417d822207840be94fd19c106a6007815900a63e34420846d0c862194b428dfb03523cf20bec11103c233ca0acc1a10c860774420819f031a3d0c20e8f4881b3009432180ff10ca003c33280d903ca05f40ac914883cb009406c805308da03fc43286650c86003c7c29685229221046fd80b31f9e06a60dd850319e506460dd8b6725fe0bf206cc0ff10ca19940128643001e03640f288412d0a39240acc75321dd036607f8865004a003c7c2968503ca02cc42088650cca190c06c8cf30312078206cc1890221009607f8865001e41e44209071004a418c3a981e700a612841618e0703da218494b91cb184241741c880d9203e5852012c0ff20e2003c83c884110ca05640f380531eaa02f4785819d2d0a02cc7f58faf009206a482e871517861c9c3d280250d1641541bf8190804b1c54393881b17861e94012930105f2062c81841a9801e507483c4159a0e2003c83c884110ca1d3c83a81e700a63d540ce96851fd6056431e863f111a221c83781e920aa))))) (q (q (q (ReplayFast.packedGroup 6 0x62c0188049058a139c8e68311119606c44bc89a11fc50d8627c81eb02ba3cb478081310a664f0433f8c8d0dae324a1acc19d21460a960c582a484173c2478081b1026200d41af80d304ae0b44ae0840904150d5e0f58fd31df23f3427c828909ce04dc69191fd19250d4627293348627138c99a4311a90a139c590430583160674166d0152c5e411a162cf2d202641149e09334854b3fbcb17902a85033c5c8198137006258c212bc131050107ee8688229207d06b602496a920b1005e00b8f8483030b7c539411b826214cc08d40178112005c215411d8a5a12d200bc08903d60314044811d002e3dc47c5417383622094a9180a0823b022400b8f831e7a3d7c08e8f8b035a06040fd8f6702e64a0a0fdc2af049e06de0128f8e83033cf40d68f7900aa13540c08f67044e4cf40b9c2df02e506b60d881ca83033de473d8f3d1cfe1cb424c82af1eca2f0c27e851b1f1e206c32289910a7a4af42a9862b0c3618b49cc818713123d2446f81b1274a33cc3998cee823b3d7c73d8f831cfe3d0c09880351f1614cc08e8f670236014c418944928263f94a25850b0cf60c840d684d51ef2270c2a9851f0ad206343018f871e9218f4480411b86be046c138411d8a6600d409882af2b263e3c029818106be093c0018f7909aa0c1200bc1eb2482032408e8f3d036e3e2c00b8f4304ae3d9c177819f1ece061c0298f4903620f7c16280a0802f0a947c18e7b1cfe58bc7a480171ece0bbc36780371f0614cc0988f8909c207a425a867b0a6a09647c784bf06b6191400188eb0b4d005e5fd822b2846005a0f8c31302d107a6299897f12fa24bc47392630006002c163840d059906de7c48f8309c23cf47bc941f00aa262446f8f8b01ea027c7b08f66823b3e2c7af80391f1219fc7c184e11e7a0474029819f035b3e0c7a18533096a25f44738133904a06347a4411d9f1204cc7b3811d04e23d0c49688fd030e53a47a441339f123e0c270867f02663de4157824f1f1e12fc7c3874f0c8a11b40dd8841111e3d7450941339f12507c4c18987125222ec1388f67055e3e3c25f874f0dd103d6a0f8a452685022604480f5226e3f3c83880bf21de03c47948133031e403a099c4e303d103d67c28089835a07ec7aa8089026603d4065413f8506415207ac19d1f5e04cc83182eb1fd607c41a8805d007604cc1ab8faf20c60bac74d8e9d011e1cb42878337138650642b481b7055a03d40d0905d0636014c16e907709560c8409f8d5e836f41dc16c964d062206da1a8c19d02663ebc83182eb1fd60d440f8d0731c7607c21a8cfeb20de14cc09983571f5e418c1758e9b0e5a143c4e194190ad21a9c1a8905501ea068482e831b00a60b746ac43519f5e418c1758e9b1d3a023c396907705b20ba418d8dab0f5e06841a88da086af13b406541339f5e41bc05e8f0b09c602f4785906f06ae41cc1ac803302662c840c586b886af143c1ab8359833a3faa1abc0491d3a0c8c3c09235119246a483b809f09320bbc82e408981123d521a0c0370a66034c90584b481133ebc837906b01120d5c83182eb019641dc0d084d52386235c46c892912f2254c9cf869b033a135401d8feb068200dc29982ad096a415433d83e1178641721abc05520de02f478584dd033a3fac0ae8133192a0ed491a40899f5e41ac83784d327de418c17580cb007641dc0d080892386235c46c892912f2254c9cf869b033a0d060298feb006e14cc25a867b17861c1c82e945107c20b7416394b720a907ee0cb83411f0607ec2718ef283df07bc7b3435186be014a1a0c19706810cfe3a9833e86971d4c91d434183263cf40fd8ef300923e0c7a18133005e01cc46491a9013e0bbc7b38133005e01cc46589790a6612d4abc8f8a860b23a4473892f12fa09c425a95791ecd07a602481e924b506b60d691371f0a45147e79071060a3ca427380bf069643ba182c1ad03f641c20d6c3411eaa067483a906f1f5e3fac1a89063035a0c1478541ada0ea3ebc831943f20d60bac047872d06ae41540d080530316409471d907304a60cdc18d905d29f606b21abc75105d600d414281a100a60b841af95d9067a0024ac1893886a33fac83a906f017a3c2c02484e7026600bc91a88cb031601ec84690248683064c1a0434b851a00ccb534341832e3d0c79e8f831f120d041a580c11de601242738133005e48d459088c92352027c1778f671f16093c0e0c1c11f0d0d2e7b780f11de60c1614684e706090d067c48f831e7a3d0c7bc943f00aa136c7b792011312234c91a80c11de50cde28785dd051d0cc67e28d32862f1a2c97342578e2a08aca5f81870411087680f920f00b608ac0b8c42902e2095a109d20f045605c496d82128437120c17c834c83f70304078411d8cfe076207ac03b043a13b402e81fb055a023c1158bfb29c22f1c10d80f52aa60f1c08e83671bfe270ca6084ff07da3fb2168c1f51e7603aa0d4c1310351094e0c5819d0a1e01740d085dd0456094c2be831712ea13449c386b705a20e7c818432d8342062c2be41478456051a192d6af121907661388bdf03b10c760178f1300f10c5e021808f04560c56016819d0623062c08e421384264b32182c02f2d4d010624a804106124a52180d2df056d0bce80f920f0526115c95b42d58fb64a6a114c3df03625abc46b92f70012001c11442c591ae) (q (ReplayFast.packedGroup 6 0x3e2c86c914721ea453c1728e3b2a05088e00b913c82371a5c7944017802e088c8a480170446046c7c64223801e451c7c5811b832e046a0efd4fb04460a3a0d6c08f052d046e00b811b035a41e2045c5dd0a2a2e2c9f8863310b21cec04581de835b046c007907682e7024c2f1828e8237046c0b98229033a06b211dc52d1a9106b608d81ad002e405cb17904880b3016414741ad823606b4114c017229106b60c581738236005c7c6411b801e046a0b8c2dd0451046e8a383051f1503de411883480b709ec1a64017802e0e3201cd01f241e08ac0b88212802f1cb40d6809901ee0c6c00b831106ce0bac01c837906da15ec02d82a502361a2c0d0853500a60b0c2508d5705ba40cc0b98ffa81ef005c1b382eb0072016c00b831106f215ec04c82a5099a046a02dd04102e6403a00bc31106ce0bac01c81ad0e5a026400b805b063615ec2a490d3042a062402982dd1ab5016e188801706f20d9c1758039047606b41b6872d013203dc2bd8549201e08540298f290262016c85282e11ab60c7c6354367871e0d9c04c8039035a400c9778173206d0e3e0d690ef002f02642bd818b002d0d9e04c857b002e00e411d81ad0e5a43bc78d8367065a046a01cc1ad0e5a0264188819b071e00e418d819d21de0bac04c80530c424104097c469070d00e60d6831106f2067487782eb071e066c1b6872d0132032c820805300b606c41b78469214a04bc998803911ae167c2ca89792af212d21c7c18506210de61bc82eb0622451c0ce901502e6540a1bcc1ad21e9028697780a086cf0a94877431fab2a0c7c1d083578722057a153d1c306ae04ba140c1b106f108ee03581ad01320db406541d38c8a452a0d6c1d3071a0c440d6819d030a04dc1409040835b0c441b381ad0086023c0e9838d01321cb411d806d854e1a2caf093592b122ddc79192bb00da2f4cac7423b86da15ec035815d0132094c27c854910fa403a0d6c3670622074c1c6813700d60db404c857b0236429401884e3047606b4590914305de06c486990410e2a06145f3815d0a9208542798c8c871b02642bd808886cf0c440e9806b06da02642bd907727aa451c1b3811a83a70c441c680990af6022405e8f29033a062c7808f09104a034c0d8817311c20b8c17791a71e2e074c0b4438d862202f41c6431181320c421c6c0990af6046c7944389a34a02821b6c0990af607ac04440f7a7f603da17bc605004901f63bd807c808f1df4023422f845e0bda091c5e50245022e1d0808a86b317ac97c41c38a2e070a189c8ad253222ba188c57b002d07ee35c907283e3022400b811b03e207ea166c46905c20ce20fdc3111e4e06c499988d7033a23e4936900c83e3062c0ce81a1201a40fc0d890a303d61cb4029835f017a43b4175846905c20e1c0fd913d047a2f0c9688cba8237022400b811b03e10a1e22883da8503138c1ac420b8062012414192be83e3062c0ce81f10342014c105831305be3c5c2718280841707940f881eb02ba014c1668bc31eca4b44300820b050e0d7c2998c7c8627014c0f281f103d60574189837706fe0e441e1876b0f5240c41b041e5a90a0794780436198e231a42058c66862707ac0ae825704160a1e271836083e33c3481583131fdd046e05e836d03164bbc0f8949104fa11a4143819d02350e1e20281eb036232e4a3d8d5682371014977872d063607ac6ab947b197206c4819811b1fc50a1e8458229205507c684990c30342014c143892d125e23f446e81f1030e046c80141f1a06e57f40d881f086db02f40ce81a100a60e1c0c5846905d60e241b690151fc61c5499892cb0c8a40621b6c46905d604c4299835f02e60db400190470376238482191a9049e470c81d43899fde05cc81543878342014c0f5909321ea400c01c871502620d7c0c592cb206e0b0c16843798376410a152c2a504a63f341bac37504a606847e98fc300a61d447ea818b033a3eac7d294e701a620947df88e1203e469c4a6437584a6010c0f5872d017a3f4c77c8fcd03160674a4284e71f5605747d280d326763f2427c83410a66323433d831d0c023f549b7827f2836096a1b7c46903620db2129c25327820d9e0c5819d06c20d9c7939335207d0d9e1b0962f058a0b8c17782cd241e40ca1b0cf011fc652141acc0332c61094e05e83610342014c05e835905d61d44129913d0316067481f900d036252d4069812f21a2235c253901e84a7068402980bd06b211a43a882eb0e5a0d9c0c5819d06de04c47f194b526623fec320825320210dbe0ce818b00ba0684029846905d602f4021808f0e5a0db40dd81b12086094c287831b206606fc16e8d6918c50db6811812e86cf50fc0c5819d207658bc8044359a1da062c0ce90032c5e40da162cf091fc60124b5495a2854b0a947e98fcd1f6e19fc27081a100a60d640ce8fa4854b0b141528361a2760d840ce901286c343cc175817303164112152c1a100a60a9487690a305d61d441b342a58342014c1b082eb0ea20a941b3c28505c23ff4a168939001224548d942a5833a0a921b2c18b20550d8602990930cfe138427d8359807204c41af8533096a481400142d18362034c1684357836240ea162c0bd033a0b140f5815d1fa63be47e68fb709f23e9433f887d0dae0d5a162c0bd033a0d64162900d1e4e4f0499a8311831640fa162c19d06c2) (ReplayFast.packedGroup 6 0x41c40178185208206c4145402f813201ac065907100ba45241778049013e236458988dd13a2010c047900f00da00bc0969271042a45120b8c043011e017404c81a1032e06740c5805302e201ac065832300da1e04282806b00ba08fc8249033204a411417784e5058908fe02e823f20f2405c1a89156847f08fc0d8933311ae236447c892916260a2c7fd82a521ad0a2e1ef82ef057908fe02e809920ba41d40a884e501ea01dc83541718342014c021818b033a065c02e8099076202f4109817120f2418c82e90251a6608fc497907311ba4d2c949828a82e3026402e83b1017a010c0ce81a104260c6c029818b032e05c4824903720664bbc23482dd1aae1284a3d882719724d6435c90452bda08e20b8c043033a068402e8099017a084c02982f1200605c47fd42f1808606740d0805d013202f410980530316034c17290db21860bc41b784ef0d160ab40938f2301190b960d8809900ba0c6c1ef816911fa236c05090f708d20b941b240a181320282178c05d0132436c86b92ef05e238ec86a426180861a2c13043b18342014c0c5819d032e3c2c7808f0901a606c4282805d1e623c2478b8e4f05de582215fcac70b022b1ca06940a810b02141168687057e1ac4305825a875f4cdc86443ab8efe1db434395c886cb0b741c3415582aa005c04c805d1ebe3a8485590a3214a067403b8fef213a0eac82a83af017a3c3426c933506c90ebe1d590551d4201747af8017214602648528077213a01540d08053033a3fbc85690932382235c46c88f91252062c81580d3021e34cc1ec908b0e2a0b5c112803711690eae7af8197214905567af90ab214a065c85290a700ba42b47af905502aa424cb1a88d711f20eac0ce8fee875741549a0836482ab429c82a805d215a429400b90a31d423d7c05e8f0d088242bc321815506c90e9e741806f0c610e8e14182cc80df179c3fd828e80cb0e541d0806500dd06e634e81b8873b27440a4439b85c60bbc84a8f66873324bc46e925a871f572c9688728871b3bf470987848593249c1644379805e04b4997893e86db02f4797436780ba456c89188f522a90cf6342928e866b415483591b920e90cce8e188d70e4e2584ab14239847240ea194c19b00861c54906901f007210a41a38bc685e302f49a590c32bda433210ec03b017a08720dcc2ef26724d0a028c4d90066012400b88cb11ae260c0398051235606e4549813505e2155a0b5cef326963de204dd25f02d60b8c04d42a38a1e0a8a18fc01700ba44fa18ac7110ce6460caca808c86234324b1a82ef21890c3e321967a860b14e434042a788324b52152c4e52b450a2e153906a84733c249a59042842b01c437286d30e6d074e02e915b24b60bac7978017227a43248d5914f2696448a09ed6430279011e3b5877907f2595c3b5804683673f3c025d66f009504868ad8f452245040683c8f4520d50346839915101a2447a03cd4410a264e4468a830908b2078c1ca8121105e4f64b7e847b0e55013616f8f5e809709ec0828f85015e238c0258f8502ba41c4794813721de152410a84e3054a013411c807910524d640808ca080f3074c3348c9e809b43bc8388f2900a611a412386210471012e7948f8511c643bc838819b00a611a407281372292138c12390d30c42061417384e320e2014c23481371d8a3b248208d33125624b44af8b131222259482c807903ea107c026804b05160a0c0d9879514ed091e765871502564294170828300f2232c4688915127a091c19c82252d55040619a83330652321c62e810118e90a969e084f91919091e01882832512091a076c07b125203b2002c28d054a001487442a585ce1d44146833d21d224ec0048b18852f2c4c47283e685030a0c0188b13122e2bd4b13427b9f9a094612280b31f050916471814d9f0643b40488ec3227e44dc0a680b10256068483790d1031602bc0ce805305ce40fc0ae81e507be0b746318c670156077a0a6d1371f0643b489f90a3048a43440a680af1e4d0536a1b892b122e0b6c1418031029a443c3a9867b0a6a4502122cf83226e428c058906f21da02bc38a8353033a05740f2824505c25242122d0a321da3c9c1419139227e315cb2392cb10c231cc8a0423982ba079410a92f0846b1a2c12242299e2e4ccc81942238bd255c20d6c111201d05467f5927320e50516007913c81e705140a893072ace490a033c4a1076232fa02ec00f228e4f8c007805d202a019c0d691551f16139407941ada02a3e2c00b913d174601aca5180f381e64cd459440f3a0ee065c8a340679f16451c02e9015032e453c00b913d1daa00cc035907716ce58b446b94a309ca23e48aa9341208e019c07990f4811719342b181ad0316022a033c32308bd0176797805d27ea019c8a3414780aa410406981b125ee445c46b822511f24c7416b4111a2864d04820410f81a64f22033cf8b01e243d4891907700aa019c855810f0a2a177415d83e121b1043e0789077202a453c979950111ad019e87a81a100a604440a3818b21b205c4823405d821e3cbc288805d26e2088c275934b155a08e403393f51f1640548aa90f5229e42ac047803b0cfe451c11481a10576014c2f185b50b26411a0fdc28103f508a611a8314821f2b3c797851100ba132425b9673007e088c11c8567021e08a438d830f04a2542a114d0152696))) (q (ReplayFast.packedGroup 6 0x452400b913700a609c48698715003a403c09688430496410413f828917ce45148a18025037628e48a581f50c7a086c16a401d8e2a08bc02980bd1e5241c47658ec7002e44dc02e81852082082400e82332226450c0c8939322960f645e190951eca1e9498082f909d23cdc3ed93070a76157c2eb4023808e23644a98b1311ae25e4494891511f2019c03b9071013e02f4794803100ba45247628ec9046e026471384d91a022a4c093812d026a04a49d582670d3e403c0c2819b2082014c0d882ed21a63d945e182090cf6089425a852d02da4fac1ee83e306b6513c9b69069116e092457780230812338a023c06700ee41c404f80bd1e5200c4024805d22923b2c7628ec91d8e005c89b9333230e47145b39041035e0b8c1779143030a17a4869900f06c6062402392b5025a143c0298225223a4cec006914501aa4a3c33d899100a2136434089790239027e033807720e201748a48017226e43bc04f8f29014258d48e182bc8143019c877809f1e5200ec02e914905d601dc8388017226e235c46e88f91252258449e943721a61c5405080530336062480781ad006a051c14540a19d963b1c11b82e108d20b347fe82850ea64514393914b1e6e201c210835b03e6053c29d85c4813f0174033914905d601dc83882830416496c09688dd201e24f40cd82cd00a501de02e8067229201dc86980bf21de03c4a1b83991e5101de05f805d00ce452411b809921de03c41758f292bd20a0c0ca8053017607cc1708d53233233e2033c0a10342014c0c5819d032e027c02e801700ce01dc0609049207e3f8c81b829b01120f8435c806b0471030603b805d03620b9414d80d3202d01de04c805d0636436c97790c320660b84097406781420684029818b033a065c04f805d01321c5403b901720063f8c17582e108d206c41c3823d2596019a03bc2370342067405d93970e2a0284029818b032e027c02e801701320d7c0629049207e40dc170846901820ccc0fd8077207503160d0805306be00d411b819d01761c54050818b032e027c04c81b10182031c65d80c519a20b0c20b882719a5031e00b90ed272e017404c823d03c24ad403b8225222e43aa062d2cb094103061708469197651ec6b240bba5a2572cb5f40a18342014c0c5819d032e027c02e8017013241e474d8feb20de418c812803506be0bac17080d31c7241cc2ee807720d601548e1843111ae417403d87150b160ccc29693050585027e05f80a1031640940d08053017a3c2c024801720de3a740ce8feb00ba41e41918781046e02640a88077066a0ffc21887250e4e4174342809f041102860ce83230f0202f402e8017014244fc7989017088200c4096915f00ba06840c5805320920d7c23682d0814306741918781017a017411b809903e211040508f01203206840c580531fc606440d890110536177403b8ffb06c640248dc9013067a3d94297809f804e027a044c0c111ae01ec49482710111028604c823703e202f405d81a10316014c05080c184520bbc13891c5125a3c2472788fd021d02860d0818b00ba026405040bb91ae24a403d8099046e07c405e805d0342014c138818b0112062c050c209004e08cc7b2809f833a0c8c3c080bf017a20ac40d85f90bfe18041b1809f0f0a0ea41cb815b28dd027e03e852b0abe146a044cf17108640ca017d1472a06451c0ce901501a600440d08053032e0d7c83b802f1e5e4ccca91893e805f451c0cb9077036200440ce901500a60d7c0b3805d22b6005c89e8237013202f487a82eb08d212e41c39331287608f431e824d197613bc131401182aa00448a38f8b005e41dc0c590470112074c999836d21e902260aa8011228e3e2c044819d202a010c0c5904701a608ac0179077002e44f476a805d0132235c46c807b11f22c4c4a993c5229e0a54891805506f23cbc05e832d06cd02260aa8011005e41dc7c591470342014c02e915b21b20bbc0ce818b202a411c1ef81b10712043a017c1550462004601780171f063e1404c805d1cf639fc0088f8d010e027c0448f64813f1dfc343958481130bcc38a882b10364ec43c28ac725a61a0428d4087845639fc73d883127f6067c04383ab1e923d0c56382bf0332305431e86591eaa3e1cb3d8f8e802300bc7b3805d005e3e3417780171f0639ec7c2809900da11047c780111eaa03147b88f890e9e06e47bc934b075e3e1a008c02f1cf63e1404c80171f0601b42208f8f00ba3e341778e7f01823bcc024809f11ba27440088f8909ca03d43a78f7924761ce413a8f8680231704008406d819203c4063402f80ba005c04c808f008600bc18f91370112094c0d0819d031601b4029900d207e133406982e521a100be02e809902e2452405d8053032a066c194818920e2403c869904101a60bbc01781b11c72046c79480a1228623649a58953223a00dc47a9117228a089413040bb82e2010c02e8099080a05fc05d80bf031e084a05dd20f05c6017404c80bb1e52012404f88d916261c548388505250206148a282a5201d02ee05d821c82ff01740b8914921a605fc08d8f2921de188405d907108d208fc8db892f11ba0c4494982bda2860a2e9a5911c847f01748a48009044a156c13082158ea245120bfc05d22920bbc024809f11ae24a410a80bf02fe43bc6999040842b01748a482ef0092027c46b892911f2) (q (ReplayFast.packedGroup 6 0xc401c835328f900c603380311ecd0266112932b27d5024e01880671ece01ac01780898072564ca3e407fa41e02ac179407780ce00e405b8f6e80df05e46bf403180ce00e405b80311edd01b632294fe809351f401c403180de019c01c80b701e239ec7aa8e7f1f1a51f40368f5f0062012498292df012a141c2f185df1f0e3d24a06948f2ae6014a024c03100ce01bc01c947d016e03c473d8f8f0092009460a86eb27c901260338f8d1f1e1d4c01c80b701e23d54024803105ce51f40378039016e03c40c684a1012200946d385170c9a305420c81d706d22eca018c067007251f47c680b701e23d54037824500ee3e243a88031009201fc0c3818d1e8612842998df080ff00e4033806f016e03c47aa8f8d28fa091403b8f8900623e3c012851700921d4416080911e9201fc0cf80530942077c245407f9e9200e405b824501e23d547a188250262239448793f680631d4417392df1f0e01fc7a4948f036a014c78f803080ff4b7c7c3864109c2061c0c68f4300a600dc098853303d20b7423480ed096a24e44ce933f067501de01c806700da3d7ca3e806f00ee01f6413935880ef00e405b824500ce01b47af8f8d05ce03c47aa806f0582012403e8077030e06347a184a1026214cc6438da32b2a534c1ab831880fb00e405b806701e23d54024947d0d160ab401f8e7f1cf6015c04882dd046a0964029952b06e20dcc1b588312ae648a47a192d50c0607fc09885330a56199c643856b02bd01de0338f49007202dc0788f551f1e1d4c02482e700ee3d0c412960b11d101de0338f491f1e1d4c01c80b701e23d540cf94e700a501b6037803900ce51f47c682e7016e03c47aa82db286e476449b807d048a01dc7c392df00d901de03382db286e24ac48b892d11fa239401c947d016e03c47aa80771f1e209c03f8f49291e4d04018805280ff00e4033947d016e03c47aa8187031a3d0c029872b0cf606a203ec06705b6089c7c694371256245c8d98f89007251f473f8e7b00de0244247847f1f0e3e3c03bc753084501be0338f8480db012419f8f8e80cf02bc01c4055822e003c8aa875521e9014628b80910bba0a3c886863b0c9e1cfc037885c80933dbc2378f8e8073004479e80111f9e01b40088fcf292200447e7819d002201440788faf00723f347e7804900aa3efc7db8fa5026200d41af80d301d623a44b3801100923edc7d2835f00a23f0c17080f11f5e11a421088071eca3f5202ac0111f863edc170846907be06747d28131006a0d7c06994a7083501260088fcf033a00440288fc301e23ebc7e781a100a611a402a80491fae0cb497785cb06363f543458d570a6a1282024c01100910156008805100723f3c7e680f11f5e0dd40248fd6807300447ea80111e7a004401c819d1f9d00e6008803b00ce3efc38a80511f8603c47d7805500a611a40078fa500723edc05d82e1003a12849658fce80cf0044007805105820c6c7e180f11f5e01540298fcf033a3e9401b806700db062c7d540678022003c7eb82e705ba11a469983df291e54cc069892d05923f4447088fd100e193460a81690a5a4c846ae405d80223cf202ac0111f9e068479e4051802202f479e4049801e3f52023c75118c100be0088606804f0e9c147401d86be359200bc38f19f10046008801d1f16005c04c806c802f3e140178f55008e07047c2802f1eaa060c00b8f831f0a00bc7aa81931e860664029835f0092106401a8e7f1cf63d2406984311ece08240138225046622c403e878511c2206c12a858a808f011c7c2802f1eaa01747c681b70332064c0298f43006a01240c08f6703063d2402882250a5d014602e8f8d01a622d446c88fb014605a41ec839a8093005c7c1804900aa05aa023c02f1eaa005c7c18e7f00ba3e3473d8f85055e19f40ac8f67032619ec02981d91e8500be0288f8f004a019c7b38715008e07ac7c280171f0639fc73d8419005e068c2a094ef05563052017cf8500ce3d9c38a80471e9206c40178f7900aa067c7a1803501a6026a033c0471e9206c40178f7900aa01747c68f85046e089c17791c7274a013446b8053033e161c7a14051802e3e0c73d84411f09011e7c2818d005e3de402a805d1f1a014c0f780531f0a178c0178f79002e3e0c73f805d1f1a39ec04c8715055e0a4c1178f8f0a3611b420c830502fa1aec023936f0e3a4aca023ce7b1cfe0c140be8f890c9a10641578f8f01263d9434e874f10360e347008e4506d25a5472b887100fd00be0f58f85002e3e0c73f805d1cf600bc029804700a23e1c0dd806702e601dc7b382af02f23e3c23681871f0e01747c68f8f1082014c11b80991e860d7c04492d12b964dba044cdc10a06335203bc05d05363e32033c05d1f1a1c5414d8f6680a34b4c1538be6808f00bc02980171f0601747c68f85008e093c9a5826f01123d0a023c0171f0639ec7c2802508823e3a017cf85002e3e0c73f8e7b106205647c780231e9200bc018c19f1e8500be02e8f8d002e3e0c7c2830f1f0e4d2c60a823b1de5008e0c68f84803b0044017806700ee41c404f80bd1e52012402388d711b223e45898023223a00740cd900f025a092c14491450062434c28e80d303124102018c19b1d963b1c0c48241035900760338023223a011c46d891111b22c4c46b892911f201ec03b9071013e02f4794804900ba) (ReplayFast.packedGroup 6 0xec0458f1a807700ec03b8f0d1cd6026419188e3011a13fc04f809b1e2e04ac779409f801e3cc479487510ea63cb4799868b253d023603b809903d60c8c471800f1e623ca4234803b1e1a10141798f1705ba023404d87530a6a3cca04dc07701320c8c471800f1e620b9c7948ef3031652d4784408d801e3cc479482f31e2e0b9c191868b1e5a1d446b08d7b050e0e0a03bc03b007200bca3e809f00ce00fc01c830b00de024402b840503d6003c04d807709a601fc34582ad011a1fa412e859d045a351c38488c527b203f203fce7f09a6003c01c809100ae01bc9db8513041a06fcaf1817302ae0c5203bc07700ce00e405b840500fe024a03bc039080a01fc04d806700de14b47a18037001e3e3473f807708d200e41858057016e10147b382e7018213fc28387110e262b1c0a6813101da07a44868939139612d40638f8929fe4fdc0fa863d0c823e3c0d78f8726fe2d047d883190a3e09cc06240c78ea21cdc363833a8183026c033806f0a5a3d0c01b800f1f1a01dc01f80390122015c20280ab1f0e523c7a481730a263de406091b7044a00b429180c51f121d4413c40c5807e1a2c156825d0fd21ebca6a854c8183003c7c682e7125624a44bd89cb096a19ec94f834b1f1d026e0338e7f00de0394007807700ce00e418585bb028602ac7b38f8d1f0e523c04d40bfa8823af204fc0671ebd024e06f8f6e807700ec0498f29022e01260248038812700ec0498039015e027c01c806f28fa14f42a28057012200f41588e7f25aa02fc28985f7051d02fe01c806f28fa14f42a28057012200f41588e7f25aa02ac7c3800f016e05347bc8165039502ae04884468147015c04882b10a265104a0c833705d21a9c7f9409f880a08dc0378d9b007202dc038840503d63d0c7b78f8306be095c23485a91ac9024e797809303163bca049c00f1e623c240458f1b05c211a40498f1708b60d7c780819d1de5024e0458f0900763c9c04c823706a63cac0498f21243e4b1a049cf0901320d4c79581b51e4e1904289829301260ae4317809f0c4e5a8204fc5f3196d024e04c851305261c540488e6b1cd22facaa792a8811702640598ef2807700bc01d854100de3bcc017819d007700bc11b840503d600ec04c808b01263c6c234809f0316572c1bb837f0786366c784839507221dac60a88e32062078c79580bb036a393c66b409f8076024c78d846905c2022c780835f013200bc20281eb03163c2404f800f1e62116c78b83531aca3cac10381b5231232ea04fc8e30131024e045803b01660262045cef3007700e402b809101160ac401d8e7a811700e40578039005e51f4037853f0a72024c0d2808a812739fc96a408b80de10140f581a3007202dc038947d001e08dc6cd8173015202ac0458d531f1a3dbc1738f66811700e40f5947d080a068c03786010bee02dc038852d027a0f64045841b12c6239448b8f431ede03bc33d8722811700e405b84691edd01c61708f6e801b017405e818b017a01c401c8099019e03ac00688fb11ca210ca48400d819e01c4a489341018e48f404983df01aa0f640698039013204b438a824f013e0b5c0278225001901c601c8099019e04b401b80c100e202fc29984e300ba0684021818b00a603ac0698b0f06820c74470867b04fe469c5bb816f07be0352038c0c100720264067812d014601740d0818b00a603ac069808b00e2027c71388cb00f623e449f835b247a0f641ef80d5178e4f6c1a380ca8117033c07580d300a6023c01c8099025a031c0f09341036a23ec8d388e5121624fc7518415080e104c6638c49197a044c901407181160a5201ac4d328ee03149d0914c80070d7c01a82e1050604b400380030486239c00488cf00e1001e09689191236239c46895c1000e092a089c0430456044c711815b07a22efa08ecc6726ce31a208dd2df1f090046008827a809700440254117802206ca087c01105e9042600881c681eb00440e240f180220722075c0111f5503560088fbe819f00447d240c980223eba063c0111fa103160088fd2818300447db40bf80223f3205ec0111f9d028e0088e88813f00447e4409980223be2049c0111fa901be01c80310093003ca3e403180ce3e14049805300ce00e405b80f100ae0244018804901ca068c2f1809f28fa0d4c1498f870a263de404c8f5f06be01bc12281310c8214cc26a85550b4a000a037c0770126014c03380390122015c01880b701e2012407281a328fa02647af82e100ce00e4018947d06a63e1c7c6809300a601dc04f8469016e03c402480e50346178c9828f8f09422104037409f80ce00e405b80f11ea901260338039016e03c47aa80670092026e0e58f42813300fc1158537203d01260338f8d00ce01dc04980530062026c0248039016e03c40b381a3013e015c048803d056211a404c8937121639fc7c38143036a087c7af82fd048a3e3c23f8f8901430a143a88342813f00e41708f5f1cfe050a04cc9511302469c01c80570122024c03380b701e2059c0d1803d056201dc04d80490062014c73f8f87028606d498895b31ebe033c005802d013e09140a78109289e026448c891129720bf431e8f8f2a36175423f84d309d6154c7c484bb1ef102660a780670072015c8d980992a3e3e2204fc0390c82087ca619487121a3de42a989150a26270c8d98f888137)))) (q (q (ReplayFast.packedGroup 6 0x24bc467942f05950016047800d0026000405980b10a62000c20281a7015e00bc018801d025a010c007852d0a6609440028ef5291e0b0c75688270cb2025423f8085057d0016009800d000202c4057801d000610140d380b30a62023c01a803925be43c4002914c8073003400080b10006004c20281a7016614c400782b7004a454a01ac00f0d16119c247915321e21d4ca734031803a12b400784e304a2139409683df006e23dc97a803511d2123c497937321e100be00983df01a6003405880b30662418a00ec03b1e1500060038003001e004c00e802f0052409482a905d006e0bb41af82df086224ac47289170b16000429680311e1500be00e8feb005302c4006401d8026000c003801d00aa00ec84990c3206e0a64801401d811e00340098003000e07ac202802f005200ec035804f064611a413e801d007257d42509061104e31946388041081e18bc08e877b1e6d00e6009800704fa00ec234808f001a000c0f58405005e00a4035804f064601ac0f5800f18d20574a148cfd0c5e0a0c247803e805300ec03581e5025a3fec7f180391fdd007600980070076000c0f5806b009e101401792d106fe1da43b79584800f000c0098405001a02bc0598309002e02ec00381eb005200740098405001a145c16c81a6803b11a401d801d007f3fbc8158201214d0076234803b03d6101414182e1003a3f8c80881b5007e33f465f964720be0ad201fc081040e4624658401d83d610141af801d010233e2014c03b212640dc877900306a6210c878949f11c1005e38a8013080a13dc0064007801a02c40098405017600340598715015e000c8318feb1e164154043835f05c2069c00b91b525960b0c6b24003801a02c40c59071030a004c01d8055031643bc234900f025a00a40c5900f002600ec02a90ef08d23b2c006812b00fe015c85281f3000e000c1708152805301540c590ef001e452400680b10066004c8698621007e0b9c021802900e5021e09f906280ff01540c5800d0162004c838900f21de04b41234073867224e449d892916264894163402984fe003c8a4811721de434c14691450d16025c12d914b044a00a201fc03f00af429414190ee807f00cc838900f214a434c0f9803e80ab02cc006404f9d2e3a847478e691d360a6475340138026014c40e87130e4d011e28b84aa80275244009870f0e2a141c27f800d00a602c40cd80af22923ca4019804700aa3e5c02b9071201e447486990ef025a013c26c8aff00e64514465868b125250dc8524057a23a43bc00680b1015e3ca426c804f0336403c838812d0066023c03988c9119e4b9c4c08911229612f4237855304da009a02ac00d015e3ca4058819b031201fa023c70f001a02c40cd80af022e1c4402a8057008e02cc00680b103363b1ca2080af1e5202249ec855f1322021a044c4e9010d011e0318f292292045c27f93490936444c8ca9183074a0e4caaf815b20e2403c8779145025a0a3402340578e420034031870f022e1c4428384ff011e452c01285632742444c0f6802707260e7c6be85c90166481c06b4055801a510403180af0e1e045c388850709fe023c02b93490936158c9d0911303da1ddc8c18393073e02cc973914b004e35f490380550e560b4c2e4811f105a4d3495d862e80af015c3954087a0e2403c8779145025a42dc465818911f2044203ac0b321dd015e414805680270034007811700a6004c03a944116b213a49ec855f0e4a2644393802510523b6a03ac013001a02bc794819b0162023c0c4872500ea01fe838900f223a044409688fb1626389a03ac4430bca3b1c7658990802700340578f290162066c0098189001e045c006808f00ea144c9ec93a12c260a3a03ac00f229200cc00680b300ea403c8a2933b223901d683a90632a5e41aa009c1890025015e012914a8027003405784f52882018c0478959051e066c058800f022e004c2f2849b0ac61ddc3929269232a4a5433780ad07261e1430c955d0f3e1752009c0630bde556c3b7878300264e1c35b825f015900fe003803e801b02f40cb819d001a0322024c04f006611a446680748083315c0408c68807f0b7ca264039801e008c1768299055224b4747901311fa123ca799010805f07ac0d3402380ee00e4057802f0076008c029402f807e01240208077007202dc037803b00a600bc2a080571f1a3dbc7af8f491e863e1c04493411ece23fc497943680af00bc03b8039008251f403780910a2e193405585dd09561c445c58e7b158d00fe03b8039016e3dbc73f80491f1a00fc185804100de14b4048803b00a607aca3e8f85010e067c29c853f2b920eac7b38f430cf61a2c3fb82e9006e01fc28984b51ef20e744bf404180ee00e40578077007202dc0248245022e022c01d80531e863dbc7c6813128fa01047bc808d139a243c49589a7031a3d24a618f8706a63d9c0a4943727ee3e247af83171f1d010604c8077007251f473f80b70092091408b808b00de00ec029851328324f64020883d1ece1ebc0c680770072144ca3e8f8d016e3dbc7a1809100ae3d2441288e9125e50dc7af803f217606fa04cc077007251f405b8049048a022c7a18131022e00ec02984d3031a3d241a0867b2825023601d805311ca04ca045c0770076014c01c947d001e067c08b4049809201de794803b00a60684779403b80ee) (q (ReplayFast.packedGroup 6 0xde10b85170062007c08b85dd246e02e40e680b10042014c049865717664c2c01c8011005a00dc01dc1931b3500de05c8031003e045c96f88e2805b027410880e90c020052010c031003e066408b401f8172238c00f860510ca15ec0f5803b0d7e145c0e680b50062195c31a8039006a159405c8563006e16bc2ba85ad004200b43e789f113661924058929d00a60104661402d8c0a145c0e680b50062195c31a80390af600d42b280b90ac600dc2d785750b5a00ec00f80210246219404881eb19e219244db8b51007e2dac67194f1115e213431287a70c0200b42e1883a805b101421684750876336a010c6bf10ca07ac1d680210c9226c44f5802d18a600fc1de83b916d60ad468e402d877e52049c587c707820eec6288789188e312c62683e518a9008662783c119e1007e01d81cd0cae18d428b80350ac600dc2d785ad0aca15d405c857b10ca00c40f58605003e0e041c280f1121226dc3248021007e2daa010c0211bf20f04644402187720eec656401f803e00ec35f8657006a158c01b85af016202e42bd803910ca07ac30280210f9e279c4f889f3120626cc5a88649042e00b4644935f18da01060388f5e805b145c0488605021a03c407a8439089a111421f81671b4a37ec6ed8625005a2fba010c1cd0cae18d428b80350ac600dc2d780b10b5a159405c857b007207ac3028021008237e424284970922278c02980931b2d0106656810d10ca10fc0788905120e2d344b8813b26be03942028d9b1b9a104c6cb40218076073432b86350a2e00d42b180370b5a15942ba80b9006200fc5b58020807f0e4c1cf89e3261a5bcc972870a804300d401b860510ca15ec0f58649135e240c00f85170b5a02e40188091004203c421c844d088a10fc6d48e0b1bbe0c64312802d859e0a3a010c0350ac600dc2d786570c0a21942bd81eb0c9226dc5a889af1206007c01d80b10b5a15942ba80b9024600c4048838b021a04246458c7902ce161405284051f1600fca7888af128e06ac42980fb25ca03e408182330059007e01d86bf039a195c31a80350ac600dc2d785ad0aca15d405c857b0072219405a81eb0c0a0b8c224950f00c22dac00f8385021a00843e78cad191619244db8b5108f20c9c6374021889221944f889f313662d443248c8908f20c9c636401f889201044828909120e27ac49089b712e21924021801f039e09946568df91c360cac010404393d60ad41d687cf1bf211e41978e46803f34ec00f8c5e80831124078403b816a00dc01a85630c0a07ac0e688650cae15ec2d785650aea16b401c80b90c5e0ae4a3b8d29196a316c69083c1021a19244d889af13d62d344819483018604ec0788d0b1a56039421f8bd31a2d00e6a888035006e00ec01c85ad020a00fe32b8827042e22ba01cc51f0072151a01dc037006a00ec0e686570c6a00c428b87710172544401f811728560b641ca83a1074a534c0e1403f817202c47b78037006a00ec0e686570c6a1dc405895110832150c05a87ab0f4e1e842b285ab007e3ca40188f8d1ef23e2413b952e807f22bc386829d16d500ee01b8035006202e42b181170076011441e87ab0f5e238c28b85dd246e07348ba80b900620b6497282588077195c0e68517006a158c01880b9022e2ecc42685dd246e45d42b780370a3e18d4048943300761e142a288e305b2060c18c80e313f100ee01a85630062045c01b876d0073064c41e4037816202e408d88e2806b073432b910d020900c608280b901220d14471402f813a041a00ec44f084a05dc15d81608013000402a819d21dd001e000819d000a01d40064005801a02c40029071033a0002002c001000600140ce9040800b004c01d806b08d20b7419182c1001a02c4001840507be001400491b5003a0a0c003401d8002002e0ce90a48013004c1ef846905ba35bc0028013007601ac23482dd06460b04001800f080a003404781df07f646b422b85172c8e355c17390ad22a20a0c0da8cb2800f33ec5358cfc800b004c000800f033a00148a4821529cd0016007914907be11a416e82e7040a0b22000c003001e004c0068007000202cc05880051fd6405c7fd8fe320060f7c23482dd05ce539c1648751100e4d6480940058026003400080b1015e00740018405034e02cc2988007001e00dc002905d2066430c234820121aa0024465807b104a2c3c128852d0601002600380050026003400080b1015e007482e8003206602cc861846904024354069812d1d5210140d38531001e389c85b90cd21ae1a2c0348535002243749318f3b00d90016009800d000202c4057801d000610140d380430166003c0029049206e409423482dd025a00c48ec91b70012002c112802f255624e449d807b16260de2017c00f20921d4c3a8802e8063003c824893711924aac85b8753005f411403e904a800b004c00680b1015e007405980070006003c202808f07be001487b907908d20b74096820122a2145c25581df023a41846b7400580260f7c00680b1015e0074059800505ba418c096802f001a000405980b10026001416e906301a602bc00e8003080a069c298800f0a5a14cc1288031127e104c100830121e100c600983df01a63062017c0d3006e306497a400580260f7c0068001016200dc057801d000610140d380b30a62023c017812d0062001497a88e911ce) (ReplayFast.packedGroup 6 0x45d41818349004a006408b80ab00a212ac388856910ba561419091df004100665018f848023004402a8f8f00c2006c007801d0032003402a801b00223e3c0eb8024803701547c54019804a00348ba85130032004405b802f0bd2126c00d91950e5500760a0800c8037003428b849b054604e48ba4019801a02e40068019003600ac00e802f01a2015417b8f8a803b006400d802b003a0c8c3c0803f005a0034247802480570034008804722bd006e016800d0166006c191878129be1ab4289804300320194274801d25a6010401d83211f150086016802101ad006e008802f00aa06dc7c54019801a0044183801900c62dfc3549175043247743a24019801a007418382030022178c00d802b006a1d1428c87490e320c8c3c0801900621aac917800f0072121c07b4039801a0c1c10183230f02146402d801d0bc6006401881d522f20d3200cc00d060e004400e85e3003600ac01a898d084e17fc0068011003a02cc00d85e3060e00ac01a80390032015a01cc00d060e1464008801d0bc6006c01580350e921c64007879d031a20d201acb3904d600c2015c00d060e012c01580390036080c28c801d0bc60044191878102e6079c38c8717009a3d4c56395e7072206341be8161006a014a026c00d060e080c00e801106461e0433385b30faa39cc02e404b801a02cc02b402b801a006c18382030a3200742f1801106461e04015817303ce1c64b2f87450d56012c22783fd090e013a025c00d060e004400d802b003a14640b987192cbe1d1435587170bc60c8c3c0820300b6003c05b803103aa48bca8b8487079a014c01a8667158e0134a51804a809b0034355830704060c8c3c085b1274e39cc3d8805c8097036c0258e3710de38ca025c86910f638d201ac00d030e14640b987170e3202cc1918781016e007c7a98ac71eaa07942799127052231ea015c00d005a0c1c28c801d0bc6004406b8b39005600c6a2a800c80370034183801d0a32178c01781d70c9a2ecc25489f710aa006c01a401d805a0034008804d0a2e00bc0eb85e90096003c18380b32316516c00d820f003a015c0f3803110b2088c1f7863b107216cc06b405780223e3a025c00d009a00bc5ac804a809b004402a81b7228d0106020800c808f3d148924043801a0c8c3c083910606052a01cc00d00225a4405b90e706b20f5402183230f02146402d816302b61f5469b805d0e92215c0794011802201547c24011801a00440598f8a80230634030832300123d54006802d016e018402380430646014c0348513030e05742f1828f0e26018c02b8011003e04dc4138009055e138c01c863d1e863d9c2998297121e07dc0fe81af08c645d402f83030a6a013420b841308120584070830d1b6d01a6006804700ae004405b801f064600240308033005e03447b98f7880bf0034289917506c20c0c0b04057801a02cc07f403980aa03fc02380550bc600bc02b8039251a44447c54039801a011c017806100aa061c02b805f27b2134c7aa8047005e015400880390c823e1a01cc00d008e004405b801f026e00e405481af00aa07dc48789851f1600b402380110bc600bc413828f1ea61c4c29695370105017e00680b702ba004400f857700d100e60068057031a02dc0308047030e057400880550bc600bc00f805f02f62cf401c80698202034409b8641194a15547bc4039801a0c8c3c080b722ea4f6418182ff069200e427c405f801a4a5c02f91751a2a0c0c9dc405f801a004405b801f0aee040406881370c82313c657860d1949015e006818d00a602dc0308047030e057400885e3005e007c191810b072a0e841d2805f03a203740928057252e01a408080d10ae204dc320876f0ef64dac6278caf19520dec1fe81bd0f6a31fc17d8115069e31dc80a873504d20d740874069801a0c8c3c0814b1a2a4ee2030c0b90019011e02a804680bb00343c28d370d4a48e2023cf8b008e0c8c3c0844080b700341ca83a103a24c3202bc00d03a25262023c0471f09013e006922f2619012e7cb800c808f000c8a34043801a02fc7a283c51db1010605f8f451db100fe090800c8077036498a4039862654ec7f04037828a004201ac2b3006100be006802f009602cc1aa8f8a806300340eb85e902f6145c5c78def053e016c1fe402f801a02cc0eb802f22ea00c2017c00d05fe00bc18380b7015619cc0598517093600c2017c00d006a12a418182fb0bd2075c28b818d02c205ec016800d01ba05d401a84a906060d240c6830701660bfc2f481d70a2e014401b802f0bfe0a8423b961f104e3e2a017c00d030e145c2f481d7171e37bc017860301ce514430e81da806f17f430080a7005d00d60068063031600c60068f792c1e07747c5402d81220036006805c803f007c77940218542473a00fc00d016201dc7854015802a01740068015820a007c41f8015006202d40588b5f1f1a3bcc7c7855300423de405c84d91ede238c9ca875306a6261c7b389d12949008600f80150062024403180b92182238c023885c803f392c0824015802a02c473d40158072073432b86350062145c01a801f022e00442ee80b1246e02e4010803705b2325c016944f007e00ec00a403f82320f1c4f1402d842e00e428b81cd0062007c08b80b10172008401b82d9192e014c2ee92370cae2ecc0168183211100b608b802d0021))) (q (q (ReplayFast.packedGroup 4 0x11fc7c780190395002e7c28023237623244c088d1127a0a0c008800f09b2004c17083a30092452439893f8800f004400580411f0a001c001801721a5010601f803b004601ac0ce80208017002c7af403f832600a47c2403b9eaa0674838400d817e003201cc0a3001900b60168058806b04ac006403186a60032017c02d2b6900ae9ec800c8023003400888e2804f2d6400640218022033200ec0111edd006e289800c8033210432194f8802300340598f8b001a02e4016800d00220c8c0048f491cfe003c3c080b7003e3d5400e851300323e3c00d8f8501564b7c25587110b762b1c0d18f4303ca094497384e30cf60d0200dc32300123e1400d832300123e1c00c8f8f1eaa00447a48e7f0f020abc0ac96e91ece014c1f48f5e8037003419180091eaa00447a48f87036a00647c7800f003a02dc08b8251055e209c7b38f1f1e86067c02983e91ebe01149ac94aa803300340078323001200747aa80111e923e343c080191f0e190c420830f29f23d0c4d2807911f23d9ca79927500a50066006802d10ca003c1918009003a144c00c85631f0a177432680268033003400c81af001e0c8c0048f5500223d2405b801f022e09441a981370c8a3d9c78f8f43033e014c1ef846d064a07e200cc00d005a21940078323001200742898e7f0f02) (ReplayFast.packedGroup 3 0x67401f8021000a0044017800c800b00fc001854100de00840ce80038022003c00d8017022e009c274802b0abe3e140018009000a434c38a8363005a512a006c00f022e005c003800d00de00f427685450a7a16ec01c40178032005c7c24019802e00640f5801f8046007603580208033005c0c98f54802f0674003800d228e00a400b8067003d005e004800520e2434c01a90a5228a139433f800900260b8400784690502452449d80a0800f001c005c01d00120042003c03f0076001c005819d007e004401d80070016008c8dd88c912a2232c494800f006639fc73d8f8d2a5e50dc7c48f6700623e1c7b980370a82)) (q (ReplayFast.packedGroup 2 0x3e12002c011000a0664002840500263d540118005080a004c00e4005800a07ac0018001003d0016003805300060004007800b1f1a00147aa81831e9208847b28f66800f209c003800300023e3a003c0250006000400a8007002a0072003c0231ea900167a18003800e000c7bc80070006067488e40038006) (ReplayFast.packedGroup 0 0x1400180110002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43034 : (runProg 6 (evenMask 217) (s43034,get4 s43034 0) p43034).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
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
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 42] [4] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6179 := (m.poolC false [9, 17] [58] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6219 := (m.poolC false [9, 51] [58] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6661 := (m.poolC false [45, 53] [24] 0 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6677 := (m.poolC false [46, 53] [24] 0 0 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6691 := (m.poolC false [51, 53] [58] 0 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h34 h38 h72 h78 h86 h98 h104 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u39 := (R u38 (R u37 Z1873 37) 38)
  have u33 := (R u38 (R u37 Z1874 37) 38)
  have u45 := (R u38 (R u37 Z1875 37) 38)
  have u53 := (R u38 (R u37 Z1876 37) 38)
  have u5 := (R u38 (R u37 Z1877 37) 38)
  have u102 := (R u38 Z1905 38)
  have u40 := (R u38 (R u37 (R u34 Z1906 34) 37) 38)
  have u46 := (R u38 (R u37 (R u34 Z1910 34) 37) 38)
  have u54 := (R u38 (R u37 (R u34 Z1911 34) 37) 38)
  have u6 := (R u38 (R u37 (R u34 Z1912 34) 37) 38)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s43034 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u121 Z3149 121),Z7225,(R u1 Z3 1)⟩,⟨(R u78 (R u72 Z805 72) 78),Z3878,(R u78 (R u72 Z805 72) 78),(R u78 (R u72 Z805 72) 78)⟩,⟨Z1498,Z4662,Z1498,Z1498⟩,⟨(R u78 Z2374 78),(R Z5743 u120 120),(R u78 Z2374 78),(R u78 Z2374 78)⟩⟩,⟨⟨Z175,Z3278,(R Z7474 u46 46),Z175⟩,⟨Z999,Z4246,Z999,Z999⟩,⟨Z1640,Z4988,Z1640,Z1640⟩,⟨(R u34 Z2561 34),(R (R Z6078 u6 6) u46 46),(R u34 Z2561 34),(R u34 Z2561 34)⟩⟩,⟨⟨Z501,Z3449,(R (R Z7675 u46 46) u54 54),Z501⟩,⟨Z1181,Z4396,Z1181,Z1181⟩,⟨(R u101 Z1897 101),(R Z5321 u86 86),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2689,(R (R Z6756 u40 40) u104 104),Z2689,Z2689⟩⟩,⟨⟨(R u78 Z700 78),Z3642,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u27 Z1363 27),Z4532,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2226,(R Z5464 u86 86),Z2226,Z2226⟩,⟨(R u121 Z2943 121),(R Z7008 u6 6),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3195,(R (R Z7280 u46 46) u54 54),(R u65 Z28 65)⟩,⟨Z822,Z4074,Z822,Z822⟩,⟨(R Z1526 u14 14),(R Z4694 u120 120),(R Z1526 u14 14),(R Z1526 u14 14)⟩,⟨Z2416,(R Z5775 u120 120),Z2416,Z2416⟩⟩,⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),Z3306,(R Z7536 u54 54),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨Z1025,Z4284,Z1025,Z1025⟩,⟨Z1656,(R Z5025 u120 120),Z1656,Z1656⟩,⟨Z2616,(R (R Z6370 u40 40) u104 104),Z2616,Z2616⟩⟩,⟨⟨(R u91 Z557 91),Z3510,(R (R Z7772 u40 40) u104 104),(R u91 Z557 91)⟩,⟨Z1200,Z4434,Z1200,Z1200⟩,⟨(R u121 Z2096 121),Z5375,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2784,(R (R Z6848 u40 40) u104 104),Z2784,Z2784⟩⟩,⟨⟨(R u78 Z717 78),Z3732,(R u78 Z717 78),(R u78 Z717 78)⟩,⟨(R u91 Z1388 91),Z4564,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2242,Z5511,Z2242,Z2242⟩,⟨(R u121 Z2975 121),(R (R Z7035 u6 6) u54 54),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3219,(R (R (R Z7371 u40 40) u46 46) u104 104),(R u65 Z66 65)⟩,⟨Z901,(R Z4106 u120 120),Z901,Z901⟩,⟨(R u27 Z1560 27),Z4728,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2442,(R Z5819 u120 120),Z2442,Z2442⟩⟩,⟨⟨(R u72 Z396 72),Z3335,(R Z7565 u54 54),(R u72 Z396 72)⟩,⟨Z1042,(R Z4320 u86 86),Z1042,Z1042⟩,⟨Z1796,(R Z5214 u86 86),Z1796,Z1796⟩,⟨Z2648,(R (R Z6602 u40 40) u104 104),Z2648,Z2648⟩⟩,⟨⟨Z591,Z3564,(R (R Z7802 u40 40) u104 104),Z591⟩,⟨(R Z1226 u8 8),Z4466,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z2156,Z5403,Z2156,Z2156⟩,⟨Z2850,(R Z6900 u6 6),Z2850,Z2850⟩⟩,⟨⟨Z739,Z3786,Z739,Z739⟩,⟨(R u27 Z1404 27),Z4596,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2262,Z5607,Z2262,Z2262⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7103,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3262,Z7419,(R u65 Z126 65)⟩,⟨(R Z935 u86 86),Z4210,(R Z935 u86 86),(R Z935 u86 86)⟩,⟨(R u91 Z1598 91),(R Z4948 u120 120),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2482 u104 104),Z5963,(R Z2482 u104 104),(R Z2482 u104 104)⟩⟩,⟨⟨(R u65 Z450 65),Z3412,(R (R Z7620 u46 46) u54 54),(R u65 Z450 65)⟩,⟨Z1106,(R (R Z4356 u86 86) u120 120),Z1106,Z1106⟩,⟨(R u34 Z1832 34),Z5261,(R u34 Z1832 34),(R u34 Z1832 34)⟩,⟨Z2664,Z6640,Z2664,Z2664⟩⟩,⟨⟨Z615,Z3599,(R (R Z7820 u46 46) u54 54),Z615⟩,⟨Z1328,(R Z4500 u120 120),Z1328,Z1328⟩,⟨Z2200,(R (R Z5427 u86 86) u120 120),Z2200,Z2200⟩,⟨(R u57 Z2917 57),(R Z6952 u6 6),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z772,Z3835,Z772,Z772⟩,⟨Z1456,Z4628,Z1456,Z1456⟩,⟨(R u101 Z2310 101),Z5661,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3099,Z7173,Z3099,Z3099⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z3179 u46 46) u54 54),(R (R Z7257 u40 40) u104 104),(R u1 Z10 1)⟩,⟨Z809,Z3882,Z809,Z809⟩,⟨Z1502,Z4670,Z1502,Z1502⟩,⟨Z2389,Z5750,Z2389,Z2389⟩⟩,⟨⟨(R u72 Z186 72),Z3282,Z7490,(R u72 Z186 72)⟩,⟨Z1005,(R Z4256 u86 86),Z1005,Z1005⟩,⟨Z1644,Z5005,Z1644,Z1644⟩,⟨Z2578,(R (R Z6138 u40 40) u104 104),Z2578,Z2578⟩⟩,⟨⟨Z509,Z3467,(R (R Z7697 u40 40) u104 104),Z509⟩,⟨Z1186,(R Z4408 u120 120),Z1186,Z1186⟩,⟨(R u101 Z1902 101),Z5334,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R Z2696 u120 120),(R (R Z6771 u40 40) u104 104),(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨(R u78 Z705 78),Z3651,(R u78 Z705 78),(R u78 Z705 78)⟩,⟨(R u27 Z1371 27),(R Z4540 u120 120),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2230,(R Z5470 u86 86),Z2230,Z2230⟩,⟨(R u57 Z2947 57),(R (R (R Z7012 u6 6) u40 40) u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3199,Z7302,(R u65 Z32 65)⟩,⟨(R u65 Z859 65),Z4082,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u78 Z1532 78),Z4702,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2424,Z5780,Z2424,Z2424⟩⟩,⟨⟨(R u72 Z335 72),Z3313,(R (R Z7542 u40 40) u104 104),(R u72 Z335 72)⟩,⟨Z1029,Z4292,Z1029,Z1029⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5037,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2626,(R (R Z6420 u40 40) u104 104),Z2626,Z2626⟩⟩,⟨⟨Z570,Z3519,Z7781,Z570⟩,⟨Z1205,Z4442,Z1205,Z1205⟩,⟨(R u121 Z2109 121),Z5379,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R (R Z2804 u86 86) u102 102),(R (R (R Z6857 u40 40) u46 46) u104 104),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u78 Z721 78),Z3754,(R u78 Z721 78),(R u78 Z721 78)⟩,⟨(R u91 Z1392 91),Z4572,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2250,Z5539,Z2250,Z2250⟩,⟨(R u121 Z2979 121),Z7049,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3236,(R (R Z7375 u40 40) u104 104),(R u1 Z89 1)⟩,⟨Z908,Z4114,Z908,Z908⟩,⟨(R u27 Z1570 27),(R Z4922 u86 86),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R Z2460 u40 40),(R Z5849 u120 120),(R Z2460 u40 40),(R Z2460 u40 40)⟩⟩,⟨⟨(R (R u72 Z403 72) u104 104),Z3351,(R (R Z7580 u40 40) u104 104),(R (R u72 Z403 72) u104 104)⟩,⟨(R (R Z1066 u5 5) u53 53),(R Z4328 u86 86),(R (R Z1066 u5 5) u53 53),(R (R Z1066 u5 5) u53 53)⟩,⟨Z1812,(R Z5221 u86 86),Z1812,Z1812⟩,⟨Z2652,(R (R (R Z6607 u40 40) u46 46) u104 104),Z2652,Z2652⟩⟩,⟨⟨Z598,Z3570,(R (R (R Z7806 u40 40) u46 46) u104 104),Z598⟩,⟨(R u72 Z1235 72),Z4474,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R Z2165 u98 98),Z5409,(R Z2165 u98 98),(R Z2165 u98 98)⟩,⟨(R Z2856 u120 120),(R (R (R Z6924 u6 6) u40 40) u104 104),(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨Z749,Z3799,Z749,Z749⟩,⟨(R u91 Z1424 91),Z4604,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2266,Z5624,Z2266,Z2266⟩,⟨Z3074,(R (R Z7137 u40 40) u104 104),Z3074,Z3074⟩⟩⟩,⟨⟨⟨Z139,Z3266,Z7439,Z139⟩,⟨(R u27 Z954 27),Z4220,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1620,(R Z4955 u86 86),Z1620,Z1620⟩,⟨(R Z2487 u104 104),(R (R Z5998 u40 40) u104 104),(R Z2487 u104 104),(R Z2487 u104 104)⟩⟩,⟨⟨Z475,Z3418,(R (R Z7635 u40 40) u104 104),Z475⟩,⟨Z1156,(R Z4364 u86 86),Z1156,Z1156⟩,⟨Z1852,(R Z5273 u120 120),Z1852,Z1852⟩,⟨Z2668,(R Z6689 u54 54),Z2668,Z2668⟩⟩,⟨⟨(R (R Z639 u5 5) u14 14),Z3613,(R (R Z7834 u46 46) u54 54),(R (R Z639 u5 5) u14 14)⟩,⟨Z1332,Z4508,Z1332,Z1332⟩,⟨Z2207,(R Z5434 u86 86),Z2207,Z2207⟩,⟨(R u121 Z2930 121),(R (R Z6968 u6 6) u54 54),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z776,Z3859,Z776,Z776⟩,⟨Z1469,(R Z4636 u120 120),Z1469,Z1469⟩,⟨(R u101 Z2317 101),Z5710,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3103,Z7188,Z3103,Z3103⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z3183 u46 46) u54 54),(R (R Z7267 u40 40) u104 104),(R u65 Z20 65)⟩,⟨(R u78 (R u72 Z814 72) 78),Z3886,(R u78 (R u72 Z814 72) 78),(R u78 (R u72 Z814 72) 78)⟩,⟨Z1509,(R Z4678 u120 120),Z1509,Z1509⟩,⟨(R (R Z2406 u39 39) u45 45),Z5761,(R (R Z2406 u39 39) u45 45),(R (R Z2406 u39 39) u45 45)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3291,Z7503,(R u101 (R u65 Z233 65) 101)⟩,⟨Z1012,Z4268,Z1012,Z1012⟩,⟨Z1648,Z5014,Z1648,Z1648⟩,⟨(R Z2588 u98 98),(R (R Z6204 u40 40) u104 104),(R Z2588 u98 98),(R Z2588 u98 98)⟩⟩,⟨⟨(R u27 Z531 27),Z3472,(R (R Z7707 u40 40) u104 104),(R u27 Z531 27)⟩,⟨Z1190,Z4416,Z1190,Z1190⟩,⟨(R u101 Z1996 101),Z5353,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u101 Z2732 101),Z6801,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u78 Z709 78),Z3716,(R u78 Z709 78),(R u78 Z709 78)⟩,⟨(R u91 Z1379 91),Z4548,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2234,(R Z5481 u86 86),Z2234,Z2234⟩,⟨(R u57 Z2951 57),(R (R Z7016 u6 6) u46 46),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3204,Z7320,(R u1 Z38 1)⟩,⟨(R u65 Z872 65),Z4090,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1539,(R Z4712 u120 120),Z1539,Z1539⟩,⟨Z2429,(R Z5785 u120 120),Z2429,Z2429⟩⟩,⟨⟨(R u72 Z381 72),Z3317,Z7547,(R u72 Z381 72)⟩,⟨Z1034,Z4302,Z1034,Z1034⟩,⟨(R u34 Z1726 34),(R Z5193 u86 86),(R u34 Z1726 34),(R u34 Z1726 34)⟩,⟨Z2636,Z6488,Z2636,Z2636⟩⟩,⟨⟨Z578,Z3525,Z7787,Z578⟩,⟨Z1212,Z4450,Z1212,Z1212⟩,⟨(R u34 Z2131 34),Z5383,(R u34 Z2131 34),(R u34 Z2131 34)⟩,⟨Z2813,(R (R Z6861 u40 40) u104 104),Z2813,Z2813⟩⟩,⟨⟨Z726,Z3760,Z726,Z726⟩,⟨(R u27 Z1396 27),Z4580,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2254,(R Z5583 u120 120),Z2254,Z2254⟩,⟨Z2998,Z7075,Z2998,Z2998⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3246,Z7391,(R u1 Z99 1)⟩,⟨Z924,Z4192,Z924,Z924⟩,⟨(R u91 Z1584 91),Z4931,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2465,(R Z5857 u120 120),Z2465,Z2465⟩⟩,⟨⟨(R u1 Z408 1),Z3357,(R (R Z7605 u40 40) u104 104),(R u1 Z408 1)⟩,⟨(R Z1089 u86 86),(R Z4336 u86 86),(R Z1089 u86 86),(R Z1089 u86 86)⟩,⟨Z1817,Z5236,Z1817,Z1817⟩,⟨Z2656,(R (R Z6614 u40 40) u104 104),Z2656,Z2656⟩⟩,⟨⟨Z607,Z3577,(R (R Z7810 u40 40) u104 104),Z607⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4482,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2169 u98 98),Z5417,(R Z2169 u98 98),(R Z2169 u98 98)⟩,⟨Z2866,(R Z6935 u6 6),Z2866,Z2866⟩⟩,⟨⟨Z761,Z3824,Z761,Z761⟩,⟨(R u91 Z1428 91),Z4612,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2270,Z5642,Z2270,Z2270⟩,⟨Z3089,(R (R Z7147 u40 40) u104 104),Z3089,Z3089⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3270,(R (R (R Z7462 u40 40) u46 46) u104 104),(R Z162 u8 8)⟩,⟨(R u91 Z971 91),Z4228,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1627,(R Z4964 u86 86),Z1627,Z1627⟩,⟨(R u121 Z2523 121),(R Z6050 u6 6),(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨(R Z484 u14 14),Z3434,(R (R Z7662 u40 40) u104 104),(R Z484 u14 14)⟩,⟨Z1167,Z4372,Z1167,Z1167⟩,⟨(R (R Z1865 u98 98) u104 104),Z5295,(R (R Z1865 u98 98) u104 104),(R (R Z1865 u98 98) u104 104)⟩,⟨Z2675,(R Z6717 u6 6),Z2675,Z2675⟩⟩,⟨⟨(R (R Z644 u5 5) u45 45),Z3618,(R Z7849 u54 54),(R (R Z644 u5 5) u45 45)⟩,⟨Z1350,Z4516,Z1350,Z1350⟩,⟨Z2217,(R Z5444 u86 86),Z2217,Z2217⟩,⟨(R u121 Z2934 121),(R (R Z6979 u6 6) u54 54),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z787,Z3863,Z787,Z787⟩,⟨Z1477,Z4644,Z1477,Z1477⟩,⟨Z2358,(R Z5721 u120 120),Z2358,Z2358⟩,⟨(R u57 Z3118 57),Z7208,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3188,(R (R Z7271 u40 40) u104 104),(R u65 Z24 65)⟩,⟨(R u78 (R u72 Z818 72) 78),(R Z4062 u86 86),(R u78 (R u72 Z818 72) 78),(R u78 (R u72 Z818 72) 78)⟩,⟨Z1518,Z4686,Z1518,Z1518⟩,⟨Z2412,(R Z5770 u120 120),Z2412,Z2412⟩⟩,⟨⟨Z300,Z3297,(R (R Z7514 u40 40) u104 104),Z300⟩,⟨Z1016,Z4276,Z1016,Z1016⟩,⟨Z1652,Z5019,Z1652,Z1652⟩,⟨(R Z2593 u98 98),(R (R Z6264 u40 40) u104 104),(R Z2593 u98 98),(R Z2593 u98 98)⟩⟩,⟨⟨(R u91 Z548 91),Z3493,(R (R Z7711 u40 40) u104 104),(R u91 Z548 91)⟩,⟨Z1196,Z4426,Z1196,Z1196⟩,⟨(R u101 Z2000 101),Z5366,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u101 Z2740 101),Z6813,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u78 Z713 78),Z3722,(R u78 Z713 78),(R u78 Z713 78)⟩,⟨(R u91 Z1383 91),Z4556,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2238,(R Z5493 u86 86),Z2238,Z2238⟩,⟨(R u57 Z2955 57),(R (R Z7026 u6 6) u46 46),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3208,(R (R Z7345 u40 40) u104 104),(R u34 (R u1 Z45 1) 34)⟩,⟨Z885,Z4098,Z885,Z885⟩,⟨Z1553,(R Z4720 u120 120),Z1553,Z1553⟩,⟨Z2433,Z5789,Z2433,Z2433⟩⟩,⟨⟨(R u72 Z387 72),Z3325,(R (R Z7554 u46 46) u54 54),(R u72 Z387 72)⟩,⟨Z1038,Z4310,Z1038,Z1038⟩,⟨Z1773,(R Z5208 u86 86),Z1773,Z1773⟩,⟨Z2644,Z6520,Z2644,Z2644⟩⟩,⟨⟨Z587,Z3546,(R (R Z7798 u40 40) u104 104),Z587⟩,⟨(R Z1222 u8 8),Z4458,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2144,(R Z5399 u120 120),Z2144,Z2144⟩,⟨(R (R Z2830 u39 39) u53 53),(R Z6881 u54 54),(R (R Z2830 u39 39) u53 53),(R (R Z2830 u39 39) u53 53)⟩⟩,⟨⟨Z732,Z3775,Z732,Z732⟩,⟨(R u27 Z1400 27),Z4588,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2258,Z5600,Z2258,Z2258⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7088,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3257,Z7407,(R u65 Z116 65)⟩,⟨(R Z931 u86 86),Z4202,(R Z931 u86 86),(R Z931 u86 86)⟩,⟨(R u91 Z1591 91),Z4939,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2473,(R Z5869 u120 120),Z2473,Z2473⟩⟩,⟨⟨(R u65 Z437 65),Z3385,(R (R (R Z7609 u40 40) u54 54) u104 104),(R u65 Z437 65)⟩,⟨Z1094,(R Z4344 u86 86),Z1094,Z1094⟩,⟨(R u34 Z1822 34),Z5248,(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨Z2660,(R (R Z6624 u40 40) u104 104),Z2660,Z2660⟩⟩,⟨⟨Z611,Z3591,(R (R Z7814 u40 40) u104 104),Z611⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4490,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2194,(R Z5421 u86 86),Z2194,Z2194⟩,⟨(R Z2881 u54 54),(R Z6944 u6 6),(R Z2881 u54 54),(R Z2881 u54 54)⟩⟩,⟨⟨Z766,Z3829,Z766,Z766⟩,⟨Z1447,Z4620,Z1447,Z1447⟩,⟨Z2274,Z5652,Z2274,Z2274⟩,⟨Z3094,(R (R Z7151 u40 40) u104 104),Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3274,(R (R Z7466 u40 40) u104 104),(R Z166 u8 8)⟩,⟨(R u91 Z980 91),(R Z4238 u120 120),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1631,Z4976,Z1631,Z1631⟩,⟨Z2537,(R (R (R Z6069 u6 6) u40 40) u104 104),Z2537,Z2537⟩⟩,⟨⟨(R u78 Z492 78),Z3443,(R (R Z7666 u40 40) u104 104),(R u78 Z492 78)⟩,⟨Z1176,Z4384,Z1176,Z1176⟩,⟨(R (R Z1870 u98 98) u104 104),(R Z5314 u86 86),(R (R Z1870 u98 98) u104 104),(R (R Z1870 u98 98) u104 104)⟩,⟨Z2682,(R (R Z6740 u40 40) u104 104),Z2682,Z2682⟩⟩,⟨⟨Z660,Z3633,Z660,Z660⟩,⟨Z1355,Z4524,Z1355,Z1355⟩,⟨Z2222,(R Z5457 u86 86),Z2222,Z2222⟩,⟨(R u121 Z2939 121),(R (R (R Z7001 u6 6) u40 40) u104 104),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z800 u14 14),Z3873,(R Z800 u14 14),(R Z800 u14 14)⟩,⟨Z1493,Z4652,Z1493,Z1493⟩,⟨(R u78 Z2365 78),Z5735,(R u78 Z2365 78),(R u78 Z2365 78)⟩,⟨(R u121 Z3138 121),Z7213,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u121 Z3150 121),(R (R Z7230 u40 40) u104 104),(R u1 Z5 1)⟩,⟨(R u78 Z806 78),Z3879,(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1499,Z4664,Z1499,Z1499⟩,⟨(R Z2376 u102 102),(R Z5747 u120 120),(R Z2376 u102 102),(R Z2376 u102 102)⟩⟩,⟨⟨Z181,Z3279,(R (R Z7476 u46 46) u54 54),Z181⟩,⟨Z1001,Z4248,Z1001,Z1001⟩,⟨Z1641,Z4990,Z1641,Z1641⟩,⟨(R Z2563 u54 54),(R Z6086 u6 6),(R Z2563 u54 54),(R Z2563 u54 54)⟩⟩,⟨⟨(R u78 Z503 78),Z3460,Z7678,(R u78 Z503 78)⟩,⟨Z1182,Z4398,Z1182,Z1182⟩,⟨(R u101 Z1898 101),(R Z5322 u86 86),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2693,(R Z6758 u46 46),Z2693,Z2693⟩⟩,⟨⟨(R u78 Z701 78),Z3644,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R u27 Z1364 27),Z4534,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2227,(R Z5465 u86 86),Z2227,Z2227⟩,⟨(R u121 Z2944 121),(R (R (R Z7009 u6 6) u40 40) u104 104),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3196,Z7283,(R u65 Z29 65)⟩,⟨(R u72 Z823 72),Z4076,(R u72 Z823 72),(R u72 Z823 72)⟩,⟨Z1527,(R Z4696 u120 120),Z1527,Z1527⟩,⟨Z2418,Z5776,Z2418,Z2418⟩⟩,⟨⟨(R (R Z326 u5 5) u39 39),Z3309,(R (R Z7539 u40 40) u104 104),(R (R Z326 u5 5) u39 39)⟩,⟨Z1026,Z4286,Z1026,Z1026⟩,⟨Z1657,Z5026,Z1657,Z1657⟩,⟨Z2619,(R Z6390 u54 54),Z2619,Z2619⟩⟩,⟨⟨(R u91 Z558 91),Z3512,(R (R (R Z7773 u40 40) u54 54) u104 104),(R u91 Z558 91)⟩,⟨Z1201,Z4436,Z1201,Z1201⟩,⟨(R u121 Z2100 121),Z5376,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R (R Z2800 u102 102) u120 120),Z6852,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨(R u78 Z718 78),Z3750,(R u78 Z718 78),(R u78 Z718 78)⟩,⟨(R u91 Z1389 91),Z4566,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2243,Z5533,Z2243,Z2243⟩,⟨(R u121 Z2976 121),Z7038,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3220,(R (R Z7372 u40 40) u104 104),(R u65 Z67 65)⟩,⟨Z904,(R Z4108 u120 120),Z904,Z904⟩,⟨(R u27 Z1564 27),Z4730,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2445,Z5820,Z2445,Z2445⟩⟩,⟨⟨(R u72 Z400 72),Z3337,(R (R Z7570 u40 40) u104 104),(R u72 Z400 72)⟩,⟨Z1044,(R Z4322 u86 86),Z1044,Z1044⟩,⟨Z1799,(R Z5215 u86 86),Z1799,Z1799⟩,⟨Z2649,(R (R Z6604 u40 40) u104 104),Z2649,Z2649⟩⟩,⟨⟨Z593,Z3566,(R (R (R Z7803 u40 40) u46 46) u104 104),Z593⟩,⟨(R Z1227 u8 8),Z4468,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2159,(R Z5404 u120 120),Z2159,Z2159⟩,⟨(R Z2853 u120 120),(R (R (R Z6909 u6 6) u40 40) u104 104),(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨Z740,Z3787,Z740,Z740⟩,⟨(R u91 Z1421 91),Z4598,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2263,Z5612,Z2263,Z2263⟩,⟨Z3052,(R (R Z7110 u40 40) u104 104),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3263,(R (R Z7426 u40 40) u104 104),(R u65 Z127 65)⟩,⟨Z936,Z4212,Z936,Z936⟩,⟨Z1606,(R Z4952 u86 86),Z1606,Z1606⟩,⟨(R Z2483 u104 104),Z5966,(R Z2483 u104 104),(R Z2483 u104 104)⟩⟩,⟨⟨Z455,Z3413,(R Z7627 u54 54),Z455⟩,⟨Z1148,(R Z4358 u86 86),Z1148,Z1148⟩,⟨(R u34 Z1833 34),Z5265,(R u34 Z1833 34),(R u34 Z1833 34)⟩,⟨Z2665,(R (R Z6661 u46 46) u54 54),Z2665,Z2665⟩⟩,⟨⟨Z616,Z3601,(R Z7824 u54 54),Z616⟩,⟨Z1329,Z4502,Z1329,Z1329⟩,⟨Z2201,(R Z5431 u86 86),Z2201,Z2201⟩,⟨(R u57 Z2923 57),(R (R Z6956 u6 6) u54 54),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z773,Z3837,Z773,Z773⟩,⟨Z1457,Z4630,Z1457,Z1457⟩,⟨(R u101 Z2311 101),Z5667,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3100,(R (R Z7180 u40 40) u104 104),Z3100,Z3100⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3180 u54 54),(R Z7259 u46 46),(R u1 Z15 1)⟩,⟨Z810,Z3883,Z810,Z810⟩,⟨Z1504,Z4672,Z1504,Z1504⟩,⟨Z2392,Z5751,Z2392,Z2392⟩⟩,⟨⟨Z187,Z3283,(R (R Z7493 u40 40) u104 104),Z187⟩,⟨Z1006,Z4260,Z1006,Z1006⟩,⟨Z1645,Z5009,Z1645,Z1645⟩,⟨Z2580,(R (R Z6140 u40 40) u104 104),Z2580,Z2580⟩⟩,⟨⟨Z512,Z3469,Z7701,Z512⟩,⟨Z1187,Z4410,Z1187,Z1187⟩,⟨(R u101 Z1903 101),Z5342,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R Z2698 u120 120),(R (R Z6785 u40 40) u104 104),(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨(R u78 Z706 78),Z3708,(R u78 Z706 78),(R u78 Z706 78)⟩,⟨(R u27 Z1372 27),Z4542,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2231,(R Z5472 u86 86),Z2231,Z2231⟩,⟨(R u57 Z2948 57),(R (R (R (R Z7013 u6 6) u40 40) u54 54) u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3201,(R (R Z7312 u40 40) u104 104),(R u65 Z33 65)⟩,⟨(R u65 Z862 65),Z4084,(R u65 Z862 65),(R u65 Z862 65)⟩,⟨Z1533,Z4704,Z1533,Z1533⟩,⟨Z2425,Z5782,Z2425,Z2425⟩⟩,⟨⟨(R u72 Z336 72),(R Z3314 u120 120),(R (R (R Z7543 u40 40) u54 54) u104 104),(R u72 Z336 72)⟩,⟨Z1030,Z4296,Z1030,Z1030⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5038 u120 120),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2627,(R (R Z6462 u40 40) u104 104),Z2627,Z2627⟩⟩,⟨⟨Z574,Z3521,(R Z7783 u46 46),Z574⟩,⟨Z1206,Z4444,Z1206,Z1206⟩,⟨Z2112,Z5380,Z2112,Z2112⟩,⟨(R (R (R Z2805 u86 86) u102 102) u120 120),(R (R Z6858 u40 40) u104 104),(R (R (R Z2805 u86 86) u102 102) u120 120),(R (R (R Z2805 u86 86) u102 102) u120 120)⟩⟩,⟨⟨(R u78 Z722 78),Z3756,(R u78 Z722 78),(R u78 Z722 78)⟩,⟨(R u91 Z1393 91),(R Z4574 u120 120),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2251,Z5542,Z2251,Z2251⟩,⟨(R u121 Z2980 121),(R (R Z7060 u40 40) u104 104),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3239,(R (R Z7376 u40 40) u104 104),(R u1 Z90 1)⟩,⟨Z909,Z4116,Z909,Z909⟩,⟨(R u27 Z1571 27),Z4924,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R (R Z2461 u40 40) u46 46),Z5851,(R (R Z2461 u40 40) u46 46),(R (R Z2461 u40 40) u46 46)⟩⟩,⟨⟨(R (R u72 Z404 72) u104 104),Z3352,(R Z7585 u54 54),(R (R u72 Z404 72) u104 104)⟩,⟨(R (R Z1067 u5 5) u53 53),(R Z4330 u86 86),(R (R Z1067 u5 5) u53 53),(R (R Z1067 u5 5) u53 53)⟩,⟨Z1813,Z5230,Z1813,Z1813⟩,⟨Z2653,(R (R (R Z6608 u40 40) u46 46) u104 104),Z2653,Z2653⟩⟩,⟨⟨Z600,Z3572,(R (R (R Z7807 u40 40) u46 46) u104 104),Z600⟩,⟨(R u72 Z1244 72),Z4476,(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨Z2166,(R Z5412 u120 120),Z2166,Z2166⟩,⟨(R Z2857 u120 120),(R (R Z6929 u6 6) u54 54),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨Z757,Z3820,Z757,Z757⟩,⟨(R u91 Z1425 91),(R Z4606 u120 120),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2267,(R Z5634 u120 120),Z2267,Z2267⟩,⟨Z3075,Z7141,Z3075,Z3075⟩⟩⟩,⟨⟨⟨Z141,Z3267,(R (R Z7453 u40 40) u104 104),Z141⟩,⟨(R u91 Z964 91),Z4222,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1621,(R Z4957 u86 86),Z1621,Z1621⟩,⟨Z2488,(R (R Z6000 u40 40) u104 104),Z2488,Z2488⟩⟩,⟨⟨(R Z480 u14 14),Z3420,(R (R Z7652 u40 40) u104 104),(R Z480 u14 14)⟩,⟨Z1158,(R Z4366 u86 86),Z1158,Z1158⟩,⟨Z1853,Z5275,Z1853,Z1853⟩,⟨Z2670,(R Z6691 u54 54),Z2670,Z2670⟩⟩,⟨⟨(R (R (R Z640 u5 5) u14 14) u45 45),Z3614,(R (R Z7837 u46 46) u54 54),(R (R (R Z640 u5 5) u14 14) u45 45)⟩,⟨Z1344,Z4510,Z1344,Z1344⟩,⟨Z2209,(R Z5441 u86 86),Z2209,Z2209⟩,⟨(R u121 Z2931 121),(R Z6970 u6 6),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z777,Z3860,Z777,Z777⟩,⟨Z1470,Z4638,Z1470,Z1470⟩,⟨(R u101 Z2320 101),(R Z5713 u120 120),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3105,(R (R Z7194 u40 40) u104 104),Z3105,Z3105⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3184 u46 46) u54 54),(R (R Z7268 u40 40) u104 104),(R u65 Z21 65)⟩,⟨(R u78 Z815 78),Z3887,(R u78 Z815 78),(R u78 Z815 78)⟩,⟨Z1511,(R Z4680 u120 120),Z1511,Z1511⟩,⟨(R (R Z2408 u39 39) u45 45),Z5765,(R (R Z2408 u39 39) u45 45),(R (R Z2408 u39 39) u45 45)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3293,(R (R Z7504 u40 40) u104 104),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1013,Z4270,Z1013,Z1013⟩,⟨Z1649,Z5015,Z1649,Z1649⟩,⟨(R Z2590 u98 98),(R Z6210 u46 46),(R Z2590 u98 98),(R Z2590 u98 98)⟩⟩,⟨⟨(R u91 Z541 91),Z3488,(R (R Z7708 u40 40) u104 104),(R u91 Z541 91)⟩,⟨Z1193,Z4418,Z1193,Z1193⟩,⟨(R u101 Z1997 101),Z5356,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u101 Z2734 101),Z6802,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u78 Z710 78),Z3718,(R u78 Z710 78),(R u78 Z710 78)⟩,⟨(R u91 Z1380 91),Z4550,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2235,(R Z5487 u86 86),Z2235,Z2235⟩,⟨(R u57 Z2952 57),(R (R Z7019 u6 6) u54 54),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3205,(R (R Z7324 u40 40) u104 104),(R u34 (R u1 Z39 1) 34)⟩,⟨(R u65 Z875 65),Z4092,(R u65 Z875 65),(R u65 Z875 65)⟩,⟨(R u78 Z1542 78),(R Z4714 u120 120),(R u78 Z1542 78),(R u78 Z1542 78)⟩,⟨Z2430,Z5786,Z2430,Z2430⟩⟩,⟨⟨(R u72 Z382 72),Z3319,(R Z7549 u54 54),(R u72 Z382 72)⟩,⟨Z1035,Z4304,Z1035,Z1035⟩,⟨(R u38 (R u34 Z1729 34) 38),Z5197,(R u38 (R u34 Z1729 34) 38),(R u38 (R u34 Z1729 34) 38)⟩,⟨Z2639,Z6500,Z2639,Z2639⟩⟩,⟨⟨Z580,Z3539,Z7793,Z580⟩,⟨Z1214,Z4452,Z1214,Z1214⟩,⟨(R u34 Z2132 34),Z5387,(R u34 Z2132 34),(R u34 Z2132 34)⟩,⟨Z2815,(R (R Z6862 u40 40) u104 104),Z2815,Z2815⟩⟩,⟨⟨Z727,Z3762,Z727,Z727⟩,⟨(R u27 Z1397 27),Z4582,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2255,Z5587,Z2255,Z2255⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7078,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3247,Z7394,(R u1 Z100 1)⟩,⟨Z925,(R Z4196 u86 86),Z925,Z925⟩,⟨(R u91 Z1585 91),Z4934,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2467,(R Z5859 u120 120),Z2467,Z2467⟩⟩,⟨⟨(R u1 Z411 1),Z3359,(R (R (R Z7606 u40 40) u46 46) u104 104),(R u1 Z411 1)⟩,⟨(R Z1091 u86 86),(R Z4338 u86 86),(R Z1091 u86 86),(R Z1091 u86 86)⟩,⟨Z1818,Z5245,Z1818,Z1818⟩,⟨Z2657,(R (R Z6616 u40 40) u104 104),Z2657,Z2657⟩⟩,⟨⟨Z608,Z3578,(R (R Z7811 u40 40) u104 104),Z608⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4484,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2170,(R Z5418 u86 86),Z2170,Z2170⟩,⟨Z2868,(R Z6937 u6 6),Z2868,Z2868⟩⟩,⟨⟨Z763,Z3825,Z763,Z763⟩,⟨(R u91 Z1429 91),Z4614,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2271,(R Z5647 u120 120),Z2271,Z2271⟩,⟨Z3090,(R (R Z7148 u40 40) u104 104),Z3090,Z3090⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3271,(R (R Z7463 u40 40) u104 104),(R Z163 u8 8)⟩,⟨(R u91 Z973 91),Z4230,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1628,(R Z4965 u86 86),Z1628,Z1628⟩,⟨(R u121 Z2525 121),(R Z6052 u6 6),(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨(R Z485 u14 14),Z3436,(R (R Z7663 u40 40) u104 104),(R Z485 u14 14)⟩,⟨Z1170,Z4376,Z1170,Z1170⟩,⟨(R (R Z1866 u98 98) u104 104),Z5297,(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,⟨Z2676,(R (R (R Z6723 u6 6) u40 40) u104 104),Z2676,Z2676⟩⟩,⟨⟨(R u78 Z647 78),Z3619,(R Z7852 u54 54),(R u78 Z647 78)⟩,⟨Z1351,Z4518,Z1351,Z1351⟩,⟨Z2219,(R (R Z5450 u86 86) u120 120),Z2219,Z2219⟩,⟨(R u121 Z2935 121),(R (R (R Z6984 u6 6) u40 40) u104 104),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z796,Z3864,Z796,Z796⟩,⟨Z1481,Z4646,Z1481,Z1481⟩,⟨(R u78 Z2359 78),Z5722,(R u78 Z2359 78),(R u78 Z2359 78)⟩,⟨(R u121 Z3132 121),(R Z7209 u46 46),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3192,(R Z7272 u46 46),(R u65 Z25 65)⟩,⟨(R u78 Z819 78),(R Z4064 u86 86),(R u78 Z819 78),(R u78 Z819 78)⟩,⟨(R Z1521 u14 14),Z4688,(R Z1521 u14 14),(R Z1521 u14 14)⟩,⟨Z2413,Z5771,Z2413,Z2413⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3300,(R Z7519 u54 54),(R (R Z321 u5 5) u8 8)⟩,⟨Z1018,Z4278,Z1018,Z1018⟩,⟨Z1653,Z5020,Z1653,Z1653⟩,⟨Z2594,(R (R Z6318 u40 40) u104 104),Z2594,Z2594⟩⟩,⟨⟨(R u91 Z550 91),Z3495,(R (R Z7769 u40 40) u104 104),(R u91 Z550 91)⟩,⟨Z1197,Z4428,Z1197,Z1197⟩,⟨(R Z2009 u104 104),(R Z5369 u120 120),(R Z2009 u104 104),(R Z2009 u104 104)⟩,⟨(R u101 Z2742 101),(R (R Z6821 u40 40) u104 104),(R u101 Z2742 101),(R u101 Z2742 101)⟩⟩,⟨⟨(R u78 Z714 78),Z3724,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R u91 Z1384 91),Z4558,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2239,(R (R Z5503 u86 86) u120 120),Z2239,Z2239⟩,⟨(R u57 Z2956 57),(R (R Z7028 u6 6) u54 54),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3209,(R (R Z7362 u40 40) u104 104),(R u65 Z62 65)⟩,⟨Z894,Z4100,Z894,Z894⟩,⟨(R u27 Z1554 27),Z4722,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2434,Z5793,Z2434,Z2434⟩⟩,⟨⟨(R u72 Z390 72),Z3326,Z7557,(R u72 Z390 72)⟩,⟨Z1039,Z4312,Z1039,Z1039⟩,⟨(R (R Z1786 u33 33) u39 39),(R Z5209 u86 86),(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨Z2645,(R (R Z6570 u40 40) u104 104),Z2645,Z2645⟩⟩,⟨⟨Z588,Z3547,(R (R Z7799 u40 40) u104 104),Z588⟩,⟨Z1223,Z4460,Z1223,Z1223⟩,⟨Z2147,Z5400,Z2147,Z2147⟩,⟨Z2843,(R Z6887 u6 6),Z2843,Z2843⟩⟩,⟨⟨Z733,Z3776,Z733,Z733⟩,⟨(R u27 Z1401 27),Z4590,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2259,Z5601,Z2259,Z2259⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7090,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3258,(R Z7408 u54 54),(R u65 Z117 65)⟩,⟨(R Z932 u86 86),Z4204,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R u91 Z1592 91),Z4942,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2474,(R Z5870 u120 120),Z2474,Z2474⟩⟩,⟨⟨(R u65 Z441 65),Z3386,(R (R Z7610 u40 40) u104 104),(R u65 Z441 65)⟩,⟨Z1096,(R Z4346 u86 86),Z1096,Z1096⟩,⟨Z1826,Z5255,Z1826,Z1826⟩,⟨Z2661,(R (R Z6626 u40 40) u104 104),Z2661,Z2661⟩⟩,⟨⟨Z612,Z3593,(R (R (R Z7815 u40 40) u54 54) u104 104),Z612⟩,⟨Z1307,Z4492,Z1307,Z1307⟩,⟨Z2195,(R Z5422 u86 86),Z2195,Z2195⟩,⟨(R Z2884 u40 40),(R Z6945 u6 6),(R Z2884 u40 40),(R Z2884 u40 40)⟩⟩,⟨⟨Z768,Z3830,Z768,Z768⟩,⟨Z1449,Z4622,Z1449,Z1449⟩,⟨Z2275,Z5656,Z2275,Z2275⟩,⟨Z3095,Z7153,Z3095,Z3095⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3275,(R (R Z7467 u40 40) u104 104),(R Z167 u8 8)⟩,⟨(R u91 Z982 91),(R Z4240 u120 120),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1632,Z4981,Z1632,Z1632⟩,⟨Z2541,(R (R (R Z6070 u6 6) u40 40) u104 104),Z2541,Z2541⟩⟩,⟨⟨Z495,Z3445,Z7668,Z495⟩,⟨Z1177,Z4386,Z1177,Z1177⟩,⟨(R u101 Z1894 101),(R Z5315 u86 86),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2683,Z6748,Z2683,Z2683⟩⟩,⟨⟨Z670,Z3635,Z670,Z670⟩,⟨Z1356,Z4526,Z1356,Z1356⟩,⟨Z2223,(R (R Z5460 u86 86) u120 120),Z2223,Z2223⟩,⟨(R u121 Z2940 121),(R Z7002 u6 6),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R (R Z801 u8 8) u14 14),Z3874,(R (R Z801 u8 8) u14 14),(R (R Z801 u8 8) u14 14)⟩,⟨Z1494,Z4654,Z1494,Z1494⟩,⟨Z2367,Z5737,Z2367,Z2367⟩,⟨(R u121 Z3142 121),(R (R Z7219 u40 40) u104 104),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3155,(R Z7235 u54 54),(R u1 Z6 1)⟩,⟨(R u78 Z807 78),Z3880,(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1500,Z4666,Z1500,Z1500⟩,⟨Z2382,(R Z5748 u120 120),Z2382,Z2382⟩⟩,⟨⟨(R u72 Z184 72),Z3280,(R Z7483 u54 54),(R u72 Z184 72)⟩,⟨Z1002,Z4250,Z1002,Z1002⟩,⟨Z1642,Z4992,Z1642,Z1642⟩,⟨Z2568,(R Z6094 u6 6),Z2568,Z2568⟩⟩,⟨⟨(R u78 Z504 78),Z3463,Z7683,(R u78 Z504 78)⟩,⟨Z1183,Z4400,Z1183,Z1183⟩,⟨(R u101 Z1899 101),(R (R Z5323 u86 86) u120 120),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R Z2694 u120 120),Z6759,(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨(R u78 Z702 78),Z3645,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u27 Z1365 27),Z4536,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2228,(R Z5467 u86 86),Z2228,Z2228⟩,⟨(R u121 Z2945 121),(R (R (R (R Z7010 u6 6) u40 40) u46 46) u104 104),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3197,(R (R Z7299 u40 40) u104 104),(R u65 Z30 65)⟩,⟨Z830,Z4078,Z830,Z830⟩,⟨(R u78 Z1529 78),Z4698,(R u78 Z1529 78),(R u78 Z1529 78)⟩,⟨Z2420,Z5778,Z2420,Z2420⟩⟩,⟨⟨(R u72 Z332 72),(R Z3311 u120 120),(R (R (R Z7540 u40 40) u46 46) u104 104),(R u72 Z332 72)⟩,⟨Z1027,Z4288,Z1027,Z1027⟩,⟨Z1658,Z5029,Z1658,Z1658⟩,⟨Z2621,Z6406,Z2621,Z2621⟩⟩,⟨⟨Z560,Z3515,(R (R Z7775 u40 40) u104 104),Z560⟩,⟨Z1202,Z4438,Z1202,Z1202⟩,⟨(R u121 Z2102 121),Z5377,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R (R (R Z2802 u86 86) u102 102) u120 120),(R Z6853 u54 54),(R (R (R Z2802 u86 86) u102 102) u120 120),(R (R (R Z2802 u86 86) u102 102) u120 120)⟩⟩,⟨⟨(R u78 Z719 78),Z3752,(R u78 Z719 78),(R u78 Z719 78)⟩,⟨(R u91 Z1390 91),Z4568,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2245,Z5535,Z2245,Z2245⟩,⟨(R u121 Z2977 121),(R (R Z7045 u40 40) u104 104),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3233,(R (R Z7373 u40 40) u104 104),(R u65 Z69 65)⟩,⟨Z905,Z4110,Z905,Z905⟩,⟨(R u27 Z1565 27),Z4732,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2454,(R Z5843 u120 120),Z2454,Z2454⟩⟩,⟨⟨(R (R u72 Z401 72) u104 104),Z3339,(R Z7572 u46 46),(R (R u72 Z401 72) u104 104)⟩,⟨(R Z1063 u5 5),(R Z4324 u86 86),(R Z1063 u5 5),(R Z1063 u5 5)⟩,⟨Z1801,(R (R Z5218 u86 86) u120 120),Z1801,Z1801⟩,⟨Z2650,(R (R (R Z6605 u40 40) u46 46) u104 104),Z2650,Z2650⟩⟩,⟨⟨Z595,Z3568,(R (R (R Z7804 u40 40) u46 46) u104 104),Z595⟩,⟨Z1232,Z4470,Z1232,Z1232⟩,⟨Z2162,Z5405,Z2162,Z2162⟩,⟨(R Z2854 u120 120),(R (R Z6914 u6 6) u54 54),(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨Z746,Z3789,Z746,Z746⟩,⟨(R u91 Z1422 91),Z4600,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2264,Z5616,Z2264,Z2264⟩,⟨Z3069,(R (R Z7120 u40 40) u104 104),Z3069,Z3069⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3264,(R Z7431 u54 54),(R u65 Z129 65)⟩,⟨(R u27 Z941 27),Z4216,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1614,(R Z4953 u86 86),Z1614,Z1614⟩,⟨(R Z2485 u104 104),Z5978,(R Z2485 u104 104),(R Z2485 u104 104)⟩⟩,⟨⟨Z459,Z3415,Z7629,Z459⟩,⟨Z1151,(R Z4360 u86 86),Z1151,Z1151⟩,⟨(R u34 Z1834 34),Z5267,(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨Z2666,(R (R Z6662 u46 46) u54 54),Z2666,Z2666⟩⟩,⟨⟨Z617,Z3602,(R Z7827 u54 54),Z617⟩,⟨Z1330,Z4504,Z1330,Z1330⟩,⟨Z2203,(R Z5432 u86 86),Z2203,Z2203⟩,⟨(R u57 Z2924 57),(R Z6960 u6 6),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z774,Z3854,Z774,Z774⟩,⟨Z1461,Z4632,Z1461,Z1461⟩,⟨(R u101 Z2313 101),(R Z5668 u120 120),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3101,(R Z7182 u46 46),Z3101,Z3101⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),(R Z3181 u46 46),(R (R Z7265 u40 40) u104 104),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨(R u72 Z811 72),Z3884,(R u72 Z811 72),(R u72 Z811 72)⟩,⟨Z1505,Z4674,Z1505,Z1505⟩,⟨Z2401,Z5752,Z2401,Z2401⟩⟩,⟨⟨Z191,Z3284,(R Z7495 u46 46),Z191⟩,⟨Z1008,Z4262,Z1008,Z1008⟩,⟨Z1646,Z5012,Z1646,Z1646⟩,⟨Z2582,Z6179,Z2582,Z2582⟩⟩,⟨⟨(R u27 Z518 27),Z3470,(R (R Z7705 u40 40) u104 104),(R u27 Z518 27)⟩,⟨Z1188,Z4412,Z1188,Z1188⟩,⟨(R (R u101 Z1904 101) u102 102),Z5343,(R (R u101 Z1904 101) u102 102),(R (R u101 Z1904 101) u102 102)⟩,⟨(R Z2699 u120 120),(R (R Z6798 u40 40) u104 104),(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨(R u78 Z707 78),Z3710,(R u78 Z707 78),(R u78 Z707 78)⟩,⟨(R u27 Z1377 27),Z4544,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2232,(R Z5474 u86 86),Z2232,Z2232⟩,⟨(R u57 Z2949 57),(R (R (R Z7014 u6 6) u40 40) u104 104),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3202,(R Z7314 u46 46),(R u65 Z34 65)⟩,⟨(R u65 Z866 65),Z4086,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u78 Z1536 78),Z4708,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2426,(R Z5783 u120 120),Z2426,Z2426⟩⟩,⟨⟨Z352,(R Z3315 u120 120),(R (R Z7544 u40 40) u104 104),Z352⟩,⟨Z1031,(R Z4298 u120 120),Z1031,Z1031⟩,⟨(R u38 (R u34 Z1723 34) 38),Z5039,(R u38 (R u34 Z1723 34) 38),(R u38 (R u34 Z1723 34) 38)⟩,⟨Z2630,(R (R Z6464 u40 40) u104 104),Z2630,Z2630⟩⟩,⟨⟨Z576,Z3522,(R (R Z7784 u46 46) u54 54),Z576⟩,⟨Z1208,Z4446,Z1208,Z1208⟩,⟨Z2117,Z5381,Z2117,Z2117⟩,⟨Z2806,(R (R Z6859 u40 40) u104 104),Z2806,Z2806⟩⟩,⟨⟨(R u78 Z723 78),Z3757,(R u78 Z723 78),(R u78 Z723 78)⟩,⟨Z1394,(R Z4576 u120 120),Z1394,Z1394⟩,⟨Z2252,Z5550,Z2252,Z2252⟩,⟨(R u121 Z2981 121),Z7061,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3240,Z7378,(R u1 Z91 1)⟩,⟨Z913,Z4120,Z913,Z913⟩,⟨(R u27 Z1572 27),Z4926,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2462,(R Z5853 u120 120),Z2462,Z2462⟩⟩,⟨⟨(R (R u72 Z405 72) u104 104),Z3353,(R (R Z7597 u40 40) u104 104),(R (R u72 Z405 72) u104 104)⟩,⟨(R (R Z1068 u5 5) u53 53),(R Z4332 u86 86),(R (R Z1068 u5 5) u53 53),(R (R Z1068 u5 5) u53 53)⟩,⟨Z1814,(R Z5231 u120 120),Z1814,Z1814⟩,⟨Z2654,(R (R Z6610 u40 40) u104 104),Z2654,Z2654⟩⟩,⟨⟨Z605,Z3574,(R (R Z7808 u40 40) u104 104),Z605⟩,⟨(R (R Z1249 u86 86) u120 120),Z4478,(R (R Z1249 u86 86) u120 120),(R (R Z1249 u86 86) u120 120)⟩,⟨(R Z2167 u98 98),(R Z5414 u120 120),(R Z2167 u98 98),(R Z2167 u98 98)⟩,⟨Z2858,(R Z6931 u6 6),Z2858,Z2858⟩⟩,⟨⟨Z759,Z3821,Z759,Z759⟩,⟨(R u91 Z1426 91),(R Z4608 u120 120),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2268,Z5635,Z2268,Z2268⟩,⟨Z3076,(R (R Z7145 u40 40) u104 104),Z3076,Z3076⟩⟩⟩,⟨⟨⟨Z149,Z3268,Z7457,Z149⟩,⟨(R u91 Z967 91),Z4224,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1622,(R Z4959 u86 86),Z1622,Z1622⟩,⟨(R u57 Z2490 57),Z6016,(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨(R Z481 u14 14),Z3432,(R (R Z7660 u40 40) u104 104),(R Z481 u14 14)⟩,⟨Z1161,(R Z4368 u86 86),Z1161,Z1161⟩,⟨Z1854,Z5276,Z1854,Z1854⟩,⟨Z2671,Z6696,Z2671,Z2671⟩⟩,⟨⟨(R (R (R Z642 u5 5) u14 14) u45 45),Z3615,(R Z7838 u46 46),(R (R (R Z642 u5 5) u14 14) u45 45)⟩,⟨Z1347,Z4512,Z1347,Z1347⟩,⟨Z2211,(R Z5442 u86 86),Z2211,Z2211⟩,⟨(R u121 Z2932 121),(R Z6971 u6 6),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z783,Z3861,Z783,Z783⟩,⟨Z1475,Z4640,Z1475,Z1475⟩,⟨(R u101 Z2322 101),Z5716,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u57 Z3106 57),Z7197,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3186,(R (R (R Z7269 u40 40) u54 54) u104 104),(R u65 Z22 65)⟩,⟨(R u78 Z816 78),Z4054,(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1513,Z4682,Z1513,Z1513⟩,⟨Z2409,Z5767,Z2409,Z2409⟩⟩,⟨⟨(R u101 (R u65 Z239 65) 101),Z3294,(R Z7506 u46 46),(R u101 (R u65 Z239 65) 101)⟩,⟨Z1014,Z4272,Z1014,Z1014⟩,⟨Z1650,(R Z5017 u120 120),Z1650,Z1650⟩,⟨(R Z2591 u98 98),Z6219,(R Z2591 u98 98),(R Z2591 u98 98)⟩⟩,⟨⟨(R u91 Z544 91),Z3489,(R (R (R Z7709 u40 40) u54 54) u104 104),(R u91 Z544 91)⟩,⟨Z1194,Z4420,Z1194,Z1194⟩,⟨(R u101 Z1998 101),Z5357,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u101 Z2736 101),Z6806,(R u101 Z2736 101),(R u101 Z2736 101)⟩⟩,⟨⟨(R u78 Z711 78),Z3719,(R u78 Z711 78),(R u78 Z711 78)⟩,⟨(R u91 Z1381 91),Z4552,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2236,(R (R Z5490 u86 86) u120 120),Z2236,Z2236⟩,⟨(R u57 Z2953 57),(R (R (R Z7024 u6 6) u46 46) u54 54),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3206,Z7328,(R u1 Z43 1)⟩,⟨Z878,Z4094,Z878,Z878⟩,⟨(R u78 Z1545 78),(R Z4716 u120 120),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2431,Z5787,Z2431,Z2431⟩⟩,⟨⟨(R u72 Z384 72),Z3321,Z7550,(R u72 Z384 72)⟩,⟨Z1036,Z4306,Z1036,Z1036⟩,⟨(R u34 (R Z1736 u33 33) 34),Z5198,(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,⟨Z2641,(R (R Z6501 u40 40) u104 104),Z2641,Z2641⟩⟩,⟨⟨Z582,Z3540,(R Z7794 u54 54),Z582⟩,⟨Z1216,(R Z4454 u120 120),Z1216,Z1216⟩,⟨(R u34 Z2137 34),Z5390,(R u34 Z2137 34),(R u34 Z2137 34)⟩,⟨Z2824,(R Z6866 u54 54),Z2824,Z2824⟩⟩,⟨⟨Z728,Z3763,Z728,Z728⟩,⟨(R u27 Z1398 27),Z4584,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2256,(R Z5594 u120 120),Z2256,Z2256⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7083,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3251,(R (R Z7403 u40 40) u104 104),(R u1 Z101 1)⟩,⟨Z929,Z4198,Z929,Z929⟩,⟨(R u91 Z1586 91),Z4935,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2468,(R Z5863 u120 120),Z2468,Z2468⟩⟩,⟨⟨(R u1 Z415 1),Z3382,(R (R Z7607 u40 40) u104 104),(R u1 Z415 1)⟩,⟨(R Z1092 u86 86),(R Z4340 u86 86),(R Z1092 u86 86),(R Z1092 u86 86)⟩,⟨(R u34 Z1820 34),Z5246,(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨Z2658,(R (R (R Z6618 u40 40) u54 54) u104 104),Z2658,Z2658⟩⟩,⟨⟨Z609,Z3579,(R (R (R Z7812 u40 40) u54 54) u104 104),Z609⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4486,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2175,(R Z5419 u86 86),Z2175,Z2175⟩,⟨Z2877,(R (R (R Z6938 u6 6) u40 40) u104 104),Z2877,Z2877⟩⟩,⟨⟨Z764,Z3826,Z764,Z764⟩,⟨(R u91 Z1430 91),Z4616,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2272,(R Z5649 u120 120),Z2272,Z2272⟩,⟨Z3092,(R (R (R Z7149 u40 40) u54 54) u104 104),Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3272,(R (R Z7464 u40 40) u104 104),(R Z164 u8 8)⟩,⟨(R u91 Z977 91),Z4232,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1629,Z4970,Z1629,Z1629⟩,⟨(R u121 Z2529 121),(R Z6058 u6 6),(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨Z488,Z3437,(R (R (R Z7664 u40 40) u54 54) u104 104),Z488⟩,⟨Z1173,Z4378,Z1173,Z1173⟩,⟨(R (R Z1867 u98 98) u104 104),(R Z5309 u120 120),(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨Z2677,(R Z6727 u6 6),Z2677,Z2677⟩⟩,⟨⟨(R u78 Z650 78),Z3620,(R u78 Z650 78),(R u78 Z650 78)⟩,⟨Z1353,Z4520,Z1353,Z1353⟩,⟨Z2220,(R Z5452 u86 86),Z2220,Z2220⟩,⟨(R u121 Z2937 121),(R Z6985 u6 6),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R (R Z798 u8 8) u14 14),Z3866,(R (R Z798 u8 8) u14 14),(R (R Z798 u8 8) u14 14)⟩,⟨Z1482,Z4648,Z1482,Z1482⟩,⟨Z2361,Z5732,Z2361,Z2361⟩,⟨(R u121 Z3136 121),Z7210,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3193,(R Z7275 u54 54),(R u65 Z26 65)⟩,⟨(R u72 Z820 72),Z4070,(R u72 Z820 72),(R u72 Z820 72)⟩,⟨(R Z1523 u14 14),Z4690,(R Z1523 u14 14),(R Z1523 u14 14)⟩,⟨Z2414,Z5773,Z2414,Z2414⟩⟩,⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),Z3302,(R (R Z7531 u40 40) u104 104),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨Z1019,Z4280,Z1019,Z1019⟩,⟨Z1654,Z5021,Z1654,Z1654⟩,⟨Z2600,(R (R Z6320 u40 40) u104 104),Z2600,Z2600⟩⟩,⟨⟨(R u91 Z554 91),Z3508,(R (R (R Z7770 u40 40) u46 46) u104 104),(R u91 Z554 91)⟩,⟨Z1198,Z4430,Z1198,Z1198⟩,⟨(R u57 Z2067 57),Z5370,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u101 Z2745 101),(R Z6823 u46 46),(R u101 Z2745 101),(R u101 Z2745 101)⟩⟩,⟨⟨(R u78 Z715 78),Z3726,(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R u91 Z1385 91),Z4560,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2240,(R (R Z5505 u86 86) u120 120),Z2240,Z2240⟩,⟨(R u121 Z2973 121),(R Z7030 u6 6),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3210,Z7366,(R u65 Z63 65)⟩,⟨Z896,Z4102,Z896,Z896⟩,⟨(R u27 Z1558 27),Z4724,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2435,(R Z5798 u120 120),Z2435,Z2435⟩⟩,⟨⟨(R u72 Z391 72),Z3331,(R Z7558 u54 54),(R u72 Z391 72)⟩,⟨Z1040,(R Z4316 u86 86),Z1040,Z1040⟩,⟨(R (R Z1787 u33 33) u39 39),(R Z5210 u86 86),(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨Z2646,(R (R Z6572 u40 40) u104 104),Z2646,Z2646⟩⟩,⟨⟨Z589,Z3550,(R (R (R Z7800 u40 40) u54 54) u104 104),Z589⟩,⟨(R Z1224 u8 8),Z4462,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2150,Z5401,Z2150,Z2150⟩,⟨Z2845,(R (R (R Z6893 u6 6) u40 40) u104 104),Z2845,Z2845⟩⟩,⟨⟨Z734,Z3780,Z734,Z734⟩,⟨(R u27 Z1402 27),Z4592,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2260,(R Z5604 u120 120),Z2260,Z2260⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7092 u54 54),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3259,(R (R Z7415 u40 40) u104 104),(R u65 Z118 65)⟩,⟨Z933,Z4206,Z933,Z933⟩,⟨(R u91 Z1596 91),Z4943,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2477,(R Z5871 u120 120),Z2477,Z2477⟩⟩,⟨⟨(R u65 Z443 65),Z3388,(R (R Z7611 u40 40) u104 104),(R u65 Z443 65)⟩,⟨Z1097,(R Z4348 u86 86),Z1097,Z1097⟩,⟨Z1827,Z5257,Z1827,Z1827⟩,⟨Z2662,(R (R Z6628 u40 40) u104 104),Z2662,Z2662⟩⟩,⟨⟨Z613,Z3596,(R (R (R Z7816 u40 40) u54 54) u104 104),Z613⟩,⟨Z1319,Z4496,Z1319,Z1319⟩,⟨Z2197,(R Z5424 u86 86),Z2197,Z2197⟩,⟨(R (R Z2885 u40 40) u54 54),(R Z6948 u6 6),(R (R Z2885 u40 40) u54 54),(R (R Z2885 u40 40) u54 54)⟩⟩,⟨⟨Z770,Z3832,Z770,Z770⟩,⟨Z1450,Z4624,Z1450,Z1450⟩,⟨(R u101 Z2304 101),(R Z5659 u120 120),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3096,(R Z7155 u54 54),Z3096,Z3096⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3276,Z7469,(R u72 Z173 72)⟩,⟨Z985,Z4242,Z985,Z985⟩,⟨Z1635,Z4982,Z1635,Z1635⟩,⟨(R u34 Z2551 34),(R (R (R Z6071 u6 6) u40 40) u104 104),(R u34 Z2551 34),(R u34 Z2551 34)⟩⟩,⟨⟨(R u78 Z497 78),Z3446,(R Z7670 u54 54),(R u78 Z497 78)⟩,⟨Z1178,Z4388,Z1178,Z1178⟩,⟨(R u101 Z1895 101),(R Z5316 u86 86),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2687,Z6750,Z2687,Z2687⟩⟩,⟨⟨(R u78 Z698 78),Z3637,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1357,Z4528,Z1357,Z1357⟩,⟨Z2224,(R Z5462 u86 86),Z2224,Z2224⟩,⟨(R u121 Z2941 121),(R (R Z7003 u6 6) u46 46),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R (R Z803 u8 8) u14 14),Z3875,(R (R Z803 u8 8) u14 14),(R (R Z803 u8 8) u14 14)⟩,⟨Z1495,(R Z4658 u120 120),Z1495,Z1495⟩,⟨(R u78 Z2368 78),(R Z5739 u120 120),(R u78 Z2368 78),(R u78 Z2368 78)⟩,⟨(R u121 Z3143 121),(R Z7221 u46 46),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3158,(R (R Z7240 u40 40) u104 104),(R u1 Z9 1)⟩,⟨(R u72 Z808 72),Z3881,(R u72 Z808 72),(R u72 Z808 72)⟩,⟨Z1501,Z4668,Z1501,Z1501⟩,⟨Z2388,(R Z5749 u120 120),Z2388,Z2388⟩⟩,⟨⟨(R u72 Z185 72),Z3281,Z7489,(R u72 Z185 72)⟩,⟨Z1003,Z4252,Z1003,Z1003⟩,⟨Z1643,Z5003,Z1643,Z1643⟩,⟨Z2574,(R Z6098 u6 6),Z2574,Z2574⟩⟩,⟨⟨Z505,Z3465,(R Z7685 u54 54),Z505⟩,⟨Z1184,(R Z4406 u120 120),Z1184,Z1184⟩,⟨(R u101 Z1901 101),Z5333,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R Z2695 u120 120),Z6760,(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨(R u78 Z704 78),Z3649,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u27 Z1368 27),(R Z4538 u120 120),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2229,(R Z5468 u86 86),Z2229,Z2229⟩,⟨Z2946,(R (R (R Z7011 u6 6) u40 40) u104 104),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3198,Z7300,(R u65 Z31 65)⟩,⟨(R u1 Z836 1),Z4080,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨Z1530,Z4700,Z1530,Z1530⟩,⟨Z2421,(R Z5779 u120 120),Z2421,Z2421⟩⟩,⟨⟨(R u72 Z334 72),(R Z3312 u120 120),(R (R Z7541 u40 40) u104 104),(R u72 Z334 72)⟩,⟨Z1028,Z4290,Z1028,Z1028⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5033,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2623,(R (R Z6418 u40 40) u104 104),Z2623,Z2623⟩⟩,⟨⟨Z565,Z3517,(R Z7779 u54 54),Z565⟩,⟨Z1203,Z4440,Z1203,Z1203⟩,⟨(R u121 Z2106 121),(R Z5378 u120 120),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R (R (R Z2803 u86 86) u102 102) u120 120),(R (R Z6856 u40 40) u104 104),(R (R (R Z2803 u86 86) u102 102) u120 120),(R (R (R Z2803 u86 86) u102 102) u120 120)⟩⟩,⟨⟨(R u78 Z720 78),Z3753,(R u78 Z720 78),(R u78 Z720 78)⟩,⟨(R u91 Z1391 91),Z4570,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2249,(R Z5538 u120 120),Z2249,Z2249⟩,⟨(R u121 Z2978 121),(R Z7047 u46 46),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩⟩,⟨⟨⟨Z88,Z3234,(R (R (R Z7374 u40 40) u54 54) u104 104),Z88⟩,⟨Z906,Z4112,Z906,Z906⟩,⟨(R u27 Z1566 27),Z4921,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R (R Z2456 u40 40) u46 46),(R Z5847 u120 120),(R (R Z2456 u40 40) u46 46),(R (R Z2456 u40 40) u46 46)⟩⟩,⟨⟨(R (R u72 Z402 72) u104 104),Z3341,Z7573,(R (R u72 Z402 72) u104 104)⟩,⟨(R (R Z1065 u5 5) u53 53),(R Z4326 u86 86),(R (R Z1065 u5 5) u53 53),(R (R Z1065 u5 5) u53 53)⟩,⟨Z1808,(R Z5220 u86 86),Z1808,Z1808⟩,⟨Z2651,(R (R (R Z6606 u40 40) u46 46) u104 104),Z2651,Z2651⟩⟩,⟨⟨Z596,Z3569,(R (R (R (R Z7805 u40 40) u46 46) u54 54) u104 104),Z596⟩,⟨(R u72 Z1233 72),Z4472,(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨(R Z2164 u98 98),(R Z5408 u120 120),(R Z2164 u98 98),(R Z2164 u98 98)⟩,⟨(R Z2855 u120 120),(R Z6918 u6 6),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨Z748,Z3794,Z748,Z748⟩,⟨(R u91 Z1423 91),Z4602,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2265,Z5619,Z2265,Z2265⟩,⟨Z3073,Z7123,Z3073,Z3073⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3265,(R (R Z7436 u40 40) u104 104),(R u65 Z130 65)⟩,⟨(R u27 Z945 27),Z4218,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1616,(R Z4954 u86 86),Z1616,Z1616⟩,⟨(R Z2486 u104 104),Z5986,(R Z2486 u104 104),(R Z2486 u104 104)⟩⟩,⟨⟨Z462,Z3417,(R Z7630 u54 54),Z462⟩,⟨Z1152,(R Z4362 u86 86),Z1152,Z1152⟩,⟨Z1838,Z5270,Z1838,Z1838⟩,⟨Z2667,(R Z6677 u54 54),Z2667,Z2667⟩⟩,⟨⟨Z618,Z3603,(R Z7830 u54 54),Z618⟩,⟨Z1331,Z4506,Z1331,Z1331⟩,⟨Z2205,(R Z5433 u86 86),Z2205,Z2205⟩,⟨(R u57 Z2929 57),(R (R (R Z6963 u6 6) u40 40) u104 104),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z775,Z3858,Z775,Z775⟩,⟨Z1467,(R Z4634 u120 120),Z1467,Z1467⟩,⟨(R u101 Z2316 101),Z5671,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3102,Z7184,Z3102,Z3102⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3182 u46 46) u54 54),(R (R (R Z7266 u40 40) u46 46) u104 104),(R u65 Z19 65)⟩,⟨(R u72 Z812 72),Z3885,(R u72 Z812 72),(R u72 Z812 72)⟩,⟨Z1507,Z4676,Z1507,Z1507⟩,⟨(R (R Z2404 u39 39) u45 45),Z5760,(R (R Z2404 u39 39) u45 45),(R (R Z2404 u39 39) u45 45)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3289,(R Z7498 u54 54),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1011,Z4264,Z1011,Z1011⟩,⟨Z1647,Z5013,Z1647,Z1647⟩,⟨Z2585,(R (R Z6202 u40 40) u104 104),Z2585,Z2585⟩⟩,⟨⟨(R u27 Z522 27),Z3471,(R (R (R Z7706 u40 40) u46 46) u104 104),(R u27 Z522 27)⟩,⟨Z1189,Z4414,Z1189,Z1189⟩,⟨(R u101 Z1995 101),Z5350,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u101 Z2729 101),(R Z6800 u46 46),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u78 Z708 78),Z3713,(R u78 Z708 78),(R u78 Z708 78)⟩,⟨(R u91 Z1378 91),Z4546,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2233,(R Z5478 u86 86),Z2233,Z2233⟩,⟨(R u57 Z2950 57),(R (R (R Z7015 u6 6) u40 40) u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3203,Z7315,(R u1 Z37 1)⟩,⟨(R u65 Z868 65),Z4088,(R u65 Z868 65),(R u65 Z868 65)⟩,⟨(R u78 Z1538 78),(R Z4710 u120 120),(R u78 Z1538 78),(R u78 Z1538 78)⟩,⟨Z2427,(R Z5784 u120 120),Z2427,Z2427⟩⟩,⟨⟨(R u72 Z380 72),(R Z3316 u120 120),(R (R Z7545 u40 40) u104 104),(R u72 Z380 72)⟩,⟨Z1033,(R Z4300 u120 120),Z1033,Z1033⟩,⟨(R u38 (R u34 Z1724 34) 38),Z5041,(R u38 (R u34 Z1724 34) 38),(R u38 (R u34 Z1724 34) 38)⟩,⟨Z2632,Z6480,Z2632,Z2632⟩⟩,⟨⟨Z577,Z3524,(R Z7786 u46 46),Z577⟩,⟨Z1210,Z4448,Z1210,Z1210⟩,⟨(R u34 Z2119 34),Z5382,(R u34 Z2119 34),(R u34 Z2119 34)⟩,⟨Z2811,(R (R (R Z6860 u40 40) u54 54) u104 104),Z2811,Z2811⟩⟩,⟨⟨Z724,Z3758,Z724,Z724⟩,⟨(R u27 Z1395 27),Z4578,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2253,Z5571,Z2253,Z2253⟩,⟨(R u121 Z2982 121),(R (R Z7074 u40 40) u104 104),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3245,(R (R Z7385 u46 46) u54 54),(R u1 Z92 1)⟩,⟨Z918,Z4190,Z918,Z918⟩,⟨(R u91 Z1580 91),Z4930,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2464,Z5854,Z2464,Z2464⟩⟩,⟨⟨Z406,Z3355,Z7601,Z406⟩,⟨Z1083,(R Z4334 u86 86),Z1083,Z1083⟩,⟨Z1815,Z5234,Z1815,Z1815⟩,⟨Z2655,(R (R Z6612 u40 40) u104 104),Z2655,Z2655⟩⟩,⟨⟨Z606,Z3575,(R (R (R Z7809 u40 40) u54 54) u104 104),Z606⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4480,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2168 u98 98),Z5415,(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨Z2864,(R Z6934 u6 6),Z2864,Z2864⟩⟩,⟨⟨Z760,Z3823,Z760,Z760⟩,⟨(R u91 Z1427 91),Z4610,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2269,Z5637,Z2269,Z2269⟩,⟨Z3077,(R (R (R Z7146 u40 40) u46 46) u104 104),Z3077,Z3077⟩⟩⟩,⟨⟨⟨Z161,Z3269,(R (R Z7461 u40 40) u104 104),Z161⟩,⟨(R u91 Z970 91),Z4226,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1626,(R Z4963 u86 86),Z1626,Z1626⟩,⟨(R u121 Z2516 121),Z6026,(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨(R Z482 u14 14),Z3433,(R (R (R Z7661 u40 40) u46 46) u104 104),(R Z482 u14 14)⟩,⟨Z1164,Z4370,Z1164,Z1164⟩,⟨Z1864,(R Z5294 u120 120),Z1864,Z1864⟩,⟨Z2673,(R Z6714 u6 6),Z2673,Z2673⟩⟩,⟨⟨(R (R (R Z643 u5 5) u14 14) u45 45),Z3616,(R (R Z7840 u46 46) u54 54),(R (R (R Z643 u5 5) u14 14) u45 45)⟩,⟨Z1349,Z4514,Z1349,Z1349⟩,⟨Z2214,(R Z5443 u86 86),Z2214,Z2214⟩,⟨(R u121 Z2933 121),(R (R (R Z6974 u6 6) u40 40) u104 104),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z784,Z3862,Z784,Z784⟩,⟨Z1476,Z4642,Z1476,Z1476⟩,⟨Z2325,Z5718,Z2325,Z2325⟩,⟨(R u57 Z3112 57),(R (R Z7207 u40 40) u104 104),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3187,(R (R Z7270 u40 40) u104 104),(R u65 Z23 65)⟩,⟨(R u78 (R u72 Z817 72) 78),Z4060,(R u78 (R u72 Z817 72) 78),(R u78 (R u72 Z817 72) 78)⟩,⟨Z1515,Z4684,Z1515,Z1515⟩,⟨Z2411,Z5769,Z2411,Z2411⟩⟩,⟨⟨(R u78 (R u72 Z284 72) 78),Z3296,(R Z7509 u54 54),(R u78 (R u72 Z284 72) 78)⟩,⟨Z1015,Z4274,Z1015,Z1015⟩,⟨Z1651,Z5018,Z1651,Z1651⟩,⟨(R Z2592 u98 98),(R (R Z6262 u40 40) u104 104),(R Z2592 u98 98),(R Z2592 u98 98)⟩⟩,⟨⟨(R u91 Z546 91),Z3491,(R (R Z7710 u40 40) u104 104),(R u91 Z546 91)⟩,⟨Z1195,Z4424,Z1195,Z1195⟩,⟨(R u101 Z1999 101),Z5363,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u101 Z2738 101),(R (R Z6810 u40 40) u104 104),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u78 Z712 78),Z3721,(R u78 Z712 78),(R u78 Z712 78)⟩,⟨(R u91 Z1382 91),Z4554,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2237,(R Z5491 u86 86),Z2237,Z2237⟩,⟨(R u57 Z2954 57),(R (R Z7025 u6 6) u46 46),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3207,(R (R Z7335 u40 40) u104 104),(R u34 (R u1 Z44 1) 34)⟩,⟨Z883,Z4096,Z883,Z883⟩,⟨(R Z1548 u86 86),(R Z4718 u120 120),(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨Z2432,Z5788,Z2432,Z2432⟩⟩,⟨⟨(R u72 Z385 72),Z3323,(R Z7553 u46 46),(R u72 Z385 72)⟩,⟨Z1037,Z4308,Z1037,Z1037⟩,⟨Z1765,Z5201,Z1765,Z1765⟩,⟨Z2642,(R (R Z6503 u40 40) u104 104),Z2642,Z2642⟩⟩,⟨⟨Z583,Z3545,(R (R (R Z7797 u40 40) u46 46) u104 104),Z583⟩,⟨Z1219,(R Z4456 u120 120),Z1219,Z1219⟩,⟨(R Z2140 u46 46),Z5394,(R Z2140 u46 46),(R Z2140 u46 46)⟩,⟨(R (R Z2829 u39 39) u53 53),(R Z6870 u46 46),(R (R Z2829 u39 39) u53 53),(R (R Z2829 u39 39) u53 53)⟩⟩,⟨⟨Z729,Z3764,Z729,Z729⟩,⟨(R u27 Z1399 27),Z4586,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2257,Z5596,Z2257,Z2257⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7087 u40 40) u104 104),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3252,Z7406,(R u65 Z115 65)⟩,⟨(R Z930 u86 86),Z4200,(R Z930 u86 86),(R Z930 u86 86)⟩,⟨(R u91 Z1590 91),(R Z4937 u86 86),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2471,(R Z5865 u120 120),Z2471,Z2471⟩⟩,⟨⟨(R u65 Z434 65),Z3384,(R (R Z7608 u40 40) u104 104),(R u65 Z434 65)⟩,⟨(R Z1093 u86 86),(R Z4342 u86 86),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨(R u34 Z1821 34),Z5247,(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨Z2659,(R (R Z6621 u40 40) u104 104),Z2659,Z2659⟩⟩,⟨⟨Z610,Z3589,(R (R Z7813 u40 40) u104 104),Z610⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4488,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2193,(R Z5420 u86 86),Z2193,Z2193⟩,⟨(R (R Z2880 u40 40) u54 54),(R (R Z6943 u6 6) u54 54),(R (R Z2880 u40 40) u54 54),(R (R Z2880 u40 40) u54 54)⟩⟩,⟨⟨Z765,Z3828,Z765,Z765⟩,⟨Z1446,Z4618,Z1446,Z1446⟩,⟨Z2273,Z5651,Z2273,Z2273⟩,⟨Z3093,(R (R Z7150 u40 40) u104 104),Z3093,Z3093⟩⟩⟩,⟨⟨⟨Z165,Z3273,(R (R (R Z7465 u40 40) u54 54) u104 104),Z165⟩,⟨(R u91 Z979 91),Z4234,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1630,Z4972,Z1630,Z1630⟩,⟨(R u121 Z2532 121),(R Z6066 u6 6),(R u121 Z2532 121),(R u121 Z2532 121)⟩⟩,⟨⟨(R u78 Z491 78),Z3441,(R (R Z7665 u40 40) u104 104),(R u78 Z491 78)⟩,⟨Z1175,Z4380,Z1175,Z1175⟩,⟨(R Z1868 u98 98),Z5312,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨Z2681,Z6731,Z2681,Z2681⟩⟩,⟨⟨(R u78 Z654 78),Z3632,(R u78 Z654 78),(R u78 Z654 78)⟩,⟨Z1354,Z4522,Z1354,Z1354⟩,⟨Z2221,(R Z5454 u86 86),Z2221,Z2221⟩,⟨(R u121 Z2938 121),(R (R Z6989 u6 6) u54 54),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R (R Z799 u8 8) u14 14),Z3868,(R (R Z799 u8 8) u14 14),(R (R Z799 u8 8) u14 14)⟩,⟨Z1487,Z4650,Z1487,Z1487⟩,⟨(R u78 Z2362 78),(R Z5734 u120 120),(R u78 Z2362 78),(R u78 Z2362 78)⟩,⟨(R u121 Z3137 121),Z7211,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3194,(R Z7279 u46 46),(R u65 Z27 65)⟩,⟨(R u72 Z821 72),Z4072,(R u72 Z821 72),(R u72 Z821 72)⟩,⟨(R Z1524 u14 14),Z4692,(R Z1524 u14 14),(R Z1524 u14 14)⟩,⟨Z2415,Z5774,Z2415,Z2415⟩⟩,⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),Z3303,Z7532,(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨Z1022,Z4282,Z1022,Z1022⟩,⟨Z1655,Z5022,Z1655,Z1655⟩,⟨Z2606,Z6336,Z2606,Z2606⟩⟩,⟨⟨(R u91 Z555 91),Z3509,(R (R Z7771 u40 40) u104 104),(R u91 Z555 91)⟩,⟨Z1199,Z4432,Z1199,Z1199⟩,⟨(R u121 Z2093 121),Z5372,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u101 Z2746 101),(R (R Z6831 u40 40) u104 104),(R u101 Z2746 101),(R u101 Z2746 101)⟩⟩,⟨⟨(R u78 Z716 78),Z3727,(R u78 Z716 78),(R u78 Z716 78)⟩,⟨(R u91 Z1387 91),Z4562,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2241,(R Z5507 u86 86),Z2241,Z2241⟩,⟨(R u121 Z2974 121),(R (R Z7034 u6 6) u54 54),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3211,(R (R Z7370 u40 40) u104 104),(R u65 Z64 65)⟩,⟨Z898,Z4104,Z898,Z898⟩,⟨(R u27 Z1559 27),Z4726,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2441,Z5799,Z2441,Z2441⟩⟩,⟨⟨(R u72 Z393 72),Z3333,Z7559,(R u72 Z393 72)⟩,⟨Z1041,(R Z4318 u86 86),Z1041,Z1041⟩,⟨(R (R Z1788 u33 33) u39 39),(R Z5211 u86 86),(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨Z2647,Z6588,Z2647,Z2647⟩⟩,⟨⟨Z590,Z3563,(R (R Z7801 u40 40) u104 104),Z590⟩,⟨(R Z1225 u8 8),Z4464,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2155,Z5402,Z2155,Z2155⟩,⟨Z2847,(R (R Z6898 u6 6) u54 54),Z2847,Z2847⟩⟩,⟨⟨Z737,Z3784,Z737,Z737⟩,⟨(R u27 Z1403 27),Z4594,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2261,Z5606,Z2261,Z2261⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7099 u40 40) u104 104),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3260,Z7418,(R u65 Z125 65)⟩,⟨(R Z934 u86 86),Z4208,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R u91 Z1597 91),Z4945,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2480,Z5872,Z2480,Z2480⟩⟩,⟨⟨(R u65 Z447 65),Z3390,(R Z7615 u54 54),(R u65 Z447 65)⟩,⟨Z1100,(R (R Z4354 u86 86) u120 120),Z1100,Z1100⟩,⟨Z1828,Z5258,Z1828,Z1828⟩,⟨Z2663,(R Z6630 u46 46),Z2663,Z2663⟩⟩,⟨⟨Z614,Z3598,(R (R Z7817 u40 40) u104 104),Z614⟩,⟨Z1324,(R Z4498 u120 120),Z1324,Z1324⟩,⟨Z2198,(R Z5425 u86 86),Z2198,Z2198⟩,⟨(R u57 Z2915 57),(R (R (R Z6951 u6 6) u40 40) u104 104),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z771,Z3833,Z771,Z771⟩,⟨Z1455,Z4626,Z1455,Z1455⟩,⟨(R u101 Z2307 101),Z5660,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3098,(R (R Z7160 u46 46) u54 54),Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),Z3277,(R Z7471 u54 54),(R u72 Z174 72)⟩,⟨Z989,Z4244,Z989,Z989⟩,⟨Z1636,Z4984,Z1636,Z1636⟩,⟨(R u34 Z2557 34),(R (R (R Z6072 u6 6) u40 40) u104 104),(R u34 Z2557 34),(R u34 Z2557 34)⟩⟩,⟨⟨(R u78 Z498 78),Z3447,(R Z7674 u46 46),(R u78 Z498 78)⟩,⟨Z1180,Z4390,Z1180,Z1180⟩,⟨(R u101 Z1896 101),(R Z5317 u86 86),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2688,Z6755,Z2688,Z2688⟩⟩,⟨⟨(R u78 Z699 78),Z3639,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1358,Z4530,Z1358,Z1358⟩,⟨Z2225,(R Z5463 u86 86),Z2225,Z2225⟩,⟨(R u121 Z2942 121),(R Z7005 u6 6),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u78 Z804 78),Z3876,(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1496,(R Z4660 u120 120),Z1496,Z1496⟩,⟨(R u78 Z2371 78),Z5740,(R u78 Z2371 78),(R u78 Z2371 78)⟩,⟨(R u121 Z3144 121),Z7223,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43034 ok43034)
