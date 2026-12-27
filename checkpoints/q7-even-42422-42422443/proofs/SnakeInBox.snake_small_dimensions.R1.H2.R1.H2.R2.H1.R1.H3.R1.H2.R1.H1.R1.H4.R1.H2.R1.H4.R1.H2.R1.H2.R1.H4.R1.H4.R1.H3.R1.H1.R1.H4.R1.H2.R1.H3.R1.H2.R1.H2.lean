import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1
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
private def s30012 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244315) (lf 57349) (lf 57349)) (node (lf 12148056197) (lf 1144021519816441908) (lf 12148056197) (lf 12148056197)) (node (lf 97926681115941660810297348) (lf 16577232932) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 13282160192310947151912) (lf 8191147086930162090010) (lf 13282160192310947151912) (lf 13282160192310947151912))) (node (node (lf 1171471) (lf 3211601) (lf 1171471) (lf 1171471)) (node (lf 35737416622121) (lf 1117010368419266646) (lf 35737416622121) (lf 35737416622121)) (node (lf 14027448519) (lf 1071971072536854608) (lf 14027448519) (lf 14027448519)) (lf 62129856716849)) (node (node (lf 1261038683667218452) (lf 3359103) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 1515577) (lf 8486529180390187106332) (lf 1515577) (lf 1515577)) (node (lf 2040009) (lf 108862657576996) (lf 2040009) (lf 2040009)) (lf 991351)) (node (node (lf 86440483642843358226989070) (lf 878304192522305566) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 139100905971869) (lf 8855274923874838855732) (lf 139100905971869) (lf 139100905971869)) (node (lf 14832771233) (lf 6936642382528994508814) (lf 14832771233) (lf 14832771233)) (lf 9445881521099734106334))) (node (node (node (lf 1335431) (lf 3195179) (lf 1335431) (lf 1335431)) (node (lf 3288670245) (lf 900825487919087680) (lf 3288670245) (lf 3288670245)) (node (lf 5436416069) (lf 14765416540) (lf 5436416069) (lf 5436416069)) (node (lf 68727060930661) (lf 891800691847757856) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1812111379) (lf 3244381) (lf 1812111379) (lf 1812111379)) (node (lf 132504104607919) (lf 1117019164512288870) (lf 132504104607919) (lf 132504104607919)) (node (lf 1080978823360118984) (lf 120955809267726) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 132507191877809)) (node (node (lf 32437673631771) (lf 878304192119652376) (lf 32437673631771) (lf 32437673631771)) (node (lf 12953526425) (lf 8855464062964560855070) (lf 12953526425) (lf 12953526425)) (node (lf 14832853147) (lf 17180917802) (lf 14832853147) (lf 14832853147)) (lf 8389615723)) (node (node (lf 8191075032088930599054) (lf 1116999920575774750) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12953575583) (lf 9150666030031676768320) (lf 12953575583) (lf 12953575583)) (node (lf 7315693637) (lf 738668408778031118) (lf 7315693637) (lf 7315693637)) (lf 14167680482238421467248))) (node (node (node (lf 1105927) (lf 3506487) (lf 1105927) (lf 1105927)) (node (lf 12685025445) (lf 954873085252239432) (lf 12685025445) (lf 12685025445)) (node (lf 1695939) (lf 1062947927880466446) (lf 1695939) (lf 1695939)) (node (lf 16980484301) (lf 130849266237482) (lf 16980484301) (lf 16980484301))) (node (node (lf 99516071190675) (lf 3309929) (lf 99516071190675) (lf 99516071190675)) (node (lf 64324987297813) (lf 1144052853146370172) (lf 64324987297813) (lf 64324987297813)) (node (lf 12544308434414017740820) (lf 129752305074196) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 2007219)) (node (node (lf 33537319477275) (lf 1144021517937393688) (lf 33537319477275) (lf 33537319477275)) (node (lf 9224227824150620029082) (lf 8855274917277769089064) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16980353237) (lf 130854501072956) (lf 16980353237) (lf 16980353237)) (lf 70926889558125)) (node (node (lf 88521357631641) (lf 878300895061114926) (lf 88521357631641) (lf 88521357631641)) (node (lf 96718788228421268288241712) (lf 9298239987019668127816) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 6913024039) (lf 8781641049076476379150) (lf 6913024039) (lf 6913024039)) (lf 17249018097))) (node (node (node (lf 13490266247) (lf 3227973) (lf 13490266247) (lf 13490266247)) (node (lf 91277957943850287122169894) (lf 1026937272601968724) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 7315628109) (lf 98418102403120) (lf 7315628109) (lf 7315628109)) (node (lf 9372026984762366017742) (lf 990895278289092668) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 5838659603) (lf 3391859) (lf 5838659603) (lf 5838659603)) (node (lf 93696104730989123072213014) (lf 8855193845887406506012) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14967038103) (lf 90170691190816) (lf 14967038103) (lf 14967038103)) (lf 8389566549)) (node (node (lf 121506572230805) (lf 1026906486276390940) (lf 121506572230805) (lf 121506572230805)) (node (lf 106115557187765) (lf 8486367060699206123566) (lf 106115557187765) (lf 106115557187765)) (node (lf 140202699579551) (lf 122059750096976) (lf 140202699579551) (lf 140202699579551)) (lf 9445872513900345131228)) (node (node (lf 1351717) (lf 1144021519413788718) (lf 1351717) (lf 1351717)) (node (lf 9445602264933595545760) (lf 9372063014101892137072) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7584145481) (lf 846758098370002964) (lf 7584145481) (lf 7584145481)) (lf 3211535)))) (node (node (node (node (lf 286727) (lf 3391773) (lf 286727) (lf 286727)) (node (lf 1368103) (lf 954870335869190202) (lf 1368103) (lf 1368103)) (node (lf 98531217821735768226848834) (lf 16577331248) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7315742763) (lf 8117504225823265783834) (lf 7315742763) (lf 7315742763))) (node (node (lf 783713206178758790) (lf 3277139) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 62126769446959) (lf 1035953267949748324) (lf 62126769446959) (lf 62126769446959)) (node (lf 16040714439) (lf 1112519965682810988) (lf 16040714439) (lf 16040714439)) (lf 70926084186193)) (node (node (lf 10805780631) (lf 3473791) (lf 10805780631) (lf 10805780631)) (node (lf 8120639541) (lf 9371972895929856196636) (lf 8120639541) (lf 8120639541)) (node (lf 1117010369560772760) (lf 129753378816036) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 2040055)) (node (node (lf 88521357615247) (lf 900827138461597726) (lf 88521357615247) (lf 88521357615247)) (node (lf 4362592315) (lf 9371846808334429126708) (lf 4362592315) (lf 4362592315)) (node (lf 2105505) (lf 6936669404126758780942) (lf 2105505) (lf 2105505)) (lf 9408965512754617893054))) (node (node (node (lf 1597579) (lf 3440943) (lf 1597579) (lf 1597579)) (node (lf 11342766245) (lf 963877535526600768) (lf 11342766245) (lf 11342766245)) (node (lf 647245) (lf 15838576691) (lf 647245) (lf 647245)) (node (lf 13429788193594314408012) (lf 7674737335355692335136) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 10403094675) (lf 3162463) (lf 10403094675) (lf 10403094675)) (node (lf 132504104607913) (lf 1117024662070427760) (lf 132504104607913) (lf 132504104607913)) (node (lf 102157552558725185994768402) (lf 140747018862606) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 1153054011731837136)) (node (node (lf 85232590957988797898440714) (lf 954870333587488792) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 16711622809) (lf 6641611585233067819048) (lf 16711622809) (lf 16711622809)) (node (lf 14698569883) (lf 114361021104176) (lf 14698569883) (lf 14698569883)) (lf 16980599019)) (node (node (lf 8191210140077751713934) (lf 1144021518340046878) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17114325179) (lf 9372062987713613070400) (lf 17114325179) (lf 17114325179)) (node (lf 59930162274341) (lf 936826793187688462) (lf 59930162274341) (lf 59930162274341)) (lf 141304359002353))) (node (node (node (lf 4764917767) (lf 3440955) (lf 4764917767) (lf 4764917767)) (node (lf 12617908388) (lf 1035937874786959432) (lf 12617908388) (lf 12617908388)) (node (lf 1794243) (lf 135799618699284) (lf 1794243) (lf 1794243)) (node (lf 62129856897071) (lf 936845484885573680) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 99516071190661) (lf 3260781) (lf 99516071190661) (lf 99516071190661)) (node (lf 103916265447573) (lf 6420223625954293252120) (lf 103916265447573) (lf 103916265447573)) (node (lf 14832803989) (lf 90170288537626) (lf 14832803989) (lf 14832803989)) (lf 2023603)) (node (node (lf 51131384569883) (lf 783712106397941788) (lf 51131384569883) (lf 51131384569883)) (node (lf 35738222026805) (lf 8855337967672552390696) (lf 35738222026805) (lf 35738222026805)) (node (lf 1826911) (lf 14764703812) (lf 1826911) (lf 1826911)) (lf 68726792364093)) (node (node (lf 12953329823) (lf 900815592314437678) (lf 12953329823) (lf 12953329823)) (node (lf 96718788228420168508112928) (lf 9372026969911710318676) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 131407143526567) (lf 6936669407425293664276) (lf 131407143526567) (lf 131407143526567)) (lf 9482770506747171700928))) (node (node (node (lf 92369178378372) (lf 3162439) (lf 92369178378372) (lf 92369178378372)) (node (lf 105015240155279) (lf 1080980471888609364) (lf 105015240155279) (lf 105015240155279)) (node (lf 129757137731789) (lf 990890336124108848) (lf 129757137731789) (lf 129757137731789)) (node (lf 9372026984762097385646) (lf 1062963868517138500) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 10671562903) (lf 3375481) (lf 10671562903) (lf 10671562903)) (node (lf 1515671) (lf 7084360458003596869660) (lf 1515671) (lf 1515671)) (node (lf 16711868629) (lf 10737975328) (lf 16711868629) (lf 16711868629)) (lf 7852433461)) (node (node (lf 121508719730837) (lf 1080971123422527516) (lf 121508719730837) (lf 121508719730837)) (node (lf 139100906021045) (lf 9150485876150976970798) (lf 139100906021045) (lf 139100906021045)) (node (lf 17248805085) (lf 122060555403356) (lf 17248805085) (lf 17248805085)) (lf 9445872510601273245884)) (node (node (lf 10773348927598900822020) (lf 900827139937992756) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1597507) (lf 16577052686) (lf 1597507) (lf 1597507)) (node (lf 6912811049) (lf 1062930883168206868) (lf 6912811049) (lf 6912811049)) (lf 3440913)))) (node (node (node (node (lf 548899) (lf 3178789) (lf 548899) (lf 548899)) (node (lf 11745435815) (lf 1035935129162006586) (lf 11745435815) (lf 11745435815)) (node (lf 7896134315035445444742) (lf 2023492) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7181459499) (lf 1153009474127347744) (lf 7181459499) (lf 7181459499))) (node (node (lf 7600842271574514024582) (lf 3539285) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 7583703081) (lf 1117018061242564708) (lf 7583703081) (lf 7583703081)) (node (lf 16040714383) (lf 87970459942926) (lf 16040714383) (lf 16040714383)) (lf 8657969201)) (node (node (lf 10805780629) (lf 125353654517827) (lf 10805780629) (lf 10805780629)) (node (lf 3825541145) (lf 9298239962830412316700) (lf 3825541145) (lf 3825541145)) (node (lf 8255152219) (lf 12616957994) (lf 8255152219) (lf 8255152219)) (lf 2039929)) (node (node (lf 105014166282383) (lf 963877533244899358) (lf 105014166282383) (lf 105014166282383)) (node (lf 4228341807) (lf 9371846811632964010042) (lf 4228341807) (lf 4228341807)) (node (lf 7181475939) (lf 720654008523685902) (lf 7181475939) (lf 7181475939)) (lf 70927023841345))) (node (node (node (lf 7158066364012550996100) (lf 3391797) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12416524453) (lf 1080969473014235200) (lf 12416524453) (lf 12416524453)) (node (lf 876611) (lf 15972810803) (lf 876611) (lf 876611)) (node (lf 16980484331) (lf 8781713116566119088160) (lf 16980484331) (lf 16980484331))) (node (node (lf 7748434236364146507923) (lf 3293535) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 417827) (lf 1144046255204073483) (lf 417827) (lf 417827)) (node (lf 14698569875) (lf 9932455956) (lf 14698569875) (lf 14698569875)) (lf 1153054011731607728)) (node (node (lf 120407194820755) (lf 1035935126880305176) (lf 120407194820755) (lf 120407194820755)) (node (lf 33539064422427) (lf 7822203205952626606120) (lf 33539064422427) (lf 33539064422427)) (node (lf 68725718605909) (lf 130853695766576) (lf 68725718605909) (lf 68725718605909)) (lf 17114816731)) (node (node (lf 35736342749213) (lf 954870334661230632) (lf 35736342749213) (lf 35736342749213)) (node (lf 9371810785588751483038) (lf 8486529204579442917448) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 134706081079461) (lf 8191147080333092323342) (lf 134706081079461) (lf 134706081079461)) (lf 141304358969537))) (node (node (node (lf 1368199) (lf 3350935) (lf 1368199) (lf 1368199)) (node (lf 129754989985956) (lf 1117002668079775816) (lf 129754989985956) (lf 129754989985956)) (node (lf 1925259) (lf 806241101328810020) (lf 1925259) (lf 1925259)) (node (lf 110620845065368920025317422) (lf 7674737344151785357360) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 7822230220957885309074) (lf 3211631) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 6936804533563976614036) (lf 9150666008041444212760) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 52232641470535) (lf 10335322138) (lf 52232641470535) (lf 52232641470535)) (lf 1859763)) (node (node (lf 51131384569877) (lf 864776899690758172) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723570860085) (lf 8855464068462118993960) (lf 68723570860085) (lf 68723570860085)) (node (lf 12913148743045081579550) (lf 17180917828) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 139105067180253)) (node (node (lf 12953329817) (lf 1026927929101942830) (lf 12953329817) (lf 12953329817)) (node (lf 106115691323553) (lf 8855473108646722584676) (lf 106115691323553) (lf 106115691323553)) (node (lf 1108012517094375590) (lf 8781343814799604269076) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3293443))) (node (node (node (lf 109962438312070) (lf 3293511) (lf 109962438312070) (lf 109962438312070)) (node (lf 131404458745999) (lf 1144030862913814612) (lf 131404458745999) (lf 131404458745999)) (node (lf 7449747535) (lf 108863664209988) (lf 7449747535) (lf 7449747535)) (node (lf 70926084202605) (lf 1153051255569743940) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 10671546503) (lf 3539321) (lf 10671546503) (lf 10671546503)) (node (lf 1466519) (lf 9297996768450533867548) (lf 1466519) (lf 1466519)) (node (lf 1761433) (lf 122056528871456) (lf 1761433) (lf 1761433)) (lf 16712114357)) (node (node (lf 990895282651873428) (lf 1144000076588236828) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12953559221) (lf 9150611976940543574062) (lf 12953559221) (lf 12953559221)) (node (lf 1826977) (lf 129757271130206) (lf 1826977) (lf 1826977)) (lf 115457138711704186634747966)) (node (node (lf 125905424130211) (lf 1035935128759353396) (lf 125905424130211) (lf 125905424130211)) (node (lf 811075) (lf 16577101844) (lf 811075) (lf 811075)) (node (lf 8121000009) (lf 8191291198819703324692) (lf 8121000009) (lf 8121000009)) (lf 3227927)))) (node (node (node (node (lf 1204357) (lf 3326245) (lf 1204357) (lf 1204357)) (node (lf 15503581351) (lf 1116999922454822970) (lf 15503581351) (lf 15503581351)) (node (lf 1646665) (lf 13959299123) (lf 1646665) (lf 1646665)) (node (lf 16846266603) (lf 8707655924293503942688) (lf 16846266603) (lf 16846266603))) (node (node (lf 5436219425) (lf 3490135) (lf 5436219425) (lf 5436219425)) (node (lf 12953460911) (lf 1144039659006836836) (lf 12953460911) (lf 12953460911)) (node (lf 7583965257) (lf 103363622961166) (lf 7583965257) (lf 7583965257)) (lf 132507192107217)) (node (node (lf 12416458905) (lf 878288798956634136) (lf 12416458905) (lf 12416458905)) (node (lf 12416622761) (lf 8855274911780210950174) (lf 12416622761) (lf 12416622761)) (node (lf 6376087579) (lf 14764703786) (lf 6376087579) (lf 6376087579)) (lf 16712114361)) (node (node (lf 122606218076303) (lf 1035935127282958366) (lf 122606218076303) (lf 122606218076303)) (node (lf 8523341871) (lf 9371846814931498893376) (lf 8523341871) (lf 8523341871)) (node (lf 8634112179769926238370) (lf 7674566188674247294990) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 70926889590897))) (node (node (node (lf 4630814725) (lf 3522869) (lf 4630814725) (lf 4630814725)) (node (lf 10994520702000933650442) (lf 1135012668542779456) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1679555) (lf 17180917879) (lf 1679555) (lf 1679555)) (node (lf 16980517101) (lf 990882084149559332) (lf 16980517101) (lf 16980517101))) (node (node (lf 46731190542357) (lf 3309923) (lf 46731190542357) (lf 46731190542357)) (node (lf 1466531) (lf 1135043454868357240) (lf 1466531) (lf 1466531)) (node (lf 64327672045637) (lf 108861583835156) (lf 64327672045637) (lf 64327672045637)) (lf 2023669)) (node (node (lf 8043618171440365453450) (lf 1116999920173121560) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 94905178124558541550665754) (lf 9297942731852075089960) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12839352759550854397980) (lf 114361826410556) (lf 12839352759550854397980) (lf 12839352759550854397980)) (lf 9372081034554964132026)) (node (node (lf 2214830105) (lf 1080971124227833896) (lf 2214830105) (lf 2214830105)) (node (lf 70922862567473) (lf 8855473093253559795784) (lf 70922862567473) (lf 70922862567473)) (node (lf 134155788370084) (lf 936826793187901454) (lf 134155788370084) (lf 134155788370084)) (lf 141304224751857))) (node (node (node (lf 13355835527) (lf 3522881) (lf 13355835527) (lf 13355835527)) (node (lf 61026184060943) (lf 1144024265844047944) (lf 61026184060943) (lf 61026184060943)) (node (lf 6241787981) (lf 135803645329450) (lf 6241787981) (lf 6241787981)) (node (lf 140203907735783) (lf 8781587024572645507120) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1237015) (lf 3309935) (lf 1237015) (lf 1237015)) (node (lf 9002857884217955877012) (lf 8855148809891132719132) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12618104422856248573974) (lf 122056126218266) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 8389599349)) (node (node (lf 88521223397525) (lf 954848892238331932) (lf 88521223397525) (lf 88521223397525)) (node (lf 68723839311901) (lf 9150666016837537234984) (lf 68723839311901) (lf 68723839311901)) (node (lf 14967070879) (lf 129755660517446) (lf 14967070879) (lf 14967070879)) (lf 141304224653501)) (node (node (lf 6644129827) (lf 1116988374428614702) (lf 6644129827) (lf 6644129827)) (node (lf 106115288670369) (lf 9372026978707803340900) (lf 106115288670369) (lf 106115288670369)) (node (lf 8121016421) (lf 8707601874500905631764) (lf 8121016421) (lf 8121016421)) (lf 3514795))) (node (node (node (lf 221195) (lf 3260747) (lf 221195) (lf 221195)) (node (lf 1071961176731410574) (lf 1035945575126450262) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 5302181903) (lf 936857586157355078) (lf 5302181903) (lf 5302181903)) (node (lf 7584211025) (lf 8781650087062056714310) (lf 7584211025) (lf 7584211025))) (node (node (lf 18143619768341) (lf 3391869) (lf 18143619768341) (lf 18143619768341)) (node (lf 1368215) (lf 8412616103305648078876) (lf 1368215) (lf 1368215)) (node (lf 2040021) (lf 11006197796) (lf 2040021) (lf 2040021)) (lf 16443547861)) (node (node (lf 52229017165851) (lf 878297595452440606) (lf 52229017165851) (lf 52229017165851)) (node (lf 16980123837) (lf 9298239972726016966702) (lf 16980123837) (lf 16980123837)) (node (lf 1810641) (lf 140753327095916) (lf 1810641) (lf 1810641)) (lf 141304358887615)) (node (node (lf 12148088997) (lf 1116999922052169780) (lf 12148088997) (lf 12148088997)) (node (lf 55531042054213) (lf 12013797408) (lf 55531042054213) (lf 55531042054213)) (node (lf 8121098281) (lf 7674566195271317061658) (lf 8121098281) (lf 8121098281)) (lf 3490073))))) (node (node (node (node (node (lf 90117) (lf 3277083) (lf 90117) (lf 90117)) (node (lf 15369412773) (lf 864793392365174842) (lf 15369412773) (lf 15369412773)) (node (lf 97926681115943859833552900) (lf 1466410) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 13282196226605658472488) (lf 8781442897289941483546) (lf 13282196226605658472488) (lf 13282196226605658472488))) (node (node (lf 3154370575) (lf 3244369) (lf 3154370575) (lf 3154370575)) (node (lf 3288719401) (lf 1135024763170685014) (lf 3288719401) (lf 3288719401)) (node (lf 16040730831) (lf 1112519963803762768) (lf 16040730831) (lf 16040730831)) (lf 8657969261)) (node (node (lf 1261038684137005078) (lf 3383707) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 4362543157) (lf 8855464061865049227292) (lf 4362543157) (lf 4362543157)) (node (lf 1646745) (lf 114360215797796) (lf 1646745) (lf 1646745)) (lf 1040503)) (node (node (lf 86441664369572614550798358) (lf 864777999202385950) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 16980091037) (lf 8855301945472603127860) (lf 16980091037) (lf 16980091037)) (node (lf 17248788641) (lf 8117234003248553295886) (lf 17248788641) (lf 17248788641)) (lf 9445881521099734106302))) (node (node (node (lf 1597575) (lf 3244331) (lf 1597575) (lf 1597575)) (node (lf 3825541157) (lf 900827140743299136) (lf 3825541157) (lf 3825541157)) (node (lf 14027399367) (lf 16577691740) (lf 14027399367) (lf 14027399367)) (node (lf 110016824881924623630630988) (lf 936836688792551456) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 5570256915) (lf 3277149) (lf 5570256915) (lf 5570256915)) (node (lf 12953460905) (lf 1135033563021803622) (lf 12953460905) (lf 12953460905)) (node (lf 5839167571) (lf 122055320911886) (lf 5839167571) (lf 5839167571)) (lf 141303419347153)) (node (node (lf 85231410240267290920763402) (lf 864774700667502616) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 16711688377) (lf 8855473070163815612446) (lf 16711688377) (lf 16711688377)) (node (lf 14967070931) (lf 103365904662576) (lf 14967070931) (lf 14967070931)) (lf 8389615675)) (node (node (lf 8191210140627843104918) (lf 1134993976845107230) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 17114341567) (lf 9298239982621621616704) (lf 17114341567) (lf 17114341567)) (node (lf 7315693605) (lf 8707601871202370748430) (lf 7315693605) (lf 7315693605)) (lf 14167680482238421401664))) (node (node (node (lf 1543626759) (lf 3522871) (lf 1543626759) (lf 1543626759)) (node (lf 15906250917) (lf 963880284506996808) (lf 15906250917) (lf 15906250917)) (node (lf 1794255) (lf 1071955127135223822) (lf 1794255) (lf 1794255)) (node (lf 9298240007368016167116) (lf 936857579513495594) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 99516339626131) (lf 3178861) (lf 99516339626131) (lf 99516339626131)) (node (lf 93091568025198314593337380) (lf 1144052856904466556) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14832804051) (lf 130851816718356) (lf 14832804051) (lf 14832804051)) (lf 2056439)) (node (node (lf 51129505521691) (lf 711654512359882780) (lf 51129505521691) (lf 51129505521691)) (node (lf 1126003273486450842) (lf 8855301938875533361192) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 14832803997) (lf 140750105870396) (lf 14832803997) (lf 14832803997)) (lf 70926889492573)) (node (node (lf 106113677910173) (lf 837765197531136046) (lf 106113677910173) (lf 106113677910173)) (node (lf 96718788228421268288241696) (lf 9372026963314640552008) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7449927751) (lf 8781713106670514438158) (lf 7449927751) (lf 7449927751)) (lf 141303956250817))) (node (node (node (lf 11342651525) (lf 3260741) (lf 11342651525) (lf 11342651525)) (node (lf 91277957943850287122137102) (lf 1026937276360065108) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14832771277) (lf 891811144321777712) (lf 14832771277) (lf 14832771277)) (node (lf 9372026984762366017710) (lf 1071960072789721148) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 5838725143) (lf 3424627) (lf 5838725143) (lf 5838725143)) (node (lf 1515699) (lf 9150341751067296202780) (lf 1515699) (lf 1515699)) (node (lf 14430036119) (lf 10737762336) (lf 14430036119) (lf 14430036119)) (lf 8389566517)) (node (node (lf 121508719730843) (lf 1026927927893983260) (lf 121508719730843) (lf 121508719730843)) (node (lf 12953559227) (lf 8855301942174068244526) (lf 12953559227) (lf 12953559227)) (node (lf 9371950412022486253726) (lf 129756331606096) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 9445872513900345131196)) (node (node (lf 55528894308389) (lf 837768496066019380) (lf 55528894308389) (lf 55528894308389)) (node (lf 9445602264933595480224) (lf 9372081028500401651824) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 7584145449) (lf 7305757411287486660628) (lf 7584145449) (lf 7584145449)) (lf 3260687)))) (node (node (node (node (lf 548871) (lf 3490077) (lf 548871) (lf 548871)) (node (lf 3154452519) (lf 963877535123947578) (lf 3154452519) (lf 3154452519)) (node (lf 98530627489893313900199942) (lf 12617932860) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7449960547) (lf 8191291202118238208026) (lf 7449960547) (lf 7449960547))) (node (node (lf 927828394254614662) (lf 3375445) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 7583703087) (lf 1035953271707844708) (lf 7583703087) (lf 7583703087)) (node (lf 13893165199) (lf 1153051258992459884) (lf 13893165199) (lf 13893165199)) (lf 70926084186161)) (node (node (lf 1253527) (lf 3506559) (lf 1253527) (lf 1253527)) (node (lf 4362543145) (lf 8855473069064303984668) (lf 4362543145) (lf 4362543145)) (node (lf 1794139) (lf 130852890460196) (lf 1794139) (lf 1794139)) (lf 2089207)) (node (node (lf 105014166282395) (lf 954849991749959710) (lf 105014166282395) (lf 105014166282395)) (node (lf 4362592303) (lf 9298239976024551850036) (lf 4362592303) (lf 4362592303)) (node (lf 17248690337) (lf 8117261024846317568014) (lf 17248690337) (lf 17248690337)) (lf 2105473))) (node (node (node (lf 1335443) (lf 3457327) (lf 1335443) (lf 1335443)) (node (lf 11879653543) (lf 1026926277485690944) (lf 11879653543) (lf 11879653543)) (node (lf 745549) (lf 15839158380) (lf 745549) (lf 745549)) (node (lf 13429788191944845590604) (lf 8191291205416773091360) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 14161191059) (lf 3211615) (lf 14161191059) (lf 14161191059)) (node (lf 1080969475564880040) (lf 1135039056821846128) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 14430150867) (lf 84672327663636) (lf 14430150867) (lf 14430150867)) (lf 1153054011731837104)) (node (node (lf 102815008792731) (lf 963877532842246168) (lf 102815008792731) (lf 102815008792731)) (node (lf 9150449853405299277976) (lf 6862972514117985091624) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 16846119067) (lf 120958090969136) (lf 16846119067) (lf 16846119067)) (lf 16980599003)) (node (node (lf 1318945) (lf 837761898996252712) (lf 1318945) (lf 1318945)) (node (lf 12819226783) (lf 9372081002112122585152) (lf 12819226783) (lf 12819226783)) (node (lf 64328208785445) (lf 792711604306575374) (lf 64328208785445) (lf 64328208785445)) (lf 17249067261))) (node (node (node (lf 4765048839) (lf 3506491) (lf 4765048839) (lf 4765048839)) (node (lf 15839133860) (lf 1035937878545055816) (lf 15839133860) (lf 15839133860)) (node (lf 1925315) (lf 98416626008090) (lf 1925315) (lf 1925315)) (node (lf 69826572574767) (lf 1062946276330995760) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 117110136316053) (lf 3309933) (lf 117110136316053) (lf 117110136316053)) (node (lf 101716973625493) (lf 9371846792941266337816) (lf 101716973625493) (lf 101716973625493)) (node (lf 16443416725) (lf 10335109146) (lf 16443416725) (lf 16443416725)) (lf 2056419)) (node (node (lf 33537319477269) (lf 878297595318222876) (lf 33537319477269) (lf 33537319477269)) (node (lf 35738222026781) (lf 9150485872852442087464) (lf 35738222026781) (lf 35738222026781)) (node (lf 69825364451415) (lf 14898937924) (lf 69825364451415) (lf 69825364451415)) (lf 114852675792889672658419772)) (node (node (lf 106113677893785) (lf 900827139535339566) (lf 106113677893785) (lf 106113677893785)) (node (lf 106115691421873) (lf 8855464093750886432854) (lf 106115691421873) (lf 106115691421873)) (node (lf 131407143297191) (lf 693635711039127572) (lf 131407143297191) (lf 131407143297191)) (lf 3162371))) (node (node (node (lf 109961364422788) (lf 3211591) (lf 109961364422788) (lf 109961364422788)) (node (lf 131404458762415) (lf 1117009265149542484) (lf 131404458762415) (lf 131404458762415)) (node (lf 1695823) (lf 999897535378866224) (lf 1695823) (lf 1695823)) (node (lf 9372022478413690945710) (lf 1071971067906097220) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10268893319) (lf 3424633) (lf 10268893319) (lf 10268893319)) (node (lf 2023609) (lf 8855247889082935050268) (lf 2023609) (lf 2023609)) (node (lf 14430150809) (lf 108862389141536) (lf 14430150809) (lf 14430150809)) (lf 16980582645)) (node (node (lf 846764701413228692) (lf 1116978478823964700) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 12685107357) (lf 9371846805035894243374) (lf 12685107357) (lf 12685107357)) (node (lf 14967087265) (lf 129757136912476) (lf 14967087265) (lf 14967087265)) (lf 2089087)) (node (node (lf 10773348927599102173188) (lf 954870335466537012) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 565315) (lf 9932529684) (lf 565315) (lf 565315)) (node (lf 8121098341) (lf 1071938082557165588) (lf 8121098341) (lf 8121098341)) (lf 3391763)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195173) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15503532199) (lf 1080966174479351866) (lf 15503532199) (lf 15503532199)) (node (lf 8486430125394151096454) (lf 13288128563) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8255266859) (lf 792721499911225376) (lf 8255266859) (lf 8255266859))) (node (node (lf 3288604687) (lf 3359063) (lf 3288604687) (lf 3288604687)) (node (lf 7583834161) (lf 1117018065000661092) (lf 7583834161) (lf 7583834161)) (node (lf 8781650092566125265038) (lf 90169483231246) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 7583965233)) (node (node (lf 12416393365) (lf 702645114081869848) (lf 12416393365) (lf 12416393365)) (node (lf 8120639529) (lf 9372026939125384740892) (lf 8120639529) (lf 8120639529)) (node (lf 6241869851) (lf 557098) (lf 6241869851) (lf 6241869851)) (lf 8658034745)) (node (node (lf 122606352326799) (lf 1026907585788018718) (lf 122606352326799) (lf 122606352326799)) (node (lf 4228341791) (lf 8855464078357723643962) (lf 4228341791) (lf 4228341791)) (node (lf 106993846205060452603936802) (lf 6493974567954688507918) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (lf 70927023808625))) (node (node (node (lf 1089541) (lf 3424565) (lf 1089541) (lf 1089541)) (node (lf 12416589993) (lf 1080971125838446656) (lf 12416589993) (lf 12416589993)) (node (lf 876635) (lf 15973376110) (lf 876635) (lf 876635)) (node (lf 139104396091621) (lf 792723698934480932) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1220629) (lf 3318163) (lf 1220629) (lf 1220629)) (node (lf 417811) (lf 1144046256076603504) (lf 417811) (lf 417811)) (node (lf 8043744303020015894674) (lf 96766955749396) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 1153054011597390000)) (node (node (lf 6862900449933387776138) (lf 1080947482781679640) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 34638576050203) (lf 8412499016312405999656) (lf 34638576050203) (lf 34638576050203)) (node (lf 68725718556749) (lf 140749300564016) (lf 68725718556749) (lf 68725718556749)) (lf 17114816699)) (node (node (lf 2214846489) (lf 1026913083346157608) (lf 2214846489) (lf 2214846489)) (node (lf 1581121) (lf 8855464086054305038408) (lf 1581121) (lf 1581121)) (node (lf 134156258156770) (lf 8781442890692871716878) (lf 134156258156770) (lf 134156258156770)) (lf 17249067249))) (node (node (node (lf 1630343) (lf 3375425) (lf 1630343) (lf 1630343)) (node (lf 1433647) (lf 1117002671837872200) (lf 1433647) (lf 1433647)) (node (lf 8634058124478226382986) (lf 936847139790258212) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 110621361578709332567638062) (lf 8117459201921619902512) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 7822230218758660702340) (lf 3244399) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9002857885867424759972) (lf 9298239960631389061144) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 52232641372183) (lf 108861986488346) (lf 52232641372183) (lf 52232641372183)) (lf 1728691)) (node (node (lf 10478020867438799962132) (lf 878307490923020316) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 68723570860061) (lf 9150611973642008690728) (lf 68723570860061) (lf 68723570860061)) (node (lf 12913288357382577569822) (lf 114362497499206) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 139105067049149)) (node (node (lf 864779649745649816) (lf 1035923581135798318) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 106115557171361) (lf 9150621013826612281444) (lf 106115557171361) (lf 106115557171361)) (node (lf 1108016365720617126) (lf 720657308803399700) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3318163))) (node (node (node (lf 109962438312068) (lf 3162443) (lf 109962438312068) (lf 109962438312068)) (node (lf 855780697969049742) (lf 1144030866671910996) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 5436465167) (lf 114361222430788) (lf 5436465167) (lf 5436465167)) (node (lf 62129856946257) (lf 8191291226307494019142) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 14429708439) (lf 3187075) (lf 14429708439) (lf 14429708439)) (node (lf 1564839) (lf 8412580074508629049372) (lf 1564839) (lf 1564839)) (node (lf 16711868617) (lf 129753110380576) (lf 16711868617) (lf 16711868617)) (lf 16980549861)) (node (node (lf 990895282853224596) (lf 1144021518205829148) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 106115557138589) (lf 8855473078959908634670) (lf 106115557138589) (lf 106115557138589)) (node (lf 17248805073) (lf 130856782774366) (lf 17248805073) (lf 17248805073)) (lf 115457138711704186634616894)) (node (node (lf 12148056227) (lf 1080962875944468532) (lf 12148056227) (lf 12148056227)) (node (lf 1630403) (lf 12013748250) (lf 1630403) (lf 1630403)) (node (lf 8120999977) (lf 8781650059574266019860) (lf 8120999977) (lf 8120999977)) (lf 3375385)))) (node (node (node (node (lf 1597573) (lf 3375401) (lf 1597573) (lf 1597573)) (node (lf 8486285992611741450374) (lf 1135009370007896122) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 44535120453701) (lf 13960110160) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040943843) (lf 8781442900588476366880) (lf 16040943843) (lf 16040943843))) (node (node (lf 149536802865166) (lf 3539287) (lf 149536802865166) (lf 149536802865166)) (node (lf 16174686383) (lf 1144039662764933220) (lf 16174686383) (lf 16174686383)) (node (lf 12396716465226540220488) (lf 9530015758) (lf 12396716465226540220488) (lf 12396716465226540220488)) (lf 132507192107185)) (node (node (lf 1319065) (lf 878297595049787416) (lf 1319065) (lf 1319065)) (node (lf 12416622745) (lf 9297996769550045495326) (lf 12416622745) (lf 12416622745)) (node (lf 14967087323) (lf 14898937898) (lf 14967087323) (lf 14967087323)) (lf 1153058410315284664)) (node (node (lf 122606218043535) (lf 1080950781316562974) (lf 122606218043535) (lf 122606218043535)) (node (lf 8523341855) (lf 8486529200181396406336) (lf 8523341855) (lf 8523341855)) (node (lf 1876069) (lf 8117288046444081840142) (lf 1876069) (lf 1876069)) (lf 70926889590849))) (node (node (node (lf 1220741) (lf 3359031) (lf 1220741) (lf 1220741)) (node (lf 10994736874783047434250) (lf 1135014321366990912) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1794253) (lf 17181892736) (lf 1794253) (lf 1794253)) (node (lf 16175177933) (lf 96761587040298) (lf 16175177933) (lf 16175177933))) (node (node (lf 46732801155093) (lf 3539301) (lf 46732801155093) (lf 46732801155093)) (node (lf 1466515) (lf 1135043458626453624) (lf 1466515) (lf 1466515)) (node (lf 51132995510293) (lf 114359142055956) (lf 51132995510293) (lf 51132995510293)) (lf 2056437)) (node (node (lf 8043618172539877081226) (lf 1134990678310223896) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 138001394393243) (lf 9371729708147047514152) (lf 138001394393243) (lf 138001394393243)) (node (lf 12839492372788972978204) (lf 120958896275516) (lf 12839492372788972978204) (lf 12839492372788972978204)) (lf 2072701)) (node (node (lf 35736342732825) (lf 1116999921246863400) (lf 35736342732825) (lf 35736342732825)) (node (lf 70922862567457) (lf 9150620998433449492552) (lf 70922862567457) (lf 70922862567457)) (node (lf 1099008066820260004) (lf 1062927584633323534) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 17249050873))) (node (node (node (lf 13355901063) (lf 3547567) (lf 13355901063) (lf 13355901063)) (node (lf 34637770743823) (lf 1144024264971190339) (lf 34637770743823) (lf 34637770743823)) (node (lf 7315529805) (lf 129754385449002) (lf 7315529805) (lf 7315529805)) (node (lf 132507192058031) (lf 8781641067768174051376) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 2080579607) (lf 3342703) (lf 2080579607) (lf 2080579607)) (node (lf 516153) (lf 7379454319987958022172) (lf 516153) (lf 516153)) (node (lf 14967038163) (lf 129752707727386) (lf 14967038163) (lf 14967038163)) (lf 8121131093)) (node (node (lf 103914654638235) (lf 954870333855924252) (lf 103914654638235) (lf 103914654638235)) (node (lf 68723570810909) (lf 9372026945722454507560) (lf 68723570810909) (lf 68723570810909)) (node (lf 17114587351) (lf 130855172161606) (lf 17114587351) (lf 17114587351)) (lf 139104664527069)) (node (node (lf 11208532131) (lf 1116999921649516590) (lf 11208532131) (lf 11208532131)) (node (lf 141300197630113) (lf 9150666050922397696102) (lf 141300197630113) (lf 141300197630113)) (node (lf 6913040457) (lf 990873288056324116) (lf 6913040457) (lf 6913040457)) (lf 3547567))) (node (node (node (lf 352267) (lf 3293515) (lf 352267) (lf 352267)) (node (lf 8781505959783715618958) (lf 1080981567642140758) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 7449862223) (lf 1062958375723958342) (lf 7449862223) (lf 7449862223)) (node (lf 7584210993) (lf 8781641085360360095824) (lf 7584210993) (lf 7584210993))) (node (node (lf 10330428900450345598996) (lf 3416479) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 2023591) (lf 9150485866255372320796) (lf 2023591) (lf 2023591)) (node (lf 1745049) (lf 96768029491236) (lf 1745049) (lf 1745049)) (lf 16443547829)) (node (node (lf 34636831121423) (lf 810734803673841694) (lf 34636831121423) (lf 34636831121423)) (node (lf 139101174472861) (lf 9372026949020989390894) (lf 139101174472861) (lf 139101174472861)) (node (lf 2105565) (lf 140753461313646) (lf 2105565) (lf 2105565)) (lf 141304358756543)) (node (node (lf 11342749829) (lf 1135006071473012788) (lf 11342749829) (lf 11342749829)) (node (lf 97926681115943860034904130) (lf 10738393120) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7583899689) (lf 1071941381091835930) (lf 7583899689) (lf 7583899689)) (lf 3522841))))) (node (node (node (node (node (lf 155653) (lf 3293467) (lf 155653) (lf 155653)) (node (lf 125906229436549) (lf 878307492936286266) (lf 125906229436549) (lf 125906229436549)) (node (lf 1630279) (lf 2023466) (lf 1630279) (lf 1630279)) (node (lf 13282196226605524254760) (lf 846761396904886298) (lf 13282196226605524254760) (lf 13282196226605524254760))) (node (node (lf 81605370723245044522893318) (lf 3260753) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 62125695688745) (lf 1135024766928781398) (lf 62125695688745) (lf 62125695688745)) (node (lf 14027448463) (lf 1153035865829670992) (lf 14027448463) (lf 14027448463)) (lf 7584194641)) (node (node (lf 1261038684137005076) (lf 3408255) (lf 1261038684137005076) (lf 1261038684137005076)) (node (lf 3825639465) (lf 9150611967044938924060) (lf 3825639465) (lf 3825639465)) (node (lf 2039961) (lf 120957285662756) (lf 2039961) (lf 2039961)) (lf 974951)) (node (node (lf 86441664369572614550765582) (lf 878307491057238046) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 9298023808194401697948) (lf 8412616116499787612212) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 2105553) (lf 5903651735997144842254) (lf 2105553) (lf 2105553)) (lf 9445881521099733975230))) (node (node (node (lf 1204363) (lf 3309867) (lf 1204363) (lf 1204363)) (node (lf 10920724719606218145828) (lf 954868683447631936) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1646791) (lf 14899634270) (lf 1646791) (lf 1646791)) (node (lf 13429788193594314408036) (lf 1062937480237973536) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 82814444134824463330082835) (lf 3293533) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 16174686377) (lf 1144040762276560998) (lf 16174686377) (lf 16174686377)) (node (lf 6107603027) (lf 129751902421006) (lf 6107603027) (lf 6107603027)) (lf 132507057660081)) (node (node (lf 85232590831888008332066826) (lf 878307490654584856) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12416524441) (lf 9298239963929923944478) (lf 12416524441) (lf 12416524441)) (node (lf 16846151899) (lf 11811717168) (lf 16846151899) (lf 16846151899)) (lf 8523833403)) (node (node (lf 8191210140627843104910) (lf 1135014319085289502) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12819325103) (lf 9372026958916594040896) (lf 12819325103) (lf 12819325103)) (node (lf 7852564549) (lf 792711602964348942) (lf 7852564549) (lf 7852564549)) (lf 14167680481138641338432))) (node (node (node (lf 2617368583) (lf 3359035) (lf 2617368583) (lf 2617368583)) (node (lf 15906349233) (lf 1026930675532202056) (lf 15906349233) (lf 15906349233)) (node (lf 1925327) (lf 806241100255068180) (lf 1925327) (lf 1925327)) (node (lf 1957999) (lf 846773491532791856) (lf 1957999) (lf 1957999))) (node (node (lf 117110136283283) (lf 3195245) (lf 117110136283283) (lf 117110136283283)) (node (lf 93091568025198314593337364) (lf 8855139800492854706200) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14295916693) (lf 140747421515796) (lf 14295916693) (lf 14295916693)) (lf 2023651)) (node (node (lf 33537051025429) (lf 878288799225069596) (lf 33537051025429) (lf 33537051025429)) (node (lf 1126004372998078618) (lf 8412616109902717845544) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16980353181) (lf 13288128580) (lf 16980353181) (lf 16980353181)) (lf 70926889492541)) (node (node (lf 10805829789) (lf 878304193596047406) (lf 10805829789) (lf 10805829789)) (node (lf 96718788228421268288176160) (lf 9372081006510169096264) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 6912794663) (lf 5903651739295679725588) (lf 6912794663) (lf 6912794663)) (lf 17249018049))) (node (node (node (lf 13490266245) (lf 3293509) (lf 13490266245) (lf 13490266245)) (node (lf 97318524477583) (lf 1035944475614822484) (lf 97318524477583) (lf 97318524477583)) (node (lf 15906513101) (lf 936847140595564592) (lf 15906513101) (lf 15906513101)) (node (lf 8855513644349823500462) (lf 1153024867290349628) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 84023517438318590189256710) (lf 3539315) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1564857) (lf 8412499009715336232988) (lf 1564857) (lf 1564857)) (node (lf 9076798001593970114710) (lf 96767761055776) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 7852564565)) (node (node (lf 103914654638229) (lf 1035935127148740636) (lf 103914654638229) (lf 103914654638229)) (node (lf 139101174472891) (lf 8412616113201252728878) (lf 139101174472891) (lf 139101174472891)) (node (lf 1827037) (lf 130855843250256) (lf 1827037) (lf 1827037)) (lf 9445872513900345000124)) (node (node (lf 10773132748219717271556) (lf 878304193998700596) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 9445602264933327044768) (lf 9372081032898448162936) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 8121016393) (lf 7674692292762348781588) (lf 8121016393) (lf 8121016393)) (lf 3293455)))) (node (node (node (node (lf 286739) (lf 3440927) (lf 286739) (lf 286739)) (node (lf 6912548903) (lf 1026922978950807610) (lf 6912548903) (lf 6912548903)) (node (lf 98531217785703672605851654) (lf 16577429564) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8255299691) (lf 792721498568998944) (lf 8255299691) (lf 8255299691))) (node (node (lf 927837190347636870) (lf 3391829) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 4362477609) (lf 1080989264223535204) (lf 4362477609) (lf 4362477609)) (node (lf 16040845519) (lf 81373390077966) (lf 16040845519) (lf 16040845519)) (lf 62129722499121)) (node (node (lf 10805780629) (lf 3539327) (lf 10805780629) (lf 10805780629)) (node (lf 4362543129) (lf 9150620974244193681436) (lf 4362543129) (lf 4362543129)) (node (lf 6376104027) (lf 140748495257636) (lf 6376104027) (lf 6376104027)) (lf 2023655)) (node (node (lf 122606352326811) (lf 954870333990141982) (lf 122606352326811) (lf 122606352326811)) (node (lf 4362592287) (lf 8855301948771138011194) (lf 4362592287) (lf 4362592287)) (node (lf 1153043565163184288) (lf 8781343811501069385742) (lf 1153043565163184288) (lf 1153043565163184288)) (lf 70927023841401))) (node (node (node (lf 1597587) (lf 3178801) (lf 1597587) (lf 1597587)) (node (lf 101716705222821) (lf 1026927930309902400) (lf 101716705222821) (lf 101716705222821)) (node (lf 876621) (lf 15838666860) (lf 876621) (lf 876621)) (node (lf 13429788193594314358860) (lf 8707800039481580060704) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 10403111059) (lf 3244383) (lf 10403111059) (lf 10403111059)) (node (lf 434227) (lf 1135039055815114819) (lf 434227) (lf 434227)) (node (lf 14295916691) (lf 87970862596116) (lf 14295916691) (lf 14295916691)) (lf 1085498367919390896)) (node (node (lf 120409073885339) (lf 1026904287253135384) (lf 120409073885339) (lf 120409073885339)) (node (lf 1531963) (lf 7084333443002902364200) (lf 1531963) (lf 1531963)) (node (lf 9224371956933029675162) (lf 122057602613296) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 16980598971)) (node (node (lf 18144022470681) (lf 878307491728326696) (lf 18144022470681) (lf 18144022470681)) (node (lf 17114325167) (lf 9371900862525073948744) (lf 17114325167) (lf 17114325167)) (node (lf 107598678076771388835266596) (lf 7305703364793423233038) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 141304359002305))) (node (node (node (lf 1171591) (lf 3178813) (lf 1171591) (lf 1171591)) (node (lf 15839232176) (lf 1080973871060746312) (lf 15839232176) (lf 15839232176)) (node (lf 1925339) (lf 98417028448288) (lf 1925339) (lf 1925339)) (node (lf 69826438291503) (lf 1071953475719954480) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 6641530511650192507012) (lf 3342701) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 103915996881045) (lf 8486529178191163850776) (lf 103915996881045) (lf 103915996881045)) (node (lf 1098999269653364884) (lf 96767358402586) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 2056403)) (node (node (lf 51129505521685) (lf 878300893853155356) (lf 51129505521685) (lf 51129505521685)) (node (lf 68723839311931) (lf 9371846801737359360040) (lf 68723839311931) (lf 68723839311931)) (node (lf 69825364418591) (lf 15838576708) (lf 69825364418591) (lf 69825364418591)) (lf 114852675792889672658288700)) (node (node (lf 10805813401) (lf 954870335063883822) (lf 10805813401) (lf 10805813401)) (node (lf 106115691421857) (lf 8855473100950141190230) (lf 106115691421857) (lf 106115691421857)) (node (lf 1108016365720846534) (lf 7674539170375017906196) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3227907))) (node (node (node (lf 109962438164612) (lf 3227975) (lf 109962438164612) (lf 109962438164612)) (node (lf 131403519221903) (lf 1117009268907638868) (lf 131403519221903) (lf 131403519221903)) (node (lf 5436465223) (lf 1062947930162167856) (lf 5436465223) (lf 5436465223)) (node (lf 1974385) (lf 1062970465587003460) (lf 1974385) (lf 1974385))) (node (node (lf 10671546515) (lf 3449251) (lf 10671546515) (lf 10671546515)) (node (lf 1564851) (lf 9297969746852769595420) (lf 1564851) (lf 1564851)) (node (lf 1761481) (lf 114359947362336) (lf 1761481) (lf 1761481)) (lf 16712114405)) (node (node (lf 990879889489084564) (lf 1116999920441557020) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 16980091067) (lf 8486529190285791756334) (lf 16980091067) (lf 16980091067)) (node (lf 1827025) (lf 130856648556636) (lf 1827025) (lf 1827025)) (lf 70927023726687)) (node (node (lf 11342749859) (lf 1026919680415924276) (lf 11342749859) (lf 11342749859)) (node (lf 581699) (lf 12013699092) (lf 581699) (lf 581699)) (node (lf 7584129097) (lf 8781541973183208931348) (lf 7584129097) (lf 7584129097)) (lf 3522835)))) (node (node (node (node (lf 1106053) (lf 3227941) (lf 1106053) (lf 1106053)) (node (lf 11745419427) (lf 1080971125435793466) (lf 11745419427) (lf 11745419427)) (node (lf 8486466154191170060422) (lf 13289021510) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040960235) (lf 7305703374689027883040) (lf 16040960235) (lf 16040960235))) (node (node (lf 5436088335) (lf 3408215) (lf 5436088335) (lf 5436088335)) (node (lf 11216124835161333678120) (lf 1135032459752079460) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 1712209) (lf 9529802766) (lf 1712209) (lf 1712209)) (lf 70926083956785)) (node (node (lf 1253525) (lf 878287699444989976) (lf 1253525) (lf 1253525)) (node (lf 8120639513) (lf 9298275991627431346204) (lf 8120639513) (lf 8120639513)) (node (lf 6376087635) (lf 13288128554) (lf 6376087635) (lf 6376087635)) (lf 13872528070710259515448)) (node (node (lf 87421577519247) (lf 1026927928028200990) (lf 87421577519247) (lf 87421577519247)) (node (lf 8523341883) (lf 9298239979323086733370) (lf 8523341883) (lf 8523341883)) (node (lf 15504023779) (lf 6936696425724523053070) (lf 15504023779) (lf 15504023779)) (lf 70927023808577))) (node (node (node (lf 2483200005) (lf 3473717) (lf 2483200005) (lf 2483200005)) (node (lf 828759099802173604) (lf 1116998270033264704) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 99740291233317385855844362) (lf 16577839214) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (node (lf 132507057823949) (lf 846766894463025188) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 29139004465171) (lf 3342687) (lf 29139004465171) (lf 29139004465171)) (node (lf 1482931) (lf 1144046255204073539) (lf 1482931) (lf 1482931)) (node (lf 1744981) (lf 103364025614356) (lf 1744981) (lf 1744981)) (lf 958515)) (node (node (lf 8043492070650799079562) (lf 1080971123154092056) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 67623924883483) (lf 8486285992607378423848) (lf 67623924883483) (lf 67623924883483)) (node (lf 68725718556701) (lf 12617023548) (lf 68725718556701) (lf 68725718556701)) (lf 16846250171)) (node (node (lf 35736342749209) (lf 1026927928699289640) (lf 35736342749209) (lf 35736342749209)) (node (lf 70922862567481) (lf 9150611991234194735176) (lf 70922862567481) (lf 70922862567481)) (node (lf 1099008066820260004) (lf 846754799835119630) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 141304358904001))) (node (node (node (lf 10134610055) (lf 3408193) (lf 10134610055) (lf 10134610055)) (node (lf 26941189349391) (lf 1135017070347386952) (lf 26941189349391) (lf 26941189349391)) (node (lf 1679437) (lf 98418102239274) (lf 1679437) (lf 1679437)) (node (lf 110621361578709332299202606) (lf 9445624775231123537968) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 7822230220957683957892) (lf 3260783) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9002857885867424759956) (lf 9372026936926361485336) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12618104422856248672278) (lf 114359544709146) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 9224480056518695862450)) (node (node (lf 85837127663781805736280084) (lf 900805696709787676) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 35738221977629) (lf 8855473075661373751336) (lf 35738221977629) (lf 35738221977629)) (node (lf 12913288357382309134366) (lf 120959567364166) (lf 12913288357382309134366) (lf 12913288357382309134366)) (lf 141304224719085)) (node (node (lf 1335331) (lf 1035935128356700206) (lf 1335331) (lf 1335331)) (node (lf 106115557105825) (lf 9150666049822886068324) (lf 106115557105825) (lf 106115557105825)) (node (lf 9076870067985174806694) (lf 8191075026037589147668) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3326211))) (node (node (node (lf 1138699) (lf 3195211) (lf 1138699) (lf 1138699)) (node (lf 1071961176731410598) (lf 1026938372113596502) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 6375989319) (lf 129754385449028) (lf 6375989319) (lf 6375989319)) (node (lf 62129856946225) (lf 8781587036667273412678) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 7895918115861830975622) (lf 3219847) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1564823) (lf 8855301932278463594524) (lf 1564823) (lf 1564823)) (node (lf 16711868569) (lf 130852622024736) (lf 16711868569) (lf 16711868569)) (lf 16980549845)) (node (node (lf 1302559) (lf 756691608145297438) (lf 1302559) (lf 1302559)) (node (lf 139101174472885) (lf 9150620984139798331438) (lf 139101174472885) (lf 139101174472885)) (node (lf 14966988961) (lf 140752387571806) (lf 14966988961) (lf 14966988961)) (lf 141304358985967)) (node (node (lf 15369281699) (lf 1080971125033140276) (lf 15369281699) (lf 15369281699)) (node (lf 1728707) (lf 16577151002) (lf 1728707) (lf 1728707)) (node (lf 6778593321) (lf 720660607338283034) (lf 6778593321) (lf 6778593321)) (lf 3408153)))) (node (node (node (node (lf 1138823) (lf 3457321) (lf 1138823) (lf 1138823)) (node (lf 1384489) (lf 1135014320964337722) (lf 1384489) (lf 1384489)) (node (lf 4899528773) (lf 13959618640) (lf 4899528773) (lf 4899528773)) (node (lf 16846282987) (lf 9445525687243228184608) (lf 16846282987) (lf 16846282987))) (node (node (lf 1204243) (lf 3178845) (lf 1204243) (lf 1204243)) (node (lf 106114751783081) (lf 1080990367493259366) (lf 106114751783081) (lf 106114751783081)) (node (lf 16174948557) (lf 108861181181966) (lf 16174948557) (lf 16174948557)) (lf 141303419363537)) (node (node (lf 1515673) (lf 810731505138958360) (lf 1515673) (lf 1515673)) (node (lf 16711622837) (lf 8412580075608140677150) (lf 16711622837) (lf 16711622837)) (node (lf 14832853203) (lf 15838576682) (lf 14832853203) (lf 14832853203)) (lf 2056315)) (node (node (lf 122608365592719) (lf 1080971123556745246) (lf 122608365592719) (lf 122608365592719)) (node (lf 12953575611) (lf 8855464081656258527296) (lf 12953575611) (lf 12953575611)) (node (lf 6778806341) (lf 8707583856803861233678) (lf 6778806341) (lf 6778806341)) (lf 70926889525313))) (node (node (node (lf 1351813) (lf 3408183) (lf 1351813) (lf 1351813)) (node (lf 10994736881380318601226) (lf 1144019867797536832) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 1925325) (lf 98415820488718) (lf 1925325) (lf 1925325)) (node (lf 16980484325) (lf 936845484885409834) (lf 16980484325) (lf 16980484325))) (node (node (lf 46732801187861) (lf 3211625) (lf 46732801187861) (lf 46732801187861)) (node (lf 1482805) (lf 1144050654123114616) (lf 1482805) (lf 1482805)) (node (lf 12544308438262509879364) (lf 120956211920916) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 2007267)) (node (node (lf 1286173) (lf 1135014318682636312) (lf 1286173) (lf 1286173)) (node (lf 855787295844221082) (lf 7084360464600666636328) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 105181121517887267174711324) (lf 122058407919676) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (lf 70926889607277)) (node (node (lf 4362346525) (lf 1135014319756378152) (lf 4362346525) (lf 4362346525)) (node (lf 70922862469153) (lf 9371981927318366765128) (lf 70922862469153) (lf 70922862469153)) (node (lf 134156258156708) (lf 1071934784022282254) (lf 134156258156708) (lf 134156258156708)) (lf 17249050865))) (node (node (node (lf 13356032135) (lf 3178821) (lf 13356032135) (lf 13356032135)) (node (lf 61027123585067) (lf 1144024269602144328) (lf 61027123585067) (lf 61027123585067)) (node (lf 6241755205) (lf 130853897093162) (lf 6241755205) (lf 6241755205)) (node (lf 140203907735727) (lf 8781713125362212110384) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 5838675991) (lf 3482023) (lf 5838675991) (lf 5838675991)) (node (lf 466967) (lf 8412471988117571960860) (lf 466967) (lf 466967)) (node (lf 14430134471) (lf 130852219371546) (lf 14430134471) (lf 14430134471)) (lf 8121131061)) (node (node (lf 121506840682651) (lf 963856091493089308) (lf 121506840682651) (lf 121506840682651)) (node (lf 11658900736126696767516) (lf 9150422825756193669166) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 14967038111) (lf 140750776959046) (lf 14967038111) (lf 14967038111)) (lf 139104664395965)) (node (node (lf 15235063971) (lf 1135002772938129454) (lf 15235063971) (lf 15235063971)) (node (lf 7121298999747529801888) (lf 9372026979807314968678) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 6913040425) (lf 7674638249566820237332) (lf 6913040425) (lf 6913040425)) (lf 3383707))) (node (node (node (lf 1171595) (lf 3342667) (lf 1171595) (lf 1171595)) (node (lf 1071961176664227982) (lf 1080981571400237142) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6375989263) (lf 1062963873282097232) (lf 6375989263) (lf 6375989263)) (node (lf 70926084202577) (lf 8781650092559614853200) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 1261025489527685140) (lf 3441021) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 2023575) (lf 9371846795140289593372) (lf 2023575) (lf 2023575)) (node (lf 16711852233) (lf 103365099356196) (lf 16711852233) (lf 16711852233)) (lf 16443416757)) (node (node (lf 52229017165839) (lf 878300893987373086) (lf 52229017165839) (lf 52229017165839)) (node (lf 12685058205) (lf 9298276001523035996206) (lf 12685058205) (lf 12685058205)) (node (lf 1810593) (lf 5682263785514463297550) (lf 1810593) (lf 1810593)) (lf 140204578824415)) (node (node (lf 15369314469) (lf 1135014320561684532) (lf 15369314469) (lf 15369314469)) (node (lf 97926090784102505085681668) (lf 16577200160) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 8120770601) (lf 7674638252865355120666) (lf 8120770601) (lf 8120770601)) (lf 3162395))))) (node (node (node (node (node (lf 286725) (lf 3326235) (lf 286725) (lf 286725)) (node (lf 8412526037914533249156) (lf 900827140340645946) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 56630687899719) (lf 12013928496) (lf 56630687899719) (lf 56630687899719)) (node (lf 7449976939) (lf 990876586591420442) (lf 7449976939) (lf 7449976939))) (node (node (lf 113811198828687) (lf 3293521) (lf 113811198828687) (lf 113811198828687)) (node (lf 4362477615) (lf 1144031966183538774) (lf 4362477615) (lf 4362477615)) (node (lf 14966972615) (lf 1071986465699643500) (lf 14966972615) (lf 14966972615)) (lf 7584194609)) (node (node (lf 10268893333) (lf 3441023) (lf 10268893333) (lf 10268893333)) (node (lf 3825639449) (lf 9298185919634883772444) (lf 3825639449) (lf 3825639449)) (node (lf 16711753881) (lf 122056797306916) (lf 16711753881) (lf 16711753881)) (lf 974935)) (node (node (lf 88521357615255) (lf 900806796221415454) (lf 88521357615255) (lf 88521357615255)) (node (lf 1564735) (lf 8855337974269622157364) (lf 1564735) (lf 1564735)) (node (lf 1712289) (lf 6493947546356924235790) (lf 1712289) (lf 1712289)) (lf 9445881518900173848766))) (node (node (node (lf 1335435) (lf 3326251) (lf 1335435) (lf 1335435)) (node (lf 97318121824421) (lf 954870336271843392) (lf 97318121824421) (lf 97318121824421)) (node (lf 1712329) (lf 16577708126) (lf 1712329) (lf 1712329)) (node (lf 13429734148749317144652) (lf 1071944679626932256) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 10134659219) (lf 3342685) (lf 10134659219) (lf 10134659219)) (node (lf 16174817457) (lf 1117024658312331376) (lf 16174817457) (lf 16174817457)) (node (lf 5839151123) (lf 130851414065166) (lf 5839151123) (lf 5839151123)) (lf 141303419117745)) (node (node (lf 85232590957989897477251082) (lf 900827138058944536) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 16711622825) (lf 9372026940224896368670) (lf 16711622825) (lf 16711622825)) (node (lf 14967070875) (lf 108863462883376) (lf 14967070875) (lf 14967070875)) (lf 17114833147)) (node (node (lf 8191210140627843072142) (lf 1144001176099864606) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12819325087) (lf 9298276011418640646208) (lf 12819325087) (lf 12819325087)) (node (lf 6778560549) (lf 78069889318926) (lf 6778560549) (lf 6778560549)) (lf 141304359002361))) (node (node (node (lf 4764852231) (lf 3391803) (lf 4764852231) (lf 4764852231)) (node (lf 15906349221) (lf 1026930679290298440) (lf 15906349221) (lf 15906349221)) (node (lf 1695883) (lf 98416223354900) (lf 1695883) (lf 1695883)) (node (lf 69826572574823) (lf 891809487940780080) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 99516339658901) (lf 3244397) (lf 99516339658901) (lf 99516339658901)) (node (lf 93091568007182266614972436) (lf 8412426949922274918424) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 16443482325) (lf 87971265249306) (lf 16443482325) (lf 16443482325)) (lf 2023635)) (node (node (lf 51129237069845) (lf 878294296783290396) (lf 51129237069845) (lf 51129237069845)) (node (lf 1548349) (lf 8486403086197690269736) (lf 1548349) (lf 1548349)) (node (lf 9298154428528259072156) (lf 13959299140) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 70926889361469)) (node (node (lf 10805829785) (lf 878307492130979886) (lf 10805829785) (lf 10805829785)) (node (lf 96718788228421268019740704) (lf 8855464092651374805076) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 131407143526599) (lf 6493947549655459119124) (lf 131407143526599) (lf 131407143526599)) (lf 17248952513))) (node (node (node (lf 13490266265) (lf 3342661) (lf 13490266265) (lf 13490266265)) (node (lf 131403519221927) (lf 1080980468130512980) (lf 131403519221927) (lf 131403519221927)) (node (lf 15906611405) (lf 1112503468981616688) (lf 15906611405) (lf 15906611405)) (node (lf 9372026984762365821102) (lf 936857579513495620) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 10268893331) (lf 3252619) (lf 10268893331) (lf 10268893331)) (node (lf 1515687) (lf 6862999529118679597084) (lf 1515687) (lf 1515687)) (node (lf 1761493) (lf 103364830920736) (lf 1761493) (lf 1761493)) (lf 7852564533)) (node (node (lf 121506840682645) (lf 1080949681804935196) (lf 121506840682645) (lf 121506840682645)) (node (lf 12685107381) (lf 8486403089496225153070) (lf 12685107381) (lf 12685107381)) (node (lf 14967087313) (lf 140751448047696) (lf 14967087313) (lf 14967087313)) (lf 9445872513899808129212)) (node (node (lf 10773348921001831055364) (lf 878307492533633076) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 9445602263833815416992) (lf 12013649934) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 8121016361) (lf 990873288056537108) (lf 8121016361) (lf 8121016361)) (lf 3326223)))) (node (node (node (node (lf 548883) (lf 3490079) (lf 548883) (lf 548883)) (node (lf 6912598055) (lf 1026927929907249210) (lf 6912598055) (lf 6912598055)) (node (lf 8486466157489772093634) (lf 1466436) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7449960491) (lf 936836688792338464) (lf 7449960491) (lf 7449960491))) (node (node (lf 927837191354310794) (lf 3490133) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 62126769446953) (lf 1080989267981631588) (lf 62126769446953) (lf 62126769446953)) (node (lf 14966972559) (lf 84671925010446) (lf 14966972559) (lf 14966972559)) (lf 8657969233)) (node (node (lf 101715631349909) (lf 3309953) (lf 101715631349909) (lf 101715631349909)) (node (lf 8120705081) (lf 9150666010240467468316) (lf 8120705081) (lf 8120705081)) (node (lf 6241869907) (lf 11811553322) (lf 6241869907) (lf 6241869907)) (lf 2023639)) (node (node (lf 88521357582479) (lf 963857191004717086) (lf 88521357582479) (lf 88521357582479)) (node (lf 8523358271) (lf 8412616119798322495546) (lf 8523358271) (lf 8523358271)) (node (lf 6913040483) (lf 9445426598155821203470) (lf 6913040483) (lf 6913040483)) (lf 70927023841393))) (node (node (node (lf 1597603) (lf 3375413) (lf 1597603) (lf 1597603)) (node (lf 11879653541) (lf 1035935129564659776) (lf 11879653541) (lf 11879653541)) (node (lf 745539) (lf 16577822828) (lf 745539) (lf 745539)) (node (lf 15906726117) (lf 8781587015776552484896) (lf 15906726117) (lf 15906726117))) (node (node (lf 14161207443) (lf 3277151) (lf 14161207443) (lf 14161207443)) (node (lf 483379) (lf 1135039060579942512) (lf 483379) (lf 483379)) (node (lf 14430134419) (lf 90169885884436) (lf 14430134419) (lf 14430134419)) (lf 9445818464107209818288)) (node (node (lf 102815008776339) (lf 1026927927625547800) (lf 102815008776339) (lf 102815008776339)) (node (lf 34638710399019) (lf 7379481348182792060968) (lf 34638710399019) (lf 34638710399019)) (node (lf 1810525) (lf 129754184122416) (lf 1810525) (lf 1810525)) (lf 17114816747)) (node (node (lf 2214846493) (lf 900827139132686376) (lf 2214846493) (lf 2214846493)) (node (lf 17114325151) (lf 9371909869724328706120) (lf 17114325151) (lf 17114325151)) (node (lf 130307497681061) (lf 7674638246268285353998) (lf 130307497681061) (lf 130307497681061)) (lf 17249067257))) (node (node (node (lf 1237127) (lf 3326269) (lf 1237127) (lf 1237127)) (node (lf 15839232164) (lf 1080973874818842696) (lf 15839232164) (lf 15839232164)) (node (lf 1794187) (lf 806241101060374560) (lf 1794187) (lf 1794187)) (node (lf 110621361578709332567834702) (lf 1153018270220582960) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 7822122132367603810436) (lf 3162479) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 134702322458773) (lf 8855473066865280729112) (lf 134702322458773) (lf 134702322458773)) (node (lf 1761367) (lf 103364428267546) (lf 1761367) (lf 1761367)) (lf 2056371)) (node (node (lf 51131384602653) (lf 878304192388087836) (lf 51131384602653) (lf 51131384602653)) (node (lf 33539064504349) (lf 8486529186987256873000) (lf 33539064504349) (lf 33539064504349)) (node (lf 12913288357382577635406) (lf 15972810820) (lf 12913288357382577635406) (lf 12913288357382577635406)) (lf 141304224768237)) (node (node (lf 12953329821) (lf 1026916381881040942) (lf 12953329821) (lf 12953329821)) (node (lf 141300197744829) (lf 9150621006130030886998) (lf 141300197744829) (lf 141300197744829)) (node (lf 1108016365720846502) (lf 8117261028144852451348) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3260675))) (node (node (node (lf 900812294652477572) (lf 3260743) (lf 900812294652477572) (lf 900812294652477572)) (node (lf 131403384938639) (lf 1135023667417153620) (lf 131403384938639) (lf 131403384938639)) (node (lf 6376005711) (lf 1071955129416925232) (lf 6376005711) (lf 6376005711)) (node (lf 7584211053) (lf 1071986461069115460) (lf 7584211053) (lf 7584211053))) (node (node (lf 14429642899) (lf 3506553) (lf 14429642899) (lf 14429642899)) (node (lf 1466535) (lf 7084387479601361141788) (lf 1466535) (lf 1466535)) (node (lf 2040023) (lf 120957017227296) (lf 2040023) (lf 2040023)) (lf 16712114389)) (node (node (lf 990895282853224602) (lf 1135014318951071772) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 139100906021021) (lf 8855464071760653877294) (lf 139100906021021) (lf 139100906021021)) (node (lf 2105567) (lf 140752253354076) (lf 2105567) (lf 2105567)) (lf 115457138711704186634747998)) (node (node (lf 99517145063587) (lf 1026927929504596020) (lf 99517145063587) (lf 99517145063587)) (node (lf 680003) (lf 9933086740) (lf 680003) (lf 680003)) (node (lf 7584129065) (lf 8117504222524730900500) (lf 7584129065) (lf 7584129065)) (lf 3277077)))) (node (node (node (node (lf 1138821) (lf 3309861) (lf 1138821) (lf 1138821)) (node (lf 15503515811) (lf 1116994971498381370) (lf 15503515811) (lf 15503515811)) (node (lf 8486466157489704943750) (lf 16577511494) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15906726115) (lf 7674638256163890004000) (lf 15906726115) (lf 15906726115))) (node (node (lf 5436219407) (lf 3424599) (lf 5436219407) (lf 5436219407)) (node (lf 11879702697) (lf 1135032463510175844) (lf 11879702697) (lf 11879702697)) (node (lf 7583965261) (lf 96766553096206) (lf 7583965261) (lf 7583965261)) (lf 141303419363565)) (node (node (lf 12416393365) (lf 711652313336627224) (lf 12416393365) (lf 12416393365)) (node (lf 12953526453) (lf 9372080982320913285148) (lf 12953526453) (lf 12953526453)) (node (lf 8255168603) (lf 13959299114) (lf 8255168603) (lf 8255168603)) (lf 17249018101)) (node (node (lf 105014032031887) (lf 1035914785042776094) (lf 105014032031887) (lf 105014032031887)) (node (lf 4228243487) (lf 8855337980866691924032) (lf 4228243487) (lf 4228243487)) (node (lf 15504007331) (lf 720654010268516366) (lf 15504007331) (lf 15504007331)) (lf 70927023743041))) (node (node (node (lf 4630683653) (lf 3506485) (lf 4630683653) (lf 4630683653)) (node (lf 58827026554915) (lf 1116999922857476160) (lf 58827026554915) (lf 58827026554915)) (node (lf 1695949) (lf 17181335680) (lf 1695949) (lf 1695949)) (node (lf 16175177957) (lf 891802890871013412) (lf 16175177957) (lf 16175177957))) (node (node (lf 29139004497941) (lf 3514795) (lf 29139004497941) (lf 29139004497941)) (node (lf 1532083) (lf 1144046259834699888) (lf 1532083) (lf 1532083)) (node (lf 46734814781461) (lf 9932668948) (lf 46734814781461) (lf 46734814781461)) (lf 111830139851395718072385586)) (node (node (lf 8043618172539944263818) (lf 1116976279800709144) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 94905178124558541550665770) (lf 9150368779262130241576) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 12839492372788973043788) (lf 108864268189756) (lf 12839492372788973043788) (lf 12839492372788973043788)) (lf 16846119099)) (node (node (lf 4362346527) (lf 1035935127954047016) (lf 4362346527) (lf 4362346527)) (node (lf 35738221944865) (lf 9371972920119112007752) (lf 35738221944865) (lf 35738221944865)) (node (lf 129757741858980) (lf 8117414147233648443406) (lf 129757741858980) (lf 129757741858980)) (lf 17249067201))) (node (node (node (lf 11208351879) (lf 3440961) (lf 11208351879) (lf 11208351879)) (node (lf 61026184060971) (lf 1144024264971190283) (lf 61026184060971) (lf 61026184060971)) (node (lf 5436448837) (lf 114361222430762) (lf 5436448837) (lf 5436448837)) (node (lf 132507192090799) (lf 8191291214212866113584) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 7822230220957885309060) (lf 3285391) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 9002839869819446395028) (lf 8412426952121298173980) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12618104419007622332438) (lf 120956614574106) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 2007157)) (node (node (lf 10478164998020239958042) (lf 900827138327379996) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 68723839311925) (lf 9150620980841263448104) (lf 68723839311925) (lf 68723839311925)) (node (lf 17114587355) (lf 122059079008326) (lf 17114587355) (lf 17114587355)) (lf 141304224653533)) (node (node (lf 2885984291) (lf 1080971124630487086) (lf 2885984291) (lf 2885984291)) (node (lf 141300197728417) (lf 9298240002412830916708) (lf 141300197728417) (lf 141300197728417)) (node (lf 7584145509) (lf 738671707312914452) (lf 7584145509) (lf 7584145509)) (lf 3416479))) (node (node (node (lf 122891) (lf 3244363) (lf 122891) (lf 122891)) (node (lf 1071953480082833550) (lf 1026938375871692886) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 7449731143) (lf 135805524607044) (lf 7449731143) (lf 7449731143)) (node (lf 8657969263) (lf 9445669823322025230406) (lf 8657969263) (lf 8657969263))) (node (node (lf 1253401) (lf 3375485) (lf 1253401) (lf 1253401)) (node (lf 2023615) (lf 9298023790048298139676) (lf 2023615) (lf 2023615)) (node (lf 1745097) (lf 140748226822176) (lf 1745097) (lf 1745097)) (lf 16980549813)) (node (node (lf 18144022454287) (lf 783713205909569566) (lf 18144022454287) (lf 18144022454287)) (node (lf 12953559197) (lf 9371981913024715604014) (lf 12953559197) (lf 12953559197)) (node (lf 17248805025) (lf 130857722298476) (lf 17248805025) (lf 17248805025)) (lf 141304358887647)) (node (node (lf 125906229436579) (lf 1116991672963498036) (lf 125906229436579) (lf 125906229436579)) (node (lf 1859779) (lf 10737836064) (lf 1859779) (lf 1859779)) (node (lf 8121098313) (lf 7305631313796454940698) (lf 8121098313) (lf 8121098313)) (lf 3424537)))) (node (node (node (node (lf 1204359) (lf 3162411) (lf 1204359) (lf 1204359)) (node (lf 2751782949) (lf 1144021520219095098) (lf 2751782949) (lf 2751782949)) (node (lf 5436416071) (lf 16577593424) (lf 5436416071) (lf 5436416071)) (node (lf 1941613) (lf 846764695439769632) (lf 1941613) (lf 1941613))) (node (node (lf 1543675923) (lf 3195229) (lf 1543675923) (lf 1543675923)) (node (lf 132503030849705) (lf 1117019160754192486) (lf 132503030849705) (lf 132503030849705)) (node (lf 16174948553) (lf 114358739402766) (lf 16174948553) (lf 16174948553)) (lf 141303419363505)) (node (node (lf 1269787) (lf 878300893584719896) (lf 1269787) (lf 1269787)) (node (lf 12953526441) (lf 9371846796239801221150) (lf 12953526441) (lf 12953526441)) (node (lf 16846135515) (lf 15972810794) (lf 16846135515) (lf 16846135515)) (lf 8523849851)) (node (node (lf 7010483411371519295630) (lf 1116979578335592478) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 12953575599) (lf 8855473088855513284672) (lf 12953575599) (lf 12953575599)) (node (lf 55531981545509) (lf 9445453619753585475598) (lf 55531981545509) (lf 55531981545509)) (lf 70926621089857))) (node (node (node (lf 11074183301) (lf 3424567) (lf 11074183301) (lf 11074183301)) (node (lf 10994736881380117200906) (lf 1144021520621748288) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1679499) (lf 806241099852414990) (lf 1679499) (lf 1679499)) (node (lf 15906676941) (lf 108856349327402) (lf 15906676941) (lf 15906676941))) (node (node (lf 83418980840616371454885892) (lf 3228009) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 33538661720085) (lf 1144050657881211000) (lf 33538661720085) (lf 33538661720085)) (node (lf 12544308438262509879316) (lf 122055723565076) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 2007251)) (node (node (lf 18143888236565) (lf 1143997877564981272) (lf 18143888236565) (lf 18143888236565)) (node (lf 1126004373065261234) (lf 8855247895680004816936) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 12839492372788570325020) (lf 129754989428796) (lf 12839492372788570325020) (lf 12839492372788570325020)) (lf 70926889607261)) (node (node (lf 4362346521) (lf 1144021519011135528) (lf 4362346521) (lf 4362346521)) (node (lf 96716463925156082222497824) (lf 9150666034429723279432) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1892455) (lf 8117504219226196017166) (lf 1892455) (lf 1892455)) (lf 17249050817))) (node (node (node (lf 11342651527) (lf 3195205) (lf 11342651527) (lf 11342651527)) (node (lf 61026049810447) (lf 963886881576763476) (lf 61026049810447) (lf 61026049810447)) (node (lf 7315497029) (lf 140749501890602) (lf 7315497029) (lf 7315497029)) (node (lf 140203773452463) (lf 891816085010546748) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 2080563219) (lf 3359091) (lf 2080563219) (lf 2080563219)) (node (lf 516119) (lf 8486258964412544385052) (lf 516119) (lf 516119)) (node (lf 14967038151) (lf 140747824168986) (lf 14967038151) (lf 14967038151)) (lf 8389566565)) (node (node (lf 103914386186389) (lf 963877533110681628) (lf 103914386186389) (lf 103914386186389)) (node (lf 11658900736126696718364) (lf 8412580084404233699374) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 17114587295) (lf 120960238452816) (lf 17114587295) (lf 17114587295)) (lf 139104127525053)) (node (node (lf 1017911383462019235) (lf 1135014320159031342) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 9445602264933595545776) (lf 9298276037806919712880) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 8121098343) (lf 8117360107336654782484) (lf 8121098343) (lf 8121098343)) (lf 3162383))) (node (node (node (lf 1269899) (lf 3178833) (lf 1269899) (lf 1269899)) (node (lf 1450033) (lf 1117010364661170262) (lf 1450033) (lf 1450033)) (node (lf 7449731087) (lf 1112518864292118608) (lf 7449731087) (lf 7449731087)) (lf 70926084202545)) (node (node (lf 10330428900450345598996) (lf 3539325) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 9076653869361316282518) (lf 8855392004271011168284) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 16711852185) (lf 11006410788) (lf 16711852185) (lf 16711852185)) (lf 9298276040562678857908)) (node (node (lf 52228882915343) (lf 837756401438113822) (lf 52228882915343) (lf 52228882915343)) (node (lf 16980091061) (lf 8412553066105004310580) (lf 16980091061) (lf 16980091061)) (node (lf 17248788689) (lf 5903624714399380570126) (lf 17248788689) (lf 17248788689)) (lf 140203773386943)) (node (node (lf 125906229469349) (lf 1144013270727770164) (lf 125906229469349) (lf 125906229469349)) (node (lf 97926681079912863791333380) (lf 12013830180) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13282196226605658701864) (lf 8117360110635189665818) (lf 13282196226605658701864) (lf 13282196226605658701864)) (lf 3195163))))))
set_option maxRecDepth 524288 in
private def p30012 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x248c51285650ae237146ea4a2589ee140c393870b0f0a0bcc6bf857d0a8a2892144cee70f3e2af4385872710623d0450b8389153e13dc28184ed14d624dc53f830d01ba1c1c2518f0b0f0a3bd417983af075a267c4ec81b51df20a2435e86f70ba227dc20283491e6e135a785c07f0aca15c46e28f809df31c2c7a0893714d61c9c01280170f0a0b941798d7f0afa15144b580cf1e1535fe3938ef8953f1c2c7a08727153e084c6bf857d0ae21e141728f851df31d943b082471df208d27c2ca510de63e126bfca9f14a21c9c38584470052009400e80171eba267c7c384df08221e1444584e709e2137417685c714d624dc36a81b50dee27dc06980bb1afd3e1e78b8f858bda2a4254fca510bc22a7a7c0c8391f013bd6393870b08a2111c77a4f838e16156c3c282f509c93e060b6896a9eff02dc78fcf1f11252af63cb879f1dce3d6455e4f7d84220a741394f098e123c227bdc8ed10193de601280171d793dde00e80171eeb046c0354f73875a1974108827c9ee31b343b24f598e123d061938f089deb1e144458ea5875a19926fcc31f07460aa41ef471b8e120c9c38d4df58e121c6a40dc2e11d4a206a4ffc9ff017a29c26cbc14502a2335a41ccf411de920c61d48f58858b0ab403f8831111a0b1425f83470a5e05ba3edc7db1071224e15682c491171c2c39387808fbb038c380807f00fa1b6c25184bf11161f7444984d71b2e3dc46fa841b1bf13c1e47d888c9dcf3c1c7734f7181c605fc7494d979b32106c6cb4f6799d633a420d8cec9e8301fc7a0807f1ecd3dbe03f81cf06e605aa7b6cf4702013dae05e8f69835e35fa781c545039e3c0a7b3c13f029a335a7b2c0b712f53d8e15a8375062e1bdc16a4f0380fe3c0a7b0c70d1e2d371603f8025002e033c069838102dd24fe03f816d0f2a24fc4b881bb1b8928960128017019e01fc03e81a112a2289449189831e1706b405c8d7e9bab01fc0b68951035a37167a08ef49aff01fc03e8d7f1baa05fc6e2477f85ea1c9c3858447003a1dfc32c858d093e1a6420987610d7e1bd4272850895572aac3cd879914612aae555879f1471237678580fe903b237440e4f5f87ca0b9c1394f5d80fe01f47adc55f03413d6603f8f57856e1ccc1a24f55862e0f7a7a9c6390ecd3bc615b836306792a0e06e80db15063bc44d14f5190ae3d3e47688ea9e9b01f41508f449e971bcc3b24f4982063d1e3fc88ee85b30ad416c4f458cba09da793c07f056e3c9a7a1c6390499069631b82068343068417a81a49bef37d420e8df69e8333bc79fc147198d3bd603f8ef49e773cec4184f3d8de618cc2d986cb0ec13bc61d78ef09de725ac4fb807f1e7a0d6c1a78ef29e7b25ac4fb8025002e24dc06680b719693cee3eb87f502013ce637b87649e6f226c1df8f358fb62162799c115019d3cc665d8f2f995a02546464f2d80fe32aa795c11b00d13bd677a8caa9e530efc78581028fef23b43fb4f27873a0cf2778c07f00fa03cc778483b85c220ec3ee8f258fe6040a791c7090dda3c5c173871a9e431c24378831d0e353c7e78c80fe9e3b23ec3fa48df8fba237c35b4f1b9dca1fca78ccf130fe93c5e2ca85d08b7b0b842de83be9e2b2154789c8fb10613c4617482e500fe01f40cf857103513c3e39987849df71f7441d82e086530ca477d4f0d8432196c2e94f0b8fee23b442b4f098dd61c6a783c01d002e3c16281806c9e070dec0b74f018d9e0bfa77fc7270da93bf642983be9df714040374ef98e4e1d8412287649def03d417f4ef5995a050c65e4ded880e37b23fcc7d90ff13bce55c8edf142d3bc62b081a89ddf0adc38587330da93bb615a82d285af0ad416b4eeb822a01ba774cab9157a1e4451a4337855e0cda773c01d002e01a2772c903112509e6393878284ef09dc17982789dc7076c10d47ef91ae1fba770c52102691da615b833f0d860bfa168c2b505a11d9e3b486bb0ecd3b7e15b872d06852cf6187830916793b7615b833c9db70e2c1e382e10b7b3a9442945b78e1a085c2cb85ce87cf16dc35e85bc87c70f9c17283e29db32e845ef879117c13b5e37c85b29dab1edc1d1878489bf137c20848c190ca18043e9c7d311813b4e463886191ce2182414c2f307bd136638384d884c7098c170882911da20fa209c3f3082520ae46e882a9da3084c2e94ecf80fa0232766c07d01160234036806b01e60eac1928e8c9d971a1c763423b80f608ea764c8f3103d3b1e22f85a10c4d3b1646b88a29d870fac2d483fe9d830fac22f85a900720ffa412c7d310493afe30a84529d7b04340664ebb80720fac1ff81e91d73219440bc8b3102d3ade29186d4904323d44104e979d2e208275ac48509413ace29384529d63183c12b823a9d5f00e411085a703cd3ab647d88e090d323cc4344eab8cea189a754c6090c4d3a9e170882f1d4b240c41d4ea3845e01b2750c4650d323a7e24184a09d230ebc3938e908fbf23cc3ef4e9d82120bfa74dc8f30ff93a663ff8e9791ea1f8240ac8e710293a56242808c9d27128c26a4e918e16157c3d587849d1f12343344e8d8e1a084c17f4e8b87521ccc1a04e8989220242743c70b0cbe3a1610c85d484c3192410782609d073a0c5ed85ef16ad3a0e2eb85dd16b13a062eb85db177d2f3e3828707179d2d761c4838b16b939fe1818349078107ee0f681fb0061) (ReplayFast.packedGroup 6 0x2762491c07d1ee600a400e844703563d744c5850309e214142088923036e268c4c78977130e265c4cf8287080e1e6c72a498b836e06fc48b495d822a01aa4acc8ed106525461a68838927f02ec44948459206211248ec07d1b3e384412a8e1c92271dfc03e8d9f1c223874475825513b920e61a38349107227ea475c30f0e021b6438a88eb11da215c1e18347069a0d5c4f1883983f209223bfc3890716270a144cee705120a9414483750b0e1dfa3eec21104e60b9411a477f8c721aca1bac77f0fba0a2477388390af215b424f891314423c0c154837512a9244e03f807d0342261c7ac8a510f2a06dc52c8f7311162724350889781060a1c6c948398efe1f7477382891eb2225c41c891d127e244c28181b71441247603f807d034216342a289f2922701fc2b2893f1b8a05d40b689f2912f113c2238f03063e0aa41f28a6b07460e842c683750ac613b44aa48399dce0a243bf87dd1eb2111c014801d123a159449f88391442294426f8f3d0f2a291452c89230bb2292241cc1750aca1524227844700fe01f428184ed1b8a3c2c2b1816d10721c047b9895912a2244c4ae8949071a036c0418e93030a3dec44b493f8aca01fc4c585031b8a05b449f498b944229444c387951d22296249fc5651b8a3c2c41c895112863a4449f491d80fa1dfc3ee807f034216342a2891d130e140c0128017019e250c4c58917017232b23bfc2891dce01fc03e877f0afa15e42b28545034229ac4f98ce90efe151403f857d00fa15940d08ee7051215e453589f30fba28c24f9c9f312a206dc4a14a6b85520f8c3af86b2946301fc03e81a1123a262c1fc89930c660f9c11786b292cf0a94125491d80fe01f46788cc702fe32423bfc7dd08323b9c1448f591e7a1dfc5358a9107f2247451a8a3112ce25ac0de8ce89463005c20c801d1462299e0e6806a946329ac4b58971196e046c05c8936923b3d6478182a912d63ddc1bac025002e0f8c41c837501a91dfe20c82891dce1dfc1548f7712651dfe48e84f10e1e1f7477382891eb201fc5188dc5107205b44a8893f0e4e156c3c2877f111528c620c8f7693e706bc0de898292cf01fc1c1816e923b3b9c3ee82891eb21064284891d05520744499c37907c5247620c8447003a00a42088ee7051224cc48e870d04263c5c2f88a2a92671064223801d0052104477382890f2a24cc491891d9e7a2472499cf3d0be22a62491c70b0cb23b4248ec5e50be22a223eec4f709f61f6600e801700d50b1610985d085133b9c144891d14620b1427c86f50a822a9c3ca8ab30e4e1d941c184fb12663a444cd883114261bd42a087270eca259c09087d91e5a02dc1bf89f28fb31bd42a087270eca13ec012801706fe0332162c2891dce2474518807f00fa009400b8a67058a14bc2be85790aca15140d08967133606c43ec80b3019e141428184f1154e29343ee8a7a8fb301fc03e81a11336299c2238029003a3da405c89330a0613c42088f6714990b161448a671dce2474518807f12460b140b68171035607140e683470702266c49989f3061a036c37480bb1e3d0b1649182891dce24745188025002e0b140e6816501a61f5e15a83190dee0b4a162c0b314ce01fc0b78dc5068e0e04282850309e227cc5538a4d14f60c0c37488930e021e5425182c5106e2acc3eb87d91d222254447899b144a1074260492385123b9c48e8a31088e01fc0148025003a005c4b389231072033c282850309e22a9c2088a4d0f2a2acc4188e911426266c09081b11bed248e144896700fe25c44918a13153f0db476f49f790aa0efa491c28914ce248c773891d14623cb4090899b1e223a4455987951e122a9a4b8c025002e044406749238172046c499491d80fe009400b8f0312ce247453389231dbe284c4b889f703a2072449980cf133602e47b1812113e60d3c6e449f7863e009400b83e110720bb406a86f7153d25c62be82a307c5248e5338f0312ce01fc03e8025002e0d941ba8a1301aa27cc05e8923107215940d08f691335248e03f81c913360484655491d9e06259c012801709f6150427b89f709ee29342738447003a00a420884fb1266150437a8f0312ce01fc01280171dbe1d9450986cf153e03344f98839016e0d3c2c38de3083e3792144cee7004a005c1448f03123a13e437a84fb0a8213dc4b889230eca1b343678a9f019a29c255ec39f1ef92a7e18f82d294e315044ffc6f50999248e7818923004a005c4fbc3751eee033441c49718e4e0de43b2491d9dce0a2418f891d0e161c9c1d18ed50ae20de41f0491d9dce0a2418f8f59123a0ad437b837505a707e4169491d9e06248c03f807d004a005c06a891d0afa15940d089710f2627fc7b489a692e301fc03e81a114d627dc7b5899e923b009400b8f0301aa248c228844700fa20e42b881d1039225c45358ef3133e0f3448e8f7d0ccd25c60e481d10b0e15c401280171e06035422884470f2629c44ff89a70d1e1a4448e8ddd053a199a491c96b0f2625c248ec07f123a3da42c38a9f1246373433e8dd0924705fc4914a9f9be619f46f8491d817202f448e492380fa3232144c2891dce3d6451a8793147a248c37985eb1455289607184a309ad248e74889830e4e1c2c7ac8a35144a0b941928785124615942b88dd50bee371427b8a20944b3d6451a8a250bee2882512c4f70a06)) (q (ReplayFast.packedGroup 6 0xd1615b834486870adc1a147898e161e223c1c70b0f0504d603f813489670fd425947878e161e1a058c2bb01610b5615a82d48ba31c342e84e858e1a3a122eac70d0ba9173638685cc8b9f1c342e745d38e1a174a20ac3f3082910461f984108b330fdc2cc41df8572077a045c07d011525c603e8e9489cb1c3c272408d89220232364c6c912e13ba6242897485131e2c1444bcf8e022f3a756c5531d172354457c8d7115d39f6029810d007639e6212806a821f0bfc08782cb019939d624484528a3b147c28e4e73846608ac0c3c18b030e0bfa72ac10d158208cc115893b1caa074a732c26505fd236645988d89cc31db43294e55927601f41e8829d05fe01540444df3821a37ca70ec3d91c03013c7004e1187a209ac1554e0180a20bfa6f9cdf3019d37de30386529be7007c0344df187fe01ce769862680e301c400a80729bcb1d2429d4de385c21adc756883c811b01f402b826f0119377618c80cc9bab065417f451d8a3a1b524d3c9a708ea11dc73e4a7b94f633b26e8c8251009210e170885b10851ffe47a87fe9b93339c66781431a7537161fa84529b3f39843a18e649b17362c0a481511af9362e6c181451b15364e15b8e8a9147228c46b88629aff1cc43c24a3d8e9218a240fca3d103d2b060268ab9807601a2559c77904e2199a1a0c2b7074e0d02555caab0282053c66b4aab99de05246634a83856e0d0219fc2b7067d29fe190806891c3238435b480f916e203a53dc14119a929ae1988d1694b314e4528c89f1101231646288f511011ff63fe8a3d91e6217251cc04d1d9d186e30e861b0da9023e03e808e93b3081c16582fe934f268c73a847b1ce5268e238846f1cf1223678e888c933f00b4229499b8e5a0cfa4cbc3f70da9261e16580d293073b24461497f84fe09324bdc10d00d5227e47a889e92eb01f4026808a92e30bbc36885ce918323041ff480391ae200a4a8c9171149252615d82b90061232e45988cb0c5124ee0c7819105fd245e45988ca92071c2c1d48f0e8f0b1c2c3c2490186da1cb43b148ff8e3e1c0c3c7864b0ee1216615a80c706360b52419c07f067b0adc19e4375922e0d1c169837500fa27644a4878b106621644c189a3132e267c1e28853120624043e089751336269c381871f0ee21914325895090b325244bf893a906725244ec893b05a62164419897f130521664a489d9127625fc4d1483392921e2c48b834706ea0c3c1e4885910b623fc42b88ed106627644c380b312761b64449897112fe0d9c4bd497f86ea33942bb807d192e05fc696497192921e2c4ec89871276245c1a3813d05a60dd403e8385059a092c30f874b0e46339464b897f02fe15dc696494993b224ec1698d3312e225240908a391062280c50d879b142d28e67748a5114721e3451e4971930e04f41ba8ce509f225c24ecc13d130e0dd46728017004a071c4ec80ce94a31e543cd8ac0946b2aac51a8ab90f3a2a9a4ecc4f71eed263e2d38eba930f24ec1ba8ce51966051c2be8d2a9293260c4d1879b133d21f643e84349287217c440491780fe33341ba8ce5122e15ac69182d300fe01f46038c971a1e34b4198817f12860d644d1833d1435250e03f898314060cf61d3833c922f34ac0a48d228ae70e8c1ef42d3929215cc00b801d00fa29440e88069192e25dc0e481d1039e01fc48b83df05da33344a18017004a261c65980cd019e1bf41694987828a348a48bc1cf0392250c0e8807f002e00946668371019a32cc0a38d2b0ad634b40bf8f65122d25de03e8abc92a309dc4bb49498ae60f5c228843f002e0074124824d03a21f1c32181fd00d1250e4a18083129124ee03f8ccc926709cc10c866092271414035457399ca0dd64c78375127606ac49989511346261c2b9891292670dd40d587bf1265254649d81ab00fe01f40d08950939323d44624375930e06ac1ba807f13b123ae03f807d11d50dd649d81ab139234cc52c837514712966699893b036e06ac1ba89a294633c54449495192a2268a4fdc07f00fa0e84079819e93bb0e8c3da83e4927724ec4c7c9fb12a124ee4ee81ab146224ec4c183e3130e0ddc4a18579131d294600b801d06420c7c0344a4980fa0e7c7af4a3193ba24ec0d5807f130e15cc2bf8951131e260c4a1837702dd263e03f898f19990ce6157812106712886157833893f715b44c349f380fe01f417482e5033d244e03f807d122524ee49d89dd930e01fc0d589d980fa15b40d0493b939206dc39d893a939316144c34975932e1e2c41887b30f5e25fc4cd899f0e460d3418786d90782216442d88ff0e9617e42f5861f12ea264c4e1c1fd0495265e1c4838f12fe20c44d3498f828634aa4c5c9031201261e03e8c97012a34a24a8c07f00fa254470081771b61254603f807d02f205f46c3493b9a661e743c8899b0efe269a49bc51902fe0492491c2f507c924760e783e290bf23d442f491387420f94174819e91d70eac13982f9033d1dfe3bf8ee6912f22a4479887e907301f47a247d990b2216c47f477f924620c403e8f730efe225c3ec850109da20e450b89d9126e29fc4a88287061a0374794483990621dfc18788eb1436277449d8a8310720a1c79447d980fa3dcc49188970fb123ae3cd88ea912f20c403e85030a0a3ddc7ae8913123a1e6c4ee88971345247603e89d9112e267a489c913123a) (ReplayFast.packedGroup 6 0x3fa44d34fad9ea20f02261c4c3098f131c7d65039813a034a81bcec50a6d40d60ac818d134d40ce2478193011540c63f8887e919b206446650079572181c80347cf8f9e1faa817c1d703cd40b624d886d110540ae289883e91f3064c47c50299106126a761c039103e3b0a813c0390b4e3abc75c83fe9be30fac2d086871be1409600f806ea047149c0d34ec388be3b0a7e6cfcd08a5408630a8666a03f234432850058df640120fdc231045207ec80ec0a705fd406e7d2855095071cb45414ff583ae3fd280cc11515813fd601c8ff4a01b181c8068eaa9ffb01e4304887d100e209c7fe50179d72079a7d4c4771f51405673290138336022a808c01f01a53ff67fe8124a01f1824313900d922e20f2805c0390b52100a804c6090fe1401e4368840a00b080c77650038c1220fa800c6150d2e1ddc330423b8c1208ea7ffc42511c93fe622e8ff907f92396245805311c9121e02983f3084a121a7fec00d04753fee22e84bb1f223fe64518f889fef1d0c29f4ff59f3e3ae47574ff38b4237c27f8c81f07fd3fbe43a889c9fdb02844c34feb8e660ea43c14fe9874e04e27c8c0371f213f9e12f8f688fcb23643f240139006004a755c5a91d553f860268e6511da3f827f2ce9b130d3f8e17f8fe182262b02755c6071d553f7e08e810b05fd3c7628989871d363c727eec6091d953f6e23d87f091cb104447284129ccb022c7328ece9fb309bc13882fe9faf047416a4fd5809a28927e9c19b033a0bfa732c3ab1cc93f4601e804d1d453f3e0b080a902713f3609c8735067d3f2e0fb8030930f05e428c8124822f045c4c34fc98c1e08ea7e3c49101153f1602a805705fd37560cb8dd49f870ea4399833e9f8300841034fbf8c363aca73ac3f31ce93bae01d8eea91e705844794fbd80ba0bfa799c0a909b700ec2648f328967136c2594fbb8c0e19243134fb98c2a3ace03f8eb29f6f084413a433386660cd46f14e758c2a39d27dac31f04693ece0c9848f12e93ec6248808d127625d249bc491126d3ebe23b85c308113eb630c86170da93eae06680cf0dfa3bb2786c60f03ae3c327d4c60f107d3e9e2f88ae29f4b20fc4554dc588ee3e1206bc4dd0965034606b801901a114a629486d48ea31d6c3a8851d1b8a1b527d1c1891e1d3e4622e8f909f43122c7674f9f883a3e4a55cc47715713e7632888d111a6208443688cf1f37002420641c1809a07040c8818f1f3323b40344f9788ce3e563ab86429f27169c1ff4f9189760ff23c4c3a90e661e227c7c08b00aa0bfa7c6c80308693e2e01e804d045e3caa7c4c50d0a713a7608c8e9c9f0f10647ba4f858b4e10741ff85c310ba21a42064f5f9ebe3df278ac0371e29219e029806a8fab1f544334f81922e1f427bec0a1028e04927bdc2ff1ee703b407880309ed702840924f69810a3a5c11d4f6588c21d0c345862c9ebf1ff47584f5d819e3d1600f806a9e83075c11d4eb3891a3aca79ec82100ee182412a883f002208ea79bc60903ae1f5443e4f2d823601c2794c50d1e233c4411d4f1d913a14e278bce0100d13c563138ed31d613c46413887c9e1f05644d34f0d84be08ea785c8d90b861942781c50d10f93be60ed80309deb144c0934ecd82b223ca758c4bb0805042608488ec821f00fc0874e9391b21942740ce9b0a26049400787f09cff144c70ec0a102512ae62e1840c95671034328887191b221c2512c03d045e01a24d3c0a90269268e1e88e1c9337043455c493784da3b3a487c489082123ee248897491f309b4248808e91eb122c02c809091e702a406748ed845608cc17f48e78916016404548c187d62302472c04d1d99238e3c58df491c3124455948d78e0e289226fc079126d121e24384de847301ec11c423f80f608fa1fec3eb07f908f603d823c919f01ec758440187d61002201c3eb08050fee1f583fa87ff0fac1ff44d58e0e135245fc7071d251c56380871489af1c1c26b47738e061dca3b7c7030edd1dc63818770824701e4091412980f204a2093c079024d10261f68408881b0fb420648b98bb23a02092c07902490b0e15682c2858f0ab4163408580ee0212205c3ed081522de1c48e7e91670adc4cd4873934e216e23689a2814b216c05247fb90b61fea428c8ed10e51fb647687ec8fab21443ea484f90a2213a413c851104d20664288818900f214440347e790a21f9a41fc8f5107d204e47a8812913322dc44c488f916e223a405c8b7101522a647d88e08f9f23ec3e7488991f623e2423c8fb108d202647d88088b2722cc2c9487b9166243a254c8d70951039647380e48f9b239c3e6487991ce22fa436c8e710d91fc647987f08f9723cc3e5487791e6233a43ac8f311511ade47286b690e7238c35b45939172164a254c889095110d643c8434908321dc21a483f90ea10d241ec87b08691fc6439843485c3210417047ed907e0b823f5c83d05c103963f880e4814b1fb405247cf8fd60292009c7cf00251f563ea80128fa31f4400947cd8f9a004a3e5c7cb00253bce03f807d034137c622f8df091ff0e6447f42c58e1a0b1213cc70b04f13b863868f0c9bf31ed46fc4ed58e163b52768c07f1dc12cf61898b3c9d2b1c34768413780fe04da099c07f026504e603f8138827701fc09d441787e6105a207c3f3081d022603e80889d1301f4744409180fa02423c0c70b0f01))) (q (q (ReplayFast.packedGroup 6 0x3ef405e80b71522298427f892ca2330af400b80250dba1ba41608a9114c2331488bc4ff0199445606e80fea22710fc2238501094144462fc8f2115213d46013801713da081c40d82a314552e3e36e8f50907301f413b88390c8a2a641c7871f20aa2e3c3a550c191d6264a40dc3491035424e849892c86eb092c0f0837506fe1e9c4f68a91060636121bac1e1152a0dd41be89ed06061b8c1614375876625841ba8385051e07e44d94f6f8dc6224a7a6c3830a8a1f6603f816f12c20d2c6e443c3861e1b641a6872307861f643a54d95941a20c454c4d919e4e43e45158287139d35f64f6896100fe005c012807d0f1a2a647a689dd0392273c0e88993125a03340418121016e35f26c2c6dd058527ee37b8eec90370d5c50683cb953e2a52188c2a3049906ce063816a835f26cc03f8027002e01f407d81e1040e0dc487d824d141a09fc14c82af139e082c1c881af132627ec1d0819f14ea03640748707125a0c4440d90c0835f43ec5068083079606cc0d78f6f12590f2e03f807d1b2236541988d8481f701fc03e824b049e0a641b8836307960ddc4e789ed141a2584105839101f6264c04181af0242361207dc305055a01fc03e89fb033e29d406c80e90e0e3bec49687f3037202dc07d4f6f92c2031c7b74f818c12075c7c08626a1f301fc87c510f8e462882886c3ad0f0d442e3c887738e3e1dca883c28b05260a448835109874a199a883c9cf145625dc4d94f519ea23ef254fc07f153d286e429898b0ee1280e0d4899293c7280c4f18357143508f67648e9b047a08e4219800d0251410636c9040808b0c6437d81ff05ad010e02180450fd944161d083e091bb23741e35103863a0b52880c31d0de23bb287fc451087e0c640fc8249049e3bb415286fb0dee190a87ecedd06860b9435d8eeca1f70d8479350f9874a3b7287bc1d71d75210643088408ae70c8c3d88572a1030eac840495d8076257274cc17f09be3a645a250cd8a260cc48668dd120bd43d619282fea1e70ddc1f147a387721d1c3d150f183ae233a877c75d0da943b602c8030a1d7112c335435d87720d7282fc60f20bd43a6245805911ce10440ba84cf0aa1439e18d82d09c4b026471250c780b2221c86388d90866193a842c459210943960238ab8a1c7294429d50e1889600c2818d0310935437e08a8070a1bb00842db8412a1b7194446dc82711b54366240842321af014c20950d5809a25c2869c04d046608ac49d808886bb1d1c1ae443189ee01c2217c42f001e10c4866833121a32014867c825047d433619881490251432e18c82d0a17b183c85e50c98b6216bc36a50c78916221c43f88d910ea154c2a78175099e024420b82530b7e1952862c1c511cd430e23884571f22250c81d50c186220892421c2af0726210a4cfc07f0a560cec4cf443580f218241988435107a200c4128129001a41c285fc513028604926f2c14f0a1a11846f25043918a189a1fec3fd114614da16ec3072085041607188be81fb041416e80fc9f7b0c2438a405b80b63ef285ec76d0c9d42ee25184bea173163c6f150b780b2122c20850b586420f824cfc99f02713f0600a8fc0a02300ec8088068881711e420550b38ebe1d742d950b182d20342857c6db0e2936ee2a086f50ec1368e2af83af0f0d36866dd8da10b42368a6ddc5a70b4636ea856c701062a036c3f650ab83b61124227803d00a200c2854c45f08ae358a853ccfd03ae3442807c07b201d429607481a8a127032c849462d841e098a312c625085a18b2851cbe9012e307a850d099180d427e01b909aa13b200c442509b88be168421083fe9e8f3d1c08150999836025c5f350979a8e025c64d5095902a200275cc3ff03d73ae40f550938dfa0b5a848cc8d012e32ea847cd2f194a025c6b1508d81da00c25c7c88912092e163ed86b6968b011c23c8084869f2e3c57c834f170917ee2fd8b449617179c585501d908a23da5acc70d0e1619825a5c03f01992d2601f80d1019e0ad480e45fb96922d2c2fd85ed16a52d2e5a48b590bea2f525a4c5f70bfa17c45a84b45968a2d245d985f3177d2d262f785f917692d165a48b4b0bd62d12845c60708e21fc2844c175099e1552843c1991dd14216286846f107d400e03d9002a107011c20640f181e203a4035508180d601b41088fdea0ff1db42a9440b808e102a73fce7f017e0d4429e4f7d8a263df283ec4271d41229e451853c909f213c453507b900e229a83cc42700e141de1fe88a30a7141d6086803b07a20f541ec8fab1c02029c7cc507383123ba2838c609047d41be2488ecea0db124451c506b809a24da79dcf3b058d41a632d82190b9d419e1088234a0cb149c09b47298e521cac229506387321dc2830c2710322023a82fc2570479417639387ab0ec1416e3928a20a0b31b8429a874ca0af073c1b983e09f4301647d050558e3e1dc2829c6e1061a0d5c49f505180a61044278806aa09f1ea41d6865d04f1413636d80ff1e8f3d1c38a504b8f220e3c1e150498cb21e1a823c38d078541161c088589f5b1b6c3ca8fad0e29410e05d80fe868304ac1a04b47a0862d2c5a385d91689410e82185f30bce2ec2821cbbb0bba2ed244bc46f0936225c2a750418f360c3c38a8f51078540fe3938784a07b143429d50078a3612342294e8f87da401a3bbc7771d1d40ee33e849a9fd3) (ReplayFast.packedGroup 6 0xe7c13d4a2b8cea1942506c8c30c55280e298862293e714342a849ed8902108c1e549cf8c96154a4d9c6fb0b65265e01d810d1d99264e752866092f721741ff4977884a3baa4b0c4670ebe24cc2b281a2926714840b18546925b115c23886791f3e24464a1849a91ff05347fd410991fe01ac084806c91ff01440278e9d11da01c247bc18d0a4e056c09a43cb88ca0f2a475c03b12f5238e0868a2491bf00f475148dd9dd2435442ac3ab04e9214e0268f749073170c4604833807637ca418c4810821206e221808a8fb33abc3dcc81510451ea606080308e9b237c47b874c8eff0fd44cb476f827e3fb2334c6a11d3d198e1f6850d08ea1fc2223c55f0f090f6e293903487971a942504375a02e0ffa1b3c50d1fb50c4e1f58ff28623107c55c42d3809a3ba484090d4851f19a4222866284fb02a409941af87e6017477c40cb8dce224a03acaab1b91010e37e80cb1fad009e18a90ae804b00940218a2a804b01fc0138a9500ea0d1c76f8a0d0696258401285891e9901d60138a95004a1e2c0218a2b051e06bc54c87a7152201d418788571e9e1c5436e837f13d906be0138a95035e2a7c50641af85a6273c39280250f16010c515838f051e01d4429898b0ee21914422905b035e009c54a807d05360e0c54689610c8e0484544899304320eac13e42d38e4a00943c5804314560e3c147807510a6262c3b888571e9e06bc0138a950c962a343dc82a506fe2a444f68b3d0dba1c520d7c025008628ac3c5807d035e28341c4807510a621144c582d315321c9419b87710c8a09dc4e7825f04ae325a169c28f008628ac0d7807510ae25640128027152a1d643d4837515190a3e0218a2b004a162403f8027152a3b7c50680250af61f620d7c0270795010e0138a950f7e0092013c027004a010c3db8a2a81f703740814043804e20c4506834d004a1e2c3d781af00ea2a4442b86d91e9e1c52013c0271456010c4e7828f068e0d3407d428f8086273c54c802714560e3c38f80250f1601f42c4856f035e3bcc4c9807510a6262c3b8910b0c8a153413b8a7504fe139c2778a611f5a2a4203ac0250ade16247798993035e1e2c0db904680872a640138a2b004a010c03a85890ade3bcc4c981af051e06dc825428f804a1e2c42b88531e9e262c47f8a8d0f822a4436c8714835f0c3c1868a910a0a24b203ac34706ae43fc4f6404380861b643708a9109f22982021c9b3004a16241478961004e28ac140830b00862a4454c838f004a1e2c03a8347035d0a3e0138a2b05020c2c0218a9115320e3c012878b06b206be1e08853131623fc3e08a8c80eb01fc2bd816e80872a640138a2b071e00943c5807f0e2a23c42c4857b1e6a0f041a3835902de2582013c043004e273a021ca990e3e00943c5807f00fa25dc1cf89b300861f0c1508a9104ee09cc36c83130c8a0be438a88e913161dc43b7839b0a92280a021c39f05321144223807d126609da013c73b08a210fc0138a8d0c86010c151910705a5010e01289b3050a0b4c1ed81ae804f1f1c012c451002e0074223802500fa009c7738289152a010c54c87910f1a28ac5488abd063e3c84282850109f213bc4e789ed1bea24b45228a6101a629d420886bd01760b14544866b0c9a37b2021c043004e0a2454a8ee7089e10fc03e8831141a01d455e831f0746273c14782d307ca441c546837106ee27b47bc8d7d12c22a4447186ef14c2151c29a80bd1bb609546c1428f9dce0a8c03ac02705122a541478ee68087009c1448a951dce010c54c8075051f28ac3ce8a8d054a1dfa03ac0431532009c1448ee708a210fc6fc86430621010e0138289152a3b9c3c787910f1a2a345158a9105520f8c2808f76804f01fc03e8d21008634cc03a8347004e273c12a8d8f066236445064027808601d41a382491a66009c00b807d21f228341478a2b157a0e7c7aa8206851f0d1c40d834d13da2a5487f8f4313660a3c54640fba1f2283203ac07d195201d41b380431a66348412a89cf149223ac5158993036233da03ac3671a86010c6998d2108a210fc4b0837d070643cc4f68a9514560c0c371883304aa273c475899300ea0b0c0f0824b0c3e20e4321407586d628341c4837d13da0c0c4178f13108a215403a80fb208d20ce03e8ca886cf01f465480431a66025c19ac5871acd03ee0d581772181010e02182411a86010c120827f00fe3d440fc89b301f6283454f90fb1dba0d0c4198a9514560b941c386bb13260d6418582d512c202cc063892d01b606d446e40fb9a420cc4488404380860d1c12780fb1456206c4f690ff13660cd4506834d152a18e48888a8c866b01fc87e40fb8086348403f8335141a0cc466f4043808628ac15189b31a8609141ea80fa866b0d8c793404380860e241c78d948087010c4f6833512c20df46a143359222010c4f68d211872215c42a87f71112350c1bf8367152a283419a81211326416453086fd13e64104548831d09fe13a416b892d14ea02cc186911493e706ac0dd89f3212530e613f81bd0789244603f8cde808701fc0218cde80eb0dac1c18a0d221e2a52021c27f06060f0442a888910ae3d3c4ac82ad1a42244403a807d1a8632a461c8d0d048a010c6bc911912c20dac1c18a0d152a0cd4371874d11263ef42308513014200d45488f811e6e19b423991131acd446609e91191126)) (q (ReplayFast.packedGroup 6 0x3ec4044849b110221fc42f914302b6427c4675143a286074a467ccbd1956233c6615143879a09d2897cd07225e35ca89bcfb3184e32fc61280371f6244dc6b95133833644cc684913f1f6635c423784572286330473e8d59228b164c3498910a2873ecc6b88d6b08de115c7c888611106126c34a91418b1235e289fc57d033544ce0cd8fb31ae211bc6158c2f009a115c01e86930236214c0348425045208c46ac893b1f62126c0448d771d2a1ab4443887f04a6170c46c8869164619542a684089da70e7c13a462b88be0ffc769862aa1631f1c1f144c587461e1a259c4c5096541b626490b09f7b094c1474ecb8e6a0d0a6edc1790a32154a641c14106623e7a63fc331028a3872259c0ab0965319e19782388b3307742cc46298c1218a262cc07b1f79233e03c8dda83373b2c0cd88cf18fe41b46418c6722663162836cc6718fe41b4129898318b1233e0cd8bfd013230220cdc19b119e34a289ecfdf00d144d628c8434a267095c4c14285850a2192761cec32231260e3438982a0af01e428c8fa50aa1233e0cd88cf1a0644cc7658ec110ca117c2d48039050a345a467c19b119e10940f08c1b20ad233e899819b1d96354c4678d61226a359489d8115197600dc89b5135809a446e24891351d9d233e0cd803d183644cc0268ecb091e404c767808b0756039488d826f119e359289dc475007a117c89b8001000600dc7478cbb0a1a14646af8cd5099223ca89cc37d040d233e89b8007119e345a89bc5a10cea444a89ac68704a6260c68b51338336358a6edc5131bb544c6488909a959f01a410e8e9511822b3c01b80fca25f181c893512d90ca245c3124b6f96de0a1c5ce512b8b52444a894c0ad0061449e01c85a900e5449615a82b9040d448e0fc831906fa0b42890c5c320c1447e01c8f92a23701a47ef90fb856a0ae436086d10b66081a0cdc19b21f503e601d8107014e033a072c23104520bfa04fc09f009203e426980e4a217123c696506f82be04e27f6c0e905fd09c63b78d1a8337115c0268ecb22361a140cd8cfb1d82219443088251106441c696848f1d9e094c88c8d0e8337446c342910b1a4e11b4765906f04a6066c69886070b86194446888d310be21b488f419b807a1a146038457009a0fac248826f04e2343c03d860901163f7c034823105fe37540cd8ccd1a5a441c7f6887ea0df0134890906f1a61448634284571d9e123c6969107110221fc42f8869223f426c0008a90a23b21a455c511b8d1a3b2c04c911b04a6260c671511b809a3b2c671868d1306095c8378cf4a23318247a049838b4218244c1800700e5442e87d90fd1d96446467d8ec110c2220c22b86852215446676590fd0132115c6708ec1007216a4432828519c5444e3038072a223144c0a4843493073f744c1823aa217441c2438d2ca20f11bc24d50ff874a09d2830c60f20c1233e4678fdca1630b3485850fd87e6412c01e8ffea06b122c81a4285922e18241428ea89ed704fc7b54285904a205c81782851e8143ee67980991a5d3b2e7658c1b180e3a2604c8bf8833b09c40ce8e889f03123c0268f80a01b0fac80650f9a01e345a6f2c89d1bc943060a0833120be37447cf455182f214642a850bd80f23e3628c8f8d0edd42be51088470fd542360a6908ca12702a40af8b4aa11b12ec7c4501b8a1a406a7edc0791fb53d462938f50a117239c42a8fa0919f260c467508381323382830c2570ca1416e24590589d973b2c82cc421083a354a765d05908423abe68b8d631a52075c3048ecb119a3aba82cc4190842415e472904d807a340a7e7c5211f9d412e03e804d007a2522823c443086e13dc2a34fcb840a3f2a822c1731ea205ba809c055202540ee0cc8e89003e04ea81ac70d0e1e016420b5017831204da80ac42502363fea805c269032202227fdc06500e11ff67c887fd1ef92b060868ac09fc3169c779c1d706e9044e0328fa104d20994473848b07e6013403e803b1d622b044a481131fc23ccc746c70d082d01967d0826911ce122c835804d04663bcc032841308221b240798e8c9de708cc7d0826904ca239c24583f320d6013403e894911ca3ccc20b870d0b6e3bca7e4c1d71f913fce238867909353fb62378fdb8a321fc27dec50d0c1e3f6a7d6cfd5023a3ea6247804d20293e7e28c8179024d3e3e15d82b702713e162388cc29f0306640454f7982ba0624768801f01153dde11880689eeb02a40af803f059a0352294c52b0a513d7e02688ea9eab123c0484f51815204ea7a6c6fb1dd93cee35d86cb0b713cde49d8f8e9e671c3c07982fe9cc311ec7304f1d92220ffa78ac5c30cee3be63b68bdc9de7013403e88ed00ca423276fc42707953b3608a8fd49d63041c560437580720dd2755c3071e753a9601c8f849d4700dc7af4e9f88c23c52740c0791d010f0e3cd83c29bdb11ec85e4ddb88b6422a6e4c3152099371621290509b2b01ec7d44d9188e240ea6c7c0391b8936160a18f1c885f00442174d83862e415a2c9c0391f3d12a622f8eaa87e30fc42c940a5856602921f7c3ef095135f601b8eb099bf0c246c24c3988f2420a59ec45f20152aae24890608967148c259407388be01cc1ff4a9f8dee411254cc6ed0e352a56307823e9523107455c4a8d80a6108c46f4a8992860ffa53ac1611e65298607481a69493120421184a0948b) (ReplayFast.packedGroup 6 0x41ac025809f19c233246858caf1a0633e4238860f08ae42f42b28d06813f013404581751472094c04f842b085a115c66a8ced1976345c7b58dd11e81027e51c804d0116159401c817504d2094c83581a301d205ac1388873013e347c68b82ab925a3452138c4251ff507ae238846f1ae5027e0eb83eb013e447c432885d104a3a6c7a08fc908663dac661416ba322464a04fc07919ea3ac4678404b87d641ac235848f009633846648d0b195e340c6838cf900f2183c22b8f8c8097123c24583eb20d600e48cb807902d610b422b8c1919da32ec68b8d65183a354c6b085a70142075c2e181790ede20144008817104a0764430809f0f9a40bc0f48a950802012c11182c1096e0cca0b5c24503d60b94835848b007211ac0b582d1223e169c4328861102e220c138821d06ea40bc0048d1f1d4a3452138c04d04d202241d3846b232a19b431b86390936411c1a78d3883d741ac245848f232e07ac1298245223e169c42e91691d36338c1388cb083d7123c026808903460ba40748245007205ac155821d1d5e07ac85381d7057e32c2155c071208e1d5c88286390555465e01c8cd319ba24b466a516980720ffc40f9168a32b0134134808907420aaa8c9cccb1f9233728b4c1d71f923aec66182bf1a8107ae88f85a703d532262428ede990f321c64482fe9c873abc00481d71d4a390a7f1c68f09353dc635f8f709d63183c8b444db82d2136a499ceb11fc51d7e3af846709ee24ca8c8c81f223d463e22180870275463615f90f6a31703a40d151898c9e152c7d75187827604d40ad833ea1df1c34877516ba2d6447a877c6c91fbd1d4e3a990eea30b04ec1b581349e031b0c78041238246049c0068433047d460e0418ef492ef014c4bb5023a04604e2116c37d01a5089e116822705fd20c60298423106146067ef8070a2ff3b247a041298252003411f48b38e8e40f230cc245067e22cc30c8642a2c311342a35075821a458483a517d873a0aaa8bdc2531e8114fe3a3853ea2eb2d648ba5179815242fe0ac80cc9be705dc85f4431821a00ec2188df2820f041c78b5177845e2762749ce9310c93ef62df8fbca2eb0bfc02a82ab22e70e8c333517184ca09a47ef405584ce0152899c2bb2265437e0af89a693b3109c86f426b884e237a02ac26b05fd008601f9125004201544ec511b856a446a8b7c5a922321ee4817516d8c0e16843378072a2d7207c7e4509f8b86427a087c159021d45a628c8f10a2cf1fc444e903c86cf0d9c42e49f79e2627da8b2c47d0fe1458e7908206882b014c20a5161934628928afc6070ce2188a8aec6070cde188a8adc50d0a6d456624f86a8a2ab00ec8aa5157888610ec250410f8152043a8aac1671be544b62d4912d1d81454e344849aa22719c48895151845e3cb28a7c6091d8d189e30386730c4d453602c8410a2971d0c29d509380760b4a1f8c2cd212507660ec83f0a293250c7f95147865a3f3a8a1c331047944fe02681191f6140ee293903aa277181c3378ec6a02f05742909016822f00fc08b4fdb88ea3f6a813c1d7204d44de1fb81dd006144ce15a80d28a2f183428b87f0960717cc581512f8432174a84fc471213d41b608a906ca24f0474799511b862e0bfa845c21d1d5f169c1ba43138d0a0c4a751c5131d45214e02c848b08263e8410c908a84a310640cdc03d10a5005612880150832066c429803d1d5e340a826c47b1fb54036198905e83270134044401584a2066c8548d631a5244bc00a8d650c0e19d4893904c802b064c00a8fc68327064c0c48d6119aa01e428c911b1aca11ec806904ca237005488d512f84a234a46b1912f03350b3e26582cf01a544be0268fb30236214c6b084251aa61a1c88d8d650c0e44ec8938d02a2573ddc83d8f7ca13f181c328495192a21892804c67322550f5e30383d69ef33e444518f778a2612ec0a385389cb70b2c0684e5384a63b0a462c8c509352f6672985c31cb52f2e7ed885c96df1d243124acf83f203424bfc2570c1e075c788425188420942420c83f11a11b4e03d900884a30944697819b0da634ac3428fb31a5a1434237845707d6441c44090031a1d1b4e128819b1f6634b42378d2f08ae1b4c69886730336115c1288d2f1f6634b423786d31a62181c08d804d0356020404d87e90fee25fc67d803d10821094429497fa24e34ba420cd271a6234bc01e86ad0b42170c56746d39f6634b40268c0718120fac2488fb11ef204646878ccd19f601ec304851907af210476042798f5a09e21e9c9111f21046601e81191eed094689f86d307a60944026819b11d62b0408d9133059208d41088089011a16841f3868d0d5a07245b742c982ca0b2446743d38da6094436991330d1a066c7d983e70b4225fc356912f17660f4c5b783d7079a1e1c5ec84ed03922f2c2a68b2096df2e745b7828d20ce2d421e9c19b07a60b9417391330da616841f3868d033625fc356827516dd25fe026849112ea3b3c0ba818904a6260c6588d190ffa332a369c6d312fd2fc64628624978f0e7c1ef46d38336046c01e88530da6059416688cf89ee0342369c04d0336046c01e8069046244cc346913708de2f1c46786d30d821b448258bed184213342d985a10976298a5e3c6b90d8a1b1c6118bf10b66133425d85a10b121acc5e348cf809a00f4034823104521a3422b83eb1276)))) (q (q (q (ReplayFast.packedGroup 6 0x183c5e541d9832e3ecc83581d9202a21cc1e5825c83b3002404f8d62832f076486a825304ca09a40cb85158a2a18ac362c4191ff601c410e86c5083a3452362c03922dd18ae86a826904ca41ac31590ef21b118ae86a826504d2145430385a90af210743378cb91d3e355228ac009185630bc20e8d5904e33f7c138419783b23ba40ba90d504a600240cb82ab210e012c28a8ec319621ff42bc8d188a2b3ba40ba8cc10ffa10062bc8d6a832f10043038ec11d862194658819711b219bc2bf8e611a4110066608cf31a3a23fc307911f1ad621942bf88d9103e35e20ecc0390012076410e806520b210046b18d530b5211162e1866f118107660ec841900e20474085804d0802307c60d905b1cc9100621081d98012076424784871472094c2008d631d86345a200c471080219cc3038ec11d8621947858d14880300e44968d5883b3002404f8c1919da30746b08cbb1ac623fc68b8ec110ca209448b885d0c0e16a423d803907d601ec0eb8ec30a2e1fc48388fbb1d76444c315851506a20764160874c879700e480442ab9ae23b0c68d404b99b63b0c6654009809a012c00482ab11c62b046008bff08010aae00486c505560f2c22b84448d8b41ac1218d0a888b090c68143cb8012012c026811b1faa30045ff86c500d20f2c00c8189088a022a362c40100950f2e004804b1f660aac08d8fd51a0e332428c8d03202a340482c906b10e60fac2c48d0d1fc633e46ca8880855700240258ee9090a0f2c0ba8581038e10647ea8caf1a0a1ff48398cc8801332240258fb320d600240898ac110e60874362857d032a16241558c351866100614b90d2801341ac200821d00ca416441c8d6508ae002241cc04b1ba2012c20086c500ca41ac7d98873043a1624155c9cf20b200e44c782ab1aae169c41c46c5809a062414b808888d71b142dc440180963ecc835846b12ea05d40c4901510e641642c48a951af63594347845708012a564398a9488d7012c835846b091641646698d6508ae447c43088831fc637562c48d7a952b374482c8a95139d334e02581e1009a3cac00c844519a637462be8194888b11142218437009a402c0c480890276461c79d872d0536190a669c48b009641642358fb3139e334c1298679131e0aac68d8d570c1e170c749911e939f41641f58d171aa6358466a860f1fb6273a669c04b1f6601340448175152b263c1558cbf0ffa15f46b442ab80f200e41f58519139e1fc430782aa939f217488f498f807224b4669496197ea2fcc17f48f3980a300c17f48398b86230433c86771acd207e33b8e608c33169c41c4087815a340a025cc890096021c51c829720310d9e01c8ff11f91021e0259019052e41ac0258113007610a47668115203208740268089010e06541158233091e110430c83670012342a30cc07d129202a46ea80310d8a077a1b3c1950c31021e0ba848f08d6132447983670c3210ac22b8d031ac2345c2d3803903ae021a30cc3eb0012340c67c8d011a0e332433c860f1fb61862004c0091d5d186643f91068853044c82c43679a16359468f84571fc1012e025841906ce12141e5436780961064026906b06ce28e4132826920b209c4877841286cf416c02542d19aca106c6ad41e79a06106c680404b991202b40258195009a079c6578d0502d6123c7bc808b033233220f3c04b009a41ac1688a390116094c0ba81e703320d9c66184291ad90d9e0ca83eb06ce10a46588cab00f6075c30785131e223e1465d44299f221ff4432882523250d9e8b58d1883cf06541f584290c3211c40f342d18096123c30c906b085211ac0ca83eb06ce094c0f3c2d103ce45ac0cb461999da32ec6b088ff1abd0d9e026808902ea41ac025848f0852122c235819507d60d9c6588cb9197a32fc03d81d70c1e198c286908510fe3c4445589cf220d0d9e835804b091e10a42458039032a0d9c4968d5686cf0fac0cb807b0c1e0d9c01c892d1aa90d9e1b38f90885333d46618d6d11fe35ca168ccb1197a32fc03d81d70c1e3ca20f3cd1b1ad2183c7a0881f1f21065e67188ff1a31065622b845d1abd05ae6708caf1a0a23fc683404b809602b67e885031fa9021e16881e680970134025816b085210ac22b8cbb1a2e340c0eb8087011606646b085a70329021e0b584571a06345c0eb8c1b183e32ec2158429009601342478d610b4e0654044826504d2021c7ef8019015a3e620cac0371836307c8358d6502ea065c0ca88ed0c3234e415f82d103d118664b0875f09f601c2168c81110ea154c3b6857b1acd05ae025804d20d605ac6858d0319f2183c1688a390116094c0cc8d070cf23fcc44388d91cc215ec68642d1a0d6342c238860f07d6122c2478d011a0e19e42e18ff31102221c43f8d9511b221a48c4416b809641ac1688a3904a60994134816b1a3e027c68b416b83ae422c8b58c3518663f7c0388cc30ebe05aa168d06b08d6122c247825d091641ac168425d80120fac60c8cbb1a2e359460e8d531ac201ec3078ea5223e169c72185c3043e0124432885d1d76088c0ec88250a2e1fc41608fc90a2a09746f142d180720b4465c892d19850b4600482d08803126c1a7c88110be447a168c245013e05ae6a082bf131d027e2d3803922920ffa043c08704d2119c768918f02c60cfc79d829b0c31002600481d71a3e363c68a404b87d6) (ReplayFast.packedGroup 6 0xc7c5e34c899a8a011c64d4c738b42169c6844c5d853e419a621c45d211930f62aa8e8b0c9d0cee295833a986b41148324c019e76190a5f9c04d1ea92f2e10b85970ba10b1e18380bb058d03ae07480eb01152e0669d8cb5028e333a5bfc7a70cc112be76783ab01150cde392833681df12bc07780b08253201c4138128939f24b463947f1809a0bbc176904b04ea09762208ece847b01642458412831b06345f3892d009a08f45f6810d007623ac27b9132847b08f4610857d125908f66078037125a06345f38fb3184a2e04237804d04ba2fcc22b814709763ddc83b889d0832106c43a90e9182906366158495010242840c68245181506364968c0f1856125404090a10fe230841218bff00720bb417182f105de23cc22b823d066225840c68c250a1a273c5f684bb02a2108483b49cf8076300211ec2ed05c60bc41778c2b092a020485088f304862ffc4968c0f0fe2308422b8b7f00762f2c600813d17e639f482c911f047a21723f8c2ed05c60bc417788f304860ad415d87f1048a2fcc605833116fe043401d89ce96ff2ffc5f682bf17fe1b4436082b7056a16e42d38b7e98030ad415d810d217d08f674d918304792f2e15a82bb1d792e6e01d8ebc831b149c15b82bb03192e0617782ed05c60bc415b850d0a32308480b896095ef21a461c4aef85720ad401f8206959b097c62a4a9580fa0ae415d83f321d91fc60ae87f0947318542339006939f059c066498f801200520c6c18d0275097615b82bb04b925ee4bd825704b230f24bdcc4304aa3172496ce89125925c61ab834d170124b64968be7012a2fe2496c009180d238e0eb8113806a044a469c4671ce921e613684910c2a1a6c332483995ee0d4457747f18a423e3a19dc0a9067641ba3a6c4e70a8d189e37d86d48c0305346a4416b88be05aa000d16d2276000488e88c28aff1d1c29d453188b2421444091068a2b169c8c6444583320242214c45722923e421ebc4591b210f2e293819902690b4e0cc8f50855702a483740ad8e86457a004c0ad0011012e30384770ca22344469882110da3e6c11d40098096002460842718c12168c34290430935012e83580091a9e0024607804a84bb062404584430275079e2be8d48838316246a8416b88b6351a032c42705a5012e004804b00ca121476f8d4c8113201c45a4065801233fc004804d04ba11c4032848b1f4219e40b585bf0381019612e8471001201346a286790b8605ac7678089091e05d46a581e7085611646a48d130af601946a841e780120134767848f1a9635142e1841f07da19e423881e71102221c43f88d910d23ebc689860f1b2a152c327416b84a605ac68988210c1e407a134c60f21b63f2212ec0091a8d07062128412832f17bc0f240658eda3ab46f6404b8012012c11980651f5209746a3829721a9012e00481c11a8e012c67f845b0c0e168c31388c31d92065a025c0090382351c339845b04ba123c51c825319fe168c31388c31d9221dc84f804a84bb116c12e862704cb168c67f425d8ce6116c48b88871a96079e883841f1a89070686a826504d2109c8c0416b84a605aa0cbc0091f4245ec689416b9f92344a089c2bf03d1012e71b8fc91c7d00260258ecd0011021e29883fa8013012c8358087186a30cc0048419212610a2004d06b010e013468580091aee065c767848f1ae625c46b28ec110c2220c22f82aa810f012c0268087022610644ae4087810e3ba4025803b001230ac617816b03823952089c04b022641ac04390d504ca174c00483e704d2094c0f38c0117fe340449985c30b4219bc14f8bd083cf181c7608ec310ca345446c84770b8619bc328416b8096044c835804d0076021c86a82650ba600241f382691dd234246158c2f19e6356449990810b86169c14e806704ba2b32043c0092152012c2148113203208740438d031ac616846a980390889021e02590190466087400490a90852044c043867302d630045ff8d011f52170c2d08d070c02441c43c888282d7012c21483ca810f012c00490a90852027c684404b83ce0134135804b02d6021c8358d65009605ac043906b198600dc0048d7721362184441868508be30cc61a81e7220e3eb46b941e7809605ac043906b1a1505ae20c8fd118022ffc0b590d504ca09a420e82711a0105ae20c8fd117fe30040f38fa122e23fea043c0871f16021c7d9804b00120fac6848caf1a0e117c303803702d6340c8398cc9209a16844bd416b9f66341c23d80370012342422f86732261021e043804d04d6021c86a826904a6121402580091a1230045ff8caf08be181c01b85a10cde0ffc43288d902d6404c7d488ed023a41e20b5cd0702d639842bf8d0c810f012c043804b07ae02b465743d7801242a428a83d68d8b01b4315c50300d1145601b914921350f5e004804b015a3422155c685220d09760df8b9a83b3123c809404ba0d6012c6198c35001235dc0ec90d504a609941348d1f1d863f7c36241d9a0d6012c6198d6503b21064168848b11ce3e848a68ffb04ca09a489341d9a0d6012c0048d7708be3b0443088830d0a441c6b9848f1472065e7298d1e80970024025845f08ba1004854404b809a065c805804b03b2435412982650a2907660258197202a4162025c1971f6600241f581d921aa41cc12982ab009611ec03c851907ae11ec1f58d1d223e)) (q (ReplayFast.packedGroup 6 0x325a102c0931a5907de10281f70df60ad47e584510b2e2b92580cadb13ba1aac35984830cd52b9639c877e95bf0bcc11583e495b70e7c15083e492d70e8c3c2495587461ec41f2460199d2180465b47698ed2335c65e813f19dd21666688d49028e32da3b4c7691e7e32b23b4c14d028632aa30dc3a1073e064a2e7c015211d114622890e08b2f113c2248030867301341cf809080870dc402141ef97fa302404c8c1e839733bc6af8095194106ce0498ca0819307443e383e480870c6c2cb804305e6046c1ee405f87260ce2021c31b03962b9406480c10366165c021831b046a018c02f806703fe07bc13e85950be225b44b580308b2b258c012803084fb25544ab80308087165c13e80428a5714ac3b48b048a5714ac56e85d915bd14ae2f385f31601035e22090ea808703240d980c115ca2d4417b8b8100860c6c5da86fb1e9a186c15a81ff10b23d842ca80d70b9d1136325906283971bc45dc41b3839606ca099cadb026617d47d34133960a17f456e40c996a20e842cb80c90266113429581368267165c099852b83960f8c2bd852a95f317445a34adb95b62be2099c1330b2e09f60e890b082672e040648b51074204dc2218133003e0c6c13e82d50df61bc435e861b0cce140c2788bb095cb2d441d08b810c36165c064831b027a07441f187c70f8a2b9413e8133026e0b54278801f0886113435e86fb0a06199c5d8c4110baa22e645c8bb095cb165c0e883e30f7e1f1c021831b027a01d4572824d200a3e5a5e9cf0b1abd2f465e88bd31b02362c5ed80971bdd36066db80971a712f6e6c58145012e38225e9cd231bbe05146ff4bd197a22f4c04b8d2302a205246e34bd39b1636040a38d8897a334e40a881491b992eee691814919992d4618d859716a12e062cb831b073e2d461ee8b5122352d4e1398fc704e9030618d80c116a52c2e58587990f1a2c4a58bcca7012a33d257dcafb17012c565a78d1695cb10f48b04a7b94f634e2082c54d020916de56b808315c9105620a8411091216da586cb0d1b3e34fa586c7470e8a39b2585cb11162a1e4c58b45978a0a165a42cc85916162b7c2ef8ae0961717e4585485995c62c3c2f18b0c8c6718cc2d9461b8e160e8c88d4597854e216430d82031769067e2cb819e9773045416a4bb58a0617ea5a8c6b902220b5230dc22f10b1035e2448667089a035c30d48b991722d445dd85eb177114ae0638172844f166c295822696af02546524b4f99c6025464a4afb9b2e32ac0a48cbc95b72b6c2f98afa968f2d3c5a34b5385aa1afc0584b4f969e176c2fa85f116ad2d3e5a785e50bd22d4a5a7cb4f0bfa2f4a5d8cbb1176a2f442fb8bd2976b17942f08bd497632ed45d885df17652d462f685f117b5216608a90e68ed32c342ee8ae28b2f408c099452b8be617ac4dc422793762aa42f78a9281930c6c1ce80c91e523bb20d7c5971d062f545a88bd281930e7418d82b5067e1b0c70080c8825f1d2400140c99e8a3c9c18d839d067e3c0479e83dd10b214ac76e812f0d760b5406481af056a1b0c11387350d963f0c3b487a90436110415386670b993d1618d839d1e7a0a641ee48599e522162295c31b073a0cfc76e86bb0a560b5279ec1111e7914ae4d38443089210ec2954f3d86360e7416a8f298d760cfa788d09119653c2e695809719413ba684b8d249dbf3b7c72686731c913b7e34686751cd539e62308d488ed3076c3b447a981921ea2044c4cf0111394e029811b1cf137760388e431bba394a76cc4611fed3b4620e88fe8c6318c43b34ec38cba09d275fc61d08a508ee3a1903c802320848018257002208ea688c491009a0234035806d095e03ac87a40039a6a34e43428ebf1a6e0fb42368ec30006426c488c45b1221000e69c845b000600dc01c8cb519fa08bc2188d1102ce05643048d3b199e144c8184ec39a72187c673898f1d853b366738ec3812a326275fc41f0842397a397c72f0f013a5e1f5845d18b13a3e03e84911d7d03b648183af0342069c6bf80ed02712de65a28e9704712d7e3078fe690e3097c4384b2596f2020c5924b5596be020c58e4b518bc62d4a2cbc5971d1e2d442ec8b549d1f17cc2f38bd08b2f17e42ef85eb169d085e76e83a522f9077e10b859703bd14ae76e833f015214ac74748cda05e23347544ebd93921892758c18912e902267be808913e50f26391874b203a28821e2c3a10392069a16dc3c905b60f125f1cba71db22f8c5d24ead88ba44aa5d3c76b174d2a5654a8ffe815b11840564001883a0002167c03f059d3a9622c910687870e241e14d9587da3652472ca9511c93a8e22e8ea29d2702a47f442c78dd20b1a19bc395066d35f622e8d7c98fb063463e4e8f80fe3f32199c2af06653a2e03d8f109d1311ec8634e7588ee3a3a738c72f08a539962788562903701340c4881b1f453956212895c8017095423e817f1e7a3ff43f0800b0109394e0388e431f5607e40664a2b8c0e11ec5154e4f844211747f0483f877a350a043c5a10c0e117c1f589c910be20fc043915c9c8700647a24e379c6e39c43488e4a9c6f1a1c3418e4e90e343944388de38cde170c30384770ca1364632e83ad0f05336e5f18ed917cb2f8c5f24ba7974e3b645f18cda974f1e4c3cb878f174d2f963ce8be497c71e7c3ca8be299b71e4c3c68ba297c71e6c5f14cd3853a) (ReplayFast.packedGroup 6 0x33425bac705041e2e0236ec6dd1efd2dc618b837107bd2db633082190ccd2da60a6814f19692d9e5e585d107ee00c25b2ce6d0b4638e2189c0390c120c4a5b0c039205d2cee69285871673024c67448dda1aa084446e4b3780722be259ac25504b23902005c51900152546289814912a214ea28ec61508ce12445ac877f0a3a3a3a356c2110d59171e21285c721ad18661108618881f1c3c386840e96670ba417281a6966302f4449422d845a033a597c01b004601b2510c41d14412cb62808a228a7b218c7628865122e05443a4853d0866188a595c50d0e8614da16ac6f705a92ca6050851309763e4442e88631d361fbc7628e7e95f3169c8174a218c1237c2063c0c721cd060e1c98a210306203c42547218742069a2c8c6df0e42164435b4aef88420c4a45cc50d11712b361f5845920612b2622c850d20612a0e14d8ece94b31c8c02f4a3d812e36724e9c4af04e903c607881a6930712bc0d145cb885a45fc408441384aa260a02ec05d0b96104a4bdc45914b2126a025c5c304ae012a4b0c50d08c23d943a19037119125260298e549217014c21288de91fb182451e48f3a102022a45cc07722c920b63d3903e8fe306ec05c879b20820b7c6e447c3864637d23c1c3a31afd1dce7668d388db71b6c25188a88d930eac7bd46ad87563fb2161c6e306ae0b0a353c4a3017613021cdc2c71e320b72082c54d073604143b9889912151a8e3789102867b04ac19e431d8de20c7416b410181ba04022fdc0dd094602ec26b8f1b02010dbe1b78a828b6b190c12185b8895301ec307847710f90a5614a85fa85770aec25442958d820b8c14a42bb884e0aec32280610d921b4436085b50b720b8c2c28df511710aee351818d183615b415d46a3857615b46018c1b0c12187c5778c0685770aec254cc071836300c0c6860909510aee2c382ba8d3b217c2c942bb984a24b460d8bf905e2301c00482ed034e303c5f383eb00ee11f415d45b5980e090c117803d21f50aee03082b7057615e4213858522ae04ec61982ef05da0b8c17886691d42300c6158c21186e258422a86090a1a1d0c0a1916685732e9c66d8baa852b16146fa41a58392022a030c06100121a8c34e80610d92436417186c10d4e37d417686cf0f061a940d2829b054e0a546208c8b18f6170c15c825f18b50ae65b08b770f2a2dd214ac0610d460a5435286c10da216d4353869d0d92436415282e31bea0bbc8ac8af8852b018415286a30d4e1a9414a859b05711a8e3518c1a85730b8c3608df50d3a1b245f381a508fe30dc17686cf0d3a1e0c030866d0d820bbc17182f105360a94120876311e6302c12f874505722df42f38b388d470694030818d0c0e12a630f8aee84d3011c18841a58d3a30ca030c69d034a0bb403082ef04ea4352030c69d0952018413481a48573181c3288b7716ea23443c68ebc84d31b2486c82b880c312a461f869d18de11fc03081a50cda1b244168c5504d2314431b829484d331bc13490d911f912a617782ed0d3a09ec0d286c105c60bc4356897b09521fc464386a31bea109c3e147f189521a740d280610d5a43644bd82ef05da09ec60a86c105c6170c59a8c2b0d4618dc6fa8b6d0be62dd2254c69d034a018435690d917ce25ec619861f0da21b043f8913b0b6631c414a85c309511fc646188771bc63052356c69d0d9112a634e866d1866096423f86070ca223444e48bff0952303a030c1a50d3a1b2417182ef21b208d401e82ed04f61fc4030882d0d5923f663785c318c51fc6177869d05da09ec3f8882d92f631bc5668c3e8fe30b8c17782350d3a1b240d286c10fe21aac3e088fd16d22d9c0fe882c91fb23f44a485e503fa2dc24a4c1fd16d923f62ed85f116e91fc6351871b0f871f0c3f88b690c6e20b62ec8b648fe3176c2f2863716e11f0e5b38b750c6e17c45b646ad8d5a30cc2e18c148d5b274c4ea8948857331bc6308c6d0002318a0d2d0a1034a1a7417782e30fe208d214ac03d2249069615c82950d3a069435646af856a0aec5cd42b98d3a0ae214ac69d052a0ae615c8c64852b1a7414a82b9831a187c35642958d3a1ab434e8c81052a315c34e86c90c3e1e2c17782ed056e0ad412b827516522cac59a86390c6e2ce459986df06a21c8c2ed85d90e962cbc59b88fd0f86141c27e8959165a2b248298b30852b1a7436782ef05da0b8c3c186af0c3e06346408c65190a09d462b8257052a314c12383df057234e214ac69d0cda0bbc176825721e209d459d8ec90c7220b459c879105290ae61dc8b2c834b187c0c682b9056a08741108c53007a069234ecc4d18562ec4350848317da300c34e8bff007a2ed42119050976b301c60a8c0f083a260c12a8be68d3b2ec4350869d17da313417186c11bea1b4486a865b0b662ffc86c90d504a6013417682e3209615b42bc84270b0e25741f28bb518c2318c6278c6b18d23b446224bb5976a303a5f6cbb10d4231340f0824a97633134366cc7d0d9a2ec48508c1b05de0bb417182f111e61824577c6d10d82303c2d98421062600dc01c8bed17fe08bc5774bb180122ec2366c6cd2131313630f8699031a306a5edc5d9145d2ed62d08bb515162ee62f28a92976b16844c18a2d18be0ef46264bb1931e3182366c98f181d15862b083af01e61e1436684e497030e5c06d8efa96a319943c14451812a))) (q (q (ReplayFast.packedGroup 6 0x31c663189bc98cb0fcc72f85c31cc52c7e1f98e3f0b8639022dacb1f0c6e16d2541caa10bfa18ac52545b5963e0fcc1fb85b50b9a0cd45418a8b054e0a9431c89b718c217d42808a4a95072c7c33685b5054a2a0c6388c650bd226d2638c01b0046176c2ec85dd135e26ec637c50700d131162ec8a52963f16d41f983f70b9a112c21c8b1f0c8631bc6228a8f0bb217745548f59137131162eb8c450bbe3d645494c6f889610e42da8b1f0c860fdc1f985cd153a2a2c62285eb1eb22a8258fc3350b6a2c7a636c5df157d2c7e1f983f70b9a2c7c31e86ed18660a8c6228c6b95522a743a8c5e713711c664eb89db0f32277a2dac7510882112c34d8b5908720fdc1f98c4d18d20b9c38c85d10efe198439385b498d3112c21c8f091bea1bb43214c4d85c61b046fa47518882112c34d87510b7e199462685e30bbe0a5c4dd4c4d88821a6c3a885bf0896199455485e7052e26e23a8c44108961a6c5ac8245066a0fdc1f98c69189a2a7416285d1044e0bbc17382f316da1d445474c4d98d2091413f82bb0882112c34d8b59066a0fdc1f98c4d058a174411382e705e62db46358a930ea31d441218c331e7625ac2ba83e098d70cd43cc85f9136a1d444de4c69866a091413f82bb18d21a3c6a34c698882112c34d8b59066a0fdc1f98a9d058a174411382e705e62db45478751048630cc79d8ed50ae20f823a8c44b08720fdc01484410ea21c9c7a54c6198c22a8a632c3f3193635146898d4f1912183c12f85c31565318e4d6879b13753186550879b145d317e55d85e71379316e5118a530f362952619cc33155e2aa43cd8a3298af008c22082991d9d31564b789690f3225b261bcc370f2e1e7c55f4c5398a61e5c3ce8ac298a72adc3c88aae986f28fc3c98a36986730cc51d8799146d30ce3cf879d1575302e60587990f3a25b40e78a36981725bc55d81cf0f3e28ea448c31f11210cd619a8c33066a33dc21c801b004611046058ca9012634cc21384a1054a01b2605cc3b186e302a628c01b004601aa5d6c449175931161fb8c51136e17bc2fc8a8b188a2a82628c3f70bbe178c2eb89bb188a26d2627c5df0bc626ea626c66d089611043328aa1052e17e44db4c458dda2c7a620c503126930fe10985d4986730ac6b34a83804611045414c2b985632a40048d33013233da615c09519ed30964f383511409305654789b50bf22a4a605c01b00c92ffe04b8c90866b354419a845718162ffc699801b00463cac1178d0d223e30546bc83131a4130565ff8d33066a0fcc6ae885d10d230946bd869b182930961348c24982b2ffc6998c15184b00246544c1590ba21a41f98d5d066a302c5ff8d330896006c011844104d230e46bd85bf0cca0a5c7954c0f812e32a2605c01b00463e1a603c027062a03747a44bff97fe3542601d09d1d492ffe2c3801b00463cac6b3821d0046110422b8421012e30ec61b8ca9011612bc0c780e51a1a3f846904b29828a117401b8b28978b1bcc2d94bbd92a628141a98a3a976f123c03e85251d7d08060f9820100612ebe06e83151eda1c52491c2e91245072e6af8cef039602640048d2a95e31a2433e8e5c907320e41a4835715e1234e03f852111a52eb60169184973300f47294b91845e01c2548c04715210ff60ca8d611abe32ec28684bb07f9296e2378fe291af1a3c699414f88ba0ff20a5ca5b11ae053c0a58cbc97132db47b08660914f11744538d7c96d7148c8644b699c9a2cd46de4b4d85e617444c9422d81a608b48804b1f8b72090c2d9487d87d6115c43e4ab388ee2aca356c3250d592bf639386eb0f4e1d8a0e1c3a103860f72565c0bb16f927de18f82a913b906c659881b113ed296e46b8cad02a233ba209ce0f1c5a388c2098d9894af1bb42d94a3199660534695490193be1e6c4ed42df8db2410438a82df1e91235e6738b691a75224e03f804f2251223607483af0abe068c4818fcf0b190ce61d0833885b728c416d44c181b60e3477d41018946040444684c091230e7c14e83e48b230c1c05b86e306b63c7a299c89109eb1fec07e42dd81ba0b721a0c6ed176e1bc45c486ef175a1bac5e286bb0e2e1c642828acb0a662e642c8834706a20d6c5c88afd073a0d041f08bb1163e06ac5a684f503c60e6a299c6f11712141456586ef175a02ec38b82ad0dda2edc3758bc51202414c41788370fb63b9444785328b232ffc5b586f117120ab43768bb7178a1b8456580bb060e224c41788370fb63b9444788d70a6713bc56586e114ae296c5d787070946037445f84d72176164423a850d0aa614cc7d248d79dca1bc45c48307055a1af45ba8bbd09de2ebc38388d71702101410485d0920313d40da890109f22eb2480cf2117120c1c374839b05ba1fd4789893f20a60d245e28b910dd63d644808b4d0c7a078c5db44f581b6038c56584f5175d2ffe7908b890e120e7c19187c30d821af437786ed175a2ffc5a6829d04220f9417f82351d3a06ac06c81e107362b2a5ffcbb70bde17745e1906917790e9e22d889686df03741cd412b82560e9c1b747d786fe1f5a5fcccdf03c208d219ec36b06792fb6143838b078d2ed601d8ddc97630c7c15183de82ab443c0aa880b10952eae38382e1113213620c1c12103052e6e7e2809096fb0c1c7b74b778a6a373a3c1c0bd0172247a2abc5570f0504fe65b8ce9027e) (ReplayFast.packedGroup 6 0x273c3a9877f0d461cb44a68d9d129d375e19a8449087225bc2a3879b09f225b26e7caa9156e1e345574c47988e1d4a6dac0831b69334e00d802300d1322e1518c8a98af112c220839b873e45ca09fc121035a331a06bc0db0735019608080d7027e01941ea85870d650196080813f054e3494359806119d2304400d809300ca326a2c0c55f120504fe12e80d7068e040419a844907ee006c016837106ee0d8c1bc813918aa04fc05980cd01aa0c840e88ed70b0238dc15182268b030cd44fa8aaf15522854547878d0612032c55b882f074621141f28a5918ae3d6c4ce413f90b204fc2c083d5034a3ba25a6ca7f15fb21642be813e94ff006c01680cd09f6035212ec01b00461414280806a81af097415380d690530fdc1f9882881af040412e80d70036008c57e8a7f178d2bf61fb83f30b6a174412e81010d56035c225801b0046110433583a314fe0f7a06bc3f707e60b1406b82a90d55097612e82a3066a040457e8c150036008c34186771cde2d342c38c8ba16a01a257ecd3504ba0a641518101066a2bf46eb8aae95fb112c1fb844107e6322c54e85cd0cce1c9c57e87630de6089a12ec1011c6e0f8c19a801b0046373c6eb8aaf0ece1604774825d19a63caa6ebc7451a99373e0808e3707ee0fcc2da85d1153a322c6328b4d1761322e6458751151e1bb43e14c158d061a3c7344227844e3052635c3f707e60b9c18f85d118d50696011844103493736190806e9b930e7c5a94dc781b6164232dc3f707e6196c7424dbd824238126dbc33507e630cc7918a2f080e13bc5144da787523d5a6cec3491b3302ec6f04d9789ee29a20c2c081030931a655f879115752da619a879b0f22368c55f4b35866a28ec51b878d1b4628fa58fcb69163e2cd412f8e3a963f369c12b8daa95bf271c14989d6877b2b7c72283bd1c3d2b7e1dc83bb1c252a0e49c879b12490976011825c93bb0eb47db410195be18e408049bf94960b144d748298cb217322dac2e71051163e1fb83f3154a0b144df434187ee0fcc51782c51359040656f83f307ee16d42c78101068227742e686590ba2087419a8b1f15762afc3c88a83146d2c7e1f983f70b1e2b7c080834113ba17342e882f305ce1964386821d00c20cd400d85fd190e140c78b4a8385e60b9c00d8023163d277610e801b00462a0a1a0c10115be163c2da8335004611041a08aa118c22a8c4db878d063e2a944ee81c90116161c774434187ee0fcc1a085cc8beb0fdc1f98a8b058a26d21a0c3f707e60b1432c89bb137a1e344df410195be16d41fb83f30202173416285d120d2196479182e705e63c246fa83410bea31a41f24c89817a32da634c01b07ee0fcc16280231e5517d64d68a2d0bea2cb21a0cf21003600bc103833518d20d0454b89df050238cc0f189fc86830cd43c88a9b0a0217d41a04c69937a1e444df410195be18e4790858f13e22a8c371850509f213bc4988a65020229e25a8caa10bd62a2a56fc33515be1a445a84b4d88960fdc22083f316992d462da8d2495bf163c2da83f70036008c1f98a9d058a174417382f318d2089c56f8a33163f0f940e880688b1f163c6448d97163e0cd42c78c891b2e1d442df85b5089611045a886910bbe31ec51b8a930cca0c7c1088c4f83fa08d25a8c58f1912365c3a885bf0b6a2a3c5548a33063e18f419a844b08822abc0fe878d1e7608d455b82f304222d423a8cc4f0ea22aa26cbcc69190a0c8c51985e3135932262c78335191232146458d970bc61e744da863d1379365e4dc85e91b0314045274c8b8bae17744dc4c898b1e2b7c58fc5d90bae2aa256fc3b3066a2b7c58f4c85864e31a258fcc330c7a2a4a56fc3b3066a1c443cf8c330c7a2a3a45dc70b0e4e1dfa3eeca370b5b1764516458f8fba360431b85bf0b6a0cd431c82470b1e1c442ec8bb9152e127c3cd86b101ae28b22c7cd810fba07e412386390b1e16b455d89f906ae34d22d6c58f163e36043ee81f9048e18e431b83f30b5a2a5c4f783571cbe34e4280841f148d16b62c785b5163e1ac431c8637004611042ed8c890b591f6e56f89e905870c0c16145ad866a140456f879114b9163e2df8d810fba091c2da8b1f0d62035c0fc81e10c6e28dc51685db0b1e16b206bccd31bf2035a2d6c5b50c3e112c220871b0dae1bbc2d688bb0fb632142b98cd30cd532164f38a23144e0b1c2838924963f1f7412386370b6a0cd434c8c7b18ca0ee42138d990b0e0f8a56fca970bb629523eecd810c6e16d456f8c8b0d3231ec58f88dd0fba32144e885d913b5322e2da8d810c6e2b7c19a802308821ac464585d91b2e28dc7748ecf0cba2afc3c886391575365e2da8d96991716d435883351526322c5168d97863e08d40468ee899171e6c31c8a96988b112c22089f7063e2b6c3354bb9988a2ee45234c458bb6311256fc5b51b0218dc19a8327046a322c34c8587084e31ec56f8d97077a366651685db1445365e1f98e210b86389a645c32718ba322a6c5ca410bb6298a6c4c9ef14c624bc53b8101860e04026c0c6370c7236042ee85e70bd22a5c5498a471e4213f44f78a63060a1b8c279850714ee04044974d81936a176c2ec89af0a0226ea66dc0bb1bad040605d8100991319746444c8b80461104644cecf1dd1321e5298a550f1a2972642c25716d1320648089c698f70fcc72685c31c8d)) (q (ReplayFast.packedGroup 6 0x31c09e8a7e8dcf019406385411912289a353c06118ea28cc34582ba8a770cd41fa87950f3e29c406381010a761d9c65b84e90a871804063813d089200b442c813911ee240a29dc0c7066a14ec2a18de107760d541a58dd3140227942b589028a8704f4224802d09d23a4409a8d930a8615144f280bd141115161a58dbc8a8725f405e898c8a77112409e83f707ea00b43ae84bd09d21c2c7488eef0ea604d40308c4b133a048450a44e994e602f450044bd87ee0fd46248c46874f031c0328a3702020e9c1dec6f70e5a0da43b143a794320d2c1bf8d3482d304f400d802d01aa05a2112c1010ece031c09e801b005a1d8437b80d506da05a609e8449005a04e442c40d3817a379a063c3a702d2031c0f080d300ca040419a83f7077a16cc35d86f3186612f44fc8abb18d20c0c16188291b2220d46308901103a08940fe8c70844b083c1408224897b040419a816900ca0ef41fb85b30de630cc06980c70f361e5456181fd105231c42f38c60877b0e9c0b480c701a613a429d8065066a0fdc017801b07e6081c16283bd0f3615146eb43bd89d214ec2a283f707e6031c00d83a7005e081c162816915420194080833518660a94359849f17710e9e0b480d309d214ec0328101066a151461983a718e20ef43cd8c691052318425285dd152512961fb89b2877b0cd40b480650a7613a42a283a718e2031c55d82030be62a5a1d3c1f9018d05a60638101005e006c0b4916303c70fdc52b41699e420cd40f180d3094a2a6406381e109d214bc29d86a70f3a05a20f1c1e301a613a419a82a50afa0ef20f1c1e30a76031c08083f7005e006c52b913883c7031c12084e902020e9c54c80d3066a14ec44680c71e421a9c3ce81e109d214bc0b4c9f5151e1b9c161854309de20dc5348a7d111e128c25e40c789d214ec0f180c7220205a418e40c783c613a429d837d0a8a0cd403280d303c613a429d80c719a630cc8658167054a0ef20f1c06502020cd4374825d094a30cc4e78abb13f2259c63181e319fd273e12e84a50a760cd40698065186604043cd8967139d223638484e907ee0fd43a2cc4d0ea51d0610e8b2e8dd313a429d854501a613a429d83350dd22a5c4f7879b0dc62a4c2a184ef0a0a3622374c10107cd034e08080d307ce019451680650dd2129451d46e98dd201943a08a37111a034c6ce474180ca04043748d4d066a1d1406984e90a761d044d682a5074d1d063a08e352202078c4f347419b9633fa069c6e901a613a40808241074f15e435940d380ca0e9c51680d3146e1d040fc888d8be626b23a0ca2d07ee00bc00d83f3040e0b145ed40d3866a01942528a3b020235343a284e90a76006c0168543144e3c8428289e7124a034c6cc46e980ca13a45198101066a15e460a44a589d2151429d43a789d204041fb86e9178a0194080833507ee0e9c52b8c32874f01940f08101066a28ec6a687410e8a19b429783f70b663b5c37d86ed144e279c51b878d19be28fc41b8829111e15942bc8a2f097a34f469c85e5094a128c1d346e980ca04041fb824103fa26b437485b30d661bb424f8a370bfa288a374c065020238dc51944e98a76019408084e9111a1ba451d488d80ca040419a888d07ce28b45b287431a99372e0f1837d13cd2236446833502021cec0328c33146e1e3451f8829145e179c2f28c71144608bc24f86b2911b04041fb8a57066a04044468b0d00ca00bc00d8a2d2272087415283410d66176c2138a22911b0cd40808b0d00ca28cc08082411c6d13a62748335020235343a18d4889d314ec08086e909d214ec0328335089200b46198abb0f2a2b0c6e58ddd1bbe378c12085bb02de05cc7e1893d0276368c350888c9bc726f41468d249bbf07342dd893c9bbb2aec1fb83f303fa0b146ebca970bb2318214fc29f1f6d372e19a80651866273c6cec2a50202092a4e7c33515761e545618065186604042dd893d039a232c4e789011b6a26941d78cdb81d2157c0d349cf8536197435548cb804611040458ecf0cba368a2ddc0f719a513a629d88cb0d4e13a41be910089d31a9c4fe84e90e3604042dd8a97003600b43778a6f19b624f44e7822d0176168c6f44cdb87ee0fcc28382c514aa176c55144e993fa04042dd8a970dce26f40f1850507ea24f44e784e90dde133454280b301ba3aaa4e7c93d003600b4537822d19b516ee1fb85ba8d4f04041fb8a5703c22a5c79089fd0dce13e45378505127a0b1c41b888f09de1a9c54245bb8dda16ea465c53b02021ba61c187668a7736744b6853b1e42253229dcd9d12da273c032895302020cd4225843900360fd4220802d057a0c0c6eb8915019a37744b787670dd60d1c266876120ba256c4cf872d12e61ba405d893f129e1e5c6f48de71b9620bc2308513108a14ec19b88a50c12232a6eec2bd1b3a25b44e7806512a6040419a83f707ea1cec3c88b0d12e60e146a68eef0e861bbc6f380bb12b5375e6ce850512d936760328953066a008c220879b0f2a1e7c4b7897312d2413c7488091129636744a24db5836e020c6484d9d8106326a4e7c06512a60cd422483f707ea008c220802d1bae273c4b687950f3e25cc4b4870b209e3a4439380610122252c09a89450ea61dfc6c986f7129e25341a48db4939f01944a98dd70dd61c241fb801b07ea00b42a08505019e256c48a857d0af2) (q (ReplayFast.packedGroup 6 0x78e31b81e28607008c00d829b00da008c220809100ca2a6427c82d71b6a27441fc89cc85af26541fc898c8537008c2208091139636d44c442258196034c28080230036299a080c3f707e626fa074c36b1f85034e19a879b0766008c220896d1866207406989a101d228643998d9101220ecc640881d07521ccc7e1834502b636d2074c0d3066a0ecc3cd80e915060cd411283b31866040414d802308820a7e0458276820307344d083b3004611040804225839a268440e83b31866008c220865d020332040488db481d30abc1d983350f36207408080d313420e34619830d01b603a43f681bb830a196432e8c61041e32020c2c209066a30cc1fb83f30baa3184107820d190231c41d6829e82030cd461983f707e61c143838c61150219642ea855b05e61e1a074c3350f36034c4d080db036a0c341a6838d103a0ecc619880d10ae0efc13f80e90cba443413b8549030903a61d982871901034e19a881d076630cc3cd83f3075e07145b485810abe1584824865d14322a046308bcf19022d74157834d041e034c49c830d01ba1fb4424910f023e232c0d040d3866a0ecc619881d0abe0ebc07488cb034d032e065813d003600b406981011e42445a080c0d301660d6419a879b07660fdc1fa8c33103a20a46308705099613ec2738eef12722a0450c830d03760374157838901fe1fcc4228efb14b2083c4d08c810cba2da206ac3af088d034e09e83350f360ecc2248439003600b42a380d5019e3c84619881d14da20a429a8c6107e6140c2788c5b1502101c6aa40cb827a0cd43cd84490872032c08080d30a8e29b406cc5351979034e19a879b01a6036427389f909f62a0449c8169837603742c84155951e0fe4534410181963c8427c806507e61404080841d197104061ac89e9148214141818f6f09de249c41b8a4303761fe416e40cb81963c8419a879b0766019406980d914da12ec05c8a8302021bec54983f90a06316a080c31b07663f5c16b81f9048231c41468d2a81b30fd437e84cc81a704f419a83b3089210e41f985470afa15e427d84f71272316c0dd8f6681970cd406584f90a0a031a065c79b076627e405b80bd150613ec53640c78f0627ac05b892880cb0cd408080c7027a0364069815502d208941d38d4d00ca2b0c3a18de709f213a2032c10101b20cd4112806503c6031c09e8169074e05543c889fd152e0c0c1aa84a5127a06ec05b80cb106e202c42c811f02a5129628280d880cb031c09e80d9044a05a41d3815500ca040419a8a3b13ce35343a18de7016e02f449284ff144d089611280d90e120fdc1fa874501b21bac0b480c7027a0404224802d0ec61cb409c83bd996e34d40a28cd0844b03643758169018e04f4080844b087211043b38761133e21620b4c1550dd1034e06c8f2101b2031c09e801b005a034c88b80d481a70194112816913ce28ec06c80c7027a040419a83f707ea0e9c58683851dde1bbc513853501a5089606c81010dd61c9c45d876105da15944164169818e04f400d8155005a03640b484ff01aa10e42248547106a21620b4c169018e04f406c8155003600b406683a7020208946a643a7889210e427c8546844b031c1ac85431b3d05a6063813d02aa006c01680cd00ca24f44fe81bb016e0d546f08dd3070a240c47b856b10b1055679080d9818e04f40328101066a11240168225027212f435384a514320abc1c4834b02d230cc55d8d4d10521d0c630870515fa02cc46581bd02aa04844d083af1b46157c85281a90cba2a0c06c8c81061a083c14385bc82d31a9c0638225094a28641a584bd005a04f42248139077a3a444d08121189622ec1d386f702d1129635384bd094a151429d82b50dcf1bdc45d44a58d4e0cd43cd84bd005a031c09e8449044a04e40328101186620a463085d9152e12945a646a7897a00b4063813d0892089409c806502020cd41fb86a7186628ec5de8d4d10521cf43a18c61120226141d7855f0f0a1aec2d987dc8d4f019451b84bd02020cd435388bb0de628b42f985d9068115163ae86e8897b00b4063813d0892089409c8545097a1ba442c44bd80ca12f42a289e7146e0cd451f878d1476031c09e801b005a150406a86e68a8b0cd403284bd146e28fc3c68a3b0eba1e7a25ec33500ca30dc01680c7027a112411281390202008c40e84bd0f2a287c55b80610dea259c2a289a90aca15e42be86b30d5224dc0d0496787ee0fd43a990b30e1a2a6c2ec8aa48deb1bd4374853a8deb00b4063813d0892089409c875d10b112f619a881d00ca30dc063822514322aa41a58061077a0e9c1bf8169827a0fd40b486f514fe13321d3c0c7027a0fdc00d83f5005a0e9c2a0875313f2035453680bd18910ef6063813d0202006c0168767074e15044fc80d514da02f46f04225818e04f40808335003600b44b389b3103a1cb41de8dbb01aa14ec53689f9017a0d5411284bd1bc126ce19a806512ce031c09e8101003600b451b8a3f0f1a28ec39683bd1b76279c06a86e706da1d9a4b3c0c7027a20d46d34901940a04f422484390242017c703884b0a8e202c0ab81ad111b13ec4924835889200b409c858102692076634879b0f2a2b0a3cfc02d018e04f42248101077a04e457e475d82020ef4063875d06fe1d9a3aec02d027a112409c801b0a82033c1bf8d35021a33a40a08cd08dd3) (ReplayFast.packedGroup 6 0x32c0488a05019206ac4c2805f039a02dc4924103862a040a05bc0db062a1c0479280db07260abc02180cb147e0cd46198efb030a197432c8c8116ea318202fc0cb130a28143918953177a017c09088491096202c0ab8535144e22341c982af0086032c51f8335186606ec8564091819202dc048870100860cd40e481cf03a225144b98c55129e24541c981a5033e0abc18a80db0c8a19644a589650106083c13182830bb2251c4b1863703fa0f9a048c043089200b40e481cf026a02444b940b7816e0e7409e8449005a072409a8ef0830304f40168449026a0e7477840b7866a03243cc80430302285450f81c903a20e8c4c08921062a067c4e281a50cb228445b889e5055a0d6c05b8b75105e2df20d2c4c50aea1ac20cfc3a3034a074400d80230cba09ec1088068830300b409e844902720d4c15780c90e0206ac0218023033e07240e889a912820e4c0908a59062a036c42588470fd6203c1048181010637244f0419f81920e8c5b88353003606ac01181c903a206940cf81ad03ee25f448c8309016e2df441b87f9222a2644276806a83ef04840418c8e833f006c011819e835b04f400d802d019a25e448d89c1024202dc655419f957a01a2064c043019628dc55f83a301922dc40658a37039e032c51b83d500862afc4b681c9106a26846c98a1902420d4c66740c993f2032c0cf8a3681230e8c7ab404381960cd43b5825d0502373c021878d146e03244fc8091033f06ac0e481d1039e268449c8dc712d90246153809106c60f8a048c3350f1a27e438f870308920fdc0118441005a0fcc50c8395054e0f8c1bb896d0272067c4dd831f058a311456d83e51542276c1d0864d134202440908dfb1c0609546c6419f92460d4437182ad060a07dc4ed820b033e0f941d089a100be04844248cc712b21fb40d68b3101c624e453684eb1501067e15682e5064224e405b8f6f105e2e040cf8efa83ef0c141a882ad073e196c56d8aa10642083449c80b71ede20bc4228efb00be067e06e89a1150215740d140c984ba032c19a80430f1a28dc3b582811b9e03241b882a707c5060e18b839d06c20f82064c3350f1a112401681ab039207440e789a1026a24e44b680db019228641ce83611db9032638f835300be04840c1884b0a9a202c54081570a6a139c536404384ba032c2248439003600b451d8abb01920b1c53780430a0624f418a819f035607240e789a5026a151c4b780cf01b602e457d80ff068e0d843f98a1d108a1c9402f419f866a09743b582811b9e032c51d80c9033e0dcc153891c833f07dc19a825d0ed60a046e780cb1476032418b8adb0086127c16384490872008c220802d0a8e16342768563074244141b08ecf033d07de19a825d0ed60a046e780cb1476032418b80430a06018400d82f505fa248c1548f1680870b1c53780cb1476032418b833504ba1dac1408dcf00c201941fb8029004600b464383f9152e1bec18d8d8306d6074402183e105fa16e41b081f686d7006c011802d019e0114037431b8896112417b839d15c903260648a6f058f13dc10dc01b004613ec03540c9858e27f40658a3b066a09743b582811b9e0c6c064821a86370b1c551825d18bd086e0658a3b066a09743b582811b9e112c18f82a9046a078410d8b010543091c1f1421b835607240e889a501ae24f2064c44b08820b9c17980c9055208441f2866b0b0e1ac2064c2f305ce00bc00d802304360a840648068858f097455d83f70036008c1f982c5137a17f43158a5485031e4c3c78aba83c713e415a87090896112400d802d0a0a1bc43bf8739073a0d846c180cf0d45055615685a70b3a2e1416340d383c6140451683f91445032e032833501961dac3c8881d18a6140427c81e314aa29bc1fc8a9681970ecc06980cb02aa0a045974303986608341058c610cb63202140cabb066a316c1fb83f3058a06d62f28c6082ab032c0698abb061e1c0419a83b318662b0c414850309da13dc630893d150a29bc06e84a3037e040c3f98ee509ae22fc2a485c51206287415783891df5034e06583f301a62a6479181e3137a2a8c2f18aae81a7032c54b80650a0229541fc84f914dd032e0da80cb01a6019427c828102aa140432d822509de0eb432e8d911b461e1c35d871d0e661524282871b06060b5c1c6836b136229944948a5f063628221b5c3f9136a2a2c4978a77141e0c6e185820d01ba101c1578baa860726bc5208a47124e290c5038a4b0616083437080dd0e0e128c15783892171055614083350f3a01940aa8d8085030cd43ce83f707ea0fcc54c86ed1e4614140f18c5314d226e449a8a9d09de3bbc370830b0e0a083453e8a1501ba0abc1c4834d1df620bc49f8f2113e906d606580d3066a01940da84f905020c0c629850103c60892181c3350f3a0194225844107e6368c28083031e46078c33243038606293c4d78a470cb21774525430382aa196418183f9136a17a454543039b162992140c0651532140411280d50d761c6a112ca5d15360fe453941b58196089406983350f3a0fdc1fa8c5313ae267427c84ef071629a453e870706062a3c54c86ed13721414777830b04160a0449a8a15036a0abc1a684c11df90c0e19a879d00ca0fe46c042258196034c032802f0036008c0168501044a255c0f1859507f213e44ad42258196034c28082250605)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x83211dc5e10bee17b455081c70be9083652585df0bae294c0e38a4684170d5c1a689e48413006c01186c483c734d43a48d48838f1bb41fb85b883771abc83a41b9875a3b0a0dac3a3063506b63d988ca834b1a545784185801223720c1c4611655055e210831282ab118447e413f86b21fc209ac3ed0951044602984148213118411d40d58f2e0352081c4890b8d039e19189548183039c06040f788be39e207ac7b70aad0176244805c81db0e8c13c405f8e76017a071c07b12fd036e22d827080af117483b402180ae008206ac66d17c9034e2108428819b11ec28b40c788c2452a05bc111059102461fb83f30589017e063850301a6024402f8043019a036c4a080b707c605d48798363175a25cc09f8a1e819b034c048805f0036008c06a80cd018e034c24f809100be010c0328941135202dc1d083e307ca03b4599855d150e0374021809100be0f9418b8a0107c60d1c12e8abf062a038c4b981b90db903b600a81990ebe1632066c0d30122017c021801b005a036c4d483a1016e248c1f281a301c60c5c4b980cd0aca1da2071c09100be43ca06dc0d30122017c00d802301ab27dc03440d3818e0974048805f00860cd401180d3074603543cc80db01c627d40c18d83142a315441a8503126a04fc4ce8da30abe24dc07640e381aa031c19a87991882035406383350086097406984ed0f3229f406d80650122017c1d180f507c209141a386d90e020fdc06e80e3105e20dc772888f09ee29a425180bb117e12fc2a4873f12d6055435d85b3151d03d606a833504ba1e64635809081c72b2c6cb40db866a1e64048804304ba034c1d1805f18d60f9206ac091066a010c12e80d30746017c06a83e505ce0c7c1fb83f30ea2174455040d5866a0974048804301a60e8c02f801b004603541228c8a81ab008c06a84411d9e097419a87191552010c069809108960fdc1f986830cee32946bb80830cca26842e8855f05f20f1206ac25d066a010c069809107ee0fcc7438aa101aa0a743a840d584ba024419a804301a60e8c02f83e507e60fdc7438aa1063e1d42063c25d0122017c02183350036008c06380d3074603541f2831f1b99035612e80d501221d0415189ba81ab031c19a8799149e019421c844107e6128482c40d3957e1e6455b40c784ba024402f8043066a0fdc1f98b2f13ee0b1455f8c870bca2a92048c0910196031c4f38b2d019603242778a2909f2289c03283f9145a2a646db89ad0a0a0c142fd8924819313e451380d300c902460658a37066a017c0218a3f018e279c3718c33061203244818a0506a203540488c5a81b305fc66340d5893e13b42c68a290a5e140c27b8925144e02ec49f90bb111e20da064c0cb066a28dc06389e706121b8c1568043147e15242ad855f1452261407180d5140a1c8c1a880c9124a036462d80f5117e036a07ac0cb146e0c2444a8f13127e036e27b8a2681b3032c51b82ad0612035450280e30e020cd406c889b10860c0c2f2834081b3038c032841d09b1035607180cb146e1c0419a8c33008628fc1fb83f50e663bbc7f58d910cb232046308397041e0b8444c85d9117e28b437c8a268193032c0218a3f066a28dc2ad8a290abe26140718549018e279c184870118660ab427d8a27117e225444d86db108620a42e08c60818f3c8406583351866010c51f80c70df620a43ee8c60818f1c2c15a877f186628dc4148c610fba3cec0ff85e718e1024641481b480bf032c048805f09de28a406484f9144e073449284a30dc206ac19a8f2113ce0c1c16e80bb0fea031c7898747127d032604880cb00be13e451386e109de28a40d589530a6a14144a98a270946249405c80c78a6612fa048c05f0086112421c801b005a13e40e781d10a8e033c04880c9018e1b3c2b88ed4819310e427c84490a8e010c0f18a7312e6280429a80bd1979031e1e68347039e00b427c81d10892072409a83230e12008c27780f505fe08247ab80c91e42031a064c02d09f2006c06789211412253c05c80d8818f00b400d80cf089204d4063897d123e25344f5812101722dda063c2af005a006c06780d5018e32f429a8929131a297c18380db16fa0e4c06440d5855e256c4a2891512be0e4c18380db159603263838ea68123073c016801b03a2033c22481c9026a1c240118afb12e60e8c2b984ef04fe03d415d8f9880bf0324048805f01aa0cd43cc81d1054e24d206ac3350122017c13f82bb01921e640e480f70206035406d899c81ef00b401180f707a20f6400d820902ae373c38582ff01ea13b408440b78036008c05b4157855216ea081c0c9062a024402f83d5066a1e6438081c901aa373c4ce81cf106a364c62a8a1502420abc3918353072642ba06ac0230122017c07b801b016f0aa4034405f81220cd4064804301960fdc6198a3f00be2cd406a86590d361aec63085b30b59017e06580c9066a017c49280b7140a0abc18a8043147e024413f87010356261406d839302ae06141c980db055e0c5438082e10ff2040a0abcc330c8a197432c8c8118c2020c31640b78086032c0ab8a3e80bf03240658043147e06ac0e381cd106a369c02f40918086032c0488a3f016e055e2b88902816f0cd406480cb0122010c51f8c330e0206ac1f98a05055e02dc59a8561038e197432c8a29124a320463080dd062a0e44107883a816f) (ReplayFast.packedGroup 6 0x11040118ecf0896025404886651b6606940338a4f0c92292a0d2c9350c9224c20cfc44100463b3c22583f707e63244706825f1c3606061628664827f009c09080450882008c767820d07e6271c0c08e15036e069409f4181938e009c0908045008608340cf8181036e06962af8978833f11040118ecf027e0606709805f0b0a385c20d89cb00ce1ebc15789da827f06fc0db891b14c225e2090cadf050e0a2c519404585b6010e22080231d9e277c02180cb0b1228ec065878b004e2abc145820d07e636d44d280450b0a385c24c8a5509da1ebc2af8067150a2aec0d3893d01ba17ac17c813f152e3d845514045837e336c49e40438f6e0c7c4ef8027155e0a2c22080231d9e08342258439066a0f940218abb01222a643328aa30c861e1c0d286490aea3962021c33513be2abc1458711039e07246058835134a06040418a1d0242361a013c04504f60b0c022827b05022a14013850115760fdc1f982c51546083406e8043019628ec3c5813f13be197406e813f13ba277a09fc1bf062a1c14107828717da3b6c42b86b51e9e04fa021c027008a08343da89f7035a073c0e4819f0ae225bc41a89a513be240c0fb8a1c804f01141408a8504f60b1c01385011575009e51d8ac300861e2c18784f70a0629bc49e802701ba06fc7a442c7808a2b0c3e380428587019c49e428189da09ee02281c394aa0fdc1f982c51546006c011806b0a0a179455d404580be161402240bb81762eba0dcc449005a04ec0e18138827f0c5438a41058dc61b644fc41018046110478081a904223b3a022c3f30202019c14081b900be0fdc162820d0f8213b427b8105027e0114514413f8e3e017c3c583f707e60b141c781bf036e24c449c8919061e1b6438a88e913160a9c82a891b0c8a084442a404580be1e2c10e8341146e249451386d9175e02cc05d89e7008a1f72082c05f0f1604fc0828a37124a301c5134105871e09ec161893920820d34082892084f7017c3c58a6d12520c3c13d4105871e017c3c58105058624e448c904106b20cf448a42c389460e3c02f878b061a037407d87f30ff6262c77288f120aa135c01385c3154104fe02f878b004624ac5408a2914be0c3415782df027e08441a6895f14160cf41d28b5282030fdc1f982c5043a083408082eb05f61c2411a81fd058d0a7e4798ece820301841fb83f3058a06e4140821d041a008c22082c902020b0c322864d13963144356829e8587006c011806b03720a04106806107ee0fcc16282c914460e3c02f878b20aa2414789876b0896110419282e1058619ac69842c3864a24147898c5d03c20b0c0fc89e885c308740808287139631740f081fd03f21f6a164c01b004601ac170841d083e0b24724811b145e388c0db828713321ab44ea42e18036008c1f9806b20b20fcc7338e470132046c71042c98036008c035841d083e170c7248e6b0236344471180931b710b1e5dc85f5149617c455042a78c9a418a0dcc05f0f8e017c0dc87b3043a28fc2c781bf12821f0455f85e500ce29720dcc1b900be0fdc1f982c5041a0b1c51f82a70592339416dc58900bd0b261f98061043a163c10882c90832162464880971c52170c717869708250b2600d802314ba01ac225844907ee0fd42ed85e515362afc37687090daa3f7c1d28738854f08742c7844b0036008c22089e10cd60a1c1648a5d00d631ec21082a68593278402f878b00ce250418682af17da2afc42b84f30fee03ec54342c78f66017a157c05f0f160c3c36c871511de23c43fc8f3517da246c16f80fd06b20d5c059894b22462702153c11b1c2d06e602f81b9043a1ecc2c78a5d0f82179455f41b9841a0a0422080231d9e08440dc806700be1e2c51f8941037e0c343e084ed157e2a1c13dc6d904f50a063e3805e84f703747a3427993a609da131cdab083636ba079c0cb07ea0fcc079856f09c908ee4e98ece8197032c02f8a3a845b017c0218ac2841b08241528209043a0fdc1f982c504f208b4117823b041a019c1318aa316a22a84498879904f5098e13f83f70bbe175c55d89391526017c2dc878b0dae1be437d82a314da27e41408a36845b0824117844b087208240e3864304f2098c1f983f7058a087411d820d0a0e13f413f82a3003600b4116831d055e0a9c54b42af8bae16842d3893114ca27c405d8dd8854f017c3c5892f14c628b44f786e1050306fc186828084f3098c104844b087209e455481c70c862a3c2d085a7045e34220e3c1fd038d09e6557805f0f160fcc1fb8209058a2a742f285d9149e2a3c117827884c70fcc1fb8209058a01943c5822f04c62abc54e82a7155217942ec8a4f151e09e603385b9126a1bec18a82a313ea09e451942a787e60fdc10482c504c62a74557822f00ca1e2c13f801b005a071c54785db0dbe293c03384fd126a29a4151822d14660c740df830d13ea0a061ab80bb05b5098e104822f07e60fdc162821d0476083403382630bbe175c14081c709fa298c497844b003611040168297045a19944e8831d0c9227bc05d8dea85030fcc1fb82c50896110455d8a9307ce16e412286fb05460a5c4fc8a370cca0d5c632426384120fcc1fb82c5045e087411d820d00ce01943c58aa31262098c5a88aa104f716e418a86fb054627c4517827986ae09c60df82de84c708241f983f7058a08bc10e823b0a02)) (q (ReplayFast.packedGroup 6 0x84455e8b532066063c080896b008903b6220844b07ee0fcc0c040678f1603b4151871100ce009c1bc824d0c7a04fa076c2a3004e0de4033802701da0c7c0118441178e0f7c76783a11eb22aa45508abf13b62684323828b03710696013820906f20aa47a1802682d3009c3df8334820b428c60440e781322ffa05dc5cf1c95017e00a8d24804f017c013801b00463c12048c751136e2a742fc8aa080bf009c66940458896006c0148023088200b41f98b6d16ce1982021c04313720a34519404385220a4c4d64027841a112c220802700860844022805f01ce02ec1cf81fd020a02443d8866104e904161fb83f30197041416280ca820b0fdc1f98aa901e70b1409f40bb81ce010c1088027041a112c22081fd012203a43308043008a017c108820d01d21dd40138043008a02ec13d805f034a187c10783f707ea1c5c36686d481d3008c220827881cf02ec30f82628177009c22584390502190c07380bb0632401205dc439004e112c140804500be098432181c70f92039c7e1820b041e039c1068d23008a009c22584390502190c0e3810504c203a4021805f0f920eb40d2878b04220fdc1fa802316a63edc11680f30eea1b5437c81c3052602ea074c2b5056e06341058d3881cf010c013804500be098422584390502190c0e387c9075a0fcc1fb8e87034a039c3c58211041a0fd40118b531f6e03cc3ba80e904e204141c282b71dde08b437c81c30176074454089f9127205a44b6427187ee0fd415a862681d3157c074823506fa04140e2834700be1e2c1fb83f505d20b8c180832503461b5408f86f901760a9c50c827112410a9e1c483c8817724944f38a37145202ec513428181ce098e106824a8417082c612426181ce010c108820d1f69039e0fe8027008a017c13181a5089610e4321820f00860844106844101ce09ec048832713260984139427b80be0fdc1f987c91d0e06d20d2c7090e161f22073c3f707e63a141088277002a09847378e69034a0c9c07341a58d020692131c44b004e10e4321820f00860844106831f04c6291400a8c7704c1098e18f844b004e10e4321820f00860844106844116b22af4130cc7d0046110404580151276392c7128e68845b0844225802308822d4c7db8b590d59083e022858500bd07462ef8a7913e2299405d893083872aa453e893513ea02ec53441b58196039a09fc0cb04c22a72073c2631539032e1078b50808b010c013844b08822abc0228b5901960a4c51d839f03a2070c07384ed0f6e06d444886cf0aea3b52073c027155e0fcc1fb804303a23a1c551820d008a032c1498a3b027e0c7c220844b16b21ec40738c85066a31347d8868b211d074602180270882112c022821107ee0fcc0e840cb808a009c021821108960fdc22083f3019607462e8866081970fcc1fb80431d0e2a8c1d6820d0576009c220844b008a2d64557821103a2032c448831f1e6e09ca0e8c2bb07ee0fd43ba86d50e2e04fa0dac211004600b40658891063e07440e48ef6834b005476f8e4a808b010c1fb83f31d0a2a8c0138aaf008a071c09f404580860fdc1f98e851546009c0d28aae8087009c22584410086199c0338045038e06d42258027087201140e386430882010c3338067041a09ec090822d156e2a944f082a7153508b601380430882112c3338067008a071c13d81210872190c1068281045a2a74547864d1c9a168472e422d841a009c220844b0086199c0338045038e10e4321827b02420a04116864b1cba1a142c28e588503275c4ea89d10c8e0a0213dc7c504590116021822d004e1104225866700ce083421c87c9008a190c0da827b156e2a944f08a9b05160a9e324828084f711040118ecf04f6275c4ea89d10b12191c3108dc31cba024c718427b84f62a74545828b0c960a063108e5c84f7083c131caa904c31764547420f8bae177c54941b5955e2a8c0d2c5d7152d011601384410896010c3338067008a2abc551813f8bbe2aea022c043004e1e2c220844b0cce019c0118ecf041a011417682f3070e06d41ce83cf07421bec0d2813f156e31b4552413f80ce04fc54e89990516192c0dcc0831b6504fe38f831f0c9a0a9c48289091e2620ac09f8aa9142a27d41a88bf8827f0c7c0dc828b0bbe09846918e0306622862022c78b0882112c3338067034a1104225866700ce011454e8aa9156e083c36c871f0c9a0e641538c31120a241c444813f03a2072449a90ad133904fe18f83dd068e1d2c30f89c2808b019c145813f05162a943258d308087010c1d180cb0f5e1dec3bc83a9005a11241d7813b0882008c7678027041a04840228263138e275c4ef89db12f227140db86850785098e1f9885b00ce00b4224813b07d22c7c22b8263010636c46d98da51b5a361c03d860f083605e428c90310c9219cc5518a2f15420f0c508426380ce26744cc85df13410116090844100463b3c2c28dfd1cb236bc72b817f033e25e2021c04300be1edc02241f7812633b20d2c9d713b6177c4ea419f833e36bc12b8da8833f09640d2413f8c9234c2033c3f707e630fa022c043008a009c519805f043a1ebc1a085df146d011609f802702420114021805f041a161422080231d9e0fcc0cf806703ee36b404a8e5083ef098c04a841d1c91019e0cf81bf0882008c767844b00ce36bc04886651cb2069612f8e3c80cf) (ReplayFast.packedGroup 6 0x83e03c902a841b10847c940a5814a33aa080c047020108060dc852c8037006c100420b8036224a104c01b176d07fe00d8f7283f7006c36441d180361ea20e6c01b1d1d071e00d8fb88387006c51c41bd8036412a0dcc01b0e5106de00d8fbe836b006c75941a58036114a018c01b0061029605284951ece33a422d846d19c6182434288c51d8d02960528cf3048a06920d8cf9110c206b63479028834b12547b381a5048e33820d2cce519d2115c0a5d02719c503a64308883220d029667480a519e6090c074410184be183c55940e9803603a46568ce70836115c672818100fa06940a581011472200c6788693110a441a0a5ccad006e339c0a58cef09762ca466380571f02143467841a599ca106c2368cf50d02170c671818f84ae183c7ce41018036119c7478ce30a16148463f8cc681d3090c6738bfd125a33940c7818100fa01340808ce308da1a04074900d20be451c663418f99ca2ff4496818100fa0134671818f020333d4248808d095e04020c7cce700f633bc20d845708da0fb4340860f159233c47c08cc700ea032a052cce9014a106c22b8ce719c232b42d3911f10ca205c4718ce2814b33a420d8457014a338467181d70b4e3abc75d821d057a037e26481152021007600e8a4d18de2a9a052cce9031e106c06480b308da0fb45fd8bf719e6338467780091922338c02381d7014a33d434d81970012324402380770072106c05983ed022a169c88f8eaf1d762174430821d057a21a43e5888300e2404461c840b1d4a13f42f384a701c2135456884f5113502960eb80770072183c12f8f0d16be0d9c74588230b56167c288850f0a261f3435b80df0149065e88f8eaf10ba178c57b418f99c633846748ce508ae3fd20c0cbff19c905a60cb88e2827f3b244348f411f7a30e2094c12910f904e62ee8c38825712ec29c41218a2610bc0068e8a8203006c02681fb126503fe217911081e700e430c40e99042170c06ec8d120c1032e3078513066204a409a40c988b233ba05cc3a30f5a40fa048cfd31735019e35f852c80cb0ac415987ca808b084c7b040438e922542017c4d107dd00b62678830805333b46748ce5012e263c6484027803635fc73887848047014c24484250821006e033802900c2011419a8027005a006c28084f714da1e545398e91209e06b445d898d139a1bcc6da85711116196409c401b8036008c489802d00ce00a40228335004e086c536879514e63a4482781ad019226344e680cb0a1100b625a8067008a019419a809101721414021802d044a1e5452983f9152500b6048802701721414033802900c200bc00d8023005a3a4482788bb0dae1bdc06e8a531312272c14d89e9061e0e3414381cd04fa0d540d840dd805206b4013904f1d2212d402280650172010c03383f905ae2744065c11b1b69010e01386f300850326022802707ea0fcc3938f8281733144048c0670a0213b42818091061a0c3c49c409180ce00a40228335004e024405c86f301922a4c4978a77055a06fc3ca82dd15361fcc748904f132a27444148b75151502e60338029008a0cd401383f701721e543198a9281931bcc37b89ee817300a403080271176010c54d409180ce00a40308045066a009c1fb801b00460fcc3728069058a032404887950bb22a9437389f08123009c4fc893901220c6405c80b305aa0e044b640c9808a01942d380670196176454080c91271032e0338a79126203260df836e8123019c0148045004e27e45408939037e037407f87f51e0e42ec297837f1ea5019e0148067008a032401383f701221bcc3194091946e1f7451685f30681010e014802707ee18ca014c067019628cc013825d01962aa40488045066a019c00d8029004600b41f98795156e22ec17182ef05762d9c13f8043189e06d2048c3f707e61b0437980f30121032e12e8045066a019c01383f707e61a4461b82bb1176024437980ca808b009c3de87bb008a03a437b85bf07ee1d440da81ff0b7103a60b48045004e1eac3de80e90bbe2ada074c0270f7a0404033804304fe110422587ab008a16fc33080e9024104060808181027e0e3c0b4830f004e1ef43c5818f142a04ac5c783c6825706f40db8969025626720c7c1690bbe01120c0c169008a009c3de8180820304fc1c78169008a16fc01387bb0f7a1e2c39281a513ea063c08041a587ee0d2445b8857036a256437985b903c2337a0c7c90d1e6a22dc0c0c5df13e905a6022813f004e1eac3dd87bd0f162aa455f82930c8e0e3c0b489f9030228643928a1b116d060601387bb008a1ef42df83f707ea0adc396836d03021b5437981b482d3009c3d587bb157e01143de8aa90c8e04fc149878b07ee0fd415a86f702d2286439683690daa060617b833e82d30e3c3928771121a3cd40c0830b0fae26ea022c0270f561eec3de8169008a2a820c0c3c1078e0d2c0df896d153e24e20b4c0270f561ef40b48045153905a601383f70bd617e42fa86f30c7a16ca09fc0270f761ef40338a33146e177c2fc834081d30844074413994da29942ec8a6282030fdc1f9844d0ee2270432286471d0a27c2076c0151a8d02461fb83f50122089c38680450de63bfa022c3f707e601142e6406788960fdc22083f302d21e2c10481a500ce03b414e818081db315c18f80270892008c01683df07ca0dec1b2813901da))) (q (q (ReplayFast.packedGroup 6 0xaec2b882c3083e11b40158d4b1a0e164c43088831fc616246ba402b8d3600ac708899b009e16242188159042e06a40228d3b19ae34646b7833102fe1a3c58c40458056266c027869b086204f42c480511e5a0b0c20f846d021a185428680bf008a10dc5ac91751346140419582bd016a35442d38082808b1a6c01585890586107c2368615008a190c39d903d113a3b1443488851872126c2f18138808b11b420f850d0d3638444cd8589017e014479682c3021a00ec202859b1e763d843c2828f0532011478b850106560af405a80839aa243dc69040458d7211aa015c2c3083e043401d869b0c2a0874115823303a2020c2c48045086e10fc057813d1f56007c01580a716b2043401d869b0376074c0fd827d1f3102be236841f0a1a02fc10e869b0c2a02bc14b8665204216fc3b58c3910de22bc2a9817f0b4e3342022c41f05860874041810d04661a6c30a80450c861cec4fd8139027a233c5da41398a1a107c23680bf207a02bc44e8ec510d2221461c85d709350116202841f05860874041850d08da1a6c2cd8f3b008a0a8c14b828f0f0a0ebc0e9813d015e02fe67e83151a1902be20f80af016b14342368a5b062a220434e8d34815f35447798d20810734646828fe11a91005e70080af0061004e0eb82bf006a05a2006c30d048a003464f841f1926323464d8c99002e3252006c30d048a011c03b830d07da004c00680bf083e020c8538cfd196a34d401a85a708ae083442e87cb016a3aea041c00d017e047c04181510252079c01a85a708ae083443288170afa238c68c40bf9a7232ec0a8801d8afa357a006c479003a107c0068cfd196a34d422b859310c6218476288830afa34ec7f18d430aee12ec7c48d3c801b007420f811f0106003467f80bf025315f468240bf88ae00dc25d8f9110c63b1429f8d0d0aee3fe4683400d803a047c041841f0d360afc09482bf001a344c05f81d7027104a624b82c302ba14841088aea817f11e47f181c0801b00d42d3845707fe3aec431800d03ae1fbc05f84bb0afa3462041c41f008e01dc1f68caf196232dc5f58bef0072075c2d3845706ea164c10f822310ca217441288690f96102c25380e10f9e096c633401d9a0632ec00e8d39057e345c6a381d70b4e374475d401d883a351a009c04700ee0c3434d83ed00260ef418b84570836020c8538cfd196a333c01a801c8107020c6558cc90a2a332a041c145195e32c42d3833103ae3abc75d8197043a0d6c10b8b950c7a2e4a009c04700ee0c341f68317083e020c00990a719fa34d4667803508ae007605087d50b25004e20f8083002633446648ccb002f115c28a4013883e020c34d80a1083e005c67f8cf9006e2ca41988d05002615ac6834013808e11e403b83ed0a323a6426f8129046e004a00bc0a1083e011c03b83ed006a0afc14e8d1308ae2ca42d38eb90b26346410e885d1d3621a426f8c391a36179c2f181c3002e0072041ccab196a32bc6588cb70b4e00e4198845707fe219442e88251d36450c0418122862f0a4469c431588b21d1c8718fe286271624654430d861a3ba420d845708da0c4c6499145192d0c4e1868ee90836115c236809719f600e4106885d10c221a44418c390b7e0c4c2468fe3200234ca189c45719f600e41068861110634b452d830f8b1234ca186c57d080a3ba46948bd31a0641647278d16861719040dc8f3886131e54589430788ce14840e64305864201c2181cc97193e0b6604c80a4853f2f4c6468c8f1652326214ec03503ae0cc414e80a1053d041e01d8106854f07dc694429185223352109c15107721d1c81e884f04250a4603c83ed1a0632ec68b8c9f006a028419881d7054d09ee0a48cd4843722cc427835c8423119c16c86fd0eb6151a0f9c039044212440268ecf1a2e094c57c85cb204d03660be80d883bb119c0e6851f04c61a5c2d785b10a39074605481591f55031613d821a8157199410880aa818701fc0548030815719944c9827280cf06e403387648043077401f807d004244dc10381d101860314148401b91c212445ac803f00fa008418181f30596006c0e880c30156029c06282910daa3f642e48ee28607081c1808bcb16fd0c061038bcb035d0be65708add0bd62b8a17bccb3196e32c47278cae85eb07341048b6a82cb0b340b28b4a85db13248aa42eb809a08ea173d13f0d8644fc24881cd1f661b1c758852c85c3185434b866085bf169425c83fa84c7119c34b826285bb328c613913e85b732a461d913e85af11648ad42d5992a301489f42c99846308489f8ca0858f097c68c42c388ae11646a442b78c2e166215ac1430a26031a159cca3194215a465442b199363ecc6a542af8cf21a4c69842ad831223ea0c8c191032504e615f8035110221fc409886903ca04e4089428d851a0fea153c047053a0a7e3e88433219d0a760a280a100f2075c19887cd100238720a0c17706620504091429b821a2b3c4194293800a0ffa146c9c905190a4672d8b48851b18245019002851705248a1427b891a09ea065c14901950a1e247844485031a7c3bb427d875e408213dc5250c3a069213cc1db21fd09c63b5828e84c718547ca4225844a34cc1dd8d2284c3146c24781a484bb236c730424d809a0a7a116c7050e0e1022113c019204908961db883e843712345ac8eb70349084e15f874706bd) (ReplayFast.packedGroup 6 0x16fc2c48ee9016e00e405a8c970842034205ac421016903462d38221017f1a4c46040b780ca324a05ac473223e025c43081ad1a6502be04b8ca280cb025c67d4019848a019401a84890c2a1a6c5ac82c30c3e063402984871ca6046c73e8425003201c44878233099e138c02a88ed0cce0f443b5877907520ebc0e980af02e211bc09d850b0a9e22ac457885f110a108488f8a5b1a1902be6838d3d197e346c210851480cb00d464d824508e6352467f84890c2a1a6c5ac861f031a014c69a84871ca639f42128d4b006632dc796890f0a1a0afc10e8233099e138c02a86671a261dac0eb854f03ca206445a4035801a004c0068d53006a09140068d451a02345469b84570842169c0eb83751d76087415f82ed197100d60068d53001a0b0c64e8d451a0211cc2108039041a21844418fe30b123572009cd53193a025c693400d806a004c046849100fa003401e8009037a01340f78ecf011612bc7ef8069046207b40fd403580261244026808b02ea12bc01a8065011a01f400681ef015e119c18381c3039a068c28582e905e208d40838ced1a5233546818d171a8e32ec7b58221212a2cda057c4051a52340c68b81cb1a8e029c72740658026124402684af011600d40068405014a026430f818d011a01f40f78cfb1a4a115c2c9885d1d36019418381c3199a34b40d1876f05d232cc11a810680cb003420280a5006a02646928cfb08ae164c42e8e9b083e004c0268491011605d40e5806500760bdc47f8f7d1a5a3e046664065801a00d420280a50132349467d8457083e004c0268d0f03ae07bc24884af0c3e06340468fdf211601a2024c04d095e0ba407582351e2d00d60048013801a10140098049048600d2024c013001a1014052809504860c0a009c00d080a012401a8049193e00340248d0300262c540eb82450ee6351c67680af01660194215842d14ea29ec66a81770662434409340af801a0124009869b0c2a09143b98d03162a351c20e85a719da11e40eb84671e620a4415f88e3036a3aec4088d61085610b443a813f02fa1dac2a94049801a101405280950606003420280a5012a004c1228b150ee6324c0eb841f1936115c2d38ebb1d5e0af415f821d01be3cc2009c013080a00340248245006901260068405014a012404a830280930914009c013001a01240598d03193e351c00681951a7233b458a8065883a447c42e8869187217142058479045a01dc01c804707da019474d8865104a075c0a08eaf0f96088c25380e10f9e096c197817b16f1012669c8f311a8e10740e58f9110ca205c68185a711c62c5201ac2a70605004e0068405014a0254236877319260b0c20f8c9b223e219443088171106126c0098f31169e00ec236911f10c2220c24d885d10d2219440b85a7007240bc10e85e3081a045402080688027004c5a7400d801a012401a81bd183e44fa01ac57d006a091c0064035801a012464f82431a5202bc5e98405014e3ba469c80b51976345c2c48d67016e33545358034816f04340ac899709ee2ed205ac0af165212ec7c8803702a23354432885d10f61f7c4348b45081605d47fc84cf1ac2123429385770ac6359c3b586910f4502be12a8d1680930034024857d0922187c0c6913f0e161c34170804d1d9e094c040841f1f660ab417384550c3e063416a82dd17ea30ec1648a5b10fe091c1458c0c8143250c52d4049801a091c024405781a213dc72140498afa003430f818d04860b0c785804900ae025c16a80a10ae20b72050cc8f19320cc40a4821b0625015e006861f031a090c0248f0b083e325c6918ccd1776343c19880570ae234b202bc51308da05fc77a83151002200c3ff8d3310da1f8c455869718722d142a985bf04a609c2024cee91e160b0c20f8049012e326434980a121220f6c4cb8ca3096a1624752805705b502860a884bb1f22218c4308ec5110614fc7528ca90aee0b72024cee91e160b0c20f846d1a46012469683db0aee32cc0d88d32809301240a88cb3132e12d42c48d331fc6015e3a38881113e0b5a024c50d062a0c3a022c4bb006e015a01ac14906ba450c426402f8a1a05444bd400d801a01140178405017d00be006808d008a02d4024849112ea05d4156841f005e33ec05780a119921ff4094402f801a023402280b5009212444ba81751f660ab401780af006a028422b820d204e21846658d1b11061ff452d8d190b063482050c00d016a02340228049015e12444ba8175055a020466882b101421a4c2be8cd10a3221646a48c03024900be006808d008a02d4024802f1a1d01265608f5f016e08d2017c00d0922013476782531f660ab40228d2519663334050803908ae075c03d846d07da169c1068eaf1d76219442e8863043e088c160882510d21f2c7a08239045a01242198611066634b425b802e817f34a46a38d03014e07ca05ac045049102be65b8cb1195e115c8134045801a02345558491080a1a6c136887911f240842e886cb0b121e12015c35717810036186869b001a00ac2028045014f41646a34083821a00ec0ac81d1046610c2022c57d021a00ec13f82bb183e340c68b8d470b4e075c0ca804480570c34122800d021a00ec186827f05761a6c20f802b19362fa46498c9508ae169c0eb804586ea3aec10e82bd1c22266c0388f172022268c27e832a805715f4186800d04fe)) (q (ReplayFast.packedGroup 6 0x18ec06040e181821a6c07040c1803218540ee848d16b2087c026819d0182076407240c1801a08440ee8019002e087c7d98223018207c406a81af0cbe157c5f941f1809a076e01e8c6e81830774026819d0032091c30a8643087e12345ac803d00de3f7c0ed8b6d04de081c0188fc320760302046cbd7173a1e6c5ea401783ba084400c800d043e07c4026819d00fa00f4246861516b22e243be90c9002e023489e41f18c6a305c17a41dd80921a5c30a81dd0c8610dc5ac8019043e23840f880eb81d603920f8c1f10032087c026803d0c5507c600c804903ba087c34b86150c8610dc5ac803d1a21077600c803d00921a5c10886150b5e16c40fa863f043e01f4248804d03ba07340188b5917121cc429484b10a59005e01e823103e2005c0724049846e006410f8307009a1244108800d01d6012460b913e81d7013404584af00fa00f417482fd01d607fc0f68f16846f0064108800d043e305c89f858c845b355c6a98d550a1a225a111cc2b1ced087e10b80e18422038202ec3b900b9085e1218018842707446b341b1873606c2108c019091200f46e241fb9ca6050202ecb8d17060d445d1405b80ba016a077c0ef006107ce1d880e483cf3f0c8848edc83cb20e45738aed069a2ba20efc3af004d07466078d3283771c3c74641b59a72348c04b8c98828305040c0c181013211420d8cb6d04e6199a0d6c1ad12e22e2c1a48b94835b2e842ec8b9e8347068c69c41a9875e0eac33341a384f6357a0bdc2f902f617e4581417b961e17bc58240d5974e0ae45f180d50f322ea202dcf3300b6243a0b4c5a7024905760a6812482731cdc19f41279f86442419f411388b240f204ec4cf0a9d00d628981490629006601a81130032049c183807d038606ac0268491084a243c2718048806b04e40ca8127022600d400c804d0012124403e8d031abe34a401c822102ba32ec01d816919aa050c24384251ac2435c68b81df15f200c4408809d1fc905a600c804d006a044c0938139032a340c6af815d197604ac0ea803b001234a4110816882bb169c0a68d7d0976218c7628f89090e3582093c035024e15f46764127806a340c01a8019024e057409c41699d5e1064472415d892233b46af81f30b4e0ab44ba841919aa05d47af8ea3197504e601a8d46824f00246944113806a00346a94035806a006406481130afa420a089c035022600640648cff024e34146649083092225d40ba8ead1cfa32ba093c2ad2105044e00680351a0103260048cfa817f00e422b85a7017d01264c1808a806b044c2438127006a006408980c908ae187c0c68421223e026442e8e9b035640d4026800909223334696876f1966023404584af007601240d14127824e00d2044c0091a4900d608984870226032400c8009011200d409c815d19c904e6004813902bb00e422b85a708421a4c11088c1028b16fc09fc425047904e622b8d2d1a56108488f88611106296c2c18d32806b14bc01a849112ea05d409c842108ae447c813869310c2346c4418ea48273002466685a71d4639f465940898112079c674408999d20134248808112ea0ac40ba8cd108de10944a4890f011232da089c00d0032351422b80091a4e345482c9026819300647c081390192006418381130072115c10688631d8a02640048d2b084200246968c4312920bda089c0c90226006209cc0c9024f0064004812381323492089c00d0132002469340c980320c1c1568ce9006b00242108cef19ca393c6714019806a121c0648d030192327c00c80c9022609141534113803200d4064813f0246049c69c88d30b4e33546b08b1503ae320c4028817022604e209fc0c9006a357c243813e82830a9c64f413f819200d40938d03024604fc0a68138827f169c6b0850d024a04e64a48cba824f03246a3412588ba0492091c01919da03260938123006a03244698019191e121c64984570842447c42e8e9b1922328c04c8c97048a32646418c94824f326c091c035090e049c01a80c911a600640d0809508ae331c6708cf10072169c210809701b20834672886510ba21841228817104a3a6c4418ce714b633dc13187571e76338c1a181d706622c6c0f4835b0245049e04a8126819300d42438019006a032409c8c911942328c21088ff12923cc209ccc9b01930254064412b8076030a094d11f1a0d03260648019048a0602064c01919c200d400c812701922c543b985a70842075c7578ebb043a0afc4bb8f30824f0064674410796664412070c00d002502de04a8c9c806b00640068d53193a025405240198afa00d40298425121e133c24490d70b7e121c00c80b701c209142c48e7d020d04966be88a30255041e0ca8c9f1a0634a46af8d671ac232ec2d382210d2211f428684bb1afa219442e88630fa621d476285ff0a9e1e3429b40e1816e091477440b7806a006469c80b71dd206542c484871a0634a46af8d671ac2084c73e8cba816f34e40298425121e138c244840f0236185413f869b1e5a0aec4758e430466162405b88ed00aa0f440c5902103a60ea409e813b0a16351c6818d5f1ace32ec2d387470976229a06fcc931936328c65480d18072169c22b84211512296a00cc57d003102de2448b5900a6046c2128e7d00e2243c0b8823309c623b402a83d10cce0ebc0e940b58d26235a00cc03509120b0c00c842521ae) (ReplayFast.packedGroup 6 0x19405a8457006a00bc33e876d0036003404d80210cfa1db422b847b0836441c44388d91e2a170c74a865505062d6a010c67d0eda046c56a845701362ac41f5847b0356304c6aa850d01922f0c11690c30a62140427b80fd0c1618345f08bc900421fd2064c3eb0832066c68080e31a29026e23d8059091604fc04d8ecf0b7e126c12984190caa239c20888d502ea133c4578554816b15f400d878b001a019401a802f0cfa1db400d80d10cfa032413f8d49016a351443d8887083e0f5a068c76d156a11ec0158d490a1a091c67f80e31a25032624590c512923ac442c8b12806b00d406880890035026e0a28e88806b006c0648105005e19f43b6801b0f1600340048d231a4a115c0268119006a01942be8d2b0a1a02040d58ba501360ed40cd811b0fd2106456a87f701f6225a082c01b048e0322032c787221a0642017c0e100ca006c0068105025a353c2be802e806b186c1ef402f9a161a542378d411ada00bc6618ac11ebe08a420c810b088600d47d18cdc805f11bc25d8251005d04160068105025b03446a74105801a091c68540e58012006a032c01b001a0024698401b80ca006c6b0406f96f613145b1401b80ca01bc072876d08f6041433f801b025a067c0418da8825b01940728105003619fc23d876d04b2345c041c60f010643c200dc78b1a06306c00d410580ca01bc69440e580ca03860068d64815f183c12f825d1e1901960378065015e34b2032c78b0c3e063400d806700ca01bc0688d2480cb1e2c30f818d0036324c037878b0c3e063400d8064816b352469a87a31a4901be2be806e81231cbc3c0888b180101be0378d4707d635840068d651abe143464f878b04fe0aec00d8d0300560242041c8db0ca501be3c5827f0576006c006806f1ae6352c6838d69007202d2037c02b0f1609fc15d801b00de020c06b8d0481070914037800d0f1609fc15d801b0056038406b81eb19fa10848618035195e020c664406f801a1e2c13f82bb003600ac070876d0cfa33fc6a48c9b0a1a091469a874700de1e1c1d7888b221a2c92037cab500de344a070cd4f1a16035e01c80a18842028407240b5884203944a183d68123345c037c47f03ae183c12f8e8a80cf025c06f401b8486084c00d806f00ce059c2a0829a80cf01bc00d800d007a091c1448e5309260c2c086803d22f218c43208067034901be2be801b016a0384118824303c206ac006811b011a01bc7b181cf048e3dc41ef89ff074206d40488f1102a22f4a048cac515b22bfc06b8aea80df003400d80b501c2090c046811b0122222c0968105045208c40e9806f048e061c5e8412d801a006c4458243020a02d4070803d1ca6124c1448277038a091c0b886310c8207b40d2820b025a07ca070c03d001a0a24729849301c2076205ac63d0035024631e8f590121023605a81dc80df2c3c1848af4805706541618d46803715f41238b990056090c2da800d148a174c009821303ce0034123802b048616d45cc81db1dd2084c0ca81b5020a004c2e9806f098a124c439841f016a02340e781c9038613dc14d85b50ba60ecc0d7821d03f22ec40d686ff073a04dc00d41c38236107c01e8ee9032a041400685b103fa18fc31782031e563b9c0d2801f008214a45a5829f012e070a0edc5b5001a29142e983b310e61c4479087c30b62004c77481b5032a084c0ec821d03b6079e69486911aca067c2e18b7283b7107c0d6c0b50936221c3e9887b0c061e942e1874717b2025c6e0408d977e2f0c3c68bc080572e64123802b0486003424981b50426035451a87870f121cbc3c082f30e62174c0d2863f011a07e40d7408d811a34a4348805c811b1a3c0d6808c8057090c00680131dd206d41098f210a02076c20e802b03bb19dc3488e5883b7107c05a802b972e00ac5c341d9807a3f0479541c38d1e126c43f8869157234c209bcbd10a5204da09cc1391dba01fc0d2419d9d96079a05fc421017d04ce22c8fe2823b19ec890410b80120baa07fc46101fd03ae22e82de81cb115c10640b1812e07da03ac1bd227d01be2d782b680871184021404b88c214f2024c6750095008638086da80371c44585401988fe2d7a00bc07f0a520692006c0490d2e185410f849116b2006400b861f001a084403788e101d5005e03a8021043e006402486970c2a187c006821100de005c3ac874f0eaa013401e830100363f5c034402180ea187c006821100de005c02487590d2e006430a87090f4e00f410f849111c22db43308bcb0ba2081c01086a28093012430f800d042201bc00b80b103860a246ae40b1809201d430f800d042201bc00b8019042e00f410f807d1f660134058819d021607640f780e48217123431c830101c3091c18540c18d7a1b2c3b240b18dd6091c3b286410411012630f800d042201bc0244091807a3c847848fc1065101d6108861f001a01bc31e801680df063463c401783ba15bc00b81dd0032090c10f8fb30541005e0ee856f03ba0384026819d00fa070c7d9801901820844006801700de071c1048345048e07e40b7807503ca34da037c43b182e08a4118804d033a123407280911fa6138432e8562802f08440ee80e11f66006400b80c100fa070c026819d03e2071c0e682470a4605bc03a806f03b614ac770855917e501be01e806f1dd604cc08e810b01621c2485582fe83e3)))) (q (q (q (ReplayFast.packedGroup 6 0x33a424a81810132017a09bc009024201ba096c32b1e2d048624381ab023f15c405241199926025467040c9819234f2088cf0d0f72238a086c4950395036e20c80da8217143404d410790be115c1f585a10d0a0a32082c7e51bed03f674b889d188503ee30486d3141903e60508d7a81df183c07740f38cf2329a078cab511162ab2077c25f1cc103b633c8269083e40b2072c33f0e6a04e2064c1551a35019e0a38066817f010418840bb809a0664169812b04f22fca059c5271869029e3ec90f0812f05240f2400b8016162401440758eda0322014c6b3001a1ac2009c41d01e5002e009800b0052121c00d4013801600a400d80751f66004c00680ef1dd101d66948013801600a400d856b001600a400d8fb3001a01d404b80a700563ba40098f0b194e039405983d7212222041ed889f191e091c28981b5029215fa059c41b2185029e03a809700521a54005801b1f6600340158ee90026324c65380e501e501d6005802900363ecc05f406782fe3df483d8112803b11b420f801c80cb11cc2378ca280af11cc64e402f8b463d9200ec5a300ad002e00e80bb003a3494005898f003a325c239807700521a2422d84210b42019484d83fb006e12d465989970afa33346958513005e2b32032c01d001600a4344898f192e1084239891080af1a243a18bf1026500be3048d0e803b00746a685cf003b00740058029049600f408d8c110d2a1e2c04b8c9b056201347d9807521fa01a46a78e9500ca35142e18ef8803b263c0058029003a121c5cc878b00cd00764c7800b0052416400985a108da263c22d8695003a220424d401d93923d942be8f0a801734a400580ed193d002e040908f0016121c014857d1ac211f46a383eb0d1605ac6af87430a1a0072005c5710015007668b86d3118618a2005c01d0102423c014800b0e8614bc0408cbb1dd200dc05383fc801700a4005868b1ac5002e040908f0a5e020408d80290166002c09e81a31dd23584078802f059a015a078c7430076340c2d4912d12c2106425a8f5c801714bc0158cd51ac2002c68b40b38e8602cc297811b0f1606ac08f899702b212d426580f116222b4c07e8d610fea060c40488a509ee13e40a9891717822f7c2f88b6e81e31d9c19d876081df004c64b8d3108360abc2e181011a1d039620d8487002500a601480e51f6607442bb802881cf104486e80ee81bf00e406f40e5805215dc6b340bf993e354c0068d65014e19ec2e181011a2d020e307825702424332022c50d08360112014c5891a6600a4212811b1aa2359c041819b047a01c468685bf043a02fa041cc0f1acd00a62c48d330052187c041818d001a1a4c6a890591aea35ec61d8d5d08ae03cc2e18d0d03a200f40cd804d00ca3cac08c8e9504522f7449d8b2309da15345e640d78fce2d12057c16101ad00d642e8b3c805300a4057803500be0602057c0291a5100d6187802981ca02bc01a80990052160c6a840e59a8e02be0578015030202bc00a80350b060742057c0af01c300540a040df8b520a1459e40dd9d2603c206bc9a71d2603e40d340af9ace160c01ac035015e3532068c099147902d60a68168815f00548478035816a02bc01a8d51013216240524035816a1a3401a846f015e05ac1f58015012e004c5e9841b0a1a3a944409003192902d601a8d47002a357c2868c9f08fa0fac0b586870b4243e2057c0af0d1a026401480d1084a394c01e80b481a33ba487e824a816b0f9c2d08421176502be0b580af1a8e340c01c85a90d0e08844668d16815f00f4057801503f502be01e8a951dd102767528a51022500c602984ad095604440184091967e2d041a48b42802311ec00880dc811b11846af40838b12359a02ec475201d01660f7824c809712ec0258f90806b34b46b080971a960054651402f821a0592010c0211ac200bc0108035013234b2017c0211ac20084017803580360084678402f812a0024651402180b200d4233802f0042006c3c5800d01c21db423d80831a720f8c1128d290f1619fc5d287870f121cbc02e4083848e34a468b8d030cfe032202cc009001a008401780350036091469c8d650eda0eec233878b0cee090c048805902fa327a017c01b19da0086017801b001a026434a80a501ce33a422b802119e900be00d802f010602343c5800d1a6233943b68181013a0f8c1128ba5221a368c0c9409d88ae091c06b8cfa811b0024017801b011a090c3c5809501bd02360068b171922090c67080af19c5020e6928009003601be64d809519d101665938107174900d600d878b0b1900be00d878b001a00bc004808c805f19f458b4021804210848834021891601643b6846f10fe00d4744887504a616fc47a9089082d006e2be80211ac2006c0178021001a352c6b48d7300de430c40d8cbe80df062420d88e71aad00be0108d61004200340158d6919b207ac6a58d7300f2144c33e8d1b07d6183c210903080431e2c006802f0eda11ec010809d0cfe020c69c83b900de345a041cd1704ae020c1238d0280bb222c172805d200a190a037c27f04ae01bc8868ba50b6a02d2064c2570105026e03d809a816b09fc12b8ed316f5026e33f847b0c1e095c04d409d80420394694409b90823982010c57d004100d624580590cfa11ec3b6888710fe3a2446c88750b7e398420b84330139008600d878b001a) (ReplayFast.packedGroup 6 0x27e0018d66813b000c6af40998006358204ac0031c5502260018cba80cf000c73d40658006382a02fc0031aa501660018d0280af000c6a3404b800634a2021c003183d00ce0018dbe8037000c64f40159ade310c6624003803600540198099092a00240058003001a33d2019c01b0012005424a8003001a34c200dc01500361254001800d194d005602c804d092a012c13f800b0d02005402f845708e2000c006842100ae00f40218487084a122c85b823d21ba126c26785bf110e21fc46c887520c2338c0198d1b018615446654043892a010c025405780be108402c804d092a012c13f800b0d02005422b84710006003402b8487084a122c85b90dd0936133c440887f10be21d488f812919c201942a8803b0186332202cc495009609fc04e404b802a017c22b83eb08e21254001800d0096002469584210cf2034c659849b110221fc42f911f19f6343c3078e97041e0162025c01500be11c400d8495000600346508c9701e61084033822f011225dc0258c8c8113019c02f801b08421254001800d01e60054650845708e23274069849b191a21fc08a8869017e2892033c08900bd0056033809f012a026401e84950012002c001861f031a00540524067813e026402f8421013e125404a80090016115c033409f892a0254004800b0006017c22b861f031a10847f9888110be447c67d803d013e349c00ac4250029027e04a800900be108422b8ff3110221fc434888711b219e402684710b863ebc687860f1b2a194432782530a96442c7674095812a09fc070409d8016060204ac05f08ae11c400d8003092a003464b80f308423254044849b110e2364485801b000615ec6548495001a03cc64e85c31bda159465140898036108422b809f1925017e04a800900be026404480958036326a033c14b19c1017e24a800b19d1016666680bb1a59011686e812a806732c40698d188037020424a80b70036090c001401b812a006c01984950006003433c8cf48067000c24a800d0cf21a3c6ea401b808a006c6708ce919e200cc67784570842017a019ccf119d2115c01c80a10af630aa00dc473092a01642be802b1292394c019801b00ce01942c4809d07d612540158421223e028442e8d6f18b2348204ec4950006003407c40659a0a0194657406780b2006c4a4857d08e635a465f80658842012a00dc495001601642128f2d000616246a882a50035016624a80030afa00ac00680591a9e342c6b68d7305a2017e1a78ea480b312542be802b00b2416404f8495005611cc0768d0080b31254015847301da3512022c487023d00762d3811080071254001801d131e011413f800b01a101160228003092a00744c78b56808b016402f8241000634fc02c805f045e00f424a801d131e115c0c68c29185a30bc6798ca508e6242c08d915108423564795801f00a2013c4d1857d1ad601146608d1d00ca0e1c2b88d7101da35dc708869f1af219b43a3807707d63a942988881110e21fc308861310be21ec43480eb081630e426884d30b8a22a43f58713076a1e92032c03d05fe045c16584fd025901160018d6b1a7e00740a880450ae235c202fc00319e6000c684801d0842115c88f8861110612544c78ca508e615f46b5813322810166001849500163862025c45707a500760018d4c802b122c02c40078a1a0572001c495003a263c0338495003a263c15d80b70d0a012c0018015003a12544c7809d00ca0fac22d8421021a126c286887f0da62d3a001c04b002a007424a898f00be08bc04e80c91e5e41b44bb8003014a025400340c98b42108422d803701d20ffa04ecca3012a33c2025c6850afa012c02f811b144a007c8a88419007a394c1178495003a263c00a806507d6116c2d080ff0192059404e84b507f6219443089171106453c06d409d892a000c22d8997106604f4083812f0139041e68c913519ad03fe2d091510832116c01b8f1c819332f4646850d00ee2b34037c6091961012e02f8241002a017c08d8a25184e15f46b4801d0b42013c0289151083212544c7806507d6116c69e804b197e032468d88c301fe1b4c66c850b1e1e062c087406784fe02da02fc685003a108400a801d092a263c639806700be019422d806f1d822194430891711063aa406dcea51a3101be6828c930a1a01dc566860919f1019e00e8495131e15f424a811902ae2c5202fcd0702ae346a02bc495008709fc00582d8803b125400e827f00bd007615d80151a4a352c00e81071a92002464d80770d0a01bc48591511a8a10641f685310c12344a00ec265020e00546a58d4919fe002464d846f0d0a3044037811b00860f5400e805702b6074c7398d1301b63cb200eccff0b1225246a8801d1a89015e6688d49196e019c3a181c0808735240f18d3500ae010c4648cd11d8a044c16b8151096a265c65b4107801215f4037405783c6189200ac49500ae041c00a80e0820f125402b800b090e048c05240e1892a02de005814080bf002c02f40578012038424a81370ae2072c24380a500ae02dc20d845b092a1a1424d8881020e2c5202bc46d00ad038607084870241001e3428b4f0c1212547638aef1186001c01b8ec9047e3cc419683311f9e323a090c137024202940048549016e00245a78609012a14bc342841b08da3b1c48b88870566116c8a940e182421254070812100bf)) (q (ReplayFast.packedGroup 6 0x9ac1178fc1168e0904351404f8c0e008a01cc0a500b2017c050851307da11dc07140378afa027201ac11702f500562c3800a800f001c2c380070ae2015c04c8007001a02ec85483eb0b1215f404f809d0b42008c30480a0800f00dc00380150279001e01a856d0072093c00a8035007233a46a5817d0102001c0d08d4d0d42161413283e71aa21a0c5904007800e00d43508081084e037201cc00722ee00d602b8015802a00d42b6800c806b005401a856d021900d600a8035007215b485480bb016e027405284870b42144c0bb805f20b211e4023810f0fc221ac0428c3904a616fc140809f056a22744508e9b10c20a4c6f940398aca005201ac27f057600540038a750ada001c05484b3215202ec0218469090e04540db805f20b20284167803900b1007e1f5845d1e05005601b805b003e013c00a80bd19e633c4677813319c500560378205006a040c04983eb199a343c0a18585002900d60378205000e00d422f83eb02060484286847d01261b4c6f28d22806b117c054811500760fc40af80cf096a015401a8d2d1a0e037c68d40358242143423e845f07d6024c369803519f5015622f8d2b1a0a037c68c404f80b609fc15d86a10906001c213803b022a19a42c2915700e225740888455087a08ac119822f009e2d6417f805518e60f9c0d4839b0cce2d54481824f055601946758ce119c6107401c8cf280cb03840df8ac680b7007c1f58007010242a404c80bb016e027423e817d0a1a05044a4805f20b2168408787e110d622ac5a28c390aa6094c2df876b051e1a7c04f80230c122c52011c8b90045007e2bc800709920fac040808d00b6068485480990176050405b80a5129211f428c805f20b2168408787e110d622ac45e8b451872094c2df8065051e19b434f809f0aa6007c10e822f05520f9c30287951639007e08a803b00d2007c26d80d301b610d458a406588fa1dac6ed4007800e00de83e800c8047230c08e401588c21824049850d117234cc44e80c6800f00546a68007002a015c011858719d1008e2bc81ab1a8a352407b860107da11e42b685851a9635442868109113a1b4c6894015800e008c00a80371966024c0684037802a161c09c8587006e005403280bd19d6288467140658af200542c3856d01260192092c14d097635f40ae88630a1a3b1476c8d748243024c6874103812634aa00ac579002a034401b85870ada16146778cf319d633c467b84bb0a1a1d0c20e814e802b15e41f58015197a330465c84610ada161423c8cbf198a14343a18cb10b421a0c30486d31186188a00ac6a10af2120c213856d0b0a19a422a843d002a35646b58ed11ae1005600a8d551aae0534092401596b200dc13f82bb0b4210741ff885d10c621a47628c39002a16fc341866513262ecc13383e71fbe2e42068c587195902f62c38ce48047008c003807701760224854809d014200dc30480bd013241642d083ff10ca245c08e856f013d02f602f866310ba01ce82c8f90804702ec0448007006e416405086090045014e2b280988047168403986830af6027a003c1210046001c6a684870b0e352c674847d02fa161c2438d4b1062133c2bc85851a9218046a889f31fde0422003cc7300a6001c660406f812634ba003c58719e6121c6b88579000e35aa029c3eb08be014c2438cbf0b0e32b40be847d1062133c03b8579197a01bc80d405380a615e4243858700ca02f40498cf0817b16840498cef0976258404ac58519ed01960978d2a80a71684244805303760f9c418842304fe1a8433482bb22ae10f423184870b0e138c2c284f100e2390c11988ed00aa06a43338903027605b43b485b68047048402b83e70046047a02dc0650129008e05d808908be16841f5803700b6109424380231e5a087402c809901420274304902f11722042011c023099e121c04c847d00ee028404e80b70c1205f480d405b890e0264050857d08fa117c1f5860900b602dc85e80a480b716840408059016e05f412781d70a4200dc22f802309c613740818487084a122402981bb01a21d4c0b1874d087a016c2bd809f0d063aa4463881510c207a405e8b3c80b712245838ad71666016c1d7872103522c24579869f0f22027a090c90b024204b409b8b3a827b2ce46924137826e161c09ccd2f012633ca09bc4870b0e04bc09b809319c504de30481330b421a1c74f8cbe8267182422e83eb1172230c7ee412f8a5e34b46728cb3146204962d0850d024904b62c381230af204a60498cee824715e469541219216047e005810c817302e40d8411d8e861a0c311411b80fe14840d24119812634c208bc16f001a119407686150706190a089c20103490446211886681bb057c01d915701ba437a00ac0151ae9043e05d90a907d6400c05040398c12168401c81d7032e01ca022c4810846014c022402d805a349a086c0810281041e0a180a4800714bc00180ba80cb05dc03240118cea004207fc477023903a607481cc81f303a40e340f39d420032076c699001903ae23b818e802719ec00940d988ba363a04ac0d9012903a6232800c80cb05f403240e182fa05dc66c40af81263492046c521015d00660eb80188007000c04640db800629ea069c0031a7103460018c1a8193000c60c40c38006359205fc003183902ee0018d62816f000c67640a580063352050c0031a2d) (ReplayFast.packedGroup 6 0x15c4c7800d00320282041c07d04c10206264801480ef001c00481e1068e0922001c0031b4101d60018c8c80e7000c648406f80063282034c003191d019e0018c9880cb000c64e405b8006329a02ac0031951014e0018c9680a3000c5f4404f80063252023c003193500de0018ca48067000c651402d8006324a014c00317cd0056003801500470034010c98f00ad005605080150af6027c003800900ae263c00a80290aca008200fc09f08f619fc03a4015802a075c00e8057014e030a00ec0070012012a00ac0070012012c000801901a6030c00a80070012002c02b80b700b23dd404480fd0132121c02f807300ca219200ac0c30032034c0008007001200ac00580b700b202940838513003a0264243805f1b2a005200ec03d000e002400580b700ae183c03d847b01fa007c0448807059a045481c89868033030c000802b0032007404c847b0106029200ec0010056121c02f80cb014900661a38001000e0024015800b009a007404c848f03320a1c29380b3074a43fc7e180e51f6e08542b18019025613b40b98227079500760038009001602dc02b847b0a1a095c3078007009a0fac07e8e8b03aa04ac044401b9f02001a00cc43b086e399200ac8d101fd001e001801a8003019c0008d2b000600246504001813a0004003827f0c8a3554211885280030004232800721aa1914202912f090a109c250818500e2141431b8b46800300046b540078006001c0d98d9a800f000c2c380328003000c04e86750c0e328486a82530002352486c8ec70b7e230c43b8a2b090e35a2000cd5500023522001c0030032001c02b801500be416403740198006006401140038af2000a003c003000e00646b985670185000e001809d003215b46b44019803200740018036803b006405b817d002a001c061802d013e19c43b6801d00be011c0678068805b0064016401d80320284058804b003a242c02c402d800615ec04e401d802a001c061825f22323b24461913b00ad006600a8007000615e46b6860708fa161c2c28cef1ade05f4338876d0032355486c88310b7e133c61e40198af2000c00a80071ada16146b7858719de1db4338817d008e0b1c0344015802a013c00e4015803a161c003800300a235b400e802d0d4a119400a8cef0ada29246b48d5502fa011c00180191a3101462bc801c805b00742c3801d000600b42bc8cee805b007400180930245007600a80bb003a02040a0800b003b000c04e801d0afa02da00ec01d00be011c00380c308fe000c04e80a103ae183c12f8f6902fa014a00ec24501a6028400380c31292015c00e80888047121c04c4015802a00b408f80a1000602742bd809f000e030c02b86770046242c02f402d802a00b4027c003080100b61218579000634ac00185870251008e2e1841d0201005602c80030af23412001c003000e161c00a8461004600b41f585a10b0a014402a8ceb19ee121c0278cf080ab005400380030b0e008c01685a10b0a01441f5846100aa3574027856d1aad015600380030b0e0054011802d0b42161402883eb08c2121c4a48055197e013c6624055802a000c01685a10b0a0492028ccf51ab6121c4a48125198500b601180150006161c0038d451a9e33a4243883108fe352c267817d012627cc69288ab0b0a2a344e48d5104ca02b2011c0030b0e00b467480af005a101400a8003084e001c2c28d510046166c132917711be015402885d2804700b400a802307da000c230804f0ada352a016c02308f2005403b80868047000c00380230ada35ca011c0071a9e000c28680150b4211e41f684610b0a35ec3a180fb1a3d005600a8003004615b46b84023802a001c6bb847f0006161c679817d0b0a35e433b805b116223640778d1c802b001c0118003002a00b46968093010900b62b68002802b00540468023005a3494046802d1671019646c80fe805b008c04a845d07d6143423f800300ee343c672860f02fa0194016901a812b11741f5850d0006024c671809b012902360118015023233d200ac0150047008c003800313da356c2c38cf50ada35cc6a7845d083a23fc661917713b2342c10e85a70b26219468f881716c1008e001856d004502162c38cf080470234011860f04be000c0428d57008e170c2c28d750cee2acc20e8d4a811b02140118003011a05f42c38ceb19d2000c2c3858519ee0fb4286845d0cee0342046c0030b0a008c12f860f010a02342868d5d00ca11746a8408d88fe016c45888d9103d02164f680028047000c4f6802319c611fc001856d1a3605f42c28d2100b622b44368d151522344a011c587000714bc0158003016e021404c80a90126012c0be850d00462524485808900b202d402b4023811a017a001c0bd00b2008c00140d188fe01dc307884101dd008e121800a8007162405480bb0cde021404c8007013e1aa43b6874301e202ec3a18085013202a43b6866f0c0e000c286847f00ee20f401188d910f6193c2ec87a0819f097c05040bd817a0282063c52f005502f6054860f010a026423f80771e1a209c00f80568153001c06140858ae2021405d8057000e030c0408141090e017c02380d904860162046c0650141021602b80070186121c02f847f00ee41640424087883a0216548808710d501be43880a080d311fc082808480cb097c06b813480b7143483f4055884e))) (q (q (ReplayFast.packedGroup 5 0x1434008804e8027001c2c2801500e6001c241800f00de003401b84610006015402383eb0ada00cc28685a10d06049403a803f1b8a019402e804e801b000c121800d00b618540768007090611940018013009e005c1238067003a01a40ce83310032069401289ab0bde284a00cc003001a016c00b8247001e0074076800708ca120c009819d0c2a190c029844f003e1afc3aa8019022615d41f1401f801a016c0768615000e1194321872b0006091c033800f00de01a40a487650f76162c01a401d8006003402d8017048e03b430a800708ca190c241801300a6003c03f80f9037202e409380190b0a1d9200cc003001a016c123806701da185400384650c861d5437b86eb00aa1a441dc8091174217cc5ce4017801a016c30a800709061194001802900a216bc2d88017000616c42d78029000e1194006805b0906004c027800f00de011c22e80530c2a03b4034863d048e080c033819d02920cc400c81a5018a00cc10d8055003a025c2c5816e803b120c07a81b08033278c4d58a13036217e42b98a168027003402d8007090603b430a80ab000611940078a4908ca004c16282470b0a0302009c61501da07f4321400d8006011c12180530cf6003403285c3083a013c03280eb00a5003600380030486014c007806f008e11741f584870b0a00cc02a810b009d000e0238013000e006402d86a1001a0194213858501e6015400183e7006e1a0c20e8bb280330054039800d00ca003c037801900ea107400388ff003715b40194019800e109c007806f001a0194016895d0082036200ac587000d004e0298013001e01ba009c00d00ca00b422e859310ca245c009805b000e109c0798585006e00bc02a400f8af2001a006c047005a252403a8007090e161c0198073000a15e403740058a1a02d2000c0050036026402b8019018611ec00e8059000e002402583eb001a00040ca850d01c60282006c57b003e0282002c01d0032001c0048015000a0004264800d0186012c02c80a5011202643b780a1100a2094878400d803200142b28000800b007400c80070012030c02580050132121c0638038800b0294083852f005605e400c80c308f601e400e8059017e032400a84b5001a3e246c2889d1142001400780a31d3621d462c8e8110c203347cf8ddb0c160cdc02b8849080616ac428401d801a034c1238021000d00660118006801b01dc00380190042016401e8007037a020400e805700861064233800d000e01f4026801520b2122c01880e7098e046a00ec0150086001c0de80a1098600340618467003a001c04180992182029408d848b00be19ec2e180ea8033001c004804b000e) (ReplayFast.packedGroup 4 0xcc0058036806b1e2c003800b006a18e401980378022005a01ac007084e00a2019c0010d721b0c3b0402b8ada001a010c115007600ba000c00f0af2000200ec02b0039002601580088023004c00d8023084e00f40188018800700440018657004100c601386ad005f006c0354027803601b2004c31f0039000e00980270005001e0038001800202da001c0090476000a008c011000500b60048fb680570ce400140299d6a000a013c0e900050096257800280474354001402180121aaa00fc00904e9007600483e48037013400140198116000a009c48500050036009800303be003404740178012092a00ac1310b2d00166ba8d0d1ade35440028cc480130024001401380fa000a008c07d090a0692007c587000d002e00182bb04fe018436886c105de0b8c0de84270b7208d414a4007800e002a006c3ad004d001e0048006800700440328003083a011a001c015000e109c009805b00220194007806f001a00dc2308003002e014c46f80411cea143400d401780220194009805b001a00dc024804e802b01ec0274011808e001c24380330022161c03940118022003c03788ff00ea004c02d847b07d6003401b860708c2001c4188045099e415c03440118832001c240800d006e004c02d800f00de11840018a8d21ae121c02985bf0066)) (q (ReplayFast.packedGroup 2 0x4c3c5800f006600ac00d8023084e0064012800d0012005c008803d05f61c24013802f01aa07b400a849d0005002600e80090609005600d8063002a462a00bc0070026006c01284270046005c23280f30052007c0168637043201c42828b46801b002c009870b001a0044232801680671e2c003803508ca) (q (ReplayFast.packedGroup 1 0xc67b400b80063542002c585000d000600080031ade30ec662801300360064011800b1aea23fc20c8031007a0012004c007084e0082001c0070016) (ReplayFast.packedGroup 0 0xa003c001800b001200ac00080068007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30012 : (runProg 6 (evenMask 217) (s30012,get4 s30012 0) p30012).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1055 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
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
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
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
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3951 := (m.poolC true [49] [4, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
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
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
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
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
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
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6033 := (m.poolC false [5, 9] [24] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [58] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [58] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h6 h8 h52 h68 h70 h85 h86 h98 h108 h112
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u72 := (R u8 Z353 8)
  have u22 := (R u86 Z1095 86)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u48 := (R u112 Z2435 112)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s30012 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3445,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u86 Z926 86),Z4468,(R u86 Z926 86),(R u86 Z926 86)⟩,⟨Z1736,(R (R Z6048 u6 6) u70 70),Z1736,Z1736⟩,⟨(R u52 Z2670 52),Z7338,(R u52 Z2670 52),(R u52 Z2670 52)⟩⟩,⟨⟨Z300,Z3690,Z300,Z300⟩,⟨Z1206,Z4640,Z1206,Z1206⟩,⟨(R u101 Z1985 101),Z6622,(R u101 Z1985 101),(R u101 Z1985 101)⟩,Z2869⟩,⟨⟨(R (R Z589 u4 4) u44 44),Z3880,(R (R Z589 u4 4) u44 44),(R (R Z589 u4 4) u44 44)⟩,⟨Z1394,Z5178,Z1394,Z1394⟩,⟨(R u112 (R u108 Z2266 108) 112),(R (R Z6950 u6 6) u70 70),(R u112 (R u108 Z2266 108) 112),(R u112 (R u108 Z2266 108) 112)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z745,Z4208,Z745,Z745⟩,⟨Z1545,Z5594,Z1545,Z1545⟩,⟨(R u112 Z2476 112),Z7042,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3258⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3519,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u52 Z1002 52),Z4514,(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R u52 Z1830 52),(R (R Z6078 u6 6) u70 70),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨Z2764,(R Z7444 u98 98),Z2764,Z2764⟩⟩,⟨⟨(R u1 Z411 1),Z3745,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1236,Z4700,Z1236,Z1236⟩,⟨(R Z2060 u72 72),(R (R Z6895 u6 6) u70 70),(R Z2060 u72 72),(R Z2060 u72 72)⟩,Z2895⟩,⟨⟨Z621,Z4076,Z621,Z621⟩,⟨(R u91 Z1426 91),Z5299,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u101 Z2311 101),(R (R (R Z6970 u6 6) u70 70) u85 85),(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u57 Z3110 57)⟩,⟨⟨Z772,Z4244,Z772,Z772⟩,⟨(R u91 Z1585 91),Z5747,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u52 Z2553 52),(R Z7085 u98 98),(R u52 Z2553 52),(R u52 Z2553 52)⟩,(R Z3285 u48 48)⟩⟩,⟨⟨⟨Z88,Z3578,Z88,Z88⟩,⟨(R u86 Z1132 86),Z4556,(R u86 Z1132 86),(R u86 Z1132 86)⟩,⟨(R u101 Z1894 101),Z6158,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u86 Z2799 86),(R (R Z7595 u85 85) u98 98),(R u86 Z2799 86),(R u86 Z2799 86)⟩⟩,⟨⟨Z488,Z3799,Z488,Z488⟩,⟨Z1327,Z4730,Z1327,Z1327⟩,⟨(R Z2141 u44 44),(R (R Z6914 u6 6) u70 70),(R Z2141 u44 44),(R Z2141 u44 44)⟩,(R u121 Z2934 121)⟩,⟨⟨Z674,Z4120,Z674,Z674⟩,⟨Z1496,Z5359,Z1496,Z1496⟩,⟨(R u112 Z2367 112),(R (R Z6990 u6 6) u70 70),(R u112 Z2367 112),(R u112 Z2367 112)⟩,Z3169⟩,⟨⟨Z804,Z4372,Z804,Z804⟩,⟨Z1628,Z5784,Z1628,Z1628⟩,⟨(R u52 Z2598 52),Z7161,(R u52 Z2598 52),(R u52 Z2598 52)⟩,(R u112 Z3307 112)⟩⟩,⟨⟨⟨(R u68 Z177 68),Z3635,(R u68 Z177 68),(R u68 Z177 68)⟩,⟨Z1170,Z4598,Z1170,Z1170⟩,⟨(R u37 Z1913 37),(R Z6454 u98 98),(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨Z2853,(R Z7691 u98 98),Z2853,Z2853⟩⟩,⟨⟨(R u27 Z528 27),Z3835,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u27 Z1377 27),Z5084,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2203 108),(R (R Z6932 u6 6) u70 70),(R u108 Z2203 108),(R u108 Z2203 108)⟩,(R u57 Z2952 57)⟩,⟨⟨Z704,Z4166,Z704,Z704⟩,⟨Z1527,Z5537,Z1527,Z1527⟩,⟨Z2427,(R (R Z7011 u6 6) u70 70),Z2427,Z2427⟩,Z3205⟩,⟨⟨Z883,Z4420,Z883,Z883⟩,⟨Z1655,Z5870,Z1655,Z1655⟩,⟨(R u52 Z2653 52),(R Z7238 u98 98),(R u52 Z2653 52),(R u52 Z2653 52)⟩,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3452,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z936,Z4480,Z936,Z936⟩,⟨Z1786,(R (R Z6056 u6 6) u70 70),Z1786,Z1786⟩,⟨(R u37 Z2710 37),Z7371,(R u37 Z2710 37),(R u37 Z2710 37)⟩⟩,⟨⟨(R Z347 u72 72),Z3703,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1210,Z4674,Z1210,Z1210⟩,⟨(R u101 Z1996 101),Z6704,(R u101 Z1996 101),(R u101 Z1996 101)⟩,Z2873⟩,⟨⟨(R u68 Z596 68),Z3884,(R u68 Z596 68),(R u68 Z596 68)⟩,⟨(R u27 Z1398 27),Z5182,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2273 108),(R (R Z6956 u6 6) u70 70),(R u108 Z2273 108),(R u108 Z2273 108)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z752,Z4216,Z752,Z752⟩,⟨(R u27 Z1554 27),Z5616,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u112 (R u108 Z2480 108) 112),Z7057,(R u112 (R u108 Z2480 108) 112),(R u112 (R u108 Z2480 108) 112)⟩,Z3263⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3539,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1018 68),Z4524,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨(R u37 Z1873 37),(R (R Z6089 u6 6) u70 70),(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨(R Z2777 u22 22),Z7453,(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨(R u65 Z437 65),Z3750,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1245,Z4712,Z1245,Z1245⟩,⟨Z2086,(R (R Z6900 u6 6) u70 70),Z2086,Z2086⟩,(R Z2906 u116 116)⟩,⟨⟨Z643,Z4088,Z643,Z643⟩,⟨(R u91 Z1430 91),Z5327,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u101 Z2320 101),(R (R Z6974 u6 6) u70 70),(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u121 Z3136 121)⟩,⟨⟨Z776,Z4252,Z776,Z776⟩,⟨(R u91 Z1592 91),Z5751,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2560,(R Z7099 u85 85),Z2560,Z2560⟩,Z3292⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3593,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u86 (R (R Z1142 u70 70) u85 85) 86),Z4570,(R u86 (R (R Z1142 u70 70) u85 85) 86),(R u86 (R (R Z1142 u70 70) u85 85) 86)⟩,⟨(R u101 Z1898 101),(R Z6196 u98 98),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2813,(R Z7644 u98 98),Z2813,Z2813⟩⟩,⟨⟨Z499,Z3814,Z499,Z499⟩,⟨Z1345,Z4938,Z1345,Z1345⟩,⟨(R u108 Z2156 108),(R (R Z6918 u6 6) u70 70),(R u108 Z2156 108),(R u108 Z2156 108)⟩,(R u121 Z2938 121)⟩,⟨⟨Z681,Z4134,Z681,Z681⟩,⟨Z1501,Z5378,Z1501,Z1501⟩,⟨Z2382,(R (R (R Z6995 u6 6) u70 70) u98 98),Z2382,Z2382⟩,Z3178⟩,⟨⟨(R u112 Z813 112),Z4382,(R u112 Z813 112),(R u112 Z813 112)⟩,⟨Z1632,Z5813,Z1632,Z1632⟩,⟨Z2633,Z7177,Z2633,Z2633⟩,Z3312⟩⟩,⟨⟨⟨(R (R u68 Z188 68) u72 72),Z3642,(R (R u68 Z188 68) u72 72),(R (R u68 Z188 68) u72 72)⟩,⟨Z1182,Z4608,Z1182,Z1182⟩,⟨(R (R Z1957 u70 70) u98 98),Z6470,(R (R Z1957 u70 70) u98 98),(R (R Z1957 u70 70) u98 98)⟩,⟨Z2857,(R Z7745 u98 98),Z2857,Z2857⟩⟩,⟨⟨(R u91 Z544 91),Z3858,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1381 91),Z5116,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2252 108),(R (R (R Z6936 u6 6) u70 70) u98 98),(R u108 Z2252 108),(R u108 Z2252 108)⟩,(R u57 Z2956 57)⟩,⟨⟨Z716,Z4176,Z716,Z716⟩,⟨Z1533,Z5548,Z1533,Z1533⟩,⟨(R u112 Z2464 112),(R (R Z7022 u6 6) u70 70),(R u112 Z2464 112),(R u112 Z2464 112)⟩,Z3210⟩,⟨⟨(R Z908 u22 22),Z4432,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1659,(R (R Z6032 u6 6) u70 70),Z1659,Z1659⟩,⟨(R u52 Z2657 52),(R Z7254 u98 98),(R u52 Z2657 52),(R u52 Z2657 52)⟩,Z3394⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3488,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u91 Z967 91),Z4496,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1813,(R (R (R Z6064 u6 6) u70 70) u98 98),Z1813,Z1813⟩,⟨(R u37 Z2719 37),(R Z7422 u85 85),(R u37 Z2719 37),(R u37 Z2719 37)⟩⟩,⟨⟨Z352,Z3715,Z352,Z352⟩,⟨(R u8 Z1220 8),Z4682,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u101 Z2000 101),(R (R Z6886 u6 6) u70 70),(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u52 Z2877 52)⟩,⟨⟨(R u108 Z604 108),Z3951,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u27 Z1402 27),Z5188,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u37 Z2284 37),(R (R (R Z6960 u6 6) u70 70) u85 85),(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3052⟩,⟨⟨Z758,Z4224,Z758,Z758⟩,⟨(R u27 Z1564 27),Z5671,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u57 Z2493 57),(R Z7069 u85 85),(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3268⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3564,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1029 68),Z4538,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R u37 Z1883 37),(R (R Z6093 u6 6) u70 70),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u86 Z2788 86),Z7486,(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨Z455,Z3755,Z455,Z455⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4717,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u121 Z2109 121),(R (R (R Z6904 u6 6) u70 70) u85 85),(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R Z2910 u116 116)⟩,⟨⟨Z657,Z4104,Z657,Z657⟩,⟨Z1455,Z5331,Z1455,Z1455⟩,⟨Z2335,(R (R Z6980 u6 6) u70 70),Z2335,Z2335⟩,(R u121 Z3143 121)⟩,⟨⟨Z780,Z4280,Z780,Z780⟩,⟨Z1603,Z5774,Z1603,Z1603⟩,⟨Z2585,Z7113,Z2585,Z2585⟩,Z3297⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3613,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u86 (R Z1147 u70 70) 86),Z4578,(R u86 (R Z1147 u70 70) 86),(R u86 (R Z1147 u70 70) 86)⟩,⟨(R u101 Z1903 101),Z6354,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2829,Z7652,Z2829,Z2829⟩⟩,⟨⟨Z508,Z3820,Z508,Z508⟩,⟨Z1354,Z5051,Z1354,Z1354⟩,⟨Z2181,(R (R (R Z6922 u6 6) u70 70) u98 98),Z2181,Z2181⟩,(R u121 Z2943 121)⟩,⟨⟨Z690,Z4146,Z690,Z690⟩,⟨Z1507,Z5404,Z1507,Z1507⟩,⟨(R Z2404 u48 48),(R (R (R Z7000 u6 6) u70 70) u98 98),(R Z2404 u48 48),(R Z2404 u48 48)⟩,Z3192⟩,⟨⟨(R u112 Z822 112),Z4400,(R u112 Z822 112),(R u112 Z822 112)⟩,⟨Z1640,Z5853,Z1640,Z1640⟩,⟨(R Z2644 u116 116),Z7186,(R Z2644 u116 116),(R Z2644 u116 116)⟩,Z3325⟩⟩,⟨⟨⟨(R (R u68 Z192 68) u72 72),Z3649,(R (R u68 Z192 68) u72 72),(R (R u68 Z192 68) u72 72)⟩,⟨Z1194,Z4618,Z1194,Z1194⟩,⟨(R u37 Z1961 37),(R Z6534 u98 98),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2861,(R Z7767 u98 98),Z2861,Z2861⟩⟩,⟨⟨(R u91 Z555 91),Z3864,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1385 91),Z5136,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u112 (R u108 Z2256 108) 112),(R (R Z6941 u6 6) u70 70),(R u112 (R u108 Z2256 108) 112),(R u112 (R u108 Z2256 108) 112)⟩,(R u121 Z2976 121)⟩,⟨⟨(R Z722 u70 70),Z4186,(R Z722 u70 70),(R Z722 u70 70)⟩,⟨(R u86 Z1537 86),Z5574,(R u86 Z1537 86),(R u86 Z1537 86)⟩,⟨(R u112 (R u108 Z2468 108) 112),(R (R Z7028 u6 6) u70 70),(R u112 (R u108 Z2468 108) 112),(R u112 (R u108 Z2468 108) 112)⟩,Z3233⟩,⟨⟨Z913,Z4452,Z913,Z913⟩,⟨(R u37 (R u1 Z1678 1) 37),(R (R Z6036 u6 6) u70 70),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u52 Z2661 52),Z7267,(R u52 Z2661 52),(R u52 Z2661 52)⟩,Z3425⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3496,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z980 91),Z4504,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1818,(R (R Z6069 u6 6) u70 70),Z1818,Z1818⟩,⟨(R u101 Z2734 101),Z7431,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u8 Z373 8),Z3722,(R u8 Z373 8),(R u8 Z373 8)⟩,⟨(R u86 Z1229 86),Z4690,(R u86 Z1229 86),(R u86 Z1229 86)⟩,⟨(R u8 Z2030 8),(R (R Z6890 u6 6) u70 70),(R u8 Z2030 8),(R u8 Z2030 8)⟩,Z2888⟩,⟨⟨(R u68 Z608 68),Z4056,(R u68 Z608 68),(R u68 Z608 68)⟩,⟨(R u91 Z1422 91),Z5254,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u37 Z2291 37),(R (R (R Z6965 u6 6) u70 70) u85 85),(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u108 Z3094 108)⟩,⟨⟨Z765,Z4236,Z765,Z765⟩,⟨(R u27 Z1571 27),Z5716,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2537,Z7074,Z2537,Z2537⟩,Z3275⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3570,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1063 u22 22),Z4546,(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨(R u101 Z1890 101),(R (R Z6099 u6 6) u70 70),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u86 Z2794 86),(R Z7525 u98 98),(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨Z472,Z3773,Z472,Z472⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4722,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2134,(R (R Z6908 u6 6) u70 70),Z2134,Z2134⟩,(R u121 Z2930 121)⟩,⟨⟨Z669,Z4112,Z669,Z669⟩,⟨Z1470,Z5338,Z1470,Z1470⟩,⟨(R Z2351 u48 48),(R (R Z6984 u6 6) u70 70),(R Z2351 u48 48),(R Z2351 u48 48)⟩,Z3155⟩,⟨⟨(R u8 Z788 8),Z4300,(R u8 Z788 8),(R u8 Z788 8)⟩,⟨Z1621,Z5779,Z1621,Z1621⟩,⟨(R (R Z2591 u98 98) u116 116),(R Z7129 u98 98),(R (R Z2591 u98 98) u116 116),(R (R Z2591 u98 98) u116 116)⟩,Z3301⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3619,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1158,Z4586,Z1158,Z1158⟩,⟨(R u37 Z1907 37),(R Z6420 u85 85),(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨Z2837,Z7665,Z2837,Z2837⟩⟩,⟨⟨Z512,Z3824,Z512,Z512⟩,⟨Z1358,Z5069,Z1358,Z1358⟩,⟨(R Z2195 u44 44),(R (R Z6927 u6 6) u70 70),(R Z2195 u44 44),(R Z2195 u44 44)⟩,(R u57 Z2947 57)⟩,⟨⟨Z698,Z4154,Z698,Z698⟩,⟨Z1516,Z5412,Z1516,Z1516⟩,⟨(R u112 Z2412 112),(R (R Z7006 u6 6) u70 70),(R u112 Z2412 112),(R u112 Z2412 112)⟩,Z3199⟩,⟨⟨(R u1 Z849 1),Z4410,(R u1 Z849 1),(R u1 Z849 1)⟩,⟨Z1649,Z5859,Z1649,Z1649⟩,⟨(R u52 Z2649 52),Z7212,(R u52 Z2649 52),(R u52 Z2649 52)⟩,Z3337⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3666,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R Z1198 u85 85),Z4632,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u37 Z1971 37),Z6570,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u52 Z2865 52),Z7789,(R u52 Z2865 52),(R u52 Z2865 52)⟩⟩,⟨⟨Z566,Z3874,Z566,Z566⟩,⟨(R u91 Z1390 91),Z5151,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u112 (R u108 Z2261 108) 112),(R (R (R Z6946 u6 6) u70 70) u85 85),(R u112 (R u108 Z2261 108) 112),(R u112 (R u108 Z2261 108) 112)⟩,(R u121 Z2980 121)⟩,⟨⟨Z728,Z4200,Z728,Z728⟩,⟨(R u86 Z1541 86),Z5582,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u112 (R u108 Z2472 108) 112),(R (R Z7035 u6 6) u70 70),(R u112 (R u108 Z2472 108) 112),(R u112 (R u108 Z2472 108) 112)⟩,Z3246⟩,⟨⟨(R u86 Z920 86),Z4460,(R u86 Z920 86),(R u86 Z920 86)⟩,⟨Z1726,(R (R Z6042 u6 6) u70 70),Z1726,Z1726⟩,⟨(R u52 Z2665 52),Z7299,(R u52 Z2665 52),(R u52 Z2665 52)⟩,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3446,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u86 Z927 86),Z4470,(R u86 Z927 86),(R u86 Z927 86)⟩,⟨Z1737,(R (R (R Z6050 u6 6) u70 70) u85 85),Z1737,Z1737⟩,⟨(R u52 Z2672 52),Z7341,(R u52 Z2672 52),(R u52 Z2672 52)⟩⟩,⟨⟨(R u8 Z308 8),Z3691,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u8 Z1207 8),Z4642,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u101 Z1987 101),Z6624,(R u101 Z1987 101),(R u101 Z1987 101)⟩,(R u52 Z2870 52)⟩,⟨⟨(R (R Z590 u4 4) u44 44),Z3881,(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,⟨(R u27 Z1395 27),Z5179,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u112 (R u108 Z2267 108) 112),(R (R Z6951 u6 6) u70 70),(R u112 (R u108 Z2267 108) 112),(R u112 (R u108 Z2267 108) 112)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z747,Z4210,Z747,Z747⟩,⟨(R u86 Z1546 86),Z5604,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u112 Z2477 112),Z7047,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3259⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3521,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u52 Z1004 52),Z4516,(R u52 Z1004 52),(R u52 Z1004 52)⟩,⟨(R u68 Z1851 68),(R (R Z6080 u6 6) u70 70),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2774,(R Z7445 u98 98),Z2774,Z2774⟩⟩,⟨⟨(R u1 Z424 1),Z3746,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u86 Z1238 86),Z4704,(R u86 Z1238 86),(R u86 Z1238 86)⟩,⟨(R u57 Z2067 57),(R (R Z6896 u6 6) u70 70),(R u57 Z2067 57),(R u57 Z2067 57)⟩,Z2899⟩,⟨⟨Z639,Z4078,Z639,Z639⟩,⟨(R u91 Z1427 91),Z5303,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u101 Z2313 101),(R (R Z6971 u6 6) u70 70),(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u57 Z3112 57)⟩,⟨⟨Z773,Z4246,Z773,Z773⟩,⟨(R u91 Z1586 91),Z5748,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u52 Z2554 52),Z7092,(R u52 Z2554 52),(R u52 Z2554 52)⟩,(R Z3288 u48 48)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3579,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u86 Z1134 86),Z4560,(R u86 Z1134 86),(R u86 Z1134 86)⟩,⟨(R u101 Z1895 101),Z6162,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2800,(R Z7597 u85 85),Z2800,Z2800⟩⟩,⟨⟨Z491,Z3810,Z491,Z491⟩,⟨Z1329,Z4732,Z1329,Z1329⟩,⟨(R u108 Z2144 108),(R (R Z6915 u6 6) u70 70),(R u108 Z2144 108),(R u108 Z2144 108)⟩,(R u121 Z2935 121)⟩,⟨⟨Z675,Z4122,Z675,Z675⟩,⟨(R Z1498 u85 85),Z5369,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u112 Z2368 112),(R (R Z6991 u6 6) u70 70),(R u112 Z2368 112),(R u112 Z2368 112)⟩,Z3172⟩,⟨⟨Z806,Z4374,Z806,Z806⟩,⟨Z1629,Z5785,Z1629,Z1629⟩,⟨(R u52 Z2600 52),Z7170,(R u52 Z2600 52),(R u52 Z2600 52)⟩,Z3308⟩⟩,⟨⟨⟨(R u68 Z181 68),Z3637,(R u68 Z181 68),(R u68 Z181 68)⟩,⟨Z1173,Z4600,Z1173,Z1173⟩,⟨(R u101 Z1933 101),Z6458,(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨Z2854,(R Z7695 u98 98),Z2854,Z2854⟩⟩,⟨⟨(R u27 Z531 27),Z3837,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1378 91),Z5085,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2205 108),(R (R (R Z6933 u6 6) u70 70) u85 85),(R u108 Z2205 108),(R u108 Z2205 108)⟩,(R u57 Z2953 57)⟩,⟨⟨Z707,Z4168,Z707,Z707⟩,⟨(R u86 Z1528 86),Z5538,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨Z2434,(R (R Z7013 u6 6) u70 70),Z2434,Z2434⟩,Z3206⟩,⟨⟨Z898,Z4422,Z898,Z898⟩,⟨Z1656,Z5871,Z1656,Z1656⟩,⟨(R u52 Z2654 52),Z7239,(R u52 Z2654 52),(R u52 Z2654 52)⟩,Z3386⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3456,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u27 Z941 27),Z4484,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1787,(R (R Z6058 u6 6) u70 70),Z1787,Z1787⟩,⟨(R u37 Z2712 37),Z7372,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R Z348 u72 72),Z3707,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u8 Z1211 8),Z4676,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u101 Z1997 101),Z6706,(R u101 Z1997 101),(R u101 Z1997 101)⟩,Z2874⟩,⟨⟨(R u108 (R u68 Z600 68) 108),Z3885,(R u108 (R u68 Z600 68) 108),(R u108 (R u68 Z600 68) 108)⟩,⟨(R u27 Z1399 27),Z5183,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2276,(R (R Z6957 u6 6) u70 70),Z2276,Z2276⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z753,Z4218,Z753,Z753⟩,⟨(R u27 Z1558 27),Z5648,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u112 Z2481 112),Z7062,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3264⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3540,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1021 68),Z4530,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨(R u37 Z1875 37),(R (R Z6090 u6 6) u70 70),(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨(R Z2778 u22 22),Z7463,(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R u65 Z441 65),Z3752,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1252 u72 72),Z4714,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u121 Z2093 121),(R (R Z6901 u6 6) u70 70),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R Z2907 u116 116)⟩,⟨⟨Z647,Z4092,Z647,Z647⟩,⟨Z1446,Z5328,Z1446,Z1446⟩,⟨(R u101 Z2322 101),(R (R Z6976 u6 6) u70 70),(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u121 Z3137 121)⟩,⟨⟨Z777,Z4266,Z777,Z777⟩,⟨(R u91 Z1596 91),Z5752,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2561,(R Z7108 u98 98),Z2561,Z2561⟩,(R u112 Z3293 112)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3595,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u86 (R (R Z1144 u70 70) u85 85) 86),Z4572,(R u86 (R (R Z1144 u70 70) u85 85) 86),(R u86 (R (R Z1144 u70 70) u85 85) 86)⟩,⟨(R u101 Z1899 101),(R Z6254 u98 98),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2815,(R Z7649 u98 98),Z2815,Z2815⟩⟩,⟨⟨Z501,Z3816,Z501,Z501⟩,⟨Z1347,Z5020,Z1347,Z1347⟩,⟨(R u108 Z2159 108),(R (R (R Z6919 u6 6) u70 70) u85 85),(R u108 Z2159 108),(R u108 Z2159 108)⟩,(R u121 Z2939 121)⟩,⟨⟨Z683,Z4136,Z683,Z683⟩,⟨Z1503,Z5379,Z1503,Z1503⟩,⟨Z2394,(R (R (R Z6996 u6 6) u70 70) u98 98),Z2394,Z2394⟩,Z3180⟩,⟨⟨Z815,Z4384,Z815,Z815⟩,⟨Z1634,Z5824,Z1634,Z1634⟩,⟨Z2639,(R Z7178 u98 98),Z2639,Z2639⟩,Z3317⟩⟩,⟨⟨⟨(R (R u68 Z189 68) u72 72),Z3644,(R (R u68 Z189 68) u72 72),(R (R u68 Z189 68) u72 72)⟩,⟨Z1183,Z4610,Z1183,Z1183⟩,⟨Z1958,Z6474,Z1958,Z1958⟩,⟨Z2858,(R Z7746 u98 98),Z2858,Z2858⟩⟩,⟨⟨(R u91 Z546 91),Z3860,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1382 91),Z5123,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2253 108),(R (R Z6937 u6 6) u70 70),(R u108 Z2253 108),(R u108 Z2253 108)⟩,(R u121 Z2973 121)⟩,⟨⟨(R Z718 u70 70),Z4178,(R Z718 u70 70),(R Z718 u70 70)⟩,⟨(R u86 Z1534 86),Z5550,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u112 Z2465 112),(R (R Z7024 u6 6) u70 70),(R u112 Z2465 112),(R u112 Z2465 112)⟩,Z3211⟩,⟨⟨(R Z909 u22 22),Z4436,(R Z909 u22 22),(R Z909 u22 22)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z6033 u6 6) u70 70),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u52 Z2658 52),(R Z7255 u98 98),(R u52 Z2658 52),(R u52 Z2658 52)⟩,Z3403⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3489,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u91 Z971 91),Z4498,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1814,(R (R Z6065 u6 6) u70 70),Z1814,Z1814⟩,⟨(R u37 Z2720 37),(R Z7424 u98 98),(R u37 Z2720 37),(R u37 Z2720 37)⟩⟩,⟨⟨(R u8 Z361 8),Z3716,(R u8 Z361 8),(R u8 Z361 8)⟩,⟨(R u8 Z1221 8),Z4684,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2009,(R (R Z6887 u6 6) u70 70),Z2009,Z2009⟩,(R u52 Z2878 52)⟩,⟨⟨(R u68 Z605 68),Z4050,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R u27 Z1403 27),Z5189,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u37 Z2285 37),(R (R (R (R Z6961 u6 6) u70 70) u85 85) u98 98),(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u52 Z3070 52)⟩,⟨⟨Z759,Z4230,Z759,Z759⟩,⟨(R u27 Z1565 27),Z5694,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2511,Z7070,Z2511,Z2511⟩,Z3269⟩⟩,⟨⟨⟨Z35,Z3566,Z35,Z35⟩,⟨(R u68 Z1032 68),Z4540,(R u68 Z1032 68),(R u68 Z1032 68)⟩,⟨(R u37 Z1885 37),(R (R Z6094 u6 6) u70 70),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2790,(R Z7502 u98 98),Z2790,Z2790⟩⟩,⟨⟨Z459,Z3756,Z459,Z459⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4718,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2112,(R (R Z6905 u6 6) u70 70),Z2112,Z2112⟩,(R Z2911 u116 116)⟩,⟨⟨Z665,Z4106,Z665,Z665⟩,⟨Z1461,Z5334,Z1461,Z1461⟩,⟨Z2346,(R (R Z6981 u6 6) u70 70),Z2346,Z2346⟩,(R u121 Z3144 121)⟩,⟨⟨(R u8 Z782 8),Z4290,(R u8 Z782 8),(R u8 Z782 8)⟩,⟨Z1606,Z5775,Z1606,Z1606⟩,⟨(R (R Z2588 u98 98) u116 116),Z7116,(R (R Z2588 u98 98) u116 116),(R (R Z2588 u98 98) u116 116)⟩,(R u112 Z3298 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3614,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1148,Z4580,Z1148,Z1148⟩,⟨(R u101 Z1904 101),Z6370,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2830,Z7654,Z2830,Z2830⟩⟩,⟨⟨Z509,Z3821,Z509,Z509⟩,⟨Z1355,Z5052,Z1355,Z1355⟩,⟨Z2188,(R (R Z6923 u6 6) u70 70),Z2188,Z2188⟩,(R u121 Z2944 121)⟩,⟨⟨(R Z692 u6 6),Z4148,(R Z692 u6 6),(R Z692 u6 6)⟩,⟨Z1510,Z5405,Z1510,Z1510⟩,⟨(R Z2406 u48 48),(R (R Z7001 u6 6) u70 70),(R Z2406 u48 48),(R Z2406 u48 48)⟩,Z3194⟩,⟨⟨(R Z824 u72 72),Z4402,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1644,Z5854,Z1644,Z1644⟩,⟨(R Z2645 u116 116),(R Z7192 u98 98),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3326⟩⟩,⟨⟨⟨(R (R u68 Z193 68) u72 72),Z3661,(R (R u68 Z193 68) u72 72),(R (R u68 Z193 68) u72 72)⟩,⟨(R Z1195 u85 85),Z4620,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u37 Z1962 37),(R Z6538 u98 98),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2862,Z7771,Z2862,Z2862⟩⟩,⟨⟨(R u91 Z557 91),Z3866,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1387 91),Z5142,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2257 108),(R (R Z6943 u6 6) u70 70),(R u108 Z2257 108),(R u108 Z2257 108)⟩,(R u121 Z2977 121)⟩,⟨⟨(R Z723 u70 70),Z4188,(R Z723 u70 70),(R Z723 u70 70)⟩,⟨Z1538,Z5577,Z1538,Z1538⟩,⟨(R u112 Z2469 112),(R (R Z7029 u6 6) u70 70),(R u112 Z2469 112),(R u112 Z2469 112)⟩,Z3234⟩,⟨⟨(R u86 Z914 86),Z4454,(R u86 Z914 86),(R u86 Z914 86)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z6038 u6 6) u70 70),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u52 Z2662 52),Z7285,(R u52 Z2662 52),(R u52 Z2662 52)⟩,Z3432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3508,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z985,Z4506,Z985,Z985⟩,⟨Z1819,(R (R Z6070 u6 6) u70 70),Z1819,Z1819⟩,⟨(R u101 Z2738 101),Z7432,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u8 (R (R Z374 u4 4) u6 6) 8),Z3724,(R u8 (R (R Z374 u4 4) u6 6) 8),(R u8 (R (R Z374 u4 4) u6 6) 8)⟩,⟨(R u86 Z1231 86),Z4692,(R u86 Z1231 86),(R u86 Z1231 86)⟩,⟨(R Z2032 u48 48),(R (R (R Z6891 u6 6) u70 70) u98 98),(R Z2032 u48 48),(R Z2032 u48 48)⟩,Z2889⟩,⟨⟨(R u108 (R u68 Z609 68) 108),Z4068,(R u108 (R u68 Z609 68) 108),(R u108 (R u68 Z609 68) 108)⟩,⟨(R u91 Z1423 91),Z5256,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u101 Z2304 101),(R (R (R Z6966 u6 6) u70 70) u85 85),(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R Z3100 u116 116)⟩,⟨⟨Z768,Z4238,Z768,Z768⟩,⟨(R u27 Z1572 27),Z5738,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2541,Z7076,Z2541,Z2541⟩,Z3277⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3572,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z1065 u22 22),Z4548,(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨(R u101 Z1891 101),(R (R Z6100 u6 6) u70 70),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u86 Z2795 86),(R (R Z7568 u85 85) u98 98),(R u86 Z2795 86),(R u86 Z2795 86)⟩⟩,⟨⟨Z475,Z3783,Z475,Z475⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4724,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2135,(R (R Z6909 u6 6) u70 70),Z2135,Z2135⟩,(R u121 Z2931 121)⟩,⟨⟨Z670,Z4114,Z670,Z670⟩,⟨Z1483,Z5339,Z1483,Z1483⟩,⟨(R Z2353 u48 48),(R (R Z6986 u6 6) u70 70),(R Z2353 u48 48),(R Z2353 u48 48)⟩,Z3158⟩,⟨⟨Z789,Z4304,Z789,Z789⟩,⟨Z1622,Z5780,Z1622,Z1622⟩,⟨(R Z2592 u98 98),(R Z7134 u98 98),(R Z2592 u98 98),(R Z2592 u98 98)⟩,(R u112 Z3302 112)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3620,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1162,Z4587,Z1162,Z1162⟩,⟨(R u37 Z1908 37),(R Z6438 u85 85),(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨Z2839,Z7676,Z2839,Z2839⟩⟩,⟨⟨(R u27 Z518 27),Z3825,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1363 27),Z5078,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 Z2197 108),(R (R Z6929 u6 6) u70 70),(R u108 Z2197 108),(R u108 Z2197 108)⟩,(R u57 Z2949 57)⟩,⟨⟨Z700,Z4156,Z700,Z700⟩,⟨Z1519,Z5414,Z1519,Z1519⟩,⟨(R u112 Z2414 112),(R (R Z7007 u6 6) u70 70),(R u112 Z2414 112),(R u112 Z2414 112)⟩,Z3201⟩,⟨⟨(R u65 Z859 65),Z4412,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1652,Z5863,Z1652,Z1652⟩,⟨(R u52 Z2650 52),(R Z7221 u85 85),(R u52 Z2650 52),(R u52 Z2650 52)⟩,Z3339⟩⟩,⟨⟨⟨(R u37 (R u1 Z213 1) 37),Z3668,(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,⟨Z1199,Z4634,Z1199,Z1199⟩,⟨(R u37 Z1972 37),Z6590,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u52 Z2866 52),Z7806,(R u52 Z2866 52),(R u52 Z2866 52)⟩⟩,⟨⟨(R Z586 u4 4),Z3875,(R Z586 u4 4),(R Z586 u4 4)⟩,⟨(R u91 Z1391 91),Z5154,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u112 (R u108 Z2262 108) 112),(R (R Z6947 u6 6) u70 70),(R u112 (R u108 Z2262 108) 112),(R u112 (R u108 Z2262 108) 112)⟩,(R u121 Z2981 121)⟩,⟨⟨Z732,Z4202,Z732,Z732⟩,⟨Z1542,Z5583,Z1542,Z1542⟩,⟨(R u112 (R u108 Z2473 108) 112),(R (R Z7036 u6 6) u70 70),(R u112 (R u108 Z2473 108) 112),(R u112 (R u108 Z2473 108) 112)⟩,Z3247⟩,⟨⟨(R u86 Z921 86),Z4462,(R u86 Z921 86),(R u86 Z921 86)⟩,⟨Z1733,(R (R Z6043 u6 6) u70 70),Z1733,Z1733⟩,⟨(R u52 Z2666 52),(R Z7330 u85 85),(R u52 Z2666 52),(R u52 Z2666 52)⟩,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3447,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z929,Z4472,Z929,Z929⟩,⟨Z1765,(R (R (R Z6052 u6 6) u70 70) u85 85),Z1765,Z1765⟩,⟨(R u52 Z2673 52),(R Z7343 u98 98),(R u52 Z2673 52),(R u52 Z2673 52)⟩⟩,⟨⟨Z326,Z3692,Z326,Z326⟩,⟨Z1208,Z4644,Z1208,Z1208⟩,⟨(R u101 Z1988 101),Z6626,(R u101 Z1988 101),(R u101 Z1988 101)⟩,(R u52 Z2871 52)⟩,⟨⟨(R (R Z591 u4 4) u44 44),Z3882,(R (R Z591 u4 4) u44 44),(R (R Z591 u4 4) u44 44)⟩,⟨(R u27 Z1396 27),Z5180,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u112 (R u108 Z2268 108) 112),(R (R Z6953 u6 6) u70 70),(R u112 (R u108 Z2268 108) 112),(R u112 (R u108 Z2268 108) 112)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z749,Z4212,Z749,Z749⟩,⟨Z1549,Z5611,Z1549,Z1549⟩,⟨(R u112 (R u108 Z2478 108) 112),Z7053,(R u112 (R u108 Z2478 108) 112),(R u112 (R u108 Z2478 108) 112)⟩,Z3260⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3524,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1010 u4 4),Z4518,(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨(R u108 (R u68 Z1853 68) 108),(R (R Z6082 u6 6) u70 70),(R u108 (R u68 Z1853 68) 108),(R u108 (R u68 Z1853 68) 108)⟩,⟨(R Z2775 u22 22),(R Z7450 u98 98),(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨Z429,Z3747,Z429,Z429⟩,⟨(R u86 Z1240 86),Z4708,(R u86 Z1240 86),(R u86 Z1240 86)⟩,⟨(R u57 Z2070 57),(R (R Z6898 u6 6) u70 70),(R u57 Z2070 57),(R u57 Z2070 57)⟩,Z2901⟩,⟨⟨Z640,Z4080,Z640,Z640⟩,⟨(R u91 Z1428 91),Z5308,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u101 Z2316 101),(R (R (R Z6972 u6 6) u70 70) u98 98),(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u57 Z3118 57)⟩,⟨⟨Z774,Z4248,Z774,Z774⟩,⟨(R u91 Z1590 91),Z5749,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u52 Z2555 52),(R Z7095 u85 85),(R u52 Z2555 52),(R u52 Z2555 52)⟩,(R Z3290 u48 48)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3589,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u86 Z1136 86),Z4566,(R u86 Z1136 86),(R u86 Z1136 86)⟩,⟨(R u101 Z1896 101),Z6186,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2806,(R Z7633 u98 98),Z2806,Z2806⟩⟩,⟨⟨Z495,Z3811,Z495,Z495⟩,⟨Z1330,Z4917,Z1330,Z1330⟩,⟨(R u108 Z2147 108),(R (R Z6916 u6 6) u70 70),(R u108 Z2147 108),(R u108 Z2147 108)⟩,(R u121 Z2936 121)⟩,⟨⟨Z677,Z4124,Z677,Z677⟩,⟨(R Z1499 u85 85),Z5376,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u112 Z2371 112),(R (R (R Z6992 u6 6) u70 70) u98 98),(R u112 Z2371 112),(R u112 Z2371 112)⟩,Z3173⟩,⟨⟨(R u112 Z807 112),Z4376,(R u112 Z807 112),(R u112 Z807 112)⟩,⟨Z1630,Z5788,Z1630,Z1630⟩,⟨(R u52 Z2604 52),Z7173,(R u52 Z2604 52),(R u52 Z2604 52)⟩,(R u112 Z3309 112)⟩⟩,⟨⟨⟨(R u68 Z183 68),Z3639,(R u68 Z183 68),(R u68 Z183 68)⟩,⟨Z1180,Z4604,Z1180,Z1180⟩,⟨(R u101 Z1934 101),Z6462,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨Z2855,(R Z7696 u98 98),Z2855,Z2855⟩⟩,⟨⟨Z534,Z3841,Z534,Z534⟩,⟨(R u91 Z1379 91),Z5109,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2222,(R (R Z6934 u6 6) u70 70),Z2222,Z2222⟩,(R u57 Z2954 57)⟩,⟨⟨Z709,Z4172,Z709,Z709⟩,⟨Z1530,Z5545,Z1530,Z1530⟩,⟨(R u112 (R u108 Z2462 108) 112),(R (R Z7014 u6 6) u70 70),(R u112 (R u108 Z2462 108) 112),(R u112 (R u108 Z2462 108) 112)⟩,Z3207⟩,⟨⟨(R Z904 u22 22),Z4424,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1657,Z5872,Z1657,Z1657⟩,⟨(R u52 Z2655 52),Z7240,(R u52 Z2655 52),(R u52 Z2655 52)⟩,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3463,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u27 Z945 27),Z4490,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1788,(R (R Z6060 u6 6) u70 70),Z1788,Z1788⟩,⟨(R u37 Z2714 37),(R Z7411 u85 85),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R Z349 u72 72),Z3708,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R u8 Z1218 8),Z4678,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u101 Z1998 101),(R (R Z6884 u6 6) u70 70),(R u101 Z1998 101),(R u101 Z1998 101)⟩,Z2875⟩,⟨⟨(R u68 Z602 68),Z3886,(R u68 Z602 68),(R u68 Z602 68)⟩,⟨(R u27 Z1400 27),Z5184,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u37 Z2278 37),(R (R Z6958 u6 6) u70 70),(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z754,Z4220,Z754,Z754⟩,⟨(R u27 Z1559 27),Z5659,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u112 Z2485 112),Z7066,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3265⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3545,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1026,Z4532,Z1026,Z1026⟩,⟨(R u37 Z1876 37),(R (R Z6091 u6 6) u70 70),(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨(R Z2779 u22 22),Z7465,(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨(R u65 Z443 65),Z3753,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4715,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u121 Z2100 121),(R (R Z6902 u6 6) u70 70),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R Z2908 u116 116)⟩,⟨⟨Z654,Z4098,Z654,Z654⟩,⟨Z1447,Z5329,Z1447,Z1447⟩,⟨Z2325,(R (R Z6977 u6 6) u70 70),Z2325,Z2325⟩,(R u121 Z3138 121)⟩,⟨⟨Z778,Z4272,Z778,Z778⟩,⟨(R u91 Z1597 91),Z5760,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2566,Z7109,Z2566,Z2566⟩,Z3294⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3598,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u86 (R (R Z1145 u70 70) u85 85) 86),Z4574,(R u86 (R (R Z1145 u70 70) u85 85) 86),(R u86 (R (R Z1145 u70 70) u85 85) 86)⟩,⟨(R u101 Z1901 101),(R Z6298 u85 85),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2824,(R Z7650 u98 98),Z2824,Z2824⟩⟩,⟨⟨Z506,Z3817,Z506,Z506⟩,⟨Z1350,Z5042,Z1350,Z1350⟩,⟨(R Z2168 u98 98),(R (R Z6920 u6 6) u70 70),(R Z2168 u98 98),(R Z2168 u98 98)⟩,(R u121 Z2940 121)⟩,⟨⟨Z684,Z4140,Z684,Z684⟩,⟨Z1504,Z5381,Z1504,Z1504⟩,⟨Z2401,(R (R (R Z6998 u6 6) u70 70) u98 98),Z2401,Z2401⟩,Z3181⟩,⟨⟨(R u112 Z816 112),Z4388,(R u112 Z816 112),(R u112 Z816 112)⟩,⟨Z1635,Z5828,Z1635,Z1635⟩,⟨(R Z2641 u116 116),Z7180,(R Z2641 u116 116),(R Z2641 u116 116)⟩,Z3321⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u72 72),Z3645,(R (R u68 Z190 68) u72 72),(R (R u68 Z190 68) u72 72)⟩,⟨Z1184,Z4612,Z1184,Z1184⟩,⟨(R u37 Z1959 37),Z6482,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2859,(R Z7756 u98 98),Z2859,Z2859⟩⟩,⟨⟨(R u91 Z550 91),Z3861,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1383 91),Z5125,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u112 (R u108 Z2254 108) 112),(R (R Z6938 u6 6) u70 70),(R u112 (R u108 Z2254 108) 112),(R u112 (R u108 Z2254 108) 112)⟩,(R u121 Z2974 121)⟩,⟨⟨(R Z719 u70 70),Z4180,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R u86 Z1535 86),Z5572,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u112 (R u108 Z2466 108) 112),(R (R Z7025 u6 6) u70 70),(R u112 (R u108 Z2466 108) 112),(R u112 (R u108 Z2466 108) 112)⟩,Z3219⟩,⟨⟨(R u86 Z910 86),Z4446,(R u86 Z910 86),(R u86 Z910 86)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z6034 u6 6) u70 70),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u52 Z2659 52),Z7263,(R u52 Z2659 52),(R u52 Z2659 52)⟩,Z3410⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3491,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u91 Z973 91),Z4500,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1815,(R (R Z6066 u6 6) u70 70),Z1815,Z1815⟩,⟨(R u101 Z2729 101),Z7425,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u8 Z362 8),Z3718,(R u8 Z362 8),(R u8 Z362 8)⟩,⟨(R Z1223 u22 22),Z4686,(R Z1223 u22 22),(R Z1223 u22 22)⟩,⟨Z2011,(R (R (R Z6888 u6 6) u70 70) u85 85),Z2011,Z2011⟩,Z2879⟩,⟨⟨(R u108 (R u68 Z606 68) 108),Z4052,(R u108 (R u68 Z606 68) 108),(R u108 (R u68 Z606 68) 108)⟩,⟨(R u27 Z1404 27),Z5190,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u37 Z2287 37),(R (R (R Z6962 u6 6) u70 70) u85 85),(R u37 Z2287 37),(R u37 Z2287 37)⟩,(R Z3075 u44 44)⟩,⟨⟨Z761,Z4232,Z761,Z761⟩,⟨(R u27 Z1566 27),Z5703,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u121 Z2516 121),Z7071,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3271⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3568,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1037 u116 116),Z4542,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u37 Z1888 37),(R (R Z6096 u6 6) u70 70),(R u37 Z1888 37),(R u37 Z1888 37)⟩,⟨Z2791,(R Z7512 u98 98),Z2791,Z2791⟩⟩,⟨⟨Z465,Z3757,Z465,Z465⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4719,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2117,(R (R Z6906 u6 6) u70 70),Z2117,Z2117⟩,(R u57 Z2918 57)⟩,⟨⟨Z666,Z4108,Z666,Z666⟩,⟨Z1467,Z5335,Z1467,Z1467⟩,⟨Z2348,(R (R (R Z6982 u6 6) u70 70) u98 98),Z2348,Z2348⟩,(R u121 Z3149 121)⟩,⟨⟨Z783,Z4292,Z783,Z783⟩,⟨Z1619,Z5776,Z1619,Z1619⟩,⟨(R Z2589 u116 116),(R Z7118 u98 98),(R Z2589 u116 116),(R Z2589 u116 116)⟩,Z3299⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3615,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1151,Z4584,Z1151,Z1151⟩,⟨Z1905,(R Z6402 u85 85),Z1905,Z1905⟩,⟨Z2831,Z7659,Z2831,Z2831⟩⟩,⟨⟨Z510,Z3822,Z510,Z510⟩,⟨Z1356,Z5053,Z1356,Z1356⟩,⟨(R Z2193 u44 44),(R (R Z6924 u6 6) u70 70),(R Z2193 u44 44),(R Z2193 u44 44)⟩,(R u121 Z2945 121)⟩,⟨⟨Z694,Z4150,Z694,Z694⟩,⟨Z1512,Z5408,Z1512,Z1512⟩,⟨(R Z2407 u48 48),(R (R Z7003 u6 6) u70 70),(R Z2407 u48 48),(R Z2407 u48 48)⟩,Z3195⟩,⟨⟨Z830,Z4404,Z830,Z830⟩,⟨Z1646,Z5857,Z1646,Z1646⟩,⟨Z2646,Z7197,Z2646,Z2646⟩,Z3327⟩⟩,⟨⟨⟨Z194,Z3663,Z194,Z194⟩,⟨(R Z1196 u85 85),Z4626,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u37 Z1969 37),(R Z6558 u98 98),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2863,Z7774,Z2863,Z2863⟩⟩,⟨⟨Z560,Z3868,Z560,Z560⟩,⟨(R u91 Z1388 91),Z5144,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2259 108),(R (R Z6944 u6 6) u70 70),(R u108 Z2259 108),(R u108 Z2259 108)⟩,(R u121 Z2978 121)⟩,⟨⟨Z724,Z4190,Z724,Z724⟩,⟨Z1539,Z5578,Z1539,Z1539⟩,⟨(R u112 Z2470 112),(R (R Z7030 u6 6) u70 70),(R u112 Z2470 112),(R u112 Z2470 112)⟩,Z3239⟩,⟨⟨(R u86 Z916 86),Z4456,(R u86 Z916 86),(R u86 Z916 86)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6040 u6 6) u70 70),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u52 Z2663 52),(R Z7297 u98 98),(R u52 Z2663 52),(R u52 Z2663 52)⟩,Z3433⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3512,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z989,Z4508,Z989,Z989⟩,⟨(R u52 Z1821 52),(R (R Z6071 u6 6) u70 70),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u101 Z2740 101),Z7433,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z406,Z3742,Z406,Z406⟩,⟨Z1232,Z4696,Z1232,Z1232⟩,⟨(R u112 Z2051 112),(R (R Z6892 u6 6) u70 70),(R u112 Z2051 112),(R u112 Z2051 112)⟩,Z2893⟩,⟨⟨(R u108 (R u68 Z611 68) 108),Z4070,(R u108 (R u68 Z611 68) 108),(R u108 (R u68 Z611 68) 108)⟩,⟨(R u91 Z1424 91),Z5262,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u101 Z2307 101),(R (R (R Z6968 u6 6) u70 70) u85 85),(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3105⟩,⟨⟨Z770,Z4240,Z770,Z770⟩,⟨(R u91 Z1580 91),Z5739,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u52 Z2544 52),Z7079,(R u52 Z2544 52),(R u52 Z2544 52)⟩,Z3279⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3574,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z1066 u22 22),Z4550,(R Z1066 u22 22),(R Z1066 u22 22)⟩,⟨(R u101 Z1892 101),(R Z6118 u85 85),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u86 Z2797 86),(R Z7570 u85 85),(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨Z478,Z3794,Z478,Z478⟩,⟨Z1307,Z4726,Z1307,Z1307⟩,⟨(R Z2138 u44 44),(R (R Z6911 u6 6) u70 70),(R Z2138 u44 44),(R Z2138 u44 44)⟩,(R u121 Z2932 121)⟩,⟨⟨Z671,Z4116,Z671,Z671⟩,⟨(R Z1494 u85 85),Z5341,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2354,(R (R Z6987 u6 6) u70 70),Z2354,Z2354⟩,Z3160⟩,⟨⟨(R u8 Z791 8),Z4308,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨Z1626,Z5782,Z1626,Z1626⟩,⟨(R (R Z2593 u98 98) u116 116),(R Z7135 u98 98),(R (R Z2593 u98 98) u116 116),(R (R Z2593 u98 98) u116 116)⟩,(R u112 Z3304 112)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3632,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1163,Z4588,Z1163,Z1163⟩,⟨(R u37 Z1910 37),(R Z6442 u85 85),(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨Z2841,Z7685,Z2841,Z2841⟩⟩,⟨⟨(R u27 Z522 27),Z3830,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1365 27),Z5082,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2198 108),(R (R Z6930 u6 6) u70 70),(R u108 Z2198 108),(R u108 Z2198 108)⟩,(R u57 Z2950 57)⟩,⟨⟨Z701,Z4158,Z701,Z701⟩,⟨(R Z1524 u22 22),Z5529,(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨(R u112 Z2415 112),(R (R Z7008 u6 6) u70 70),(R u112 Z2415 112),(R u112 Z2415 112)⟩,Z3203⟩,⟨⟨(R u65 Z866 65),Z4414,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1653,Z5865,Z1653,Z1653⟩,⟨(R u52 Z2651 52),Z7230,(R u52 Z2651 52),(R u52 Z2651 52)⟩,Z3341⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3670,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R Z1200 u85 85),Z4636,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u37 Z1973 37),Z6618,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2867,Z7810,Z2867,Z2867⟩⟩,⟨⟨(R (R Z587 u4 4) u44 44),Z3876,(R (R Z587 u4 4) u44 44),(R (R Z587 u4 4) u44 44)⟩,⟨(R u91 Z1392 91),Z5156,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u108 Z2263 108),(R (R Z6948 u6 6) u70 70),(R u108 Z2263 108),(R u108 Z2263 108)⟩,(R u121 Z2982 121)⟩,⟨⟨Z733,Z4204,Z733,Z733⟩,⟨(R u86 Z1543 86),Z5584,(R u86 Z1543 86),(R u86 Z1543 86)⟩,⟨(R u112 (R u108 Z2474 108) 112),Z7037,(R u112 (R u108 Z2474 108) 112),(R u112 (R u108 Z2474 108) 112)⟩,Z3251⟩,⟨⟨(R u86 Z922 86),Z4464,(R u86 Z922 86),(R u86 Z922 86)⟩,⟨Z1734,(R (R Z6044 u6 6) u70 70),Z1734,Z1734⟩,⟨(R u52 Z2667 52),Z7335,(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3449,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z933,Z4476,Z933,Z933⟩,⟨Z1773,(R (R Z6054 u6 6) u70 70),Z1773,Z1773⟩,⟨(R u37 Z2703 37),(R Z7356 u98 98),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z346,Z3694,Z346,Z346⟩,⟨(R u8 Z1209 8),Z4648,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u101 Z1995 101),Z6702,(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u52 Z2872 52)⟩,⟨⟨(R u68 Z593 68),Z3883,(R u68 Z593 68),(R u68 Z593 68)⟩,⟨(R u27 Z1397 27),Z5181,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2269 108),(R (R Z6954 u6 6) u70 70),(R u108 Z2269 108),(R u108 Z2269 108)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z751,Z4214,Z751,Z751⟩,⟨Z1553,Z5613,Z1553,Z1553⟩,⟨(R u112 (R u108 Z2479 108) 112),Z7056,(R u112 (R u108 Z2479 108) 112),(R u112 (R u108 Z2479 108) 112)⟩,Z3262⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3525,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1016,Z4520,Z1016,Z1016⟩,⟨(R u108 (R u68 Z1862 68) 108),(R (R Z6084 u6 6) u70 70),(R u108 (R u68 Z1862 68) 108),(R u108 (R u68 Z1862 68) 108)⟩,⟨(R Z2776 u22 22),(R Z7451 u98 98),(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R u65 Z434 65),Z3749,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u86 Z1242 86),Z4710,(R u86 Z1242 86),(R u86 Z1242 86)⟩,⟨(R u57 Z2080 57),(R (R Z6899 u6 6) u70 70),(R u57 Z2080 57),(R u57 Z2080 57)⟩,Z2905⟩,⟨⟨Z642,Z4084,Z642,Z642⟩,⟨(R u91 Z1429 91),Z5309,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u101 Z2317 101),(R (R Z6973 u6 6) u70 70),(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u121 Z3132 121)⟩,⟨⟨Z775,Z4250,Z775,Z775⟩,⟨(R u91 Z1591 91),Z5750,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u52 Z2557 52),(R (R Z7097 u85 85) u98 98),(R u52 Z2557 52),(R u52 Z2557 52)⟩,Z3291⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3591,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u86 Z1139 86),Z4568,(R u86 Z1139 86),(R u86 Z1139 86)⟩,⟨(R u101 Z1897 101),(R Z6194 u98 98),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2811,(R Z7643 u98 98),Z2811,Z2811⟩⟩,⟨⟨Z497,Z3813,Z497,Z497⟩,⟨Z1331,Z4931,Z1331,Z1331⟩,⟨(R u108 Z2155 108),(R (R Z6917 u6 6) u70 70),(R u108 Z2155 108),(R u108 Z2155 108)⟩,(R u121 Z2937 121)⟩,⟨⟨Z678,Z4128,Z678,Z678⟩,⟨Z1500,Z5377,Z1500,Z1500⟩,⟨Z2380,(R (R (R Z6993 u6 6) u70 70) u98 98),Z2380,Z2380⟩,Z3174⟩,⟨⟨(R u112 Z810 112),Z4380,(R u112 Z810 112),(R u112 Z810 112)⟩,⟨Z1631,Z5803,Z1631,Z1631⟩,⟨Z2632,Z7176,Z2632,Z2632⟩,(R u112 Z3310 112)⟩⟩,⟨⟨⟨(R u68 Z187 68),Z3641,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨Z1181,Z4606,Z1181,Z1181⟩,⟨(R u101 Z1939 101),Z6464,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2856,(R Z7733 u98 98),Z2856,Z2856⟩⟩,⟨⟨(R u91 Z541 91),Z3854,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1380 91),Z5115,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u112 (R u108 Z2250 108) 112),(R (R Z6935 u6 6) u70 70),(R u112 (R u108 Z2250 108) 112),(R u112 (R u108 Z2250 108) 112)⟩,(R u57 Z2955 57)⟩,⟨⟨Z710,Z4174,Z710,Z710⟩,⟨(R u86 Z1531 86),Z5546,(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R u112 Z2463 112),(R (R Z7015 u6 6) u70 70),(R u112 Z2463 112),(R u112 Z2463 112)⟩,Z3208⟩,⟨⟨(R Z906 u22 22),Z4428,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1658,(R (R Z6030 u6 6) u70 70),Z1658,Z1658⟩,⟨(R u52 Z2656 52),(R Z7251 u98 98),(R u52 Z2656 52),(R u52 Z2656 52)⟩,Z3390⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3465,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u27 Z954 27),Z4492,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1812,(R (R (R Z6062 u6 6) u70 70) u98 98),Z1812,Z1812⟩,⟨(R u37 Z2716 37),(R Z7415 u85 85),(R u37 Z2716 37),(R u37 Z2716 37)⟩⟩,⟨⟨(R Z350 u72 72),Z3713,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨Z1219,Z4680,Z1219,Z1219⟩,⟨(R u101 Z1999 101),(R (R Z6885 u6 6) u70 70),(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u52 Z2876 52)⟩,⟨⟨Z603,Z3891,Z603,Z603⟩,⟨(R u27 Z1401 27),Z5187,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u37 Z2281 37),(R (R (R Z6959 u6 6) u70 70) u85 85),(R u37 Z2281 37),(R u37 Z2281 37)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z755,Z4222,Z755,Z755⟩,⟨(R u27 Z1560 27),Z5666,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u57 Z2490 57),Z7067,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3266⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3563,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1027 68),Z4536,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨(R u37 Z1882 37),(R (R Z6092 u6 6) u70 70),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u86 Z2786 86),Z7466,(R u86 Z2786 86),(R u86 Z2786 86)⟩⟩,⟨⟨(R u65 Z447 65),Z3754,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4716,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u121 Z2106 121),(R (R Z6903 u6 6) u70 70),(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z2909⟩,⟨⟨Z656,Z4100,Z656,Z656⟩,⟨Z1449,Z5330,Z1449,Z1449⟩,⟨Z2329,(R (R Z6979 u6 6) u70 70),Z2329,Z2329⟩,(R u121 Z3142 121)⟩,⟨⟨(R u8 Z779 8),Z4276,(R u8 Z779 8),(R u8 Z779 8)⟩,⟨(R u91 Z1598 91),Z5767,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2574,Z7110,Z2574,Z2574⟩,(R u112 Z3296 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3604,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u86 (R (R Z1146 u70 70) u85 85) 86),Z4576,(R u86 (R (R Z1146 u70 70) u85 85) 86),(R u86 (R (R Z1146 u70 70) u85 85) 86)⟩,⟨(R u101 Z1902 101),Z6302,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2827,(R Z7651 u98 98),Z2827,Z2827⟩⟩,⟨⟨Z507,Z3818,Z507,Z507⟩,⟨Z1353,Z5047,Z1353,Z1353⟩,⟨Z2170,(R (R Z6921 u6 6) u70 70),Z2170,Z2170⟩,(R u121 Z2941 121)⟩,⟨⟨Z687,Z4144,Z687,Z687⟩,⟨Z1506,Z5403,Z1506,Z1506⟩,⟨(R Z2403 u48 48),(R (R (R Z6999 u6 6) u70 70) u98 98),(R Z2403 u48 48),(R Z2403 u48 48)⟩,Z3186⟩,⟨⟨(R u112 Z819 112),Z4398,(R u112 Z819 112),(R u112 Z819 112)⟩,⟨Z1636,Z5829,Z1636,Z1636⟩,⟨(R Z2642 u116 116),Z7182,(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3323⟩⟩,⟨⟨⟨(R u68 Z191 68),Z3647,(R u68 Z191 68),(R u68 Z191 68)⟩,⟨Z1193,Z4616,Z1193,Z1193⟩,⟨(R u37 Z1960 37),Z6486,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u52 Z2860 52),(R Z7766 u98 98),(R u52 Z2860 52),(R u52 Z2860 52)⟩⟩,⟨⟨(R u91 Z554 91),Z3863,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1384 91),Z5127,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u112 (R u108 Z2255 108) 112),(R (R Z6940 u6 6) u70 70),(R u112 (R u108 Z2255 108) 112),(R u112 (R u108 Z2255 108) 112)⟩,(R u121 Z2975 121)⟩,⟨⟨(R Z721 u70 70),Z4184,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨Z1536,Z5573,Z1536,Z1536⟩,⟨(R u112 (R u108 Z2467 108) 112),(R (R Z7026 u6 6) u70 70),(R u112 (R u108 Z2467 108) 112),(R u112 (R u108 Z2467 108) 112)⟩,Z3232⟩,⟨⟨Z911,Z4448,Z911,Z911⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R Z6035 u6 6) u70 70),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u52 Z2660 52),Z7266,(R u52 Z2660 52),(R u52 Z2660 52)⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3495,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u91 Z977 91),Z4502,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1817,(R (R Z6068 u6 6) u70 70),Z1817,Z1817⟩,⟨(R u101 Z2732 101),Z7426,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u8 Z363 8),Z3719,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u86 Z1228 86),Z4688,(R u86 Z1228 86),(R u86 Z1228 86)⟩,⟨(R u8 Z2027 8),(R (R Z6889 u6 6) u70 70),(R u8 Z2027 8),(R u8 Z2027 8)⟩,Z2887⟩,⟨⟨(R u108 Z607 108),Z4054,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u91 Z1421 91),Z5192,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u37 Z2290 37),(R (R (R Z6963 u6 6) u70 70) u85 85),(R u37 Z2290 37),(R u37 Z2290 37)⟩,(R u108 Z3090 108)⟩,⟨⟨Z764,Z4234,Z764,Z764⟩,⟨(R u27 Z1570 27),Z5713,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u121 Z2529 121),(R Z7072 u98 98),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3273⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3569,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1055,Z4544,Z1055,Z1055⟩,⟨(R u101 Z1889 101),(R (R Z6098 u6 6) u70 70),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u86 Z2792 86),(R Z7522 u98 98),(R u86 Z2792 86),(R u86 Z2792 86)⟩⟩,⟨⟨Z471,Z3763,Z471,Z471⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4720,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2126,(R (R (R Z6907 u6 6) u70 70) u98 98),Z2126,Z2126⟩,(R u57 Z2929 57)⟩,⟨⟨Z668,Z4110,Z668,Z668⟩,⟨Z1469,Z5337,Z1469,Z1469⟩,⟨(R Z2350 u48 48),(R (R Z6983 u6 6) u70 70),(R Z2350 u48 48),(R Z2350 u48 48)⟩,(R u121 Z3150 121)⟩,⟨⟨(R u8 Z785 8),Z4296,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨Z1620,Z5778,Z1620,Z1620⟩,⟨(R (R Z2590 u98 98) u116 116),Z7122,(R (R Z2590 u98 98) u116 116),(R (R Z2590 u98 98) u116 116)⟩,(R u112 Z3300 112)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3616,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1152,Z4585,Z1152,Z1152⟩,⟨(R u37 Z1906 37),(R Z6418 u85 85),(R u37 Z1906 37),(R u37 Z1906 37)⟩,⟨Z2836,Z7662,Z2836,Z2836⟩⟩,⟨⟨Z511,Z3823,Z511,Z511⟩,⟨Z1357,Z5067,Z1357,Z1357⟩,⟨(R Z2194 u44 44),(R (R Z6926 u6 6) u70 70),(R Z2194 u44 44),(R Z2194 u44 44)⟩,Z2946⟩,⟨⟨(R Z695 u6 6),Z4152,(R Z695 u6 6),(R Z695 u6 6)⟩,⟨Z1513,Z5409,Z1513,Z1513⟩,⟨(R u112 Z2411 112),(R (R Z7004 u6 6) u70 70),(R u112 Z2411 112),(R u112 Z2411 112)⟩,Z3198⟩,⟨⟨(R u1 Z836 1),Z4408,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨Z1648,Z5858,Z1648,Z1648⟩,⟨(R u52 Z2648 52),(R Z7205 u98 98),(R u52 Z2648 52),(R u52 Z2648 52)⟩,Z3331⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3665,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R Z1197 u85 85),Z4628,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u37 Z1970 37),(R Z6560 u98 98),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u52 Z2864 52),Z7775,(R u52 Z2864 52),(R u52 Z2864 52)⟩⟩,⟨⟨Z565,Z3873,Z565,Z565⟩,⟨(R u91 Z1389 91),Z5146,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u112 (R u108 Z2260 108) 112),(R (R Z6945 u6 6) u70 70),(R u112 (R u108 Z2260 108) 112),(R u112 (R u108 Z2260 108) 112)⟩,(R u121 Z2979 121)⟩,⟨⟨Z726,Z4198,Z726,Z726⟩,⟨(R u86 Z1540 86),Z5580,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u112 Z2471 112),(R (R Z7034 u6 6) u70 70),(R u112 Z2471 112),(R u112 Z2471 112)⟩,Z3245⟩,⟨⟨Z918,Z4458,Z918,Z918⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z6041 u6 6) u70 70),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u52 Z2664 52),Z7298,(R u52 Z2664 52),(R u52 Z2664 52)⟩,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3517,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u52 Z993 52),Z4512,(R u52 Z993 52),(R u52 Z993 52)⟩,⟨(R u52 Z1824 52),(R (R Z6072 u6 6) u70 70),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨Z2753,(R Z7434 u98 98),Z2753,Z2753⟩⟩,⟨⟨(R u1 Z408 1),Z3743,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1234,Z4698,Z1234,Z1234⟩,⟨(R u112 Z2054 112),(R (R Z6893 u6 6) u70 70),(R u112 Z2054 112),(R u112 Z2054 112)⟩,Z2894⟩,⟨⟨Z618,Z4072,Z618,Z618⟩,⟨(R u91 Z1425 91),Z5276,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u101 Z2310 101),(R (R (R Z6969 u6 6) u70 70) u85 85),(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u57 Z3106 57)⟩,⟨⟨Z771,Z4242,Z771,Z771⟩,⟨(R u91 Z1584 91),Z5743,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2551,Z7081,Z2551,Z2551⟩,Z3282⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3575,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1067 u22 22),Z4552,(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨(R u101 Z1893 101),Z6122,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u86 Z2798 86),(R (R Z7588 u85 85) u98 98),(R u86 Z2798 86),(R u86 Z2798 86)⟩⟩,⟨⟨Z484,Z3795,Z484,Z484⟩,⟨Z1324,Z4728,Z1324,Z1324⟩,⟨(R Z2140 u44 44),(R (R Z6912 u6 6) u70 70),(R Z2140 u44 44),(R Z2140 u44 44)⟩,(R u121 Z2933 121)⟩,⟨⟨Z672,Z4118,Z672,Z672⟩,⟨(R Z1495 u85 85),Z5348,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R Z2355 u48 48),(R (R Z6989 u6 6) u70 70),(R Z2355 u48 48),(R Z2355 u48 48)⟩,Z3161⟩,⟨⟨(R u8 Z794 8),Z4312,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨Z1627,Z5783,Z1627,Z1627⟩,⟨Z2594,Z7146,Z2594,Z2594⟩,(R u112 Z3306 112)⟩⟩,⟨⟨⟨(R u68 Z175 68),Z3633,(R u68 Z175 68),(R u68 Z175 68)⟩,⟨Z1164,Z4592,Z1164,Z1164⟩,⟨(R u37 Z1911 37),(R Z6446 u85 85),(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨Z2850,(R Z7688 u98 98),Z2850,Z2850⟩⟩,⟨⟨(R u27 Z524 27),Z3833,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u27 Z1372 27),Z5083,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u108 Z2201 108),(R (R Z6931 u6 6) u70 70),(R u108 Z2201 108),(R u108 Z2201 108)⟩,(R u57 Z2951 57)⟩,⟨⟨Z703,Z4160,Z703,Z703⟩,⟨(R Z1526 u22 22),Z5536,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u112 Z2418 112),(R (R Z7010 u6 6) u70 70),(R u112 Z2418 112),(R u112 Z2418 112)⟩,Z3204⟩,⟨⟨(R Z878 u85 85),Z4416,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1654,Z5869,Z1654,Z1654⟩,⟨(R u52 Z2652 52),Z7232,(R u52 Z2652 52),(R u52 Z2652 52)⟩,Z3382⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3689,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1201,Z4638,Z1201,Z1201⟩,⟨(R u37 Z1974 37),Z6620,(R u37 Z1974 37),(R u37 Z1974 37)⟩,Z2868⟩,⟨⟨(R Z588 u44 44),Z3879,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u91 Z1393 91),Z5161,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2265 108),(R (R (R Z6949 u6 6) u70 70) u98 98),(R u108 Z2265 108),(R u108 Z2265 108)⟩,Z2998⟩,⟨⟨Z739,Z4206,Z739,Z739⟩,⟨(R u86 Z1544 86),Z5592,(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨(R u112 Z2475 112),Z7038,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3257⟩,⟨⟨Z924,Z4466,Z924,Z924⟩,⟨Z1735,(R (R Z6046 u6 6) u70 70),Z1735,Z1735⟩,⟨(R u52 Z2669 52),Z7337,(R u52 Z2669 52),(R u52 Z2669 52)⟩,Z3443⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30012 ok30012)
