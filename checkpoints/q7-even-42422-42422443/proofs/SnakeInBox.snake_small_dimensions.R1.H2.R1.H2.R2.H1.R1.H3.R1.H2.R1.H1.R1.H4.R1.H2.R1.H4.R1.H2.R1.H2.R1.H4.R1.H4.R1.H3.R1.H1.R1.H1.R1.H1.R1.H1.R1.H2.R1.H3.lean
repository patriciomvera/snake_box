import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s37854 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 140754200363192) (lf 7674728324857902694426) (lf 57349)) (node (lf 53328528793629) (lf 3391869) (lf 140750642741316) (lf 53328528793629)) (node (lf 1548349) (lf 9297942731852075089960) (lf 1548349) (lf 1548349)) (node (lf 53332555735073) (lf 7231844329804901122060) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 106507) (lf 70927023808625) (lf 120957017227296) (lf 106507)) (node (lf 8412526037914533249156) (lf 123156577386536) (lf 127558247841886) (lf 8412526037914533249156)) (node (lf 17114325179) (lf 7084387492795500675124) (lf 17114325179) (lf 17114325179)) (node (lf 13208364209916567371814) (lf 8707800028486463782924) (lf 13208364209916567371814) (lf 13208364209916567371814))) (node (node (lf 10671562903) (lf 3162395) (lf 120958090969136) (lf 10671562903)) (node (lf 97318390243469) (lf 139653010145376) (lf 97318390243469) (lf 97318390243469)) (node (lf 7047094281) (lf 9372081023002843512934) (lf 7047094281) (lf 7047094281)) (node (lf 13429788193594314407980) (lf 9445624756539425865742) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 51129505521677) (lf 3342673) (lf 8191246178216592326704) (lf 51129505521677)) (node (lf 1482805) (lf 8855220867485170778140) (lf 1482805) (lf 1482805)) (node (lf 118211661586583) (lf 7674737322161552801800) (lf 118211661586583) (lf 118211661586583)) (node (lf 141303419347177) (lf 8707709960891962720276) (lf 141303419347177) (lf 141303419347177)))) (node (node (node (lf 1335443) (lf 68727329366109) (lf 120956614574106) (lf 1335443)) (node (lf 123705863954585) (lf 16107044875) (lf 8560226107782356140102) (lf 123705863954585)) (node (lf 68723839311901) (lf 8855473075661373751336) (lf 68723839311901) (lf 68723839311901)) (node (lf 1153045214564941984) (lf 8117306059743079727116) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 10604372102) (lf 116061638510497148659695712) (lf 108862657576996) (lf 10604372102)) (node (lf 15503515783) (lf 131952938975276) (lf 8781713156148537688168) (lf 15503515783)) (node (lf 96718788228421268019740704) (lf 9298185936127558189114) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 57731273498665) (lf 8781713105571002810380) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 10330428900450345598996) (lf 3359023) (lf 127556503011396) (lf 10330428900450345598996)) (node (lf 61027123601455) (lf 7822122132363240767512) (lf 61027123601455) (lf 61027123601455)) (node (lf 1941645) (lf 81372987424776) (lf 1941645) (lf 1941645)) (node (lf 62129856929839) (lf 8707854072781503954958) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 88521223348365) (lf 3211615) (lf 8191345257408394657840) (lf 88521223348365)) (node (lf 1098981675520925844) (lf 8265006121918684200988) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 1810525) (lf 127552476479496) (lf 1810525) (lf 1810525)) (node (lf 1007733) (lf 8707800032884510294036) (lf 1007733) (lf 1007733)))) (node (node (node (lf 10000375941) (lf 139104664527037) (lf 8117306070738196004896) (lf 10000375941)) (node (lf 15235063971) (lf 92369446043676) (lf 8781650087062056714310) (lf 15235063971)) (node (lf 139100906021021) (lf 9297996777246626889772) (lf 139100906021021) (lf 139100906021021)) (node (lf 59930430971941) (lf 96766418878476) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 1220629) (lf 141303419248833) (lf 8117414159328276348964) (lf 1220629)) (node (lf 92919941079177) (lf 131953475846196) (lf 92919941079177) (lf 92919941079177)) (node (lf 141300197630113) (lf 8486511196778003169364) (lf 141300197630113) (lf 141300197630113)) (node (lf 8121032745) (lf 7305649321597894688782) (lf 8121032745) (lf 8121032745))) (node (node (lf 828750302635262088) (lf 3473719) (lf 129756331606096) (lf 828750302635262088)) (node (lf 8781505959783715618958) (lf 8855148809891132719132) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16175079633) (lf 90169080578056) (lf 16175079633) (lf 16175079633)) (node (lf 1144046262788341934) (lf 6936696429023057936404) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 52229017165851) (lf 3457383) (lf 108864268189756) (lf 52229017165851)) (node (lf 8120639541) (lf 9371954881531346681884) (lf 8120639541) (lf 8120639541)) (node (lf 139103053717661) (lf 7674485122781442850828) (lf 139103053717661) (lf 139103053717661)) (node (lf 8121131093) (lf 6936696432321592819738) (lf 8121131093) (lf 8121131093)))) (node (node (node (lf 10134610055) (lf 141304358887647) (lf 103364830920736) (lf 10134610055)) (node (lf 99517413499043) (lf 94568603549726) (lf 9445723872015111913552) (lf 99517413499043)) (node (lf 1564735) (lf 9371954890327439704108) (lf 1564735) (lf 1564735)) (node (lf 130307766132933) (lf 8560172032700990390284) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 117108525703317) (lf 3195149) (lf 8781587017975575740452) (lf 117108525703317)) (node (lf 8560081976655523119240) (lf 138551351017536) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1630279) (lf 9150666047623862812768) (lf 1630279) (lf 1630279)) (node (lf 1117024664621465768) (lf 96766553096206) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 102265185853586) (lf 3195205) (lf 130856782774366) (lf 102265185853586)) (node (lf 97318524526761) (lf 6641602571436743295004) (lf 97318524526761) (lf 97318524526761)) (node (lf 12544308434414017740820) (lf 96766150443016) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 70926084186161) (lf 114359142055956) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 122606352326799) (lf 3482023) (lf 108864805060676) (lf 122606352326799)) (node (lf 16711622809) (lf 7822194193255813709854) (lf 16711622809) (lf 16711622809)) (node (lf 123710025162911) (lf 84671790792716) (lf 123710025162911) (lf 123710025162911)) (node (lf 16443547829) (lf 107762474844186) (lf 16443547829) (lf 16443547829))))) (node (node (node (node (lf 90119) (lf 8389615675) (lf 8781532969282489057306) (lf 90119)) (node (lf 35736342732825) (lf 3539325) (lf 8781641078763290329156) (lf 35736342732825)) (node (lf 68723839311931) (lf 9150449844055423057960) (lf 68723839311931) (lf 68723839311931)) (node (lf 12987084341976450596896) (lf 8117288045344570212364) (lf 12987084341976450596896) (lf 12987084341976450596896))) (node (node (lf 1206980094170578948) (lf 70927023743041) (lf 130852622024736) (lf 1206980094170578948)) (node (lf 2751782947) (lf 136350717116456) (lf 129757942218856) (lf 2751782947)) (node (lf 1581121) (lf 8855301945472603127860) (lf 1581121) (lf 1581121)) (node (lf 131407277777063) (lf 122055186694156) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 14429642899) (lf 3440927) (lf 130853695766576) (lf 14429642899)) (node (lf 130304007577741) (lf 138553766936676) (lf 130304007577741) (lf 130304007577741)) (node (lf 647179) (lf 9372081032898448162936) (lf 647179) (lf 647179)) (node (lf 16175177957) (lf 8560226076996030562318) (lf 16175177957) (lf 16175177957))) (node (node (lf 51131384569877) (lf 3424597) (lf 114361021104176) (lf 51131384569877)) (node (lf 11363716799950966136852) (lf 7084360458003596869660) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 118211594469526) (lf 8560181037701221892104) (lf 118211594469526) (lf 118211594469526)) (node (lf 141303419347121) (lf 8781532965983954173972) (lf 141303419347121) (lf 141303419347121)))) (node (node (node (lf 2483101701) (lf 114852675792889672658288700) (lf 130852219371546) (lf 2483101701)) (node (lf 123708011454621) (lf 1144037459110920203) (lf 120959567364166) (lf 123708011454621)) (node (lf 68723570745373) (lf 9150666016837537234984) (lf 68723570745373) (lf 68723570745373)) (node (lf 6913040483) (lf 103363488743436) (lf 6913040483) (lf 6913040483))) (node (node (lf 1204243) (lf 141304359002305) (lf 127554355527716) (lf 1204243)) (node (lf 26940786663433) (lf 102266258800686) (lf 26940786663433) (lf 26940786663433)) (node (lf 106115691323553) (lf 9372080998813587701818) (lf 106115691323553) (lf 106115691323553)) (node (lf 8121032807) (lf 7305577264003856629774) (lf 8121032807) (lf 8121032807))) (node (node (lf 88520954929301) (lf 3211569) (lf 114362497499206) (lf 88520954929301)) (node (lf 11142328850567594819598) (lf 7822194189957278826520) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 7449747535) (lf 84671522357256) (lf 7449747535) (lf 7449747535)) (node (lf 69826438324271) (lf 9445777878926756741134) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 121508719763613) (lf 3408225) (lf 8560289146082511536176) (lf 121508719763613)) (node (lf 466967) (lf 8855392004271011168284) (lf 466967) (lf 466967)) (node (lf 68725987057749) (lf 8191345235418162102280) (lf 68725987057749) (lf 68725987057749)) (node (lf 811091) (lf 122055723565076) (lf 811091) (lf 811091)))) (node (node (node (lf 13221798021) (lf 9445872513900345000124) (lf 120957017227296) (lf 13221798021)) (node (lf 29139809902627) (lf 102265050841116) (lf 8781713137456840015942) (lf 29139809902627)) (node (lf 106115557073053) (lf 9298023798844391161900) (lf 106115557073053) (lf 106115557073053)) (node (lf 59930162274341) (lf 8707655913298387664908) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 83418980732527781374738436) (lf 9482770506746634698944) (lf 8191237164420267802660) (lf 83418980732527781374738436)) (node (lf 128104447402121) (lf 123157785346106) (lf 128104447402121) (lf 128104447402121)) (node (lf 9445602264933595480224) (lf 9150621005030519259220) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 128108608659625) (lf 8191093037137563779086) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 85231410240267290920763402) (lf 3391803) (lf 1818718) (lf 85231410240267290920763402)) (node (lf 35737416622125) (lf 6420223628153316507676) (lf 35737416622125) (lf 35737416622125)) (node (lf 102157552558725185994768402) (lf 8781388844198808289288) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 70926084202605) (lf 8560009907512451268628) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 17044242358287) (lf 3244397) (lf 120958896275516) (lf 17044242358287)) (node (lf 3825541145) (lf 9298185919634883772444) (lf 3825541145) (lf 3825541145)) (node (lf 69825498701915) (lf 5903624713299868942348) (lf 69825498701915) (lf 69825498701915)) (node (lf 8389566517) (lf 8117288053041151606810) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 13356032135) (lf 140204578824383) (lf 7674728328156437577760) (lf 13356032135)) (node (lf 95119098552453) (lf 117658348077086) (lf 9445732879214366670928) (lf 95119098552453)) (node (lf 8523358271) (lf 9150620983040286703660) (lf 8523358271) (lf 8523358271)) (node (lf 128108474179749) (lf 7674737324360576057356) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 117110136348821) (lf 3326221) (lf 129753378816036) (lf 117110136348821)) (node (lf 1417261) (lf 131955623329876) (lf 1417261) (lf 1417261)) (node (lf 14362927238) (lf 9372063005305799114848) (lf 14362927238) (lf 14362927238)) (node (lf 8255283307) (lf 7305757407988951777294) (lf 8255283307) (lf 8255283307))) (node (node (lf 33537319477275) (lf 3342661) (lf 140753461313646) (lf 33537319477275)) (node (lf 132503030849705) (lf 8264916049926136627228) (lf 132503030849705) (lf 132503030849705)) (node (lf 134704470204565) (lf 7305757404690416893960) (lf 134704470204565) (lf 134704470204565)) (node (lf 70926083956785) (lf 129752305074196) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 105014032031887) (lf 3506547) (lf 8781541999571487998020) (lf 105014032031887)) (node (lf 11585104751533025091610) (lf 9297942726354516951070) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 123160269340830) (lf 7305604284502109274124) (lf 123160269340830) (lf 123160269340830)) (node (lf 1693423836756607080) (lf 120956614574106) (lf 1693423836756607080) (lf 1693423836756607080))))) (node (node (node (node (lf 286739) (lf 16980598971) (lf 8781541976481743814682) (lf 286739)) (node (lf 10625756950164884652056) (lf 3441023) (lf 8707908145663846449220) (lf 10625756950164884652056)) (node (lf 33539064438813) (lf 9298113868637915480104) (lf 33539064438813) (lf 33539064438813)) (node (lf 141302345490641) (lf 9445453618654073847820) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 94568470126724) (lf 70926889590849) (lf 8707854082677108604960) (lf 94568470126724)) (node (lf 11342766243) (lf 98967589650476) (lf 140753327095916) (lf 11342766243)) (node (lf 35738222010401) (lf 8855301948771138011194) (lf 35738222010401) (lf 35738222010401)) (node (lf 1071984270166999206) (lf 140746884644876) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 7895918115861830975622) (lf 3457315) (lf 120958896275516) (lf 7895918115861830975622)) (node (lf 1062952877965025444) (lf 138553901154406) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1810641) (lf 76974940848136) (lf 1810641) (lf 1810641)) (node (lf 16175177901) (lf 120955809267726) (lf 16175177901) (lf 16175177901))) (node (node (lf 88521223397517) (lf 3490135) (lf 8707800048277673082928) (lf 88521223397517)) (node (lf 134702859493557) (lf 7822257242551085383708) (lf 134702859493557) (lf 134702859493557)) (node (lf 8255152219) (lf 8117504215927661133832) (lf 8255152219) (lf 8255152219)) (node (lf 132506789224625) (lf 8191246162823429537812) (lf 132506789224625) (lf 132506789224625)))) (node (node (node (lf 4630618117) (lf 139105067180221) (lf 8707854079378573721626) (lf 4630618117)) (node (lf 8265006124671624773784) (lf 98966247473176) (lf 130855172161606) (lf 8265006124671624773784)) (node (lf 95509714830349899516968988) (lf 9372080988917983051816) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 15369789603) (lf 120955675049996) (lf 15369789603) (lf 15369789603))) (node (node (lf 1812127763) (lf 141304358772929) (lf 7231916400593078714404) (lf 1812127763)) (node (lf 57728186064937) (lf 131953073193006) (lf 57728186064937) (lf 57728186064937)) (node (lf 106115557171361) (lf 9371954901322555981888) (lf 106115557171361) (lf 106115557171361)) (node (lf 7584161893) (lf 7305604285601620901902) (lf 7584161893) (lf 7584161893))) (node (node (lf 101715631349909) (lf 3391797) (lf 127556637229126) (lf 101715631349909)) (node (lf 131404458762415) (lf 8855392002071987912728) (lf 131404458762415) (lf 131404458762415)) (node (lf 5302181903) (lf 7674539163777948139528) (lf 5302181903) (lf 5302181903)) (node (lf 110621361578709332567638062) (lf 7231817312605183361044) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 8117288054694580748428) (lf 3539297) (lf 8781713125362212110384) (lf 8117288054694580748428)) (node (lf 1515671) (lf 8265105201110486532124) (lf 1515671) (lf 1515671)) (node (lf 12839492374438441861204) (lf 8781650052977196253192) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 2007251) (lf 140747421515796) (lf 2007251) (lf 2007251)))) (node (node (node (lf 4764803079) (lf 2089087) (lf 7674638256163890004000) (lf 4764803079)) (node (lf 55528894308389) (lf 123155772080156) (lf 127557308317776) (lf 55528894308389)) (node (lf 139100905971869) (lf 9150539918246993887276) (lf 139100905971869) (lf 139100905971869)) (node (lf 107598678058756990325784612) (lf 103363488743436) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 86321931657363) (lf 3227907) (lf 8117459195324550135844) (lf 86321931657363)) (node (lf 101716168319113) (lf 136351925076026) (lf 101716168319113) (lf 101716168319113)) (node (lf 581699) (lf 9298276022413756923988) (lf 581699) (lf 581699)) (node (lf 136905372803301) (lf 108861181181966) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 87421711769747) (lf 3309885) (lf 2097280) (lf 87421711769747)) (node (lf 62126769446959) (lf 8264898035527627112476) (lf 62126769446959) (lf 62126769446959)) (node (lf 117661972979858) (lf 114358336749576) (lf 117661972979858) (lf 117661972979858)) (node (lf 62129856913457) (lf 7231862348601457147924) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 86441664369572614550765582) (lf 3162479) (lf 130854501072956) (lf 86441664369572614550765582)) (node (lf 12416622761) (lf 9298194926834138529820) (lf 12416622761) (lf 12416622761)) (node (lf 52232909938719) (lf 7305577262904345001996) (lf 52232909938719) (lf 52232909938719)) (node (lf 16980582645) (lf 7231862351899992031258) (lf 16980582645) (lf 16980582645)))) (node (node (node (lf 92919001325703) (lf 1153061709118423230) (lf 8707745996286051516448) (lf 92919001325703)) (node (lf 125905424130181) (lf 136350046027806) (lf 8781713142954398154832) (lf 125905424130181)) (node (lf 8523341871) (lf 9372080991117006307372) (lf 8523341871) (lf 8523341871)) (node (lf 9003074085041039229124) (lf 8560181039900245147660) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 7822230218758660702340) (lf 3293455) (lf 8781641061171104284708) (lf 7822230218758660702340)) (node (lf 33538393350157) (lf 125358687682646) (lf 33538393350157) (lf 33538393350157)) (node (lf 7047012421) (lf 9298194966416557129828) (lf 7047012421) (lf 7047012421)) (node (lf 68726792478821) (lf 7674728318260832927758) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 51129237069845) (lf 3162443) (lf 7674728336952530599984) (lf 51129237069845)) (node (lf 132504104607917) (lf 9150359765465805717532) (lf 132504104607917) (lf 132504104607917)) (node (lf 1098995421161226388) (lf 8560136001704948105224) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 132507192107217) (lf 7674638249566820237332) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 122608365592719) (lf 3408249) (lf 8707800059272789360708) (lf 122608365592719)) (node (lf 138001528627387) (lf 9298194927933650157598) (lf 138001528627387) (lf 138001528627387)) (node (lf 1843297) (lf 8191048000041778364428) (lf 1843297) (lf 1843297)) (node (lf 1693423836756508728) (lf 8191147086930162090010) (lf 1693423836756508728) (lf 1693423836756508728))))) (node (node (node (node (lf 1204357) (lf 68727732019293) (lf 8191291202118238208026) (lf 1204357)) (node (lf 88521357631641) (lf 3178881) (lf 9445804930211334963268) (lf 88521357631641)) (node (lf 35738221977629) (lf 9298167911833444024360) (lf 35738221977629) (lf 35738221977629)) (node (lf 141302345474209) (lf 7231862344203410636812) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 9961593105863866925062) (lf 70926621089889) (lf 9445777888822361391136) (lf 9961593105863866925062)) (node (lf 11745419427) (lf 117659287601196) (lf 8707908158857985982556) (lf 11745419427)) (node (lf 35737953509409) (lf 8855392020763685584954) (lf 35737953509409) (lf 35737953509409)) (node (lf 1908841) (lf 8781641047976964751372) (lf 1908841) (lf 1908841))) (node (node (lf 18143619751945) (lf 3375401) (lf 114362363281476) (lf 18143619751945)) (node (lf 8707709976289488437388) (lf 138555109113976) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1941701) (lf 6051171642093026263048) (lf 1941701) (lf 1941701)) (node (lf 16980484269) (lf 130851414065166) (lf 16980484269) (lf 16980484269))) (node (node (lf 103914386186389) (lf 3195229) (lf 127555160834096) (lf 103914386186389)) (node (lf 134702859460757) (lf 8855274910680699322396) (lf 134702859460757) (lf 134702859460757)) (node (lf 6376087579) (lf 8781587002582412951560) (lf 6376087579) (lf 6376087579)) (node (lf 8892402629997261095088) (lf 9445624759837960749076) (lf 8892402629997261095088) (lf 8892402629997261095088)))) (node (node (node (lf 9463472261) (lf 141304224719037) (lf 8781695098869074690074) (lf 9463472261)) (node (lf 1335331) (lf 125354526933016) (lf 8707854103567829532742) (lf 1335331)) (node (lf 103916399665309) (lf 9297969755648862617644) (lf 103916399665309) (lf 103916399665309)) (node (lf 59930162520133) (lf 140746884644876) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 10403111059) (lf 141304224686273) (lf 8117360116132747804708) (lf 10403111059)) (node (lf 89464347826474012186542088) (lf 102266661453876) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 141300197728417) (lf 9298276011418640646208) (lf 141300197728417) (lf 141300197728417)) (node (lf 7047258153) (lf 6936696425724523053070) (lf 7047258153) (lf 7047258153))) (node (node (lf 720660063086346376) (lf 3522869) (lf 1704016) (lf 720660063086346376)) (node (lf 855780697969049742) (lf 7822131141761518780444) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1712209) (lf 87970057289736) (lf 1712209) (lf 1712209)) (node (lf 140203773452463) (lf 9445426601454356086804) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 8117414157133615890572) (lf 3457381) (lf 8560172059089269456956) (lf 8117414157133615890572)) (node (lf 104465954029718) (lf 8412724189696705167388) (lf 104465954029718) (lf 104465954029718)) (node (lf 12839492374438441811996) (lf 6493893502061884063756) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 137455329886418) (lf 8560289130689348747284) (lf 137455329886418) (lf 137455329886418)))) (node (node (node (lf 9597689991) (lf 14093889002892771967038) (lf 8560081971703559094304) (lf 9597689991)) (node (lf 88255274414894044227608580) (lf 136349911810076) (lf 8191345275000580702288) (lf 88255274414894044227608580)) (node (lf 9298023808194401697948) (lf 9371909854331165917228) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 128108474425509) (lf 7305793435686459179020) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 117108525670547) (lf 3383707) (lf 9445624768634053771300) (lf 117108525670547)) (node (lf 128105521225897) (lf 123158187999296) (lf 128105521225897) (lf 128105521225897)) (node (lf 6778691653) (lf 9150612004428334268512) (lf 6778691653) (lf 6778691653)) (node (lf 1117024664621465828) (lf 127552879132686) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 837756402579759250) (lf 3440961) (lf 130856648556636) (lf 837756402579759250)) (node (lf 11215908654132681343016) (lf 9150341751067296202780) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 64327135043605) (lf 127552476479496) (lf 64327135043605) (lf 64327135043605)) (node (lf 70926084186217) (lf 9445471637450629873684) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 122606352326811) (lf 3309935) (lf 8707854098070271393852) (lf 122606352326811)) (node (lf 12953526425) (lf 9298275991627431346204) (lf 12953526425) (lf 12953526425)) (node (lf 105784551419033653416149022) (lf 8559955859918876213260) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 16980549861) (lf 8117306067439661121562) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 92368171745412) (lf 70927023841401) (lf 8191291205416773091360) (lf 92368171745412)) (node (lf 125906229436549) (lf 95668786282536) (lf 127558113624156) (lf 125906229436549)) (node (lf 12953575583) (lf 9150539919346505515054) (lf 12953575583) (lf 12953575583)) (node (lf 9003074083391570215076) (lf 114358605185036) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 5838675991) (lf 3375385) (lf 107763951239216) (lf 5838675991)) (node (lf 59927477723173) (lf 126458870415456) (lf 59927477723173) (lf 59927477723173)) (node (lf 7047012361) (lf 9372063007504822370404) (lf 7047012361) (lf 7047012361)) (node (lf 68727060930605) (lf 108861181181966) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 18143888187405) (lf 3342667) (lf 8781532981377116962864) (lf 18143888187405)) (node (lf 1080961229026328744) (lf 7084333436405832597532) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1540282755446358038) (lf 8117450172732132589576) (lf 1540282755446358038) (lf 1540282755446358038)) (node (lf 132507192074417) (lf 7231970434992514236436) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 8191210140627843104910) (lf 3506553) (lf 122058944790596) (lf 8191210140627843104910)) (node (lf 137451705696443) (lf 8264916056523206393896) (lf 137451705696443) (lf 137451705696443)) (node (lf 70925010329681) (lf 6051252709085342334988) (lf 70925010329681) (lf 70925010329681)) (node (lf 140754200461544) (lf 8117414153830718210074) (lf 140754200461544) (lf 140754200461544)))))) (node (node (node (node (node (lf 155653) (lf 2056315) (lf 107762474844186) (lf 155653)) (node (lf 35736342749209) (lf 3416479) (lf 8191345268403510935620) (lf 35736342749209)) (node (lf 35738222026805) (lf 7822257249148155150376) (lf 35738222026805) (lf 35738222026805)) (node (lf 70925010313249) (lf 7305631306099873546252) (lf 70925010313249) (lf 70925010313249))) (node (node (lf 122891) (lf 70927023808609) (lf 122056528871456) (lf 122891)) (node (lf 8412526040113556504708) (lf 125355600674856) (lf 129757271130206) (lf 8412526040113556504708)) (node (lf 12819226783) (lf 8855274923874838855732) (lf 12819226783) (lf 12819226783)) (node (lf 13208337187768711561254) (lf 8781587004781436207116) (lf 13208337187768711561254) (lf 13208337187768711561254))) (node (node (lf 10268893319) (lf 3195163) (lf 122057602613296) (lf 10268893319)) (node (lf 130304007577765) (lf 126459138850916) (lf 130304007577765) (lf 130304007577765)) (node (lf 1477237857751449608) (lf 9298276037806919712880) (lf 1477237857751449608) (lf 1477237857751449608)) (node (lf 13429788191944845590572) (lf 114358739402766) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 51131384602653) (lf 3277139) (lf 8560181059691454447664) (lf 51131384602653)) (node (lf 33538930286613) (lf 9150368772665060474908) (lf 33538930286613) (lf 33538930286613)) (node (lf 122609976533143) (lf 108860778528776) (lf 122609976533143) (lf 122609976533143)) (node (lf 132507057856721) (lf 7305793440084505690132) (lf 132507057856721) (lf 132507057856721)))) (node (node (node (lf 89070240841860) (lf 68726792364093) (lf 122056126218266) (lf 89070240841860)) (node (lf 123708011454623) (lf 16107044931) (lf 8707800060372300988486) (lf 123708011454623)) (node (lf 33538661785629) (lf 9150620980841263448104) (lf 33538661785629) (lf 33538661785629)) (node (lf 9445746397716005126304) (lf 8560027917512914272268) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 11678113926) (lf 116061638510497148659695680) (lf 1343524) (lf 11678113926)) (node (lf 8486285992611741450374) (lf 136350985551916) (lf 9445795942803289505896) (lf 8486285992611741450374)) (node (lf 106115691421873) (lf 9298194943326812946490) (lf 106115691421873) (lf 106115691421873)) (node (lf 66528037642343) (lf 5682263785514463297550) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 10330428896601853558792) (lf 3440943) (lf 129755526299716) (lf 10330428896601853558792)) (node (lf 61026184060943) (lf 8855139800492854706200) (lf 61026184060943) (lf 61026184060943)) (node (lf 1062970472298741900) (lf 8117233999950018412552) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 69826572574823) (lf 8781641049076476379150) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 103914654638229) (lf 3277151) (lf 8560280138883256778800) (lf 103914654638229)) (node (lf 1098979476296204436) (lf 9298023790048298139676) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 68725987057755) (lf 129751499767816) (lf 68725987057755) (lf 68725987057755)) (node (lf 958563) (lf 8781587009179482718228) (lf 958563) (lf 958563)))) (node (node (node (lf 11074117765) (lf 139104664395965) (lf 103364830920736) (lf 11074117765)) (node (lf 15235080355) (lf 94568469331996) (lf 9445732873716808532038) (lf 15235080355)) (node (lf 106115557138605) (lf 8265006130714777223212) (lf 106115557138605) (lf 106115557138605)) (node (lf 57731139018789) (lf 8117360102938608271372) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 29139004497941) (lf 9482770506747171700960) (lf 8707709969688055742500) (lf 29139004497941)) (node (lf 128104447402149) (lf 138550545711156) (lf 128104447402149) (lf 128104447402149)) (node (lf 7121298999747529801888) (lf 9298167936022699835476) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 108807751488355205487820840) (lf 7674584203072756809742) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 1269787) (lf 3506487) (lf 130855843250256) (lf 1269787)) (node (lf 1071961176664227982) (lf 9297870667660967264284) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16107962577) (lf 8117306057544056471560) (lf 16107962577) (lf 16107962577)) (node (lf 139654017630382) (lf 7674566191972782178324) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 18144022421519) (lf 3309929) (lf 8560181066288524214332) (lf 18144022421519)) (node (lf 4362543145) (lf 8486529180390187106332) (lf 4362543145) (lf 4362543145)) (node (lf 16980353181) (lf 78074720927756) (lf 16980353181) (lf 16980353181)) (node (lf 8121131061) (lf 7231844337501482516506) (lf 8121131061) (lf 8121131061)))) (node (node (node (lf 11208351879) (lf 141304358887615) (lf 8117414157129253093408) (lf 11208351879)) (node (lf 125905692565667) (lf 95668115193886) (lf 8560289163674697580624) (lf 125905692565667)) (node (lf 4362592315) (lf 8486529189186280128556) (lf 4362592315) (lf 4362592315)) (node (lf 130307766132901) (lf 8707745985290935238668) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 99516071190661) (lf 3244301) (lf 120957285662756) (lf 99516071190661)) (node (lf 8560118005452542083208) (lf 139650862661696) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 98531217821735768159698950) (lf 9298240000213807661152) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1117024664621449384) (lf 8117360104038119899150) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 1286173) (lf 3227973) (lf 129757942218856) (lf 1286173)) (node (lf 106114751783085) (lf 6862963500321660567580) (lf 106114751783085) (lf 106114751783085)) (node (lf 12544308438262509764628) (lf 8117360100739585015816) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 62129722499121) (lf 1212436) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 122608365609119) (lf 3359091) (lf 8117459212916736180292) (lf 122608365609119)) (node (lf 9150449853405299277976) (lf 7895981169550786134046) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 140202833862815) (lf 6493947545257412608012) (lf 140202833862815) (lf 140202833862815)) (node (lf 16443416757) (lf 108861986488346) (lf 16443416757) (lf 16443416757))))) (node (node (node (node (lf 155655) (lf 8523833435) (lf 9445615755937240875034) (lf 155655)) (node (lf 53328528777241) (lf 3359103) (lf 9445723865418042146884) (lf 53328528777241)) (node (lf 33539064504365) (lf 9371810772940340330536) (lf 33539064504365) (lf 33539064504365)) (node (lf 12987084341976316379168) (lf 8560009903114404757516) (lf 12987084341976316379168) (lf 12987084341976316379168))) (node (node (lf 1206988890263601156) (lf 70927023611969) (lf 140748226822176) (lf 1206988890263601156)) (node (lf 3154452519) (lf 138549740404776) (lf 130857453863016) (lf 3154452519)) (node (lf 35738356260913) (lf 9298023803242437673012) (lf 35738356260913) (lf 35738356260913)) (node (lf 128108608413863) (lf 127552744914956) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 10671546503) (lf 3211553) (lf 107764756545596) (lf 10671546503)) (node (lf 103915460010125) (lf 139653278580836) (lf 103915460010125) (lf 103915460010125)) (node (lf 876635) (lf 76974940848136) (lf 876635) (lf 876635)) (node (lf 132507057823917) (lf 8707800029585975410702) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 51131384569869) (lf 3490133) (lf 8117504237917893689392) (lf 51131384569869)) (node (lf 11363716797751741415444) (lf 9150395794262824747036) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 122060220711062) (lf 8707754990291166740488) (lf 122060220711062) (lf 122060220711062)) (node (lf 132507057660081) (lf 7674737328758622568468) (lf 132507057660081) (lf 132507057660081)))) (node (node (node (lf 4630585349) (lf 141304224768237) (lf 140747824168986) (lf 4630585349)) (node (lf 123708011454617) (lf 1144037459110920259) (lf 122059079008326) (lf 123708011454617)) (node (lf 95509714830349899919687724) (lf 9298239969427482083368) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 6778806307) (lf 107761535320076) (lf 6778806307) (lf 6778806307))) (node (node (lf 1543675923) (lf 141304358969569) (lf 129753378816036) (lf 1543675923)) (node (lf 26940786647049) (lf 105564793733166) (lf 26940786647049) (lf 26940786647049)) (node (lf 141300197744817) (lf 8855446067257749012544) (lf 141300197744817) (lf 141300197744817)) (node (lf 66527500754985) (lf 7674512145478718750734) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 84122774184073) (lf 3309873) (lf 1622086) (lf 84122774184073)) (node (lf 97318524477583) (lf 8855211858086892765208) (lf 97318524477583) (lf 97318524477583)) (node (lf 5436465167) (lf 6936669400828223897608) (lf 5436465167) (lf 5436465167)) (node (lf 69826438291503) (lf 5903651739295679725588) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 103914386137229) (lf 3440993) (lf 8781650074967428808752) (lf 103914386137229)) (node (lf 1396149973103722518) (lf 9150539909450900865052) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 53332555767837) (lf 8560280116893024223240) (lf 53332555767837) (lf 53332555767837)) (node (lf 1666398940121808978) (lf 127553281785876) (lf 1666398940121808978) (lf 1666398940121808978)))) (node (node (node (lf 7231862348606289805445) (lf 9445872513899808129212) (lf 122056528871456) (lf 7231862348606289805445)) (node (lf 55528894275619) (lf 105563585773596) (lf 9445795924111591833670) (lf 55528894275619)) (node (lf 139101174472877) (lf 9371810775139363586092) (lf 139101174472877) (lf 139101174472877)) (node (lf 64328208785445) (lf 8781442889593360089100) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 83418980840616371656237074) (lf 9482770504547611443392) (lf 8781532974780047196196) (lf 83418980840616371656237074)) (node (lf 101716705222821) (lf 125356808634426) (lf 101716705222821) (lf 101716705222821)) (node (lf 9445602264933327044768) (lf 9150666041026793046100) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 136905372803303) (lf 8781388847497343172622) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 85232590831888008332066826) (lf 3440955) (lf 1900648) (lf 85232590831888008332066826)) (node (lf 62125695688749) (lf 6862945485923151052828) (lf 62125695688749) (lf 62125695688749)) (node (lf 14430150867) (lf 9445471630853560107016) (lf 14430150867) (lf 14430150867)) (node (lf 62129856946257) (lf 8707583860102396117012) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 52228882915351) (lf 3260781) (lf 122058407919676) (lf 52228882915351)) (node (lf 8120639529) (lf 9371972895929856196636) (lf 8120639529) (lf 8120639529)) (node (lf 69825498701911) (lf 6493920523659648335884) (lf 69825498701911) (lf 69825498701911)) (node (lf 7852564565) (lf 8560009910810986151962) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 1122313) (lf 140203773386943) (lf 107762877497376) (lf 1122313)) (node (lf 125905692598437) (lf 123155906297886) (lf 8707908152260916215888) (lf 125905692598437)) (node (lf 4228341807) (lf 9298239971626505338924) (lf 4228341807) (lf 4228341807)) (node (lf 134706081079461) (lf 108861046964236) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 6641530511650192507012) (lf 3162383) (lf 130852890460196) (lf 6641530511650192507012)) (node (lf 33538393350181) (lf 138552693194836) (lf 33538393350181) (lf 33538393350181)) (node (lf 15436669062) (lf 9372081019704308629600) (lf 15436669062) (lf 15436669062)) (node (lf 8255299691) (lf 103363622961166) (lf 8255299691) (lf 8255299691))) (node (node (lf 51129505521691) (lf 3162439) (lf 103365904662576) (lf 51129505521691)) (node (lf 132504104607919) (lf 8412490002516081475612) (lf 132504104607919) (lf 132504104607919)) (node (lf 1098999269653364932) (lf 103363220307976) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 111225898279995991999184944) (lf 130851816718356) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 122606218076303) (lf 3539315) (lf 9445624786226239815748) (lf 122606218076303)) (node (lf 1414197357230645274) (lf 8855392005370522796062) (lf 1414197357230645274) (lf 1414197357230645274)) (node (lf 139653010940062) (lf 7674539165976971395084) (lf 139653010940062) (lf 139653010940062)) (node (lf 13872528070710125199416) (lf 140747824168986) (lf 13872528070710125199416) (lf 13872528070710125199416))))) (node (node (node (node (lf 548883) (lf 17114816699) (lf 9445624763136495632410) (lf 548883)) (node (lf 10625756967207516225564) (lf 3473791) (lf 8781695121958818873412) (lf 10625756967207516225564)) (node (lf 68723570860077) (lf 9371900844932887904296) (lf 68723570860077) (lf 68723570860077)) (node (lf 123710025113761) (lf 90169349013516) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 1171471) (lf 70926889525345) (lf 9445723845626832846880) (lf 1171471)) (node (lf 11745435815) (lf 102266124582956) (lf 140753461313646) (lf 11745435815)) (node (lf 35738221944865) (lf 9298023806540972556346) (lf 35738221944865) (lf 35738221944865)) (node (lf 1044962122311188646) (lf 8191345237617185357836) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 1253401) (lf 3195173) (lf 127555966140476) (lf 1253401)) (node (lf 1062946280693858444) (lf 136355548954736) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1941713) (lf 8117197971152999383048) (lf 1941713) (lf 1941713)) (node (lf 16980484325) (lf 122055320911886) (lf 16980484325) (lf 16980484325))) (node (node (lf 103914654638235) (lf 3539287) (lf 8781587024572645507120) (lf 103914654638235)) (node (lf 101716973625493) (lf 8264979100320919928860) (lf 101716973625493) (lf 101716973625493)) (node (lf 6241869851) (lf 8191291192222633558024) (lf 6241869851) (lf 6241869851)) (node (lf 141303419117745) (lf 8560181044298291658772) (lf 141303419117745) (lf 141303419117745)))) (node (node (node (lf 2483200005) (lf 139105067049149) (lf 8781641055673546145818) (lf 2483200005)) (node (lf 1008911880453079196) (lf 102264782405656) (lf 140750776959046) (lf 1008911880453079196)) (node (lf 106115557187765) (lf 6862999537914772619308) (lf 106115557187765) (lf 106115557187765)) (node (lf 15504007331) (lf 127552744914956) (lf 15504007331) (lf 15504007331))) (node (node (lf 10134659219) (lf 141304224751857) (lf 7305703376888051138596) (lf 10134659219)) (node (lf 57727649128457) (lf 136351119769646) (lf 57727649128457) (lf 57727649128457)) (node (lf 141300197728441) (lf 9150666030031676768320) (lf 141300197728441) (lf 141300197728441)) (node (lf 62129454227497) (lf 7674539167076483022862) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 101715094446217) (lf 3424565) (lf 129755660517446) (lf 101715094446217)) (node (lf 131403519221903) (lf 9298113859841822457880) (lf 131403519221903) (lf 131403519221903)) (node (lf 7449862223) (lf 84671522357256) (lf 7449862223) (lf 7449862223)) (node (lf 140203907735783) (lf 7674539170375017906196) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 8117414157133615939732) (lf 3309923) (lf 7305793462074738245692) (lf 8117414157133615939732)) (node (lf 1564839) (lf 8855401011470265925660) (lf 1564839) (lf 1564839)) (node (lf 12839366271999406669852) (lf 9445777875628221857800) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 2056419) (lf 8560280123490093989908) (lf 2056419) (lf 2056419)))) (node (node (node (lf 1543626759) (lf 70927023726687) (lf 96767761055776) (lf 1543626759)) (node (lf 88255274414894044227608610) (lf 125354795368476) (lf 129756331606096) (lf 88255274414894044227608610)) (node (lf 139100905906333) (lf 9298113870836938735660) (lf 139100905906333) (lf 139100905906333)) (node (lf 107598678076773038304034852) (lf 8117414146134136815628) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 99516071190675) (lf 3318163) (lf 8191246171619522560036) (lf 99516071190675)) (node (lf 128105521160357) (lf 138550948364346) (lf 128105521160357) (lf 128105521160357)) (node (lf 680003) (lf 9372062998708729348180) (lf 680003) (lf 680003)) (node (lf 132506789388457) (lf 114358739402766) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 102815008792731) (lf 3350935) (lf 122060555403356) (lf 102815008792731)) (node (lf 35737416605737) (lf 8412471988117571960860) (lf 35737416605737) (lf 35737416605737)) (node (lf 1744981) (lf 1114120) (lf 1744981) (lf 1744981)) (node (lf 70926084202577) (lf 7305649324896429572116) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 88521357615255) (lf 3211631) (lf 140750105870396) (lf 88521357615255)) (node (lf 12416622745) (lf 9150666010240467468316) (lf 12416622745) (lf 12416622745)) (node (lf 69825364451359) (lf 7674512144379207122956) (lf 69825364451359) (lf 69825364451359)) (node (lf 16712114405) (lf 7305649328194964455450) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 92919001325701) (lf 1153061708313116862) (lf 108862389141536) (lf 92919001325701)) (node (lf 99517413499013) (lf 138549069316126) (lf 9445795929609149972560) (lf 99517413499013)) (node (lf 8523341855) (lf 9297996778346138517550) (lf 8523341855) (lf 8523341855)) (node (lf 9003074085041039229092) (lf 8707754992490189996044) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 7822230220957683957892) (lf 3326223) (lf 8781695104366632828964) (lf 7822230220957683957892)) (node (lf 59927477755949) (lf 131955757547606) (lf 59927477755949) (lf 59927477755949)) (node (lf 4765294601) (lf 9371981942711529554020) (lf 4765294601) (lf 4765294601)) (node (lf 68726792478765) (lf 107761669537806) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 33537051025421) (lf 3195211) (lf 107763951239216) (lf 33537051025421)) (node (lf 132504104607913) (lf 9297933718055750565916) (lf 132504104607913) (lf 132504104607913)) (node (lf 9003002017000365523092) (lf 7305793433487435923464) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507192107185) (lf 96766955749396) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 7010483411371519295630) (lf 3424633) (lf 8781587035567761784900) (lf 7010483411371519295630)) (node (lf 138001394393243) (lf 9298239963929923944478) (lf 138001394393243) (lf 138001394393243)) (node (lf 53332690051153) (lf 8559982881516640485388) (lf 53332690051153) (lf 53332690051153)) (node (lf 141303956283625) (lf 8560081968405024210970) (lf 141303956283625) (lf 141303956283625))))) (node (node (node (node (lf 1335429) (lf 70926889492573) (lf 8707800036183045177370) (lf 1335429)) (node (lf 106113677910173) (lf 3309953) (lf 114362497499206) (lf 106113677910173)) (node (lf 68723839311925) (lf 8486529186987256873000) (lf 68723839311925) (lf 68723839311925)) (node (lf 141302345375905) (lf 7305649320498383061004) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 9961593105864873598986) (lf 70926621089857) (lf 96768029491236) (lf 9961593105864873598986)) (node (lf 15503515811) (lf 123156845821996) (lf 9445777921807710224476) (lf 15503515811)) (node (lf 70922862469153) (lf 9150539925943575281722) (lf 70922862469153) (lf 70922862469153)) (node (lf 62129454243941) (lf 9445723834631716569100) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 31338296188949) (lf 3408169) (lf 1605700) (lf 31338296188949)) (node (lf 1433647) (lf 139654620758136) (lf 1433647) (lf 1433647)) (node (lf 1613965) (lf 78074452492296) (lf 1613965) (lf 1613965)) (node (lf 1135039063399366828) (lf 140747018862606) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 121506572230805) (lf 3277149) (lf 129754184122416) (lf 121506572230805)) (node (lf 134702322458773) (lf 9150422815860589019164) (lf 134702322458773) (lf 134702322458773)) (node (lf 6107586587) (lf 9445669789237164769288) (lf 6107586587) (lf 6107586587)) (node (lf 9445818464107209818288) (lf 114359142055956) (lf 9445818464107209818288) (lf 9445818464107209818288)))) (node (node (node (lf 10000343173) (lf 141304224653533) (lf 90170691190816) (lf 10000343173)) (node (lf 6644080675) (lf 131951596797976) (lf 8781641079862801956934) (lf 6644080675)) (node (lf 139100906021045) (lf 7084387488397454164012) (lf 139100906021045) (lf 139100906021045)) (node (lf 59930162520101) (lf 7231916387398939181068) (lf 59930162520101) (lf 59930162520101))) (node (node (lf 14161207443) (lf 141304224555201) (lf 8707655926492527198244) (lf 14161207443)) (node (lf 89464347826477860678582280) (lf 105565196386356) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 106115288670369) (lf 9372062987713613070400) (lf 106115288670369) (lf 106115288670369)) (node (lf 8121098345) (lf 7674566188674247294990) (lf 8121098345) (lf 8121098345))) (node (node (lf 828750302635278484) (lf 3359031) (lf 120960238452816) (lf 828750302635278484)) (node (lf 1071961176731410598) (lf 7895918118056491204636) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 6510223439) (lf 8117288043145546956808) (lf 6510223439) (lf 6510223439)) (node (lf 139654084813030) (lf 6051252713483388846100) (lf 139654084813030) (lf 139654084813030))) (node (node (lf 1302559) (lf 3359079) (lf 8707746011679214305340) (lf 1302559)) (node (lf 4362543157) (lf 8855446047466539712540) (lf 4362543157) (lf 4362543157)) (node (lf 139103322218709) (lf 6936615359831718608908) (lf 139103322218709) (lf 139103322218709)) (node (lf 2007157) (lf 9445777882225291624468) (lf 2007157) (lf 2007157)))) (node (node (node (lf 10134560903) (lf 14093884496544365527102) (lf 8707655924293503942688) (lf 10134560903)) (node (lf 95119098552483) (lf 138548935098396) (lf 8560280156475442823248) (lf 95119098552483)) (node (lf 9298023808194401632412) (lf 8855446056262632734764) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 130307497681061) (lf 7674728317161321299980) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 117110136283283) (lf 3211529) (lf 114360215797796) (lf 117110136283283)) (node (lf 128104984289417) (lf 125357211287616) (lf 128104984289417) (lf 128104984289417)) (node (lf 11953940565910645915652) (lf 9298185957018279116896) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 9150666052579048063144) (lf 129751902421006) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 86871888846994) (lf 3522881) (lf 140752253354076) (lf 86871888846994)) (node (lf 11216124826914795126824) (lf 9297915703657241051164) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 12544308438262509879364) (lf 130851011411976) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 62129722695761) (lf 96766955749396) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 88521357582479) (lf 3342703) (lf 8781641074365243818044) (lf 88521357582479)) (node (lf 16711688377) (lf 9372062967922403770396) (lf 16711688377) (lf 16711688377)) (node (lf 105785658228184424664121374) (lf 9445399575458545303564) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 16980549845) (lf 8707601877799440515098) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 756688309476966532) (lf 70927023841393) (lf 8707800039481580060704) (lf 756688309476966532)) (node (lf 6641602578041397330052) (lf 102265856147496) (lf 129757136912476) (lf 6641602578041397330052)) (node (lf 17114341567) (lf 9298239972726016966702) (lf 17114341567) (lf 17114341567)) (node (lf 9003074085041038983332) (lf 8117504218126684389388) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 2080563219) (lf 3424537) (lf 108863462883376) (lf 2080563219)) (node (lf 59926403915789) (lf 131956428636256) (lf 59926403915789) (lf 59926403915789)) (node (lf 7047094341) (lf 9150666050922397696102) (lf 7047094341) (lf 7047094341)) (node (lf 68726792429613) (lf 8117459183229922230286) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 33537319477269) (lf 3178833) (lf 7674737344151785357360) (lf 33537319477269)) (node (lf 1080969475564880044) (lf 7822203199355556839452) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1540278906820018198) (lf 8191237149027105013768) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 141303419363537) (lf 103364025614356) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 8191210140627843072142) (lf 3187075) (lf 127556503011396) (lf 8191210140627843072142)) (node (lf 1126004373065261210) (lf 8412490009113151242280) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 53332689952801) (lf 87970325725196) (lf 53332689952801) (lf 53332689952801)) (node (lf 1153058410180968632) (lf 8560136011600552755226) (lf 1153058410180968632) (lf 1153058410180968632)))))) (node (node (node (node (node (lf 286725) (lf 8523849851) (lf 8117450182627737239578) (lf 286725)) (node (lf 53328528793625) (lf 3441021) (lf 8560280149878373056580) (lf 53328528793625)) (node (lf 35738222026797) (lf 9297996775047603634216) (lf 35738222026797) (lf 35738222026797)) (node (lf 70925010214945) (lf 7674566187574735667212) (lf 70925010214945) (lf 70925010214945))) (node (node (lf 221195) (lf 70927023808577) (lf 127554087092256) (lf 221195)) (node (lf 8412526040113757855876) (lf 126455112319016) (lf 130856782774366) (lf 8412526040113757855876)) (node (lf 17114325167) (lf 9297996781644673400884) (lf 17114325167) (lf 17114325167)) (node (lf 128108608643271) (lf 9445669791436188024844) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 14429659287) (lf 3277083) (lf 127555160834096) (lf 14429659287)) (node (lf 103915728511117) (lf 131956697071716) (lf 103915728511117) (lf 103915728511117)) (node (lf 745551) (lf 9372063014101892137072) (lf 745551) (lf 745551)) (node (lf 13429788193594314358828) (lf 8117504219226196017166) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 33537050976269) (lf 3342675) (lf 8707755012281399296048) (lf 33537050976269)) (node (lf 33538661720085) (lf 9297942725255005323292) (lf 33538661720085) (lf 33538661720085)) (node (lf 122060220809414) (lf 8117459179931387346952) (lf 122060220809414) (lf 122060220809414)) (node (lf 132507057856689) (lf 107762072190996) (lf 132507057856689) (lf 132507057856689)))) (node (node (node (lf 872488965) (lf 114852675792889672658419804) (lf 127553684439066) (lf 872488965)) (node (lf 106113677893785) (lf 1080949679992627228) (lf 8781587036667273412678) (lf 106113677893785)) (node (lf 68723570810925) (lf 9298194933431208296488) (lf 68723570810925) (lf 68723570810925)) (node (lf 1153045214564843680) (lf 8707601870102859120652) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 11678236815) (lf 141304359002361) (lf 120957285662756) (lf 11678236815)) (node (lf 1384489) (lf 138550008840236) (lf 9445804950002544263272) (lf 1384489)) (node (lf 106115691421857) (lf 9298239979323086733370) (lf 106115691421857) (lf 106115691421857)) (node (lf 7584161895) (lf 6051198666989325418510) (lf 7584161895) (lf 7584161895))) (node (node (lf 10330428900450345598984) (lf 3457327) (lf 130855037943876) (lf 10330428900450345598984)) (node (lf 61026049777679) (lf 7822131139562495524888) (lf 61026049777679) (lf 61026049777679)) (node (lf 5436465223) (lf 5903651732698609958920) (lf 5436465223) (lf 5436465223)) (node (lf 62129856897071) (lf 8781650056275731136526) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 121506840682645) (lf 3318163) (lf 8707854091473201627184) (lf 121506840682645)) (node (lf 516153) (lf 8265096193911231774748) (lf 516153) (lf 516153)) (node (lf 51133398294557) (lf 130851011411976) (lf 51133398294557) (lf 51133398294557)) (node (lf 958547) (lf 9445669795834234535956) (lf 958547) (lf 958547)))) (node (node (node (lf 11074183301) (lf 9445872513900345131228) (lf 107762877497376) (lf 11074183301)) (node (lf 124255955353763) (lf 95667980976156) (lf 8781695123058330501190) (lf 124255955353763)) (node (lf 106115557138589) (lf 8855301941074556616748) (lf 106115557138589) (lf 106115557138589)) (node (lf 64328745918533) (lf 8191147079233580695564) (lf 64328745918533) (lf 64328745918533))) (node (node (lf 46732801155093) (lf 9482770506747171700928) (lf 107763145932836) (lf 46732801155093)) (node (lf 97318121824393) (lf 105565599039546) (lf 97318121824393) (lf 97318121824393)) (node (lf 9445602264933595545776) (lf 9298185950421209350228) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 132506789404901) (lf 90169483231246) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 32437673631771) (lf 3522871) (lf 140751448047696) (lf 32437673631771)) (node (lf 1450033) (lf 9371657643955939688476) (lf 1450033) (lf 1450033)) (node (lf 5839167571) (lf 8191093033839028895752) (lf 5839167571) (lf 5839167571)) (node (lf 1974385) (lf 87970862596116) (lf 1974385) (lf 1974385))) (node (node (lf 34636831121423) (lf 3178861) (lf 8781541995173441486908) (lf 34636831121423)) (node (lf 4362543129) (lf 8855464061865049227292) (lf 4362543129) (lf 4362543129)) (node (lf 1135030266232471708) (lf 8117206980551277395980) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 8389566565) (lf 7674566195271317061658) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 13355835527) (lf 141304358756543) (lf 8191201133424225517600) (lf 13355835527)) (node (lf 125906229436579) (lf 102265185058846) (lf 8707863116264642429008) (lf 125906229436579)) (node (lf 4362592303) (lf 8855464070661142249516) (lf 4362592303) (lf 4362592303)) (node (lf 134705812644037) (lf 8781532961585907662860) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 117108257235077) (lf 3260685) (lf 122056797306916) (lf 117108257235077)) (node (lf 8560118009301034123400) (lf 123159530176596) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 127008023044231) (lf 9372026976508780085344) (lf 127008023044231) (lf 127008023044231)) (node (lf 7449976939) (lf 8560081961807954444302) (lf 7449976939) (lf 7449976939))) (node (node (lf 18143888236565) (lf 3260741) (lf 130857453863016) (lf 18143888236565)) (node (lf 132503030849709) (lf 7084324429206577840156) (lf 132503030849709) (lf 132503030849709)) (node (lf 121510330785941) (lf 8560081958509419560968) (lf 121510330785941) (lf 121510330785941)) (node (lf 70926084153393) (lf 120956211920916) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 87421577519247) (lf 3391859) (lf 8191246189211708604484) (lf 87421577519247)) (node (lf 1531963) (lf 8264916051025648255006) (lf 1531963) (lf 1531963)) (node (lf 140202699579551) (lf 6936669403027247153164) (lf 140202699579551) (lf 140202699579551)) (node (lf 9298276040562678857908) (lf 114359544709146) (lf 9298276040562678857908) (lf 9298276040562678857908))))) (node (node (node (node (lf 286727) (lf 8523833403) (lf 108861986488346) (lf 286727)) (node (lf 53330676293657) (lf 3383707) (lf 8560289157077627813956) (lf 53330676293657)) (node (lf 33539064504349) (lf 8486457129393218813992) (lf 33539064504349) (lf 33539064504349)) (node (lf 141302345490653) (lf 8707583855704349605900) (lf 141302345490653) (lf 141302345490653))) (node (node (lf 1206988891270258698) (lf 70926889590897) (lf 8191345248612301635616) (lf 1206988891270258698)) (node (lf 6912548903) (lf 139649252048936) (lf 140753058660456) (lf 6912548903)) (node (lf 35738356162593) (lf 9298167918430513791028) (lf 35738356162593) (lf 35738356162593)) (node (lf 131407143526599) (lf 129751768203276) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 14429708439) (lf 3277089) (lf 108864268189756) (lf 14429708439)) (node (lf 130304812884133) (lf 131956831289446) (lf 130304812884133) (lf 130304812884133)) (node (lf 12175328519692063621130) (lf 7231754255613330292744) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 16980517101) (lf 8781587005880947834894) (lf 16980517101) (lf 16980517101))) (node (node (lf 85837127663781805736280084) (lf 3359063) (lf 8191291214212866113584) (lf 85837127663781805736280084)) (node (lf 103916265447589) (lf 9297969746852769595420) (lf 103916265447589) (lf 103916265447589)) (node (lf 6376104027) (lf 8781541966586139164680) (lf 6376104027) (lf 6376104027)) (node (lf 141303419314385) (lf 108861583835156) (lf 141303419314385) (lf 141303419314385)))) (node (node (node (lf 1409392645) (lf 141304224768221) (lf 8191345245313766752282) (lf 1409392645)) (node (lf 864779649745649816) (lf 85772107743256) (lf 127556637229126) (lf 864779649745649816)) (node (lf 95509714830349899919622172) (lf 9298275998224501112872) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 106993846205060452603936802) (lf 114358605185036) (lf 106993846205060452603936802) (lf 106993846205060452603936802))) (node (node (lf 1812111379) (lf 141304358969537) (lf 130852890460196) (lf 1812111379)) (node (lf 57727649128485) (lf 123156980039726) (lf 57727649128485) (lf 57727649128485)) (node (lf 141300197744801) (lf 9150593972437638709312) (lf 141300197744801) (lf 141300197744801)) (node (lf 7047274537) (lf 8117234003248553295886) (lf 7047274537) (lf 7047274537))) (node (node (lf 88520954929289) (lf 3326257) (lf 120959567364166) (lf 88520954929289)) (node (lf 131403519221927) (lf 7822284261949826400280) (lf 131403519221927) (lf 131403519221927)) (node (lf 6375989319) (lf 7231817306008113594376) (lf 6375989319) (lf 6375989319)) (node (lf 110621361578709332567834702) (lf 84672327663636) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 121508719730837) (lf 3490145) (lf 8707908134668730171440) (lf 121508719730837)) (node (lf 1564857) (lf 9298113862040845713436) (lf 1564857) (lf 1564857)) (node (lf 68725987057693) (lf 8781641045777941495816) (lf 68725987057693) (lf 68725987057693)) (node (lf 2056437) (lf 129752305074196) (lf 2056437) (lf 2056437)))) (node (node (node (lf 1105927) (lf 9335178535360133824700) (lf 127554087092256) (lf 1105927)) (node (lf 29140078370853) (lf 116558702215196) (lf 120960238452816) (lf 29140078370853)) (node (lf 103915996946589) (lf 7896161321232462676012) (lf 103915996946589) (lf 103915996946589)) (node (lf 107598678076773038304280612) (lf 7231970430594467725324) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 83418980840616371454885892) (lf 9482761497348356702400) (lf 7674737337554715590692) (lf 83418980840616371454885892)) (node (lf 97318121808009) (lf 126456320278586) (lf 97318121808009) (lf 97318121808009)) (node (lf 9445602263833815416992) (lf 9298239993616737894484) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 132506789404841) (lf 96766553096206) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 85232590957989897477251082) (lf 3522875) (lf 1933420) (lf 85232590957989897477251082)) (node (lf 35737416622121) (lf 7084306414808068325404) (lf 35737416622121) (lf 35737416622121)) (node (lf 14295916691) (lf 103363220307976) (lf 14295916691) (lf 14295916691)) (node (lf 62129856946225) (lf 9445453623052120358932) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 34636696870927) (lf 3309933) (lf 127555966140476) (lf 34636696870927)) (node (lf 8120639513) (lf 8855473069064303984668) (lf 8120639513) (lf 8120639513)) (node (lf 53332690001951) (lf 6936642381429482881036) (lf 53332690001951) (lf 53332690001951)) (node (lf 7852564533) (lf 8707583863400931000346) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 2751668233) (lf 1153061709118554334) (lf 8117450185926272122912) (lf 2751668233)) (node (lf 99517145063557) (lf 125354929586206) (lf 8781695128555888640080) (lf 99517145063557)) (node (lf 4228341791) (lf 9298276000423524368428) (lf 4228341791) (lf 4228341791)) (node (lf 130307497435301) (lf 8117459182130410602508) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 7822122132367603810436) (lf 3211535) (lf 140748495257636) (lf 7822122132367603810436)) (node (lf 26941055082509) (lf 139652204838996) (lf 26941055082509) (lf 26941055082509)) (node (lf 126458200121478) (lf 8855473108646722584676) (lf 126458200121478) (lf 126458200121478)) (node (lf 1941613) (lf 8117414147233648443406) (lf 1941613) (lf 1941613))) (node (node (lf 15944730714125) (lf 3408201) (lf 8707709976285125509168) (lf 15944730714125)) (node (lf 106114751766697) (lf 8486276978811053899804) (lf 106114751766697) (lf 106114751766697)) (node (lf 990909030104334484) (lf 8117414143935113560072) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 132507192107241) (lf 140747421515796) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 122608365592731) (lf 3252619) (lf 114362363281476) (lf 122608365592731)) (node (lf 1414197357364863002) (lf 9150539910550412492830) (lf 1414197357364863002) (lf 1414197357364863002)) (node (lf 1144037465621446814) (lf 84671790792716) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 1693423836756607032) (lf 96767358402586) (lf 1693423836756607032) (lf 1693423836756607032))))) (node (node (node (node (lf 77978150488493595035746308) (lf 139654890217658) (lf 114359544709146) (lf 77978150488493595035746308)) (node (lf 10625756967207516225560) (lf 3506559) (lf 9445777908613570691140) (lf 10625756967207516225560)) (node (lf 68723570860061) (lf 8855446054063609479208) (lf 68723570860061) (lf 68723570860061)) (node (lf 141302345490593) (lf 6493992581253686394892) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 9961448981879698046982) (lf 70926889525313) (lf 8560289137286418513952) (lf 9961448981879698046982)) (node (lf 11342766215) (lf 105564659515436) (lf 8560289170271767347292) (lf 11342766215)) (node (lf 70922862567473) (lf 8412670162993851039802) (lf 70922862567473) (lf 70922862567473)) (node (lf 1071984270166769830) (lf 8560280119092047478796) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 18143619768341) (lf 3227941) (lf 129754989428796) (lf 18143619768341)) (node (lf 1062952877965025420) (lf 138554572243056) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1712269) (lf 8190984947447971807240) (lf 1712269) (lf 1712269)) (node (lf 139104127590573) (lf 127552879132686) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 121506840682651) (lf 3490139) (lf 120958090969136) (lf 121506840682651)) (node (lf 103915996881045) (lf 8412553052910864777244) (lf 103915996881045) (lf 103915996881045)) (node (lf 6376087635) (lf 8560226073697495678984) (lf 6376087635) (lf 6376087635)) (node (lf 9445818464107210014928) (lf 8707754996888236507156) (lf 9445818464107210014928) (lf 9445818464107210014928)))) (node (node (node (lf 4630683653) (lf 141304224719085) (lf 9445723842328297963546) (lf 4630683653)) (node (lf 1008911880453079192) (lf 105563317338136) (lf 8191345269503022563398) (lf 1008911880453079192)) (node (lf 106115557187741) (lf 7084360466799689891884) (lf 106115557187741) (lf 106115557187741)) (node (lf 126459139874978) (lf 129751768203276) (lf 126459139874978) (lf 126459139874978))) (node (node (lf 10403094675) (lf 141304224751841) (lf 7674638258362913259556) (lf 10403094675)) (node (lf 89464347826477860678582308) (lf 138550143057966) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 106115557105825) (lf 9298239982621621616704) (lf 106115557105825) (lf 106115557105825)) (node (lf 8121032805) (lf 84671925010446) (lf 8121032805) (lf 8121032805))) (node (node (lf 101715631349897) (lf 3473717) (lf 130855172161606) (lf 101715631349897)) (node (lf 131403384938639) (lf 6346391615862070296604) (lf 131403384938639) (lf 131403384938639)) (node (lf 6375989263) (lf 8117261021547782684680) (lf 6375989263) (lf 6375989263)) (node (lf 132507192058031) (lf 84672327663636) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 8117414157133615939724) (lf 3375461) (lf 107764756545596) (lf 8117414157133615939724)) (node (lf 1564823) (lf 9298122869240100470812) (lf 1564823) (lf 1564823)) (node (lf 12839492374438441861148) (lf 9445804897225986129928) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2056403) (lf 8707854076080038838292) (lf 2056403) (lf 2056403)))) (node (node (node (lf 2617368583) (lf 14093889002893577404478) (lf 8117360113933724549152) (lf 2617368583)) (node (lf 88255274378863047984037892) (lf 126454307012636) (lf 130855843250256) (lf 88255274378863047984037892)) (node (lf 7084401006900703232156) (lf 9371900847131911159852) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 130307766132963) (lf 8560136003903971360780) (lf 130307766132963) (lf 130307766132963))) (node (node (lf 117108257235091) (lf 3514795) (lf 8707755005684329529380) (lf 117108257235091)) (node (lf 128104447385737) (lf 139650460008506) (lf 128104447385737) (lf 128104447385737)) (node (lf 811075) (lf 9372081013107238862932) (lf 811075) (lf 811075)) (node (lf 136904835899561) (lf 1163278) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 102814874558611) (lf 3375425) (lf 127558113624156) (lf 102814874558611)) (node (lf 62125695672361) (lf 8486258964412544385052) (lf 62125695672361) (lf 62125695672361)) (node (lf 46734814781461) (lf 120955406614536) (lf 46734814781461) (lf 46734814781461)) (node (lf 70926084202545) (lf 7674584206371291693076) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 88521357615247) (lf 3260783) (lf 8191345264005464424508) (lf 88521357615247)) (node (lf 16711622837) (lf 9298239962830412316700) (lf 16711622837) (lf 16711622837)) (node (lf 69825364418591) (lf 81373255860236) (lf 69825364418591) (lf 69825364418591)) (node (lf 16712114389) (lf 7674584209669826576410) (lf 16712114389) (lf 16712114389)))) (node (node (node (lf 756688309476966532) (lf 1148555359906676926) (lf 114359947362336) (lf 756688309476966532)) (node (lf 125906229502117) (lf 139648580960286) (lf 9445804936808404729936) (lf 125906229502117)) (node (lf 12953575611) (lf 8855301942174068244526) (lf 12953575611) (lf 12953575611)) (node (lf 8707908163813707907236) (lf 8781541968785162420236) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 7822230220957885309060) (lf 3227925) (lf 9445777891021384646692) (lf 7822230220957885309060)) (node (lf 59926672416781) (lf 139652339056726) (lf 59926672416781) (lf 59926672416781)) (node (lf 7047094343) (lf 9150666049822886068324) (lf 7047094343) (lf 7047094343)) (node (lf 68727060930661) (lf 8781532962685419290638) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 51129237069837) (lf 3260747) (lf 8117450194722365145136) (lf 51129237069837)) (node (lf 864788446912544936) (lf 9371720694350722990108) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1098999269653250196) (lf 7674728314962298044424) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 141303419363561) (lf 8117360107336654782484) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 8191075032088930599054) (lf 3449251) (lf 9445669822222513602628) (lf 8191075032088930599054)) (node (lf 138001528610971) (lf 9372080983420424912926) (lf 138001528610971) (lf 138001528610971)) (node (lf 70925010329693) (lf 8707556834106585333772) (lf 70925010329693) (lf 70925010329693)) (node (lf 136905641238713) (lf 7231970438291049119770) (lf 136905641238713) (lf 136905641238713))))) (node (node (node (node (lf 1204359) (lf 70926889492541) (lf 8781587012478017601562) (lf 1204359)) (node (lf 123705863954589) (lf 10469531676) (lf 8117504250012521594950) (lf 123705863954589)) (node (lf 35738221912093) (lf 8855464068462118993960) (lf 35738221912093) (lf 35738221912093)) (node (lf 1153045214564942032) (lf 7674584201973245181964) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 81605370723245044522893318) (lf 70926620958785) (lf 103365099356196) (lf 81605370723245044522893318)) (node (lf 11745419399) (lf 125355869110316) (lf 8781713149551467921500) (lf 11745419399)) (node (lf 96718788228421268288241712) (lf 9298113878533520130106) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 66527500755045) (lf 8707908114877520871436) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 31337759285257) (lf 3424553) (lf 120959433146436) (lf 31337759285257)) (node (lf 61026184060967) (lf 139654889193596) (lf 61026184060967) (lf 61026184060967)) (node (lf 1941725) (lf 81372987424776) (lf 1941725) (lf 1941725)) (node (lf 1957999) (lf 8191345238716696985614) (lf 1957999) (lf 1957999))) (node (node (lf 103914386186381) (lf 3342685) (lf 130853695766576) (lf 103914386186381)) (node (lf 846777897163456660) (lf 9297996768450533867548) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 8255135771) (lf 120955406614536) (lf 8255135771) (lf 8255135771)) (node (lf 9445818464106941382832) (lf 8117504222524730900500) (lf 9445818464106941382832) (lf 9445818464106941382832)))) (node (node (node (lf 11074084997) (lf 141304224653501) (lf 6936714450018637217824) (lf 11074084997)) (node (lf 1306097770557636643) (lf 138548666662936) (lf 9445723866517553774662) (lf 1306097770557636643)) (node (lf 103916399599773) (lf 7822257251347178405932) (lf 103916399599773) (lf 103916399599773)) (node (lf 55531981545509) (lf 7305703363693911605260) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 14161240211) (lf 141303956250817) (lf 7231970443788607258660) (lf 14161240211)) (node (lf 89464347826477860678565896) (lf 116560312827956) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 141300197695665) (lf 9372081002112122585152) (lf 141300197695665) (lf 141300197695665)) (node (lf 66528037642281) (lf 87970459942926) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 828746454143238280) (lf 3408183) (lf 122059750096976) (lf 828746454143238280)) (node (lf 1071953480082833550) (lf 8264852999531353325596) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 7584096337) (lf 7231862342004387381256) (lf 7584096337) (lf 7584096337)) (node (lf 131957436235950) (lf 87970862596116) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 18144022454287) (lf 3408231) (lf 8781532987974186729532) (lf 18144022454287)) (node (lf 3825639465) (lf 9150593952646429409308) (lf 3825639465) (lf 3825639465)) (node (lf 15101304989) (lf 7231763265011608305676) (lf 15101304989) (lf 15101304989)) (node (lf 8389599349) (lf 6051252716781923729434) (lf 8389599349) (lf 8389599349)))) (node (node (node (lf 11208302727) (lf 141304358985967) (lf 8781442900588476366880) (lf 11208302727)) (node (lf 99517145063587) (lf 139648446742556) (lf 8707854109065387671632) (lf 99517145063587)) (node (lf 9298010295745849426076) (lf 9150593961442522431532) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 125909316706469) (lf 107761535320076) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 86321931657349) (lf 3227913) (lf 8117504231320823922724) (lf 86321931657349)) (node (lf 128105521160329) (lf 131954281152576) (lf 128105521160329) (lf 128105521160329)) (node (lf 15369674949) (lf 9371972933313251541088) (lf 15369674949) (lf 15369674949)) (node (lf 1080992019110461608) (lf 140747018862606) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 102265185861787) (lf 3547567) (lf 127558247841886) (lf 102265185861787)) (node (lf 11216124835161333678124) (lf 9371702679952213475356) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 12544200348022960848916) (lf 140746616209416) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 62129722695729) (lf 107762072190996) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 122606352326807) (lf 3441009) (lf 8781695117560772362300) (lf 122606352326807)) (node (lf 12416524441) (lf 9372080982320913285148) (lf 12416524441) (lf 12416524441)) (node (lf 105785658228184424395685918) (lf 5903651734897633214476) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 16980549813) (lf 96767358402586) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 92369178402950) (lf 70927023841377) (lf 8781587015776552484896) (lf 92369178402950)) (node (lf 8412526040113757855906) (lf 105564391079976) (lf 130856648556636) (lf 8412526040113757855906)) (node (lf 12819325103) (lf 9298276001523035996206) (lf 12819325103) (lf 12819325103)) (node (lf 1892455) (lf 8191291194421656813580) (lf 1892455) (lf 1892455))) (node (node (lf 5838725143) (lf 3490073) (lf 114361021104176) (lf 5838725143)) (node (lf 59927477723149) (lf 136354475212896) (lf 59927477723149) (lf 59927477723149)) (node (lf 5436383241) (lf 9298240003512342544486) (lf 5436383241) (lf 5436383241)) (node (lf 13429788193594314408036) (lf 8191246159524894654478) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 51129505521685) (lf 3211601) (lf 108863462883376) (lf 51129505521685)) (node (lf 1080969475564880040) (lf 8264925057125391384604) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 1540282755446259734) (lf 8560172030501967134728) (lf 1540282755446259734) (lf 1540282755446259734)) (node (lf 141303419363505) (lf 8117414150532183326740) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 8191210140077751713934) (lf 3219847) (lf 129755526299716) (lf 8191210140077751713934)) (node (lf 137451571470490) (lf 8486276985408123666472) (lf 137451571470490) (lf 137451571470490)) (node (lf 70925010329633) (lf 6493974566855176880140) (lf 70925010329633) (lf 70925010329633)) (node (lf 140754200461496) (lf 8781496940485470027802) (lf 140754200461496) (lf 140754200461496)))))) (node (node (node (node (node (lf 548869) (lf 8389615707) (lf 8560172040397571784730) (lf 548869)) (node (lf 53330676293663) (lf 3473789) (lf 8707854102468317904964) (lf 53330676293663)) (node (lf 35738222026781) (lf 8265006128515753967656) (lf 35738222026781) (lf 35738222026781)) (node (lf 12987084341976450695200) (lf 87970325725196) (lf 12987084341976450695200) (lf 12987084341976450695200))) (node (node (lf 1155085) (lf 70927023743073) (lf 129753110380576) (lf 1155085)) (node (lf 1368103) (lf 131952670539816) (lf 140752387571806) (lf 1368103)) (node (lf 17114325151) (lf 8265006135112823734324) (lf 17114325151) (lf 17114325151)) (node (lf 131407277777095) (lf 120955675049996) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 10671546515) (lf 3490077) (lf 129754184122416) (lf 10671546515)) (node (lf 130304812916909) (lf 136354743648356) (lf 130304812916909) (lf 130304812916909)) (node (lf 876623) (lf 9372081028500401651824) (lf 876623) (lf 876623)) (node (lf 139104396091621) (lf 8191291195521168441358) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 51129237020685) (lf 3391829) (lf 8781541988576371720240) (lf 51129237020685)) (node (lf 11363716799950966136868) (lf 6862999529118679597084) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 122060220809366) (lf 8191246156226359771144) (lf 122060220809366) (lf 122060220809366)) (node (lf 141303419347153) (lf 8117450179329202356244) (lf 141303419347153) (lf 141303419347153)))) (node (node (node (lf 1409359877) (lf 114852675792889672658419772) (lf 129752707727386) (lf 1409359877)) (node (lf 123705863938201) (lf 1080980466318344259) (lf 9445669823322025230406) (lf 123705863938201)) (node (lf 68723570810909) (lf 9371981909726180720680) (lf 68723570810909) (lf 68723570810909)) (node (lf 1153045214430625952) (lf 96766418878476) (lf 1153045214430625952) (lf 1153045214430625952))) (node (node (lf 95668115988614) (lf 141304359002337) (lf 122056797306916) (lf 95668115988614)) (node (lf 26940786663461) (lf 139649520484396) (lf 26940786663461) (lf 26940786663461)) (node (lf 141300197744829) (lf 9298276008120105762874) (lf 141300197744829) (lf 141300197744829)) (node (lf 62129454243881) (lf 6936642382528994508814) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 10330428900450345582600) (lf 3178801) (lf 140750642741316) (lf 10330428900450345582600)) (node (lf 11142328850567662002214) (lf 8264898033328603856920) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 6376005711) (lf 6051225685288554807304) (lf 6376005711) (lf 6376005711)) (node (lf 69826572574767) (lf 8781695092272004923406) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 103914654638221) (lf 3342687) (lf 8781641067768174051376) (lf 103914654638221)) (node (lf 466983) (lf 8412670146501176623132) (lf 466983) (lf 466983)) (node (lf 68725718605853) (lf 140746616209416) (lf 68725718605853) (lf 68725718605853)) (node (lf 1007715) (lf 120956211920916) (lf 1007715) (lf 1007715)))) (node (node (node (lf 13221666949) (lf 9445872513900345131196) (lf 1310752) (lf 13221666949)) (node (lf 1351717) (lf 98966515908636) (lf 9445777909713082318918) (lf 1351717)) (node (lf 139101174472885) (lf 9150449846254446313516) (lf 139101174472885) (lf 139101174472885)) (node (lf 64328745918501) (lf 8560081960708442816524) (lf 64328745918501) (lf 64328745918501))) (node (node (lf 83417800140907063963435012) (lf 9482770506747171569856) (lf 8117450188125295378468) (lf 83417800140907063963435012)) (node (lf 128104984289447) (lf 116560715481146) (lf 128104984289447) (lf 128104984289447)) (node (lf 9445602264933595545760) (lf 8855473099850629562452) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 136904835916005) (lf 8117306060842591354894) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 32437539397651) (lf 3359035) (lf 1802332) (lf 32437539397651)) (node (lf 26941189365801) (lf 6346436651858344083484) (lf 26941189365801) (lf 26941189365801)) (node (lf 6107603027) (lf 8560027915313891016712) (lf 6107603027) (lf 6107603027)) (node (lf 62129856946281) (lf 8117288049742616723476) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 52229017165839) (lf 3195245) (lf 114361826410556) (lf 52229017165839)) (node (lf 8120705081) (lf 9150611967044938924060) (lf 8120705081) (lf 8120705081)) (node (lf 1826911) (lf 5682263784414951669772) (lf 1826911) (lf 1826911)) (node (lf 8389566549) (lf 87971265249306) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 13355901063) (lf 140204578824415) (lf 8560136014899087638560) (lf 13355901063)) (node (lf 99517413531813) (lf 116558836432926) (lf 8781650092559614853200) (lf 99517413531813)) (node (lf 4362592287) (lf 9150611975841031946284) (lf 4362592287) (lf 4362592287)) (node (lf 134705812644005) (lf 9445615748240659480588) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 117110136316053) (lf 3293453) (lf 127554355527716) (lf 117110136316053)) (node (lf 8560118009301034107016) (lf 125358553464916) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 15436792007) (lf 9298276029010826690656) (lf 15436792007) (lf 15436792007)) (node (lf 7315742819) (lf 7231970431693979353102) (lf 7315742819) (lf 7315742819))) (node (node (lf 18143888236557) (lf 3293509) (lf 140753058660456) (lf 18143888236557)) (node (lf 106114751783081) (lf 7822194192156302082076) (lf 106114751783081) (lf 106114751783081)) (node (lf 117112149942421) (lf 7231970428395444469768) (lf 117112149942421) (lf 117112149942421)) (node (lf 62129454063665) (lf 122055723565076) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 122606218076311) (lf 3473779) (lf 8560181070686570725444) (lf 122606218076311)) (node (lf 1414197357364871227) (lf 9371720695450234617886) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 139653010940118) (lf 7231817308207136849932) (lf 139653010940118) (lf 139653010940118)) (node (lf 2039929) (lf 1261594) (lf 2039929) (lf 2039929))))) (node (node (node (node (lf 548871) (lf 17114833147) (lf 8707755000186771390490) (lf 548871)) (node (lf 10625612834976808796184) (lf 3408255) (lf 8781650085962545086532) (lf 10625612834976808796184)) (node (lf 68723570860085) (lf 8855392010868080934952) (lf 68723570860085) (lf 68723570860085)) (node (lf 123710025212065) (lf 8781370831999322030092) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 9887652997285959254020) (lf 70926889590881) (lf 8560280130087163756576) (lf 9887652997285959254020)) (node (lf 3154436131) (lf 95669054717996) (lf 130857722298476) (lf 3154436131)) (node (lf 35738222010417) (lf 9298239976024551850036) (lf 35738222010417) (lf 35738222010417)) (node (lf 131407143297191) (lf 130851279847436) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 14429642887) (lf 3326241) (lf 1540156) (lf 14429642887)) (node (lf 130303739076749) (lf 136354877866086) (lf 130303739076749) (lf 130303739076749)) (node (lf 1712325) (lf 7674476113383164837896) (lf 1712325) (lf 1712325)) (node (lf 139104396091565) (lf 9445669792535699652622) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 88521223397525) (lf 3424599) (lf 8560226095687728234544) (lf 88521223397525)) (node (lf 103916265447573) (lf 7084387479601361141788) (lf 103916265447573) (lf 103916265447573)) (node (lf 6241869907) (lf 114358336749576) (lf 6241869907) (lf 6241869907)) (node (lf 141303419314353) (lf 8117459186528457113620) (lf 141303419314353) (lf 141303419314353)))) (node (node (node (lf 2483134469) (lf 141304224768189) (lf 8560280126788628873242) (lf 2483134469)) (node (lf 1008894837821505688) (lf 94568200896536) (lf 129755660517446) (lf 1008894837821505688)) (node (lf 95509714816837451367415836) (lf 9372062974519473537064) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 15504023779) (lf 1146892) (lf 15504023779) (lf 15504023779))) (node (node (lf 5570207763) (lf 141304358904001) (lf 140748495257636) (lf 5570207763)) (node (lf 57727112224777) (lf 125356003328046) (lf 57727112224777) (lf 57727112224777)) (node (lf 106115557171377) (lf 9298167925027583557696) (lf 106115557171377) (lf 106115557171377)) (node (lf 66528037642341) (lf 7231817309306648477710) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 88520954912905) (lf 3375413) (lf 122059079008326) (lf 88520954912905)) (node (lf 105015240155279) (lf 8265096191712208519192) (lf 105015240155279) (lf 105015240155279)) (node (lf 7449731143) (lf 7305604282303086018568) (lf 7449731143) (lf 7449731143)) (node (lf 110620845065368920025317422) (lf 6936669407425293664276) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 6936696433977169445004) (lf 3514795) (lf 8781695110963702595632) (lf 6936696433977169445004)) (node (lf 1515687) (lf 9371900838335818137628) (lf 1515687) (lf 1515687)) (node (lf 68725718556701) (lf 8560289124092278980616) (lf 68725718556701) (lf 68725718556701)) (node (lf 2007267) (lf 130851816718356) (lf 2007267) (lf 2007267)))) (node (node (node (lf 1006706695) (lf 9445872510601273245884) (lf 129753110380576) (lf 1006706695)) (node (lf 55528357437477) (lf 117658213859356) (lf 122059750096976) (lf 55528357437477)) (node (lf 139100905971885) (lf 8265096202707324796972) (lf 139100905971885) (lf 139100905971885)) (node (lf 107598382910851810972958756) (lf 7305757406889440149516) (lf 107598382910851810972958756) (lf 107598382910851810972958756))) (node (node (lf 83418980840616371656237060) (lf 3162371) (lf 108862657576996) (lf 83418980840616371656237060)) (node (lf 128104984289445) (lf 131953878499386) (lf 128104984289445) (lf 128104984289445)) (node (lf 565315) (lf 9372026969911710318676) (lf 565315) (lf 565315)) (node (lf 136904835915945) (lf 107761669537806) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 85232590957988797898440714) (lf 3277117) (lf 1949806) (lf 85232590957988797898440714)) (node (lf 62125695688745) (lf 7822176177757792567324) (lf 62125695688745) (lf 62125695688745)) (node (lf 14430134419) (lf 107761266884616) (lf 14430134419) (lf 14430134419)) (node (lf 62129856913489) (lf 90169885884436) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 52228882915343) (lf 3342701) (lf 129754989428796) (lf 52228882915343)) (node (lf 12953526453) (lf 9150620974244193681436) (lf 12953526453) (lf 12953526453)) (node (lf 69825498701855) (lf 7231790286609372577804) (lf 69825498701855) (lf 69825498701855)) (node (lf 7852433461) (lf 90170288537626) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 9740061028098481635332) (lf 1153061709118554302) (lf 8560172043696106668064) (lf 9740061028098481635332)) (node (lf 125906229469349) (lf 131951999451166) (lf 9445777915210640457808) (lf 125906229469349)) (node (lf 8523341883) (lf 9372062976718496792620) (lf 8523341883) (lf 8523341883)) (node (lf 134705543946405) (lf 8191246158425383026700) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 7822230220957885309074) (lf 3260687) (lf 8707854084876131860516) (lf 7822230220957885309074)) (node (lf 59926672416805) (lf 123159664394326) (lf 59926672416805) (lf 59926672416805)) (node (lf 5436399685) (lf 9150621013826612281444) (lf 5436399685) (lf 5436399685)) (node (lf 68727060930667) (lf 8560136005003482988558) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 33537051025429) (lf 3457353) (lf 7305793455477668479024) (lf 33537051025429)) (node (lf 132503030833321) (lf 8855211860285916020764) (lf 132503030833321) (lf 132503030833321)) (node (lf 1098999269653364884) (lf 8191201120230085984264) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 141303419363565) (lf 7305703368091958116372) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 122606218043535) (lf 3375481) (lf 8560226106682844512324) (lf 122606218043535)) (node (lf 105016045559963) (lf 9298113863140357341214) (lf 105016045559963) (lf 105016045559963)) (node (lf 139652943757470) (lf 8117261023746805940236) (lf 139652943757470) (lf 139652943757470)) (node (lf 1693419988130267192) (lf 8117360110635189665818) (lf 1693419988130267192) (lf 1693419988130267192))))) (node (node (node (node (lf 1106053) (lf 2072701) (lf 8117504225823265783834) (lf 1106053)) (node (lf 10625756967207516209176) (lf 3539327) (lf 9445795923012080205892) (lf 10625756967207516209176)) (node (lf 35738221977645) (lf 9150593959243499175976) (lf 35738221977645) (lf 35738221977645)) (node (lf 123709890896033) (lf 6936714439023520940044) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 9961593097067773902854) (lf 70926889394241) (lf 9445732852826087604256) (lf 9961593097067773902854)) (node (lf 15503532199) (lf 116559775957036) (lf 9445732885811436437596) (lf 15503532199)) (node (lf 70922862567457) (lf 8486457139288823463994) (lf 70922862567457) (lf 70922862567457)) (node (lf 1071983720075411622) (lf 8707854071681992327180) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 18143619768329) (lf 3309861) (lf 108864805060676) (lf 18143619768329)) (node (lf 1062952877763625100) (lf 139654083887216) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1810629) (lf 8559919828922833928200) (lf 1810629) (lf 1810629)) (node (lf 15906676909) (lf 129751902421006) (lf 15906676909) (lf 15906676909))) (node (node (lf 86322065875085) (lf 3178845) (lf 122057602613296) (lf 86322065875085)) (node (lf 134702859460773) (lf 8486340029205837201436) (lf 134702859460773) (lf 134702859460773)) (node (lf 8255168603) (lf 8707800026287440527368) (lf 8255168603) (lf 8255168603)) (node (lf 9445818464107210014896) (lf 8781541973183208931348) (lf 9445818464107210014896) (lf 9445818464107210014896)))) (node (node (node (lf 4630814725) (lf 141304224719069) (lf 8560289133987883630618) (lf 4630814725)) (node (lf 1008911880453062808) (lf 116558433779736) (lf 8560280150977884684358) (lf 1008911880453062808)) (node (lf 139101174472891) (lf 8264952087519248678956) (lf 139101174472891) (lf 139101174472891)) (node (lf 1876069) (lf 130851279847436) (lf 1876069) (lf 1876069))) (node (node (lf 14161191059) (lf 141304224751809) (lf 96768029491236) (lf 14161191059)) (node (lf 89464347790445215167578120) (lf 139649654702126) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 141300197728433) (lf 9372026958916594040896) (lf 141300197728433) (lf 141300197728433)) (node (lf 66527500738601) (lf 8117261024846317568014) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 6789122479188201341064) (lf 3506485) (lf 140750776959046) (lf 6789122479188201341064)) (node (lf 131404458745999) (lf 6862900449926877265948) (lf 131404458745999) (lf 131404458745999)) (node (lf 7449731087) (lf 6936696422425988169736) (lf 7449731087) (lf 7449731087)) (node (lf 140203907735727) (lf 8117261028144852451348) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 8117414155484147122316) (lf 3424613) (lf 8117450201319434911804) (lf 8117414155484147122316)) (node (lf 1368215) (lf 9371909845535072895004) (lf 1368215) (lf 1368215)) (node (lf 12839492372788973043740) (lf 78074720927756) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 1859795) (lf 9445723839029763080212) (lf 1859795) (lf 1859795)))) (node (node (node (lf 4764852231) (lf 14093889002893577273406) (lf 8191147090228696973344) (lf 4764852231)) (node (lf 88255274414894044026257412) (lf 131951865233436) (lf 140751448047696) (lf 88255274414894044026257412)) (node (lf 9298023808194401697964) (lf 8265105209906579554348) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 128108474425541) (lf 8707709956493916209164) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 99516339626131) (lf 3547567) (lf 8781541981979301953572) (lf 99516339626131)) (node (lf 101716705222793) (lf 116561118134336) (lf 101716705222793) (lf 101716705222793)) (node (lf 1613893) (lf 8855464099248444571744) (lf 1613893) (lf 1613893)) (node (lf 136905372803241) (lf 120955809267726) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 102815008776339) (lf 3408193) (lf 129757136912476) (lf 102815008776339)) (node (lf 62126769446953) (lf 8855193845887406506012) (lf 62126769446953) (lf 62126769446953)) (node (lf 51132995510293) (lf 122054918258696) (lf 51132995510293) (lf 51132995510293)) (node (lf 62129856716849) (lf 90169885884436) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 105014166282395) (lf 3285391) (lf 8560280145480326545468) (lf 105014166282395)) (node (lf 12953526441) (lf 9372026939125384740892) (lf 12953526441) (lf 12953526441)) (node (lf 105785658228184424664186958) (lf 8117234002149041668108) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 16712114357) (lf 90170288537626) (lf 16712114357) (lf 16712114357)))) (node (node (node (lf 83572078723204) (lf 2105473) (lf 8117504229121800667168) (lf 83572078723204)) (node (lf 125905692565637) (lf 94569274638376) (lf 122060555403356) (lf 125905692565637)) (node (lf 12953575599) (lf 8855392014166615818286) (lf 12953575599) (lf 12953575599)) (node (lf 9003056068993060733092) (lf 9445624755439914237964) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 2080579607) (lf 3277077) (lf 103365904662576) (lf 2080579607)) (node (lf 33538124849165) (lf 125359358771296) (lf 33538124849165) (lf 33538124849165)) (node (lf 5436399625) (lf 9298276031209849946212) (lf 5436399625) (lf 5436399625)) (node (lf 62129722662957) (lf 7674737325460087685134) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 51131384569883) (lf 3293515) (lf 8560172052492199690288) (lf 51131384569883)) (node (lf 8855301943827497320616) (lf 6862972507520915324956) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 1761367) (lf 107761266884616) (lf 1761367) (lf 1761367)) (node (lf 132507192074449) (lf 8560081965106489327636) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 8191210140627843104918) (lf 3473785) (lf 120959433146436) (lf 8191210140627843104918)) (node (lf 104466222637210) (lf 7822194198753371848744) (lf 104466222637210) (lf 104466222637210)) (node (lf 53332690051105) (lf 9445426597056309575692) (lf 53332690051105) (lf 53332690051105)) (node (lf 141303956185273) (lf 103364428267546) (lf 141303956185273) (lf 141303956185273))))) (node (node (node (node (lf 1335431) (lf 70926889361469) (lf 9445669799132769419290) (lf 1335431)) (node (lf 106113677910169) (lf 15033172035) (lf 8191291226307494019142) (lf 106113677910169)) (node (lf 68723839311917) (lf 9150611973642008690728) (lf 68723839311917) (lf 68723839311917)) (node (lf 1013431976714698912) (lf 90169349013516) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 95668115988614) (lf 70926084087873) (lf 107763145932836) (lf 95668115988614)) (node (lf 15503581351) (lf 126455380754476) (lf 8781695136252470034526) (lf 15503581351)) (node (lf 96718788228421268288241696) (lf 8486529196882861523002) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7047274597) (lf 9445777877827245113356) (lf 7047274597) (lf 7047274597))) (node (node (lf 10330320810210796666888) (lf 3457321) (lf 122058944790596) (lf 10330320810210796666888)) (node (lf 34637904994319) (lf 6346382606463792283672) (lf 34637904994319) (lf 34637904994319)) (node (lf 1810573) (lf 7674512142180183867400) (lf 1810573) (lf 1810573)) (node (lf 69826572574827) (lf 8560280120191559106574) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 121508719730843) (lf 3162463) (lf 140749300564016) (lf 121508719730843)) (node (lf 1098981675520925860) (lf 9371783744745506291740) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 104576584825608357357961242) (lf 122054918258696) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9445818463007429755056) (lf 8191291198819703324692) (lf 9445818463007429755056) (lf 9445818463007429755056)))) (node (node (node (lf 13221568645) (lf 141304224522429) (lf 90170691190816) (lf 13221568645)) (node (lf 11208532131) (lf 86871887822876) (lf 8560289158177139441734) (lf 11208532131)) (node (lf 139100906021037) (lf 9150422824656682041388) (lf 139100906021037) (lf 139100906021037)) (node (lf 59930430971973) (lf 7674638245168773726220) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 945840594210685075) (lf 141303956119745) (lf 103365099356196) (lf 945840594210685075)) (node (lf 97318121824421) (lf 123157382692916) (lf 97318121824421) (lf 97318121824421)) (node (lf 141300197695649) (lf 8412724220483030745172) (lf 141300197695649) (lf 141300197695649)) (node (lf 7584161833) (lf 90169483231246) (lf 7584161833) (lf 7584161833))) (node (node (lf 828750302635278472) (lf 3424567) (lf 127557308317776) (lf 828750302635278472)) (node (lf 1071961176731410574) (lf 8412426952121298173980) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 1513271053890756686) (lf 7305649318299359805448) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 139654084812974) (lf 6493974571253223391252) (lf 139654084812974) (lf 139654084812974))) (node (node (lf 34636831121435) (lf 3424615) (lf 9445615774628938547260) (lf 34636831121435)) (node (lf 3825639449) (lf 9298167905236374257692) (lf 3825639449) (lf 3825639449)) (node (lf 139103322218653) (lf 7305550241306580729868) (lf 139103322218653) (lf 139103322218653)) (node (lf 8121131109) (lf 87971265249306) (lf 8121131109) (lf 8121131109)))) (node (node (node (lf 13355786375) (lf 141304358985951) (lf 7231970441589584003104) (lf 13355786375)) (node (lf 125905424130211) (lf 92369580261406) (lf 8781641085360360095824) (lf 125905424130211)) (node (lf 9298023808193998979228) (lf 9298167914032467279916) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 134706081112293) (lf 8117450174931155845132) (lf 134706081112293) (lf 134706081112293))) (node (node (lf 99516339658901) (lf 3178765) (lf 8707800041680603316260) (lf 99516339658901)) (node (lf 8560118009301034123428) (lf 136352327729216) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 125358554259588) (lf 9371981940512506298464) (lf 125358554259588) (lf 125358554259588)) (node (lf 1117020816129425576) (lf 7305703364793423233038) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 102265051635858) (lf 3178821) (lf 129757271130206) (lf 102265051635858)) (node (lf 11216124835161333661736) (lf 6420241642551826022428) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 12544308438262509879316) (lf 7231916385199915925512) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 70926084186193) (lf 108861583835156) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 105014166282383) (lf 3457393) (lf 7674737355146901635140) (lf 105014166282383)) (node (lf 16711622825) (lf 7822176178857304195102) (lf 16711622825) (lf 16711622825)) (node (lf 140202833862871) (lf 6051225687487578062860) (lf 140202833862871) (lf 140202833862871)) (node (lf 16443547861) (lf 103364428267546) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 92369178402948) (lf 70927023841345) (lf 9445669802431304302624) (lf 92369178402948)) (node (lf 8412490009117514285188) (lf 116559507521576) (lf 140752253354076) (lf 8412490009117514285188)) (node (lf 12819325087) (lf 9372080992216517935150) (lf 12819325087) (lf 12819325087)) (node (lf 61029942616135) (lf 8560226075896518934540) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 10268893331) (lf 3522841) (lf 1441840) (lf 10268893331)) (node (lf 103915728511141) (lf 138553498501216) (lf 103915728511141) (lf 103915728511141)) (node (lf 7046995977) (lf 9298276032309361573990) (lf 7046995977) (lf 7046995977)) (node (lf 13429734148749317144620) (lf 8781541969884674048014) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 33537319477261) (lf 3293521) (lf 8117459201921619902512) (lf 33537319477261)) (node (lf 1080969475564863656) (lf 8412499009715336232988) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 122609976631495) (lf 9445615746041636225032) (lf 122609976631495) (lf 122609976631495)) (node (lf 132507191877809) (lf 8560136008302017871892) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1318945) (lf 3375485) (lf 130855037943876) (lf 1318945)) (node (lf 137451705688218) (lf 7822203205952626606120) (lf 137451705688218) (lf 137451705688218)) (node (lf 70925010313297) (lf 6936696424625011425292) (lf 70925010313297) (lf 70925010313297)) (node (lf 136905574121656) (lf 7305793443383040573466) (lf 136905574121656) (lf 136905574121656)))))))
set_option maxRecDepth 524288 in
private def p37854 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1deca1dc8610e7d50e623f943790220fe2a1ac19102b550ce1ec84c2a86317d42da542f87020962a16c5090a0a27144e689fb134a2404473814b0006023aa15c13307714e5e2848505272d50a60978076a84f0c6c244835ca84b0c54550542382620ee2a10c0590145507e0f59404a83b0bcc1788e7291d3254c47454078a12501a9c9c5090a0a059c9c9490d93ae2432a0dc92906b926664fe8998924724fc4fa8923065124fe49f83aaa833005c00f940aa82f0a9403a54158c2a4fea4dfc9bf13ea2842a09c9cb25d616d2a08c8610c1a17aaa07c1830b6950360129400a81710c41c0831504f5502602c80a0a80f05fc0465405816a056a2dfc5bf15c1500e012808aa803141c9f553ff85a201ea484c7f50f7124160b393d3015a4e420e8c9d7120903ee0a6814f01f624240e853fd8c0241aa9fdc8610bd54fe601f807a907320bc41c87b8a7ef017c27553f58c8243129f9c03d00e94fc615692f8a72727144e689fb134a24044739392a7df01949f6c1e101414fae9f1808aa7d3208c17e818b27cf1c04960808ca7cb12b425f83b8a7c74b0438053e1a4ee180484153df934a24aa9eec86111854f6e0f085e8a7b313bc91953d7a57213aa9eac2dd026601ea9e9c081005a05e404453d180f201dc1ee813aa79f076c0ef83b8a79b00b404793cba5821bfa9e4c9a513994f1e02484dea78b04242c3534989024d229e1c0b500454f061ef82e4a77f201443d872710a94ef606f93bb87a60e82385c70b04ea0c429dcc1a9034615ba9dbcdfd02ea41524bcc9790a194ed6474895313014ece23f83f6a76311ec26253af8bfe440246ec9ed11b94dae3d687fc94174dac50553ad93fa271a9d5c3e125c94ea623d88af09954e9e2d49194a74b06047f753a3828a0fa29d0c3b1075a07ca9cfca0d14154e761ef87faa73716640e7814aa7330ed42655397815a052a9cad38d01154e4e0448003029525864fe8960a723052c9c7d2c511bd4e36474895312d14e2e4cf89fb12f5256e4ad895d141124ce4fa8932a71303141c44947941a251a9c3c48306714e160ba8f3087fb10ec1fe4d2582ea34929c1c7d907ae111c137839e8cab19543dc538187be4d129bfc6d50ff54d661e09358a6fb0a4c1a1537b87be1f4436b87faa6f3121439e537787ae11ec1b984c4931b1f0495d87ef26d62632988c667050124261d5931112114dd60c58f7e927306246f748d791ae24e29b9c80f10d94dc64f889879406261a701ce031c0213bc7025361a6c2048a9b7c447079e4db63ee83a0a6d728344f75369a6ba0aea48fc9e1123d4d9e6fd8e3126cb05ac6f0536392b227ce4fa89f2a6c323544fc535f8fde4d7648f89e113ed4d6e1e783a0a6b31fbc1c381f9926227c20fac1f5076a07e29abc1711bb94d5647089fd12154d4e3ec87070ce21ecc4224f2f9e5e05d47be53518fba21229a7d02f1d2a059c84748fb93ea23ea4e0c9e113814d363eb83d50ff5278e47c812091b323644f187aa867f0cfc47c534b8c5e1a4a498ca0312614d2640988709277236449d83aaa68f256448ec9f5123926ee50689baa68b1f443fd49df93c2277a795c1811e554d0e40787b8a6831f841d1533f890a21cc99ec32d07714cee08883b891fb05d40b38f4691ab235447e533990261ee299bd09b220e0bec71350f785fa43da99ac46b266720241f3433f941a263219ec33d07660cfa998c1a5046d4cbe07f813ca65b041409e532b847e0a8a47bc9d711ed15c62a58570a653075c427c1d30771212e42787ad10950ff640883fca64f0414605c54b0b0d30263e993088cf71ecc3394675853618cc34844cd8f5a1ed42b741418cea1ebc33d413982820ec409c44c9899a0eb42644c079816301c4418c08a64b0f7c3ea87fea64732c4672889b19d14c866598d0310fe341298fcc43110a318298ec8b1263711ec438531987ba0b924e1c3d9043e04fa25ec4bd09560ee2469c8d313854c5e4e4896393da258a98ac3d705ca4c4e1d984c4982f0f6c4004b27964e4c1c60b531193ea24fa987c3df10014c361eb83dd046915d62c383b510e115b62b687b10ae94c2e3d687b50ad5249650989e112490b9e082813e85c30b841d782e6a6130f7c3ff530787c22002982c3e10ffd4c0e14f93018c5e1a4297fc7d30ff14bf608685e5090e4bee2c387b510e14be601782ed01164bde1ad92f591c227f449452f38142028c03c8077021a120c1ee92b8a5e318fc37f52ef82323ec2976c8e525d7275c4cd4917934a245a974c32301314b9e41187028117020404552e58fa21ff204cc08301314b8e01b82ad0c860952970c01f00364b7e16d8078a5bb0f7416f496b93f625aa96dc01f003601e296cc74d0dfd24be1d5892f141a24ea96bc4f324654b561668078a5a7007c968c68709d54b3e31f928ca59b015c04c52cb85aa01e2964c8df11d727ec47552c7825a0ee2962c9fb12014b0e48189fd11d94b064e689a511cd245647189ed12294afe2d487c7105126b64d789aca57b118c20283e6a57715142bc40dd81a2037401152b9852e0ee295bc48110260fea95ac25f04e2008a4dac5450f9613642bd8653131a28344da52b387b2089409d52b1a56233ec3598c22a5631a6c3508c28a55f0a5c34852ad8d3618a432652ab820a161a163c2d9058e0ee2954c6290d014a9e12d82690045) (ReplayFast.packedGroup 6 0x496473e926510465032247d12b022e014447a85250b7e03ec1a2850912024974740808d11ce2694495895106ba0d7c18d82a50556029c86f8017003e018c030940b103e49cc9f2848e920344ac08b805111ea149407d83450a0e41d448048f58a4a16fc07d852d0a1223d473e9265281a023440b881d11ce49a44d2861912560d741af831b0566029c931806300c21dd49f288c910c6513a47ac5250b7e504447a851709e647c247ac52501f60d1428388f51203503438089c7139627f44eb8929129e0d741af831b054a0aac05394191c3923d6292881d1245014608b9409225614942df80fb0a12141c02888f51a1e36449f48d9691eb44ac08b85bf0a4a03eca0480510a5a14242838f092256045c2df852501f6502402884950912123c8a0811722561494a0688dba8a63a12247c525102e123c41192730c2a2184464877509f249aa247c52524c2185443088c90eea13e492d4051892a14b429280511b2650446cd40fb85e64502028c48b091e1254244852d0a4a14244e68e7d24ca49a4a0680250c32023440b840911be238447189fb13fa27b448088db11ea014480c81950b8a056c1188553015202d408980c91f3d0146292852d00a207fc29885090a0a03ec0a782a9015a01bc6228f9e939b125429294111247145c27991f48b7f14bc29685251d06499c0f0892302c605cc0c285be9247141c292852f24e20bcc741852d24ce0784a048d99004a022c47389a5139a1bfc31b88e313da23d447089fd11b6237c4fd89011256503428493e924be0d14491835d06be0c6c15282ab014e51348704e5b8a961ee2491c52d0a5e1494933860f00a207fc29885090a0a122424784090916106c49180fb029e0aa4056806f1f46311608981a50461248e80e819502b608c42df80a90226031a485c7751245045e895811712152796a09870092471fdc462490b8a4a471a1e4c9e50f55045e895852d0a4a44f48958c45079244ac72d9069280e14940f5811702d2060c80b4117a80e07ac0dd82f30a4a141ca138701138a271c4e589fb13fa275c480890b1252253c2498431085a14bc298852506ba0d7c107831b2842045c8008d30822f0ef4235828b022e248aa13c8232275501e292940702c605a40bd81832837405ca028f9ca80f0bcc29785250a0e14148a190750e02272c4eb899b227616d430191450be24fea83ac82320e941ee00f827ea0eb1494926501f803e09ea7a1c01d0141396e72d912a9e13496473e93e924c93bc64608b6e9d773e94a02901e8b7f4074a028fa2879344ac1e4851f0b7d396e29290748b7f17c42988525068a3c2430684c91cb637047858ebb1e1e05fc2498a4b103a16fa72dc5f11e1218342928ef109263d0c74082f102fe396ca034f438a4a14bc2f88f090c1a3bc42498531068a141c179907b037607ac7a1881d0e02271c4e689fd134a242c473940728a24e4e0b48deaa0f7132483d816302fe05a40bd907d9bd650146e9507b862a16f45b24f098a6214b42928e7d24ca3c1c83c82f502fe124c7848e5b91ce23844d289fd1256242c1ae8213063606ec05243c9a256396c1e450698a4a14c47694c458a4a45021e4c51f0a6214942838c45079237047858ebb1e1e0bd440e93e3280d311629685250a0e39f4934926505ea20749f18f08879314bc29885251de2124c6228e8105e2501c47389a512560d7418d80a5037607ac1e4901a988b124c29785310a4a141c1798c45037607ac7a1881d0e0227144e389cb139a27ec4fe89d7134a2404494894f11ce501c1af835d1bd605a4800c28b0a5e14c42848505085a10c41de846b029602c44914f439d0a0f2480f4c4585e6124c1a2852f0a4a141c05285eb0636311440e8701138e27f4a0d4c458992311493a4ef18a0e41ec83f8e0505e6207438089cd134a239c778816302e606147e2941f1e853bc6284808c9cb744ac2928e5b22810f260b484930a121414178940711ce237c47089a513f627f4495890112160d741af814b029a083c145846b01620f244914e5b8a3e141c1798e5b0e0227344d288e7225614c42928f091de23704a038eba9e1314b42928e7d280e41e2778d12b05e6141c72d8701139a26944738ef10a4a50440dd81eb1e12501c7164f099c0a3f140b9942c9de314bc292907d280e3a0a72dc51f2256205c179852f0a6214b429285090a2e396c7838dc11e1a3aec778886102fe0234a2f88e71e1226943ba892b284d396e40b852d0a4a493c28b852f0a4a0d148008e831cb651ac3ba84f11cfd400628b852f0a4a0d148a1941128d606ec0f5877505e61494283947320d240048f78493280e4e4c47386ff134a24ac35c835ea8e70bcc28380310116239c4d289cd25e244faa35c86128d551c608093d0a8df26644be546d938e27f44be546b9192230c1ed84c303e217aaa13c8c9284e1cfaa34c31b06b9519e0ec9404a8cb0ed426149c38202270aa31c8e528c3243410b545f8a12141c01892f12582023aa2ec9ed11e9516e48089fb12bd263e4fa898ea8b30a4c19d545787c20ee2a2ac059007201e2487c953121d514e0f09414a8a3124c109544fa7ca0ee43fb88cca89b005c00f831504fd512e1c983b8a893511c9128533243d511e29485272481311639b83151889511643585eaa88700f409a82d100fd51063d787b3109950fe3bd9136a87b)) (q (ReplayFast.packedGroup 6 0x25aa47c0ad0295523640d87610e09522e37885b6a8b7516ca135489803a01da273c68709cd521e40d87610e0152164cb85b2a90741f403a53178dfe4c5ca135481809e4ba2a3fc175011951f62608234a8f74b4400b84dea8f3063ca0254778f6a1622a3ac2db06f9255e4a48956a8e71d0c2f6867d28d715dc271545f80ca0c6c0535453847e008a0a6c593029951462b387b8942f253450b544d830e00b404754498e02511e28585b49f8b063c7e2542d8cba19bc3dc54278aae136aa11c8611191506e09689e8a83319f42714131808a04c2a09c6650e5d503601f940b80be01e2a03d2c50b26501c0a5414fa58a164c0a79407802624f29fdc593015a053a9f3c67d10a21cb29eac025011126fe09789bea79b0ccc05153c58d0e1cf29dfc59913a14e6e0278096a37f46fc03a539385ea500a9c8c12928454d6619980a48497092c46752f3809e0262954c065014d3f1605a80ec9437022c0008098941b17ac501c81309020fe2500c323259927f60e789af13f7002c04b49f5804203aa4f6c6e506461cc24f5c06525a127a616282d70771279e03280a0851f013c46f88eb01310a26147828906b5278602c92f2920b021448249d781024f324e8c02d255126e61798d92936f1f0c9ac49b380764f524d7c085273523f60b688fc89b7133c26d44e389a2138a0a4c0850291053e042814e829b02140a6414b810a052a04dc083013502560418094813b020c04e40978106025a044c08101110236040808c811f020404749a59f8a25762929446929b25744a648ff92ba23fa49fc9f5127d26264fa89b692a727d44c448f392a623ca4a1c9fd1285244e4fe89128b3f26bc2cf4991935e26424c5c9af1315241e4d78906847b278411e499f93c226e24b7c9e112dd0f2650183c8932b280c500494994062522490ca0d124118b64d2862c930b269450d4951934a25424b8c9d712e100564f68014927b27ec49e48cf93f6233a4c1c9fb13a125de4fd899e8f5727ac3d5497593d21eaa4b9c9e70f5518b64d9862c8b3f26542cf4549930a15224b8c9830a9114364ba850c928725cc286494192ee143249ec9710a190eae4a183aa922325041d548d1927a0eaa11ec911047900564688014919f233c00a52cd8a62020c966537f88e24efa9bdc54f27894dde1ef937e981322bc9bb48b391664dea36ac6d51811268e4eb89a2a55302040b680ad2722023a939c68f054504c61dc8131072603aa935c6850f71276619583b88ccb26944ec46578cae19943dc526590a61cc292ec60f27b5092612480c6a3e30c6c39751bf897641f2870c04504fd41f602d907ca13b12a4198837ca0fb01741dc50758dca1cc2834c01d00e9406e17d909c80ff0b6c03ec07d002e01fa142c2d3077109f6142801b04f940660318335014540060f283b89f8b5124296852f24cd3e7e0da8a4285bb0b741dc4e059c0a05fc9c94e059c0a05cc7e24f09936225161d5895d1289240e4fe89029d773aec0bb81831f893aee83b8169202d3ade01080f09d5b0f5c2614ea393e61fa26f8c6e30dc218bc34b4ddd8fe62332687c1eb1a1d36666cb8dff1bca05ac7294d979b2e059c0c08ff89b2f418c0ba8fc09b270bd471448e193fa23826c8c2f5222934c624d91d29a3f46dc40d91be9337266c0bb81891d45266e756816f1d6d25964cd89d712c9343e7a1815a98d731ac74981771be131ae0b9818b205931164118700985b0094159808b25ea0d7a60ccc2d1832220c61849e58aae3eba4e6d2f506b9272e18a8c6a938f01644dfc03b00e9123e23c848f03f5253e1ec892da8ca04da495c4c914950fee23f83fa925324a40bf8169030637ba494c929031605dc6ee49299c1205cc7e449238a0e141441189e491b7207c8ab470b95c62b644418ade8b7f029439b85ea8a13180c2da448f8762130a08bc61127f503ee249835c80a344ac29291c7225614c42928f03022e44ac2968525091e44ac2968525281244f46a8912b0a4a14bc8a185092256149407d8051022e029418d851f0a0e0d7449489fd138e4504380881d10465054930450980a2045c050801d286a029419b912b0a4a03ec03080630a5e14b424a870b091612541fb831b068a141c28485bf0e011c2ea2992728b7f125424489c713fa24a41ad82b3228a44fc1dc861510c21dd43fb88ca8a13102420d8a93159e2ae418887370e6a099c3858ad5159a29ec56588590d420a344df92a880a3045c895852d0a4a0144247c1e12279014689581170b7e14b4292940900a2058c284848f1a1e05cc0c28d31280a347a284c1630a1239ec0bb818920f914260b18173030a062ca0d448f891e058c2848e7d02e6061480c94051f3d1426491860f2822511446d85089247058c7408173030a406ca028fa091b703ec283881d0e0250344e788db1203254c49648f5846608bc1ec84c491b7058c07d834506ba0d7c18d82a50556029c70e801d002e007c031806102b60ee46f5831502de09ec1c98dd28a13058c7428173030a3aea247d409092a123c6878d931b36062ca088d90891f108424a80fb0a12123c46d940d03164972284ce7d281a4992247d4111d0a50349394051822e502489585250b7e03ec29685090a0e01446878d931b2e123c9f48d90891f502428485072822366c40e93e680a301448958525022e03ec29688f5091e) (q (ReplayFast.packedGroup 6 0x30ea8b6c2f121ee441a72bce5705d745b41754e579cae43dc7134e579cae39226eed22f23fa13bc9294837906e3772b04c1a908b5384eb028e131c6a581e17b90aa9c27581417c82fd1c255816b028c491872100c6205605ac0a30ec2078c34ac0b102420d8c32ac03580490d960389fa4782b00c4f309ee47b2affd1fd245e13cc6d155fd81fa263285dc0e7217557ee08180ff004557b6018808aabd72a0c35e8b049aeb57acaf68d74abf306a4afbc83f0b8945b617a8e5693fb4b14475853513f9430e0848022a1771f8c1d14e579cae45b417b90ba9caf0bc417690c285d757a472b82eb1c49388e71186491d3957d64029587105257ce4ca8a0e840b11941a6828b040957c6295809aabdf015c298809cabdb13fc27c91deabd713ec27a85011ae557a617a82ef05e6385aa9ec7c32a79235e46b8a08abcf1aac5e655e5928e27fa352c6a50d761afc61155e382e60232af0c06709d5577e02280eaabbb02cc07555db82de471aaecd5d92bb613e46c755dba436576627a85011b05504e022941301d9575e27d84f523c15756aea95d70d7e1ac460f55d7abaa30a435c8cf4abab1aec36086b51839574e46f808aaba31b94294893cab9f1d8c29f5491809e524446f55cd8dfe18dc26f55cb85ea1d34380550582265412ae4c1750b26052aae3c1872b52571697685b2ab8716342938942ab83120c19d410b8216040403b55bf806255c29f1d3e3011d56f625a837aab7706540ad55b983b217a2adbd07d00f1534601f9540a92f164ca4b496592ca16daa5ac12f007612a425a84bb29a241f405994b4ab6b075405055b383aa5022ad8c32b258d56be9da853eab5b04ccad5c38f01d556a601681870111569e0ba95a580620222ad1c4cf0062155c0c3808911be238c472893d12c64baca45d48b09b508161e18204a6d721cc43683ad26d556863df87e8a68f13bc2798d8e93630a7c34848ff91fe26c298ec5df263a1ed495544a180460a641dc420585764d1c250412581ee0814092559f87c204faacec47110a9566e00b801f0505566619b81df0149565e02f92d0a64b1b5499284deab2b232c46487d12611564e01786412acd564640788a71089563e40683e8ab1b1f1c2d78828ab1707f4ac4c0650145561e40288548aeb1eb43d885df0ae9561622893bca6c722441e387ed26c6127aac1c80f10e150c62c69430ab0300bcabfc2fb011555f60008088aaf721843a0491b9292246aabcc48710e955de1288387056a55d648f8934aa6b54d4a0254c18ef25302a28c56928a155ce012957183020222286c50d25d616c2a33c18f28cd55be9b7827caadb13041bf556b91e62602ab4d3ad0dfd559e37f9565a582022a9acc1e126b1558e0f085eaaac300b4045555f91d6249aaaec13327fd556e29a81c70135556634583b8aaaf0f4c09d555591d65522aa3c7e12a8d504e05983b89283504c4a054cda99a1762aa9c2ef0dca5534a96555193b207be0f780a0aa9f002c037554da7922502aa5c0370c92136aaa4c0570a62025aaa3c275073d55162ec857709d1550e191809aa873057ca1c815aaa83017c27589e109d14ba629b92e8aa7f206c30185b8aa7b0f043f5553b876e0ceaa9cc0ad2a1d54de409848110dd54d623f815eaa6707aca0455318a9615baa5dc903297551c6a388076aa5f06f49cd4633853618cc122552d8c924b62a95c8e9011d4b6637292d885bb0b2416e55298a6624f24ecc0a113b2028aa93c335066e0ee2a92c1ef03e20ee24ecc48313b1548e01e805925a954862a78588a94f17dca53551f80160322a8ec31b0145546e0cd9519816a057aa8bc0b72a2b15fc2a8551384ca008a3d5c94d0f55544611f83b8aa1f07042cc814aaa1b12241bb42498492233aa85c06100c60ee2800c1e92001262e4c58974aa13280c2f741d18b2606f40e8814aaa0f04cc83e550581520322a81c01f050154062c08550a9ff06ec04b54fd807a01daa7dc12b077153e603483b8a9ef14d4a7b5397a72e025aa7bc1c7012d53d623f83f8a9e7015c29881bd02ce53c604b92c9011153be1e9813ea9db17d42d854eba71a509a47bc8f711c953a6176808aa9cf0c8ca71424b84960332a62c7d7298927460e789d0a9ab535496654e587ae0b7aa71c535039e026aa70c0b501d6537e12e8022a9bb03ac3f180ec87f720441fd54db83c25022a6cd019279e5022a6bc3d1073d535647694d391c2022aa68c0eb01da1f8c1cf49af815a05b44d7542f8aa61364a1780eea99f23a44bc54cd92862682a65c6910f6e161aa64c76d278952f629a94bca98f09043428634a98b0f543fe54c3816e1542870c02104fd03d687083a081df03d400c80eea9834d64199901903be076c9e782c709760df2a5fc16d291d52f60e78096a97726842ec54b9a5ee023aa5bc03f293152d64f48074a96720d43dc51bf860646faa58c1bb091208d2a57c8df011d52b646688cb101e21d232fc481102621d232ac65f0ca952ae45288489383270448854a9814201841dc54818a6e52028dfc03d0ee60b341bc909d06fe0cb496391bea94f16342d952c7826a4b1aa52c5830221528e4b494a191d20222a4fc8df011152763ed8848a8b7516ca4b549b80860c040485317806a4c5aa4cc05f00ed525e0568171029552561dc9493820e042c011549191d6025a0e8c1d111de) (ReplayFast.packedGroup 6 0x5c49fd5707888e5c1abc7c8b5275542ee1e990baab0b1f74ac253778fa64ddabc6cb1b15c6224458e578b896a0dfa965c03d259503d607a827caf13017c96a5787820207eabc2c2212b750d0623b8340af071ec43fe57818e9a1cbabbfc2d500f95df62c685d8aef7017ca1447298e52176abbcc7270bb54e2e2c685f30e421ca4b3d938b0bb55dde3908098aed30114bb457758aa63f12b51c1050b025a8abb9c03b00ed5dc69c880ea9f8b00ec0978fc4a6f34de439d56fd807a5bf2b7dc07f0f220b6cb7d8542aedf075c2548232aedb18bc36492aead1b0114b4654eb806253acad4576b8bfe14fabb4c3952e564e44aef57678cd24f1abb2c5572a955d8e0cd9404aec323dc063552d85de54b2bafc19307de075c0ac541baebe01dca0d8078aebf017402d92c713d201f2baec1d90326056abadc5f72eb31634ae35757933a23a4ad45429807650a296ac03d25a95d56a0495c128415d4e19192f8aea30f843fe574f8ec60bd4ba6d6b1276a5afaba5c03f25bd5d26b4983b8ae8f016401c810ba842042ca0457458a662502ba1c0d300455d0608484eca8975caca25573f809e53da46cc58d0b6920a646c89ff105154e60b295388a5b13442c6852d12795cf62c685b6ae7714d4aa2569d838e14d42fb858d2d395ce60ae8161016a06e2b9bc535012d5cd63c88542aa531634a9457338dca1d1c37f573180b24f32b97c2ed011d54f610f96308f8711bc40683e7142e21520fcc7c303f254f2b96c0b502b15cae0349452ae5319dc28c8672ae4f041409d4fc19f82073c8325725901220a2b91c7c510121bd44134d9992523662b90c7e301ce4eeab8fc41f2e3b1bec413571b8f7e1adcb8cc3cb0fd55c5e1e69618ae2b0f2c35e87f0adbf11bcb6f5713821a07f2b88d2c101195c3e50289f30fd95c3644d919eae1711f419c495b8f7a1af43f5449f878e1ef42048809093e256c41357098dae4c3a3e1c7c3070d5c1e1e797058fba0e7ab81c8b707b64b92b80c0df02755bfe06f81aeac9f1f0cb2756fd859a09fab7dc22b06fd5be62428872adef201442b56f588b25bce23e83feade311f439f5491a9224f52b77c99513e123c629b88f0addb1e043fe54e3aad6538aabfc0312afe4e34aa54915922a095a9b1c7bd26c54e3e24295828297164c0a5938f01195bae4068856add3071c81156e787a21f8413783a2adcb43fc178910eadc745cc27d9198adbf20342e78856927f1f5cb6f405580a6015449f56e187aa0e82b6fc3d50ffd5b761ea87d7073d5b6eb6d8fc702ea4202b6dc16703024082b6ccff702ce4182b6bc17f1f8d5b56208910eada71ecc33856d1ada2059c0b68f44ada33cd40bc8fc6ad9f05b47f356cd923a0ad2b65c39521c55b263da886e83835b2475e81c11e255b260e781bd21055b1e17a914ca7630f6c45693b0925b0f64112892ca8e307547a194348217120c03b8079021651c4099829307715b163ea9304ad8721940f185eaad834c1c987807cad3b5a742ec49a791e6269a224c44909915afe0c0808cad7b00f41c682d104f55aee2f885eaad7300e4b4756b786b60f0c1ae51bba3760bc473156b585e2062c04654e9805e53a2421c8430f715ace15582ed06bd588629a9620aabf557c1ad56b18c0214fab57c82d0f715ab634e8a88873b0f4c1ce555d807a5572b55c245004523c64788098ad5351bc2da56a786665622b52c0530386025ab51d4dd0ad603b283dc01720f523c647886650e615a8600f867509d55a7e3608a84ad3b269c4798096ad3706ec08985f104695a661919697a5ee0232b4ac1a7060a0242b49c0b903a6056ab48c3d107395a3e0d38090ad1b0e5413d568b8332507ab44c1a30972117ab43c2c1047e09eab42c0b3025603c20a5c17502955a0e166837ead0319ac32d87b8acff56bcad4567d843a279ab3dc5f32cf3149c29f5677897212d43ce520f8a52149c9075675807e137ab39c8230dca4f8ab38c3d301ce04f2b37c28d0c511a0e010823f026118a63148682acdb112c425566b8a521d2c29f56699422215ab33c27f04fa09041cb87b8accb164c0b5814aaa8b16344bb88eb0bee53dc0e3804d2a89598e17a808aacc3141c17d86feacbf0bd4a00565d814208d4030806327c9596e0868586acb3198c38d565789d204149e85655830252862da94a11339594e2bf80bd0aa159463ed856ea57720f438d47a5895e0b2c1bf4563ab8a02322aec5630f4a1572093c0fd2575047e09383a9023d593e1e087eca9f3019ca7c564d87ba04dab25c9fd11bd5926a40928eac8f04042f45645a88a1a5ab21c7910dc559060b989fcac7f008400d80f09d6f011475b8282ac7b4d7c15a563b8d6a1fba2afc5450abd55d6aba838aac730fe40af5633a4a658cc8fe563782ce5692b1ac06509d158ce27e8da2ac630f64263562f820a1622b16c3b5075a04fab15c0172a0553d60af94f502b558a602280f12c4f00841405625880a2aeab11ca2d148e03145265621839e4e6ab0fc2f7011d587652684d914a5586e57284d915ed58663e087ec8b7716ec3ed8844ac2f178cb0ac48710e5584e275858881cb039406a8022ac2314f454d560f883a108c2088c80986730ccb068b6108062d92b06cc33080e103461a560785fa581ab05d16305fa444a61dc6870e7a0ce4032858709d930ce5b18c330832)))) (q (q (ReplayFast.packedGroup 6 0x4f7c17a81790b3e0324106811b022a0d741af8321063a605a2cfc0af015a167ac45c2ed21a962261e783b8a1370bec84d58878d9a1e62c41d3d31eb500d6324859300695d1604285992e895a3e021968eab8301942759589053e57024f0c9e122715f0629997c0b0ff02dc2b5587b8c1e5112aa9c1e1014d36c639b87390db527864f08e2f09fa13bc6d8917d1ac2550601c95409b6313bc27e84d7310661fcc438039008661ecb198d331b6236946cf95531a81621e27e84ef30fe620c26b84cf28e2147cc4387633112360c6998db11b4a367c032958909d602142cc86e5063619f44a0588980b250a4aa084cf245648a4918900d1f1a17ccc16899730f1621eb1995411bb96216372872eb10713bc27d84fd310200e4c3858819b4227ac6c1587fa9b64fbc6c1587da6160ffac3dc01903aa50d2c3cc5930aae05c42d95877872603bac3ac7b530e716242f7587180b24064acc986fa58e01dac36d4db22bd61ae0a08b049b6314a429397c527de36c2b47c30b2d1d61a617988230e09619e2a985c4b0cb13ac4f3868b03be076cc31c2dd2f8d61862cc894313a524261dc828512121b6ac2fc82302ee16d2c2ec1d52b75616eb9083a10fba17129e7d58913ce077c9e784a1053e61669bd84ecb0af00f409a93feb0ab0a4c16f585388ee1312c28c6e52a51613e24a907eb09b205c2e2584b8a964aac07558498042577a297c6e50a5e24f2c23c8c10991512e23d887292eb0114a25459f8b3e25d2c22c68f09d9610e2ab9080b08302d40fb42e7a6f603cc07683d305cd60fea8a87b8b07b19f4275582580866092c16c085305960ee3728700a8930bcc4118183289160e64338814b06f0a0401080f2b06b008414158338bc21892c18c8510e8503ee18d80fab02704ccc09582f847e0a02c16c5932ba154ee1da953ab0574f2438258298172008ac13c649216d609618581aab04718048d05821a8ba031ac0fc757251d06ae0d58090b03b00ec09580b301d9606e16882c1077160660cc815e8857125440e842ab02f24ec48c82b8b02b04041dc58138726577a07dc2f301f546be3ad874b235d4a863ab8767254155662fd93e0936726ccaac84eab02311f419d51f18a521b948f892a8b01f0d74a2fc1bb28bd6036010827aa897066cbb180b501e607940f4944a988b0bcc6224f4383d63d0c0b0580b89b216dac04d37b0045523e0b2948eb00f164cc04532ba46254b48674d81863656224f0c4d713c24cacc039601268e3602c04c16b0b65601eba39806aaa702142cc9552b00f4cac73c5553899e554aa42c58d0bee05f42ab9484850b0b0c14256bbad62501c4bd47318dca25f44e9966b2d761cc2c02c0b902c1600e2778e6aad772144b5d532b89de13f44f08d832e8e13bc4f08e6a8d131a249955801a7921c0a468c94911a15ffe05a81992bbd53362c685f729995f0604297c0aff70e5409d49e1aff62782bfec64905de1bfabfdc06509d61a2c4f595c193ce5704ac457f9afea5fde89f84f122515fd627d922189de48b24f0c9e12fea5fdcba38d959b2a13c427f8d809b2b48842798d94afef39fc2788e68afeb13f427d84ef1b125d1c73849e180ca13a427597f51c5a27846c757f589fa13ec6d0806509d613a44f08e8aafe7363cbf8c4fd2fd5249e4c18926afdf13ec74557ed9aa25fae27d8d58afd3180c24b82129f930cbc052847906f53cae47e8f2b02f2061c7e44f2b91fa3cac79b551384f2544abf3c27d26de0dfa870c01921c15f96165839304f95f8e5818b050d462c1abf0c17f031641dabefc1b92fbb5e7c0da57d9806205d4bec97dba5da023a0f7c06103dd5f662c981750b695f5e1ca81a32fab12d422f57d3876e018c4ec57d1865e02928eac06513ce076c4ec503383aa05727fecffd02e6062c8194ffd9ffa05d48ed4d9782c605fc0bc8d9723aa507c7be4f41afa2062c0c38f40afa3418c0c28f46af9f152c2b557cd865e077c04f57cbaf8601f2be4d589065e0cacbe197c7a58e01f2be2c5290a4a36324e3c12f138d425e2f985ff212d3d2684781871e915f0eac4832f13ce016416b84eb09d2043495c54a78302529abe0c5991279363e92884ff1b1d5efe3c29658af7b016401d92deaf7713642dc57b98c0217ec8a957b78a523ebabdac1070202577a7ded04102ea3ef2bd9c5fb0c0a4a5abd8c1eb01415ebe01e9540af5b02d40cc8045072a03cabd5c059285159e62fd9678af532384bd3c97d2cf55e96ad78088af47078405257a1871a09f2bcfc0b502c15e763f0839eaf37115c0c983feaf335e5c27654a9a79e52a2bcbc10d07715e5622b815308bd49962999264af27040409d571f872a09f2b51d3b52d614e2e283938aace70424b51545b85fa59ca0e8c16b03a1278601c89e0806b00d4a2d54e1808a53820a7c085029d501e0429406ac1f1f14b8f4a1b8a56286a0a5c1750295127e448849eac1b583cb0649d18b322742ac9c2fb2b2527b63a689eca7d302049f441f9878207e2b61c6152d85256e446895aac771efcb1d55e385fa578a8b6c40122d943de17a90f6ab5b00ecad6501b85fa406aa52c067294918b626a862c8a93134c2a4497189a625c2a13c035284d54f623c953cad0b00ecb425687807a5a1ab75c46f2dd559be350966eabf31864afc559f820a567aac7c46f2b1d5e460ec9414a7f7) (ReplayFast.packedGroup 6 0x272417d92f109f65fdcbc490daa5e35ebc51cd22100be4b5487349c9a2520274beb947d09f618fc51c877d0e8a5ebc01897f724aa017c372942925aa4bc47cd90db139252bc4eb948b12c649340b184db2a56619aa3eca390efa5ebc910805f25aa62dc928803101164b04c5c4a39947213ec31f84c12f5e628cbfb90db00be50a47cd948b28fa04b409a95ef2b2a27a4431848724aa08cc37287472fe157bebd7863f21b6522c7cd86ed09ae0504260837f06fa575499e930524aa62c43e886e50e8e5fc4af7548b9f3600c426786150c32493c92698b50a6a51340c38557291528e637684d72f5e628c0a08a39025e62dcbe28619044e294c7d5818724f15f16bd798a3316e1bb426b814124a22c1429e8af694735ebc51c9221a4425fda51cd7af314662dc03e82a50dda135c0a0805f285251f430c856d1471522ea4598aa947300c404588e714722b9c8738fab122e5f12a3ec05f00fa0b5c16284c12b2a62bca3e58b9b14e4a2ac5bc64921cd62be24398adaf2e13a2c51c03d059a01e4c4dc05f2ff15fc60b189d6afaf0274bd78f1509f63c0a894d129013a5f5aab2c0312ac954ae40b883f0e06471c4e781852a555f1ebe38236abdf57bc2e257d7af5e363a99ed09d26795f1e0808232af5f1e4cb3055efad8a23329dfc2ff2fad44a604e97f092d3106c548409d898200c404384d70f1e628cc4d82db28ea0dfc18d82e9277e5ebcc5698af0c925f1c03e812f3162186441b98b712ce257c4b493c911d623a4047914302c61b9429b82330e0606ec40b95ef013a1714026857109d244a2c5bc6ed2a96154cafc8316b16319241748031099e49543728537316262d6aa598b3a49a155c7cd58b1b15644eabe3c4c10f1e0b6ca3a909d065a5f1ac57d7af21b562b6bd78f03277f1304c4d878f05b60dfc17494750636628c0188ed50a56022c47388df11c64f2448b88eb12c60264006804d21461924aa582570aa650a431698a7277e3ebcafc838523a118b6acb862cb15702044b3895f12d24f2449e88e90e06169c04758978f1e1a1cc4b95e1312a0b1a380c6e50e961c02c54cd411b4a1924c53c6e50e961bfac51c78f059e628c30c8543313600f4a0598a58c5a44e2c4bc78f312d628e167878f0982021cc4d803d28ea5a0c03e80792cc2502c17482ff025e007402e98a3068611f4241862d238e058480a81b7046644ec2f888232fb16286c508f02b1471e3cc4d803d098251d4198941ab14313bc77c589bb136354ac4fc3af06854cc60979330b13b0bfc1bf545b8316516ac4dd7af2ffd6266c4087d90dc5625e34392d10dc2578403487f70772625619888630e81620637186e10c5e19e2bffc4fd22715ebe3c796618c36150a04ac31b03760252ab3c29d094152be01881870aae4c5ca45944ca91f0604284548b8a16239497588e312c6522a284c81b0a114f3e278928aa77f3ebca13927ca657122410b4ddd8076042a694c3952ffd042e02c810a93c3355cbe08d2891b31d2c372956681f703ec87f45858b0a1ec42a5981d2d0a068c1cf473182da5f04a57459d80b2615c01e94db279d0c7633e86de847717dc46c40fba272278401884d7099e03ecc498699063a13f4277859d1bba1d8c17a96630e62239c47093c912fa4cac11d806509d614ec33e948f2a5a36949429409285206ec0ea8faf277e40a2a47d0eb0b9243926eecddd2c6643a403294db281250a41769283037607547d693bf204d51a617682f521d10c76c49869901f6278401884d7099e13f42779469291e1d8c17a873129b2369418e8d9f0a520194275867d0b91536602c92ca8e6300c4b3188e10ec6536c0f08da5063a4aa4294831b0e61523e6ee97af2c6551a634c9881022b0164c2b94d881f7411c4f0914d312603ec08a423bacd614fc87586492cc10456018966311ce4f242ce82f5022a54b48514115a1d6192408a40fb93c245343b180312cc623844be967922922784c49914d0b3a00c4b3188e112fa03ecb35914e81f718048a386050be22784c49914d0b3a18b403284e90b0613ac33e87630062598c27e88e70cca03ec11d8d819b020c8211dc065252636947d789b303e221942f54115a5b2453a07dc60113c2624c8a6859d0c5a091c3b180312cc623844be967909fa238c4b188df258a239c9ef93c905ea1a6404084cf01f6136c3228639229e0454ae840fb847617c42a984d925b21bfc382850b102e523c2e280fb205118b6277912a8b3b13bc4f5912a81f707ac0cf92a901f6474211dc1bb040e51a49544149815a1994a4781490a16167439696eb141e0f2411d862cb12713ec8a5541f8336507ac48d2890c8643a2afbc1ad2bed623e26b8ddcb11b1b943a392f0b10b12e40c98230b08302ccc20443788ea10dca1b5817834a1712be2c0c504b1554e0c3881b27c541d612080228b2f1bac2cb893c9b1b1adc5e249bd853e1a522e4c6e50e96020404588e711be238433295d112fa1cb42e4853e8c53282c42a459b871a0f8a18ec0312cc623844be88e70cca4f2446f82f50102133cbe28d8d0a7e1b94ae892d90be21c0440386450c72168c6c2859b1b0e17242ca90750e5a0f2418e89bd0c51166e37281e10e6217ac18d831d10a2554c396801d0c5261744de8d2f0b360f2297bd2f72cc50c862949884822b1b94b3188e72792572c40388e328ba)) (q (ReplayFast.packedGroup 6 0x164a6d97c905b6271c03c8019271a1cc4a57d255279f13bc91847318062133c37293cf249a3e6c398985d20294f3e01884cf09de48a47c6985d0e6240329c6d24f09de48aa967c87706c2497498892cf268f495427e8da4a6234d1c26b92fbac02360a967c6e5099e279cac4806509d6075418d867d24ca5d144e99015275a13f4c54525da49e13f46cf436189ae4fbcb0083611b3923c6a3a821f013d18b6be695b08a1b1e44a04807f0442150a1b0c60f27da49740f097a300c216242f5832f2d91027604e88f10c5a0d84286851124fe43d49679244a1eb43cc94684f11f625dec91950f3a51a13fc6d350db8c9218fc87a450d86c218b404e87910a86184c2868dad267a3d6696b8da68a1b18b43c885430c260d84478809d0a1a436c7ac93111b4d3d6604e88f106c218b43c885430c26143486d861709ae369c03f97d705b604d4113856d21e63d647d89245a89a4e34a134f598c6e192426c86f50dc63d649728187175943ce87994af1ed943ce32484d91eb2061c5d450db8102133c78d92872526500c29b858d14731b94a67450d8c5a1e442a1861706c2027493f43618c5a143451c877f0a220d84ab2881b21b61d648a550db8c5a55942a1809d0dda274416696c1139201f4425812f044e340c5ea8c2b030e1b049ba49d1a29613fc6a943618c5a28e43bf85430be2144428688f1013a1bb426b8141315e0d8440d8d6f0eb25f643769025153a2c24a75884b087e114ca8c8faa86c314343168a39315e1bb426b81410efe150c309851111e2027487993171b3a017cb60942909d20d843ac927886c34dec6328f1124f23e9c93b95d513a20d8481098d90e7d28e628688f11472436cab2881b2ad24bec3a48759279e3694bc49244a5f723c42868a3921b6559440d956900624bec166978900fa04bcaf7863f09e252bc7c655efa5163eac3729552a5f7206c0188da525f61b94aa993e302ea3484a338d32aad313fc94594032582522aab2d0f31b3a5e2498bd27909e248a2879c4ff24f1436e288862c9a97352c86d84f11b05436e6d08d4b89fe13cc9164a398a1a28e43a48759251528e6286862d1472150c47886171a96206c87986e51a4635beab287049a97438c93e86490dca1d246a54a3994721434478874521b635ba97dcda531a6367a86dd0db21e61b949e7923100be50a4c5794af1f5d43ce40d95eea1b7206c6d29565291535be3a288f10c5a1444871864924fa1b946a5d5650dfd348e324863f21e528e628688f109fe634494590e70e8a500c3728d4a8a1b18b404e87910a86184c28682cf147242746d68d233186354a691c4f3225528e631687910a86185c376809d0a1a0b3c4e4884b0c2623c40189311147235bc6914a39adf6500c40e8b1511ca1d24975927d14724a12286c62d31b6143499e8d529b5b1a1c27395e10e764de497d4da98dca206c3a4945b2aa63cbc9f14d6f9b4a00c43a4945b31a635ba691cdad0dca1bb44258dad1b5235b43a48853103a5f1486d93e31a0e348c69a81632c2e5012286c50d0dca453a7b3c74910a6499466789d309b255a2286d8db0c5a1e442a186130c2e23c4c6a9147319a5f5c7b385350a1a453a7b3d161214e3d9c3a48649262d63366ad98cd1aad636e316879131a213cc2a186130c2e17c4478809d2256451c34384e710365f6439d937b1fce636697e934902c1635e29a893cb1a323c431685430c2e6342c6acf191e263c44c69c5330a196346018808b11ce4f248a79147319f206ca454a39831650c2316c62d227123669468da72b2e48ca316c4fd09f62364123862d14723682c65c2ff06ed62de2ef873a91b344e427e84fb11e20274376803109ae18b40a098b71e2a3684946808b0a561d7c47388e12d824f244be8b070e0a223c29f462d89fa13bc46c98cb0c5a360ac65d5971aa5236689c88d909fa13ecc65914a91b344e48a788f100622364851582bb056239a46cc64911b15fb69e48700a7971d1c3a4926e9a9719249e548f191e213c427f98bf1aa65e2489548f185fa0bec17488f12296443c25a877906fe0b3c85148f185fa23c46a591c72fda444ac63c7e127755fb617e809d23a61e442a186170c265bee77591d1239263348e54d4b85fa23c427784fd239a0bf417d90bf1ad6631c8e048f1896a5fb48a582fb05d202743c896fb0a860dfc1bd86170c260b3c18d88f11a86351468c8d491a96633629a850c91e323c476257ed896a0bec174809d0dda63343ca90a92d065fb4c6684fd227d6336c5f97ff2272632e277912b318e354ac64d2eb0b6d631e16798c5807a502ac61c03d2835143640d86e50102133c2fa858d2a5214344e284d9317163063da8844b17f0bec85158bd803a13a2478c04f21d643b487286e50e92214c47858bba9f2160c27658b98dca1d2437e58b5830a475a9bad3751f6562c602f8074b15f192431f90a8b0cf0e54c33401b8042006c07958ab830a062c7db58a38a1616c299ec79105b6150c03e812d026a08ac99e9474a887206c88853118f220b3c970803d2f124b2ca21805d1be2531498887fcb13b02d40985867b0925a32c1dc7490dca5f12bf8c6130a855f5e097807eaf8b20740c293e2abdf00c49f5552b872653e2a45c749307551f68948d4ca5e30614047512985fe5c7a86dc81d02e64f8a4e4c4b53139027604e91292f5e) (q (ReplayFast.packedGroup 6 0x5ef428698a513ce0164275867d037658d4a10831b022600c4b9887450f1e1b14c19913910865b44823808911ce2394332890d04221814948832122d1210e0f59327208e586c2fd97da906720cc421531f82c2056c21a843d06fd4966b088aa0a0cb44cc17d90a092371804bd945c38c0649620d7c91b0575027e04384d72796148c286809f13ce58d404395232f7a0b6c03e93cb1ece0c5c080813b07b20dfc3c7983325fa0f4c1f0931f035e054c2e181eb20c94c7ec198101263e07acb688a42a63f161c99387b10f6a211c2e2522188362dca80dd5af01153d9e80d9606813f4f2c16d807d2f7a1434a91808700b23d9c04f92210f1e54f418b83749ecf4f2cc4797bd0a1a548cb98832b20364c7c3c79139006213bc7b393cea63f016416d807d2f7a5cc46f883e128f9419670991d3238e419498f8c5ca7970b6c03e97bd0a1a62944f381010f0a04ec1ec83e106fe1c5c371522180b2027c1be810111e30f6409d462d8aae3e32286c50d2796143404e805931ca488403f878511e2016428692210c5a01fabe4c161036d4f2e34c84fb27954886be49220b1cb5f24c47450d813a144c28697c92266638e2789162b1c306046aa4d259a4a06040b38d34b1bf295c525888914b919de3ef856b0f6e19dac6ec4970859636eb3290e0ac0f581c88a58d98aae49eac6ac1d90c2608cab32c2cb057e0ee24fdc1bd13f65992b69c7ad2da5634e21a8160b1a30bdc88958cd80be13a2c61c3b7075e04eac54cf450c0a3ec2c4ed1c905ee438ac46cf252b2e3bf2c30c4a1053a0ee28ecc37706870ebc1a14fb5830a47627c0cf8103163ed2c2ec17513f95fde027908529ee4a02bedc605250d5f669d59703046d0d0e1d68342a6534ca40ad5065a3a618142fc9064af8b0b6c3c283072f155d16018818b2fb6207ca1856fb8302451ab64c0b5031e03aa7dfc1751f7d5b0684881751f99590ea1b871a9a7704aca414d259a4a34eab1ec1751f9d585e0e39548aa0f00ec03c950700f957be1f0813aab630de41bf8477097a58c23e9d4c50ffa1f4c1405569877243d41be94d388f61cfaa67c03129a5532e8e89597238120b641688c8a1eb0cb487a54c18a223d92a56c199280952a63088542a8fb04ec08080a0a68f206c2dc50f586620ee2879d5971d81436e0bf81811ad942be0af80bd0f71429e1638378a0770bec81d4f679f1a4704c1d92329eb305e47d747318f1e1cc26cdc7f72a49362604e90728d13018c3444d23813a411a398c4b706ed0b6617e947c82632144385888511162bf204ec09d05b25084098436189f613bc27e8d888263027416c958902620d84bd78f5886c3027416c958926210b66098809d05b20d84a9187312f5e144486d90af21ea491493f4731813a0b641b097c929825fda2eec4ff1b350d8616c813106c25ebc879436185b20274a608d8e85b302741998081099e0b64a6d97bd2a465f24286938d317e1cc49a386e52a52237ca268f6109de3e3216cc09d065e0ccc19586ed010e135c16c82cf0bba13043c797af06c2475498843618fee37c49f790a685b302741b082d9065e3d9a1b0c09d065e0cac37684d706c21e3cbd7931127de279cb1a81db0b0e1ec4691988086c3027409886ed010e135ca5483611eb152a66ae84fd228942be17d90aea91713043c79474a607064c11652658c92428a8b2d599203252a2853c7f7295a18642914fb9831605cc80b4d238fee52a22eec13122a10d86bd785dc82630274098836106665cc4a454361813a4c0c2888131099e429c02c94db2b665084a9194292f920c6c1b08fb91a464594278923b248a3e5a7dcc4cf013a4c0c85395b32a46536ca10831b06c25f2402c94290a221b943a48fb90c7e13c4c4689c5130644b493292451f213ee6267809d2606429cad9952329b6508418d836100b204c4be494290a2200c47dc881b262d429e04e8131214e522eac48d4aa14f352c19593ef13ce0194b1a84eb03b6532a1b0c08105f60d848538fcf0dca1d24a675037831e62727dcc7490dca522c9f189c5130649947dc816d206d5596288912ca99f14ccc309264a60704c404e94cf26064f2ebe497f6a607533c0988877013a1bb46ca958900ca13ac19993030f2a49b4ab28b04a4db21dc9e5875924d9559631f913ea99f04c404e94c189f613f491097c91b414b3e40e948a9b530f2cb1e436185f642b2098c877013a1bb4018808709ae0d8440d92cf0f221434a6085430be2184ca6789e72b121774b1a967d03aa077c0ed822306560b3c9bd837f13920ba409897d9205216846d454cfa99e634c6d284f32461533e6cf94af89e648aa967c361013a4b3cc699347813a4d1c9889731295d4d1ebe489eb268d4b3e967931129b64e32967d3ef2f9249727b3c32b29510d8643b809d0dda021c26b83610f22143428885430c2653044ea89e72b1258d42ee81db0446585c18d8c0b059e0dfc174927d24ee1b947b349d59b3a13cc91445dd8f22150c309850d13ce5624032963509d659f40ef81db04420cac9bd858718161a143d882450cf20b1c0119643009653140774361813a0d84b9889eb26210d8643b809d099e4b3ca6c836124ba4c449a3885313ce5624032963509d61b943a485330376075418d85770cfa4994ba289d5202a268c2fc85dca59f0274c5f8731268e1d249674731813a) (ReplayFast.packedGroup 6 0x560404482d9000e350cc168d269a5b171c3a585292d4634b44be88e127aa56040b38d9703563f62696c74b0a525a8cb3598f30be249fcb6d878f097a64849ea92cf2392239c40b82fd2fd9344628b809f1a225f044be88e1321a560416c8d451a8617ec2c6945e9a230194275867d2c6a145c023874b013e5564b35897d12fe238433293d50642058c18d82e72552159cb2d41ad9b0244e40d6809f1a22360489c81ad1a593f4600395d08013002400795d09a5b13f472e41ad813e55447e881ad105a25f44bd88e121b65a2cc689903000e34b286dd0db303120b63a5852931e906b67e8809f283e20b44be88e12b026384c8181ad1a79640ead281671a656386c0c817f02ce34aa416c0650a52027cc79882d1b4d3f463a585292d4613f48fb99032d1613f4c70897d11c24f54ac08167035a3f42c81c4fd0e9614a4b5191f7283e63844be88e127aa05fc0b38ff4b1c3019429498f3240220b6b1a84eb0f1e160c2bf86850d1620b2aa8d55131ed634604f98e101116066ad2808d05fa359abe0c09f1b3d55463a584fd2aa260cc4be88e127aa56040b3909f32463f82aa8c4fd0e9660cc4be88e127aa05fc885550f85fe543aa92c8df2b7d543ea8796a12d19543e03282bf05965492894c6370aa6137a419d2c52f82004ca8743f3816a0fccc0c44af830663420d6c1ad00ca0b3c89482ff072a640c32c85651066117c2579550b24734a4bd693272c695496a9280a0b24312dcc8fc839259d647603297b0a59f233446487f710ca0ee2416c4bd0c1a20dc3dc885f1059366e17e92ce9b0363e404f8d811b0663e46c08d9b227239acc8dc5290e965a8cbdec51724515a8eb5195729b0344e404f97bd1b023442c8cc0073059360604f8d811a41644e00380889b3f1d2cb3c8d9e9a27344c2c6966b28bf0194275867d2c6a15dc3a5852912fe25ec33289770642517c2ec57bd9ec644e46cd8d813226145cc8b97bd02fa05944f381eb1bdd645e3008e86b22744e46c099132f7a05f474385171b355ef6b358981121e0464bde59158a2e3a1ac89c5fb1d1164463a5966b12fe260448786650422517c190590f8c0217ec7494d8180ca1d2c9e988e70cca13ac33e8d80b203161c08689e6afff25bc4b95269a4c217dc93457bdb21e08426cdc09f2272366cbde99011aed5ef6bff91391b36497628091fa9b3744e404f99111aee027c690809f26225ef4032874b0a521b949e988e711c258d4275866512fa19f434596790a7e63cc190872d0be20c6c42892a9021a027c92e8da7097a366ac88d1392c0213f47c28e5d023201943a585290dca4f4c0bc88e711ca2384332890d12fa59e429f98f30be213ac33e868b06421cb418d8851255206ec1078489240247e46cdc78f1b36232ac87c1bb13cd0b6633482cf05b1643604596bf011a00bc86d81ab1a85642e28b9278b213145c8a35907816a06d2c82c1672009640e02282ff059e0e5407980212d1927d64fa968c83570b3c3349128808301040d5590189f6027c6ac4d79813e35526a7c4ef1a9d34b66bc982d1a59616e1e9985ab1ff07ac0535611ac22238ac7ec1eb0bd163ee300967eb1f363dc27b9138b1ef027c6a9498b9316156ac7ad6b11b3963ce30287530a7d63c60f5815ab1df02d4c0c58ed8a3e38ba284c59302d61422c75c82323a5637640e98dcb173206cc5c58e985f23932c73cb1f073a2d82c72c3cb0569634641185b8b153145471757bd813e342aa5fc51b1c5d52ee28d8e788b331664a5d94beac3f00bcb0f409faf7a027cc52c50f22356266302853eaf7b5ef404f989922355ef6bde84f522715ef6bde914ab1335344895588f80160e140635843820a162aa0cd4190db960ceb3c91f8afb70bec84f50bd85fa0bec85e57cbaf86373c0198e18af8700bc0168f50af7b0164ba5809f223524560c28385122a023abd9d46d314d06ae18281aaaf2b00f470f5731a58e01d204fc09f0a2a027c01c805900f20b6cbe197f8ada34b1c03f561192c6136ab03d31f0372056aa91c5211c3d027e04f8e2ea8fb0e7403e53cb9caa05a470553038a4238ba8b4cc6317f61aac63350a982da3fe27dec1811f793efe0c08fbe9f6b117c7c0d795036116760ed859c9e6f3e040c38fb49e5f63448544ddd83aa4c0a4eccf2f02e6062c79b49d790a62c0229dd8431e89143608081f687ff05840ad819307f10d963db869086570944873409f8a1a3774a91809f0a26135c286853b02825084197832b2812021c02c973122d213c44eb97c32f9658d49fb81010d2227643db87af0f660f641f083d30b0e5754a99879306ca0ffcb688511108a06c422b8f671485275e9179073246241947c6863f0dca1d1c0bc89d6a2d3135c286809f0a76452a421d60b148514eea10832b0a265024a9197312f7a0b6c3c8807d0a860404af78df1310258d43d881498bc2161a04fc09f09f644e204fd14b0a1a0164bde82db00fa027c0a483070f0a0dfc257947c8293027c16d807d02265ef428695230062135c02c973128420cbcc5289e72c6a13ac0dd81010cfa04ec25783e107a6210cc4086e331320dfc3d887bb0f5a18dc17485870b8e07ac2f085e507fe231c22c8163011e239c46f88e311ca4f249628963121a136c89c93cb042214f4c54853b0c0a15548b490ed029240aa9e5d089314e421a421c2db00fa))))) (q (q (q (ReplayFast.packedGroup 6 0x92e019824a849300cc124569d83465da2a17c037285d4f5ea7c93d6ac7358e4476557d816a54d4a295545aa8a5a7446f957cb26307544f3419183b20644a84815cb25f1d5cb4c592d8a6a020c475893d001e53da190c74b064126ce02f89b2b25706ec0e785eb23955e0637285332f0114be268852eab9b158c47385532792573288ad0f7222964a616a940ab24f017c965573792fa5cdc4bd592590c62322853c2410d1a18d27e4d3cd00c20ccc3bc8fc9214d648e4be85a32cd55536372954d25b164863db8672b2374de419c55cb8dca572ac8cc75127e30c8c9f855efabde37c2a0fc7b70f5e15ba3a4c2fb0e921b94a0f55438a6e550a05cc067017213a4086815ab22f578460554d784ba535ac89c5e1181564463c69660b1d7206cc75588b85ea622aa44c0192911643e5508aa50dea2a72c86c4d9152d640e09781a3045964061778e1eb1f31cdc242886eb1eb006400e8078a1df0bb417a90eeb1e74f5419d58d18c924912858d0b123f96246c579890afb711dc2418234a6433974bed91fc9a1363446849320b1d36384bc64d09b1a23422c70d8e926426344c7058e99102222443d8cb89a13225468458d191362214c6858e1910221e465a58d19122341ac2ac87d195960ce43c8883195d606693f92010aae3ec2c08d173232a155c7b957eb89b247eab08c0312c21388ebf58e22ac23584404750b185f60bd485854a38062528c26d5809a3fa38ec1778e18afdb5fac8fe86411c315fae31f86431c49318e63186a918cd557eaaf809886d30da4c2a57c191d255c2bacc7430e7a21843cf5737920623ac4fd56bb91d64ba2b55c05f09d65db403c56a3af6207ac7a1806330220292622c6e50e9a3112b2dc75f2ed558e647090daac1b07ac2f554238c2a508aa24c6010ec65ac44be8999275a5122a47c2f52d7e239c47293c925d6521c285948eac074b04b5f55318eae14a429f5447804a023a49bc059014d241e04688e711ca4f249758703a88e1c0a2c2c5850b150e263ea9530831b0e240c68907126d1b4645e86d10ff556f611583d92e4d55661d78690aaab1b4497f54538ada02d4c09803d20fa55540959453077155562b680b5261634a4b1c4c3397ae2f4c4418bba971f30ccb068b8f170e10145c44b8f882e102c5c75551aaa25554656888919d15556443889f1975554644d8899110232c2a2fc045072a0a0a081c101020602826f2ce531b9a05c46f25257a8be49fc2f99256aa1f21e4570550382622c02a2fc5f50bf24932927d287249e17fc93b541f90364faa9eac0a3090602827a4d3d51e92382a9ead3d51d2a05e47d953d582fa06046ec525d807a540c03d520d901a0f9a8f8c03d04fe0f44c0d907d3051436e0ba80889b5f153c08480be9b3f013cb9b4d97950e29f41a88a789b0f11ec23a88149b0b06eca0a4d8180ca13aa6bdc52b25e535ce3fe86da9adb0aac97c4d69813e03ea6a3cac9157e103c57f4a858d461af45424d45860e56f269ec5f32eb134be4be897b11c223ac50d4d2d80e601c40114d2b8ece4fc2693cabb158a103c5704c83883610246414d258a1616da68ad2c92b49344e4cc852b010618040b585932d62250c37785b4974725ecb354959aaaa237a4aacba3081e2e3a499c7c9101225644aa8933128e0e241f480c1028606c2686ca49148e100c525482d827e03aa16cc0652c6a13ac9bd868b2d5506b6c7c8d81227206b416c8e6b0e9614a4372809f105a343428b8d8503024fa4b588d6912fa25ecb4588e11a5e64640444d0db23620b24bac2fb2b024b04c53482d813e4bea16cc1ad227263e4735874b0dca027c04082d91b0e59e44be88e1105a145c6c281813226570a416c09f05b24c446b942d98e9614a4b5197bd2c0506b671782d9035a44e46c0871d013e25d428b8d0d105a25f44bd88e12b0264746928089011a001c17e8d13305a35b4a878d429a27027c693950f1a55343628b874b0a525a8c4f0c50124f125d62b2809f10675fac6bb456589fa497216cc1ad1b0244e416c85651066145c68948338e3a011c03280b52d42008a2b2c09f0aca343427d8d168acb13f42808e6085cf63a470c42d98dca027c16c85651b3e25f44bd88e10a2e0b9c6928089000e2782173c71d013e145c6cf897d11c225ec023808100ca02d4011867509da0b9c04480072ba235542c68d568d93059c41945658e3a0b6402380650e9614a4b5185172ab259ac4be88e127aa059c17384ed0cea008c05a8fe885cf058c023809f05ce159cc8042d98e3a027c16c856512fa2384ac086c9008a0194b1a96a130111b266a384fb1a7915963a596791af613ec6d742d98e9614a4b5184fd223a13f4032874b05b21594c19963509d625fc2c3867d0cca04348f842d989fa1d2c37282d90d9259ac4be88e127aa059c7f046c98bf6140490642d989fa25d416c967912fa2384ac0909e85b34834ac990c8835b44e46c081ad0a2e0b64364991d1a270194c8b84eb0cfa1d2c29486e52cd625fc332832106364aa40dd8ded1d0e34460b596ba8d93360489c81ad05b2145c04f990f0d92344c68a46c980ca13ac33e96350a2e011c3a5809f2cd625fc332832106364aa4086861f0b0e159c26f82e70d8a1b240b18c1500da644216cc06509d61a2c34296350a2e027c688991d0b0615fc696882d1a4a25f44bd88e1321a) (ReplayFast.packedGroup 6 0x6222587c6a7161d1ab63528cfb0d5a30a260dc9c315a2307c60d8aa2987f057c0f94c2788f212a4b968d98984b2d643568bce9837306cb6a8a58984708ac09f4c1f97fa0b8c13a83712ba9306e58193bd0fc22c1a5fec2e3059a53bc171826f06e62c0c1e984a925725f8a581c2e316060afc5fe84a918b12ff658182e3164f0b34a774939964e24e46e381771bad24e60b78938964f06144ec4b038d721ad4544478987421ec405f46a1830a3e1a171c3d3073e1ebc1ce80df01c65c1cb6e979d0d32270cb908789311212f423d8b2705d20b8c35086912baa137c3b9809132263d9cbf68ca08d431a845fe8c9f178633bc6788cf3082221e48e946a19606474c60d86a12d59306e58786b7184a21e46134bfb97f61a7c35c86b518452fee5fd8bfd8d521ab460f4bfb98361b0467742e387a60e74b6e979d0d320dcc1718bf9afc61a7c35886b519f52c9e1e996dd2f3a0e7434c8b2706da0b8c631869f0d6a31a2171c3d305c601c45fc4b2787a65b74bce8b272ba92fe6319964e964f0dc4494c92918ce1b045fd49298d7229da3c4c39d01c6037c1e9979d2dba034cb9089c32e0e0e7c3d08ced183a0dc404883b30f5a24a4593878917f21a7435b8bfc97f331b45b88415187d1e261b887890456605c26091d33282473c3c591c717f230be2ff91c897f32fe435b8c5c8f130dc434c963111821e242e291cf0c8240f48608e1703025d0a593cb0332261dcc59387892c612c9e089822b302e13048e9886f19f22c9c60c86b70d4233fa593d1d30d3245a45938e510d3a3304c4e4b27964e21f461751698d42093c66090c099f31ad467bcbcf0d422d6266ccb931736220c5cf4b039606104c2148b4b0d6e2e6a581cb0308222d6c35b8bd89607328c3508c04925330741b88929045613048b48b03194333d4214841119412c0e8b48c1d23a6644c3b9886f19b24ac45814cd999f233dc43e8cd8a5631aac5414929983a0dc4b1888c10f1217140af892932262a72494c92919eb2f245ca841316d533b614d951093870f4c23a89c3328a0e7a60ecc1d256233d46768ceeb28f0f4ca7c964eaa230a84b274d7d86c235f24e1c47507a6653cca3951120fa270acabc5af0b5a2b92caad8e50f7a6552660c5af0b5a33025fecb5517fa10a4612551187a611d41fc87ad07425444b275955a6ba1fa2ca9c17f21011fae1e587eab2a30a74b27594fb28a4ef2ca6c2fd10462dcaca5c2fd1046241aca3d94708ea2edea0283f6968b11d41fc4b3b96762d145d885d517812d162e785cd176d2cee59e8b3b0b962d12ca4c0630141651e1e98475074265163d683f8b28764fc52885a9149964fe52d8aeb0b562bfabe0cae9150e29bc5798b13131b03f41e5898ca37746ec17982f51c995de641181890aae2eb2ba1cb6916e616a45b356e9aa265e726b5cd6b238e13f48da4291852a0a44b27c0e32e851e8614a87a0abcb25249995431901a0bbc41395e524194e0e4a3920c92af11944ab52bd8b1a17cc6d5516daf8226724d0c1c70b1a14ac30088ed12fa268404d97792d6108ee377823a9d6b206ca184d13a59253da04bd5730302518a009c52b037a074404b801311da23ac4bd8d129903071caa147f1a38e1fc427a885989f646ca3f8d1b909de470a21dc26719010da652c836914a61efc3f6436994b23ad442c8a590fc2593c3f8916d0d320f441b4839f08761fb23d0c291004510ee2008a450f421ef452d93830876113c5258a49327e290c4abc349257a255c24e564f94b209bc52087f10d8229628b6ca4114b21b043f8485994ae216452c4eb5ac9e291a42cc6bb0fe11fae393888108e21fac50588589b57155cae34d6390ca120c2f5425993ce0284030858a838307047e396e91d69094e014806e800b09640028252855f0abc85c916d1a850abe15791a3055636aa157c2ad055e358aca0c641217d40f6833864120794fd69fa91fa8cf71eb433d4fc18c620912381c999275a1c0a5fac6030bfa49da5f4cbf317d21c9c5fa4ced8d4e307a60ecfc119da307434e8c2099db1adc3558cec9f831af435186af18353ae67e08eb8b27f118c2328aa8b27b352c8fd593ba6f6008c272810f0b15284e4ef8a12b27301ac09f432b8d720caac9bc1dd03c6606aaa2c53503025512c9ac0b52ebe5a72bd9c1672f652e8eae88ba2af6727f446f9636ac4311e426252c3935e4b0cb10575baf6659aa4bac64912e9568e040858d0a6a568a61cc5572eb530d62a6815e8843436c0ba964a8833106421084290846322a210c4191892109c61a4419883a108420c8c38b26720244139443abca0fa2640c3d12e09318635795a098b30f441dc4c5788f2088c0fd4be788da4cca46dc8db2886473a46dc81d11b52f96212841319012f8e5f18c5717ca17546304be398b22f8c2e58be698b317342e78c58990b101420f84171909644e7b38e28b1c353dcab59678b06700fcc58516d8566439a7bec18102f23df288ad16d22294a8642898e090672214c1945658aca20ca344c2c30d1149b63af926ca1370bd484d51af8ec64a826cac763235d0d861b08d94a12f180484b47a585fe1e9224fc463093d27b629b89eca14f196c85346d187b61b42a9ac0b52a694836237920caf8700c4be1587b83c661eabdfc7d52f9d5da618197be92b70f2c4ad5521821a644a084c1092a41)) (q (ReplayFast.packedGroup 6 0x39548eb8d7d2a7a087c60d87932b121fc26bed72d1ff605d4b0e4b2785ce025c3f08d1701c65c8426f87911ad50b9e04b87dd0fae1f842ae8d1701c60dc406f80912e42137c1cd80d306e60b8c4e182bf184e62240af82e719da1b7a173c0970fba1f842ae8d1707360b8c4e180df2e42038c26f837101222c9c15fc2e714860afc3c28f2f1cc1345e1b9837107a60e7483d92d502791ebe7bf8e55030e475a34bc1871ef115763f0809706e60dc41e9855d073a4accc2d907b04564b5409b455d8fc25c8428b87d70fba1ebc04b837306e20b8c4e183d301c6037c1cd951b0a3e14742e2822b118258c41d9836719f61de436f8697281604fa1b3ca43057e644c173ccf509b2385a15fd1fd217a0b9a04bc2e313865c841e983670f761f743eb87e1057e0e7406080e301be137c04b85a12a361714115851f1a2e35f45e98ba9178a2f5426c855d130e27c43f4887710f258c423d8bd69afb35f46c7836d1c47290c524841314b5385e5b38b9108262eb26c7c5a101822904526961d14b2296c4ad93710ab935f66be836d0dc658748dc4d7d8e36473cc8786f714a5345e2e2822b19f61b8c16d813e993f327c56984111549327e21484151525049e2ea81269843388c730409786ce1f84b9082bf073a038c26f80df0fae0b8c6108543012e12a4a5a8c9f19df159425591ee993f0b1c3714b27a4f240940bb91cc895715946c7409798420afc1ce80df01a6038c1b387e10fae1f7417189c32e420f4c04b84ab06130d8c09f40978a86137ca9e96312e5a0ecc23d8cef06da1b8c04b83090d5a55a464f4097ac6211ec2448113184e30cc90a8b27012d33be23d84df0e3602446774c2186ce1f84b9082bf073a038c26f80df0fae1f744e18c210dc60db4163871b012211ec2558cef984e58746774c2184560afc1ce83d31842145409f8c6984560d8c255862698430afc17190e7045617c41b387e12e420e7407184df0912044c610920523723984837818b28c6587a610c2bf05c608ac1b387e12e420e7406f80d313860f4c09f8b27813e306cb968cfb2c390d8e4f49506857f0d9c3f087d705c65c841cd93c7164e345c959949b057e08ac6be42bf86ce1f5c3f0839b07a6345c593972105c63eec2549665057e63d409e42bfae42270c17183670fba1f5c3f0839b164e345c7dd821f09526224b3284c10a864acca4d93c70f5a056470b92d5057e401c1b1871b184230cc74f912098433084634809d1e6d401e11f83791f9709cc01142bf8a8621bc196837904e60afa70bc3670fc20e6c3eb972105c62c9c68b8fbb095262242a1801700ba0a7470b4fbba566526c9e38d7d9e9235f274fcfbb23a64a8cbbc929a964f5c849e382e313860f4c68b92b330b6526c1158137013e0b34c7a8c1b02b633ec6be436787a60e7c59383a10952034c0718e9f06c60d9cc44823f053a544c13f4e9f964e13041e9839f074253141158543025e12a406980e305c65c8470b42bf857e319a70bcd1731120afe15f972b06f2318c13a84de964f0f4c593813e9a2f0b3c37186e104ea3f2a577cb0115de17545354c699a2e13f473f4b2787a60e8459385171386546c9de839f05c65c84a4d8e1719f631a413a8d7dac3a4482634c3d307422c9c9de839f2e42385c6be8517059a31a41e9839f059a0e8406980e30ce241d41bc829d2b61385e1e98e9f059a385c3708fcb983e0de274fc7fd2e0622fc2e24e17859a09d4a8386e309561ff26bec51d164d33ee67d93cb1be533ee67d8ffb02fe3f2a67dc17302ce419a634d2db2df92c9e1e983a101c60e7cb908c692c6211dc5938e1719f60c0c1bc4d1f8cc61b8a67dc9c3277a58c41e983a1073e526c61394c5164e11ec1718cfb1a3e35f270bc4df04ea0de26beccef242a09d43714d1f909630cc67886270a1e33ca67dc9c3277a58c41e983a1073e526c6138b2707665c84ad882752c3933e667d841317362ddc67c8b4a99f72d1c5af8b7119f30a2ccaa4cef909633bc6788cf399e6347c8e74cf3903e20749034cf197aa2f644408bdc99df212c8e9920b242e65347334c3398663304449887b178133065ec8899177d328627285508d5b1ab48338ffb02d6475a356c6ad1f9605dc8474c9fa2ce30cc9369162812f426494d8db31d3e025c2f886010a8649ba593c3d3164e0e7a634c3d3073e31a4166813e98d30f4c25583a12a0e53ba631c3611afa479c27b91ee9843401c902817723711ab60c18169205d0b8e34c893f05c51a9e28d815f1b311a9635686a50d521b0461046a38d4e30fc5aa86a316ad30fe35e95e68d4f2d645e986a7179d306e23c8c3e97fb17b459d91ca972f33b4c4442e398362ff41718b9698531aa43608b54950b12a4b1642e385c61a64542862f18520f4c3f083a101a6544a614c2a131121a4c254805f2c592e5e354969e96071aa45cb45518aa220543dc4a8593860b8c5428c2906e2306c5fe8b032e4241ec63180e301be09fc11f8c67161631a411588c12c624b54b164c6995ee2b2c4418699101a31a45a98b7f174e0f2c35587c10fda2f0c4f78675273e1c74ace4c6986e212f48e984111539319e23d988898c70f4c09e83d318520dc417196fd047e6224254813a98532a141718bfd06f22c0c13a95eb18352a1660d8bfd06d6307c54286bd161b1aac5864a85950a2a1a60fc477053e) (q (ReplayFast.packedGroup 6 0x1f841d08629045612b4c0b8b93298a2cd46138bfd22a118a64e183d32f3a09bcb90816917f6010c59b8e17012e132431488bf17265c842e28a5b0b52451a314c0970992091cb9089c302d22fec0218b371c2e622423c846119f6319c5be8628966b2e6c5ec841316e118a643b8b7716722cd45ec8b5b0c522dca59ac87719f22dec59a8b75168e173c1a78baf9de22da25bdc413068e2d2a5bbcb77170a104c5af4b3996722dec5bb841317092df63e087c717b12dee59c8b7b1736104c5ec4b7b8fd218a44f78b4b16ba4e7cb754b3996e62dd45b896f71417282c3f44b37844a5bfa353d35d07960a2c15c4629868e1a9a021c51f008506ce1e59618808705a4c44847908c233ec63389c32e420f4c0d987dd2b0a5c1412385211096213443b88bb116e22e440180430c522cdc6308b3916f62ebc5d58ba9169e5b7c14583cb069e1af4b668a108c532f045be8ba5177a2eec5a887c10e4e18a468b404387a65c1402195850876024268bc6bd2e3131860d98521109622e445b88bb311205a423c8cfb18ce345a59bcb37173e2e6c5cc85cf10ae28444f98c612e2a2e541378b4a9a2f0f4cb82958500860244aa3843b14b21f043f5ca4514ba157452b8a4114a61abc3f541b382d2319c04b81b309920894b908a4d099208941158a5b298a2944613c5a924fe2ed6447887d17b506ce0b48bfb27ca06cc68b852101c60f4cb90851b0122551cb0e8a5b23ee47f441191b496872efc5a185cf17b926365ec8b4316b62ed44c68bac97272e4c6138bbe8d7f2d4c35f8bc498531ac435c8b56984b30a46124d6b94821b0435c8bc69a2f0f4c9f2813a8367037c0d94bfbb11211e44e183d317f6057266dcaa30d6a2a72635cb090d6a2c625fdc2252e012bbe2fb85f320a129d654184d914fd1a4e34c869317f51ab611598468abb294451f85cf14b90d9e3f48a0b2dd505a6c44847913860f4c0b1855d045605a4b96813a82d31574115816906ce148428f8cda86cf157411581690d5a058c1b3899b80860242356c0970aba08ac0b4851f13360f4caa380970aba08ac26488c1117e099c3564a69ac9e04ea4cdc6ed062115760b1988908f2270c2ae899b2e5a29a40b4ca7515de05a40b98dfa95df5b5c6f04a75adb238a2534c9c3311211e40b1899b2e5a034c071855d19f6319cb9083d314d2171428d8a7515de4aa4a77805f2dd231acb274cdb9ad6473c0c181771f993316bdc9080997f32fc2d585ad198932fe65f85af19b531ae0b185c52e5a299c29080910bd635ac1308d170c9231ac57b4d6ba39e42440b4903098d72b2c5368c6b1611345e8208fd902d24302635c41504023ae2577c51502c65c8453485c51386622423c899b2e5a15746338c6b0a362bbc53a4c6b81c60242577c1632e421714b9683d32a8e299cb0d85eb308644442e593e11d7529d65778a7520da05a48024aefa36e3fd40b5905e94d3147c0b180970aba132445c88b71386622423c899b2e5a29a253ac18302ee3f0a534c16307a6038c048954708761ab6aea86e30d59266eaab855d82c6622423c8cfb18ce270cb9084ad0aba4dbc533815d02c6616c15f8515014a266a533c16332ae64fa4cdcf6514d2299c4cd8eec94d3576c80b4a679fd217ac0b791d3239664ac2fc8a6a8b9b45ac0c581771bc515764e1809718ce622423c84ad0aba5314b9085eb0b99211e447927e8b9b058cb9685cd2396211c2908515109631a4564841515fd17362e592ab0f621ed442485cd15922b945358aff028a16bc20a8ff88b9b17342e78ad5163a051420a8ff68b9b299c5388a750b56220c93f45cb95de173453a85cb14d1211e63591ca9087474c8e585f9238d15760b197210bd617143ee851f2e5a443c28e8315108e210c3da855d2556173457ace8902e6408a2e6c5cd0b9e2bd267dc477311133c605083389983087c23c81f6853b11dc14e98888f130f4c069878898d3495c9274c1b843e306a613c41316d12ff64418bdc964f21e45e04a8580d261124ecccf1111a21e45eb4939911e2f521cfc88d19810dc6870816085cf0b9c6f98e5502ee3a52173c2e722250d9e04880e307390b8e11f827e857f24e415f89d9030e42a215fc9391bc903d6069813a812f0b8c1a289c32e420f4c04b837106d60dcc15f839f277a091c07a8a8529de1304a628366950b091c1b9836b06e20d1496a907b0da20d9a421ca61082229922aeca9b08222b221b3c55d10862a145938367152e10445634b27954610445684a8595521044547484394ee104453d46a7851636a22aeca41149a291452c8367851663941e587c126bd0d8e45e934c85cf05cc0c5902e81eb0afc04b83d3073e0e8417180f505ce04bc8e687910cd235aa173c0f507a60afc1d080d301c6270c04b8371073e4ef4a4d837305c60d9c1738669238e35aca0591b509de4702173d1c7293639541b182e725aa626c8dc436786e21e443c587931caa54f4b05972d19f6290a1b1d49b1caa35c417384fd23710b9e28c85170d4e210a07ac3d3057e025c1b8839f06e603d411f92db150a622215fc09706e60dc417189c32e421ec43ee87e10aba345c07180d301be0e6c26f809105ce04bc04f836300f2306c23d8c2700be0afcb17836717fa1e2c63442e7812e1f842ae8d1701c60dc406f80912e42137c069836b05c6270c1738b272372) (ReplayFast.packedGroup 6 0x5c842e2816915a60d9cc9f85ce86cf0f4c04b8043076606cc3eb83a12dba08fc26288bd06ce2a2a2e7c6d1028a29ca1b3c0d301c62c54011834f053a2ad20d9c3d3012e010c1d984c3044a08acb9085c513860d9c3dd8ad313862b440b489c314f60f4c04b80430766130c11589c31592270c04b83d300860ecc26284c303fe087c2d78a650f8e21dc0d989ef13e227e44dd8995135a182c30385cf232a0f4c04b80430766131443b828713862b544578acf0d7a1d8c1a78757104a2aa43d38c1f0d022b323ddc36707a6025c02183b3098605a42628877043e1eec2d787c7082a20242098a0513fe27cc4a38a09129a025c1e980430766130c10f8a70941311b49d1494d836658641d283e9028a297a3ddc3d3012e010c1d984c304562bfc1e9809700860ecc261821f14e605a41b381451386025c1e980430766130c10f822504565c842e285ab02ba3fa2368c15d1fdd0d9eb908aeb07a6025c02183b30986089411597210b8a2b940b483d3012e010c1d984c510ee130c112821f13865c842d6836717da326c2368145082a20241f48ff9129a5cb450483a10f76104a1b3c1690b5a0f4c04b80430766131443b84c3043e270cb9087bd06ce0f2c36886b70d562b1cb878412958f5c841e98c95192e1f8467683a08da321dc2d687bd2e3227c44ca8ac708271054b92436797be300c2368145082a2024a21972482d30f4c04b80430766130c1129721149a0f4c04b80430766130c112822b2e42104c40b85c506ce05a42628877043e07fc4e18b7d0da222bc5288a590b521fa44f889f9132a26b43058a4914ae2024412876323291b465288a59102e2df4368441386ce05a404b804313860f4c1d984c3043e1314112822b2e42296c4548a5116762d9a1b3c3d3012e010c1d984c5098608943eb96dd117a0e8411f80e3025e24fc1b399470dba5984aa386630cd20244b0093111abe46ec5214367847e54420b4c699127e05a41e9809700860ecc26182251ad505a634c83d3012e010c1d984c3044a1f84bce8265074224fcb2782a11849010e1b38699127e0f4cb9089c318ce05a45fd878900862cdc1b38413012e1fac34c8d6b184a1f84b74934b0c5e32823f5c69907a60b7c98c870780e601c4a6f46298c5233dc5e346298c522d4c34e8b548c531aac35b8bc28827025c1b383d32e0a4dbc209869904ba4c64038964e882733ecc44816917f6010c59b836707a65c1404b862908261c1c5a1847918ce1fac52c47078d32319c13786a30c5e1cfc3484413812e4dbc1b3869917f6010c59b8169117213242098707109614443cf44138d320f4c09782e51ad50d9e1e983670fba2ce42098b4397f6010c59b81692e422cee52687c114b12ce645b87fc8827025c1b3862908262fec0218b3702d2622423c8c6713862944368c55d16762922314c22b11761322209c16917f6010c59b8a5886cf5c844e18c67311211e40b48bfb00862cdc1e984132a8e18a43688b39172a2cfc5e58ba7178e2ee42e78b7d06cd2ce6368862917f6010c59b8169311211e463389c32e422dac59c8cd916862c9e5da8b2717792dae3df87cb17552d9e524855d14b22cee1b38a5c96731b44633988902d22fec02184130c52025c59d8b67167204bc18c84c90e22230a5a1cb4317b92d9e5fd8043166e5c8431485c508260ba40b4988907a6044c1c0813b095a2d9a5a1cb43177e0d9c5ec4b67a0563a447d8927f015a00b4bb0944c96772fec0218b372e4217140b4988907a604fc256994324fd2ce6130964f025e017c26488c3166e11e45058b390bda4a043c08314967311e42f598429417171cc218b3a8da318a41e984132a8e2fec0218b3702d2622423c8c672e421f5cb6e827304ce1ff49f288bd127e04fca058a0b30862cec3684a0b88f217b4b1787b72c8a1b72368d3c70a864e348fc462988262fec0218b3702d2622467d8c67012e270c11586ad099221dc45f8a4507a65c8423095470c521b445e58ba7178a2f1c9bf8b7d14151b463688a569427202414583cb2e3227bc4a3939f12765bdc0e583ec8da30f4c23095470c5229749bf8a1113e6568452c4629973a2f745c28bc917aa2f64406872710aa28444f995a088272fec0218b3702d2622423c8cfb18ce025c4e186290c6e1b445bb8413167208ac35684c90e3621dc5098b7317aa1bdc8834a1394261bec88a8e4894272dd45b7872726fe1bd4509876a96735c8470b87cb0c6e17145c993a707a62e745ee8b4316e60d9c5ec87d71c4e441488a96ed0e35104e4e18cfb02d22fec0218b37012e319c31486d116ee5c8470b8b3905e20d2c20986ad0b8a2e4c71885a914b50d9e441836688272f542098b98967305a45fd8043166e290a368c6372e421b4459c8b7316ce2dd45b18b71101221e48e9938313fe4afcb918bae96732dec38d8b6b16712dee8b58d93239d2dae3c091129673474c59aca5b14ba21e452c46d7868e2902368d16b0c6e0f4c3eb8a431b26473c38d88bd0ff918a65fd8043166e05a467d8c67012e270c314916b166a1f5cb6e86d704de1b4459c8b5f168e0d3c5b746d796fe2dac1a5834722262f1436b8b52966b45acb9083d314a65e741378b351673364c8e7866322252cd65b98b6716ea2d8c5b88b470f8e21e49c189ef2e3118a65fd8043166e05a4c448c6713865c841e98cf51c2e)))) (q (q (ReplayFast.packedGroup 6 0x11e43d981f2935b0f4c0d9822b0aa204ec30694c501ea147c0b486df00860e54676988909464cda4a6cb1915122c1c30586fb049e3f6a2a8c043036608ac314851101ea15741e9813b0c4a22c4253839980860e6406980e30866111c1e982431366610c2a848f7956e2ad45578aa915661ef4a1886fb1c491c1e99b9809068e29d207ac1b304560f4c07a8706917b11e462b87b3813e132a383c51107a6010c22381b30e0e56f41ca80e30f6624fc221855d02d223dc45e984300be4b6c01148bda63a147c11585a108021834265879f08c211dc45e90e7129a4cdc45782ef1d3925365478aa1154a2a8c55387270f7a21ecafa48f787a6010c22381b3045618a438395bd072a038c3d98433073224fc98e855d0a2e05a425b84a30c4a622483e824319da128440a87430f721e54a8b8c1d11ed1c1e0d9822b0e0e11ec2ae83d31162132c2e5c9e90b9523debfc91fa8b970f4c2e54707808606cc11583d30e0e0e6409d48bd89961e7c1d982df2ba91c1e0218447036608ac314855d088610cc1e985510e0e0e8c071824308f2129c3dd48afa8d24cda3ddc5ef0a221892121d88920fa090c01147b38f42622425182de8e0f1ecc3db803d0e0e599a2aec1b306c708aca7741b38086111422385c52ce2010c22284470b8a42ec221803d03660b8e16082e28367010c20a8043088a111c31485c482d314743dd836307a6010c2238433088a110c0b48c670366105438d815f02ba007423c97970bce07ec04f84cb01461dbc19d43638f760f4c021844708661114221816918ce06cc20a8401115e0d8c51f855d14b629245298a4314ba2944404846d0f8a21f4b8e95f310ad0d8e021816918ce1eec1e981b3082a22bc289836291730e54122964e915f11e4bcb85e703ed0d8e02184470866110c0b48c670366105420087bb11721c6c1b186ed0bd622bcc4484a718d122be4578a6b08da2b2245cc71b0dda0f4c3c287810f06132c23084790bd6531463488af94d62bfc57e8ac9160205143de887932651eee0218447088605a40d984150e3623043c3c5130c4d18a61e980e7027517b601e907b00f1173e16a907b2595105625292c6836705a402194ef094a62220b4c04308860f4c0d984b502d20e5411f96fd026d0d9e071813a82d342ec28c80430886111428e84470e3606cc290878b0f0a12d425b816908660d9c87385cf1e9263bc3138825269d0d9e0d980430886111485d851d0866111c38d85210f0a0d8c3c584b5096e05a41b38ced31de189c3148825082a39ec27d8e5e882b10542f684fb20ed17b60b39020882b6414836436787a606cc02184b502750abe9a7902502d605d470541b382d2010c22384430e361114219840107a606cc1b183670bda14743c380e301a60e541578c1b00c61052157c71b07660a443768825055e29045458a7f15122a0453d8a5f0f82223c236814532651e1e28e85210e360ecc1488137043e12e40ae87870f76209653399428f7734d481790351fde0acc5458a89111e2a023c3c60b0d021b445208a4d14a2296c52986b70b524a6a2f6d67106cf05a4021844306ce42ec11f803d04fd0d9e021844708861c6c0d98363088a14841e983b3052210cc28e83670ede132c10f812f0a3205742f646d18f0e05d40b88dda8bdb17b430586810da2299c3c3ce9b02da3eda368d81914991a0634086d1028a29444478a5a8da32b4c4478ac88d0329ac4478a728c172964568814514e117b6815902114ce64fc528888f14b1173e5208a53049e290a1b3c043088e110c1e983b302d206cc1b385cbaa0e04ea20ac3b305410e768468e9302ce40b21b3c71b0a2659da150c4a1014506ce1e983b302d206ccadb8043088e110c38d878102d206cc1b380d3298a1b7c14dc29b0542008a1b3c3d3027906ce1e980e3036600f409e4295830e56a447b80ce8367010c223844307a60ecc38d87810996087c071876d088a0a440b490bb074614743d887ad0fae21bc28c86df0d1658bc2f68367082a299c93b416987a605a403980e3027905a61e981b32176039c0b441b38086111c221871b06e60ecc14a83d3052e14740d9839d0592137c27585cb09961e1cbfc911c8b970b04021844507a610cc10f812f07461ec43d0815d017d0e76021844708861c6c0d9851d052a0a5c275839d0086111c221871b06e60f4c170839502790e763c1913b225a13dc6aa436794a2296c52c8a4d111e60620d9c043088611141e984470e360ecc1b982910366650a148c22b1182132a0d9c043088e110c38d837307660f4c0d984cb1182299a0d9c043088e08ac533409797922e9c2d48bb880870f4c021809705220e740b4c2c10279025e1e9809700860ecc2618225043e08ac26289c32e4205a40d9970526de22a411f80e301a65cb41b3916b0bd6172c20a80690045172e7f8817702e6468428f8e4486cf0ecc261821f044a08fc26288b9116e22a41158367004653e41508741082a17acb9698430b96145429086e10d4a498c8d797c08b972bd48e544158b8e610c2e543678766559a0d9c16907a6025c02183b30986089410f822b098a270cb9085c503661f5cb6e88bd07425cb41b385cf0c16299c20a460b847e654220ac60b082a3fe40a28a6314be0d3c537460b94f62b3c1a78aa88b9f025c87f436787a6025c02183b30986270c10f82250456) (q (ReplayFast.packedGroup 6 0x11bc39195868ca328144f987bd0c1b1aec3f4460b96c62e645ce8b9f17222e6c37c880516fa209c50289f312b62d2c95c8b030fd111ae9068b5c87cf11ac1f3432786aa1af41e585cf13de27dc490891f064e31cc60f8ca3051a0aec0358c22864f0d54393828b08e20c9a2f6c043088e1004237880d1412563cb7588550286171c6608be917e6307c3918bf08b9f010c22383d30f82345cb8c86ab19fa172e5cb813a8abf20344a3939f1412563cb7585cb17dd0e662af8043096e08ac221844507a604ec09f8395073211842a845cb8286171c660455f84560f4c09d8043094e025c3f083d301c6034c1ca855f07d6090c611455f8abe0e6602188b1094e08ac31483d30c1a04fc28e8043072a034c07180970fc20f4c12183990ce5157e0218443088a10cc1158e8731de5b6c52145519c62440417690a489433efc9b28e0287d7148428d867886c31eec71842e388ee0a7425041659e560fac6f78dd702ca3822148c2f5220106ce6f38e5f02e2373a04bc0972ce2010c22180972176039c1e98169082a04ea0b4c03d05c5042e63183611ae903d623c847b0bdd025e07a80e30086110c22280910aa2137c1ca81b302d2111c04b810b052208ac41242919c1a38043248df8821705a40d9804301ea0e5407184df0886111404880970aa2111c1e981ff104a042c25b84a7117e23041489889027e3084a83829717f1042e1e98043088e10cc222844302d206cc07a839501c6137c2a88091012e07fcc77810b09460c22085c10b1c32379c7318e671c7605ac177855b90362dca085d61d02d637d43248dde812f010c22384450aa2025c11580f501c6110c04880d3036610cc1e9813f0216306cb968e071bda05ac59f81bd1b85154607a80e3008606cc42340f587a603d409d43eb87d64d5c6e443eb82fa05ac6e340f580861114223822b104a03d20a2d901266d03d602184b50aa206cc07a81451c625a3c1f541458086087c0d980f508861114219855b0abe397c26f80191526290c530815f028a37ba2afd90d1539156e28d855a8aa303d40b480432aae08ac2a8455b812200640af894c8aa31114223882522ad118601c809087d7440417790a4852b00b414a4367a076413a0d9c3d306ce08ac09f8043088e111422181b308c20d9c11585f10ffa05a424481132cea0fac2a8855b0b9e157c52d8a5314b2587437d86b52421157e0c081871e7e0bd47a5455baf86156c0c081871e760bec7a5455b94b6294cb0e80890df62394a3090708aa359d40218447088a110c0d9846106ce08ac07a81690866038c06983950216306cb96855114b6294cb0e86fb23f915460c08fbd05f65b02230caa5148616bc54b43eb8456010c25185ca86e70becc684291852211820d9c36704561ff407a804308861114219844708020f4c2a881b314a62c1c5738acb16121ef440489c305f60dccade88fd15e20fac4a589530abe05e4824437381ea5b2c02141b387a6010c20084470866110c3fe83670aa203d40b481b313762c620d9c7bf07a6010c20084470866110c3fe83670aa2021c07a816913860bd417d86fb0dee06cc5758b150ab61ad432883730fde0f2c545455b8bda4f1c8ba45518456336c5518a9d154a2a5c3df84d90aa221e44468aa715424c749d48a9906e6151453b855b0796261c4f887ee8aa3154455143678ffa010c22184450866111c20083670aba336c5518a9d154a2a6c44785518c1615421b3c043088a111c41283668c175bbcad045ed8db242e21d2c2cd0bd90d9e07a89e906ce137c88e4367808610cc0b480f513d2455c17d82f506ce1ff4222844707a600640718159074a26b480284b70c161a0490543a5a78e04ec25a90b886cf27a43fe80f502d2010c2228433088e10041e9821f08f20e94903836709bd0e9617d87a9074a294a3d4c6fb0dee31ac58c8aeb162a1efc32887e92c7621dc1e584cb06e62a2a328c9f713e2267c4c386510f52156a1d2caf7160e2b9c56583a5161127a63fe8043088a10cc22384012c3658740d989c30df62c1c5738acb074b223c3de8809082628144ff89f3128e58641d283e6938703d40b4915693771bec8ab49ada40e0bd48ba494d953a2a4c5218a9714c213640a2900491ef15745b48b7316ea21f494b47fd8fae010c1e9893f0ffa12e4253813b027e62241649506908f110c222809101ea3a1a3ddd0a505f6455a04bccbf012d1576ba187bb0aba317a3ddc5af0b5a313a383caa5154620944238a9a8db343bc36c4201a1022a6c521820114c11b6674b82ef1c4115762d58c528aa32a945498aa30f7a5c92230c6e325721b620d9caeb09b22c220d7c22b2aad03d60d9822b008610cc1e980f531de04ea07ac043036608ac2ae83d30aa2183409d80e301a60e543d980f500e21e846968c670f7622e431987b72c2503d63838043088e11140d9822b0aa20f4c2ae860d0f66531407a8699088601ac219840111ee11842519889050e2a945498aa314c2290c53b880914120f2c0d74461a98a111c34c8443045610cc1e9846091ef53142238699088608ac21983d3068a1186265846108f611dc5478aa515262a8c5308aa714ee1ef443c8a128e0f0f4c0d9822b0aba154430687b3008604ec1ca94c5088e18a4222851f0a2e05a42198401135a0d14265847b08ee51a44a68707156e2ad443c88f68f67) (ReplayFast.packedGroup 6 0x5021b0c36107973efc9b3439990f22a32193c0870dc21a94873832705f6458a1b5c22b0ffa025c02183d30dc21a9409d8395050e38ca193d8ef0a3a0aba143c51b0a42050209bc137008611143fe8a58826f1ff4021844507a608ac0e583270576307c35182430c5210cc223840106d604dc5ad8b4b16ae22343288ea3140904de0218447088a1ff4115862906d60f4c0e583270576307c3518243086610041438b9d17aa04dc4ec8bdd2e321a044f74137845611dc265931d026e4cfc2e3898c850f0f2c0218447088a1ff4115862906d60f4c0e5847709960aec04b8443086610041cc8c67263a04dc99f90f5050e171c437880307ce22345d48bb32bfa2d021f3c3cb068a1004b8c89f713e2247c4ca82b5104e091c17d9341008238e21ccc36b13b25c6430589f1132a19445eb846f2bc90c9e0218445148a08ac31487fd008611142198447064d0dae5be87bd17590c26184813a864f10045208a5b1676296452483272669090e0218443088a090c52142bb88ee0dac26542438086110c2238aa50ffa010c2218aa30086110c2198a930486010c2218a7710121f1c021840105762824193c94b13e60f2c36087ee8577010c2218401064e0aec55343278396010c22183d3026e298215dc8090f8e21e4ac68a0513e61b04b8c4243839608ac31487fd0086110c219840107a62fdc6288c3d0796202415d8c5510f2090c2d083271412563c5f0816b02ea05c423c8e111e9a010426543279292283cb7585c70c410aee1158629008610cc2218c3d039610041e98c67263a04dc1438c4d17c211b450480fd11a1090e1158629008610cc2218c3d10121ff462887bd0396111420083d3082627fc4a38a09027604fc5f080d3117a1eccb458c1a826f11ec11585e3117a21c466083f3026d072e23583990396090c2d783e71162010c25384b710ee08ac31487fd088610cc2009889050e0d8c03582bb0df20fac2af83271806326c4ad83cb0d7a4da2193c5cb0f7a334c193958f1992252460f8a0f26fe31e22e5c809104e64cc502846f13e6334c4ad8c128abf05ac0ba8dfd0a42416a1f5c3550696304c6018bff183e1f0c3918c0c85772fdc62a8c51187a256c1e586bd100a1ef423789ef13ee27c49cf891f132a215415d874d104d0c9e23787232b1e285cac342438086129c1158629012e111c121832707d63042193c0430802111c115862910ee072c1218433193a22c466a855f12321ff4668844318a60f9c25383d306aa0f2c35e813f00d60aec143988884870f9c45888c10086129c43b822b0ffa110c219844707a6090c6208ca7195211ac1938c0488d7010c253809707d75b9c07180d30f426222121c3e71162230402184a7096e08ac121988907a604ec0218447088631c41e980e301a633b43d082e31a0230c43a08c7f0e4a0d54884424387ce072c1cc88b11182010c253887704561004237880d08d627bc2e78855141e2524ac7816b02ea172c11583d3027604fc021839501a6038c45888c1094e08ac04b87e107a6090c1f582e30e82383a2e5c043094e08ac1e985ca8b9f1ff402184470e4e1c8c2f685cf18fa307c67f45ed8086111c1e98b11183e4ae4600446b928e4e7c2f643e783960e6445888c110ee08ac31487fd008610cc223840108d60f9c4f78947273e18342d78d070bda3292306cccf19322034ac796eb1412050c2e38cc117d511ae68185af19950f9e0e583991162230402184a710ee08ac3148433088e10041e983e708d6183460f86ab0b5e1aa466346ab91820f9c43b8cfd0d531aa43f4460d8d5616bc6158c7b1a0e329495c860d19f91aae6078c77199e326495c8cc70c1b1cac3e1446b8086111c115862911820f9c0e58399094e21dc1e9813b2e321aac23585af172e331a235c8c10086129c43b822b0c52111c2e78ccc87cf1f043de8ccc839722c44608043094e21dc11586290ffa110c2228433088e10041e9860b08d62f5c0e58b810f861cac2e58bcc8397010c200844510ee12dc25388c107a6111c21984430ffa08ac31488b10c1611ac5e98bd717aa20240e589ef0f7a025c60f83e716ae5b9c14980d30fd61fa21f3cc3f2e31072e2378947273e0f9cac796eb10aa2e040a185c70e3a330419d8b41050e0a4c0e58b57079624ea235c3d3008610042238433088a110c3fe822b0c5221dc25388c11162182c2358b7116e62dd43de880908de18344f7939f10aa4dfc3918b5f183e2db2306c60d16e111ae23583d3008610042238433088a110c3fe822b0c5221dc25388c11162182c3288bd9175a2f745be868113de1832340c80d08de251c9cf83e710aa2e143918c1f17a1194640486f9104e2df43de8baa88d70f4c0218401088e10cc22284430ffa08ac3148877094e2304458860b140a27fc50389f3128e277c23582a50ca21aec404895b07ce2e0c60f86a30d011aee4608043094e21dc11586290ffa11142238bd90b9e2eb2340c35512b61be45e78bdb0e461daa328cb7112b62dca235c9ff273e0f4c0218401088e10cc22284430ffa08ac3148877094e2304458860b08d62d6c5ee92b908de203442a872317a111ae4ff894707a6010c20084470866111422187fd045618a443b84a7118222c4305846b13fe4e7c1e980430802111c219844508861ff4115862910ee129c46088b10c164ae43288bcf17b6))) (q (ReplayFast.packedGroup 6 0x1e7c39f47a79a264f4a37dd3ad133217fc40d98a3290d19361ee88548b831704a4e424f849e1bec3e286b72e3627dc4f8899f132a19343d3960e934312243a283571b2d00263a680090e0126467a087211b920624704417d9b9605f4721498d85a200f403e92db07a609ea390c98d1efa1c84729498d9e8237fa4c3c05b3051260e1ec847709420ee408285ee92f311e423b80a488cf03dc233893a92b720441fe976326a1127644a8357093905260868148929b0f74afd8d2d027910ee227843a86db0f5c1b684c492730894a19492187ae0db42614901a9f213b23ded6cf0f79029ea8580a691fb400c80684ef202923e6c508ef288870f3c22184c491ef04a4038418d81861f24213818c91a30a7c1dc48c18e760a7c39f472182fa060c6e6471f805e0bdc045409b8b1a14ac04186011342570c390871f0136269c2ed48058a565cdc29f47a38ec6206c2ff88048ca71db439d464f8c9e1e8c32948bfb15e2a7245ed42105265d5245cc323224922be5bd911505e6389a0a2c8af02891ece37291348f531ecc3d440f58bfe03d4a4648b1a9c659ea42bc83d072a0c34b44485585261282423c0312cc5202e295901a900b597c3f0480399c2338c4488caa8ffb18643c788cc8fdf2bf44488ad88fd756bca7447e98e66231a3f0d663276a573a3ebc4b92845003e47586e5127a003c97447c7acc64b2497447c199d233ac4488cb082db05b40c390208f7b3e9c0ba8f348f7720f43c0871a8f671ecc6248879188d1ece442887f18d91ea66388c4b112231ba3c3d2a11a12312a3c1c3cf07ae0a02395c30d28bd1c9e28586fc8e4b163440d94ec8e470ecc1d682e48e0f1b3495746f988f207ea15ac28b069a0ad2232c46526c51bde2c6855c8db318142ff90628daf0b341d292db00fa09ec3f093bc8d831de416d909d06c1173e37285ce8d770bd496c89c5139e23ac47492e90002598a355c5f32cfd066e0cd97632a6a07ea354c5db0636214439f4253ad36094a351c3671bf51a0633f8af88cf315fc2764661910a22745e04651926227c41b44631a7aa07da314c0690d1e13aa312c5a32b9518361918763138a273c9e48009130624044bf89ed06ba222cb35460babf604ea2f6c1130529174e17d94028b9f1d1cac945cb83ee1716243873e8b5f20c43dc457b8c3e189c2afc76f2875157604198d68aa3290452b8357149515164529582894f0f6c3fd44a3872a0114c1b44a189066052237c7c908360e1a234c03f0f424fe2090c20d08d2222c0908857273e23e2093c5d508e6049cb7b89911429111e4548447098911b63eb96e088d7054c9d944158fae0f541d1433f8f7e1fba087c10f2185048e07c8545018a15ec19f812288271f34128957505710fae2a59612873f153406c8155017d0e7629487532ed50d8e16d940a86c30d8402e805b30c50d8603b807905924b1a193c6e50a6e25e2184c2cf04f90b8e33e8320858b4b246cf428f851e500a15dcc07183221fc448889719d1015619185372abd002629489c51306273c48088eb064627b4974809b06ba5adc23480090ba601544059668855f14a4475832313da4ba404d835d2d6e201423480090ba60154b3442a380ae5aea09bcac308062b4a07ad46d2b9d038e47381cb2792154cc26870480e301c41e98043027d025e57e8aff10f22c02021c0970086110c22283d301ea5a3c04880e3268103d602184b9096a0a8c03880f50ffa110c222844707a659c409e8395026e1c1a151c07101ea010c22284472ce21712038c09707a601c4097934104f25b9c021841500ba01e2038c04307a65fec0384287961a2c4a121d05715de4152100d0f905ea38aa038c04300e2129c1e9907d07a6025c9a080d301c6008c31890bb01ea010c03895f7048612dc22184450866111c45c82990146306c41285510401090e0218443088a1182038c04307a65fec03841cb80624e5426d41af948a1b5c521407380e62ef41cf8bba80e701cc5ec889317a501ce44c893880e301c404b804307a601cc0d787090fc20aec339862f0c62072c251988920fa0a8a0e5c2bb27521d0c3cb41af80e24b6c1e9804300e603d418484cb08f24ea42f583d3008610cc22280972682034c03980e3088e110c07a807121760c2426598ef08f24ea42e281af0046017c0489843039615745f1839c8397111422385c506c215443308783094106be85d85c50122502c50588f7026f20942a84073808610cc1e98447088a110c04b87fd01ea01c49a090bb01c6034c03982e306f101ce2e284cb076611e423d84772e5a01cc143813700be4d2c35282af1866209494d4137876606ba039c3b30e7e502c6f84071812e0f4c13796e701a604dc0388073035d03d604b83d30456072c07a826f2dce038c069836300e204dc0d7cfc1004504de1d982c5099503d604b83270e1208ac1e9813b01ea08ac09b82430086110c222843301c60e5404898ef06c103d61e9822b03960c9c04b87e1008606bc0718395027e0fac28b86792a0e1edca05858901e90fae11585410c490f9e4578e2e864f08ac1e9832686d706040c38f3c864f04ec0218395039608ac3fe80970fc20f9c193862f06d619e428786268613128c184432780860e5409b824304561ff4219832686d7010c04b87e10ffa08ac1ca83e703961e1a193c32706d50f9e28b851d3102) (q (ReplayFast.packedGroup 6 0x2db45b091730be6163402b80830a3242dc8cd802f2b020bec4f98aeb11be23944058f731fda23ac29692eb0dde585c2d89775208d27ce2f9858d0a4a00b40c395a92cfe52844f988de96872db45d68baf0a4a015c87394e911be23ac04c831b17662d0c94492810abe4a325a1c52521ce53a446f8bb3005e1f842f8852522ba2d0c4309166975f2eb45b68b61223614645d7914c97670bb401787690bfe202a5d7c52505ea1d8cba69047175e0c6c96688ed11c256a4ac0808d1eae43940ba94671fad2ebe29282f50df645443ba943b22912eb65b6911b0a3245342f985250fc200bc851431d863a138a5a1c05711d625ac04c8b432a911bee2ff95cf12fa03d437d8acd8c6e2b3205ec0bd02c12ea627a914a973f16342f996a92cf52e76501815c9737044ca584b998eb61d3c8d84b978c02411a5cad87728252e4e3b19288972317cc7894b8590d6078c2f74b8381f6446a5c0c77d2af52dfe186971e96fb5e7ca568a0296f754d41dc4b778a323a323ddc30d0f752d7e0f58f432d165422393c8230e4e2d7a5b9c1191ba92dc628e914c892f2d548cf849722d51c0e17c882303061c0a5b6ce2f16d7146c5b3c4ef22352d8e88f95331d9d11868648d691d910c16182819d08c120a624d882896c313dc6a94b5f9046503a5aec01920d12d6e08c8fa696ab124c6984b4b8ebe2d2a13fc2db007e19a413f967505020bfcb904b4b8bfe5e925a1c1bb063651ca297c6e50e96020401782fb2b024fac46f88e1324614ba5a0c86910292cfe430861e967725ecb3d4b39b19e51b41ce4b37a12e424a588c30d2cb12c36b48947c961336647cf45b38aae16ca581c0cd00164ba2002c641055a1c14002841b06bd2be641594b295eb04ac038424184fe09f412087e30f710e8e3f183d107452bc66bb809f1de52bbe28b911a95d7073c29a817529e12b563ef8e5a920b164c48244db8056136a569d67f0a0a571a566c5532ce9033e43f88851631032e06780030195074602b853103a2000ca794427aad63202211c42708462a92206c40f081a296a565c3d104de5e72563c7cd0d7255da4f1c48530c1119e1e2846713c5189604086252ba12ade55b816727492ade9db8fc68fd31fa446642e380ca562418d82e309d92ace20d846e955f12e44664aa982fe0bf4046460d8dca183437f4a8d91720c824fac18113e929ee2d491f68137071c04d465590be1952149c2930e7929d6c6c8fac91af0ec4a3248279b461f2684381191f5911be3e4846f11ae209a539c2f11cd51efe01894d481f31efc07c4a71875e0f446f84a6f881626da231c4ef22f90fa6404846307d129ae40787d12955299e0ec82be94cb45ccc13919a94c743f41918ed294bf0ec41db82e4942f11f467846f982021be224ec3c308c6102424e4a159406231248ac033122922f604f88bc856b0f0c15a444788f6111a509c3bf2711282e20f8be4940b00b450246598cb2531a3c4c3e126591a2607f8788866b0cd434448b78fa222da499c40f1265245617b8914941300b4aa94a07876262ea0d6c1ff0359281617e983a8b2f14cc2cb46a783065fa219fc6b5067e01b435349ff839e3f1a2f0c475079e10cc26241f78bc207da0b7c9ff2d9e39340b78de693ff3de479881731b9d27e640d911c879b1f444078844874f11dca6942bd8bc64d22100d0b1301106ce10091fc82db05b40d942b7857a0e9c15b433f879a0cfa45ccecf117243e24fbc3af262511be1dd846e93eb071ca7849f38dde14b24aad5af011920162c9852e8fdb100c8e947958c0220123c3c7670eae4a92383d48105ea4b24a01467b8fb219c2339c2611f9515d602f805b0b1103e607c83cd26c21fb22a6c3b127310fbe6f58dd302e239ea1f5c9550806106c5ce436f825e04b408994db007e143c00e86730c1e089c110822b0c2a146c03c867b0a321c1c26f854d099a507c2dd856f0fc61f5405f815d09020fbc23e85ef07d61e1c957873f0aea4b541b787951ece38ba3cac7a923a610645b2922131cd1e1e16d82d50d9a0c641f3878723a610645214707807e007403c85192dce4ddc4f980bf1b5e1ec43db85ef2b2221ac2408459057e1c1c16d82d506320f9c52147078c6e01e4b94879525aa09ac5c791cf16f645ac383875d16dd27ce0ae80bd07ea12041f7942d062e212c7178f670f52474cc5588ff96c248845b24707a39e45ac72a8eef0d764772339c01d025e00fc28785170a32146c33981e32d8651142f585e908f6120424281091b5e153c4f484eb109601e4b5584df283e15bc3f192af0e0e51d416a83151cae384c92c91c68ce7146400e812f025a04d401f807906c24f5cc0d81092b7202fc3d887b70a9a19cc26f467b803a04b409a803f00f24ae433d85ef27ee042233dc12d026a00fc00e807925721854097850f0bbe4b1ca0d836130360a4c4f988ff10de137c28c867a93e71464bac48ff8bd217bc3078615099a21ba08fc60711fe047a4f4c19303b205724efc85d1029276639094f4939f03bcc3f80ea932301141ca830d034627d2390c0bd2d0105b60b693851f0d05ee4c8872102fe060c0bd8dd6938716340c394a093775d5c2db49ad92ca509a45bc8b7094d269ec5991ec8957159425591ec932b474c178919e90ab2a8453b834f151d1f162a8916a80ab1d3417a80550646000497b45758aea) (ReplayFast.packedGroup 6 0x319e3118a8098c718047034c61809e27d262bc1751fc93156b1e97a48c6318c40504c53813e43fa628d12b2b2e624a627c7672f5253a2601d5971805176629581c70bf61762626c00b29e1312e01d93c297e32fc42f54c49892e292a623cb9922f9310624b8a94987f575cbfc91e6987b467c8c59745231930c692d926f2e8a498a4d6c55713593086610913898573fcc8d481752c96569a613c1751fd9309654283b8984743243558f50984314646079597183f624c88d4c1d89f63c5260dc18b2f49306627d9278982714ac6e14c1181da50bc1528b5c981f2e648954c0db0660b7c603c3b10b0d30168c08d3d1edd300ea5b940d0c524b725b0c5270a563bf2094c045072a068c09495dc853f18543b7943b10c22d8414f97db06713006bcd97d497ff12e430e47d78ede20f43eb4bfd8f420b7a5fdc30d2f412fde7e2818f28f2075ca294bf3807634ea5f8ca032e712fbe017802d1ea92fb60bb8dea93ff071c4ff4beb805a4bc25f4ca5f2c992f96331830d13e60084a2f455983c651122aac5550ab20f225f1c49b0c06084a5f0c5f51d092f7e501873e9733092489c4b958f520d4c65c98551975212640788a710912db69e181b496cf229cac14b0fb2361cf2143c2870d7a2c3a5acd1c7092e613c8284b57808a03c4c838b9496a72d5c5a986af16b12d2e7438e5d0aae375259dcb99235913de28b8fb2849313dc1244aa98c4a59aa32ed2ed17850c7668e95a91aa9012605a804905fe0e541f990750cba566a13fc1751a6509266a98ba904920c7413f8b66873b2aa447292eb05fa18041ce49f3872a068caef431d84922ea416a831d007a2d9c334977f25b659d40738280863b0c745b38b6d0a2e2f6c7b14647830205e47d3431d96ce2f5c5b682490a4a191c5ef851705aa19a4b3a8be300ae2f945f0802d0112237c4b5831d232a2db4016852500ae53c40dd808113e62d2c8cb8b3b233d2f965b38bdf049219a4b3a855305aa191c5b6904731062f84965977f11c658ac089945d0702032a5f1cbdf0492191ca6c8ee097c3191c7b94bdf8c8e13d48cc464796ce2f5c1248b6d0a4a0bd404688df11c223ac4b5897d2b9e17c432380572a9206ec5d4851705aa19a4b3a831d0bd2451c5b68bd705ea0234470897d0ec659ec8a4464796ce092432394d91da90c762bb83890639191e5eb852516da13d47d586470a2e2f5c5b680811e2a01649f6927913e64a02323c2f5011a23844be95cf208e145c3234bdd831645aa5edc187228d2f465e8904697b313bc27a91fa97af1bbc5b343f387e65144bd64bd5a6ea061cc5a4bd1830205fc8ed4bcfb1e6028a395c1a30e560e540979848979b2a041a98ad897970bc48884b6b825e34a25b0c76f0e75151e18685469687164cc2f427fae96007c13f807e967718542f44af18032589a124c4f504911d066bc8f108a8f1dbc95d452fa9d243e21bac61d15f50bde963933a84932db42778248849716345d190ea8493428c8a582490496446c2a3805705ee00bc1ba8525030253c40dd81c72ae2237c47592cd06361bbc017957111c225f4292852f168600bcab888df12d6453c8a8874122910e760c08823095e2b344834375805e2bc427b80570a4a022c6ce88e711be238428c82db27921994475896b12fa49ec96695492c2e2d0c18d81bb24ee49fc3c7874124fa629cb35874b0dca18dc2f886dd27ce17aa17bc547208e451c1ce84f705d20bec17b8d530a320b6cbeb91cf096a0dd418d92cd11da2384ad48fac873b411c27b802f0116237c47592cd063623844be8b3b0a32368c403948b251e0e749484b3b805e022c46f88eb259a0c6c297898b1aa6201ca45929295e30bec28c9156931717fc3af880a8497151c27b98f71da9092612482fb04961bbe28c914c849714748fe42498492151c28e90470a2e00bc04588e112fa238ca2e88df11d6239c9e485a10102149426891fd16864804377805729e6585caa4900323f206ecbb194111f0a47fc0bc824a8ddf13dc5784249a296147437785470a2e0922403c03f0d81092627b80570b42020429c84d109c247f46a782fb2b020b6cbeb807f11ce237c47198f51f0a044c9e488eb28ba4b34aa4831b0376522cadd920111fa5b3c3af89fd015a092c12491ff0ef22a1a377c4f70a8e1384c7b85390a2e23e2323c60124f118ee93e85f32509151e2778b6b1316151c72045b1ab865e9a2a3c98b0b6246744c58547216d167e04095291675151e4c5859f0c761bbc2a3463b8a5e46522cfc5170a8f262c8b9424baba2629c38088070c76191c2a3859f0495262e5b0911a8a8f151c4c54bc9905623125b0cb6d21462f2428b94e911c225f417685250eae237c4758a0116c214645e591570a325d34b3d904730da3c5a5e5c52f228d2ed602c8bb4979316c48a74bc58c020604bd24bc3904634949f44bb5a7aa0d822b7c7e30add16c687f8b6d0b62446c28b8bb509ee14946a98bad0a32411c8a682ed0ec65d348a34bb58a2e14945da8bad0a32411c871974f21d12ed627b8d408b6316c476a4baf9e223c5c3b1967a975b00fcc384b438ebe62622d8caef0b611bbe28c91068b63451c5a1919916862db42d891730a32466c02b8525216e560446f88e111d625ac4be80992a920c6c0dd91970dde1d063ba88610e8219f4a3585ee8ddf596c8cf45b19686)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10345244b8b808a1c8c667499f8a3207041708111133e334452f81ff0826471c02286ed17a65b24aef80ef17da00740108c8d07ee0a0c664871917153346170804505022f4cc2441118a323344c0d805f008a0442668c0450502008411f80eb302653ea4cfc2e1133e1464668499f83823ab44cf4cd1808a333eb1582810036323452ad5d519dd104e0e0851914aa0eb465d84130aca3336097822d126b12b4c2994d2905b614c39f441394aa0eb41d983b505c2070428c8045105a104c38d828300361dccc66441385c20704376851914aa0ed41d983ad105a017c15b8045048e096c6258d9909d2008c9bd841310d64c3c984873f10ee1f4423b847d08df291c5248a5b14960fac404846e88274dec435873f08ee11f4209959531be247e68691d28827189c38c88c4856f32ec03582e1008a0304123828100ea006cb62930b18f65cb46cc83311482291c52983bd0f9a0e2c20989350516247c52282b708ee154265dc48709061cfa416c04505ca0a04010882c94ab0b8428c804514aa32ec1414a5594aa0b840228bd32bbe03bc00e802101660a046648ccd0459302e60584e8999b08dca9084e899930db425f93e505274ae4149437b99920dec74d4cc9831605cc81a4cc58fb64d0a5c5c3eb17162e245c6849f170d295628c82e1008a3314490899f00be606c088c0b32ce604acbda8110933f0b8402280c10382091c37683691b3202d4075972b26310da652b8a4714a6292c3e683bb071624d4498899f13e24ab452a868f2782296444d8368998b0b8402282811977008411f8045198a604c2b24cb19d0a49847d294eb23e932866508e7b0312374a650c18b030a3e725f6cfb917da39ea64ecc69157d07060e0913897c339ec5f08e7c99170b346454c9987b201d256ad30b15aa13a264ad7cf02213236bdf84e8990f53e40114bd38c524e425e3c8610c2a232a5a9cd5909fa44820e0c2e1190e07023b9c7db2f9d1716aa8932319c22214655437b82ee37da198cb5306621af46c6433197a61acc5e341c186620b841818519214e32641fb8c8d038219ac1bd85c5007a017c166856d0ee609ecc6394fc8ee700843899839307d171617081c1191a0cc40da8d990a321dcc65d8ca1098f325464e437b8382323419896a703ea18dc0da8d9905c214643b98cbb147e328475c91cb038e32c20e0cc8d2d4e3264198877305c20c0c0e085c519920b2cb328583140e17bc39c8861098e0dea664c2e106061dccbf3871a8b8b32649d081f3076e17120e0c1f5036a3664637861f03822cf2646c33105c232640da8773060614646648c8d1997011400e80210166599413d8393077243d49394c8d998e32341c9837f07b2577a664c2e119320cc40da83030a325f9466380b331b5331e022972b198932661708303193133161dc94f92ce613a2649d8ab1bb6062474d4c8b807a62c2642cca901c201d2505cc852c0a282c645840b19252cde05a8045166e276498580f29983231430e4cbf8a0213ec6bf4ca39b6613f490a4c8d859653e495a433185c20cc4643d1bf194530de61b8c87191a105c6574c87884a107c6434c37986e317c20d8c4299633bb47738ea729d636ea653cb7d0e7d0cc63b982e1066206e46538cbb06061c6c658936d0596438265dc3030cd609bc9ad837e996350e438d4ca7866206e40bd910f19430b841818a431932291c212840b14b650dc52443318ee60b841818ca300be0cc41cd8b37277a53f2198c2e106060b34198805f1896011405a972b194e32a2198c77306623282653c2e10a32329c02f80e129f932a6b1f9685285532162448c852c09329e05a80452afa03ca651c5190ac92afe55f8a9b084a102c57f94371591328639f847b06ed32766b384fb1ae1326ea95951299331dcc198873f08f60dea2e2c773192e0cc42e24c97af2e53e42744b37816a0e4ca9a943929f2544c38d491b92362cda64ac4fd0a0246e263fd7f323e90b8629082e098fb155c7a74c7b94065bc41fc4c79a75e467a63bc069161d31ce43c916698df4f842f98cc498d71cd46c04c4f961e0edc2c38a8488cf080c2334c21890e560a5cdca911526100c54a49a3ad9e3d82477c04f15d50b8617091388bb717ec82342e18a3a0b82297c76f0c390b86851914705c230846a942e18a0238bc6278c0f05c231bc2f9858d29920c6c343865310a200bc29785190a4e13f48228ecf009e4bcc57588ed11de3f8447089a32b52176c7ae86e1837651e2297c58d0be6149cab888df12ee31ac27342e19c5e313c60786e105c214bc2ff86010be200bc6398f150a56013c8cc82ab29d20bb447388df11c614f49ef88eb11ba0d7c9cd8b9b00dd31ce84c9059212a157c155831b0a7a4be2170cc4f18421b847178c0f18e60b84297d4c90a320c6c27e8ef31af623b4470852e85c30b8478a928123320aac5d98a810c2a4a32639ce2f189e00bc6078c6f2992146418d84fd20d655c446f88eb1af63bca637c4fd0a3247ea370cc0f0ee631bca64868725a20cc4af094f9058e1b74370871707b60dfa637cc2118dd31b657d888d15f9313e7178c0f184231b46398c772d4e313c6b04c7793d630846d04c73981e27ac638c501229531b66078c6d1842452403289e718de1a1c32985e509d931be28c8cee98db38bc6078c210a025a9cac4831b1a563582635c5770bad) (ReplayFast.packedGroup 6 0x6be068876f01fa4d34170839b0382132485381af0e461b640f381b501ae03a45be81610ce60fd44ad87b92a2e28fa0f3c4c9280a079a36cc1c1035e1c8c068876f01fa4d3417084c9090e11fc24183b7036a035c0f686730c461c3436c43b7899254646cc8a4b14a6290452c8a45092e1adc1a69058835f0b8407e8393038203443b784c9008a06bc52f825d04ce0b949e18b09203206d40f98d99176e292c5248497080a410a0d7c0d10ede03f49a682e1072607042648045035e0edc0da80d701be2df4b9581610ce60ee4a1b94a5147f189c36ccc6915721b648cf43b789922edcb9681e79b32292c5298a4114b2125c35b904c835f1dbc9a682e10726070402281af01ae5cacc5641af85c20e4c1a4876f09920edc0d783f703e636640598a4b149219cc2028b08835f0e4c2648045016a5cac339943902be0ce41dc8a0303ce188c55c919f035e1b6448d97e117c11b663118c6715b20d4c54d43b787260d2436c81f3076e325a36cd1c723a61b641c984c9008a02d4b95815f0772280c0f386232a050d26ac490190e6a5e6207ec0d105c203f4388959a81fb070409f872305c203443b780fd069206d405a92a70a3228fc3118c9d0a792ae6098978c947f189c5f8434989922edcb968d991496291c5248b5908061324b968d991496125c69b850120cd03f60e0813f14be1c8c170804501a21dbc2648a3f03e602d4b9592a70e1a4c6419c94e10c4e11ac09b80fd22d6474c36c8ad9155a0d2454d4a3f98d6562209fc2e101b30344069c71104f9034606c80d301a204fa4dacbc929662312068c05f28525dcc0da80d1040504fe06c805f05c2034c022813f01ae037c424d4df00e904fe06c977b027d102e424840b2c49212655c8417158904fe06980d9036a0b8405a80452e56017c6258ca901c25dca06cc1c101b21c8c09f8519127e2952416cadd15be22045714203997605840fec3f518f504fe0e080d90e460eb41d982e101a6011414080210a3204fc49a8a55040603c411387ff10021f44c92413f85c201140e080d90e460a0401080d3036a32ec09f873f08fa058209fca032fbd036617081c101a607f406c839b0726035c06f94f9027e06d414f85658aca23042e0ccf10e7d1596223884904690a7e339871a827f0584339964281b30b840e08519008a04fc5e98abf01b24f04101962881b30b840e08045157e034c09f818f07ee14645e981fd0aca03644f383390e7e20b4a52829f10ce0ee42e089b5261a29524dac2290e7120b61fb882d136a28fa55fc3af047e0a4c1404a3f846a0ee49f2930d04fa0ba451f91c72baa123a51fd5d516a526d652f8a54905b08a45b387388acb0b8402280d3027e063c1fb81c117a607fc0fe90a70dda03c4b148eb7003a02dc14983d7075e33c439f87190fca04dc3dc91c722d621748e98769159e2c4c58a849f15b907f606981fd05c20e4c06b80452e56325a0fec13f17a6070417085190aca07f4bdf8a85040507f62b2813f01a6086c0c783f7038207f40f0829f105a267e46083390e7d20b628c88670b821ce609b853d898e471a0fec0d30aca036417081c10a3204fc10d821d031e0fdc853882d14be07f4ac58065254e1c6c39c88cb0a7a43f48e38abf17c20bc45cd48bba396474c2fc95028a7b131c92c8abf0a7a2b3c2058ac08e731ce4662854b09d920b6170804505020f8c11f8c968acb0b840e080d3027e063c02280f12c52007405980b705260ebc2b2833903fa1cfc2f284e88acb4fbc2afc5872c69123e73f8c3123dd0ade6418c8f0806329209bcd27026e102420d8ab883f7233442e94b2827f0b8402280d3038206d405a972b027e279c19c8ca6827f0b840e080d3036a02d4022972b0a3207ec98c8101027e0f8452a41fb81a606d428c82e1038202d4022972b16ae07ec101d3c12c5632320fdc2e101a606d40a981c1016a0114b95820306721cfc5ab8519091e297c17283d703f6219c43085c10aca0ada247c2e103820ce413e882d0892157c247482d87c6325a15bd1c716b2349a101c2e101a606d405a80452e562d5c0a980651e86079460540fda38e2d6454a8abb08162b12069c2e1056e03f410180d30827017ca7e420385c20adc07e805f082632ec02281c102b6537c101812f00f50a768d18e4722ee30ac77242039b3224fc02f807506622bd42a8919881fb104c65d82e1056e0e4c1cd81c1214e03f428c829d016e034c3dc822d0406361a14ec2e1056e104c65d839b038203f439188bb053a20b4116429d876a0a74a6948bb85c219cc170839307361c6c101882da60a2952101c22f045a22ec424882c81fb0704209872319764de417082b70736429c5cc80fd016a02dc0698d990f7228b452b8a53148228fc43486b30e7e11dc52585510406416207ec9e7048e1bb40ad8d9914ae294c5208a3f0d66267c33984e5149e03f44da8a4d2e4228b40368d58933f36645298a570d662c241aa904d1fe606f477244138a32104a358cbed238d104e17082b70726104c05986290771104e15b841305c10a4e52f829305c9104e1c98cc6856f0b840e0899f075a32ec28c8b8b199a267c17081c1082614645c5805f238e0adc66784e919a202d406a8e05149a295c52984d90d6247ba668c04501e61dcc953871a999f471c170804501de53844e7930b1c0a1f6c63d840d948e)) (q (ReplayFast.packedGroup 6 0x22a425f88c105c922b645581f9035e1dbc11b88a7118222b21b4d62306d122b60e087230ede297c62c882b18f61c6428c8b8f0a7922ae0d7876f01a20b8428c871904fa1ce62368a5488d74dbc4ad4403abaa1eba0fcc1af10561dbc43b80d103820b84123817b0372294c5168a5708d61c8c14983df07a20f5c52c8a4714961abc0fc840318f62922235c76f14ae294c52086b308d60d5438c8a4288d7359482c81191eed06be1708413035d0ade15b8269992232242078cb4835f0b843b7871b01a2070449081af08d6099c1348a5f0e461ce40db8abf278224a239cccc9046d11ae06888ab036e06bc0e0892105c21dbc314892908da58ac235821b095a22b42e0446b81a21dbc0e08921035e06dc314892908da146411a846b0e7124a646688c30436280cc0293e4915706bc0e080d1124208dc11784ad097e1e0e3148c96835f0704170876f0e36146431481af04b6099c13482e527821e0c4628a030e7106be3b7851903820344490862905c224a410e8229035e295423688ab2c5604dc50b873e92531afc15f87af2d2657549f288ab045a1cfc65d81d506711afe6778c290d7d2486170876f0e361464376817b0372294c52b892112522902490c877048e099c134872312422afc23793c1142924a63598cee8f5f24a43d74a3f919223344319456932b0064c1a437185c21c641b8495b8e3209f205ed0a70f7231ec05e4957a38e472c5cf911092532f546ec81891d290fae1f58e3e923f20d44158c7b215d227e6d78022909315b4c089199174e2eac35b8b4e901317fc2fc929509f6480a401c1d7192d1f06c0d84e9288a4dea3b9c899113e32e2339d72b0ca305845018c7b0e7e0fd419c41fd807a5a4c2ee8af1303632ec0fe815c8bbb056c0af972b270e2f7a297d69302b6332457843518a5e0d441a78b4c8a5f2d241ab8b78835f06bc8e343f794065bc41fb447d90122aca1e3c803078e339c44d8cae881b474c6498331242a36cc27e926e87d730f48b843c7912a224c4468cac86f7227c4438cbc867f471c8b588430ed2338a09fc0fd23ea177424740fd997e328a06cc3eb170e2e342048b8881a3070417080d10ede03f406c839b07264d3419f93bd11ee5c84097862927220b9438681ff05c2429c37683c70466121c23f81d7019e04fc1bd8682878f088430e94052a2e21ac3dc80cf3072467c8e9837b08fa2914525834d14810cfe068870d01a21dbc06c934d05c20e4c1cd80fd008a0704853867301ae063c297833f081a5cac172907b09d2194410d84c508f651141e387728ca3459411a86512e26121c3e0452f80be212219fc67301fa08a410e82e101b203a406b80d10ede4d341c9839b0382429c123852f2a2e529431482e507721ee44359839019e11f40f38711145e2a8c53b8a9d067e2a3a45dcad11632102456f47c18ee6033ebc680cf2a1e2b7a3b9c1e71252459a339c2e101b20e4c1cd80fd01a21dbc0e087c10ce6146402f8bf70ee61872339c1c101a21dbc07e82e101b20e4c3e086730a5d1f061179621046d19ce1c9839b28ce19cc3b9c76f214e1944241c22d09061784c1c87b88a5f14bc068439995160e6454446d99482294c52c8a5b14ba1adc63946839492296452d849f1495198662f8c5d1122310a263c05f098d19469d981e303ba60e41dc87b90afe2a12263c73325fa13b20d7c1af2399120e2bf84ed0e6617ba06cc0d900be50a407e440d8e2203420d7c4fb236904fe8e391d3185e07ca06cc1c1027e0b8439180d8827f03f40d7818f03820b84068876f07ee04fc98a8bd3081a566c75b851909d21dcc39c440d8e1e04dc8e38519098d0f1e6348096835f070417080d1035e1c8c06943bb964e296a1dbd1d306f610321c5c137221d06be0d781c105c2011407e80d10ede0e2c140931517a608b21c5c045004208fcbb841af81fa03443b782e1008a07040d78723090e11fc23c81e304fa0a043878021003604dc07591c704425b1445d41af85c25ed402280fd01a21a0c38882828223011405a972b206d03f6170804501fa017c08881af036a037c625825d00e906be0d782e101a21dbc08881c109920e2ca028d991496125c823438ba69a1324243847f090654646cc838b04ce189c5288a591492292c52e8a45161222741e3880d080a255a1c5c47f09060eda0d7c2e101fa017c0888393008a06bc0da80df18960974a4141f38f8220cc673887f1959079e4ca8e2e835f03f4068876f02224d3417083930a3207040d781e7303602cc66341af85c214640d7839300be01141a481f317e60974a4941af8726011405a972b0772514cc0e411181fa017c0e080d10ede1324170824702220eb40d7862710020e2c0da80b501a64a9cbee8a030bd61c346348ab9186e474a1c5c62709920304a028d9914a6291c5258a5114b20eec3e6838b113a19420d7c111038203443b784c905c2121c23f81af036a07b431187110e1a09f409b930f1572474a0d7c11108fe121c0e080d10ede13240d78d990db24c3c3138a591496198448f46d988fe121c1d682e10ede091c376827d0c4e20043878ab908dd06be23f951882230b8402280fd00be146408881b5016a312cb958ca9035e4c2c1fc97de835f034417080fd008a04440da80b52e561c4413e82d1192d03f606882e1038203f41c981af0ce701a4172871120f5) (q (ReplayFast.packedGroup 6 0x2f406881c102be1c6c141802106d206e40db8115082619ca1b4c2e104fa1c6c9c0824728720afc1fb8a4314ae294c5238a5914921abc537415f85c2034c01e80bd01a207040ac82d104b60da40af81b70e32261c40080ff080604da1b4c4c9126a0db20afc369057e0fdc52b8a4b02be226c44a98df14b229ac52d436985c2096c19cc2d1007a261cc0d8403197605720afd1d3192634320acc2e1318a034e0ac870d01a60704068872305260ebc0ac80bd02be06e40db841313ce0ce4986426d905a09b444d888916350ce619c873f16ce203c2ef98bd07fd057e06981c10e460564a1b815e85cb32848e3426d9626221458b415f81a60704068872305260f4405e930f262a057c15f8a57149629645238a4911361fb20afc0d303820b84391829307a2056438c8995287105660ac81c1017a034c987931501a20b840af81b706d2280c0aa80cf0e22107c1e8826d0f420b9220fd1d3081b079c1b8ca9512d22a921b4c0d102be06dc0dc81590e8a070405e80d3261e1c8c98a8a5f05c21c441b4816100320084141862918b10da60b1821d02a207641b4813707a209741368c8686d3474c42187ef12ad057e0ac81c1017a034c987931501a20b8437682bd019e280c0af82bf18921a0a15ed1d319260af45258a5b04ce106c523415f82be057215ed1d3192607f65258a5b083e290a0afc72305c21c440af801900420a0c1e8878282b30b8428c80d303820344391829307a20f741ef83af017a4c5412386ed01fe04dc50183f90e7e63a43da87ad0672324c2b9806501424ecc0a9836881ff471c8b591d30ed2036658a8b1311222b72069c1c101a202f417080d901fe034c983870d03fa24b410f86ad11ea0ed423d847500e21704578815883fb0b8406880bd01a64c1c0e080d901fe07f40db8227043210dc870851902c2280c2f580cf06e108865648ad908122bfa0fec0d305c2070406880bd01b203fc21b827d21c211b423582bf02b6057c11081d914062ae464982bc81a7036406882e103fa034c387956e81a707f417081c101a202f406c80ff01a606dc10d871104fa43842f0816081a707f417081c101a202f406c864f081a034c1e7c46d079e131423d85c08c9f0b840e080bd01b211e426283cf01a5170615f86d883fb0b840e080d1017a03640fe81b70e1a170421b827d21c241ec0b0846d1406033c8cf84eb0e6a079c54a8a77069a2a3a2e0c2e1017a036406881b70e1a070407f81d90a321c4413e907b08da0dc4067873309d514be54a889115490dc60f381ae857b45ac8e98843179a19820fec0d90e1a070417080d1017a036407f8237045a07f4236843721c211ac15f815f057a0dc2235ca4b1482294c52d8a591486224412744378e2203621b8c0cf0567324c8e941fd85c2034c06c40ff899205ec0dc8a4b1482294c24b80ff0e1a296c20d8a4708da296444886b7213103fe8b58d370566419a06cc0bd01a2070406c80ff03fa24b410f822b07b224d447a41fd81fe0b841b8878901fe070406880bd01b20dc410c89e7036e0b8438d81fd07a609cc9978672880731ec40983f511820ee21b8c0ff0382034405e93072baa1ebc2a88a4b14ae5c3452c40ff8382034405e80d905c203fc20181b7043611ac21b837088d727dc38d846b08860f3c49a446b95e258ac0b08c7b102611d42e0440381fe070406880bd05c211ac170851908061afc15f840d82b605742f08af08807036465d8223098a0f6c206840300e5104e65d81d903aa560c198c8c1270e1cfa07fc0d101fe06dc0e080bd01b20b8428c873903fb18a4578962b09d207f44f3865083fb07549c392fd0e7d06be09f91d281ff070406880bd01b208b411b85190c3a299c35f40d9899205ec0dc85511482294c52b8a4b0d66125c82c40bd81a20b840d780ff00be02f41ee82c109d20414b9393e501fe06bc068876f05c202f41ee805f09d25c9c08293f701b220d44159305178e31ec9bd92b919765f243b782e10a3215b4853891f057e294c52684d9223503663b7871b28464dec95340bd81fe0b8401e8519035e1dbc06881c1081604b405e93e500e260ba05ec1c101a21dbc0d782e10a32102c06c81b7044e08643278835105602f206cc2e101fe1dbc0e080d1035e146420590a701b220d448f9305057e1544198919881b3017c3b7942301b211b414f88c526f6218c54292c681b304540fe82bf07ee154406c916a881705ec0dc840b0aa2235c478440b8ada07e6c088a4c81ff06bc3b781c101fe0f74391829281ff1c7437682e1048e070406888770ede06bc0fc8413043e12b425f89e729f203fc454899e81ff1c7437682e1048e21dc3b781f9095a087c496840b053e03fc021440b85c21c6c28c852f0815104e38e86ed05c2091c0e080d110ee1dbc0d781f9082606dc11382190c9e1e26ac2895a8c9f1dbc46688c908da218c42e8af107fd104e17080d1035e104c41a93bb12b5104e38e86ed05c2091c0e080d110ee1dbc0d781f9284614643278413003a1dae9bd84e88c9f2334be38a3f0f122a12209c22102b6102e15f86be83f305ec0dc8a53129e2fa452b8a410aa21acc6b2918f0ed613f44ee89890c9d06be1708413035e1dbc06881c103f222ac3918921115a06dc453823502a6146438c829307be0f446778cdb081614f2453c7230ede229cb3e899e9243) (ReplayFast.packedGroup 6 0x2e541a98833111e32f2101c2030bea17fc8c6407380e62152101d1a10bf2462a0fec85d10c65a04a7c80230176153c612407380e62a1c1a38ab083f3090c2fd982283cf1464255418d831a006a0e0cad915f6222458040df896a115c240881301bd06360ae8b1710fa2c520aec899110e2c6a0accafb15fa1af454040df896a3002068d8d3036101ce1aa834b14f1006e6368afe80331484039870900e60b84335801b007a04fc068805f038200649ad83a701be056496387172d0d0566170805f007a19ac9ad866d173201d412f981b130e06dc15f856d00d6043c5238a59145a293452783c102450066039801b01a2070400c815c827f4c1402f86d500e9006602f82e1007a19ac08a9857074206340968019036e08641138717027e1f0495a4019831a04b4170803d00be006412f84e9129a153c0ac80be80330634170866b00be615c1d087172d0e00649638203057e0fdc2a88b8f22d50636170805f30ae00f403a82c104be06340db8987256a1c4c1dc872102aa2d020c6c03d045a32eca49981a82bb0344170801b007a01cc33681c102f606e40ae818d05a2097c305418d8ada15440fc415d80be53f4170415984be0ce209fc0190ce503a602f803d00f613a412f810f3035034600d80d105c201cc0e0870900be0e9cbbd80df807a130ca1993fe81a3006c02f82e1007a01cc068826f04ca4f0c03a86890045034603987090036017c06882e100e6037cb4380e9285206d2074c05f007a312c05a825f0406321206fc03d04d6098c4df8b6c81a301cc38480d081af233459f88c4803701cc384801a81a7327c711401b85c201cc33581c10036034c06f83a701ae06e40db935b0526086c00c89e701d2058206bc2e10036034c0e080df0526035c1d3807319360b8400d80d30382037c022829301ae0e9c49c80730cda429c09f40d781ae006209fc27b01e2007c56a40df81a6006c17080730cda070406f81b70e26443c0ac846d02ba05543909839102a217445d813f03ce0634446889b15c1063656e8acf08122c5209fc52f027d057606f807302b20b8413c81c1003606dc0dc951300ca05740ec867282bb0704170807302b2037ca8980650cd60e841d683af08da443c00d81b70e2606e40748161043a24a4634822082b3443c03981c101be006c0db871301a6282c0a9815513ce080c074ca03133d037e00d807302b21c4c07480d701be0b841c980732a2653e49bc8cbb040613940da8b85298608d4b40893f10d233020acc0730e26034c00d815d141605640c783f682b3034c0ae8a0b03820b84022801b02b206d20aec2e100e619b429e4159816a054c4f38672803701cc38982e101a6006c039866b02b24d6c0e08293003205740afc15f08462b0c2148a9082bf291c521842514b505769ad91c722d605740bd82bf0f5e07fc0a1815b0ece076410f822315822c545438a3b23962bec15885f30319006600c980c82bb290c52b8355148105660398713003601cc0ae98c705c209e4137846d0382034c12e815f03fa05ec11682bf02b2055c2ee425d803601cc0ae82e104de11b40e080d3057a057e17080ff02be231442e89d882bb0b8406980730cda1c4c12e853c8037034c03981c105c2057400d82b307ee0e4c1d384c311ee4594a7c866b067e111c1988564867f0e9c1c994f9098a544c05b89df2d010ace1708073003609bc06981c102ba0acc1fe815f057b0af419f841d08222b1219fca93080e2a5215eca491486101452542b380e60b8400d826f01a607040ae83f702be327c5248a4b0812296a0afd1c722d61544173876702bd006e06981c105c20114039866d214e0344149827b003e2b5400d42938e460f5c14940d180e61c4c03980d30382034407f825d88320dc45258417148d03fe8e3916b23a603fc3b4937702bf2b745508353150d03460e080d305c201cc0ae82470dda21dc1fb8b8f01a105763368b3682b319ac0ea90330e265a4c0ad8a0308060064010815908da09bc9ad98e9118a467c15981e7168e2dbc1ab8b6482b309ec1ef83d731d2231415981e711fe474a069c71700e5034623791c722d60b9c3b38add159e2b0423e8b14819f471c8b591d310861da419f8ce110f2339205ec0a127aa0d22039c0d300be0b8401e80bd01a207043768073057a11b41b4936d0e2205740dc81b703fe056412e802323e205540af8413019e474c0f388bb152a2a9424f8a9282bf1ccc435985882bb017c1b483a10f624db4236803d076e0974011815d057e02fc6d78a43076a13b40f384c50e66033a0aec25d00be0da49b6846d23e20f3c0af85e108f205721e7c4c717390ede02f836926da05a4236803d00ea43841db82bf079e11aa1dbd3292f26056a15ec0d100e6034c17080bd03820af413e930f076e06e40db870d05c200f4141802100be0f4c2058413844a01da205c0cf083d0f4e2638a0302c10ede38682e1007a0a0c010816904fa0b8416883d3099230242628d87168a4ca415f8b35076d0f4e170815f06db1ccc9fb42bd8e2201ca0afc0cf057901ce069805f05c200f428c80bd01a207040af846d06d24db41d0871b0f5a099c0398c7b00ea57540dc8227044a4a341e380ff117622644478b1486d300f416883d300e901ce236805f007a099c03a95d527761ebc94687dd1092102c039822b0aa1057e06982e1007a)))) (q (q (ReplayFast.packedGroup 6 0x198c853813f140e218414286db298a1f44b1586790f7104fe3b6868726f2194c33194c9214e560c5b38545115236c40fd82d3050a1604480406980321db417086630a3a1a1c3298b1114065da49bc8521214e01a4503886110ce0a1436d94c527622bc4b1584ed0afe4bf448481612e56011409b82bf036e1f12034c0190eda0b8433196590d0e194c5888a032ed24de4853813f10ba05a458782c300d22a1436d937b27620a7c1c541698d0e019419a84ed26f64a9c36d87f70fe60ee42c087b8827f1a1c9bc88710f6a1eb4627868726f2019419a84ed18764dec1d892a71ae50456af6808d02e6402a05ec5f923f202ee27d92808037019405e40198a3a0b8400c81e70a3200f400d854701760454313813f057a05a416684cb08f611e42f54169861a09f45bf90e126de10cc2b698392a2a599a09fc2e10a8e189c853813f10d607f40b487b90afe179a0b4c30d072e210422b847f0bd504fe17085470c4e04fc168830d02d2017c1dc858309d104fe170803d00be2fec5bf807504ca04ea08ac2e10032006c2a380bb01d2188c0f3805f15ee045457e803d0a3213a403b93270d6a5fac572411585c20064186801b0a8e0aea05dc2e103ce00f400c830d003605a42a3805f0a32429c8df872b022a15b415d80d1027e086c96383b903e60774a52802101760a0c198936f088a120a10dc86b03c607f43dc857f0bdd07f641883f1307107ce01e830d02d2429c96383b903ba529401080bb05061ee411688310671045608a82e103ce006c00c830d094a017c1708169007a61ba08ac2e10032006c2a3861d022904fe1cb88410fc9045617080190036151c63480190036045428c82e10a8e049e19f9144822b045417081e700320c3400d93f7024e1c3456c8afd11362bea093c71b0e6607ca08ac2e1022a006400d8547261d045617081e7007a017c00c830d003605a408a84a52e610456170801b00320c348708bfb03ce05a408a81930441045617081e70a32006c00c8b7f0a8e31a430e830d04fa4d3408a91bf2d72049c09f870d08a208d424295d5053a0d2c1a8823f043d04fe17081e7003600645bf8547061a09f48df871d0e360db4634861d269a5ae4200821b043e087421c826a824f079c1708019061a006c02f82e1007a05a4b9840e984ba090c12785c320f102de02f86292e61006e170866b03ce00643848713003602dc093857b0c4e2184460813f0ffe035c1d3898301d104fe0f380b705c200643848713007a049c313866b096604fc06b412780be00f41868127074e010c03b412780be00f4c62826f08be089c03b40d185a20e34258813507c502de0f3801b0e261c24170866b003203440fe87ff016e0e9c09393dd0995049e0f3978905c102de170805f0e2614843358519061a429cc62826f256a115c09380b701665a041f8981a84f300f403c42658b06591a0fec2e10032079c00d80d1007a017c38985210cd6146418690a7075e0eb416896bd071a32640fe423f8ed249420fec45708be049c654819930f9049e22f84570ada3ed40d885eb2ca64ce2068c7d7237e156414992ff10ce5a042bf8a850bd24b1c13c81dd30360ee425883e2803700641a3801b17fe187a00dc2e10cd60da40f387ff0e120d1c1d3803d0e26006c06884cb118607f442e823f2d020ee42c098cc81a3006c1b48709068e0e9c17081e700be19ac28c8019061a027c16680d1072a332cb469687077232a40958c951a5207d2068c2e10032079c1b48347096e31a404f801b0cd61ffc01e87130e12148428c830d0ada0b0437c860b02760084132810501a211740ad934902ca30cc5d88bc1174a2cf40938bbe85830b8464581e680370b8433583690032079c3ff8709068e0e9c01e805f0e260c348df84b918d2010c9f982c104be606ca498cf115f6006c159c2b3233d010e09680432d0e4b1a1b4c34705c2079c02f803d05a232621a3c2e103ce00f438987090cd6146400c83470ffe0da430e861f118a215c0fe885d10c615b4010823f2d0254041dc436985c219ac1a3801903ce1ffc02f87130e12148418688cd06d20dc4166826f05824ad422b845f02aa4d240d8873f0166549cb85437186d20b8433583470032079c3ff87090e262334186837107420e54095968708ae0ee49a496f0874304ec08298cc86e3079c02f93f305c10da6170866b068e00640f387ff0e121c4c4668c69078e148431b805f0a3246fc8cf83550ed64ad21aac30d06960da4097835486d326441aaccb10ece4a321a3c1e700be0b841a398570c3d0d1e17081e70e2600f4384866b068e04fc466434b9956316c1a98c14868f0b840f3834700320c34389838d08ae0b441d687090a424d2497f899f07c604540998fb513cd0d2629d906a868f006417087090f490cfe94684fb24010ce621c983886631c6c42085ae81b30364198889511362c62198cadf111a2b8215ec3d717f50aee9a6930f04f90ace54d834b155909e61c6826504f25252158c8930ee50a4e38488c10bd61cfcab1938684d72c0456480970f85098e56d8b07110a2c2a12ec91b24d241fa098c70b0262540c44e8b1a849f17f42fa90768487181484b85f9211908d62e2919f043e2d445dd835516d103f607e8c7e84435d7cba4421f8da237dcb678f38843b2ee45a88ba116d22ef41278bbe84371ea40f982bb0406) (q (ReplayFast.packedGroup 6 0x18742e240438a3a1464021965900325da418782e91622033c0388069027e269419e80d30216450c3aa8a631561042e19e8249044e1da429f8b1502b22ac2038d65900325da419e830f05d22c44038815f01ff467c8a280ff02162ac41918edc82bf512c0af81890ed21d548e38e8324be47ccba292668313512c58a8b1710fa0dd20afd16b07d6057c0c48753162a2c5c40f88532341062672591a72e8a46aa0afc33d117245d440f8ab4819f010cb2c830f05d22c44bb48019019e01a409f89a5067a034c24a815f22861d545318c7482bf125419e8249044e1da429f8c75196a05664be88b9103e2384af68e6c827f471c087c2492219034e8b583eb049245fc8b78e3d2e8a4602067c0432cb20064bb4833d162201c406991d3233e033c13380df228a042e3ab80ffa43213f46da40cf9b2e033c4d0824281a703649b58c69049d033e56e834d156101c602f98cd007a0b5403d8d1f026a5e0c95540438a3a010a034d13704924512021c5210a32010c03880cf01a603fc0344073a03e615a034c0690032512c1248073238e05740c68b3504461ac4a3c8ca080d307f403440ff80320f6c9a684a70a32131433584750e360ba403487f104920fac24780ff0ea21d9493a40ff959e2c542078ac081a70064067944b00e20c0c38d866b094e0c0c38d866d01a2034c913926f09e247d2069c24903cd034630e815c819f01c406880cf0e2e14640c4810a81a301c415d80cf81b201ce376913717ae4512038c52100860064068944b182e01cc02f80d30606615c634861d098a033c1da847500e2099c6a34071807a01d40388d4681a701cc01e80192d561c6a039c0190086034460b807306064c5407f80d32ba903fea25916702ba063459a822305ce51e43d740d380e60c0c0688043262a27dc00c8c17289619b413a8277260203f40ae8399031a2cd411582870f5e5b2417340738e36196c0688043003201cc98a84a9021d01ce00c804301a2305ca2580ff13ee0d04039919f22d6063406985e102bd03fe38d865b0032034425d84a929f213ac4d8837881a3034407f805f007a04fc12d93f7327613a209fc019027e01ac181833d03fe31a430e83c7155a2b645408159040904fe97f930f269a00f402f82810cea1fe440084ed0f62301a07fc0d105d2010c07f930f01b214640d740df81be2c5207fc0d10606006419e804301fe04fc06c95d5233e49bc9528f290eae07061918ab0827f0c0c00c861d0a3204fc439886d075a1eb43fd413fa69a03f40e082e1027e080a07fc66d0696036407e40df95ba106c56040d181a21c6c335804301fe037c9ce8acb01b2103206fc71b0cd6037c3fc80d881bf034400c919f067a01ca068c71b0cd619b402180192d0603449ce8acb01fa63a432f8a0b108618741e340d1ad061c6c335865b0cda00641bb96f9136203441d687fb31d245143528ca281a3006438d83772df25a0c335866d059609c2021c51d01be1484186871b0cda18dc1a380d1094a010c137981b04be08a489b8ba91961097e05989f284530344252830d0a42037c1a3826f303600f438d825f130e19ac253801928961bb40c68b3502e22f5c4d183ee831b08a40c6426f81a212c418680df068e129483e827881a30c3429080df0e3619ac3368637003203449ce826f08ae117ca9b81a331d21bb41a840d1861a148406f83470e3619ac33686370dda03441d687fb069e03641a8c351226d0d3e0d1812f30cd034618680df068e00f41a780d12b6d0d465eb8cb0869f0c3438d834b8cd61fe21a3c71b0cda042a165d89f0ff5037e290851d061a1c6c335865b0cda006406f84a70962512c25294f918d21874165804327e64abc95a974130350b2e04b80fc81bf037c186871b0cd6196c336863700321fe4634861d078e467c07e805f06aa4abcc2c92b481bf0c3438d866b0cb619b400c93bf096a5a0c06f8873021e632c3fc89b131d21a9494640df896a1c6c1d687fb05960ddcb7380df04e10b2e1d683b5096a4cfc138d8e901f9043e12f82cb255e5994138810f120105761a3815d1626220c58b434796022bf44408afa8673365459d433585e610aa198c3bd158d0c9e0438ab685cb0f5453842bba5fe0aea170c89306f50b4e3be9894858714945b042c18f9e284a157c74d055d0af629385c8853f1bb4457400f8106003a090c3c502410a762d083ca828b1bb40a24293807a1b5a141c87719e509ae26087fc84d301742344123877e048a132c083064d0976c5793f4849f18740e04243869e2aaa11fd4c525ca0b4c13e4019973200648954235807a4d349a2962b07c201d2113c5ff0bf248d210fd62b30ad036e57880db0add086e0f0987283134d34987930724b904fe4218495043632d49a4887d196d01a60f3813f043e01a41138495046a207c5708aff099208a41118a5b0312062c0bb94791bd108d690e84fb23c508b671e8bdd22fd089e8bd84fb22dd088657895de8313062427d82e48313478c7c18189236505c61108e6d1ba205c46f44221ad9e3d7a10fc809108639a490f91df2e8a487210ed17b1c7a30148bf41fd83fa443210dc49504d107f653990fa83f748f473b91eb29d63e620f9cc3f2ff2477a0f3d22723d613ec9234169a57a3e4a09fce71246e48fc8f39745238501a642c91c680330b8400c80690d0e194c407876d26f2) (ReplayFast.packedGroup 6 0x101e18c95e915411016bb195352f0e34a21fec2d531610c3e30c9331061e26fa1f5c141063231921bbc0a706ee47f41bb927b06ee029cb1980fb06ee3c5c1fe914907d617cc1bb83a107de565c843928f0807109ca9843fd86ee029cb1983eb06ee029c1fbc3a107de0fc602f9597285215b453a981f15d10fbe27d928887d70ddc92941f397b207ca1f1d5412b2e3bd21bbc37707a7029c88d4377a2720f1489c837706b6649cc494377a2720ddc1e984fd1b390f4e1bb80fb2272029c3b1828d21c6092491495971e2209c493e437786ee44e41e2c4fd1aa50dde89c914901f6029c1e9835b078a565c3b1858d0a4e59ec4be897b275a23ac1f1952d06ee42221f1cebf001e42b21e2c5f30ec60504c5783c487a744e48a487630b1a17cc053835b00be0f2cacb94290ada0f3e2678a2115d22e8c4f243cb8ec60a321e2c61f19ad0f063ae863f160a2c54a20867a876f092472c421f843e28021d6c59d13cd0e9e788822b24f90e965fb8fe0872f14d41cb43a391be23942ae92eb0de25cf21aad7670aa60b543348249247239cc2f9858d2b8e3e5409793f924ba41ec1ca82e906aa473a1d0c249245d029e053914c8717017c274937b03ce0e2a1cbc02518c10e2e71a91572cfe3da21bdc5f324f50dde76a8c81229d0d6e124912a846b0924079c5f32451029e28d80a6800b53a4473891727920bd43b182ad1a561904002835f0e0a119436140a7a27208d48a4913901e6029a143c2491cd5092eb55828681e738bc3b18527049203cc1ad824b06e31fac850435b8a2e092c124912d068f0bd429395cf12fa238404687e1005a0d1c09782492d6a05d47f18d2922190d1e1248f5e849709241c540f38ec6149ca6880f3068e1fac14d95970496145c763827521e1092e29387e1000e1d8c3f5808104950a6e02f803f053503ce1a385170a4e573c4be87e1005a0bd4470808d02c625ec475800129a2017c01f8f63025e60cca7080f31dae52f47f440f385ea149cae7897d11c202340b196b502ea3f7c1ca80f309d10d1e2f99908863b17ec70340a7a272029c11ac76304690af62fd8d3883bf19f415e40a7814e3a4489c80a7049245246d392332726077c4738665063a3c6c13a8dad25250c761a389eb2525077e280928c814f44e48a480a71c5e0c740ef851705ea020412487630a4e0dec3f595cf0fc234fc6a180070b1a2e8c6a489eb278a346418d8d2e83bf0c7428b8527004a1f842f985f12726239c9ef93c905ea09243b1922921c60aac1ad831b03be4f141bb41df93d63604954927d0d16077c0ed95cb102e513a18ecd530a4e00943f085f30a2e0dc2053c31d2272452412480a71cd609246c18527004a1f841c5c5f32f79029e33487630a2e029c9e38279144628841c58e871d1e1b942d8438b8ec6288c1bb8d5b1aaa1b942cf437b8be636721bbc5272726009447087e10c7625f413a8bae863b44e418e82492bb248b218ec517227245241bb85f11c5e149cae7897d11c20bd4a018d550a4e573c4be88e105ea0234a0196b502ea34cc6a6993506390dde89c91490ec60dc42f98afa86e327846ce436d8a966332079d37b309603ca1b4c58b0762161214dc4e927ee4dec14d83690a960d3cb3a4369a55630321aac18b0ac50d4630c883f155d0d3e3d89920869716340c085f70ac5029e33493c704f2029cb1a43479b0219f4032951d2f0104f630c81a9097220fcbe38237119a0f8409e4341804a5952187c05d00b64f92186cf0304564952181c05f0d9e13aa162c0811d863c3416294e885c30bd471642cba1760e8c03d42c58a6628e215dc2ef05ea3872159c63332750a36c57986a846b145c11a4287a64e59d2140c249271a479213cc687322e139a13bc35b124e0c82053c669278e152c2c383b1076a076ca9d80a684eb0154152832305ea1aec31b86dd0cfa0c844e989db11c223cc50d424392fe090c4bd42718ec60bbc324860c84df0c8c190425f85de5d6a127d5972355090e00493df0cca0aba11fc249245508d630f8c6f15f508ae17a874d0dca0c8c29b86bb00aa4ba44f68a012a865adc397828d2cde014c23989c084530c4c5504227ad4264ea10fc8f304c9081601882f53056598a101c2f31046272a0f3c12f13e506be86b8e750fd6461a0c6c5372a5d03a631180e915f5062618d950c82bf3c9c4fe903882bb14a403840d3a292034c89c41598492445a069c51d02161d4c2fc885310ee006430e80d319ca12249b9936b078d04fe01b8385015a155406640ff85e203fa093c33d1561042e00c914e81ff2734af640fd911621f421840d399ca512c6554073858a500a038c5ff183501a629b88eb2eee1572021c04300d2146401e9145024e092416a940b226d010e28e804300d201cc00c807080e701cc06982d525ca531410f40d3a70208d2039c03d0cc61c549bb9345269a01ca068d5510b8a034444e888b1a0903462e29551196e220c65940cfb1625fe2034c51d00861c64067806900320cf4021866300324dcc30e8c69047e2bec0ae82b2819f010c38c851900d20064021937301a6033c06840d3867a03fa068c2bb04d901a6021830300d2198c167823f1a3d01a628e851900d20c0c0218713074a03f2067c61d116e0572034c04300d2006445b8071a6e60342034c04300324dcc1818069270247649a2406998d2))) (q (ReplayFast.packedGroup 6 0x60cc27482970b0610dc9f296c305ba46bc9579441056d002689c83f10086043c72882f310460a1ca6d8dc3086e0024747410fa272010c1f8812f0822043cc1982a529b63bac02a843723a110463b188232d6a062c9f488e711ca142c9e492eb0b6e2b34c3443f18086185489c85c707e2104421d91ce88230fc402186152272171c23e8249082211d423c8e7288eb171c30a84110ece0924097803b245e11d402f83fd137e46bc94c9937282111f61f880430c2a44e42e3843b8ec610421f5d8af07d5104609780c103fe01ac51d811f15f50fc68879139082247f412485a107de0fc49174411825e00ec89c843b0ec609242038e5d082239aa21dc82305e61d8c01d96b503164fa45508b1511ca142c97585b70aa6522403e843b01e111e63ab87671d42565c74e447585e2092491783190c2a04bc06085c703fe01ac23787570ece11ce9fb928f0d0e4a22115c22b247511be62d811f165511ae26795a70b2623a413244698c923f5a0d0c2491d623ffc8078fd304e24042048c615025e068411b84b901210c4627496a1113d08bea05836127ee219425686cf1195024630a8039025e068411b822f01225b0c25f9483326e0c4215bc8c9119a4adc49f82b688c743740ba8fd4888b1a1434593e515f24b3a1d2c4b90c2a0e9221bc615084618a42ac92c68847565c430805f0c2a60cc27486292b2a160c9f241db8972076a1d2c1d9032608ca181c30326490b2646f88eb11ce19949ef822b244908163ae863f0409076e097842283af3ccc7d18f8b1d563e842c984d1043d010e0538521008505b612492288087029c28c804282bf092485040bb805e5cba021ce2f2272010c05d815f22e6074c231415fa272010c05d81d30492478489c80a7008602ec28e824902da09240e9815f2465074e02c986482db0164c32922a82bf0064bd5856d088a1d5c57485270492016426c94d9160a057c871922905da1fac4f38d81154217c49ea81db0d161c54a2740bb814e14740219139014e5b8c00c82c92f5615b405d920f03a610dc57483ad2b665f0c0b68a572f4a06dc41e8a7b162902ee0eb80ba859331a430e878715f5075e22287572fea56241d6831b02be438c69592788087029c28e804281f33ebc78c89af2051010e87f91492272029c00c804301f20b248ff875703ad0b2601d812f0a4e09248fb91e123fe17cc1fe87570fd6431207cc01903a603e40ebc5271f0a1aac8fb40f9803203e20e9c7570ece484a07ccef323ee47ec8ff83230ece34ac45883a52189010e89c80a70032010c235812f0076092407c83fd225503e6097803b0062092407c875703a611a4788922921c65d4c15298b083a704bc01d94792d92075c0e982dd31620b94a4140f9825e00ec1248f19246249f487598b129d20b2446f985d205251e4b6481d703a63162021d1390a4e029c00c804301f211ae2228757228e149c2f9967f1ec511167d792bd24f9057e29385f32cfe1fac7ab4043803231a43c380430fd643b207cc0f9006211ac42b815f09f61112235c03108ca1d5c60c84698a4e17cc3f58c5481f304bc01d80c100d6063c7e280b517ee5b2433b94dd127e5f3c07c875708c903e65798a3b162603e4582446589f64a2a22ad5c12ff1111e22386a1236d111e0c58696888b1d5c29482e701125e9446f85f311d640bca738f1e82bf00c47fe808911be057c27d929e82bf13ec0af44399e1a407492f985d24cd10de12491e523ce478c7c187670d5510ce4ac808c88634644124918488570924859442988c645ca053c0a721fd109e1248e3c86d312e4c8181d5138e01640d1901906260b7c051838f2d12115441796f2849752dc02f803f2b2e092c27442f78be6149cb3f8f7284d3068c0978b6b016a0da4baf95ad04d241f442782f6884b4664acb919c8847068c11b441fa0a6358408c8f72883b09248be441b89ea45f2071c0e32bd91066acb8e46882f468cacb91a6845b09248b5917f045a208c5cf440f8cfa3602202d3df0cca23ac11543d3833e1012053c0a707a5103617a9560880700f4c0d80b686ef0bbc17a8e1886a3590446f95e2814f029c8a6431d8bf6100a15ec249226d077e762813daa5a3c62053c3770a3e44e48a480fb027a029c0ef8dc3229244e409e80a703be149c18e95cf12f623ac703973f1a15077e29380310fc213f415e40a7a27203ec09e9149014e370c29380310fc217ec75e40a7a27204f48a480a703be0d4401e828732525fba1a8c31d0ec60a34c0195971c0e100c74741df8ec60bd401885db101504f689c914901f60ddc053813d06a2103407d8f1b081e370cafc8553099e0bd427d8031039618dc78a88f905aa565c36e81df1e31103eafc85531b860bd40e586491d890d4609e913901f60d44206c4fd1a350d4609e913901f60d4407d84fb04923be4c938f1486a3370caf484fb0062022c12488e727923be47628f152a5a08a6acb8f18827b44e41a8813d09fa357209ed13906a208a412483770c3210340d495f9107e12e409e82370466232406a848709fa5a746c14351845244e41bb80a7081e0d44748806b049213ec94688d9082709d49494351abf20d443ea95f9049213ec895805f082615c42744413807a04bc1fe914a88230ff4bf7440fa27210364dc8763284908a689c8763028a08a2205c24909f6236474889752525) (q (ReplayFast.packedGroup 6 0x1601787a327ee19f4a7488e711a64f7c0029278834f092437d852b1b7d049e3b082af289a154c4739675279218dca4640d1807e0c0a05ed0ff01a2448c0689139017a147c1fb40d1817a002406891390a3e21dcb47884b0ed2236c58a40d1a272002405e81df024e077c3b4851f10ee3bcc02c94db18d218740f981a72d724f5406889f919c5034643b97d92cda560c06841f390ee0a0c4258ce2824f1da40498159024e565c0a0825d1609049e45c812683bf1da428f8039051a0d6c02f9597285215b457484d92d562c1205ed0ff017a45320b9c5290fd502f605e911a828f4f7c46993f70cfa001205ece2f1ad202f489c80090ed20adc07e835b2b2e649c17a95ed11ce4f240ef803105ea202c13a81730be243ac0d481f281fb624c89c40bda23644e405e89b9001235a407e8769080e649c14340fd81fa051c77540fd849200c43b4806b101617e413a80fd299502f66b49139001202f417990f71ca102f63b483eb007a5fbc27d8031056e57b447393c927be306478a82490ed2202c8e6922d017a12546cd835f021e0a9413b4147abda239c4c293df279200c43b48495103a366c1af835d2cbe35bc9f582a505161f8431b86e90bf21b8c3f388a308e20ca4492885a81fb57b4473898512a24f7c47280310d32125440e80ff06be35bc9f5828b063e0a9431b86390c92191426c850b0dd21b8c3f388a310b6283c5088949123a263c15c83a9077a0f242be833501fa25c40a383ec856f00c43d142af830e206ca268a0911ca142cc644277b0f602da117c3950441080eaf688e312c6239c48b803b2a96154c60841f38c92038a021c63f13590026004851b0086480489c80090086080c8cf85210a3e15b415e927f03e65a3c0d392910ec60a3452b8ae92b2e16942d583ce83e707cc93f4203aef60af20f9c84b25221d8cc758b148087002429080428123092477c405586464562021c0430c2a002401c8055045e07cc02a80090a3e010c04898110ada44e457483390e3a10943ad919a83e7446c89c80430012147c0488615183207cc3b38b9283e715b457d8ae914ea16a42ab83cb1f565a3c1e04055a272002428f80430122185401c81f30ada10a4124820300aa1d5c57492290c5a4782101c55906c100268a880090a32303c00491390086017c30a93f709d2160c2bf8445183d043e23291fe80f70c8c3ab94e925f2237c15288eb00f601349744055a79e47a2004d0ff2272010c08780091d1a0e84948805f09d2160c9fb94db086e5b0c14b96a11db646bc01f928f25124fc4874802330360dbc5ae4009a272043c004804300aa0a1c748991529b6370c21b96c300be13a42c193f70cfa00fc747829704de274c18893ad074a31147284055808644e4004810f00aa536c76a4055a2a20d6c9fb867d04ee0154101840c852f1a2c16e92c73065015621b8f6b0d76015413a86b909ed09de9fb867d1ec656a4101c8e70cca10dc0edc26f229d03362c980ad292e4fec2db80c9019a2f9c1df894b11f6049208fc2f50492471415795ca821f44e4021811f021e47f494883a10c2a017c93d84fb2d864a24c6684eb0b0615fc101410fa272010ca6d81db0492043c7488f1b067e565c20941db808644e40ed8e5d29b65b0c6e1828700be13ec74598cd2b2e13ac2c18e8f0d160b7413892c72f2a62c20edd1390086047c88d94db03b60d6cb61805f09f6185427484eb0b0615fc8a582038d161a149f2944f106e5aba0edcc1902da565c788817384ea49f208fc5a10a45045617a8763099e57b447388df11ca23849e492eb12fa2aa47d791d1030e155c5e1405183b26212004c00900a2145c8ca913900860144004919f022a04bc30a84b9034608c40f181dd023e107208ac00923360024021913900a2467ca3385cd025e3904124916b104643dc04688e727921c048be842323390146004919b001244e4720842922e604bc01d84fb233210941fe8975216d002689c80430012014428b811522b64a4409782bd00be4fdcc1984e9052e160c0ed8e9129b63c6c17a81a328ce04bc2958173046217c4ae7897d11c251fc7f541db896212941dc41738a5606ec001902a822b0454124812f0c2a068c25c823103c6077428b811f225904560978615034612e411881e303ba045408f83a0822b04bc30a81a3097208c40f181dd0376519ca6d8115023f017cc1989b309d21794aca4115849239ac12482f51df209242958fe3000705d40a580031899014689c8043001204549488115049204bc01d8051021d045630a81da821f4f648f54051a40201ac27d840b251a0ff48764009a27200248e980510a2e49fc94884111d2101460049291021e0024748800923a60bcc89c87630086519c097803b0182171c0ff806b00a249fc307806b067e11bc1fe831880a3474c179811511c225f43b18249018207fc8098051247a05cc29f81a5023e2c8a087d13900124a442d0884b23a61d8c1014009a272010c1f8851728ce04bca6d82490012043c8e7923920623a5c790983302e60bc421b82a5325e4a72087c0092272092402183f10a2e04bca6d8763021e394c6e28e6d05e64fdcc1984370cfa0a9474c832304ed043e004804307e2043c28b812f30660a94a6d8f1100aa10dc93e410f87e244e412497bd001344e41f880430012473c28b861528ce04bc1d0805f27ee) (ReplayFast.packedGroup 6 0x1e6207fd139181e014428f80050e8a0064acb82b90c3213ec08f916281f3147c19f97cb0116239c33293f70cfa038e13791fe80a700c404588e72792186443b8053027a3c5a029c0310116238ca2e88df258a23ac47393df279201ac40580e312ea0c8cba9954325d2473c07f96b7054a0a9c005805309160af41d5810f11aa0e140c28125018d038e01885a103fe4a3c8e886492ffa038c37386e902c606540d2902901f2043c09f89a90c0d051603e98f52f09047ec5782f5063e06a407140fd85ea072a004c2bb00123a02028d11b00a2303c01c800501fa0cf4a0541158492478a028d13900a2045408f8e5f0492478c1d6958903a6431c18d8d2b2409047e08a805129b644e40028745023e0eb4ac481d30636148c00c920f028a39748fd8d2b1845047e08a805129b644e400287452f56397412491e51f06149c355411580a2047c89c816d00a2047c08a414580b24f54ac49459138d045689c980300a2045408fc1d30381045689c80050e8a092402880fb0032536c4ae81152f561e047c682490aae59fc69e85ff2485045602891392f56536c27d824902d248fa007c52b2cf61634007897a80a3014488d4071a472598c46f88eb11ce19949ef822b247101468a38e2f01fa0454c9380fd000a01443c080190e8a44e403891510bfe047c0a2855715a50516bdb87eb1d49047e295967f1eae2ecc7d84115800a03f40288781227209240388ed1049200143a2852b1ebe59fc2ff915080a303f489c8031099e014408a95971e2e3c6417a808b0a52239c46f87e12792189208ac1df00a303f40289927181d043e7d68faf019b0bd4145808a80a344e429580fd0d3200143a2807100a2565c3cd80cd0972043cb3f94eb2b5217c42f986370ada0454c6693f70afe160c365868b0d0a20e4463885f10ca1ee41dc83910fc90456942828b2505043eacb8f571f5a25d47d740cd80620bacaf688df11c623aca2e80cd030e155c08a847321d2043c8e740cd822a3eb2028c74500620924035988b028a57b440588e711be238c47285f10be64f249ef8665258a5174975815d0eea05cc0c38557050207ec08f80cd03420144a82975c819b155c0c38031019907ee2ab81870492622caf688e328ba237c4758031060643540879248823f047c8e7417384923d4c7cb89751f2905760fd924b0c924362087c385160501c60389146819f043c77d4071a27200140388287067e44e4bf78071a2720924038812f000a033c0ae81730f020cfc77c92331766433a0b9c005025e057400c803b03f905765f288570571033e03881a3025e00ec89c800502ba1e64067839505aa273c3338220819f001409780cf057a621c9fb40cf84920e8406790ce82bb001489c9893049201ac34c95970eea236415b83a0819f622c101407180e23a1c0388f11227209240388311003204bc01d80050e8a05745fb80cf07fa48a2067c0191796033a0aed0e300f649f2087c249247601ec8684071a27200140878071067e0a1a038c0050622043c3c08019025e00ec89c874502ba01c478c8ec502e63c6a0aec24900320ff40ae923280e314ac002874500621e048a88bb300e242fa087ce2f000a1d1489c831100325b94097803b03fa2fdc60e80cf89f6043c06782e7054a5a620fec46509f6307403d90e682bb17fc124803102ba07f4405415d84923ba40ae8efe863f0c640a088be862344e4002824906220c7c19f9228863f0c44002831f067f0af419ec6cd27ed0cd65cf8e88863f44e412480050e8a47041d08249063e0a1c181c18b10465ad4181865c863f50748e782f51c9d0c4689c8c190652001489c8745063e0fbcbf7818b27d2142c18843299372445471a431f89f64732188c823062216dc4ce88e92d6a5fba188d7ef060713646b742bd807604bcc5842b98f3e00643ce428b91ce101446f427791be23ac473866527be0c3492941c181f6006422a40d3830e547a004c2bb05da437a002d0ff000a006400480d329b644e419e8ed50ed207048a74275892a03fa0f9c5571ec5077e0489138834f2fbca74808921ba061c7aa41738bfe05ca0a2c52b04921da42ff967f17663d4a05ed4e908c500168a680050a3602f2002c0bd0a2e00240a281f3001221dc05e8005034e1d7c58a884b04ea017ca06942903bd09d60a2841d034d07ce40d9194834f46240a2c009028a206c8a34145801221dc05e8005034e303c02f940d285205140efc05f03be59d433792b509d221149bd8daf102227a20efc7db099a21120d3c0090ec221dc42589b9139505163b08b14800b02f428d80bd0a2e00240d38005017a21dc0ef8c7903e6390ca688db90a5638543af853f12fa4eb40a2881b0ebe2ce43828e4b0c8210620f9c1a7000a002443b8c79017a077c85b94d10ebe0bec017880b1dc6206c01782fb2b025004ad741df834e001421381a7000a10ac0d38005001221dc63c875f05f600bc405800910ee31e41248edf29b60dd20d3d189000b02f428b80051c3e001489c8009017a069ca6882ef1d0e304c37d41a785de001489c8009017a057e01f82491cda2ce40d398711ce9001605e8517001202f489c8005214a02f40af94d1001244e417a80050df614ac762415f801202f489c815f000b145c01787a3049207fc91494d103be565c00241dfa9d2237c47588e70cca4f7c01787a3074d))))) (q (q (q (ReplayFast.packedGroup 6 0x2d7426e80ec81630144001803f09be15a42b380050eea01c4298805728ce03440d185190a3600243a280b1054a1b34aaf831b0e86219c422831318ae156c8a240b1834604bc01f93f916ba15d4ad68b85290501ee7858f05024a3aac3ba83a5289a3c34759880511bd01c6001812d00a2146c89c82872272034403d800305aa014433480532ece154c096851b024200140288003028e04b489c82c301a201ec16a866900a61d14124807102be3becb3f8ea880e30014001874500a21464096807b2ece154c33480d105aa014c89c8147058602dc3ba824901623e3c0168070816344e41248003025a44bc89c807b00a2000c09685190a3602c41aa40b7849231a429f897d11c2266405b8f8f081a48e205bc2492cfe3e647ca87251f21014e0d1805280f70144001812d0a3602f403d842700f6014400185190a3602f40968127000a051c3a28249027d01ee02880030a3204b428d80050e8a00fc0a38127134a02f420e824900f604bc05b8235245501ee079807b019d03ce124815f0fd63b0203dc249074203cc920807b21a503ce12480f3001e06ba05ec003025a049c02881470a32146c05e8e3f1d0239a473d8e7d1b823a0c268858d043d02f602880030a32049c0a3812d010202f48bd9191216a462c8c9918d0dca00bc17d852d2ba5051e01f8bb4817b01440018519024e04b40a380bd1e06069c46f82a311be23ac473866527be0c349384147a446433477b82c929d102f602880030a320344093812d09a202f47838f0b1e0a163416240bd8a360024134814711be02f4046414791d6280421c412780a2146c0a38e41028e44e400280030eea014409685190a36049a0a3c05100062eb40969139058600143ba8c69083a1d140ae413f9cde39b46df8e73001e39d2093c2491ce6386c177813e824b3aac7858f05024e3c3a001c003297e0142090c2490439000e00280030f32146402840b78492051c3f590d0800744e400282b900a203443a280030a2e02dc090805f09d205a49bd81e7232a0bdc8cb412180a2145c62380b7a272000c00c800505720144068851b0e8a303c02f84e902d24dec0f380b702424a0c293837b071504868a3914905ea149c2f9967b2cfe25f4470947f1e5902de02f84e926f6079c01f81a1024902c611a83468007014406880050572006428b80b7000644e4124841b2305000e89c82490032622c00282b900a2034428d803f0e8a000c02c95b306d20c4c051940902e2290c18d8219282e5a5a001d13904920064c4580d1000a0ae425c80510a361d140b985c70c2a5e444309229000605c404688df258a3e348068d85292d000e124988b018204bc0d182310376000ca7488df258a0c4c7f181750296053458f8b7516d22d94058880d0241000e1248ec11fa614ac00141738586452411a815d84920dc20a3c2490fd659fc7a940b7a7ee1a34399805f09d212e401f829b0c2a15fc2f588390ab21e0c3f483df016d0496baf80b681a3014428b80d100a200fc5da8051000a049400280d129b60144a6887450032146c0ae8431028e46220aec0d10032014428d83152b660ca40ae82bf036e290a0aed7ab01a30574096817301a104b602885192b2e04b2068c051000a0344092c5190f31034600282b900a2057428d812522d61d1400c93f70e660694bbd80d102d207040d48e4083830684a0641a9a2d606a477191a51fde0d448d041a9a22a173404688e112fa59ec88141a58032014428d812522d600fc00287452316464471f882321ee062c0d28f71005a2fac9f188e711ca142c9e492eb0e0a44a42db41a5aef60576092841d024a46220a3c249045a4602092c051181e06946078173028e0574028851b000a1d1400c959705724fdc399977b1dd603440b48dc3024a3c420a3c051181e051c0d2c519025b014401f80050f321e6c19e9833025a4fdc362829709be6334b619326828f05740288c0f000a1d1400c959705724fdc399910f0a365dec068832902d2051c7468e87104650340d082bf06690686168805f09d24dec314803f10064ad426f836d099a161c1da83fe828f14ac01f814725063cdc1bd8954828f051c8a340d1a7ee017c27486292b2e146c01f829b06321854bc885830bd606dcb6193e5016e31640688b8f07f61fa20aec17302b9051e0c582f1011a239c47293c925d6051a0b9c51700a105760288519238e014428d80050e8a05cc929815d1cf105a602f84e90b065b0c201415d85e605740b44173aef6303a0b4c03f011a239c47293c925d6051c89d415f846a3c4a0aec51b1941051e0c5986922522f0a09fc2491cee057c739413d85161032092c4112d6a23844be967b22bd033e12480ce821f164c0ba95c52b4d014687f911b22720144087811fb24e0d6a087c10f2272092462840ff85e2364207cc2e12281014e097822e80a3014428f80531c56014c60780f92b12074c18d9119213e34ac89040f980a63b3c028851d03fe0014607805300a2147c07f811f0f3247f410080f8823f0064acb91fd213e4484a74814711cd03fe88c805380a203fc02998ec81ff147407d405380a614740284053823e03fc89c8031181e014428f80050e8a0f9c189879b011604940298ebf215a0a2c85541258c3206a4afc84b9107e63349fb854b2c12117c36586850fc64ce4463411f81fe043e02880050a3a) (ReplayFast.packedGroup 6 0xfc29c8633010a312c06d80231c72189cc5c85eb0c6e06ec0a881572cea1a9cb2882cb08ba644a042d66b12fa266414e8de1010a2d0c05b40db80524fdc31980cf05d219f4372874b0a52146c06a966b12fe1994397831b12fa4eb44cc80a700be13a42bf85830dda00fc625802301b659d431b976d0c5e1c9c9fc99130c161cc4aac40db85d21bb401485532ca20b2c0909913096e036a067c51b1bf600a49fb851b01aa59ac4be93ad0e025d6c31b96750aa6208c4cc80a700be13a42c1803f300e033c3198de118964f4206dc457073e117a067d67500be13a42bf93f70a3600fc16680db004619d40678e28814f1d2c014805f09d2160c9fb851b00e21bb401f8539028e52dca0696ab27a259ac099988727ae59d44bd8a2301c260b4a9a8a57064e378a038c0a70ec60d1437680290a72092c03840a782be029a0b5c029007e5afc0c095cc814f00a428d93f70cfa1d8c02f80a705ea38c46fd8e372d621b944bf866504de1cbc6db831b126e63fc0dd8d111bc1029e014851b00be13a42c193f70ec60d14376803f0a72029a0b4c0d5228e053eba6904681ab318c71840a7a96e5034b5593d1310e59d406a8aa1254e0c4a033c16b00cd00a60148d5280cf14a43728085016e06fca0340298a0200a202ac2f300a900a6014914a808f029c3ba8f008053011c0148e2e80ab51240c18922808f146c0d6402986b606bc1e28047035a053c03381690052145cbb38279272623844be88df11d61d8c0e58d7b00aa1d8cb3d916083973c8cb3d8f2480534e4c47188dd11be23ac47393df27920bd401287630a7200a413c947b0a2e18dc37f850703ae1f8418d8c690eea4f12014d28521d63c64b9f8029211105a6033814f035a0f1402381af272623844be953111be23aca40871d11ce19949ef8b910a2e0e9a033c3c5008e053c0d781ad039605a432c97670cd2145c9c988df11d60bd40128763229e4b4434384e703ba019c295880b273617c40dd85eb288a219ca28828507121b7a0b4d39311c6237446f88eb11ce4f7c17a80250ec6074c34384e725a615fc0eb831b0a2e07740ef852b10164e6c0b4874310ce195ca3d863528a20e2436f82a506be081c840898b2115077e9c988e311ba237c47588e727be0bd4012876303ba14ac9cd81bb282a00a4871898b21d900a615596b3091200a20eec6871e221e8c0b48f1a83af35ec6b68ec483a7009478c90eb0a56202c9cd82ab2d66081c24480292111072e1e28047035e4e4c46f88eb29023b520a7c9eb035e0f1402395890636453c0a79392805300a4295804f2736094c40541c1978a451a0d7d14d0a3206b61e2911a83571a1c27395e10b0d06a6b9d8d56834f18042fd8f1c834b007402694ff02b50686c07820e82e737542ab8e86821714e408541218c0204820b8c6e50e96133c2c9982d138a265cc0586fc82d321843ba873a82bf14a48a7415d82323d8a023c0472235053e4738665081e0c820a6c1a3062d011e0239908829749ac36e40f3aeba03ca038c799014e21dc03841478c02414a023c04721fd04fe5758fdc825b14e43a2875f014d049e47589770132175c18d983080f723ac03d4047808e354a092c23b016101ee0e3807b016103b61a19860817b06f4482400781021d2c2948ba3000e5e9203dd38b2be1011e88d851b223602f429c835b00f6011c37781ad208d011e9f7963513ce06ec02380ed2291011e9f791d532620194be6804713ce06ec294857716ee146494190271f5a17cc2cc4047875e0ec403296352722011c9bd858700461edc2b38245072658fa076c74b2cf625fc4bd866512ee0b8c2bb80ec80f7146c03d4121acd651bc257407b82421bbc03d8e2e824304843778e2f0a521d2c0128bc5208d048663886ef06b638bc2d080cf1daa428c02780250e961b9425a852905f6174c4c5880b27d623a42f885f30b5a16a42d1881729e209940dd914922a21e3c4668a25144e1fcc9dc854b0bd103e63a7914a81e70784050801d03de3d0c1ff8a030f6a086a076c5270be65df205ed11b017a453a067c6590cd20b3cbb382ff03560c2483d84cd09d21f8c72d40bd84921404895914b019e02f2074c53901a300648a640cf8ef2139c34385830afe1cec9bc8867058e195c36e40bd8ef2625c6d640b78dca164c294966b174625f44bd84d509a626640a785b52666208440c87aa81631634c96407b804a1d2ca2d910e80e30ae4074400990461924aa5800912ce142cc00405390ee1dd4053400992ca552a002c0510a2e000e0028003025a014428d828700a252ec002c009000a43f2004c005000604b420e4005800604b41ad8005000604b490d400580e2536c001812d00a21464068851b000a002416a866900a644ec07c807b0eea0e940eb8277289901ee02880d10a36000c28c800905aa19a407c913b2ece154c02980050e8a45147b082af2281002602880030a32020403894db01a2146c0028009016201ec05881a711be23ac500914300a2146405881a711ce4f2428d800922760014001877500a214648a08051007e00143a280b70c6e137c2a99145055e3d8205bd48d228902c603894db1e0601c405b80b1227502de06881a3025e01440018519007e00143cd84b90c2a08c40ee81e305ba520c5ae95ac8163014428c9141000a000c06881a3025e014401f80b10da6)) (q (ReplayFast.packedGroup 6 0x924014800301c2550488b40418002008e01c85390052035c6b48ecc801b43cc7654001800e00e4096814f005201ac01198ed008217ec0e398e12cf20924006800112fa25ec4c093ad122625844758977121e57c4071831d00ce039c177805481cf092407340678046053c01c8007025a01040e3967912f623acaf882490126019a071c0412cf225ec124802901c601ee03d910081cf00a485695972141038e884959721f5019e00180291172565c88b40558c925ff412b82552a96142c1a685d902460852009c0290072004a011c0070072053c014802300ce565c02a4067800e08fa02ad285232e09c48724039805238bc0a7803906c60d6a01fc2db032a05149fb976f0d165b42004c53900520d1400287630006411c12491e52cf225f4481851f022a00248d9982506163e0c4cd9539033a3ffa011c00323f10026300876300a9001e004853931da053c00380fb0052008c01f814706b6017cacb84eb0cfa019c76a40a78c92097a033c7630a565ac44bf866503b500fe00490fe8047002402040138a72004a003c5390052001407480072e8e008a003c5390052001407385c7000604240039047014e017cacb84eb0cfa00fc1f18529289259ac4bd800300522d8c0338eae807f000c29595cf12fe199407140078052000c6de803f324e14acacb83772b9e001c73241098a7200a400280e7000609248b7805f2b2e13ac8bc867d2cd625fc3328a8c808314e405b80288027001482940099c5e002409280290602526c1668039131a0a4c03e92db0082182a004c0291c5e00e40a7836305b6036c04f98ed000614e4084904702ae2e5c090864909de23e403c852b009a004c47e8305221e0be40c18703001223b42ab81a5032e3e320abc02900720d8c0b64109805238bc01c814f01b65a540ab910f005200e41b18109104600a4001853911fa1b040bb8171279d048627790ce8213076409081092869055e0148e2f0072053c1b198ed02d9053ec4980da828f63b48a3412580520c04a4d80392d2a0a4a090c0392d2a064208ac00302290416001909e81d3000c8fb40e780064ff2070c0031de5036e001911a81af000c8b940cf80064492053c00302b100fe00183b680473974001c0230a720344001402380520d6ca68803f0a2e033c06b8023014e3c42011c0290a72008c002803f1d79035e28d803f1b85033e0118ecd007f14e400180d1019e52fc28b803f014e451a01fc0cf297e0d6c014853900460014a5b80030a2e017c2748105281a0f7401f80d701c24fdc346871d027610941f9875b01b50386011919481af008c28b80d72329036e06780230f2a3f7206bc0230052029c1ce916a81ab058ca9a8d98819f14e40148023016f001482340718a7200a4002904a807f000c0148c030047000c074803f004600a404f800300e2565c76c40718052027c048803f805202dc0118029000600fcacb914a807f033c0389047297e14e4001801904924194b5f80d511be060447292eb024a14ac47592c513f61d7c3a28b970b42008c06d8029226244dc7f1912f096e038431b803f102e241a01fc00310c200a401f82db0a72035c48586c717020b4c19690f529063f04afd40e185b600fc37186dd0fee18cca1d898721e9033e011802900060d6cacb990a80e300a40018807049248b4011c029013e3b54014835b00be000c31484e927ee1a340119047297e01c406d99090a561d6c3ca98fb1ec601247f3407181c214ac014800306b618a402f84e927ee1a34011875b297e053c070852b005214e4001801906b618a402f84e927ee1a34011875b297e01c417d879531f6033a070c35b0052000c9fb805f0d1a145ca5f862909d2008c3ad80e081cb0fd440a40e18a56021c852802f05f605a440540dbb212000c1ad802927ee1a3402f84e90c5252fc011910f00520e74823402380be00fc96a94b7048a008c1b7993a816f5e241ad40038a2e000a053c76305ea0352001c249000644aa003cb390485000e00180070ddd000e014805f007e14e4001974b283650a4a0683b327ee4c04957941f2ce901c628d86a2800f001c038802900be00fc042d3f7044e13a2038c24b0051001e003927d01b60214003802900be13a42c193f700e21bb401f853929fa029c82e940d2d564f449658181310e59d4070833914ad029e0039089016e0ba4042800705fe2f4404688e525d600a406a875b014e0e748ee40a78c025d9c2a984af014d036e014805f09d2160c9fb803f0c6652dcb5593d101ca59d206ad6bf11c225f4300853f0a0a141c0b540858a363a3c003c085000e01c488080d505d20bec05b90a481ab01c400380852202146c06a966b12fa2384ac0808d214a654c053c0b705fe443a042c0070a3638c2003c007010a029c28d86ed01b60ba405b836681b7020406a966b12fa25ec47093ad011a022c38085a71fa103563a5852902d1001e3a58085014e14a4014805f27ee060430098fb178a5d34003802f05d2164c05b80cf8c663f3c6258f4e810b029c28d86ed019e0ba405b86a3014e033c1748085016f00a402f84e90b064fdc01f82cd29fa02dc31786692d421a4413d83af14d102de02f84e90afe00fcb3a824104fa039c2664085819e0ba429486e50e9600a49fb867d0a360354b35897f0cca1cb4428872f08e22604487897d275a017c274857f0dda) (q (ReplayFast.packedGroup 6 0x4bac0bc877f0a8617c4288856d2452155c2dc94eb0dea0452079d3d311ca243446f88eb02f21dfc2a185f109e24b3418d815f05b64a243bf85430be205e49e988e5121a237c47592cd0636057c16682db0a2203ca0afc07d06fa044c99541598046303a0abc6372831053e32194ea828f34846a083731b39008e6a9911b229a008c0a58011028e18a49fb95970a22053c7b98fab1f4e08143ae881b051a1dec7d8414fb15e05040a782fb248a49e48ca82ad0eba2a0c14694e505be1dec39983df04c649fa0a7d0b721c6155c07e4147ab2e0504288856d028e29d4c488ae6828f0274288877f319a15dcacb80f31f4e3d147d595451f520a3409187591f6103cec5780f305f649148a340f3a1c653ac7ab40238046354a074c761055d010e2c684cf0c7e010c92294270de61bdc4af4023a236008c0a580e9028e14442b6914d0a2243fc17a914703e600f4a058a9704b603ca0a3c05f0046633401e814f028e160c9e84147a08e45240a38f62829f14448a3402381d2008c002805f007a595ca7e414bb15200420a3d73b290903a6bc48d5281af035c07440018ada000466141458f626302093c127021504de3bd9660825b1ddcbf840f3a93218a407992c70c261562093c77f02425ebc6d6410b8eee1a1c63b92d081e76334c9d93f681ab0d149fb98cd00be1a3c2c1955d0772035407981b502462d5449540f390d602d40f6810b01e6150439f4125836a366452541218eee0482091c77b2951047e05a81992b5a047a090c68709ce62dc2a1411f80764fdcc66868f2ce62dea08acae50a822ba2085d3872e16058204ac61110c250f404a85ea82131dfcc66940b0a86160c2ef82d721ea1cfa003c05f000d04162d0818102f903e615998cc81ef1e34a5440f5a5825cca076c37906fe11dc07640f3941a5e7a03fd789059a00f43c892df00fe5dfa074c03d324e021602f808481cf14d409340e5b23a03ca071c0f708cd0386017874881ab03540bd40df80d6107a06ec3af2fa5036e3b8801881af001401e805f281663349fb98572fe2160c28987972d864ae2067cc270521031e0dd976313fd02de2888004814f0bf4047409b8a260062048c515002101763c882cf007a5e2497092df2efe150c02e86111be21f4c3fa9750811734e483984f320d501fe02e805b2bdd000600089a680f7000430440718002494a033c0010a0501560008f9a80a300047f2404780024462020c001227900fe000913e807300048a240378002486a014c5110021008e0008d5080270374bb94011800244e2007c0012499000e8c480018a72000400c8003229d003633187ba8007003406d8031001e14a40018757178a0042001c00318a600a2007c5390052000c04f80b680073b540148003023e053a003d6a11895000e009800f0eae43fc00780db099e001c001801101364522008c011228d001e007875322a2003c3a280030e9e004400680db00520004295914b05b60924895914700be56fcc6684eb11be160c2bf86850d1623ac96284bd000e27ec4328fe7136a07b43f986c70bd6052c45a80e48027042c000400f81b6000c2958011001e00dc0e0800c801f000c008800f0a56036c0188bc521c5001e01482db00be0004c6684eb0b0615fc34284bd07721fdc37186551369000e823800d0a720004001802900a2004c01197c50072443c03f97d70226428c38f88e328ba3d8c0c28006807314e400680130046000400c8105019e00e43a280030ea6449c01780030a7200a402882db00025f14124852b291655b418d82e90116447488b910b11be238c15e818b11d6517403f8f5d0132044cc474039805e000c29c802900a20b6c00097c50492021c00c803923d246f401f82bd0e3e05bc804807f1f12238c0568113070a608201cc74500061d4c8938001000614e4014805105b65f14260883b0c3209ac18788c90072442a011c02301f214e4000801908c9008e00185390002006401191fe8073280c23681368047000c3a791208027000c29c802900a20034000814f2f8a1e140088039221e5f5c586856d15822ba4011801280730044001853900520144000878505b62a1cbe2810500fe5f5c58684471582295c1268251044a2a84582910f0e2a037a011c3851ec5004e63e90e280231474000400faa460002006d303000100260de94f0800f0e1401880cb018e136400889148003453400080db09f600a41ad992722950006014835b0002036cc499597214625d48a74001805238bc00680012a823b52000c001001a008a000ce2f0002003401480070a7200246b48090801b00a40a78039000e04b400698ed001e0d6cacb914e801f003c18e823f0052017c18e852b22a65ac44bf8665307a09ba007c0290a720014038800f210100362958007007204b429c8029000a053c34c8013049263b40fc853f12f6011c020800d2e76105a023c52b0a7200a400281f90a7e25ec03d91028083093c8c0400d80721072000c007007204b429c8029000a38bc0a780010082411c02a8d6900ce59e44be93ad014e08a4003814f1c5e00e4096800131da010402a80290a72001482382491ad2019cb3c897d275a029c006864905de149c77d8eff01ea011a053c0290a7235a4a968ebe80cf001c0a78e2f0a7200a401c8005000263b4020904700aa35a40d3824900061184053988c80ab) (ReplayFast.packedGroup 6 0xd1402184cf2b4a239c46f88e311ca4f7c47592c528ba4baca40928f022649f481482f50b8e155ca7580ad272e164cc3c80d700a6032446781cd03921bd403d811d05123c22021c09523fa02dc8ff403f812a144cb678511000a013c016803f0c26010cbd797350a861d1404488e711be4f2433288eb258a01048fe91ff240247ec80191f7317214dc3729397037617ac428869f0e59010604e8040808702548cd8fed22e64654235919c807f1444002804f005a00fc06d9194807f144cb678511000a01ac01697af021e17c4b9a803f022a4b0c81090030086409a08ad283013a47e2087c115013a6364813810f24f5047e9cd8d9f0a6e4a1208ac02d240247f48fb91f91036270a089d285258640a2085c513002104263c58d4481af061c4dd4005800a0042069c50f23fd02de09e9172800b0014c52409981a2453a007c50f23f900166a980ff005a04240028115001e644487f832301ae4a443aa8275239e0264874803d05aa649c1b098f5245e5d7cb67810a813343fc002800f3222045401680d725221d541918537018253a4ba988df11c60a94475945d00fa02dc04c811324f629d406940d78646598c37282f50e9a1aec3e388e727d6192402693df0cca4b2c1ae89ed10fe43b2007c11509ae003c090811f233618fc278917d016e035c8ca909b2489047e26b800f3232047c87480d709e248ba090d289027a466208fc63f0d7504562898004821734545004109813a0044289914c81ff135c007914e81eb00bc17d864101ea023a072d7a327da0cbc00e80e481d310f47a181b081b704fc8cb40d58a1e0042068c011014f143c04ac00f223500fe6d09281204a23bc93c400f807e034428980a6800300fc0688513000203a401f80d1001e368c090804189fe4a22000c03f01a2144c01f80d1001e0424074804100620004843927b01b60604ab8919b11be239447592c5121a035481381bd2b922f8c005809525210356020803f210e00c4084927b2ae2239c48b8001001e034407480db2336565c944805f010e024c08f8c4b01fe08e497180d521d103a601f804101d2042404d90871b464a0c1cb927a821300fc28880d081f3421c94197b3204d03a601f80d10082144c00780d1319a15dc84392832a8a144493d40a7807e4532020c041007f024c000800f002200fc093977b13a100fe008814b007e029c01490470246451ca479150814f052c018803f2cc6237c008800f208e4524288973b228d00fe01f80a721fe0044007800113a2036e01d8108814f00fc008814b001e000428890ff014e036c46f90472b7e451a06dc8eb01b613fcbfb40db9a7206a46ce40a780764fdcbc480f8807f004400780930216625c09087771b59003e88d800f014d008e2798d52801f44ac0a5803f0046004402b809d09e2144400788df11d63f9c8a594bd025a452201fc03f014f026c8a6403fa256446c0a58023013a000487f884711be23ac37095488047008c0a580112256411c288803f23ee0744801403f806253cc7f3402381364534823912b02960044011911b0a22000401880cf00ae14c4887817f05fa029ca7888e711be23940dd895111d64bacbcf83e5007e036c411842d040e5eecca540db812a49fa067c0570a6252b40dd96fb29e1008e00880cf0046144c8434023819e052c008851101d24784917922b2452036c01140e980220454018851301d1045628991fc81d3015c298928313ea49ea073d6371fcd033e82380110a22052c06782f501d2039c0e3914881d300448f0922b2452008ca47943e81cf10ccaa4818111da533c8fb40cf802214440a59147019e4784915917d0efe008a067c53100ae446c8a4803113e90106008809b0a2a3a3201fc17f31b900e6adf9046804754944bb88eb02b1003e42395a5019e57b2000c09b223645347b18001006e008a000c0010046013c007801109e600e4ad488df11ca23ac97580950242061c2ab923300a654fc6c4917c807300440008023024213ccab2400f802200040118515024213cc73540019ec600a4011800f0072000401f94eb0c7e4a0201fc4ff2529000601c8001005200fc2ab804129d5014e17a80e8808356a447292eb030e1ddc2a185f10b721bd42b68114807f003c01492768073003c0b48000801f003cad18029228d00de27f914a801f62a4000c055008200a4011800109fe00fc02784f3001e0d1402985570b1a00e401b85f50e4a1a1c27389970aee039a000c023000213fc01f40018052008c001800f00d613cc97d81ab312e051430e92570072206c00041698a2a3a22011cd532236008c7b141598a6a071c2fb858d0d52556a079cfad013a3d12011c1590296008c0b4912b229a03cc0b5851102da0bd42789047025a048c93c928d0aae03a20b6d05309e204b48cc416b81e614440b6884705ea1efc18d8bdb09e2237c475954911ca4bac4b58511099e05ac0b8927902de4a020b8c0570a621ddcc8885430be21cf433e84e302e249dc9438557268d05c62e88dab228d05ae26790830a7642040b594a282db133c8ca9811232e061c0b6416f8aae05aca75416da9d656a40b5c58d074505a6011912b029605648a6816900ae4f4c47292eb11be23ac0bc8511228e155ca9f809522a105a602b87a7229103ce079816909e2362491741699a464a2499e908681e703cc91793d311ca)))) (q (q (ReplayFast.packedGroup 6 0xfc6908da31ac20024a3382f504fe023201fc013000a001c04c800f0002009401f8fad2336519ca409639204d00fe012804f0111004e04c80051b3a49ec383919480130264002828b1ac1001e0028d53228e411c8a680990a6e55cc46f88eb25e60c940c09491038a070c0dd88e311ba239c4a88025009e143c01f80012236002427f979f295a0f94887800710460bf4216842f0922038c49d806f1232094415a40099fce0634823400785fa580c00a400581320044c5280310a6e0014008804129e658dc46f88eb258a27ecab28537000a01040b38007009a06f40ff8009008600440a184d70e3a024c289978927ee62440a0867514a629b40fa80130091010682380412ef6002489584f122950106008804300020102004c011000a14dc00085111ec6010c0a1803b2fae4b7cb6d804d208e001e0188008800b0044289800709e2452c0218093007e00ec029800700621c74043851105b61e4496f98f500b603b47f39147019e001418b805d2291014e0008f63000e411c02197d7013a144cc714007a256001c00885c70e3a010c0008513319a15dc029803b01e65514a60405380be4b7c04240078022452402197890a261444024977b000d012628880011f5a3d5c7d380e10b9e3ec407b8faa800f5e24289805f0e3a00ec96f8007204a409c7eb96db01e9010e0088513005a03fc01690ff229a00c4066402db14a0042007cd5301321c74007803f008600b428b804f23f2500c46f88eb023e52f40dd9763200500b6021802d01324534a0188df11d6013c8a494f711ce4f2401287c70022451c87f9047319e5ebc8a84043a292003c577800f22360264016803f004a013c0218051229a1f1c17e910f009243fa028d8bf229900b628c911b001f00047b1800f005a4524021c025008500b6016800f013214dc05a805129020c8c476828f11c20bb4b729147214600e4094975f09e604448954051a1fe00b68a4800f004a00b4021d14708423f9a016c02d0086003c04c80b5031e451c2c684cf009e1c7404980110f160144887818b2b4a295c03488de80a35d7c183878b2f164df4084402d801e00b2021c043013a4532021c00f229200b68238397228d003e8a48099001e009402787c716e1003e01681bb039e071c02180c72ec601447f6809d001d010e00080551ee6010628980f2805b00b401fc0011ec500b604c8073007e443c016851d0a6e52440b1809309e6010407c922f0172066a020c71d023e23b4470807305f6411c851809307a6039a016c02d0c2e147402090fe805b000c04e802c807f0bf45b8402d8a3a01c2007c513204d0016ab8803f11bd00060008d53000a035401b911a800b0044289801100a60464007851101aa010c0028001018204e4068856d146e155c26c981114ea1aec93e400f80221e442a180110f2203440298119009e00b402b88e311ba01bc15288e525d6243446f88eb01aa05e42f8800f05d2019c10b818925e5019e282853723fe14442d9927c80af4f4c029400f8be200443c880530232013c0608001000a04e40bc802d010e511c47188e511ba24340378211042e07141e18511145a28ec51781b9087a11342298a33146228f4499849c8003004405380110a22014c008914f001e62948a393d311d2237c267869900ae0004c66857700d61384a75806712da25bc085809521d2099431c864500fd02562ab84cf0a6e020c31e864b00fe24f437583c9015e152203fc58f0b2225ca007d14f00ae003c03f914b029e428a03fc0570022438c93c85cf0a2649ea007c011229e015c03f800f0a1e47ea03fc50f2189003e00885cf0a26003a02bc011014e453c008851300025e2487f813d229900060008053800a411a01fc97711d614dc01f40158dca0bf4973400181aa446c01493d311ca243446f88eb0022042c02984f3259a0c6c04a800102f2030400a8057262e6244a7540578f220b6c2a185f102bd005626b81472bfd000604a805309e6015c29893d311be25ac00284d70002004406080a900fe1e441678d9d1b4a53ac00a81568153014c2789155012a155ca7586370162352a00ad4eb0c6e155c12393d311be23acaa481c50a62015c3d381792d4a4b3427988e3099e00b40418325002a02bc2bc8993128a046c14a8381070609f417f8d4c812b025487f4053812a45f4085912d0aae014c899957f219d014e00284d7000248c4085912d0aae53ac31b80b127a6238ca2e80bd012a237446f88eb11d205e4002802d0182021c29b80ad009e0464979949100de032419281bb00a602a420081b902b63f8a056c4cf1b16099405686390c8a163c2c897fe81634b54166962b00fa0e042f64095812a001426b8001229d0056467862b002902b6a51863f00cd02569e988df11d628048954015a8ba0054064823d02362442029c4d90662032a01fc5f70b1a071c05887292ab50016008803f00a60014027802d011302643e390fe807f014c068809d01a6144401f80532f5e451cad488e525d645440c38a051d6a443c0c984b531aa4522029c511228e0014ad488df11d6014c30985130a1e02248fe8041ae6a0102029c05322910226289850f23360254b2440538b1a0014ad488e525d6237c4758187009e144c287809523fa4a3c2d992e909fe17c48cd9735251100fe28785132d9e1444002804f03fe00b40418095007e) (q (ReplayFast.packedGroup 6 0x4bac835850920050186000809f1aa613fc0388061229501c6000814b013e354c011800720e648cc806807113a90096000809f1aa6052c012816700f500fe528803f145901c62c9881b0c060d02030c001000e01a4b9a405d8002001c19993cd014a01842e5405b878e0ac402d8897111e32ca02dc2b1196a227468140238002027c0114007800e004201fc20d1495001e289914d0002143c003809f1aa613cc88d4007800e016c04c851300ba01c4895800100ca4b4401f4071800248b4b53803e80bb0004289809900b6001c041807101120174288809f1aa6143c8a4858d09fe47da044c0813151020e00096a7225501c601f923080bb1c74000805b22920174032912a80bb1444038805d245101c600086e50e8e01c40038793013e354c28a800101460c6c05081bb144614cc4a094cd127a19f42bb88df09da55cc7354071800e1e4cb30904680bb0264003851300b600fe000851101ba58d46c08587007e0d92003c00100b6001c19980a503aa1dfc04640078a22001c000851303fe01c4c98809f1aa613e48954007800202243c8805b0132037400380930abd001e00080890f22027c6a98007251a13e49194007800202243c880dd0d2a016c2888621000e420c942928124562fd4340400780b6144431080890f22020c4398007210a4a2c5fa89d6800f0004044879101ba1a5402d85110c42020c4398513000e421c947922f17ea0172003c05b01121e442888621010621cc04e92312452143c003409d8002027c27c8d52812700043db86911b010226049869900b6144c288807103fe022204cc00100c2079405040938a22000404e809301ba279c34a800100b602842a1862103fe007404183ff0f5a1fe45fc8098813b000404980a10a86007402d85130106144428786212da60ffa04cc51300e102562fa9082812700040ea805b011b1444044c6210a85020e000832f03d20292038c001013e01c4843850f326257fa038c07100b6421400087910a1e027c0458543007e1882038c50f000251c4717805f813a446a01ad27f1f6243b4948902b006a480202bc05b00ae017a031cb25165e081c596405fad46000202bc00100b607ac00c809b002254cc02b85110106018c287851500e206cc04494ad027215b402f8a37302205cc17a8a748113445414f8e3480e3000400885150106018c02b809b00b60064038968b09920c5462040718002004428a85110136016c00c8071062a03a468740718002006402d809b002254cc02b85110106018c28a805f027228ba02fcd530232037c413807100be2dca031c001002254cc00c850f0115017ea478fa680b70044000808d010a01840318065002e007404f81eb0032016c28a80a530c20ccc02f87910a1e0b1c0449607263e144c6f882e516be0c5cacf97bf16ad017e00081eb014a0ccc042801d02c2018403280092a6e61d4000808500c201940f580a50666024c2c487b70a1e144c3d88671003a63c40b0805b07f210d422089bd00be21bc3fc854117f263a49464093800207acc7e85ef0c22013a046c0011e86343c0aa800131e2067c0f58161140616f42f5408980020214031806100b60ee40328fc9058e00443c8837f07b637c2042d7b10001020ec8e800080ff0bd496c407b8d92527a033d3d50541014e8b295992032019a01fc7910a865a9c4f39635007e05243da805280bb214c02e401fa08e0066000801103de184c9f7801f003207842f585e928ee013a00fc0110c2a5e8c6b1861503c207bcca4965d2f464fb400b801d30c24e441f0807b27da007c00e8017129a07840f799490a264fbc03f94db0b121edcb30878d069e143c349993c80ff078430a80110a224fb4ca481ef2f46007400b965d27ca08ccab196c313c64e4403f930d0a2a1e4c4e480e5036d01febd181e13292006419d407b8c2a4f6a00cc0d50032184c0f085bf2fe101ce3e8884480334d6400c8b8280e34bbc845406980ca279cb1a93d5021a07da033c4b103464e44033861b046d019e25881a327220e3c6ee823701de009c98580a30b765bd202fcf432a6e583202ec67f19bd001e42987450dca14cc2d0858d0bea206c5148a2b19d6001c9a98cdc80b707c4be8405783d6045a027c86f03e2013a02ac06b0271014eabc8875009f1214052403380660aac08c954f002501368b694a68003000476a40498f622bc41cd80be80870bd4b88870480832a241a98aa2804f007400b80ea8027009c009400585ea001200ac015232a00043a0403f8f26143c03293d513ce0374b1a810d0b0e5e5c25e82c70f621ed43fb837f118a620417f884c802b367401f801500b2010401e871d117a01e2020c0011dae1c7400888bd0a1e5154852874d0dca38c4a7488e727925ff488e403f821649ea00ac0011dad004e08c80c8801f0354835400181220002003c93d128628644e98006801318443c985428003000471740078e5a1a7445040018022144c0148000800b023496095ca800300448a3800700120014007861300260004b9a92890a1e13fc8fe4001804a000404e80150a1e3e1200ac005001e184ca338fe7013a026437281ff0a6e001400785c70002020c0ba859321b6239c46f88e5279224f497584d3143e28740d1910f1046366c00a85b700f61f2c4d589530ac1004e0028da3013a143c6bb4009800e001400780010026) (ReplayFast.packedGroup 6 0x11e00c801110ee02fc07a80a300a6011c07c844b07b60f6405e80490186017401488770c4201fc0048399012e0aac5fa903e8187017402795de80bb00a4008850f0ada21dc31083bb012e20945fa834901863d1a024c02910ee004400c80bd00a60f6c051844b017e02c459a80490a2a0592024c02910ee006405f8011008e014c1ec80b101ea03e402e80fb0a1e024401380ef01da273c07587df00920332076c877003202fc02983d9012203d407c802700ba0114066c117004502f6014805307b203d407c80bf0a1e02f40588515019a15b47b181652c450336014850f004e03bc045808d2616178cc7c8542817b00a402983d90146112c07a80f9017e143c310931b261614540778e2f104a3e9c84081792c4501b6014801110ee188405487370a850106014812d02c9006605e8aa700322a54444887f111622145508aa515362a8c459978f0081006600c887700a6011c03640bd803221dc06680bd152903360148011019a2a842a08a9b0a26227444b80ec819b00a40088513019a2a5444d889501db2a8c08e8aa4819b006443b80bd820a014c036c3d9008328bc53b806d00f9006601480110a1e21dc00c8035000603345539349015202f408885132b062a9414184b108ae2a541e883d511220102066c029002200d400c850f10a203b454d80cd110e03cc55092030eee214c90440ed8052004401a80190a1e03fc5518885152a088c0768a61153217548fc40ff8052004407f8aa1006a00642878877298a5c24aaa8a9104fa29dc54e8251065643243bb8853219503fe43d888111122a945519703152903ce0148011006a006428785f523f103a6014801901d1033654d8aa71106222c43e8aa3152a22dc55240058dca001205cc68501c1028614c93c33185020654d8a2f041a2a52021c043002101fe01d807480ef452c27f814480cb0404089405381ea0282023c0f501fd010e28880358a264534021914b000e44ac01a8043229613cc0914043806a143c02186ed008d010e27f812a806b62a4004803501e6019402c804301e601649c988e72792019417a8077228d00d68a3800905ea00d40dd808d017201649c988e72792014c03bd48d006e644496b4053806a06ec04680590172010e32484f3219d00d68a3800905ea00c402187bd011e237c96280350c923f5ca4b8f56806b00c48a3800905ea010c3de808f11ce4f24376850f248a01fca468faf026e00d2021d1470012010c0ba8469228e062c0ba84cf05ea020437680190a1e408c7fb858d00a603348144043a28e002417a8031011e239c47193c912c601dc27f926509b601fca4680430c36452c94980c125ad010e2a982f5010e1bb42a187450086205c2d48825029a2a6a03bc03b024201da061cabd018628da023c047006e0164097803d01ba051a023c0470272001c091814b229e500c46f8081099e00648a39851295d011e28880468257044401e812b027d051e0818078828b13e48f04127819e049c09fc12500e904e600885151c5e04e417a8008827304e4057413d80b2049c02f4139ad8e38ba089c3e13271041e1d881070202524c03a825b022504d604c80b7077104ce1f083d501e1048e01e812300f104be02c808a825b016401d808d011601ae03c864d00ed012e035804a80ef01dc6a9407980f2354a03ac0751aa501f603e8d52825704d46a941298256354a093c1331aa504961688d5282470b546a94121825e354a01dc03b1aa500f601e8d5280b301646a9406983fe01a2029c053002103a607481b8823f30b4004404f816a013a08ec8a50799046e20483e8800f0304003407780b201da03cc05900f101d602c8074820b11ec07fc3d70141029e07f810502f2029a063c0c70e6a0382054d6152df2024a001c0a90a1e000a08bc09b02290336299954c8167116c22c83950045011e0668046809f0074059810e8003013c0004007800e57040004115800e2f3c000405380a60002074c0e90001041600381048227001c5fe40df800e037a088d1650001006e00d8000821f18c4000410d800e125a084c00714c9040e003945881ff001c0be40fb800e153207cc007088503d64bc800081e756d400040ed84b20002073c007233d0396003981081c7040c00040e19b02000206ed3d50001036e0f7800081af0b6400040d3ad160002068d6350001033ea938000819b000400380fa8197400400040c7ab120002060c9eb000102fe0038448817b566400040b993ce000205bd019000102c66878000815f001c8cd40ad800e465a054c00722e5029e0038f74814b0cdc00040a3800e1322050c0070995000e0038002813f001c7ad405980b2000204ec007216d024e0528000811b0284000408b81460002044c1eb0001019603280008107001c8ca407b946a01b453e4071a056422c93f89051d2101a600384c916aa0492033c001004e03acc2080a080c30f84250405f80ce000202ec007075e0ecc265402596b604641a58fa88047001c189400580020bd4ad288e5121a239c9ef93c911be133c040853325b21d340028597127a18e432281a10b2a124c4144009a1fe001e08580110a1e4534003805f0295001e2878001229a001c04f80610f26446c01180090a8601a402e808b201a48c491587b3004901868a6851100c247dc90080010296027c6a980712ae64112038c00711ca))) (q (ReplayFast.packedGroup 6 0x52e2006c10b21d200343218038807f052c08580508073052c0038091008600fc096803914a500de9aa80048047008c09c803680c306ec02c405d8636015202dc02d01b90166016808c80ab001c097402d80b2001e003802c803f4bd400f4053854a007a014c0d526410046c888010802b00a400a404f81ee0042026c0d50211012e014817a8093035412e404781aa00a4072404581aa5f0a01fc0292db500e601481b0800b00141094037800a2a5201ac0d5028100ce0148082805703548fc40278a860042012c0d520050086002835c803f00141ac401981aa4312009c0d50031003606a91fc800b0014008400b8042019ca6e94d6801300ec094813c800b0024096800480136294003c4f32256001c01b400180024542002c0290122004c005850f003a07fc244856d00aa00143088f6302ba38bc0bc800900c62c8404481b0801300a400e98a5000a004c7b184f30016184400f878d0a1e122407285570926472491480b901a203842bf85830d16647a002c029003a004c287856d314a002c00f878d012238bc004800d01ca29d40ae84f303e600a47d39277245205e4060800524f90036014801d03fe003406f87c905ea0092006c01d03fe0154598800d0052007493d8fa701060bd407e86f502f2124c5948b331642114c8e4400d80560074adf8181009a238c7b180ad11ba517406483572a9d0026c52801f0026002c00e80270012124c7b181ff001200e4471945d11ba06042ab8c390066472c00690e4804f00a4c52801f01220074009800b004e124c04140278052143c8e484f3001a48a402580b901ad007ec52914b09fe004e0488513027200a4287856d00260164046812f001600740ff801f318619340118115152e29dc3bd80e506ae2a8200fc029002600740ff801f036205940118a42803f0004014801f0a1e15b40098059011a00740ff814300462a5c5178aa301ca0824b8b8493148627bc4f881b902a6251c4988a9302360b0455284511521007e0098059011a04bc005850f003a07fc00f8029082a15b400e81ff091204e40118a91152e03942498a2f0102082406288b514863e047bd401fb1860182009c0290a1e15b400e81ff0026048c00f8099007a04bc0058139006a1dec01f8027014e08240228a3715d204ec1ab83dd14fd01160148647169500fe014800b0ef6143c2b680990246016404680dd025e054401f8a97154203941ab8a77256a049454e88d1153e1a6c8a5403f807a01649538078806b016406e81150206028403a40278052143c2b68a4d01ca016406e800b09121dec2a881250269007e014803d00b202340d88165021e041c09c8a42802700a402c800b0a1e00740ff84890a2a184406d80850362059401f856d318604ec52683dd01ca15443bd81148017052c000801d006a4a1c043800b00b2023404281bb1ec600a400081ff00e1002e000801f003a039c01395bf11c6517446e81810062123424984991ec6155c08c800b00260d4caa7400b8002039cadf88e328ba23740c080310aae491408c803300260a5400580ab0f9a01bc1c382a9125d00d600f801d004e30e40008f6c804f0004014915a803f00042879200803b411c00bc0110052143c00b401b8052412200cc0292239000600880010a2604e2000c0290022143c0008017806a446a000c0110a2a00a402388770002005c310801b0012006456c401b80522fd404a802917ea420200cc877021a1254830401780ae00a443b800900d2007a000c029008e0064200801b008a034c02480090002005c00f849b1c5e5b6c00e8a4b089a2aea00ec0470012126ca2388e7023e4f7c1af96b306ba0a9418d89b701262b7c032807a802f002400b849b003d005e3a280d901b62b8443d889315c62b642f1808d0126007400b89e307c20f7c03d40018052006c008850f10ee114c227800127564b940778027075e4c2c08b8072800321dc008801b008a0004098854104d90006014844f08a6036c289880f0002211405b886b0fb61f641dc802301de0f742514049825e036c024809b0076049c01140498076016406e8147025d011600d8045005221dc31080110a1e04c402987d1275653149728453087e0ec40778027021e30d42b540458052006c008804f10ee188428780a92692025c036851331de02cc011844d008a0124438930b01e2038c2869939012604cc39b805a8093121c05280928037012400d80e900ba0154036c06d025d01760148011009221dc00d80e90a2602a4011862103621134051850f00ba022c02d87370eee031c03b812e81175c242a1405d8052004443b80a90c420174058962b00da022a058d5550a85017605b805b0b361cdc0658092803700a405180490022143c43b805d0c4202a49a4851308b2008c1398261298a099c1c6805b0c16006c3bb807700e90176014805c814700a4024887708a6025c02ec0b102ca017204bd38f1842024a02ec0290022143c2b68a4b149a039424d8348809300a4008850f0ada21dc0248453089e017431080b11ec60594b118a4b14ba5e3c4428a5880bb00a4008850f10ee01740728349093604c45258ad92756082c51a405d80520044287856d15da2b5c4458ae4809300a443b80490c42014e0298ae315c221f456c405380a62c7444b8b0080a721fc4458afe809300a407480b102ca2974525887f14b5) (q (ReplayFast.packedGroup 3 0x4c002c05d00c2052c01f80292b4a239448688e727be007401080050e8a17c40134029821604e4019810b0296001c018808f11c6258c057809d2eca04b404f401f81320032008c057001b000400380910216052c006812300220104096801f0052011c01f804d2c2100a6003800d024600fc02d805900020174048800702960034008804f0082007cad288e727be1434029807c803f016c02c8001000e042c02e809102960034008804f0a1a01f41528123025a011402080030052007c047400d80aa001c02c800d004b00f4035400d821601740a5914b006a00fc00680490072000c0098019004a1d7401782ad02ea) (ReplayFast.packedGroup 2 0xaa016400380250006058c002814b002e000c1b58007002e000c0b18015000a006c00b8055003e052c048810b0002012c7ac80cf0966008a002c00d003e00b4003801700b6004401d93c3016a002402f807f2b56002a001c0610296005c00880050006004c0158019001e17dc01b80ba8027)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37854 : (runProg 6 (evenMask 217) (s37854,get4 s37854 0) p37854).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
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
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 42, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6421 := (m.poolC false [20, 43] [24] 0 0 (by decide))
  have Z6422 := (m.poolC false [20, 43] [24] 1 0 (by decide))
  have Z6423 := (m.poolC false [20, 43] [58] 0 0 (by decide))
  have Z6424 := (m.poolC false [20, 43] [58] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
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
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h36 h38 h44 h72 h85 h102 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u103 := (R u102 (R u101 Z1889 101) 102)
  have u97 := (R u102 (R u101 Z1890 101) 102)
  have u109 := (R u102 (R u101 Z1891 101) 102)
  have u117 := (R u102 (R u101 Z1892 101) 102)
  have u69 := (R u102 (R u101 Z1893 101) 102)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6421 u21 21) u44 44) u85 85) u108 108)
  have u89 := (R (R (R (R Z6422 u21 21) u44 44) u85 85) u108 108)
  have u59 := (R (R (R (R Z6423 u21 21) u44 44) u85 85) u108 108)
  have u123 := (R (R (R (R Z6424 u21 21) u44 44) u85 85) u108 108)
  have good : Claims4 f s37854 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z3103 u108 108) u123 123),Z7354,(R u1 Z3 1)⟩,⟨Z781,Z3874,(R (R Z7753 u44 44) u108 108),Z781⟩,⟨Z1500,Z5338,Z1500,Z1500⟩,⟨Z2450,Z6936,Z2450,Z2450⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3269,(R (R Z7468 u44 44) u108 108),(R u37 (R u1 Z201 1) 37)⟩,⟨Z933,(R (R Z4792 u8 8) u72 72),(R (R Z7823 u44 44) u108 108),Z933⟩,⟨(R u91 Z1592 91),Z5587,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2616 u59 59),Z7013,(R Z2616 u59 59),(R Z2616 u59 59)⟩⟩,⟨⟨(R u91 Z544 91),Z3441,(R (R Z7572 u21 21) u85 85),(R u91 Z544 91)⟩,⟨Z1133,(R (R Z4888 u8 8) u72 72),Z1133,Z1133⟩,⟨(R u36 Z1837 36),Z5868,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R Z2777 u38 38),Z7144,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z686,Z3696,Z7655,Z686⟩,⟨Z1307,Z5111,Z1307,Z1307⟩,⟨Z2211,Z6848,Z2211,Z2211⟩,⟨Z2896,Z7245,Z2896,Z2896⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3175,(R (R Z7377 u44 44) u108 108),(R u65 Z31 65)⟩,⟨Z810,(R (R Z4033 u8 8) u72 72),Z7772,Z810⟩,⟨Z1516,Z5408,Z1516,Z1516⟩,⟨(R Z2484 u108 108),Z6953,(R Z2484 u108 108),(R Z2484 u108 108)⟩⟩,⟨⟨(R (R (R Z348 u69 69) u72 72) u103 103),Z3285,(R (R Z7492 u21 21) u85 85),(R (R (R Z348 u69 69) u72 72) u103 103)⟩,⟨(R u91 Z982 91),(R (R Z4809 u8 8) u72 72),Z7849,(R u91 Z982 91)⟩,⟨Z1631,Z5696,Z1631,Z1631⟩,⟨Z2651,Z7034,Z2651,Z2651⟩⟩,⟨⟨(R Z588 u44 44),Z3536,(R (R Z7593 u21 21) u85 85),(R Z588 u44 44)⟩,⟨Z1157,Z4912,Z1157,Z1157⟩,⟨(R u102 (R u101 Z1941 101) 102),(R (R Z6757 u44 44) u108 108),(R u102 (R u101 Z1941 101) 102),(R u102 (R u101 Z1941 101) 102)⟩,⟨Z2810,Z7160,Z2810,Z2810⟩⟩,⟨⟨Z708,Z3752,Z7673,Z708⟩,⟨(R Z1356 u89 89),Z5141,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨Z2329,(R (R Z6865 u44 44) u108 108),Z2329,Z2329⟩,⟨(R u57 Z2915 57),Z7269,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3202,Z7405,(R u65 Z66 65)⟩,⟨(R u65 Z866 65),(R (R Z4752 u8 8) u72 72),Z7789,(R u65 Z866 65)⟩,⟨Z1536,Z5452,Z1536,Z1536⟩,⟨Z2554,(R (R Z6975 u44 44) u108 108),Z2554,Z2554⟩⟩,⟨⟨Z459,Z3310,Z7516,Z459⟩,⟨Z1018,(R (R Z4834 u8 8) u72 72),Z1018,Z1018⟩,⟨Z1652,Z5797,Z1652,Z1652⟩,⟨(R u36 Z2667 36),Z7086,(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨(R Z617 u108 108),Z3577,(R (R Z7609 u21 21) u85 85),(R Z617 u108 108)⟩,⟨Z1199,Z5069,Z1199,Z1199⟩,⟨(R u102 Z2051 102),(R (R Z6799 u44 44) u108 108),(R u102 Z2051 102),(R u102 Z2051 102)⟩,⟨(R Z2857 u103 103),Z7191,(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨Z728,Z3789,(R (R Z7698 u44 44) u108 108),Z728⟩,⟨(R u27 Z1398 27),Z5177,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2374,Z6893,Z2374,Z2374⟩,⟨(R u57 Z2949 57),Z7296,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3245,(R (R Z7437 u44 44) u108 108),(R u65 Z125 65)⟩,⟨Z914,(R (R Z4769 u8 8) u72 72),Z7807,Z914⟩,⟨Z1553,Z5493,Z1553,Z1553⟩,⟨Z2579,Z6997,Z2579,Z2579⟩⟩,⟨⟨Z498,Z3373,Z7544,Z498⟩,⟨Z1038,(R (R Z4857 u8 8) u72 72),Z1038,Z1038⟩,⟨Z1765,Z5847,Z1765,Z1765⟩,⟨(R Z2698 u100 100),(R (R Z7111 u44 44) u108 108),(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨(R (R Z670 u69 69) u109 109),Z3633,(R (R Z7625 u21 21) u85 85),(R (R Z670 u69 69) u109 109)⟩,⟨Z1228,Z5089,Z1228,Z1228⟩,⟨(R Z2141 u44 44),(R (R Z6822 u44 44) u108 108),(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨Z2874,(R (R Z7219 u21 21) u85 85),Z2874,Z2874⟩⟩,⟨⟨Z759,Z3830,(R (R Z7734 u44 44) u108 108),Z759⟩,⟨(R u91 Z1430 91),Z5213,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2415,(R (R Z6919 u21 21) u85 85),Z2415,Z2415⟩,⟨(R u121 Z2981 121),(R (R Z7322 u21 21) u85 85),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u57 Z3112 57),Z7360,(R u1 Z8 1)⟩,⟨Z789,Z3879,Z7757,Z789⟩,⟨Z1504,Z5370,Z1504,Z1504⟩,⟨(R Z2460 u44 44),Z6940,(R Z2460 u44 44),(R Z2460 u44 44)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3273,(R (R Z7472 u44 44) u108 108),(R (R Z269 u8 8) u38 38)⟩,⟨(R u27 Z938 27),(R (R Z4796 u8 8) u72 72),(R (R Z7827 u44 44) u108 108),(R u27 Z938 27)⟩,⟨Z1606,Z5604,Z1606,Z1606⟩,⟨Z2627,(R (R Z7017 u44 44) u108 108),Z2627,Z2627⟩⟩,⟨⟨(R u91 Z554 91),Z3463,(R (R Z7576 u21 21) u85 85),(R u91 Z554 91)⟩,⟨Z1137,(R (R Z4892 u8 8) u72 72),Z1137,Z1137⟩,⟨(R u37 Z1881 37),Z5872,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u102 Z2791 102),Z7148,(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨Z690,Z3710,(R (R Z7660 u44 44) u108 108),Z690⟩,⟨(R Z1330 u25 25),Z5116,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R (R Z2220 u108 108) u123 123),Z6852,(R (R Z2220 u108 108) u123 123),(R (R Z2220 u108 108) u123 123)⟩,⟨Z2900,Z7255,Z2900,Z2900⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3181,(R (R Z7381 u44 44) u108 108),(R u1 Z38 1)⟩,⟨Z819,Z4669,(R (R Z7776 u44 44) u108 108),Z819⟩,⟨Z1520,Z5412,Z1520,Z1520⟩,⟨(R u57 Z2490 57),(R (R Z6960 u21 21) u85 85),(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨Z406,Z3294,(R (R Z7497 u21 21) u85 85),Z406⟩,⟨Z995,(R (R Z4814 u8 8) u72 72),Z995,Z995⟩,⟨Z1640,Z5707,Z1640,Z1640⟩,⟨(R u36 Z2655 36),Z7044,(R u36 Z2655 36),(R u36 Z2655 36)⟩⟩,⟨⟨Z592,Z3546,(R (R Z7597 u21 21) u85 85),Z592⟩,⟨(R Z1174 u21 21),Z4957,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u37 Z1961 37),(R (R Z6766 u21 21) u85 85),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2821,Z7169,Z2821,Z2821⟩⟩,⟨⟨Z713,Z3759,Z7678,Z713⟩,⟨(R u27 Z1365 27),Z5161,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2341,Z6869,Z2341,Z2341⟩,⟨(R u57 Z2926 57),(R (R Z7273 u44 44) u108 108),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3207,(R (R Z7417 u21 21) u85 85),(R u65 Z71 65)⟩,⟨Z885,(R (R Z4756 u8 8) u72 72),Z7794,Z885⟩,⟨Z1540,Z5462,Z1540,Z1540⟩,⟨Z2560,Z6979,Z2560,Z2560⟩⟩,⟨⟨Z481,Z3314,Z7526,Z481⟩,⟨Z1025,(R (R Z4842 u8 8) u72 72),Z1025,Z1025⟩,⟨Z1656,Z5808,Z1656,Z1656⟩,⟨Z2677,Z7090,Z2677,Z2677⟩⟩,⟨⟨Z639,Z3591,(R (R (R (R Z7613 u21 21) u44 44) u85 85) u108 108),Z639⟩,⟨Z1203,Z5074,Z1203,Z1203⟩,⟨Z2086,Z6804,Z2086,Z2086⟩,⟨Z2861,Z7198,Z2861,Z2861⟩⟩,⟨⟨Z735,Z3813,(R (R Z7712 u44 44) u108 108),Z735⟩,⟨(R u27 Z1402 27),Z5181,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2385,Z6902,Z2385,Z2385⟩,⟨(R u57 Z2953 57),Z7301,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3252,Z7445,(R u65 Z130 65)⟩,⟨Z921,(R (R Z4776 u8 8) u72 72),Z7811,Z921⟩,⟨(R u27 Z1560 27),Z5500,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2583,Z7001,Z2583,Z2583⟩⟩,⟨⟨Z504,Z3380,(R (R Z7549 u44 44) u108 108),Z504⟩,⟨Z1095,(R (R Z4872 u8 8) u72 72),Z1095,Z1095⟩,⟨(R (R (R Z1813 u97 97) u100 100) u103 103),Z5851,(R (R (R Z1813 u97 97) u100 100) u103 103),(R (R (R Z1813 u97 97) u100 100) u103 103)⟩,⟨(R u37 Z2708 37),Z7119,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z674,Z3641,(R (R Z7632 u21 21) u85 85),Z674⟩,⟨Z1234,Z5095,Z1234,Z1234⟩,⟨Z2163,Z6830,Z2163,Z2163⟩,⟨Z2879,(R (R Z7224 u21 21) u85 85),Z2879,Z2879⟩⟩,⟨⟨Z764,Z3840,Z7739,Z764⟩,⟨(R Z1470 u25 25),Z5233,(R Z1470 u25 25),(R Z1470 u25 25)⟩,⟨(R (R Z2430 u103 103) u109 109),Z6923,(R (R Z2430 u103 103) u109 109),(R (R Z2430 u103 103) u109 109)⟩,⟨(R (R Z3073 u44 44) u59 59),(R (R Z7326 u21 21) u85 85),(R (R Z3073 u44 44) u59 59),(R (R Z3073 u44 44) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u121 Z3138 121),Z7368,(R u1 Z15 1)⟩,⟨(R Z799 u8 8),Z3883,Z7763,(R Z799 u8 8)⟩,⟨Z1508,Z5388,Z1508,Z1508⟩,⟨Z2469,Z6945,Z2469,Z2469⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z3277,Z7476,(R (R Z294 u69 69) u72 72)⟩,⟨(R u91 Z964 91),(R (R Z4800 u8 8) u72 72),(R (R Z7831 u44 44) u108 108),(R u91 Z964 91)⟩,⟨Z1618,Z5659,Z1618,Z1618⟩,⟨(R Z2642 u123 123),(R (R Z7021 u44 44) u108 108),(R Z2642 u123 123),(R Z2642 u123 123)⟩⟩,⟨⟨Z560,Z3483,(R (R Z7582 u21 21) u85 85),Z560⟩,⟨(R Z1143 u85 85),(R (R Z4896 u8 8) u72 72),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u102 (R u101 Z1933 101) 102),(R (R Z6724 u44 44) u108 108),(R u102 (R u101 Z1933 101) 102),(R u102 (R u101 Z1933 101) 102)⟩,⟨(R u102 Z2795 102),(R (R Z7152 u44 44) u108 108),(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨Z699,Z3722,Z7664,Z699⟩,⟨Z1346,Z5129,Z1346,Z1346⟩,⟨(R u37 Z2284 37),Z6857,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z2904,Z7260,Z2904,Z2904⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3193,Z7385,(R u1 Z42 1)⟩,⟨Z826,(R (R Z4738 u8 8) u72 72),(R (R Z7780 u44 44) u108 108),Z826⟩,⟨Z1526,Z5417,Z1526,Z1526⟩,⟨(R u121 Z2523 121),(R (R Z6965 u21 21) u85 85),(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨(R u1 Z417 1),Z3300,Z7502,(R u1 Z417 1)⟩,⟨Z1007,(R (R Z4822 u8 8) u72 72),Z1007,Z1007⟩,⟨Z1644,Z5737,Z1644,Z1644⟩,⟨(R u36 Z2659 36),Z7059,(R u36 Z2659 36),(R u36 Z2659 36)⟩⟩,⟨⟨Z603,Z3564,(R (R Z7601 u21 21) u85 85),Z603⟩,⟨Z1183,Z5025,Z1183,Z1183⟩,⟨(R u37 Z1971 37),Z6771,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2830,Z7178,Z2830,Z2830⟩⟩,⟨⟨Z719,Z3764,Z7685,Z719⟩,⟨(R u91 Z1381 91),Z5165,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2350 u38 38),Z6876,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 Z2933 121),(R (R Z7277 u44 44) u108 108),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3211,Z7426,(R u1 Z92 1)⟩,⟨Z898,(R (R Z4761 u8 8) u72 72),(R (R Z7799 u44 44) u108 108),Z898⟩,⟨Z1545,Z5478,Z1545,Z1545⟩,⟨Z2565,(R (R Z6985 u44 44) u108 108),Z2565,Z2565⟩⟩,⟨⟨Z486,Z3321,Z7533,Z486⟩,⟨Z1029,(R (R Z4846 u8 8) u72 72),Z1029,Z1029⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5814,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2684,(R (R Z7098 u21 21) u85 85),Z2684,Z2684⟩⟩,⟨⟨Z645,Z3603,(R (R (R (R Z7617 u21 21) u44 44) u85 85) u108 108),Z645⟩,⟨Z1210,Z5081,Z1210,Z1210⟩,⟨(R (R Z2112 u97 97) u109 109),(R (R Z6810 u21 21) u85 85),(R (R Z2112 u97 97) u109 109),(R (R Z2112 u97 97) u109 109)⟩,⟨Z2866,Z7205,Z2866,Z2866⟩⟩,⟨⟨Z749,Z3818,(R (R Z7716 u44 44) u108 108),Z749⟩,⟨(R u91 Z1422 91),Z5185,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2395,Z6908,Z2395,Z2395⟩,⟨(R u121 Z2973 121),Z7310,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩⟩,⟨⟨⟨Z175,(R Z3260 u123 123),Z7450,Z175⟩,⟨Z925,(R (R Z4781 u8 8) u72 72),Z7815,Z925⟩,⟨(R u27 Z1571 27),Z5508,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2588,Z7005,Z2588,Z2588⟩⟩,⟨⟨Z509,Z3388,Z7555,Z509⟩,⟨Z1109,(R (R Z4877 u8 8) u72 72),Z1109,Z1109⟩,⟨(R u36 Z1821 36),Z5855,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2758,Z7129,Z2758,Z2758⟩⟩,⟨⟨Z678,Z3661,Z7644,Z678⟩,⟨Z1242,Z5099,Z1242,Z1242⟩,⟨(R Z2167 u108 108),Z6835,(R Z2167 u108 108),(R Z2167 u108 108)⟩,⟨Z2888,Z7230,Z2888,Z2888⟩⟩,⟨⟨Z770,Z3859,Z7745,Z770⟩,⟨Z1477,Z5305,Z1477,Z1477⟩,⟨Z2435,Z6927,Z2435,Z2435⟩,⟨(R (R Z3077 u44 44) u59 59),Z7338,(R (R Z3077 u44 44) u59 59),(R (R Z3077 u44 44) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3166,Z7372,(R u65 Z21 65)⟩,⟨Z804,Z3887,Z7768,Z804⟩,⟨Z1512,Z5401,Z1512,Z1512⟩,⟨Z2477,Z6949,Z2477,Z2477⟩⟩,⟨⟨(R Z323 u8 8),Z3281,Z7485,(R Z323 u8 8)⟩,⟨(R u91 Z973 91),(R (R Z4805 u8 8) u72 72),Z7837,(R u91 Z973 91)⟩,⟨Z1623,Z5676,Z1623,Z1623⟩,⟨Z2647,Z7025,Z2647,Z2647⟩⟩,⟨⟨Z576,Z3508,(R (R Z7589 u21 21) u85 85),Z576⟩,⟨Z1147,(R (R Z4901 u8 8) u72 72),Z1147,Z1147⟩,⟨(R u102 (R u101 Z1937 101) 102),Z6734,(R u102 (R u101 Z1937 101) 102),(R u102 (R u101 Z1937 101) 102)⟩,⟨(R u102 Z2799 102),(R (R Z7156 u44 44) u108 108),(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨Z703,Z3743,(R (R Z7669 u44 44) u108 108),Z703⟩,⟨Z1352,Z5134,Z1352,Z1352⟩,⟨(R u37 Z2291 37),Z6861,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z2908,Z7264,Z2908,Z2908⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3197,Z7393,(R u65 Z62 65)⟩,⟨Z830,(R (R Z4745 u8 8) u72 72),Z7784,Z830⟩,⟨Z1532,Z5441,Z1532,Z1532⟩,⟨Z2547,(R (R Z6970 u21 21) u85 85),Z2547,Z2547⟩⟩,⟨⟨(R u65 Z443 65),Z3305,Z7506,(R u65 Z443 65)⟩,⟨Z1013,(R (R Z4826 u8 8) u72 72),Z1013,Z1013⟩,⟨Z1648,Z5750,Z1648,Z1648⟩,⟨(R u36 Z2663 36),Z7071,(R u36 Z2663 36),(R u36 Z2663 36)⟩⟩,⟨⟨(R Z613 u108 108),Z3570,(R (R (R (R Z7605 u21 21) u44 44) u85 85) u108 108),(R Z613 u108 108)⟩,⟨(R Z1195 u85 85),Z5064,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2011,(R (R Z6786 u44 44) u108 108),Z2011,Z2011⟩,⟨Z2850,Z7187,Z2850,Z2850⟩⟩,⟨⟨Z723,Z3780,Z7693,Z723⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z5172,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨(R Z2355 u38 38),Z6889,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R (R u121 (R Z2945 u89 89) 121) u123 123),Z7283,(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3236 u59 59),Z7430,(R u65 Z115 65)⟩,⟨Z909,(R (R Z4765 u8 8) u72 72),Z7803,Z909⟩,⟨Z1549,Z5487,Z1549,Z1549⟩,⟨Z2571,Z6992,Z2571,Z2571⟩⟩,⟨⟨Z492,Z3341,Z7538,Z492⟩,⟨Z1033,(R (R Z4852 u8 8) u72 72),Z1033,Z1033⟩,⟨(R u36 Z1726 36),Z5840,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R Z2694 u100 100),(R (R Z7103 u21 21) u85 85),(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R Z665 u69 69),Z3616,(R (R Z7621 u21 21) u85 85),(R Z665 u69 69)⟩,⟨(R Z1222 u8 8),Z5085,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2137,(R (R Z6814 u21 21) u85 85),Z2137,Z2137⟩,⟨Z2870,Z7214,Z2870,Z2870⟩⟩,⟨⟨Z754,Z3824,Z7720,Z754⟩,⟨(R u91 Z1426 91),Z5190,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2404,Z6913,Z2404,Z2404⟩,⟨(R u121 Z2977 121),Z7314,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),Z3265,Z7463,(R (R Z190 u72 72) u100 100)⟩,⟨Z929,(R (R Z4785 u8 8) u72 72),(R (R Z7819 u44 44) u108 108),Z929⟩,⟨(R u91 Z1585 91),Z5556,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2592,(R (R Z7009 u44 44) u108 108),Z2592,Z2592⟩⟩,⟨⟨(R u27 Z522 27),Z3432,(R (R Z7568 u21 21) u85 85),(R u27 Z522 27)⟩,⟨Z1113,(R (R Z4884 u8 8) u72 72),Z1113,Z1113⟩,⟨(R u36 Z1828 36),Z5861,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2768,(R (R Z7138 u44 44) u108 108),Z2768,Z2768⟩⟩,⟨⟨Z682,Z3670,Z7650,Z682⟩,⟨(R Z1250 u72 72),Z5104,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R (R Z2193 u44 44) u59 59),Z6842,(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩,⟨Z2892,Z7238,Z2892,Z2892⟩⟩,⟨⟨Z774,Z3863,(R (R Z7749 u44 44) u108 108),Z774⟩,⟨(R (R Z1495 u85 85) u89 89),Z5320,(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,⟨Z2443,Z6932,Z2443,Z2443⟩,⟨(R (R Z3099 u108 108) u123 123),Z7347,(R (R Z3099 u108 108) u123 123),(R (R Z3099 u108 108) u123 123)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3105,(R (R Z7355 u44 44) u108 108),(R u1 Z5 1)⟩,⟨Z783,Z3875,Z7754,Z783⟩,⟨Z1501,Z5354,Z1501,Z1501⟩,⟨Z2451,Z6937,Z2451,Z2451⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3270,(R (R Z7469 u44 44) u108 108),(R u37 (R u1 Z207 1) 37)⟩,⟨Z934,(R (R Z4793 u8 8) u72 72),(R (R Z7824 u44 44) u108 108),Z934⟩,⟨(R u91 Z1596 91),Z5594,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2618 u59 59),Z7014,(R Z2618 u59 59),(R Z2618 u59 59)⟩⟩,⟨⟨(R u91 Z546 91),Z3443,(R (R Z7573 u21 21) u85 85),(R u91 Z546 91)⟩,⟨Z1134,(R (R Z4889 u8 8) u72 72),Z1134,Z1134⟩,⟨(R (R u36 Z1843 36) u44 44),Z5869,(R (R u36 Z1843 36) u44 44),(R (R u36 Z1843 36) u44 44)⟩,⟨(R Z2778 u38 38),(R (R Z7145 u44 44) u108 108),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z687,Z3703,Z7656,Z687⟩,⟨Z1319,Z5112,Z1319,Z1319⟩,⟨Z2214,(R (R Z6849 u44 44) u108 108),Z2214,Z2214⟩,⟨Z2897,Z7248,Z2897,Z2897⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3178,(R (R Z7378 u44 44) u108 108),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z813,(R (R Z4035 u8 8) u72 72),Z7773,Z813⟩,⟨Z1517,Z5409,Z1517,Z1517⟩,⟨Z2485,Z6955,Z2485,Z2485⟩⟩,⟨⟨(R (R (R Z349 u69 69) u72 72) u103 103),Z3286,(R (R (R (R Z7494 u21 21) u44 44) u85 85) u108 108),(R (R (R Z349 u69 69) u72 72) u103 103)⟩,⟨Z985,(R (R Z4810 u8 8) u72 72),Z7850,Z985⟩,⟨Z1634,Z5700,Z1634,Z1634⟩,⟨Z2652,Z7037,Z2652,Z2652⟩⟩,⟨⟨(R Z589 u44 44),Z3539,(R (R Z7594 u21 21) u85 85),(R Z589 u44 44)⟩,⟨Z1158,Z4917,Z1158,Z1158⟩,⟨(R u102 Z1957 102),Z6758,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2811,Z7161,Z2811,Z2811⟩⟩,⟨⟨Z709,Z3754,Z7674,Z709⟩,⟨(R Z1357 u89 89),Z5146,(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨Z2332,(R (R Z6866 u44 44) u108 108),Z2332,Z2332⟩,⟨(R u57 Z2916 57),Z7270,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3203,(R (R Z7412 u21 21) u85 85),(R u65 Z67 65)⟩,⟨(R u65 Z872 65),(R (R Z4753 u8 8) u72 72),Z7790,(R u65 Z872 65)⟩,⟨Z1537,Z5457,Z1537,Z1537⟩,⟨Z2557,Z6976,Z2557,Z2557⟩⟩,⟨⟨Z471,Z3311,Z7519,Z471⟩,⟨Z1019,(R (R Z4836 u8 8) u72 72),Z1019,Z1019⟩,⟨Z1653,Z5800,Z1653,Z1653⟩,⟨Z2669,Z7087,Z2669,Z2669⟩⟩,⟨⟨Z618,Z3578,(R (R Z7610 u21 21) u85 85),Z618⟩,⟨(R Z1200 u85 85),Z5071,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R (R (R Z2062 u72 72) u100 100) u103 103),Z6800,(R (R (R Z2062 u72 72) u100 100) u103 103),(R (R (R Z2062 u72 72) u100 100) u103 103)⟩,⟨(R (R Z2858 u103 103) u117 117),Z7194,(R (R Z2858 u103 103) u117 117),(R (R Z2858 u103 103) u117 117)⟩⟩,⟨⟨Z729,Z3799,Z7701,Z729⟩,⟨(R u27 Z1399 27),Z5178,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u102 Z2375 102),(R (R Z6894 u44 44) u108 108),(R u102 Z2375 102),(R u102 Z2375 102)⟩,⟨(R u57 Z2950 57),Z7297,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3246,Z7438,(R u65 Z126 65)⟩,⟨Z916,(R (R Z4770 u8 8) u72 72),Z7808,Z916⟩,⟨(R u27 Z1554 27),Z5494,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2580,Z6998,Z2580,Z2580⟩⟩,⟨⟨Z499,Z3375,(R (R Z7546 u44 44) u108 108),Z499⟩,⟨Z1039,(R (R Z4858 u8 8) u72 72),Z1039,Z1039⟩,⟨Z1791,Z5848,Z1791,Z1791⟩,⟨(R Z2699 u100 100),Z7112,(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨Z671,Z3635,(R (R Z7627 u21 21) u85 85),Z671⟩,⟨Z1229,Z5090,Z1229,Z1229⟩,⟨(R Z2143 u44 44),Z6823,(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨Z2875,(R (R (R (R Z7220 u21 21) u44 44) u85 85) u108 108),Z2875,Z2875⟩⟩,⟨⟨Z760,Z3833,Z7735,Z760⟩,⟨Z1446,Z5214,Z1446,Z1446⟩,⟨Z2418,Z6920,Z2418,Z2418⟩,⟨(R u121 Z2982 121),(R (R Z7323 u21 21) u85 85),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u57 Z3117 57),Z7361,(R u1 Z9 1)⟩,⟨Z790,Z3880,Z7758,Z790⟩,⟨Z1505,Z5372,Z1505,Z1505⟩,⟨(R Z2461 u44 44),Z6942,(R Z2461 u44 44),(R Z2461 u44 44)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3274,(R (R Z7473 u44 44) u108 108),(R (R Z270 u8 8) u38 38)⟩,⟨(R u27 Z941 27),(R (R Z4797 u8 8) u72 72),(R (R Z7828 u44 44) u108 108),(R u27 Z941 27)⟩,⟨Z1608,Z5606,Z1608,Z1608⟩,⟨Z2630,(R (R Z7018 u44 44) u108 108),Z2630,Z2630⟩⟩,⟨⟨(R u91 Z555 91),Z3470,(R (R Z7578 u21 21) u85 85),(R u91 Z555 91)⟩,⟨Z1138,(R (R Z4893 u8 8) u72 72),Z1138,Z1138⟩,⟨(R u37 Z1885 37),(R (R Z6718 u21 21) u85 85),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2792,Z7149,Z2792,Z2792⟩⟩,⟨⟨Z691,Z3713,Z7661,Z691⟩,⟨(R Z1331 u25 25),Z5124,(R Z1331 u25 25),(R Z1331 u25 25)⟩,⟨(R (R Z2221 u108 108) u123 123),Z6853,(R (R Z2221 u108 108) u123 123),(R (R Z2221 u108 108) u123 123)⟩,⟨Z2901,Z7257,Z2901,Z2901⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3186,(R (R Z7382 u44 44) u108 108),(R u1 Z39 1)⟩,⟨Z822,Z4671,(R (R Z7777 u44 44) u108 108),Z822⟩,⟨Z1522,Z5413,Z1522,Z1522⟩,⟨(R u57 Z2497 57),(R (R Z6961 u21 21) u85 85),(R u57 Z2497 57),(R u57 Z2497 57)⟩⟩,⟨⟨(R u1 Z408 1),Z3296,(R (R Z7498 u21 21) u85 85),(R u1 Z408 1)⟩,⟨Z1001,(R (R Z4815 u8 8) u72 72),Z1001,Z1001⟩,⟨Z1641,Z5734,Z1641,Z1641⟩,⟨Z2656,Z7045,Z2656,Z2656⟩⟩,⟨⟨Z593,Z3550,(R (R (R (R Z7598 u21 21) u44 44) u85 85) u108 108),Z593⟩,⟨Z1180,Z4962,Z1180,Z1180⟩,⟨(R u37 Z1962 37),Z6768,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2824,Z7173,Z2824,Z2824⟩⟩,⟨⟨Z714,Z3760,Z7680,Z714⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z5162,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨Z2342,Z6870,Z2342,Z2342⟩,⟨(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R Z7274 u44 44) u108 108),(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩⟩⟩,⟨⟨⟨Z87,Z3208,(R (R Z7418 u21 21) u85 85),Z87⟩,⟨Z892,(R (R Z4757 u8 8) u72 72),Z7795,Z892⟩,⟨Z1541,Z5463,Z1541,Z1541⟩,⟨Z2561,Z6980,Z2561,Z2561⟩⟩,⟨⟨Z482,Z3315,Z7529,Z482⟩,⟨Z1026,(R (R Z4843 u8 8) u72 72),Z1026,Z1026⟩,⟨Z1657,Z5811,Z1657,Z1657⟩,⟨Z2678,Z7093,Z2678,Z2678⟩⟩,⟨⟨Z640,Z3593,(R (R (R (R Z7614 u21 21) u44 44) u85 85) u108 108),Z640⟩,⟨Z1205,Z5076,Z1205,Z1205⟩,⟨(R u121 Z2093 121),Z6805,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2862,Z7199,Z2862,Z2862⟩⟩,⟨⟨Z737,Z3814,(R (R Z7713 u44 44) u108 108),Z737⟩,⟨(R u27 Z1403 27),Z5182,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2388,Z6905,Z2388,Z2388⟩,⟨(R u57 Z2954 57),Z7303,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩,⟨⟨⟨Z141,Z3257,(R (R Z7446 u44 44) u108 108),Z141⟩,⟨Z922,(R (R Z4777 u8 8) u72 72),Z7812,Z922⟩,⟨(R u27 Z1564 27),Z5504,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2585,(R (R Z7002 u44 44) u108 108),Z2585,Z2585⟩⟩,⟨⟨Z506,Z3382,(R (R Z7550 u44 44) u108 108),Z506⟩,⟨Z1106,(R (R Z4874 u8 8) u72 72),Z1106,Z1106⟩,⟨(R (R (R Z1814 u97 97) u100 100) u103 103),Z5852,(R (R (R Z1814 u97 97) u100 100) u103 103),(R (R (R Z1814 u97 97) u100 100) u103 103)⟩,⟨(R u37 Z2714 37),(R (R Z7121 u44 44) u108 108),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z675,Z3642,(R (R Z7636 u44 44) u108 108),Z675⟩,⟨Z1236,Z5096,Z1236,Z1236⟩,⟨(R Z2164 u108 108),(R (R Z6832 u44 44) u108 108),(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨Z2881,(R (R Z7225 u21 21) u85 85),Z2881,Z2881⟩⟩,⟨⟨Z765,Z3841,Z7740,Z765⟩,⟨(R (R Z1472 u21 21) u25 25),Z5281,(R (R Z1472 u21 21) u25 25),(R (R Z1472 u21 21) u25 25)⟩,⟨(R (R Z2432 u103 103) u109 109),Z6924,(R (R Z2432 u103 103) u109 109),(R (R Z2432 u103 103) u109 109)⟩,⟨(R Z3074 u59 59),(R (R Z7331 u21 21) u85 85),(R Z3074 u59 59),(R Z3074 u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u121 Z3144 121),Z7369,(R u1 Z16 1)⟩,⟨(R Z801 u8 8),Z3884,Z7764,(R Z801 u8 8)⟩,⟨Z1509,Z5389,Z1509,Z1509⟩,⟨Z2470,(R (R Z6946 u21 21) u85 85),Z2470,Z2470⟩⟩,⟨⟨Z300,Z3278,Z7478,Z300⟩,⟨(R u91 Z967 91),(R (R Z4801 u8 8) u72 72),(R (R Z7832 u44 44) u108 108),(R u91 Z967 91)⟩,⟨Z1620,Z5661,Z1620,Z1620⟩,⟨(R Z2644 u123 123),Z7022,(R Z2644 u123 123),(R Z2644 u123 123)⟩⟩,⟨⟨Z565,Z3489,(R (R Z7584 u21 21) u85 85),Z565⟩,⟨(R Z1144 u85 85),(R (R Z4898 u8 8) u72 72),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u102 (R u101 Z1934 101) 102),Z6725,(R u102 (R u101 Z1934 101) 102),(R u102 (R u101 Z1934 101) 102)⟩,⟨(R u102 Z2796 102),(R (R Z7153 u44 44) u108 108),(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨Z700,Z3724,Z7665,Z700⟩,⟨Z1347,Z5131,Z1347,Z1347⟩,⟨(R u37 Z2285 37),Z6858,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z2905,Z7261,Z2905,Z2905⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3194,Z7386,(R u1 Z43 1)⟩,⟨(R Z827 u72 72),(R (R Z4739 u8 8) u72 72),(R (R Z7781 u44 44) u108 108),(R Z827 u72 72)⟩,⟨Z1527,Z5431,Z1527,Z1527⟩,⟨(R u121 Z2529 121),(R (R Z6967 u21 21) u85 85),(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨(R u65 Z434 65),Z3301,Z7503,(R u65 Z434 65)⟩,⟨Z1008,(R (R Z4823 u8 8) u72 72),Z1008,Z1008⟩,⟨Z1645,Z5747,Z1645,Z1645⟩,⟨Z2660,Z7060,Z2660,Z2660⟩⟩,⟨⟨Z605,Z3566,(R (R Z7602 u21 21) u85 85),Z605⟩,⟨Z1184,Z5027,Z1184,Z1184⟩,⟨(R u37 Z1972 37),(R (R Z6772 u44 44) u108 108),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2837,Z7180,Z2837,Z2837⟩⟩,⟨⟨Z720,Z3773,Z7688,Z720⟩,⟨(R u91 Z1387 91),Z5168,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2351 u38 38),Z6880,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u121 Z2939 121),Z7279,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3219,(R (R Z7427 u44 44) u108 108),(R u1 Z99 1)⟩,⟨Z905,(R (R Z4762 u8 8) u72 72),(R (R Z7800 u44 44) u108 108),Z905⟩,⟨Z1546,Z5479,Z1546,Z1546⟩,⟨Z2567,Z6986,Z2567,Z2567⟩⟩,⟨⟨Z488,Z3326,Z7534,Z488⟩,⟨Z1030,(R (R Z4847 u8 8) u72 72),Z1030,Z1030⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5815,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2686,(R (R Z7099 u21 21) u85 85),Z2686,Z2686⟩⟩,⟨⟨Z647,Z3613,(R (R Z7618 u21 21) u85 85),Z647⟩,⟨Z1212,Z5082,Z1212,Z1212⟩,⟨Z2117,(R (R (R (R Z6811 u21 21) u44 44) u85 85) u108 108),Z2117,Z2117⟩,⟨Z2867,Z7206,Z2867,Z2867⟩⟩,⟨⟨Z751,Z3820,(R (R Z7717 u44 44) u108 108),Z751⟩,⟨(R u91 Z1423 91),Z5187,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2398,Z6909,Z2398,Z2398⟩,⟨(R u121 Z2974 121),Z7311,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩⟩,⟨⟨⟨Z181,(R Z3262 u123 123),(R (R Z7454 u44 44) u108 108),Z181⟩,⟨Z926,(R (R Z4782 u8 8) u72 72),Z7816,Z926⟩,⟨(R u27 Z1572 27),Z5530,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2589,Z7006,Z2589,Z2589⟩⟩,⟨⟨Z510,Z3390,Z7562,Z510⟩,⟨Z1110,(R (R Z4879 u8 8) u72 72),Z1110,Z1110⟩,⟨(R u36 Z1822 36),Z5856,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2762,(R (R Z7130 u44 44) u108 108),Z2762,Z2762⟩⟩,⟨⟨Z679,Z3663,(R (R Z7645 u44 44) u108 108),Z679⟩,⟨Z1245,Z5100,Z1245,Z1245⟩,⟨Z2168,Z6839,Z2168,Z2168⟩,⟨Z2889,(R (R Z7231 u44 44) u108 108),Z2889,Z2889⟩⟩,⟨⟨Z771,Z3860,Z7746,Z771⟩,⟨Z1483,Z5308,Z1483,Z1483⟩,⟨Z2437,Z6928,Z2437,Z2437⟩,⟨Z3089,Z7339,Z3089,Z3089⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3172,Z7374,(R u65 Z22 65)⟩,⟨Z806,Z3891,(R (R Z7769 u44 44) u108 108),Z806⟩,⟨Z1513,Z5403,Z1513,Z1513⟩,⟨Z2481,Z6950,Z2481,Z2481⟩⟩,⟨⟨(R Z324 u8 8),Z3282,(R (R Z7489 u21 21) u85 85),(R Z324 u8 8)⟩,⟨(R u91 Z977 91),(R (R Z4806 u8 8) u72 72),Z7839,(R u91 Z977 91)⟩,⟨Z1626,Z5677,Z1626,Z1626⟩,⟨Z2648,Z7026,Z2648,Z2648⟩⟩,⟨⟨Z577,Z3509,(R (R (R (R Z7590 u21 21) u44 44) u85 85) u108 108),Z577⟩,⟨Z1148,(R (R Z4902 u8 8) u72 72),Z1148,Z1148⟩,⟨(R u102 (R u101 Z1938 101) 102),(R (R Z6741 u44 44) u108 108),(R u102 (R u101 Z1938 101) 102),(R u102 (R u101 Z1938 101) 102)⟩,⟨(R Z2801 u117 117),(R (R Z7157 u44 44) u108 108),(R Z2801 u117 117),(R Z2801 u117 117)⟩⟩,⟨⟨Z704,Z3746,(R (R Z7670 u44 44) u108 108),Z704⟩,⟨Z1353,Z5135,Z1353,Z1353⟩,⟨(R u37 Z2294 37),Z6862,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨Z2909,(R (R Z7265 u44 44) u108 108),Z2909,Z2909⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3198,(R (R Z7398 u21 21) u85 85),(R u65 Z63 65)⟩,⟨(R u1 Z840 1),(R (R Z4747 u8 8) u72 72),Z7785,(R u1 Z840 1)⟩,⟨Z1533,Z5443,Z1533,Z1533⟩,⟨Z2548,Z6972,Z2548,Z2548⟩⟩,⟨⟨(R u65 Z447 65),Z3306,Z7509,(R u65 Z447 65)⟩,⟨Z1014,(R (R Z4827 u8 8) u72 72),Z1014,Z1014⟩,⟨Z1649,Z5751,Z1649,Z1649⟩,⟨(R u36 Z2664 36),Z7074,(R u36 Z2664 36),(R u36 Z2664 36)⟩⟩,⟨⟨(R Z614 u108 108),Z3572,(R (R Z7606 u21 21) u85 85),(R Z614 u108 108)⟩,⟨(R Z1196 u85 85),Z5065,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u36 Z2016 36),Z6787,(R u36 Z2016 36),(R u36 Z2016 36)⟩,⟨(R (R Z2853 u103 103) u117 117),Z7188,(R (R Z2853 u103 103) u117 117),(R (R Z2853 u103 103) u117 117)⟩⟩,⟨⟨Z724,Z3784,Z7694,Z724⟩,⟨(R u27 Z1395 27),Z5174,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2367,Z6890,Z2367,Z2367⟩,⟨Z2946,Z7289,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3237 u59 59),Z7431,(R u65 Z116 65)⟩,⟨Z910,(R (R Z4766 u8 8) u72 72),Z7804,Z910⟩,⟨Z1550,Z5490,Z1550,Z1550⟩,⟨Z2574,Z6993,Z2574,Z2574⟩⟩,⟨⟨Z495,Z3352,(R (R Z7539 u44 44) u108 108),Z495⟩,⟨Z1034,(R (R Z4853 u8 8) u72 72),Z1034,Z1034⟩,⟨(R Z1737 u38 38),Z5841,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2695,(R (R Z7104 u21 21) u85 85),Z2695,Z2695⟩⟩,⟨⟨(R (R Z666 u69 69) u109 109),Z3619,(R (R Z7622 u21 21) u85 85),(R (R Z666 u69 69) u109 109)⟩,⟨(R Z1224 u8 8),Z5086,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R Z2138 u44 44),(R (R Z6816 u21 21) u85 85),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨Z2871,(R (R Z7215 u21 21) u85 85),Z2871,Z2871⟩⟩,⟨⟨Z755,Z3825,Z7721,Z755⟩,⟨(R u91 Z1427 91),Z5191,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2406,Z6916,Z2406,Z2406⟩,⟨(R u121 Z2978 121),Z7317,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩⟩,⟨⟨⟨(R Z191 u100 100),Z3266,Z7465,(R Z191 u100 100)⟩,⟨Z930,(R (R Z4787 u8 8) u72 72),(R (R Z7820 u44 44) u108 108),Z930⟩,⟨(R u91 Z1586 91),Z5582,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2593,Z7010,Z2593,Z2593⟩⟩,⟨⟨(R u27 Z524 27),Z3434,(R (R Z7569 u21 21) u85 85),(R u27 Z524 27)⟩,⟨Z1114,(R (R Z4885 u8 8) u72 72),Z1114,Z1114⟩,⟨(R u36 Z1830 36),Z5863,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2771,Z7139,Z2771,Z2771⟩⟩,⟨⟨Z683,Z3689,Z7652,Z683⟩,⟨(R Z1251 u72 72),Z5106,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R (R Z2194 u44 44) u59 59),Z6843,(R (R Z2194 u44 44) u59 59),(R (R Z2194 u44 44) u59 59)⟩,⟨Z2893,(R (R Z7241 u44 44) u108 108),Z2893,Z2893⟩⟩,⟨⟨Z775,Z3866,(R (R Z7750 u44 44) u108 108),Z775⟩,⟨(R Z1496 u89 89),Z5321,(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨Z2444,(R (R Z6933 u21 21) u85 85),Z2444,Z2444⟩,⟨(R Z3100 u123 123),Z7349,(R Z3100 u123 123),(R Z3100 u123 123)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u57 Z3106 57),Z7356,(R u1 Z6 1)⟩,⟨Z784,Z3876,Z7755,Z784⟩,⟨Z1502,Z5361,Z1502,Z1502⟩,⟨Z2455,Z6938,Z2455,Z2455⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3271,(R (R Z7470 u44 44) u108 108),(R u37 (R u1 Z212 1) 37)⟩,⟨Z935,(R (R Z4794 u8 8) u72 72),(R (R Z7825 u44 44) u108 108),Z935⟩,⟨(R u91 Z1597 91),Z5596,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2623,Z7015,Z2623,Z2623⟩⟩,⟨⟨(R u91 Z548 91),Z3446,(R (R Z7574 u21 21) u85 85),(R u91 Z548 91)⟩,⟨Z1135,(R (R Z4890 u8 8) u72 72),Z1135,Z1135⟩,⟨(R u37 Z1879 37),Z5870,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2779 u38 38),Z7146,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z688,Z3706,Z7657,Z688⟩,⟨Z1324,Z5113,Z1324,Z1324⟩,⟨(R (R Z2217 u108 108) u123 123),Z6850,(R (R Z2217 u108 108) u123 123),(R (R Z2217 u108 108) u123 123)⟩,⟨Z2898,(R (R Z7250 u44 44) u108 108),Z2898,Z2898⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3179,(R (R Z7379 u44 44) u108 108),(R u1 Z36 1)⟩,⟨Z815,Z4175,Z7774,Z815⟩,⟨Z1518,Z5410,Z1518,Z1518⟩,⟨(R Z2486 u108 108),Z6956,(R Z2486 u108 108),(R Z2486 u108 108)⟩⟩,⟨⟨(R (R (R Z350 u69 69) u72 72) u103 103),Z3291,(R (R Z7495 u21 21) u85 85),(R (R (R Z350 u69 69) u72 72) u103 103)⟩,⟨Z989,(R (R Z4811 u8 8) u72 72),Z7851,Z989⟩,⟨Z1635,Z5703,Z1635,Z1635⟩,⟨(R u36 Z2653 36),Z7039,(R u36 Z2653 36),(R u36 Z2653 36)⟩⟩,⟨⟨(R Z590 u44 44),Z3540,(R (R Z7595 u21 21) u85 85),(R Z590 u44 44)⟩,⟨Z1167,Z4928,Z1167,Z1167⟩,⟨(R u37 Z1959 37),Z6764,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2813,Z7165,Z2813,Z2813⟩⟩,⟨⟨Z710,Z3756,Z7675,Z710⟩,⟨(R u27 Z1363 27),Z5158,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2336,(R (R Z6867 u44 44) u108 108),Z2336,Z2336⟩,⟨(R u57 Z2917 57),Z7271,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3205,(R (R Z7413 u21 21) u85 85),(R u65 Z69 65)⟩,⟨(R (R Z878 u85 85) u89 89),(R (R Z4754 u8 8) u72 72),Z7792,(R (R Z878 u85 85) u89 89)⟩,⟨Z1538,Z5460,Z1538,Z1538⟩,⟨Z2558,Z6977,Z2558,Z2558⟩⟩,⟨⟨Z475,Z3312,(R (R Z7524 u44 44) u108 108),Z475⟩,⟨Z1021,(R (R Z4838 u8 8) u72 72),Z1021,Z1021⟩,⟨Z1654,Z5805,Z1654,Z1654⟩,⟨Z2674,(R (R Z7088 u44 44) u108 108),Z2674,Z2674⟩⟩,⟨⟨Z621,Z3579,(R (R Z7611 u21 21) u85 85),Z621⟩,⟨Z1201,Z5072,Z1201,Z1201⟩,⟨(R u57 Z2067 57),Z6801,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2859,(R (R Z7195 u44 44) u108 108),Z2859,Z2859⟩⟩,⟨⟨Z732,Z3810,Z7703,Z732⟩,⟨(R u27 Z1400 27),Z5179,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2378 u109 109),Z6895,(R Z2378 u109 109),(R Z2378 u109 109)⟩,⟨(R u57 Z2951 57),Z7299,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3247,Z7439,(R u65 Z127 65)⟩,⟨Z918,(R (R Z4772 u8 8) u72 72),Z7809,Z918⟩,⟨(R u27 Z1558 27),Z5495,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2581,Z6999,Z2581,Z2581⟩⟩,⟨⟨Z500,Z3376,(R (R Z7547 u44 44) u108 108),Z500⟩,⟨Z1040,(R (R Z4869 u8 8) u72 72),Z1040,Z1040⟩,⟨Z1811,Z5849,Z1811,Z1811⟩,⟨(R u37 Z2703 37),Z7114,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z672,Z3637,(R (R Z7628 u21 21) u85 85),Z672⟩,⟨Z1231,Z5091,Z1231,Z1231⟩,⟨Z2150,Z6825,Z2150,Z2150⟩,⟨Z2877,(R (R Z7221 u21 21) u85 85),Z2877,Z2877⟩⟩,⟨⟨Z761,Z3835,Z7736,Z761⟩,⟨Z1447,Z5215,Z1447,Z1447⟩,⟨Z2427,Z6921,Z2427,Z2427⟩,⟨Z2998,(R (R Z7324 u21 21) u85 85),Z2998,Z2998⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u57 Z3118 57),(R (R Z7363 u44 44) u108 108),(R u1 Z10 1)⟩,⟨Z796,Z3881,Z7759,Z796⟩,⟨Z1506,Z5385,Z1506,Z1506⟩,⟨Z2464,Z6943,Z2464,Z2464⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3275,Z7474,(R (R Z271 u8 8) u38 38)⟩,⟨(R u27 Z945 27),(R (R Z4798 u8 8) u72 72),(R (R Z7829 u44 44) u108 108),(R u27 Z945 27)⟩,⟨Z1614,Z5636,Z1614,Z1614⟩,⟨Z2632,(R (R Z7019 u44 44) u108 108),Z2632,Z2632⟩⟩,⟨⟨(R u91 Z557 91),Z3472,(R (R Z7579 u21 21) u85 85),(R u91 Z557 91)⟩,⟨Z1139,(R (R Z4894 u8 8) u72 72),Z1139,Z1139⟩,⟨(R (R u37 Z1888 37) u38 38),Z6721,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u102 Z2793 102),Z7150,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨Z694,Z3716,Z7662,Z694⟩,⟨Z1344,Z5125,Z1344,Z1344⟩,⟨(R u37 Z2278 37),Z6854,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z2902,(R (R Z7258 u44 44) u108 108),Z2902,Z2902⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3187,Z7383,(R u1 Z40 1)⟩,⟨(R Z824 u72 72),(R (R Z4733 u8 8) u72 72),(R (R Z7778 u44 44) u108 108),(R Z824 u72 72)⟩,⟨Z1524,Z5415,Z1524,Z1524⟩,⟨Z2511,(R (R Z6963 u21 21) u85 85),Z2511,Z2511⟩⟩,⟨⟨(R u1 Z411 1),Z3297,(R (R Z7499 u21 21) u85 85),(R u1 Z411 1)⟩,⟨Z1002,(R (R Z4819 u8 8) u72 72),Z1002,Z1002⟩,⟨Z1642,Z5735,Z1642,Z1642⟩,⟨(R u36 Z2657 36),Z7047,(R u36 Z2657 36),(R u36 Z2657 36)⟩⟩,⟨⟨Z596,Z3551,(R (R Z7599 u21 21) u85 85),Z596⟩,⟨Z1181,Z5003,Z1181,Z1181⟩,⟨(R u37 Z1969 37),Z6769,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2827,(R (R Z7175 u21 21) u85 85),Z2827,Z2827⟩⟩,⟨⟨Z716,Z3762,Z7682,Z716⟩,⟨(R u91 Z1379 91),Z5163,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2345,Z6872,Z2345,Z2345⟩,⟨(R u121 Z2931 121),(R (R Z7275 u44 44) u108 108),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩⟩,⟨⟨⟨Z88,Z3209,(R (R Z7419 u21 21) u85 85),Z88⟩,⟨Z894,(R (R Z4759 u8 8) u72 72),(R (R Z7797 u44 44) u108 108),Z894⟩,⟨Z1543,Z5473,Z1543,Z1543⟩,⟨Z2563,Z6982,Z2563,Z2563⟩⟩,⟨⟨Z484,Z3316,Z7531,Z484⟩,⟨Z1027,(R (R Z4844 u8 8) u72 72),Z1027,Z1027⟩,⟨Z1658,Z5812,Z1658,Z1658⟩,⟨Z2680,(R (R Z7095 u21 21) u85 85),Z2680,Z2680⟩⟩,⟨⟨Z642,Z3596,(R (R (R (R Z7615 u21 21) u44 44) u85 85) u108 108),Z642⟩,⟨Z1206,Z5077,Z1206,Z1206⟩,⟨(R u121 Z2100 121),(R (R Z6807 u21 21) u85 85),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2863,Z7201,Z2863,Z2863⟩⟩,⟨⟨Z738,Z3816,(R (R Z7714 u44 44) u108 108),Z738⟩,⟨(R u27 Z1404 27),Z5183,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2389,Z6906,Z2389,Z2389⟩,⟨(R u57 Z2955 57),Z7304,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),(R Z3258 u123 123),Z7447,(R u36 Z161 36)⟩,⟨Z923,(R (R Z4778 u8 8) u72 72),Z7813,Z923⟩,⟨(R u27 Z1565 27),Z5506,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2586,Z7003,Z2586,Z2586⟩⟩,⟨⟨Z507,Z3384,(R (R Z7551 u44 44) u108 108),Z507⟩,⟨Z1107,(R (R Z4875 u8 8) u72 72),Z1107,Z1107⟩,⟨(R (R Z1817 u97 97) u103 103),Z5853,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨Z2753,Z7122,Z2753,Z2753⟩⟩,⟨⟨Z676,Z3653,Z7640,Z676⟩,⟨Z1238,Z5097,Z1238,Z1238⟩,⟨(R Z2165 u108 108),Z6833,(R Z2165 u108 108),(R Z2165 u108 108)⟩,⟨Z2886,(R (R Z7226 u21 21) u85 85),Z2886,Z2886⟩⟩,⟨⟨Z766,Z3854,(R (R Z7741 u44 44) u108 108),Z766⟩,⟨(R (R Z1473 u21 21) u25 25),Z5282,(R (R Z1473 u21 21) u25 25),(R (R Z1473 u21 21) u25 25)⟩,⟨(R Z2433 u103 103),(R (R Z6925 u44 44) u108 108),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨(R (R Z3075 u44 44) u59 59),(R (R Z7336 u44 44) u108 108),(R (R Z3075 u44 44) u59 59),(R (R Z3075 u44 44) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z3155 u109 109) u117 117),(R (R Z7370 u44 44) u108 108),(R u1 Z18 1)⟩,⟨(R Z802 u8 8),Z3885,Z7765,(R Z802 u8 8)⟩,⟨Z1510,Z5399,Z1510,Z1510⟩,⟨Z2471,Z6947,Z2471,Z2471⟩⟩,⟨⟨(R Z321 u8 8),Z3279,Z7479,(R Z321 u8 8)⟩,⟨(R u91 Z970 91),(R (R Z4802 u8 8) u72 72),Z7833,(R u91 Z970 91)⟩,⟨Z1621,Z5674,Z1621,Z1621⟩,⟨(R Z2645 u123 123),Z7023,(R Z2645 u123 123),(R Z2645 u123 123)⟩⟩,⟨⟨Z566,Z3491,(R (R Z7585 u21 21) u85 85),Z566⟩,⟨(R Z1145 u85 85),(R (R Z4899 u8 8) u72 72),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u102 (R u101 Z1935 101) 102),Z6726,(R u102 (R u101 Z1935 101) 102),(R u102 (R u101 Z1935 101) 102)⟩,⟨Z2797,(R (R Z7154 u44 44) u108 108),Z2797,Z2797⟩⟩,⟨⟨Z701,Z3739,(R (R Z7667 u44 44) u108 108),Z701⟩,⟨Z1350,Z5132,Z1350,Z1350⟩,⟨(R u37 Z2287 37),Z6859,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨Z2906,Z7262,Z2906,Z2906⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3195,Z7387,(R u1 Z44 1)⟩,⟨(R Z828 u72 72),(R (R Z4740 u8 8) u72 72),Z7782,(R Z828 u72 72)⟩,⟨Z1529,Z5432,Z1529,Z1529⟩,⟨(R (R Z2537 u97 97) u117 117),(R (R Z6968 u21 21) u85 85),(R (R Z2537 u97 97) u117 117),(R (R Z2537 u97 97) u117 117)⟩⟩,⟨⟨(R u65 Z437 65),Z3302,Z7504,(R u65 Z437 65)⟩,⟨Z1011,(R (R Z4824 u8 8) u72 72),Z1011,Z1011⟩,⟨Z1646,Z5748,Z1646,Z1646⟩,⟨(R u36 Z2661 36),(R (R Z7061 u44 44) u108 108),(R u36 Z2661 36),(R u36 Z2661 36)⟩⟩,⟨⟨Z608,Z3568,(R (R Z7603 u21 21) u85 85),Z608⟩,⟨Z1193,Z5058,Z1193,Z1193⟩,⟨(R u37 Z1973 37),Z6773,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2839,(R (R Z7181 u44 44) u108 108),Z2839,Z2839⟩⟩,⟨⟨Z721,Z3775,(R (R Z7690 u44 44) u108 108),Z721⟩,⟨(R u91 Z1388 91),Z5170,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2353 u38 38),Z6883,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u121 Z2940 121),Z7280,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z3233 u59 59),Z7428,(R u1 Z100 1)⟩,⟨Z906,(R (R Z4763 u8 8) u72 72),(R (R Z7801 u44 44) u108 108),Z906⟩,⟨Z1547,Z5480,Z1547,Z1547⟩,⟨Z2568,Z6988,Z2568,Z2568⟩⟩,⟨⟨Z489,Z3337,Z7536,Z489⟩,⟨Z1031,(R (R Z4848 u8 8) u72 72),Z1031,Z1031⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5816,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2688,(R (R (R (R Z7100 u21 21) u44 44) u85 85) u108 108),Z2688,Z2688⟩⟩,⟨⟨Z650,Z3614,(R (R Z7619 u21 21) u85 85),Z650⟩,⟨Z1214,Z5083,Z1214,Z1214⟩,⟨Z2126,(R (R Z6812 u21 21) u85 85),Z2126,Z2126⟩,⟨Z2868,Z7207,Z2868,Z2868⟩⟩,⟨⟨Z752,Z3822,Z7718,Z752⟩,⟨(R u91 Z1424 91),Z5188,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2401,(R (R Z6910 u44 44) u108 108),Z2401,Z2401⟩,⟨(R u121 Z2975 121),Z7312,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),(R Z3263 u123 123),(R (R Z7461 u44 44) u108 108),(R Z188 u72 72)⟩,⟨Z927,(R (R Z4783 u8 8) u72 72),Z7817,Z927⟩,⟨(R u91 Z1580 91),Z5538,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2590,Z7007,Z2590,Z2590⟩⟩,⟨⟨Z511,Z3415,Z7563,Z511⟩,⟨Z1111,(R (R Z4882 u8 8) u72 72),Z1111,Z1111⟩,⟨(R u36 Z1824 36),Z5857,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2764,Z7135,Z2764,Z2764⟩⟩,⟨⟨Z680,Z3666,Z7646,Z680⟩,⟨(R Z1248 u72 72),Z5101,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R Z2169 u108 108),Z6840,(R Z2169 u108 108),(R Z2169 u108 108)⟩,⟨Z2890,Z7232,Z2890,Z2890⟩⟩,⟨⟨Z772,Z3861,Z7747,Z772⟩,⟨Z1489,Z5312,Z1489,Z1489⟩,⟨Z2438,Z6929,Z2438,Z2438⟩,⟨Z3093,Z7343,Z3093,Z3093⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3173,Z7375,(R u65 Z25 65)⟩,⟨Z807,(R (R Z3979 u8 8) u72 72),Z7770,Z807⟩,⟨Z1514,Z5404,Z1514,Z1514⟩,⟨(R Z2482 u108 108),Z6951,(R Z2482 u108 108),(R Z2482 u108 108)⟩⟩,⟨⟨Z326,Z3283,(R (R Z7490 u21 21) u85 85),Z326⟩,⟨(R u91 Z979 91),(R (R Z4807 u8 8) u72 72),Z7840,(R u91 Z979 91)⟩,⟨Z1628,Z5678,Z1628,Z1628⟩,⟨Z2649,Z7031,Z2649,Z2649⟩⟩,⟨⟨Z579,Z3510,(R (R Z7591 u21 21) u85 85),Z579⟩,⟨Z1155,(R (R Z4903 u8 8) u72 72),Z1155,Z1155⟩,⟨(R u102 (R u101 Z1939 101) 102),(R (R Z6751 u21 21) u85 85),(R u102 (R u101 Z1939 101) 102),(R u102 (R u101 Z1939 101) 102)⟩,⟨Z2806,Z7158,Z2806,Z2806⟩⟩,⟨⟨Z705,Z3749,(R (R Z7671 u44 44) u108 108),Z705⟩,⟨(R Z1354 u89 89),Z5136,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨(R u37 Z2296 37),(R (R Z6863 u44 44) u108 108),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨Z2910,Z7266,Z2910,Z2910⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3199,Z7400,(R u65 Z64 65)⟩,⟨(R (R Z852 u21 21) u25 25),(R (R Z4749 u8 8) u72 72),Z7786,(R (R Z852 u21 21) u25 25)⟩,⟨Z1534,Z5445,Z1534,Z1534⟩,⟨Z2551,Z6973,Z2551,Z2551⟩⟩,⟨⟨(R u65 Z450 65),Z3308,Z7512,(R u65 Z450 65)⟩,⟨Z1015,(R (R Z4829 u8 8) u72 72),Z1015,Z1015⟩,⟨Z1650,Z5752,Z1650,Z1650⟩,⟨Z2665,(R (R Z7075 u44 44) u108 108),Z2665,Z2665⟩⟩,⟨⟨(R Z615 u108 108),Z3574,(R (R Z7607 u21 21) u85 85),(R Z615 u108 108)⟩,⟨(R Z1197 u85 85),Z5066,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u36 Z2028 36),Z6796,(R u36 Z2028 36),(R u36 Z2028 36)⟩,⟨(R (R Z2855 u103 103) u117 117),(R (R Z7189 u21 21) u85 85),(R (R Z2855 u103 103) u117 117),(R (R Z2855 u103 103) u117 117)⟩⟩,⟨⟨Z726,Z3786,Z7695,Z726⟩,⟨(R u27 Z1396 27),Z5175,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u102 Z2370 102),Z6891,(R u102 Z2370 102),(R u102 Z2370 102)⟩,⟨(R u57 Z2947 57),Z7293,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3239,Z7432,(R u65 Z117 65)⟩,⟨Z911,(R (R Z4767 u8 8) u72 72),Z7805,Z911⟩,⟨Z1551,Z5491,Z1551,Z1551⟩,⟨Z2577,(R (R Z6994 u44 44) u108 108),Z2577,Z2577⟩⟩,⟨⟨Z496,Z3353,Z7540,Z496⟩,⟨Z1035,(R (R Z4855 u8 8) u72 72),Z1035,Z1035⟩,⟨(R u102 Z1755 102),Z5842,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R Z2696 u100 100),(R (R Z7106 u21 21) u85 85),(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R (R Z668 u69 69) u109 109),Z3620,(R (R Z7623 u21 21) u85 85),(R (R Z668 u69 69) u109 109)⟩,⟨(R Z1225 u8 8),Z5087,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R Z2139 u44 44),(R (R Z6817 u21 21) u85 85),(R Z2139 u44 44),(R Z2139 u44 44)⟩,⟨Z2872,(R (R Z7217 u21 21) u85 85),Z2872,Z2872⟩⟩,⟨⟨Z757,Z3828,Z7728,Z757⟩,⟨(R u91 Z1428 91),Z5192,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2407,Z6917,Z2407,Z2407⟩,⟨(R u121 Z2979 121),(R (R Z7320 u21 21) u85 85),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u100 100),Z3267,Z7466,(R (R Z192 u72 72) u100 100)⟩,⟨Z931,(R (R Z4788 u8 8) u72 72),(R (R Z7821 u44 44) u108 108),Z931⟩,⟨(R u91 Z1590 91),Z5584,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2594,Z7011,Z2594,Z2594⟩⟩,⟨⟨(R u27 Z531 27),Z3437,(R (R Z7570 u21 21) u85 85),(R u27 Z531 27)⟩,⟨Z1115,(R (R Z4886 u8 8) u72 72),Z1115,Z1115⟩,⟨(R u36 Z1831 36),Z5864,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R Z2774 u38 38),Z7140,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z684,Z3690,(R (R Z7653 u44 44) u108 108),Z684⟩,⟨(R Z1252 u72 72),Z5108,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R (R Z2195 u44 44) u59 59),Z6844,(R (R Z2195 u44 44) u59 59),(R (R Z2195 u44 44) u59 59)⟩,⟨Z2894,Z7242,Z2894,Z2894⟩⟩,⟨⟨Z776,Z3868,(R (R Z7751 u44 44) u108 108),Z776⟩,⟨(R (R Z1498 u85 85) u89 89),Z5322,(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,⟨Z2445,Z6934,Z2445,Z2445⟩,⟨(R (R Z3101 u108 108) u123 123),Z7351,(R (R Z3101 u108 108) u123 123),(R (R Z3101 u108 108) u123 123)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u57 Z3111 57),Z7358,(R u1 Z7 1)⟩,⟨Z787,Z3877,Z7756,Z787⟩,⟨Z1503,Z5366,Z1503,Z1503⟩,⟨(R Z2458 u44 44),(R (R Z6939 u44 44) u108 108),(R Z2458 u44 44),(R Z2458 u44 44)⟩⟩,⟨⟨Z247,Z3272,(R (R Z7471 u44 44) u108 108),Z247⟩,⟨Z936,(R (R Z4795 u8 8) u72 72),(R (R Z7826 u44 44) u108 108),Z936⟩,⟨(R u91 Z1598 91),Z5601,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2626,(R (R Z7016 u44 44) u108 108),Z2626,Z2626⟩⟩,⟨⟨(R u91 Z550 91),Z3456,(R (R Z7575 u21 21) u85 85),(R u91 Z550 91)⟩,⟨Z1136,(R (R Z4891 u8 8) u72 72),Z1136,Z1136⟩,⟨(R u37 Z1880 37),Z5871,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2790,Z7147,Z2790,Z2790⟩⟩,⟨⟨Z689,Z3708,Z7658,Z689⟩,⟨(R Z1329 u25 25),Z5115,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R (R Z2219 u108 108) u123 123),Z6851,(R (R Z2219 u108 108) u123 123),(R (R Z2219 u108 108) u123 123)⟩,⟨Z2899,Z7251,Z2899,Z2899⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3180,(R (R Z7380 u44 44) u108 108),(R u1 Z37 1)⟩,⟨Z816,Z4607,Z7775,Z816⟩,⟨Z1519,Z5411,Z1519,Z1519⟩,⟨(R Z2487 u108 108),(R (R Z6959 u21 21) u85 85),(R Z2487 u108 108),(R Z2487 u108 108)⟩⟩,⟨⟨(R (R Z352 u69 69) u103 103),Z3293,(R (R Z7496 u21 21) u85 85),(R (R Z352 u69 69) u103 103)⟩,⟨Z990,(R (R Z4812 u8 8) u72 72),Z990,Z990⟩,⟨Z1636,Z5705,Z1636,Z1636⟩,⟨Z2654,Z7042,Z2654,Z2654⟩⟩,⟨⟨(R Z591 u44 44),Z3545,(R (R Z7596 u21 21) u85 85),(R Z591 u44 44)⟩,⟨(R Z1170 u21 21),Z4945,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u37 Z1960 37),Z6765,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2815,Z7168,Z2815,Z2815⟩⟩,⟨⟨Z711,Z3757,Z7676,Z711⟩,⟨(R u27 Z1364 27),Z5159,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2339,(R (R Z6868 u44 44) u108 108),Z2339,Z2339⟩,⟨(R u57 Z2923 57),(R (R Z7272 u44 44) u108 108),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3206,(R (R (R (R Z7416 u21 21) u44 44) u85 85) u108 108),(R u65 Z70 65)⟩,⟨Z883,(R (R Z4755 u8 8) u72 72),Z7793,Z883⟩,⟨Z1539,Z5461,Z1539,Z1539⟩,⟨Z2559,Z6978,Z2559,Z2559⟩⟩,⟨⟨Z480,Z3313,Z7525,Z480⟩,⟨Z1022,(R (R Z4840 u8 8) u72 72),Z1022,Z1022⟩,⟨Z1655,Z5807,Z1655,Z1655⟩,⟨Z2675,Z7089,Z2675,Z2675⟩⟩,⟨⟨Z624,Z3589,(R (R (R (R Z7612 u21 21) u44 44) u85 85) u108 108),Z624⟩,⟨Z1202,Z5073,Z1202,Z1202⟩,⟨(R u57 Z2070 57),Z6802,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z2860,Z7196,Z2860,Z2860⟩⟩,⟨⟨Z733,Z3811,(R (R Z7705 u44 44) u108 108),Z733⟩,⟨(R u27 Z1401 27),Z5180,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2382,Z6901,Z2382,Z2382⟩,⟨(R u57 Z2952 57),(R (R Z7300 u44 44) u108 108),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3251,Z7440,(R u65 Z129 65)⟩,⟨Z920,(R (R Z4775 u8 8) u72 72),Z7810,Z920⟩,⟨(R u27 Z1559 27),Z5496,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2582,Z7000,Z2582,Z2582⟩⟩,⟨⟨Z501,Z3378,(R (R Z7548 u44 44) u108 108),Z501⟩,⟨Z1041,(R (R Z4870 u8 8) u72 72),Z1041,Z1041⟩,⟨(R (R (R Z1812 u97 97) u100 100) u103 103),Z5850,(R (R (R Z1812 u97 97) u100 100) u103 103),(R (R (R Z1812 u97 97) u100 100) u103 103)⟩,⟨(R u37 Z2706 37),Z7118,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨Z673,Z3639,(R (R Z7629 u21 21) u85 85),Z673⟩,⟨Z1232,Z5093,Z1232,Z1232⟩,⟨Z2152,Z6829,Z2152,Z2152⟩,⟨Z2878,(R (R Z7222 u21 21) u85 85),Z2878,Z2878⟩⟩,⟨⟨Z763,Z3839,Z7737,Z763⟩,⟨(R (R Z1469 u21 21) u25 25),Z5221,(R (R Z1469 u21 21) u25 25),(R (R Z1469 u21 21) u25 25)⟩,⟨(R (R Z2429 u103 103) u109 109),Z6922,(R (R Z2429 u103 103) u109 109),(R (R Z2429 u103 103) u109 109)⟩,⟨Z3052,(R (R (R (R Z7325 u21 21) u44 44) u85 85) u108 108),Z3052,Z3052⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u121 Z3132 121),Z7367,(R u1 Z11 1)⟩,⟨(R Z798 u8 8),Z3882,Z7761,(R Z798 u8 8)⟩,⟨Z1507,Z5386,Z1507,Z1507⟩,⟨Z2465,Z6944,Z2465,Z2465⟩⟩,⟨⟨(R Z272 u38 38),Z3276,Z7475,(R Z272 u38 38)⟩,⟨(R u27 Z947 27),(R (R Z4799 u8 8) u72 72),(R (R Z7830 u44 44) u108 108),(R u27 Z947 27)⟩,⟨Z1617,Z5648,Z1617,Z1617⟩,⟨Z2639,(R (R Z7020 u44 44) u108 108),Z2639,Z2639⟩⟩,⟨⟨(R u91 Z558 91),Z3475,(R (R (R (R Z7581 u21 21) u44 44) u85 85) u108 108),(R u91 Z558 91)⟩,⟨Z1140,(R (R Z4895 u8 8) u72 72),Z1140,Z1140⟩,⟨(R u102 (R u101 Z1932 101) 102),Z6723,(R u102 (R u101 Z1932 101) 102),(R u102 (R u101 Z1932 101) 102)⟩,⟨Z2794,Z7151,Z2794,Z2794⟩⟩,⟨⟨Z698,Z3719,Z7663,Z698⟩,⟨Z1345,Z5127,Z1345,Z1345⟩,⟨(R u37 Z2281 37),(R (R Z6856 u44 44) u108 108),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z2903,Z7259,Z2903,Z2903⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3188,Z7384,(R u1 Z41 1)⟩,⟨(R Z825 u72 72),(R (R Z4736 u8 8) u72 72),(R (R Z7779 u44 44) u108 108),(R Z825 u72 72)⟩,⟨Z1525,Z5416,Z1525,Z1525⟩,⟨(R u121 Z2516 121),(R (R (R (R Z6964 u21 21) u44 44) u85 85) u108 108),(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨(R u1 Z415 1),Z3299,(R (R Z7500 u21 21) u85 85),(R u1 Z415 1)⟩,⟨Z1005,(R (R Z4820 u8 8) u72 72),Z1005,Z1005⟩,⟨Z1643,Z5736,Z1643,Z1643⟩,⟨Z2658,Z7058,Z2658,Z2658⟩⟩,⟨⟨Z602,Z3563,(R (R Z7600 u21 21) u85 85),Z602⟩,⟨Z1182,Z5022,Z1182,Z1182⟩,⟨(R u37 Z1970 37),Z6770,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2829,Z7177,Z2829,Z2829⟩⟩,⟨⟨Z718,Z3763,Z7683,Z718⟩,⟨(R u91 Z1380 91),Z5164,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2348,Z6874,Z2348,Z2348⟩,⟨(R u121 Z2932 121),(R (R Z7276 u44 44) u108 108),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3210,(R (R Z7420 u21 21) u85 85),(R u1 Z89 1)⟩,⟨Z896,(R (R Z4760 u8 8) u72 72),(R (R Z7798 u44 44) u108 108),Z896⟩,⟨Z1544,Z5474,Z1544,Z1544⟩,⟨Z2564,Z6983,Z2564,Z2564⟩⟩,⟨⟨Z485,Z3317,(R (R Z7532 u44 44) u108 108),Z485⟩,⟨Z1028,(R (R Z4845 u8 8) u72 72),Z1028,Z1028⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5813,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2682,(R (R Z7097 u21 21) u85 85),Z2682,Z2682⟩⟩,⟨⟨Z643,Z3602,(R (R (R (R Z7616 u21 21) u44 44) u85 85) u108 108),Z643⟩,⟨Z1208,Z5079,Z1208,Z1208⟩,⟨(R u121 Z2106 121),(R (R Z6808 u21 21) u85 85),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2865,(R (R Z7202 u21 21) u85 85),Z2865,Z2865⟩⟩,⟨⟨Z739,Z3817,(R (R Z7715 u44 44) u108 108),Z739⟩,⟨(R u91 Z1421 91),Z5184,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2392,Z6907,Z2392,Z2392⟩,⟨(R u57 Z2956 57),(R (R Z7307 u21 21) u85 85),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z3259 u123 123),Z7449,(R Z162 u8 8)⟩,⟨Z924,(R (R Z4780 u8 8) u72 72),Z7814,Z924⟩,⟨(R u27 Z1566 27),Z5507,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2587,Z7004,Z2587,Z2587⟩⟩,⟨⟨Z508,Z3386,Z7554,Z508⟩,⟨Z1108,(R (R Z4876 u8 8) u72 72),Z1108,Z1108⟩,⟨(R u36 Z1819 36),Z5854,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2755,Z7124,Z2755,Z2755⟩⟩,⟨⟨Z677,Z3656,Z7643,Z677⟩,⟨Z1240,Z5098,Z1240,Z1240⟩,⟨(R Z2166 u108 108),Z6834,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨Z2887,Z7229,Z2887,Z2887⟩⟩,⟨⟨Z768,Z3858,Z7744,Z768⟩,⟨Z1476,Z5283,Z1476,Z1476⟩,⟨(R (R Z2434 u103 103) u109 109),Z6926,(R (R Z2434 u103 103) u109 109),(R (R Z2434 u103 103) u109 109)⟩,⟨(R (R Z3076 u44 44) u59 59),Z7337,(R (R Z3076 u44 44) u59 59),(R (R Z3076 u44 44) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3158,Z7371,(R u65 Z19 65)⟩,⟨(R Z803 u8 8),Z3886,Z7767,(R Z803 u8 8)⟩,⟨Z1511,Z5400,Z1511,Z1511⟩,⟨Z2476,Z6948,Z2476,Z2476⟩⟩,⟨⟨(R Z322 u8 8),Z3280,Z7482,(R Z322 u8 8)⟩,⟨(R u91 Z971 91),(R (R Z4804 u8 8) u72 72),Z7836,(R u91 Z971 91)⟩,⟨Z1622,Z5675,Z1622,Z1622⟩,⟨(R Z2646 u123 123),Z7024,(R Z2646 u123 123),(R Z2646 u123 123)⟩⟩,⟨⟨Z570,Z3495,(R (R Z7588 u21 21) u85 85),Z570⟩,⟨(R Z1146 u85 85),(R (R Z4900 u8 8) u72 72),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u102 (R u101 Z1936 101) 102),Z6727,(R u102 (R u101 Z1936 101) 102),(R u102 (R u101 Z1936 101) 102)⟩,⟨(R u102 Z2798 102),(R (R Z7155 u44 44) u108 108),(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨Z702,Z3742,(R (R Z7668 u44 44) u108 108),Z702⟩,⟨Z1351,Z5133,Z1351,Z1351⟩,⟨(R u37 Z2290 37),Z6860,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z2907,Z7263,Z2907,Z2907⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3196,Z7388,(R u1 Z45 1)⟩,⟨(R Z829 u72 72),(R (R Z4742 u8 8) u72 72),Z7783,(R Z829 u72 72)⟩,⟨Z1530,Z5436,Z1530,Z1530⟩,⟨Z2541,(R (R Z6969 u21 21) u85 85),Z2541,Z2541⟩⟩,⟨⟨(R u65 Z441 65),Z3303,(R (R Z7505 u44 44) u108 108),(R u65 Z441 65)⟩,⟨Z1012,(R (R Z4825 u8 8) u72 72),Z1012,Z1012⟩,⟨Z1647,Z5749,Z1647,Z1647⟩,⟨Z2662,Z7062,Z2662,Z2662⟩⟩,⟨⟨Z612,Z3569,(R (R Z7604 u21 21) u85 85),Z612⟩,⟨Z1194,Z5061,Z1194,Z1194⟩,⟨(R u37 Z1974 37),Z6782,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2841,Z7182,Z2841,Z2841⟩⟩,⟨⟨Z722,Z3778,Z7691,Z722⟩,⟨(R u91 Z1390 91),Z5171,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2354 u38 38),(R (R Z6888 u21 21) u85 85),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u121 Z2942 121),Z7282,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z3234 u59 59),Z7429,(R u1 Z101 1)⟩,⟨Z908,(R (R Z4764 u8 8) u72 72),(R (R Z7802 u44 44) u108 108),Z908⟩,⟨Z1548,Z5481,Z1548,Z1548⟩,⟨Z2570,Z6989,Z2570,Z2570⟩⟩,⟨⟨Z491,Z3339,Z7537,Z491⟩,⟨Z1032,(R (R Z4850 u8 8) u72 72),Z1032,Z1032⟩,⟨Z1712,Z5839,Z1712,Z1712⟩,⟨Z2691,(R (R Z7101 u21 21) u85 85),Z2691,Z2691⟩⟩,⟨⟨Z656,Z3615,(R (R Z7620 u21 21) u85 85),Z656⟩,⟨Z1219,Z5084,Z1219,Z1219⟩,⟨Z2135,(R (R Z6813 u21 21) u85 85),Z2135,Z2135⟩,⟨Z2869,(R (R Z7208 u44 44) u108 108),Z2869,Z2869⟩⟩,⟨⟨Z753,Z3823,Z7719,Z753⟩,⟨(R u91 Z1425 91),Z5189,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2403,Z6911,Z2403,Z2403⟩,⟨(R u121 Z2976 121),(R (R Z7313 u44 44) u108 108),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u100 100),Z3264,Z7462,(R (R Z189 u72 72) u100 100)⟩,⟨Z928,(R (R Z4784 u8 8) u72 72),(R (R Z7818 u44 44) u108 108),Z928⟩,⟨(R u91 Z1584 91),Z5555,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2591,Z7008,Z2591,Z2591⟩⟩,⟨⟨(R u27 Z518 27),Z3417,(R (R Z7567 u21 21) u85 85),(R u27 Z518 27)⟩,⟨Z1112,(R (R Z4883 u8 8) u72 72),Z1112,Z1112⟩,⟨(R u36 Z1825 36),Z5860,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2766,Z7137,Z2766,Z2766⟩⟩,⟨⟨Z681,Z3668,Z7648,Z681⟩,⟨Z1249,Z5103,Z1249,Z1249⟩,⟨Z2170,(R (R Z6841 u44 44) u108 108),Z2170,Z2170⟩,⟨Z2891,Z7234,Z2891,Z2891⟩⟩,⟨⟨Z773,Z3862,(R (R Z7748 u44 44) u108 108),Z773⟩,⟨(R (R Z1494 u85 85) u89 89),Z5318,(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,⟨Z2439,Z6931,Z2439,Z2439⟩,⟨Z3096,(R (R Z7346 u44 44) u108 108),Z3096,Z3096⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3174,Z7376,(R u65 Z26 65)⟩,⟨Z809,(R (R Z4023 u8 8) u72 72),Z7771,Z809⟩,⟨Z1515,Z5405,Z1515,Z1515⟩,⟨(R Z2483 u108 108),(R (R Z6952 u44 44) u108 108),(R Z2483 u108 108),(R Z2483 u108 108)⟩⟩,⟨⟨(R (R Z347 u69 69) u72 72),Z3284,(R (R Z7491 u21 21) u85 85),(R (R Z347 u69 69) u72 72)⟩,⟨(R u91 Z980 91),(R (R Z4808 u8 8) u72 72),Z7844,(R u91 Z980 91)⟩,⟨Z1629,Z5693,Z1629,Z1629⟩,⟨(R u36 Z2650 36),Z7033,(R u36 Z2650 36),(R u36 Z2650 36)⟩⟩,⟨⟨(R Z587 u44 44),Z3512,(R (R Z7592 u21 21) u85 85),(R Z587 u44 44)⟩,⟨Z1156,Z4906,Z1156,Z1156⟩,⟨(R u102 (R u101 Z1940 101) 102),Z6756,(R u102 (R u101 Z1940 101) 102),(R u102 (R u101 Z1940 101) 102)⟩,⟨Z2808,Z7159,Z2808,Z2808⟩⟩,⟨⟨Z707,Z3750,(R (R Z7672 u44 44) u108 108),Z707⟩,⟨(R Z1355 u89 89),Z5137,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2299,(R (R Z6864 u44 44) u108 108),Z2299,Z2299⟩,⟨Z2911,Z7267,Z2911,Z2911⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3200,(R (R Z7404 u44 44) u108 108),(R u65 Z65 65)⟩,⟨(R u65 Z859 65),(R (R Z4751 u8 8) u72 72),Z7787,(R u65 Z859 65)⟩,⟨Z1535,Z5451,Z1535,Z1535⟩,⟨Z2553,Z6974,Z2553,Z2553⟩⟩,⟨⟨(R Z455 u89 89),Z3309,(R (R Z7515 u44 44) u108 108),(R Z455 u89 89)⟩,⟨Z1016,(R (R Z4831 u8 8) u72 72),Z1016,Z1016⟩,⟨Z1651,Z5796,Z1651,Z1651⟩,⟨(R u36 Z2666 36),(R (R Z7082 u21 21) u85 85),(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨(R Z616 u108 108),Z3575,(R (R Z7608 u21 21) u85 85),(R Z616 u108 108)⟩,⟨(R Z1198 u85 85),Z5067,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R (R Z2035 u8 8) u38 38),Z6797,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨(R (R Z2856 u103 103) u117 117),Z7190,(R (R Z2856 u103 103) u117 117),(R (R Z2856 u103 103) u117 117)⟩⟩,⟨⟨Z727,Z3787,Z7696,Z727⟩,⟨(R u27 Z1397 27),Z5176,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2371,Z6892,Z2371,Z2371⟩,⟨(R u57 Z2948 57),(R (R Z7294 u21 21) u85 85),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3240,Z7434,(R u65 Z118 65)⟩,⟨Z913,(R (R Z4768 u8 8) u72 72),Z7806,Z913⟩,⟨Z1552,Z5492,Z1552,Z1552⟩,⟨Z2578,Z6995,Z2578,Z2578⟩⟩,⟨⟨Z497,Z3372,Z7543,Z497⟩,⟨Z1037,(R (R Z4856 u8 8) u72 72),Z1037,Z1037⟩,⟨(R (R Z1762 u97 97) u100 100),Z5846,(R (R Z1762 u97 97) u100 100),(R (R Z1762 u97 97) u100 100)⟩,⟨(R Z2697 u100 100),Z7109,(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨(R (R Z669 u69 69) u109 109),Z3632,(R (R Z7624 u21 21) u85 85),(R (R Z669 u69 69) u109 109)⟩,⟨(R Z1227 u8 8),Z5088,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R Z2140 u44 44),Z6819,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨Z2873,(R (R Z7218 u21 21) u85 85),Z2873,Z2873⟩⟩,⟨⟨Z758,Z3829,Z7733,Z758⟩,⟨(R u91 Z1429 91),Z5199,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2414,Z6918,Z2414,Z2414⟩,⟨(R u121 Z2980 121),(R (R Z7321 u21 21) u85 85),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u100 100),Z3268,Z7467,(R (R Z193 u72 72) u100 100)⟩,⟨Z932,(R (R Z4790 u8 8) u72 72),(R (R Z7822 u44 44) u108 108),Z932⟩,⟨(R u91 Z1591 91),Z5586,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2600,Z7012,Z2600,Z2600⟩⟩,⟨⟨(R u91 Z541 91),Z3439,(R (R (R (R Z7571 u21 21) u44 44) u85 85) u108 108),(R u91 Z541 91)⟩,⟨Z1132,(R (R Z4887 u8 8) u72 72),Z1132,Z1132⟩,⟨(R u36 Z1834 36),Z5866,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R Z2776 u38 38),Z7143,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z685,Z3694,Z7654,Z685⟩,⟨(R Z1253 u72 72),Z5109,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2207,Z6847,Z2207,Z2207⟩,⟨Z2895,Z7244,Z2895,Z2895⟩⟩,⟨⟨Z777,Z3873,(R (R Z7752 u44 44) u108 108),Z777⟩,⟨(R (R Z1499 u85 85) u89 89),Z5331,(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,⟨Z2449,Z6935,Z2449,Z2449⟩,⟨(R (R Z3102 u108 108) u123 123),Z7353,(R (R Z3102 u108 108) u123 123),(R (R Z3102 u108 108) u123 123)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37854 ok37854)
