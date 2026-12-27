import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s24929 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13087752250) (lf 57349) (lf 57349)) (node (lf 125906229436549) (lf 92369446043676) (lf 125906229436549) (lf 125906229436549)) (node (lf 5436416009) (lf 120956211920916) (lf 5436416009) (lf 5436416009)) (lf 2056403)) (node (node (lf 1400971) (lf 1026927927893983260) (lf 1400971) (lf 1400971)) (node (lf 130303739125925) (lf 126456722931776) (lf 130303739125925) (lf 130303739125925)) (node (lf 999917878962077846) (lf 140752387571806) (lf 999917878962077846) (lf 999917878962077846)) (lf 139104664527069)) (node (node (lf 84122774184073) (lf 95666840535086) (lf 84122774184073) (lf 84122774184073)) (node (lf 1396149973103722518) (lf 774704904257503260) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 122610245099679) (lf 114361021104176) (lf 122610245099679) (lf 122610245099679)) (lf 3375385)) (node (node (lf 122606352326811) (lf 1144024265844047944) (lf 122606352326811) (lf 122606352326811)) (node (lf 1135012671294636188) (lf 1144019866924875840) (lf 1135012671294636188) (lf 1135012671294636188)) (lf 8120999977) (lf 3539287))) (node (node (node (lf 1597579) (lf 16644595832) (lf 1597579) (lf 1597579)) (node (lf 11745419399) (lf 105563719991326) (lf 11745419399) (lf 11745419399)) (node (lf 761937) (lf 118757993938976) (lf 761937) (lf 761937)) (lf 16712114357)) (node (node (lf 14161207443) (lf 86870747512862) (lf 14161207443) (lf 14161207443)) (node (lf 97318524510351) (lf 14362083414) (lf 97318524510351) (lf 97318524510351)) (node (lf 119311441764553) (lf 87970862596116) (lf 119311441764553) (lf 119311441764553)) (lf 1153061709118554334)) (node (node (lf 7969714099905612644488) (lf 1026919680415924276) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 8120639513) (lf 7895981169550786134046) (lf 8120639513) (lf 8120639513)) (node (lf 53332689952801) (lf 140750776959046) (lf 53332689952801) (lf 53332689952801)) (lf 3195173)) (node (node (lf 8191210140627843072142) (lf 1026938375871692886) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12819325087) (lf 1117010363385905238) (lf 12819325087) (lf 12819325087)) (lf 9224444023324234498218) (lf 3228009))) (node (node (node (lf 4764852231) (lf 878307490654584856) (lf 4764852231) (lf 4764852231)) (node (lf 101716168319113) (lf 136350717116456) (lf 101716168319113) (lf 101716168319113)) (node (lf 51133264076821) (lf 1441840) (lf 51133264076821) (lf 51133264076821)) (lf 1153058410180837560)) (node (node (lf 117110136316053) (lf 900827139132686376) (lf 117110136316053) (lf 117110136316053)) (node (lf 8781505959233624260750) (lf 5829873772398985314328) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14832853203) (lf 122056126218266) (lf 14832853203) (lf 14832853203)) (lf 14167680482238152835136)) (node (node (lf 6862900449933387776138) (lf 1116999922454822970) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12819325099) (lf 8412616109902717845544) (lf 12819325099) (lf 12819325099)) (node (lf 15504023779) (lf 9445705857616602398800) (lf 15504023779) (lf 15504023779)) (lf 3359031)) (node (node (lf 88521357631641) (lf 139651063988320) (lf 88521357631641) (lf 88521357631641)) (node (lf 12953526449) (lf 120955406614536) (lf 12953526449) (lf 12953526449)) (lf 201219084509230) (lf 3506553))) (node (node (node (lf 9740205152083657170950) (lf 1135014318682636312) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 6862972516324592599178) (lf 116559910174766) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1098999269854716052) (lf 122059079008326) (lf 1098999269854716052) (lf 1098999269854716052)) (lf 9372081034554964132026)) (node (node (lf 14429659287) (lf 94567328907308) (lf 14429659287) (lf 14429659287)) (node (lf 12953460905) (lf 8412670144302153367576) (lf 12953460905) (lf 12953460905)) (node (lf 139103053717661) (lf 9445723845626832846880) (lf 139103053717661) (lf 139103053717661)) (lf 3514795)) (node (node (lf 10805813397) (lf 1135012668542779456) (lf 10805813397) (lf 10805813397)) (node (lf 16980074653) (lf 8412670155297269645356) (lf 16980074653) (lf 16980074653)) (lf 134156258156708) (lf 3260743)) (node (node (lf 1017906985415508131) (lf 1144052856904466556) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 1468229558448218118) (lf 118756383326216) (lf 1468229558448218118) (lf 1468229558448218118)) (lf 16040730801) (lf 3342721)))) (node (node (node (node (lf 286727) (lf 13423370312) (lf 286727) (lf 286727)) (node (lf 8412526037914533249156) (lf 102265050841116) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 119310502125705) (lf 93468823470106) (lf 119310502125705) (lf 119310502125705)) (lf 8389599349)) (node (node (lf 148437157003279) (lf 1134992877333479452) (lf 148437157003279) (lf 148437157003279)) (node (lf 15906250925) (lf 117661166649416) (lf 15906250925) (lf 15906250925)) (node (lf 66526426882133) (lf 84671925010446) (lf 66526426882133) (lf 66526426882133)) (lf 9445872513900345131228)) (node (node (lf 119307280507017) (lf 1116988374428614702) (lf 119307280507017) (lf 119307280507017)) (node (lf 1564839) (lf 9371810766343270563868) (lf 1564839) (lf 1564839)) (node (lf 122610177982622) (lf 130853695766576) (lf 122610177982622) (lf 122610177982622)) (lf 3522841)) (node (node (lf 122606352326799) (lf 116557561462868) (lf 122606352326799) (lf 122606352326799)) (node (lf 4362592287) (lf 1035937872303882312) (lf 4362592287) (lf 4362592287)) (lf 1621351947657871400) (lf 3211615))) (node (node (node (lf 7158066364012550996100) (lf 17047249022) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1384489) (lf 10603986974) (lf 1384489) (lf 1384489)) (node (lf 184724396580936) (lf 96768029491236) (lf 184724396580936) (lf 184724396580936)) (lf 16443547861)) (node (node (lf 29139004497941) (lf 1134993976845107230) (lf 29139004497941) (lf 29139004497941)) (node (lf 96218744414351) (lf 139652339056726) (lf 96218744414351) (lf 96218744414351)) (node (lf 119311441666201) (lf 8117306064141126238228) (lf 119311441666201) (lf 119311441666201)) (lf 1148555359906676926)) (node (node (lf 7969822190145161560200) (lf 1135006071473012788) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 16711622837) (lf 837756398552432670) (lf 16711622837) (lf 16711622837)) (node (lf 53332555800609) (lf 120960775323736) (lf 53332555800609) (lf 53332555800609)) (lf 3195179)) (node (node (lf 35736342749213) (lf 1135024763170685014) (lf 35736342749213) (lf 35736342749213)) (node (lf 17114325151) (lf 1135033558256894048) (lf 17114325151) (lf 17114325151)) (lf 15906726117) (lf 3244399))) (node (node (node (lf 13355786375) (lf 954870333587488792) (lf 13355786375) (lf 13355786375)) (node (lf 792726454291169416) (lf 102266124582956) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 12544308438262711230484) (lf 122057602613296) (lf 12544308438262711230484) (lf 12544308438262711230484)) (lf 8523849851)) (node (node (lf 7822122132367603810436) (lf 107213658783784) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 35737416622121) (lf 7379409281792660979736) (lf 35737416622121) (lf 35737416622121)) (node (lf 16846151899) (lf 96767761055776) (lf 16846151899) (lf 16846151899)) (lf 17249067257)) (node (node (lf 8043618172539877081226) (lf 900827140743299136) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 16845856939) (lf 1134999473396383784) (lf 16845856939) (lf 16845856939)) (node (lf 15504007331) (lf 8191345279398627213400) (lf 15504007331) (lf 15504007331)) (lf 3391803)) (node (node (lf 864779649745649816) (lf 1135032463510175844) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 17248559281) (lf 5460875831733246869512) (lf 17248559281) (lf 17248559281)) (lf 16040943791) (lf 3375485))) (node (node (node (lf 92919001325701) (lf 878294296783290396) (lf 92919001325701) (lf 92919001325701)) (node (lf 8633913991695749628042) (lf 12080382004) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12617969311018801217558) (lf 140751448047696) (lf 12617969311018801217558) (lf 12617969311018801217558)) (lf 14020102025499227619420)) (node (node (lf 14429708439) (lf 1035922481624170540) (lf 14429708439) (lf 14429708439)) (node (lf 11363716797751741415444) (lf 9150548914451132366872) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 1135028616763703452) (lf 8117360116132747804708) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 3227913)) (node (node (lf 990879889489084564) (lf 954873081494143048) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 12953428125) (lf 1026915279752134700) (lf 12953428125) (lf 12953428125)) (lf 131407143297191) (lf 3211601)) (node (node (lf 55528894308389) (lf 94568200896536) (lf 55528894308389) (lf 55528894308389)) (node (lf 963880284776317062) (lf 96766553096206) (lf 963880284776317062) (lf 963880284776317062)) (lf 17248690353) (lf 13087506460)))) (node (node (node (node (lf 1335429) (lf 14362894422) (lf 1335429) (lf 1335429)) (node (lf 3154452519) (lf 117658213859356) (lf 3154452519) (lf 3154452519)) (node (lf 118760746303624) (lf 118757591285786) (lf 118760746303624) (lf 118760746303624)) (lf 8389566565)) (node (node (lf 95667109314694) (lf 756691608145297438) (lf 95667109314694) (lf 95667109314694)) (node (lf 26941189349391) (lf 136352864600136) (lf 26941189349391) (lf 26941189349391)) (node (lf 66526426882073) (lf 7969786151448175050766) (lf 66526426882073) (lf 66526426882073)) (lf 14093889002893577404478)) (node (node (lf 101715094446217) (lf 837768496066019380) (lf 101715094446217) (lf 101715094446217)) (node (lf 1515577) (lf 1116978477548699676) (lf 1515577) (lf 1515577)) (node (lf 53332690051161) (lf 8117540266714912718896) (lf 53332690051161) (lf 53332690051161)) (lf 3326235)) (node (node (lf 105014032031887) (lf 1035944471856726100) (lf 105014032031887) (lf 105014032031887)) (node (lf 8523341883) (lf 9150620998433449492552) (lf 8523341883) (lf 8523341883)) (lf 15906726115) (lf 3342687))) (node (node (node (lf 2483200005) (lf 878294296514854936) (lf 2483200005) (lf 2483200005)) (node (lf 2751766537) (lf 139648580960286) (lf 2751766537) (lf 2751766537)) (node (lf 14430150867) (lf 120957285662756) (lf 14430150867) (lf 14430150867)) (lf 2039929)) (node (node (lf 83418980840614172431630340) (lf 878296496611885096) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 131403384971407) (lf 16912449632) (lf 131403384971407) (lf 131403384971407)) (node (lf 136903762026649) (lf 114359142055956) (lf 136903762026649) (lf 136903762026649)) (lf 70927023841345)) (node (node (lf 1270031589472165906) (lf 864793392365174842) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 12416524441) (lf 8412490009113151242280) (lf 12416524441) (lf 12416524441)) (node (lf 70925010280529) (lf 140751984918616) (lf 70925010280529) (lf 70925010280529)) (lf 3178801)) (node (node (lf 53330676293663) (lf 125357412614240) (lf 53330676293663) (lf 53330676293663)) (node (lf 11806208975238511067168) (lf 9150621013826612281444) (lf 11806208975238511067168) (lf 11806208975238511067168)) (lf 15906676909) (lf 3342703))) (node (node (node (lf 13355901063) (lf 107212585041944) (lf 13355901063) (lf 13355901063)) (node (lf 32438747504683) (lf 117659287601196) (lf 32438747504683) (lf 32438747504683)) (node (lf 134705007239381) (lf 1769560) (lf 134705007239381) (lf 134705007239381)) (lf 16980599019)) (node (node (lf 7822230220957885309060) (lf 1135014319756378152) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1369129474381430824) (lf 756688306724732952) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 9224371956933029675162) (lf 122056528871456) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 141304224751809)) (node (node (lf 51129237069845) (lf 105562445185088) (lf 51129237069845) (lf 51129237069845)) (node (lf 12953542837) (lf 9150620980841263448104) (lf 12953542837) (lf 12953542837)) (node (lf 7315693605) (lf 9445732885811436437596) (lf 7315693605) (lf 7315693605)) (lf 3350935)) (node (node (lf 105563922088088) (lf 1135033559263707238) (lf 105563922088088) (lf 105563922088088)) (node (lf 9445602264933327044768) (lf 8117233999950018412552) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 131407411994799) (lf 3539325))) (node (node (node (lf 756688309476966532) (lf 864776899690758172) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 59926403964965) (lf 12483035194) (lf 59926403964965) (lf 59926403964965)) (node (lf 119311441649815) (lf 130856380121176) (lf 119311441649815) (lf 119311441649815)) (lf 139105067180253)) (node (node (lf 18143619751945) (lf 1144008872681259052) (lf 18143619751945) (lf 18143619751945)) (node (lf 12148056213) (lf 7895918118056491204636) (lf 12148056213) (lf 12148056213)) (node (lf 53332690001951) (lf 122056797306916) (lf 53332690001951) (lf 53332690001951)) (lf 3211535)) (node (node (lf 18144022421519) (lf 109964249792584) (lf 18144022421519) (lf 18144022421519)) (node (lf 16980025517) (lf 8486529189186280128556) (lf 16980025517) (lf 16980025517)) (lf 130857387475110) (lf 3342673)) (node (node (lf 95119098552483) (lf 116558433779736) (lf 95119098552483) (lf 95119098552483)) (node (lf 1646665) (lf 122055320911886) (lf 1646665) (lf 1646665)) (lf 140753327751344) (lf 13087604776)))) (node (node (node (node (lf 1335431) (lf 15302418532) (lf 1335431) (lf 1335431)) (node (lf 11342766215) (lf 138548935098396) (lf 11342766215) (lf 11342766215)) (node (lf 1925339) (lf 90170691190816) (lf 1925339) (lf 1925339)) (lf 7852433461)) (node (node (lf 10134659219) (lf 864777999202385950) (lf 10134659219) (lf 10134659219)) (node (lf 61026049777679) (lf 14227865684) (lf 61026049777679) (lf 61026049777679)) (node (lf 66526963769417) (lf 8191345238716696985614) (lf 66526963769417) (lf 66526963769417)) (lf 141304358887647)) (node (node (lf 119307817394313) (lf 963869285632622644) (lf 119307817394313) (lf 119307817394313)) (node (lf 8120639541) (lf 9150611967044938924060) (lf 8120639541) (lf 8120639541)) (node (lf 53332690018385) (lf 114362497499206) (lf 53332690018385) (lf 53332690018385)) (lf 3178785)) (node (node (lf 7010483411371519295630) (lf 1144030866671910996) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 12953575599) (lf 1026937269984690260) (lf 12953575599) (lf 12953575599)) (lf 16846282987) (lf 3490145))) (node (node (node (lf 1105927) (lf 810731505138958360) (lf 1105927) (lf 1105927)) (node (lf 92919941079177) (lf 116559507521576) (lf 92919941079177) (lf 92919941079177)) (node (lf 14430134419) (lf 118758665027626) (lf 14430134419) (lf 14430134419)) (lf 136905641107641)) (node (node (lf 117110136283283) (lf 837761898996252712) (lf 117110136283283) (lf 117110136283283)) (node (lf 8781505959783715651750) (lf 139653412798566) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1117012018962530456) (lf 87971265249306) (lf 1117012018962530456) (lf 1117012018962530456)) (lf 70926889590881)) (node (node (lf 102815008792731) (lf 963877535123947578) (lf 102815008792731) (lf 102815008792731)) (node (lf 1531963) (lf 9298023796645367906344) (lf 1531963) (lf 1531963)) (node (lf 106389051217826615441096736) (lf 140752387571806) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (lf 3375413)) (node (node (lf 53330676293657) (lf 136352529055840) (lf 53330676293657) (lf 53330676293657)) (node (lf 12953575585) (lf 93467615510536) (lf 12953575585) (lf 12953575585)) (lf 1957999) (lf 3408249))) (node (node (node (lf 40134926082057) (lf 1035935126880305176) (lf 40134926082057) (lf 40134926082057)) (node (lf 129204361732267) (lf 138550008840236) (lf 129204361732267) (lf 129204361732267)) (node (lf 1098999269854716114) (lf 1949806) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 17114816731)) (node (node (lf 5838725143) (lf 810742500255236140) (lf 5838725143) (lf 5838725143)) (node (lf 11879702697) (lf 864774697781821464) (lf 11879702697) (lf 11879702697)) (node (lf 68725987057693) (lf 9445669802431304302624) (lf 68725987057693) (lf 68725987057693)) (lf 3219847)) (node (node (lf 121506840682651) (lf 1035933476740448320) (lf 121506840682651) (lf 121506840682651)) (node (lf 12550840477) (lf 9150449846254446313516) (lf 12550840477) (lf 12550840477)) (lf 1099008066820260004) (lf 3522881)) (node (node (lf 11476967587) (lf 1135043458626453624) (lf 11476967587) (lf 11476967587)) (node (lf 1630279) (lf 8117306057544056471560) (lf 1630279) (lf 1630279)) (lf 16040960209) (lf 3441023))) (node (node (node (lf 900812294652502150) (lf 963877533110681628) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 97318390292645) (lf 109964048269376) (lf 97318390292645) (lf 97318390292645)) (node (lf 122609976533143) (lf 130856648556636) (lf 122609976533143) (lf 122609976533143)) (lf 17249050869)) (node (node (lf 84628054252200188107210772) (lf 900815592314437678) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1098979476296204436) (lf 8412471988117571960860) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1576312652513853470) (lf 8117360119431282688042) (lf 1576312652513853470) (lf 1576312652513853470)) (lf 3326223)) (node (node (lf 86441664369572614550765582) (lf 1035937878545055816) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1135012671697354924) (lf 9372080991117006307372) (lf 1135012671697354924) (lf 1135012671697354924)) (lf 8121016393) (lf 3359063)) (node (node (lf 99517413531813) (lf 136349643374616) (lf 99517413531813) (lf 99517413531813)) (node (lf 5973286983) (lf 90169885884436) (lf 5973286983) (lf 5973286983)) (lf 2056437) (lf 13087653934))))) (node (node (node (node (node (lf 155653) (lf 12886040640) (lf 155653) (lf 155653)) (node (lf 6641602578041397330052) (lf 94568469331996) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5973286921) (lf 140747421515796) (lf 5973286921) (lf 5973286921)) (lf 1859795)) (node (node (lf 1171471) (lf 1035913685531148316) (lf 1171471) (lf 1171471)) (node (lf 15906218155) (lf 136352327729216) (lf 15906218155) (lf 15906218155)) (node (lf 999917328870719638) (lf 140753327095916) (lf 999917328870719638) (lf 999917328870719638)) (lf 16980549869)) (node (node (lf 119307280507029) (lf 107214061436974) (lf 119307280507029) (lf 119307280507029)) (node (lf 1564857) (lf 9297933718055750565916) (lf 1564857) (lf 1564857)) (node (lf 140202699612319) (lf 118759067680816) (lf 140202699612319) (lf 140202699612319)) (lf 3408153)) (node (node (lf 88521357582479) (lf 1144024269602144328) (lf 88521357582479) (lf 88521357582479)) (node (lf 1564735) (lf 9298276011418640646208) (lf 1564735) (lf 1564735)) (lf 6778593321) (lf 3227993))) (node (node (node (lf 1335443) (lf 16912572540) (lf 1335443) (lf 1335443)) (node (lf 15503581351) (lf 109961766567966) (lf 15503581351) (lf 15503581351)) (node (lf 893009) (lf 120957017227296) (lf 893009) (lf 893009)) (lf 16980549861)) (node (node (lf 14161240211) (lf 107212987695134) (lf 14161240211) (lf 14161240211)) (node (lf 97318524477583) (lf 126458199326806) (lf 97318524477583) (lf 97318524477583)) (node (lf 136903762043093) (lf 8117288049742616723476) (lf 136903762043093) (lf 136903762043093)) (lf 1153061709118554302)) (node (node (lf 7969822190145161576596) (lf 1026927929504596020) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12953526453) (lf 774706003769131038) (lf 12953526453) (lf 12953526453)) (node (lf 70925010329633) (lf 120960238452816) (lf 70925010329633) (lf 70925010329633)) (lf 3227941)) (node (node (lf 8191210140077751713934) (lf 1035945571368353878) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17114325179) (lf 1144031961552781398) (lf 17114325179) (lf 17114325179)) (lf 1941613) (lf 3309929))) (node (node (node (lf 9597689991) (lf 900803497686532120) (lf 9597689991) (lf 9597689991)) (node (lf 101716705222793) (lf 138549740404776) (lf 101716705222793) (lf 101716705222793)) (node (lf 12544200349672429731860) (lf 108863462883376) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 136905573990584)) (node (node (lf 99516339626117) (lf 954855489308098600) (lf 99516339626117) (lf 99516339626117)) (node (lf 1450033) (lf 7084252369413516525592) (lf 1450033) (lf 1450033)) (node (lf 16846135515) (lf 8117540254620284813338) (lf 16846135515) (lf 16846135515)) (lf 14167680481138641207360)) (node (node (lf 8043492070650799079562) (lf 1135009370007896122) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12819325083) (lf 8486403086197690269736) (lf 12819325083) (lf 12819325083)) (node (lf 15772459235) (lf 8191345275000580702288) (lf 15772459235) (lf 15772459235)) (lf 3424567)) (node (node (lf 106113677910173) (lf 1035953267949748324) (lf 106113677910173) (lf 106113677910173)) (node (lf 12953526433) (lf 122054918258696) (lf 12953526433) (lf 12953526433)) (lf 1648386740300070958) (lf 3539321))) (node (node (node (lf 9740205152083657170948) (lf 1143997877564981272) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 8633859947400709554314) (lf 11677728814) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1761367) (lf 140750776959046) (lf 1761367) (lf 1761367)) (lf 2072701)) (node (node (lf 10671546515) (lf 107213927219244) (lf 10671546515) (lf 10671546515)) (node (lf 1482805) (lf 9150539907251877609496) (lf 1482805) (lf 1482805)) (node (lf 138553297944788) (lf 9445732852826087604256) (lf 138553297944788) (lf 138553297944788)) (lf 3547567)) (node (node (lf 121506840682645) (lf 1135014321366990912) (lf 121506840682645) (lf 121506840682645)) (node (lf 12953493677) (lf 9298113870836938735660) (lf 12953493677) (lf 12953493677)) (lf 1892455) (lf 3293511)) (node (node (lf 1351717) (lf 85772107743256) (lf 1351717) (lf 1351717)) (node (lf 127008023060679) (lf 140746616209416) (lf 127008023060679) (lf 127008023060679)) (lf 17248919761) (lf 10201686040)))) (node (node (node (node (lf 1106053) (lf 14228217940) (lf 1106053) (lf 1106053)) (node (lf 8412526040113556504708) (lf 105563585773596) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 119311039013001) (lf 96767358402586) (lf 119311039013001) (lf 119311039013001)) (lf 8121131109)) (node (node (lf 1215997190170861574) (lf 1135014318951071772) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 15906218149) (lf 13422559304) (lf 15906218149) (lf 15906218149)) (node (lf 48934106603545) (lf 87970459942926) (lf 48934106603545) (lf 48934106603545)) (lf 2089087)) (node (node (lf 88520954912905) (lf 1116999921649516590) (lf 88520954912905) (lf 88520954912905)) (node (lf 1564823) (lf 963856088607408156) (lf 1564823) (lf 1564823)) (node (lf 139652943790238) (lf 140749300564016) (lf 139652943790238) (lf 139652943790238)) (lf 3162395)) (node (node (lf 122608365609119) (lf 116561319559252) (lf 122608365609119) (lf 122608365609119)) (node (lf 8523358271) (lf 1117002666804510792) (lf 8523358271) (lf 8523358271)) (lf 1621361843396739112) (lf 3277151))) (node (node (node (lf 1089541) (lf 711652313336627224) (lf 1089541) (lf 1089541)) (node (lf 2751782921) (lf 126454441230366) (lf 2751782921) (lf 2751782921)) (node (lf 1712328) (lf 1343524) (lf 1712328) (lf 1712328)) (lf 16443547829)) (node (node (lf 46732801155093) (lf 1144001176099864606) (lf 46732801155093) (lf 46732801155093)) (node (lf 131403384971431) (lf 15301640288) (lf 131403384971431) (lf 131403384971431)) (node (lf 136903762043033) (lf 8191093040436098662420) (lf 136903762043033) (lf 136903762043033)) (lf 2105473)) (node (node (lf 1269787) (lf 1135014320561684532) (lf 1269787) (lf 1269787)) (node (lf 12953526441) (lf 1116979577060327454) (lf 12953526441) (lf 12953526441)) (node (lf 70925010313297) (lf 122060286967896) (lf 70925010313297) (lf 70925010313297)) (lf 3244331)) (node (node (lf 53328528793629) (lf 1144031962425442390) (lf 53328528793629) (lf 53328528793629)) (node (lf 1581121) (lf 1135043453861691488) (lf 1581121) (lf 1581121)) (lf 16980484331) (lf 3260783))) (node (node (node (lf 10134610055) (lf 963853892469833752) (lf 10134610055) (lf 10134610055)) (node (lf 828759099802173576) (lf 105564659515436) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 121510599237843) (lf 129754184122416) (lf 121510599237843) (lf 121510599237843)) (lf 8389615675)) (node (node (lf 7822230220957885309074) (lf 1026927928699289640) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 35737416605737) (lf 6862945483724127797272) (lf 35737416605737) (lf 35737416605737)) (node (lf 14967070875) (lf 114359947362336) (lf 14967070875) (lf 14967070875)) (lf 141304358969537)) (node (node (lf 1286173) (lf 954868683447631936) (lf 1286173) (lf 1286173)) (node (lf 16845856923) (lf 1144006672785342504) (lf 16845856923) (lf 16845856923)) (node (lf 15772442787) (lf 9445723876413158424664) (lf 15772442787) (lf 15772442787)) (lf 3440955)) (node (node (lf 88521290514584) (lf 1144039659006836836) (lf 88521290514584) (lf 88521290514584)) (node (lf 17248559265) (lf 5682263782215928414216) (lf 17248559265) (lf 17248559265)) (lf 17114718439) (lf 3391869))) (node (node (node (lf 110511187370117) (lf 774704907143184412) (lf 110511187370117) (lf 110511187370117)) (node (lf 1417261) (lf 109963645616186) (lf 1417261) (lf 1417261)) (node (lf 122610110882003) (lf 120960775323736) (lf 122610110882003) (lf 122610110882003)) (lf 14020102025499227553884)) (node (node (lf 14429642887) (lf 1116987274916986924) (lf 14429642887) (lf 14429642887)) (node (lf 12416622757) (lf 1026904284635856920) (lf 12416622757) (lf 12416622757)) (node (lf 138553297895580) (lf 8191147092427720228900) (lf 138553297895580) (lf 138553297895580)) (lf 3260681)) (node (node (lf 1302559) (lf 954873085252239432) (lf 1302559) (lf 1302559)) (node (lf 16980123821) (lf 1116987273641721900) (lf 16980123821) (lf 16980123821)) (lf 130857387704518) (lf 3244369)) (node (node (lf 55528894341157) (lf 95667712540696) (lf 55528894341157) (lf 55528894341157)) (node (lf 1035937878814244998) (lf 1163278) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 140753462198448) (lf 10604339230)))) (node (node (node (node (lf 1597573) (lf 1138784) (lf 1597573) (lf 1597573)) (node (lf 6912548903) (lf 10469769244) (lf 6912548903) (lf 6912548903)) (node (lf 118761216090248) (lf 120956614574106) (lf 118761216090248) (lf 118761216090248)) (lf 8389566549)) (node (node (lf 95668115988618) (lf 878297595452440606) (lf 95668115988618) (lf 95668115988618)) (node (lf 61026184060971) (lf 138551887888456) (lf 61026184060971) (lf 61026184060971)) (node (lf 66526963769429) (lf 8191147080333092323342) (lf 66526963769429) (lf 66526963769429)) (lf 14093889002893577273406)) (node (node (lf 119307280490633) (lf 864790093830291508) (lf 119307280490633) (lf 119307280490633)) (node (lf 4362543157) (lf 1134992876326617116) (lf 4362543157) (lf 4362543157)) (node (lf 53332690051153) (lf 8191327243009885143088) (lf 53332690051153) (lf 53332690051153)) (lf 3359007)) (node (node (lf 122606218076303) (lf 1135023663659057236) (lf 122606218076303) (lf 122606218076303)) (node (lf 8523341871) (lf 963886874932985940) (lf 8523341871) (lf 8523341871)) (lf 16846266603) (lf 3375457))) (node (node (node (lf 10000343173) (lf 774702708119928856) (lf 10000343173) (lf 10000343173)) (node (lf 3288670217) (lf 94569274638376) (lf 3288670217) (lf 3288670217)) (node (lf 14698586323) (lf 96768432144426) (lf 14698586323) (lf 14698586323)) (lf 8658034777)) (node (node (lf 99516071190675) (lf 783718703467708456) (lf 99516071190675) (lf 99516071190675)) (node (lf 131403384938639) (lf 17046683744) (lf 131403384938639) (lf 131403384938639)) (node (lf 136903761928345) (lf 118757188632596) (lf 136903761928345) (lf 136903761928345)) (lf 70927023808609)) (node (node (lf 1270046982769180699) (lf 900822189384204346) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 16711622825) (lf 7379508369780556333096) (lf 16711622825) (lf 16711622825)) (node (lf 53332287299617) (lf 122060555403356) (lf 53332287299617) (lf 53332287299617)) (lf 3211569)) (node (node (lf 35736342732825) (lf 126453166162016) (lf 35736342732825) (lf 35736342732825)) (node (lf 11806492703664705568816) (lf 78074452492296) (lf 11806492703664705568816) (lf 11806492703664705568816)) (lf 16980484269) (lf 3482023))) (node (node (node (lf 13356032135) (lf 1026904287253135384) (lf 13356032135) (lf 13356032135)) (node (lf 1342097980676988962) (lf 11543511084) (lf 1342097980676988962) (lf 1342097980676988962)) (node (lf 121510599237781) (lf 1802332) (lf 121510599237781) (lf 121510599237781)) (lf 16980599003)) (node (node (lf 1237015) (lf 1144006673658003496) (lf 1237015) (lf 1237015)) (node (lf 1369129474381414440) (lf 9371702677753190219800) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 1810525) (lf 129753110380576) (lf 1810525) (lf 1810525)) (lf 17249050817)) (node (node (lf 51129505521685) (lf 107215269396544) (lf 51129505521685) (lf 51129505521685)) (node (lf 12953542829) (lf 9298275998224501112872) (lf 12953542829) (lf 12953542829)) (lf 130307497681061) (lf 3375425)) (node (node (lf 105563922071704) (lf 1135033563021803622) (lf 105563922071704) (lf 105563922071704)) (node (lf 1630403) (lf 8191020976244990836744) (lf 1630403) (lf 1630403)) (lf 140203773485231) (lf 3359103))) (node (node (node (lf 900803497552822404) (lf 900827138327379996) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 59926672416805) (lf 126456320278586) (lf 59926672416805) (lf 59926672416805)) (node (lf 122609976631495) (lf 140751984918616) (lf 122609976631495) (lf 122609976631495)) (lf 16980599021)) (node (node (lf 48930482233365) (lf 1144021519279570988) (lf 48930482233365) (lf 48930482233365)) (node (lf 16443154597) (lf 711654509474201628) (lf 16443154597) (lf 16443154597)) (node (lf 69825498701855) (lf 96768432144426) (lf 69825498701855) (lf 69825498701855)) (lf 3244303)) (node (node (lf 52229017165839) (lf 1026930675532202056) (lf 52229017165839) (lf 52229017165839)) (node (lf 16980025501) (lf 9150611975841031946284) (lf 16980025501) (lf 16980025501)) (lf 8121016421) (lf 3391829)) (node (node (lf 99517145063587) (lf 117657945423896) (lf 99517145063587) (lf 99517145063587)) (node (lf 48933703852103) (lf 140747018862606) (lf 48933703852103) (lf 48933703852103)) (lf 1007733) (lf 11543863340)))) (node (node (node (node (lf 1597575) (lf 15436177510) (lf 1597575) (lf 1597575)) (node (lf 15503532199) (lf 139648446742556) (lf 15503532199) (lf 15503532199)) (node (lf 1794187) (lf 93469226123296) (lf 1794187) (lf 1794187)) (lf 16980582645)) (node (node (lf 10403094675) (lf 900806796221415454) (lf 10403094675) (lf 10403094675)) (node (lf 61027123585039) (lf 136353669906516) (lf 61027123585039) (lf 61027123585039)) (node (lf 66526963769369) (lf 5903651739295679725588) (lf 66526963769369) (lf 66526963769369)) (lf 141304358756543)) (node (node (lf 119309428072601) (lf 963877534721294388) (lf 119309428072601) (lf 119309428072601)) (node (lf 4362543129) (lf 9150620974244193681436) (lf 4362543129) (lf 4362543129)) (node (lf 70925010329689) (lf 118760544075846) (lf 70925010329689) (lf 70925010329689)) (lf 3211553)) (node (node (lf 8191075032088930599054) (lf 117657073090646) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12953575583) (lf 1117009263874277460) (lf 12953575583) (lf 12953575583)) (lf 16040943787) (lf 3514795))) (node (node (node (lf 1006706695) (lf 878300893584719896) (lf 1006706695) (lf 1006706695)) (node (lf 97318121824393) (lf 117659019165736) (lf 97318121824393) (lf 97318121824393)) (node (lf 14698569875) (lf 120957688315946) (lf 14698569875) (lf 14698569875)) (lf 141303956054201)) (node (node (lf 99516339658901) (lf 864783496760524840) (lf 99516339658901) (lf 99516339658901)) (node (lf 8781442908838841073806) (lf 138555109113976) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1117012018962432152) (lf 7969786158045244817434) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 70926889590849)) (node (node (lf 120407194837147) (lf 102263910301754) (lf 120407194837147) (lf 120407194837147)) (node (lf 34638576050203) (lf 9371810772940340330536) (lf 34638576050203) (lf 34638576050203)) (node (lf 106390194929471084095537184) (lf 8191345269503022563398) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3391797)) (node (node (lf 10625756950164884652056) (lf 138547794247776) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 17248559295) (lf 96766150443016) (lf 17248559295) (lf 17248559295)) (lf 69826438291503) (lf 3424633))) (node (node (node (lf 9740205143286557491204) (lf 1116976279800709144) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 129204361715875) (lf 139649520484396) (lf 129204361715875) (lf 129204361715875)) (node (lf 990910679573217428) (lf 2097280) (lf 990910679573217428) (lf 990910679573217428)) (lf 17114816699)) (node (node (lf 10268893331) (lf 864785695783780396) (lf 10268893331) (lf 10268893331)) (node (lf 12953460911) (lf 900803494800850968) (lf 12953460911) (lf 12953460911)) (node (lf 68725718556701) (lf 8191327234213792120864) (lf 68725718556701) (lf 68725718556701)) (lf 3318163)) (node (node (lf 10537361557) (lf 1035935129564659776) (lf 10537361557) (lf 10537361557)) (node (lf 16980074677) (lf 9298023798844391161900) (lf 16980074677) (lf 16980074677)) (lf 129757741858980) (lf 3547567)) (node (node (lf 15235063971) (lf 1144050654123114616) (lf 15235063971) (lf 15235063971)) (node (lf 56630687899719) (lf 8117360100739585015816) (lf 56630687899719) (lf 56630687899719)) (lf 16040960177) (lf 3506559))) (node (node (node (lf 900812294652502148) (lf 85771235885084) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 11879686315) (lf 116561118134336) (lf 11879686315) (lf 11879686315)) (node (lf 999917878962176198) (lf 140752253354076) (lf 999917878962176198) (lf 999917878962176198)) (lf 141304224653533)) (node (node (lf 84628054252196339615170568) (lf 954858787842981934) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 516153) (lf 8486258964412544385052) (lf 516153) (lf 516153)) (node (lf 1576329145255452702) (lf 122057199960106) (lf 1576329145255452702) (lf 1576329145255452702)) (lf 3178773)) (node (node (lf 88521357615255) (lf 1117002671837872200) (lf 88521357615255) (lf 88521357615255)) (node (lf 1135012671697354908) (lf 954858784957300782) (lf 1135012671697354908) (lf 1135012671697354908)) (lf 8121016361) (lf 3408215)) (node (node (lf 125905692598437) (lf 138548666662936) (lf 125905692598437) (lf 125905692598437)) (node (lf 48933166964745) (lf 1212436) (lf 48933166964745) (lf 48933166964745)) (lf 2007267) (lf 12080734260))))) (node (node (node (node (node (lf 286725) (lf 13087801408) (lf 286725) (lf 286725)) (node (lf 8412526040113757855906) (lf 95667980976156) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 119311039013063) (lf 87971265249306) (lf 119311039013063) (lf 119311039013063)) (lf 137455329886418)) (node (node (lf 148436083138566) (lf 1116978478823964700) (lf 148436083138566) (lf 148436083138566)) (node (lf 11879686309) (lf 138551351017536) (lf 11879686309) (lf 11879686309)) (node (lf 1777753) (lf 140753461313646) (lf 1777753) (lf 1777753)) (lf 16980549853)) (node (node (lf 88520954929289) (lf 1026916381881040942) (lf 88520954929289) (lf 88520954929289)) (node (lf 1515687) (lf 864776896805077020) (lf 1515687) (lf 1515687)) (node (lf 140202699579551) (lf 120958090969136) (lf 140202699579551) (lf 140202699579551)) (lf 3424537)) (node (node (lf 122606352326807) (lf 963886877818667092) (lf 122606352326807) (lf 122606352326807)) (node (lf 4362592315) (lf 9372062987713613070400) (lf 4362592315) (lf 4362592315)) (lf 8120770601) (lf 3277145))) (node (node (node (lf 1597587) (lf 16913031292) (lf 1597587) (lf 1597587)) (node (lf 15503515783) (lf 116558836432926) (lf 15503515783) (lf 15503515783)) (node (lf 893021) (lf 129753110380576) (lf 893021) (lf 893021)) (lf 16980549845)) (node (node (lf 945840594210685075) (lf 1035914785042776094) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 105015240155279) (lf 136353804124246) (lf 105015240155279) (lf 105015240155279)) (node (lf 119311441764505) (lf 90169885884436) (lf 119311441764505) (lf 119311441764505)) (lf 1153061709118423230)) (node (node (lf 7969822186296669536392) (lf 1035926879670681652) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12416622761) (lf 9371720695450234617886) (lf 12416622761) (lf 12416622761)) (node (lf 53332555800657) (lf 130855843250256) (lf 53332555800657) (lf 53332555800657)) (lf 3457321)) (node (node (lf 1318945) (lf 1117010364661170262) (lf 1318945) (lf 1318945)) (node (lf 12819226783) (lf 1117018059967332448) (lf 12819226783) (lf 12819226783)) (lf 8389501029) (lf 3162479))) (node (node (node (lf 10134560903) (lf 900827138058944536) (lf 10134560903) (lf 10134560903)) (node (lf 6789194545579406164104) (lf 139649252048936) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 102762974726248130400632852) (lf 118759067680816) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 140754200232120)) (node (node (lf 117110136348821) (lf 954870334661230632) (lf 117110136348821) (lf 117110136348821)) (node (lf 26941189365801) (lf 702645111196188696) (lf 26941189365801) (lf 26941189365801)) (node (lf 14832853147) (lf 9445723842328297963546) (lf 14832853147) (lf 14832853147)) (lf 141304359002361)) (node (node (lf 8043618172539944263818) (lf 1144021520219095098) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 16845889723) (lf 9150485872852442087464) (lf 16845889723) (lf 16845889723)) (node (lf 15369789603) (lf 9445723872015111913552) (lf 15369789603) (lf 15369789603)) (lf 3473719)) (node (node (lf 106113677910169) (lf 1117018065000661092) (lf 106113677910169) (lf 106113677910169)) (node (lf 17248559289) (lf 129751499767816) (lf 17248559289) (lf 17248559289)) (lf 16040943847) (lf 3187075))) (node (node (node (lf 92919001325703) (lf 1144021517937393688) (lf 92919001325703) (lf 92919001325703)) (node (lf 8633913991695816810634) (lf 109963242962996) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 52232775721031) (lf 120960238452816) (lf 52232775721031) (lf 52232775721031)) (lf 70926889492573)) (node (node (lf 14429642899) (lf 1026915282369413164) (lf 14429642899) (lf 14429642899)) (node (lf 1387172460663054372) (lf 963853889584152600) (lf 1387172460663054372) (lf 1387172460663054372)) (node (lf 121510666338460) (lf 96768029491236) (lf 121510666338460) (lf 121510666338460)) (lf 3383707)) (node (node (lf 14832378013) (lf 1144019867797536832) (lf 14832378013) (lf 14832378013)) (node (lf 12953493661) (lf 963864884700430380) (lf 12953493661) (lf 12953493661)) (lf 7449927751) (lf 3342663)) (node (node (lf 29140078370853) (lf 86871619387416) (lf 29140078370853) (lf 29140078370853)) (node (lf 127008023044231) (lf 90169483231246) (lf 127008023044231) (lf 127008023044231)) (lf 17248919729) (lf 13087473688)))) (node (node (node (node (lf 1138821) (lf 14228676692) (lf 1138821) (lf 1138821)) (node (lf 8412526040113757855876) (lf 109961632350236) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 118761216090310) (lf 1261594) (lf 118761216090310) (lf 118761216090310)) (lf 8121131093)) (node (node (lf 96217938911367) (lf 1144000076588236828) (lf 96217938911367) (lf 96217938911367)) (node (lf 1062946280693907620) (lf 125357748158536) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 66526963769431) (lf 93468018163726) (lf 66526963769431) (lf 66526963769431)) (lf 70927023726687)) (node (node (lf 101715631349909) (lf 1135002772938129454) (lf 101715631349909) (lf 101715631349909)) (node (lf 1368215) (lf 9371909845535072895004) (lf 1368215) (lf 1368215)) (node (lf 139652943757470) (lf 8117504237917893689392) (lf 139652943757470) (lf 139652943757470)) (lf 3195163)) (node (node (lf 87421577519247) (lf 1026937272601968724) (lf 87421577519247) (lf 87421577519247)) (node (lf 4228341807) (lf 8486529204579442917448) (lf 4228341807) (lf 4228341807)) (lf 1621361843262521384) (lf 3293535))) (node (node (node (lf 1409359877) (lf 878288798956634136) (lf 1409359877) (lf 1409359877)) (node (lf 26940786647049) (lf 136350046027806) (lf 26940786647049) (lf 26940786647049)) (node (lf 1728595) (lf 108862657576996) (lf 1728595) (lf 1728595)) (lf 16443416757)) (node (node (lf 46732801187861) (lf 1144021518340046878) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015105904783) (lf 15435874400) (lf 105015105904783) (lf 105015105904783)) (node (lf 136903762026697) (lf 8117333085738890510356) (lf 136903762026697) (lf 136903762026697)) (lf 70927023841401)) (node (node (lf 32437673631771) (lf 1144013270727770164) (lf 32437673631771) (lf 32437673631771)) (node (lf 12953526425) (lf 1134993975838244894) (lf 12953526425) (lf 12953526425)) (node (lf 53332555735073) (lf 129756868477016) (lf 53332555735073) (lf 53332555735073)) (lf 3326251)) (node (node (lf 35736342749209) (lf 1144031966183538774) (lf 35736342749209) (lf 35736342749209)) (node (lf 70922862583841) (lf 1144050653250650208) (lf 70922862583841) (lf 70922862583841)) (lf 15906726061) (lf 3285391))) (node (node (node (lf 11208351879) (lf 963877532842246168) (lf 11208351879) (lf 11208351879)) (node (lf 828759099802157192) (lf 109962706092076) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 119311307530389) (lf 1622086) (lf 119311307530389) (lf 119311307530389)) (lf 8523833403)) (node (node (lf 7822230218758660702340) (lf 1116999921246863400) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1369121227842879528) (lf 7379454317788934766616) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 14698569883) (lf 118757993938976) (lf 14698569883) (lf 14698569883)) (lf 17249067201)) (node (node (lf 18143888236565) (lf 963875882702389312) (lf 18143888236565) (lf 18143888236565)) (node (lf 138001260044443) (lf 8486529186987256873000) (lf 138001260044443) (lf 138001260044443)) (node (lf 8634112179769926238370) (lf 9445732883612413182040) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3473723)) (node (node (lf 864779649745649816) (lf 1144039662764933220) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 106115288670369) (lf 6051198663690790535176) (lf 106115288670369) (lf 106115288670369)) (lf 16040911023) (lf 3416479))) (node (node (node (lf 110512261111941) (lf 878297595318222876) (lf 110512261111941) (lf 110512261111941)) (node (lf 26941055131685) (lf 116560715481146) (lf 26941055131685) (lf 26941055131685)) (node (lf 122610110881991) (lf 122060286967896) (lf 122610110881991) (lf 122610110881991)) (lf 14020102025498824900700)) (node (node (lf 7895918115861830975622) (lf 1116999921515298860) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12416622741) (lf 1116976278525444120) (lf 12416622741) (lf 12416622741)) (node (lf 1826911) (lf 118758262374436) (lf 1826911) (lf 1826911)) (lf 3293449)) (node (node (lf 18144022454287) (lf 963880280748900424) (lf 18144022454287) (lf 18144022454287)) (node (lf 16980123805) (lf 1135001672419639340) (lf 16980123805) (lf 16980123805)) (lf 130857387704486) (lf 3260753)) (node (node (lf 88255274378863047984037892) (lf 105563317338136) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8486466154191170060422) (lf 118756785979406) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 130857723101360) (lf 13087522846)))) (node (node (node (node (lf 1138823) (lf 1597536) (lf 1138823) (lf 1138823)) (node (lf 11342766243) (lf 125354795368476) (lf 11342766243) (lf 11342766243)) (node (lf 1794243) (lf 122056126218266) (lf 1794243) (lf 1794243)) (lf 8389566517)) (node (node (lf 783713206178758790) (lf 810734803673841694) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 61026184060943) (lf 139651399532616) (lf 61026184060943) (lf 61026184060943)) (node (lf 53332287332377) (lf 122055320911886) (lf 53332287332377) (lf 53332287332377)) (lf 14093884496544365527102)) (node (node (lf 119309428007061) (lf 900818890849321012) (lf 119309428007061) (lf 119309428007061)) (node (lf 3825639465) (lf 1144000075715575836) (lf 3825639465) (lf 3825639465)) (node (lf 70925010329693) (lf 8781623053369664536624) (lf 70925010329693) (lf 70925010329693)) (lf 3408159)) (node (node (lf 122606218043535) (lf 1135023667417153620) (lf 122606218043535) (lf 122606218043535)) (node (lf 8523341855) (lf 8412679184486756958292) (lf 8523341855) (lf 8523341855)) (lf 15906726059) (lf 3408225))) (node (node (node (lf 11074084997) (lf 783709907374686232) (lf 11074084997) (lf 11074084997)) (node (lf 89462576903014139050622984) (lf 102265856147496) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 14295916691) (lf 1392682) (lf 14295916691) (lf 14295916691)) (lf 13872528070710125068344)) (node (node (lf 99516339626131) (lf 810740301231980584) (lf 99516339626131) (lf 99516339626131)) (node (lf 131404458745999) (lf 136354877866086) (lf 131404458745999) (lf 131404458745999)) (node (lf 1117012018962530504) (lf 120956211920916) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 70927023808577)) (node (node (lf 1270046982769172498) (lf 954865384912748602) (lf 1270046982769172498) (lf 1270046982769172498)) (node (lf 16711622809) (lf 864783493874843688) (lf 16711622809) (lf 16711622809)) (node (lf 70925010280481) (lf 129757136912476) (lf 70925010280481) (lf 70925010280481)) (lf 3244337)) (node (node (lf 53328528777241) (lf 126456924258400) (lf 53328528777241) (lf 53328528777241)) (node (lf 11806492703664705568800) (lf 84671522357256) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 139104127590573) (lf 3252619))) (node (node (node (lf 7305658333200028598407) (lf 1026927927625547800) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1342104577880973346) (lf 125355869110316) (lf 1342104577880973346) (lf 1342104577880973346)) (node (lf 134704738771093) (lf 1818718) (lf 134704738771093) (lf 134704738771093)) (lf 16980598971)) (node (node (lf 2080579607) (lf 1144021519011135528) (lf 2080579607) (lf 2080579607)) (node (lf 11879702701) (lf 8412490000317058220056) (lf 11879702701) (lf 11879702701)) (node (lf 68725987057749) (lf 140748226822176) (lf 68725987057749) (lf 68725987057749)) (lf 17249018049)) (node (node (lf 88521223397525) (lf 1026926277485690944) (lf 88521223397525) (lf 88521223397525)) (node (lf 12953542813) (lf 9372080988917983051816) (lf 12953542813) (lf 12953542813)) (lf 134706081079461) (lf 3408193)) (node (node (lf 2885984291) (lf 1144040758518464614) (lf 2885984291) (lf 2885984291)) (node (lf 1728707) (lf 8117261021547782684680) (lf 1728707) (lf 1728707)) (lf 1144045712696983726) (lf 3383707))) (node (node (node (lf 900812293645844612) (lf 954848892238331932) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1351139265060642858) (lf 136351925076026) (lf 1351139265060642858) (lf 1351139265060642858)) (node (lf 122609976631447) (lf 122060555403356) (lf 122609976631447) (lf 122609976631447)) (lf 16980599005)) (node (node (lf 48929945329673) (lf 810743599766863918) (lf 48929945329673) (lf 48929945329673)) (node (lf 16443154581) (lf 9371657643955939688476) (lf 16443154581) (lf 16443154581)) (node (lf 69825364418591) (lf 7674638261661448142890) (lf 69825364418591) (lf 69825364418591)) (lf 3260687)) (node (node (lf 52228882915343) (lf 1026930679290298440) (lf 52228882915343) (lf 52228882915343)) (node (lf 16979959965) (lf 9298276000423524368428) (lf 16979959965) (lf 16979959965)) (lf 6913040457) (lf 3424597)) (node (node (lf 125905424130211) (lf 10201333784) (lf 125905424130211) (lf 125905424130211)) (node (lf 5436416071) (lf 84672327663636) (lf 5436416071) (lf 5436416071)) (lf 958547) (lf 13087637548)))) (node (node (node (node (lf 1204363) (lf 15436636262) (lf 1204363) (lf 1204363)) (node (lf 11745419427) (lf 92369580261406) (lf 11745419427) (lf 11745419427)) (node (lf 1925259) (lf 96767761055776) (lf 1925259) (lf 1925259)) (lf 16712114405)) (node (node (lf 14161191059) (lf 954849991749959710) (lf 14161191059) (lf 14161191059)) (node (lf 97318524510375) (lf 138552693194836) (lf 97318524510375) (lf 97318524510375)) (node (lf 103972048137830297584173128) (lf 8117261028144852451348) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (lf 140204578824415)) (node (node (lf 119309428007049) (lf 98965375418420) (lf 119309428007049) (lf 119309428007049)) (node (lf 8120705081) (lf 9372062967922403770396) (lf 8120705081) (lf 8120705081)) (node (lf 53332690018337) (lf 122059079008326) (lf 53332690018337) (lf 53332690018337)) (lf 3277089)) (node (node (lf 8191210140627843104918) (lf 117660831187030) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 17114341567) (lf 1026938369496318038) (lf 17114341567) (lf 17114341567)) (lf 15772442795) (lf 3539297))) (node (node (node (lf 4764803079) (lf 878304192119652376) (lf 4764803079) (lf 4764803079)) (node (lf 101716705222821) (lf 11275075624) (lf 101716705222821) (lf 101716705222821)) (node (lf 8043744303020015894674) (lf 122057199960106) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 140754200461528)) (node (node (lf 117108525703317) (lf 878307491728326696) (lf 117108525703317) (lf 117108525703317)) (node (lf 8781505959783715651726) (lf 139654620758136) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1117012018828214424) (lf 8117360110635189665818) (lf 1117012018828214424) (lf 1117012018828214424)) (lf 70926889394241)) (node (node (lf 102814874558611) (lf 107214866743354) (lf 102814874558611) (lf 102814874558611)) (node (lf 1414197357364863018) (lf 7822320299542938452008) (lf 1414197357364863018) (lf 1414197357364863018)) (node (lf 106390194929471083827036192) (lf 8117540284307098763344) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (lf 3506485)) (node (node (lf 10625756967207516225564) (lf 138551552344160) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 106115691323553) (lf 1114120) (lf 106115691323553) (lf 106115691323553)) (lf 201219084509286) (lf 3449251))) (node (node (node (lf 9740205152082650513412) (lf 1116999920173121560) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 129205167055019) (lf 102266258800686) (lf 129205167055019) (lf 129205167055019)) (node (lf 1098997070630109332) (lf 118760544075846) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 16846250171)) (node (node (lf 10671562903) (lf 878307491996762156) (lf 10671562903) (lf 10671562903)) (node (lf 11879686313) (lf 7896161310237346398232) (lf 11879686313) (lf 11879686313)) (node (lf 139103053766869) (lf 8781623044573571514400) (lf 139103053766869) (lf 139103053766869)) (lf 3416479)) (node (node (lf 121506572230805) (lf 1116998270033264704) (lf 121506572230805) (lf 121506572230805)) (node (lf 12550774941) (lf 9371810775139363586092) (lf 12550774941) (lf 12550774941)) (lf 134155788370084) (lf 3162439)) (node (node (lf 11476983971) (lf 1144050657881211000) (lf 11476983971) (lf 11476983971)) (node (lf 1468229559387750471) (lf 108860778528776) (lf 1468229559387750471) (lf 1468229559387750471)) (lf 17248936145) (lf 3539327))) (node (node (node (lf 1171595) (lf 107212853477404) (lf 1171595) (lf 1171595)) (node (lf 130304007577771) (lf 12885688384) (lf 130304007577771) (lf 130304007577771)) (node (lf 999917878962176150) (lf 129757271130206) (lf 999917878962176150) (lf 999917878962176150)) (lf 17249050861)) (node (node (lf 84628054252200188107210760) (lf 954870335063883822) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 466967) (lf 9150341751067296202780) (lf 466967) (lf 466967)) (node (lf 12913288357932668993566) (lf 130853293113386) (lf 12913288357932668993566) (lf 12913288357932668993566)) (lf 3195157)) (node (node (lf 88521357615247) (lf 1135017066589290568) (lf 88521357615247) (lf 88521357615247)) (node (lf 1135012671697289372) (lf 1026926274868412480) (lf 1135012671697289372) (lf 1135012671697289372)) (lf 6912811049) (lf 3424599)) (node (node (lf 125906229469349) (lf 139648178307096) (lf 125906229469349) (lf 125906229469349)) (node (lf 4899528713) (lf 114359142055956) (lf 4899528713) (lf 4899528713)) (lf 2007251) (lf 13087703092))))) (node (node (node (node (node (lf 155655) (lf 13422911560) (lf 155655) (lf 155655)) (node (lf 8412490009117514285188) (lf 98966515908636) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 114912455614601) (lf 90170288537626) (lf 114912455614601) (lf 114912455614601)) (lf 2007157)) (node (node (lf 148437156880390) (lf 1116999920441557020) (lf 148437156880390) (lf 148437156880390)) (node (lf 130304007577765) (lf 139650862661696) (lf 130304007577765) (lf 130304007577765)) (node (lf 53332287348821) (lf 6493947546356924235790) (lf 53332287348821) (lf 53332287348821)) (lf 16980484317)) (node (node (lf 119307817394327) (lf 1035923581135798318) (lf 119307817394327) (lf 119307817394327)) (node (lf 1515671) (lf 9150449837458353291292) (lf 1515671) (lf 1515671)) (node (lf 139652943790294) (lf 129754184122416) (lf 139652943790294) (lf 139652943790294)) (lf 3490073)) (node (node (lf 105014166282383) (lf 963886881576763476) (lf 105014166282383) (lf 105014166282383)) (node (lf 4362592303) (lf 9372081002112122585152) (lf 4362592303) (lf 4362592303)) (lf 1621361843396968520) (lf 3162463))) (node (node (node (lf 1597603) (lf 17046790270) (lf 1597603) (lf 1597603)) (node (lf 8486285992611741450374) (lf 117658348077086) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1712209) (lf 140748226822176) (lf 1712209) (lf 1712209)) (lf 16980549813)) (node (node (lf 1220629) (lf 1116979578335592478) (lf 1220629) (lf 1220629)) (node (lf 131403519221903) (lf 138552827412566) (lf 131403519221903) (lf 131403519221903)) (node (lf 136903762043081) (lf 7674584206371291693076) (lf 136903762043081) (lf 136903762043081)) (lf 1153061708313116862)) (node (node (lf 7969822190145161576584) (lf 1116999922052169780) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12416622745) (lf 783713203023888414) (lf 12416622745) (lf 12416622745)) (node (lf 70925010313305) (lf 140751448047696) (lf 70925010313305) (lf 70925010313305)) (lf 3162411)) (node (node (lf 18144022470681) (lf 1117010368419266646) (lf 18144022470681) (lf 18144022470681)) (node (lf 17114325167) (lf 1117019159478976608) (lf 17114325167) (lf 17114325167)) (lf 68726792429613) (lf 3211631))) (node (node (node (lf 11208302727) (lf 954846693215076376) (lf 11208302727) (lf 11208302727)) (node (lf 828759099802173604) (lf 95669054717996) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 12544308436063486623764) (lf 120958090969136) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 2056315)) (node (node (lf 6641530511650192507012) (lf 92368305651752) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 35737416622125) (lf 6346391613663047041048) (lf 35737416622125) (lf 35737416622125)) (node (lf 14967070931) (lf 90170691190816) (lf 14967070931) (lf 14967070931)) (lf 141304359002305)) (node (node (lf 8043618171440365453450) (lf 900825487919087680) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12550758555) (lf 1026913080728879144) (lf 12550758555) (lf 12550758555)) (node (lf 15772475619) (lf 9445732879214366670928) (lf 15772475619) (lf 15772475619)) (lf 3359035)) (node (node (lf 106113677893785) (lf 1135032459752079460) (lf 106113677893785) (lf 106113677893785)) (node (lf 12953460897) (lf 140746616209416) (lf 12953460897) (lf 12953460897)) (lf 17114718443) (lf 3219847))) (node (node (node (lf 110511187370119) (lf 756690508633669660) (lf 110511187370119) (lf 110511187370119)) (node (lf 8633913990596238000266) (lf 116560312827956) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 12617996333166656897046) (lf 122059750096976) (lf 12617996333166656897046) (lf 12617996333166656897046)) (lf 14020102025499227619436)) (node (node (lf 10671546503) (lf 1026927928967725100) (lf 10671546503) (lf 10671546503)) (node (lf 1387172460663054356) (lf 8412679151501408124952) (lf 1387172460663054356) (lf 1387172460663054356)) (node (lf 138553297944732) (lf 7674638258362913259556) (lf 138553297944732) (lf 138553297944732)) (lf 3178761)) (node (node (lf 14832345237) (lf 1144021520621748288) (lf 14832345237) (lf 14832345237)) (node (lf 16980123829) (lf 9371909854331165917228) (lf 16980123829) (lf 16980123829)) (lf 131407143526599) (lf 3178833)) (node (node (lf 55528357437477) (lf 92369177608216) (lf 55528357437477) (lf 55528357437477)) (node (lf 1035945575462789314) (lf 93468018163726) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 15906513073) (lf 10470121500)))) (node (node (node (node (lf 1204357) (lf 14362435670) (lf 1204357) (lf 1204357)) (node (lf 1368103) (lf 116558702215196) (lf 1368103) (lf 1368103)) (node (lf 114362699792520) (lf 114359544709146) (lf 114362699792520) (lf 114362699792520)) (lf 8121131061)) (node (node (lf 86871016292486) (lf 1144021518205829148) (lf 86871016292486) (lf 86871016292486)) (node (lf 1433647) (lf 126457259802696) (lf 1433647) (lf 1433647)) (node (lf 53332287348761) (lf 96766553096206) (lf 53332287348761) (lf 53332287348761)) (lf 14093889002893577404510)) (node (node (lf 119307817394325) (lf 1135014320159031342) (lf 119307817394325) (lf 119307817394325)) (node (lf 104465954029718) (lf 1026906483659112476) (lf 104465954029718) (lf 104465954029718)) (node (lf 1144036915530088606) (lf 8191291214212866113584) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 3277083)) (node (node (lf 122606218076311) (lf 1026937276360065108) (lf 122606218076311) (lf 122606218076311)) (node (lf 4228341791) (lf 9150611991234194735176) (lf 4228341791) (lf 4228341791)) (lf 16040960235) (lf 3318163))) (node (node (node (lf 2483101701) (lf 756688309610414104) (lf 2483101701) (lf 2483101701)) (node (lf 3288670245) (lf 138549069316126) (lf 3288670245) (lf 3288670245)) (node (lf 5839167571) (lf 118758262374436) (lf 5839167571) (lf 5839167571)) (lf 9298276040562678857908)) (node (node (lf 83418980732527781374738436) (lf 774711504212951080) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 131404458746027) (lf 16643981408) (lf 131404458746027) (lf 131404458746027)) (node (lf 119311307448473) (lf 96766955749396) (lf 119311307448473) (lf 119311307448473)) (lf 70927023841377)) (node (node (lf 32437673615379) (lf 1144021519816441908) (lf 32437673615379) (lf 32437673615379)) (node (lf 16711688377) (lf 1144001175227203614) (lf 16711688377) (lf 16711688377)) (node (lf 70925010313249) (lf 130856380121176) (lf 70925010313249) (lf 70925010313249)) (lf 3457325)) (node (node (lf 53328528793625) (lf 125353654517856) (lf 53328528793625) (lf 53328528793625)) (node (lf 70922862469153) (lf 1144052852273938528) (lf 70922862469153) (lf 70922862469153)) (lf 16980484325) (lf 3309935))) (node (node (node (lf 13355835527) (lf 83572212629528) (lf 13355835527) (lf 13355835527)) (node (lf 1400875) (lf 116559775957036) (lf 1400875) (lf 1400875)) (node (lf 121510330785941) (lf 1704016) (lf 121510330785941) (lf 121510330785941)) (lf 17114833147)) (node (node (lf 7822230220957683957892) (lf 1134999474403246120) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1369129474381430828) (lf 7895963151853741735960) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 16846119067) (lf 120957017227296) (lf 16846119067) (lf 16846119067)) (lf 17249050873)) (node (node (lf 51129505521691) (lf 963877535526600768) (lf 51129505521691) (lf 51129505521691)) (node (lf 1126004372998013082) (lf 9150611973642008690728) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1876069) (lf 8781650099156684619868) (lf 1876069) (lf 1876069)) (lf 3522875)) (node (node (lf 105563922088092) (lf 1117019164512288870) (lf 105563922088092) (lf 105563922088092)) (node (lf 141300197695649) (lf 81372987424776) (lf 141300197695649) (lf 141300197695649)) (lf 17114718383) (lf 3441021))) (node (node (node (lf 110512261243017) (lf 810733704162213916) (lf 110512261243017) (lf 110512261243017)) (node (lf 59926672416811) (lf 117660227125306) (lf 59926672416811) (lf 59926672416811)) (node (lf 122610110881943) (lf 129756868477016) (lf 122610110881943) (lf 122610110881943)) (lf 17249050875)) (node (node (lf 1253401) (lf 1135014320024813612) (lf 1253401) (lf 1253401)) (node (lf 101716973625493) (lf 1143997876692320280) (lf 101716973625493) (lf 101716973625493)) (node (lf 69825498701911) (lf 120957285662756) (lf 69825498701911) (lf 69825498701911)) (lf 3162383)) (node (node (lf 52229017165851) (lf 109960491696200) (lf 52229017165851) (lf 52229017165851)) (node (lf 12148121757) (lf 1144008871808598060) (lf 12148121757) (lf 12148121757)) (lf 127008761233574) (lf 3293521)) (node (node (lf 88255274414891845003001860) (lf 109961363914776) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1035945575395639430) (lf 120955809267726) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 140753461969072) (lf 11275427880)))) (node (node (node (node (lf 1204359) (lf 15301959780) (lf 1204359) (lf 1204359)) (node (lf 11745435815) (lf 136349911810076) (lf 11745435815) (lf 11745435815)) (node (lf 1925315) (lf 140747824168986) (lf 1925315) (lf 1925315)) (lf 7852564533)) (node (node (lf 1812111379) (lf 837756401438113822) (lf 1812111379) (lf 1812111379)) (node (lf 61026049810447) (lf 117661971955796) (lf 61026049810447) (lf 61026049810447)) (node (lf 66526426865689) (lf 130851414065166) (lf 66526426865689) (lf 66526426865689)) (lf 141304358985951)) (node (node (lf 101715631349897) (lf 900827139937992756) (lf 101715631349897) (lf 101715631349897)) (node (lf 3825639449) (lf 8486529180390187106332) (lf 3825639449) (lf 3825639449)) (node (lf 53332690051105) (lf 8191345257408394657840) (lf 53332690051105) (lf 53332690051105)) (lf 3440927)) (node (node (lf 122608365592719) (lf 1144030862913814612) (lf 122608365592719) (lf 122608365592719)) (node (lf 12953575611) (lf 9150548947436481200212) (lf 12953575611) (lf 12953575611)) (lf 16040943843) (lf 3440993))) (node (node (node (lf 11074183301) (lf 878297595049787416) (lf 11074183301) (lf 11074183301)) (node (lf 97318121824421) (lf 109962437656616) (lf 97318121824421) (lf 97318121824421)) (node (lf 14698602707) (lf 108863060230186) (lf 14698602707) (lf 14698602707)) (lf 141303956283609)) (node (node (lf 117108525670547) (lf 878300894658461736) (lf 117108525670547) (lf 117108525670547)) (node (lf 7010555477762724118670) (lf 138553901154406) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 977398781112287384) (lf 6272613645666841002010) (lf 977398781112287384) (lf 977398781112287384)) (lf 70927023611969)) (node (node (lf 87421711769747) (lf 963872584167505978) (lf 87421711769747) (lf 87421711769747)) (node (lf 9150449853405299277976) (lf 9150449844055423057960) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 70925010214945) (lf 140752253354076) (lf 70925010214945) (lf 70925010214945)) (lf 3309873)) (node (node (lf 53330676293661) (lf 136348770959456) (lf 53330676293661) (lf 53330676293661)) (node (lf 12953575601) (lf 90169080578056) (lf 12953575601) (lf 12953575601)) (lf 1135037413930598572) (lf 3375481))) (node (node (node (lf 1122313) (lf 1035911486507892760) (lf 1122313) (lf 1122313)) (node (lf 102816082665643) (lf 136350985551916) (lf 102816082665643) (lf 102816082665643)) (node (lf 134705007206549) (lf 1933420) (lf 134705007206549) (lf 134705007206549)) (lf 17114816747)) (node (node (lf 5838675991) (lf 783720902490964012) (lf 5838675991) (lf 5838675991)) (node (lf 106114751783081) (lf 9150395792063801491480) (lf 106114751783081) (lf 106114751783081)) (node (lf 53332555767837) (lf 7969885240535582031904) (lf 53332555767837) (lf 53332555767837)) (lf 1157564759124410560)) (node (node (lf 10805813403) (lf 1026927930309902400) (lf 10805813403) (lf 10805813403)) (node (lf 16980123835) (lf 864785692898099244) (lf 16980123835) (lf 16980123835)) (lf 134156258156770) (lf 3440961)) (node (node (lf 11208532131) (lf 1135043454868357240) (lf 11208532131) (lf 11208532131)) (node (lf 1859779) (lf 90169080578056) (lf 1859779) (lf 1859779)) (lf 17248936173) (lf 3408255))) (node (node (node (lf 7379454317793297612932) (lf 954870333855924252) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1351139264859291684) (lf 138550948364346) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 118211661586583) (lf 129757136912476) (lf 118211661586583) (lf 118211661586583)) (lf 141304224719069)) (node (node (lf 48930482233353) (lf 864786795295408174) (lf 48930482233353) (lf 48930482233353)) (node (lf 134702322458773) (lf 756690505747988508) (lf 134702322458773) (lf 134702322458773)) (node (lf 1576329145255452758) (lf 7969786166841337839658) (lf 1576329145255452758) (lf 1576329145255452758)) (lf 3293455)) (node (node (lf 86441664369572614550798358) (lf 1035937874786959432) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 864793395117523100) (lf 9372062976718496792620) (lf 864793395117523100) (lf 864793395117523100)) (lf 6913040425) (lf 3490133)) (node (node (lf 125906229436579) (lf 125354526933016) (lf 125906229436579) (lf 125906229436579)) (node (lf 44535120453641) (lf 87970862596116) (lf 44535120453641) (lf 44535120453641)) (lf 1007699) (lf 11678081070)))) (node (node (node (node (lf 1335435) (lf 16644137080) (lf 1335435) (lf 1335435)) (node (lf 15503515811) (lf 102265185058846) (lf 15503515811) (lf 15503515811)) (node (lf 128657491771530) (lf 1310752) (lf 128657491771530) (lf 128657491771530)) (lf 16712114389)) (node (node (lf 10403111059) (lf 963857191004717086) (lf 10403111059) (lf 10403111059)) (node (lf 105015240155307) (lf 139652204838996) (lf 105015240155307) (lf 105015240155307)) (node (lf 103972048137830297584074776) (lf 6051252713483388846100) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 140203773386943)) (node (node (lf 6789122479188201341064) (lf 107214464090164) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 8120639529) (lf 7379454321087469649950) (lf 8120639529) (lf 8120639529)) (node (lf 70925010329681) (lf 130855172161606) (lf 70925010329681) (lf 70925010329681)) (lf 3326241)) (node (node (lf 8191210140627843104910) (lf 1026938372113596502) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12819325103) (lf 1035945568885276758) (lf 12819325103) (lf 12819325103)) (lf 16846250155) (lf 3178857))) (node (node (node (lf 1543626759) (lf 864774700667502616) (lf 1543626759) (lf 1543626759)) (node (lf 97318121808009) (lf 125355600674856) (lf 97318121808009) (lf 97318121808009)) (node (lf 1744981) (lf 140748897910826) (lf 1744981) (lf 1744981)) (lf 140754200461496)) (node (node (lf 99516071190661) (lf 900812293779554344) (lf 99516071190661) (lf 99516071190661)) (node (lf 8781505959783715618958) (lf 139654889193596) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14967087323) (lf 8191147086930162090010) (lf 14967087323) (lf 14967087323)) (lf 70926620958785)) (node (node (lf 120409073901723) (lf 1035930178205564986) (lf 120409073901723) (lf 120409073901723)) (node (lf 1414197357364863002) (lf 900812290893873192) (lf 1414197357364863002) (lf 1414197357364863002)) (node (lf 106390194929469984315408416) (lf 8191327260602071187536) (lf 106390194929469984315408416) (lf 106390194929469984315408416)) (lf 3522869)) (node (node (lf 10625756967207516209176) (lf 139647305891936) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 141300197744801) (lf 118756383326216) (lf 141300197744801) (lf 141300197744801)) (lf 201218077802542) (lf 3473785))) (node (node (node (lf 79791760605869319544422404) (lf 1134990678310223896) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 129205167022243) (lf 109962840309806) (lf 129205167022243) (lf 129205167022243)) (node (lf 1098999269653364884) (lf 120959567364166) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 16846119099)) (node (node (lf 10268893319) (lf 954857688331354156) (lf 10268893319) (lf 10268893319)) (node (lf 12953460909) (lf 954846690329395224) (lf 12953460909) (lf 12953460909)) (node (lf 121510733455517) (lf 8191345248612301635616) (lf 121510733455517) (lf 121510733455517)) (lf 3449251)) (node (node (lf 14832345243) (lf 1116999922857476160) (lf 14832345243) (lf 14832345243)) (node (lf 16980074669) (lf 954857685445673004) (lf 16980074669) (lf 16980074669)) (lf 1099008066820260004) (lf 3227975)) (node (node (lf 15235113123) (lf 1144052853146370172) (lf 15235113123) (lf 15235113123)) (node (lf 1468220762355195910) (lf 114358336749576) (lf 1468220762355195910) (lf 1468220762355195910)) (lf 17248936113) (lf 3309953))) (node (node (node (lf 1269899) (lf 1026906486276390940) (lf 1269899) (lf 1269899)) (node (lf 11611234469) (lf 125357211287616) (lf 11611234469) (lf 11611234469)) (node (lf 972895731106496662) (lf 130856782774366) (lf 972895731106496662) (lf 972895731106496662)) (lf 17249050845)) (node (node (lf 88520954929301) (lf 963865987097739310) (lf 88520954929301) (lf 88520954929301)) (node (lf 516119) (lf 7822194192156302082076) (lf 516119) (lf 516119)) (node (lf 140202699612375) (lf 108863462883376) (lf 140202699612375) (lf 140202699612375)) (lf 3277077)) (node (node (lf 105014166282395) (lf 1135017070347386952) (lf 105014166282395) (lf 105014166282395)) (node (lf 1135009372759752860) (lf 1116998268757999680) (lf 1135009372759752860) (lf 1135009372759752860)) (lf 8121000009) (lf 3490135)) (node (node (lf 125905424130181) (lf 86871887822876) (lf 125905424130181) (lf 125905424130181)) (node (lf 5973352521) (lf 118757188632596) (lf 5973352521) (lf 5973352521)) (lf 2056419) (lf 12483387450))))))
set_option maxRecDepth 524288 in
private def p24929 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x193c35185cb0afa215a44ec755112b1f3439d45b58cb61a92251c307060601fc03e81a5035a066444e42c1842608444c88dd511f508ae18a8231045635bc17442bd857a18fc16082ff06520cd4197831106061fbc25184ad094e261448c894d1096266c30c80ab0d7a1adc0dc89a913560b9c327873b0d461b742e787550b69128e15e863f05820cd419783030fde00540068077112a128c4a6899b12da1af435b89a91356193c35185cb0afa268a44ac63f06520cd400e800d019a225448e8989109e25a44b748958c7e0cd425b8329065e0c1c181807f00fa22a4452891310721adc06a892d1b762252452c00d003a18fc1948335019a0cbc452894b107e251c4b4c0ab179d2296006801d0c7e0ca419a80cd060e0c0c03f807d0d6e25a406a88a5113a36ec4cb4969866a377c2be8842914b035405588a5179e2602452c64f0d461a94282889b0afa172c45248a9803a0034066841b00fe01f46db84e301aa1b7c42380ab12d2258445486b7034614144ef49698d7a13545e88946908f264c35e894a8dbf24a435e8912857b1fbc30e8621057a246449084a70b06245215ec01f0c42003430e82090c3e186c3f7841b003a005436f84a7095601dc27180cd1b9225cc423898d057a25a24b9cca703d2214c4e38973015613545e8c05917a1329e65388530b06210a653c0ab19522f3426a805912f9267e43186af10bd24de654852b194d23fe00f80150d461a942e785cb08de370236fc61d0c3617e43f7899f1352266c35e86af129a26ac1ce85770d46172c4d142c18fde12141818311065e0cd416084ad094625b44a6884b126e266c02c83850d7a1adc0dc89a9135603f432787050d461b7c2e787570b6b376447f42c18fde16d419a832f06220c0c040807f090a0b0442389851296129c4b4898900b21af435b81b91326265c07e864f0e0a0d3c35186df126a173c3ab838511f6376616483b08b6b0ca419a832f06220c0c040807f090a20e44898919094e245448e80590d7a1adc0dc8929125a03f43278701069e1a8c37289110b9e1d041c288f50ac3084418042c1865e0c1418187ef010201f46ec85b5129a24dc2b08211058223fa2dac7ef1bb200341948639065e007c25385b5128e160c4aa8ddb8a8215742ab85b1040516d60068015066a129c03b87ef1bb216d46ef80ab0c32007419480cd06220c1c182830300fe01f401084851bc217fc2b787a303461c1c4b78ddb114137662da801d001a0ca419a80cd060e0c0c03f807d1bb2068c6ee4de18606020403f834f0fde16d46ef80ab0c320c44182807d090a1c1c49d856104222404160c5cd05811c1e0dc80f90dc31c1c17386e10e79377e19a832f060620fc42b8dd7909e36dc35b88630c9e172c35145b5842616d42b08dd7126f0c0c040807f126e0d3c32d865513561ac44d44ddd802a003442b89a3114a02ac253807712ee376e02c8bc89bb300740068329066a033400a8dd910ae268c05584a700ee25dc5e7c059179d376610985b50ac2375c181841b010201fc49b834f0cb6141a6ebc303010201fc253857d12de24cc35b834f0cb626022dac32f129a129c2be89468ac3186419a8639065e0c441c283010e821b9439c82e705ca02ac0f181e503d220cc4298db70b6a15826eac2230b9a15c26e9c61b0c7d37461ce864f1b9f372c3524dcd803a0054237818501d9372e20d807f00fa008400f8015001a142457181c503312f4e31582f897970c043a086e50ea60ec25e4c07f00fa2f245e981751795372642789af123a25bc15ec1e90579371e25585089b8b06642844dc381da0c3a6e0c227061d36fe5fb814f180136f637087069b7714140d14db98cb61812472c8e503ce079449048e591ca07a446c4db7909e217c35e883e9a0f341c3328d049897044c03b49db810230a461982711895275e4eb89db0d6225726dac7d50ef12f5e32786a2857b01645eb42bb85760c2415e4db38b2a36b26d8c10f1b5f058c0e94dad8102076413146ff8f5a1bfa6d5c43108b936a626281429b4f03842adc43108f9152610f85490ad904a62ad85fb0ac10486094830702412cde59d8b350d662cda6d2c6290aad368e198824a9b43049c0c5830e8f4711b41f446db8db61e8a6cfc32f0c8936761e983ea9b370ccc32244ff93b626dc35b895c88c3171c20f843709fe196423e830b0d49116e22d85fd08c136662fc860108b1365e10d857084930924182824c95d30ccc3214ae381ba036c284841b00512b7e56f8ae315d2121c5764d95866a1912572c3350c852b7e56e8ae509122b7a56ec48d09262b726c9c07d012136461118d8f8a8215b26c6c61d0c79362e474857b115d36260748505075211f430086a49aef01f4047809100ea01cc07483a50662357a394c3fd1aed1b6636c872904a5361e02080849b0b00bc118805c9b07163c20f4d81898e18126bfc7c70e5135f60208d7b852a021a6bcc4cb083d35de01e805c9aeb0a4c1294d738c3619026b8c07500e60cc4123475d8f8a1d726b7c3010e721f543a04d6d847e01d26b5c041010d35a63e286ee9acf04141874d658f8a1c2a6b1c70d0f8e1bc2391c7b50e451e663cd87989ac310bc2334d5f84360c3a6aec1f503fe00a26adc21b0ad935662548d549aaf0c4c0f582e49aab038423e4d5380a20fba1d9c31307652b5e189831b15ad) (q (ReplayFast.packedGroup 6 0x1a8c6e685cb0b9e3702392c7250f661efa419c91909c219d43438833105e231c43386bf036a22ec1b38929116920ce41c89211066247442788e110f602a41b5895103663282419c31f0d661afc438836b10d620cc46c81b5125302a4650487180fe01f448988db12ca20fc438860f06be02a40da893105ce326c39d812d0dba226438183a90332034c07c492186ce0dc4488c8db0d7e238241cc41d0042007c135883906ce0d6c48889510d6a26fc302892105f20c0c35185cb02521532490c01f001a081c2a0857b13652446135801f001a1acc35f8965107e24c443881b50c0a244417c82070a8215ec4ac4911810201fc03e8303060e1a8c0cc85cf113223dc0968251196d20e6135801f001a080c47a86bf1242244c1ab883891eb160409489ae90730204359892110722444437892d036a0e7435185cf11ea094460d492183ca1604094887f10a606d40548c9e9233106c27388f9119e0d9438348cf918e1ae44674915923a1ae44944907912a1ee247cc8f913761aec4a848f98d721afc4b047078af6160447c86b9135e1c1c4d948f9938e1c1c4e848e581ba067e1cd81988337066c185819e914b308c423c15118091c1603f87048ef3188c2d785570bfe1a221d6c3a907591d0637187588e0b36fc5fa46df883601fc0b4837309c519562a085568c331ef438243ad80fe01f40748dba80b3016440f42bd814e03e202cc7ef0042005415e846300b208ac1d684ad0c3e0fa448a863f123a0c14197857d1226249435b85710b9624b21d6c22b00b20af423187ef083601fc03e891d075a187431f8303060e0cbc48986df0d6e24b42d7864f0d121a942518dc4875b08ac48e84630042007420d843d083a007c49083ad0c7e0c0c19789130dbe1adc496864f0c0a1a8c2e5854c875b17e430d86df12521abc496839d0d46172c2bb89248583187447d83050c7d08ae31083290c7d016600f82e3001a016431f861d0412187c30d86070bf21fbc15e822b05820eb44c9898d0d5e265c1ce86a30b9615dc4c843ad8fde0af402c863f0c0e187430d861f003e0b8c0068209058208ac20d84e30bf20c54231801d002a121430c89c70d5e272c1ce86a30d4a172c2e78dcb044e0334429830f075a373447282df07a1186620d84e308c612142c18619096625f43578981073a373a30cc1e9062a0b8c00e800d019a0eb44cf839d0d4615dc2b0c5cb10ad0eb606b80ab05d232a439c85150dca241a160c00d05c600744c489af03d2160c4b784b3019a213c0558ca484570c5424282c10ac226244d781e905ca1cec36e87030b0625bc2598db701ae02ac07c80fb075a08aa2b0c2c1062a121435e8847138e07a42b08db70966160c4be456181ae02ac0dc82e911f203e219dc7cd0e050b0620d84e3129625444aa896103d2084e26a8cee80b31fbc18a82e3057a118c20d807f00fa0074006848506060c1c1978639066a016425680cd04260b044a58951107e186405580d70ac224c432a89650676193c35284ed0a1235840cc8779034a1b9438080f88677252c30c89510836020403f84e312c2135464e8cad067608aa32ac39104551586040807f069e195432d89610d5e2592160c4630042007420d843d060e0c0c16080d70ac2262430c80ab114a17fc3a0893b0caa36e44dd86b1137d1d0630c8740914b020403f834f12761d061c2822a8ac3035c1838303062a118c35b87410ac222944cb456181ae1582483c7791ac122a66da87008e831adc3a088a9108e193c4cb48a9862a15823a0c0210d6e007420d843d062a107400f86050a9a1d0428486a5120d1d0635e807f00fa066441184a30dc316bc34444a38836128a160c021003a106c21e841d00fe01f400f8db7109e375c3704213857a118c010801d08360164256843d066a18e4197830706061fbc18a841d00fe01f400f8015090a084c1f788a9058236dc42786e18d6e218c32786050d4a153428485af03321a24251c16509c90b061818315010201fc06b86e113120b0425188470d6e03f44cb87010c9e1b941a78741126a0e1418046e181ae186405586e101f522a64a58951107e10bc30c80ab01ae03ec38087030dca1b743bc87731ac21454222421380b212b419a8639065e0c1c18283030fde0c5417182bd003e003424287070412084c20488a9129620fc4aa86190156035c0f480fb05d223e644a87029153007400682e3019a0c54231841b00fe01f46eb80d71152141c0d188f90d6e241e2b0899691f3106c2318507131226bc4df88a1015607a427a8caa8e0f007c0068dda8427118c00e800d05c603341838303003e08241098dd70e0e22962e5830506061a8c2ff856c8e0f106c03f807d0a0e068c45286b713121c1c45048a5932e22ac383c0ab1791158630c80ab0e0d084e00e800d05c603344a5883f12aa02ac0f48bcc80b30cd4197830506060af423187ef0042005424283e9114a035c109857d00b2256447d858312a9016602c801500420fa4182856111f223ec4d986b713a923ee2a0856e91f3160c4e586b7135d15861828303062a020403f88a9136606e435e80fd13a21c0432786e5069e1a8c3a0893f0b9e0e142b089069153172c2b84213862a020403f894712de1af435b81b912fa2604327834f0d4624cc2e585cf070a25dc47c821305922f2a452c83f1b6e213c42186b710c6) (ReplayFast.packedGroup 6 0x23fe010801f001a00540708ae28eab204c331841b09c6202c26a8d110a6634323a9c07d034a204c331841b00fe200c35e87950eaa06e40db8d0b0dae066c46c87e30fce141c06e84ab0ea6048a478c07f00fa32440b68cba8eaf020403e83990ead233e03f88cf181523a6096833e91b301fc03e88d3860e0c0c0cc486f80fe01f44374897870a0e2c44b85611155233e0a78c468ea701fc03e80dd03320e0c0cd84ed104e02ec32486930ea6230e3ea87d291731fac45ac07f00fa22d465f816d192522d603f807d02de05cc64348a591f22572448c3330c7d220e0ba813090ff0c2c1e843b38c7e0e3205dc07f00fa037405d81990ff60e6c1d9880290df0e6c1e88307033121ae0748867886211fa431c3a5056e0c340cc485780820f8404288538ebe1ed4379482f810201f443547598eb21d6c3e84795834a01fc010801f001a005403e8755033614141d4819915c6204c0dc87e28eab1fac0d888128e8f044c039473b8faa1d1a383c1b110551c160d681b911411c0e1d282b68dbf05d465c46dd858e1fda32ac21b0add0ec63aa83b083d70e640f545398e0a1f9a126c4f51a3907ae10b82d7056d079602c801f001a079419582e106d60d9c0f585eb0bde16bc105885f049907ae0f2836706da0dac02c82e106561c1c00f800d0a721a1c2d785d90416091c126830904360f4436f81190caa1fec40b81eb0ae623a232ac00d003e082c3fd882f126e195443f85731105195605488570ae6214a29cc1e506ce0db41b5805905c20cac383841d0836007c00684850be2109c32a81a50772217c124824b03c6082c10b821b0c46175432786a50d1213b426984e5085612bc43187fb0632183c172873b0dba1c0c3ca8539109e219c05480f890c721ec43785390632183c17288950f29217e205842a8cab01640f282e106ce0dac195841d003e00341e88309073a0e6412385d50416188c32a483388da1422417c9af0ae626ca39fc44b0c091b8631186e08e0f1c1c02c473987360f42383c4ff103d1b7e00e800d021e031a0f2c05903ca13fe1998dd283cb079440f438d8dbe13fa0f2c7071025016602c88130d7e1acc0e3810303ca0e3439c88d30af616044ea89cb0a82188c2d785568e730db4196841b1ba20e7432784a5075a1a8c1e888a509ca176c344438d8dbe22ec327838c838f204c02c81c70e0f1afc40146df91e21ce20e3c1e5020601641b381c7038a0d5c3f38707021e106c25284a909ca1b7c2c288068e0f374446c46df80fe231c46188b511221b7c45c410383ca016447c885f065a0e7439f87071066040c187805910be079447c839d119e0714431841b003e005441748cf83ca1cfc02c87071066040c47c885f073a218c196841b00fe01f400f801503320c3c417c227105e1a9c35185090bfe11b42b54103820e040c382483390f61ae4444470590661c12383c73f00b223e442f839d03ca0cb4467807f00fa071c0b483650206066438388a5883617e435288ff0a111cfe02c841b09c6114448c456187461582371c6e30e7d21c63e68772906701fc452807f106520e641c80fa906705340a98c128f7f05a43f347bb8faa1eda3abc3d1060a0ada2b0c08100fe196c1a741e59026016435c88230ac207941b587f28dbf02b426b812d1939158602c86bf0d66079436f8631003a003424288f911b622ec4b285b3063e193c34483751242189406384b910e20eb40e641e580b2079447885610e73259435f89be8ac301640f288f90dbe158446385810ef226ba372c7570c8f1ef43dd456180b223e432786bf11760e362bd858112b225542e585410ada0c2435141e580b21efc42f89050d7207941b28351106622220f2c85f10c624341ce88cf063e24542b0860f03ca2224172857b06aa1ce44e889430dca172c128838d0e8e1a8c323833c920b01643df885f119e18c44888581120a26bc25c86290e0d244642f836506a220cc43d49058b0a15ec2c0896f136626bc2e5854107c615aa433c0d701aa266c1d688a090bf217c4df86ad1375217e35c86b313bd20ce467808110261ae442f8943036a218c486825110660f1c60d4863810201f416d886a906702041628251186520be00f80150b96173c11345618296233c135801f003a003410180c7122a0dfc4198561072e196c35147bf80b209ac00f800d06da0d9c10187bf105e20ce006801d018e20cc43186b3109e219c48e486390c624b4433c0a903ca2fe2419c87b0d662232417c00d003a031c1ce864f0d4620bc2b0857b0b96220a417c5cb0af624922b0c1e50af62fe405485608f7f003400e80590dbe0db41b380c7105e231c43388b50d6602a44698705073a193c1e187be8dbf106c41984e502ce1b7a46cc8130d66209a36fc0591066106c27184e50dbe0db41ba89108dbf016431888330972106c27184e5003e003413584a30dbe0db4343820311e2236435f8913129622ec41f896503ca02ac1d68c9f11eb06bc44c48d984d6007c006820311b120e66de87c090670164242844b08a611444198165123219d4343883903a523c635986b512a120e602c801f001a0d9c1b583c707720f0c101883911c21acc47886a30b96362a41cc05910721acc46cc8f5118d20e64ed87bf058a20e2435c5cf057520e6040807d0af6160409489c3120a272c2e582ba8f7f007c00a88d30d4a))) (q (ReplayFast.packedGroup 6 0xf3440dc045008e0c3a159c0811035083625f850880f700b407a805a80f301e4005807a840b08340088204812301f402682b30121257621984d092b30634187495589821812386c7c70e1922d62ce88b4927f01f42658193127d253611980609297254c4b386b312bd251e25f84e492870cac0e9493f8286005c047493b8cb21a9249bcb5316921acc5aa4935855a0c3a499c043126300cc038492d8bfe16642b785d492532a1c53e86b31505249621884a108fd248630288d907ae107a48cc69d0a0d1bf600586fc922b10c430249138032081a37ec01904051ba63e386fc80c71ed4374806180c6000403049118c5e1812486c50701d211fa3bec7bd0ef924161eb859d083d24062cf88ff8b3a1812385c70b0f8a1c6247ac0431b2523c625f84e68e3f1d4438f48e5883e23662cc85970c091dce10482ef061d0cee19d8772919f058c27248b9804a107a45ac1df04d1229e34f850a914b107c44ec3d70c0922662cd841e911b0764101486f85de0332431c10b00e5212e1f8842a8e3b1eb438e47278e4e1f14398483f897e142a41ac4bf0d32142a417c07f013636a2415c07d0086023a40dc59b04d1205e0b281d28e1f1eb4387480f983e14cc628466f8cde19e430247d38aa233b21e7c27f03b2081a1dfc3bf079e0c3a3dfc3ab0dad18ee31d84b88e6f1e3c39b45258f7e1f4c28c85251aa11f4e3df8d450a22351a3dfc51b0a62149c6a147bb9abe36723cac595083d1d560c18187061d1d0620c85088e0f171c20f46ef81ca11f22dac3a30b691b1e199824a8d2b275c34a89610d5a259234ac6b50d76277a251c08500b60fae37787c50dcd0eb608781d283cb0c1c18181a2838f23e440f40bb9046071c0f28d0b0176106c40986af104e158441787ff0fee0eb427387e709b2311a1d6c08106d205943f9825119ea14ac67c41c78856208c0f28d0b0176007c00683eb038e217c1958249075a207c256863f0456128c30e820b0516341a305c7b50dd10fae41181e51a16367c1d9c81f075b1ae440941e5879602ee66480218042208c0f2836d017507960f280bb034a24141d680bb034a1b1c0cf88b8875b21bc3f541e583ca1f9c0d5881283cb02ec010836d1045067e20d850b0e0e141a05dc02110460eb40d2807f00fa106c0cd819f0a0e03a40cc83a107060c241d984ed11b210740f28d0b01761214236880307d616e42ea86cf11f6205c41387ff103e182c3268695063a18d4365c7bb0fa50fae03f81a500fa0eb40cd841b033e141c05d846d01d206641848571034a0eb40cf83b3104e1fdc40d85bb1a1102ee0cf81a5075a23640f281a500fe01f420d819b0a0e03a40cc83a1070613b446c88131006209c3ff81b7037219343f387e30d26048c3ee874101750796355838d03ca35ca1d9c07f010201f443143ad833e106c4074103913a0b9a05ec3351ae500861d683eb12a21e541d683eb12a2069405e81030cc6106c03f8021002a01f44df86cb0d62066c46c80dd0332342c283830907650fae0d2810300fe01f41f586cd11ca1b2e1d6841b1142142c45a43eb82060cb40d286ca875b040c0d283ad07d60cb4365c3d1073a1d521f5c1a502060eb468586bd0d5e0fac29a86630836226445288b51b8e23c21f5c07f00fa03744378199075225921d6c103017a198c0d2841b00fe008400a807d075a066c46c80dd03320c2434d839b0a0e0ece36b84ab0bba049c32185fd0bf611fc2b6840707d50eb63f5841b036222d428586cd1005040e1d986cb075a1c14366881307661b2c1d68705073a040c0d28d0b07a21ae429a832f11e2229a365c3b30206198c0d2807f010201f441583a903320c3415b8835109e266c480883f12a2233c43786cb0f7e12444db483f8f2a0eca41ac3b3105606940818663111a212c3ca808100fa0ea403f8199061a0adc41a883f119e21bc36587bf091a216a446c82b0766040c33181a50372223446787bf0a6a126c2478d0b134a1b2c4a647bf810201f43df48cf91b201fc03e819b0d32342c437864511492236040807d075201fc0cc830d056e1fda415c41b0a1222e21d9c103034a106c03f807d0766141c0cd88b5113e228441588ab091e13bc68943b38766069420d8707101f142c45c47bf99ee324414b8d148e0f01fc03e839b01d206621d9c1030cc6069420d807f001a007438288d907661b5c321861f0c42138c06688cf0f7d0ece68586450719040e33181a5083601fc006801d02061c1446c8707101e342c1d9838d0c3e188427180cd119e05a443d86af1119203e331841b0e0e040c38281a500fe01f40cd8507017a1b5c253842a8e0f040c0cf47058e0e2544382884e8e0f203c383883e901f06e447a446f8c3e22420cfc7951005040e0d286631172067c36687531a160cac081419f883601fc03e850b0a0e11bc0cf4755834a106c685886f0a1622d445086af11551d4e1ce86cd07a102f60d2841b00fe01f44098753121a22e405e87e3035e203c3f5839b10de066423786cd0a0d02f645c87531026198c20d80bd0eaa1294271880b09aa34123aac41b1b960e7428340bd917224343a981a5017a1d5245cc1a500fe01f40cd88b8901f01f40d2807f010206bc3f5839b03320da41aa830d01d21fcc3ff82b7101e1fdc247825119ed02f619688ff017a048a486c663120b106c3f384e7119d) (q (ReplayFast.packedGroup 6 0x37c06d802885570aac157830e8edb059472f470f8e1e1db2737c0e5005139b60ef89549cd7159c1f74e698c5a0be2733c0e30051399633b862909d50ace1d283a10565398e3248e1d0cd239863d287d69cbf19fc2754e5d89de358272dc8c30f2539666278e578846315a5eecbdd17be0ff468c4bdd87ea10045ee4e4f87fe393a72ac6e30fa1394e39d87c89ca300ec02e4ba18022099a5cbc037018d2e4e04c80c695bf12b432148839ac6220a3bacadf0eea2e4c247848b17352e4e5cb849517411dd624b877509222e4a727c3f51a3539360c9882a9c97013c3d147c580920fa2129c26f05220b3c39987311afe35a43e282529133020444c4de5852a3792724c419027e09a2723c68d09f5391623283df80820f7a721c59504cd3906203842a9c7f0f2c0e94e3d8316074271dc10d079a074a71cc17d011d0bb617680c69c6f008c1334e3581360d1c0a34e33881201dc25583e89c6308ac1014ae9895a2ba2717c5cd1c5b088c2b6479d81fa14f4384879c9c57132c0a24e298052087418746538862129423f46518ca2194c20f439387261a42713c00b0032082a712c2b5030e024a711c64d067d388630984db0cd1387e0278d929c3b19243484b918d620e2e1c583b4971f1c1c3514b8d892618d25a1c0ab01f12d065c68b45168615cc5a04b8d971e16042bd8b8c971f2e442bb8b8e87130e24372c6bb063a18d437283b49c37193c3524e19897e107a70bc3a90d5137ae3a0850707521a8a482cdeb120938560c481d09c27056426284e480b700b402d41078236041c1874ad795ae1b9a708c189011d383e30185a09c1b1be43b84e0b897e141a704c67b09c5381e3af876a9c0b0b340448e039ad21cc2472c3d311c9380626581a0994b166c6524dff92d206560ca808e9bfb13242cf841e9bf710240394df98df235e26d0c0f71b4137de14a808884a709bc129479b809236743cd83e89beb01241e984090f4537ce045828f04c937c614b8d6a9bdf139c27286250ca21812437c09710dd196e32d83a30d4537b626281a11bd70e840a34de98f4a199a6f3c03d005a0ff44d98b5300b537960b680891bc716fc6f0c7af0ded377e0b687cc8e3b1c740444da1807636826edc04312d208ec6ed4ddd861e376e08889329bb303a42404dd7823a042418748a58ce232dc4524969811e25a46c94dd1887a18126e7c44f196d3736089840c9b97010c4984935855224d26e4c195032e0c3a4b4c3a512d1371e01a80431ad937160ae809b028d370625f84e29b7f11cc21e4dbb83ee00a26dbc303033921be0b78130822b04544374db388e20c3a4acc04b009a0c3a0c8c19112b136a600c82089aef11046bb4da787a6360a6d0c1730a3a35e40dd871d8e3a1bd2625c0331895362e029830e815f025c0574d7982e602126bbc0f3015d35be235843c9acf076413c82069aaf0a5c0444d538b1e351603f8d789a87077c2a64d1d84621ca202dc0f100b5345610b82b89a27098c13382171a230e7c15f4d078522021a67cc6210652190267bc46507b933d6195824699db05d40444cc983e600a265fc0c70c5a032265dc189105532e6048875510550f762b283dc996f164c2c88604995b077c2ae4cab88ca0f7a654c01900e1329e4aa86050b26107a652c2b104d1327e2db867b0bdd034601182068197034400780ca992715542a98c92993b13343024c9b85622602649c95509ce1394338873e992305d40424c878746196c3544c1b852235aa602c04f0542364a5fcc08f00960c3a5e8c1171acd2f3e23c80ec979b07641334bcb89f22f263c5876083cf162c0f3858696a71d743734ae3886a029234cc6990a0d2b7618780e781c6039c0144ad79ad20212541c70f0dea02124efc0970261276e314845e93af075412949d5930a0fa21f3c46d07cd274608c80789397206c03849c7807635ea4e1c15512091f760eb80288e9f1d3c3ee496f806e25ba4d9c56507c126be1f0896d8b7e25863d78762926300d411f8070920b026c0a143bd877a25823efc10b12611f561538d928f9b00ec04247cb81fe043418747c7809e02523e2c009011508ee11d8243061d1ef6027808e8f6b35a404347b3810201241e9896c8f5b03746d0479b808635da3cac0810f291dd624d8adc8eb70204482474f8eb61d3a384c75b0e111d0e3de87428ea31ef43ba472d8ea21cb2388c7510e211be63a886f88e431f1c390477f8f361dfa3bbc79b0eed1cbe3d9872e8f4b1f343e547498f9a1d22389c7d50e251e3e3c787de8f0b1eb43c247a18f6a1e823c1c7b50f051d7e3da875e8f0f1f143d247458f8a1e1a180c74506011d0e3a18300935301fc03e819a934b1b546cf46ef88721bba4d1c1071b99267e03f8da8828b01fc0a2414180fe05020a3c07f028d052603f814884cf02041334261810209821f7c3d307dd0f9e1e983e6812b01f404a499787a6354a4c8c31d15ad0996040826484d3020413442638102098a0a1c07f028510f61ea843c8c2f185c6ab43ed87a60fb21f4c3d307d115361eb854c812701f4049408f80fa023a45ac0811169263636784fe912f0e2444b40598d5601624c2c4a51b4d26061408db292fb17044bbc4fb0f561e2e3d6878a92e709e46d6496f861e043417780c692ab130c4aa496d806a0764014496985460c3a3d7c78f0f5d259634685c092c3) (ReplayFast.packedGroup 6 0x8c1014e8584fe3a127c9c2f11ce90ad615a87c69f230ac447a4f6d83263db40a445c1852617027c7c4c509d10bbe17782029f1b05bc27c4f8b8136056c5cb4f5d89963d727c4cdef083d3cbe3de8f2f1c3d3e1e14985be9f0b3e0c272868512a93e0e27384eb08a225526e2c4c51b893e06021804f082136ee1008dba81a3003c0684d9180fa0f4c02787bd1c3e107c6c8850107dd3dfe0a480a3196d065602581949efb0f4c20788089ef70f1c1c04f79809a25a27bbc2a501253a5602787bd030625a2733ce950b6d376e21884589b9b0a940c380948487090c03c4ce38a2614ac671479b8486387c1528f4d1bb5090e70f82a50f7a010c121879b00da36741f480e91abd1e6e1218e1f054a0a8c3de83d30faa010c3cd8f5707de15247334933808600cc4998dcd00e93dd611e8f5e9bff010c6ff4f7381c603745cb4f718a4214dc6a84f6f8326023a0acc15902fa267c7b6c017011d3dae12080709ed3026c0ad803705e2033a7b3c4cf193938de2ca8e369d0b00dc1788e849ecb10642db477182fe1f744b7472d8e5a1dc27b1c18901253d86009802704053d7e17582049ebb026c0a44f5b8bf217fc2ae4f599eae0fba5fcc75517f13d5e074830e9eab0de409c83809ea705843e581c89ea31a1c0b288f09e9f1e1c3b34e67808601f411d806d1ccd3d3608089329e9703740914f3985e20812780c0e51e711d663588758876b1aec1da4e33809238ca1c4c609071122260a588889cbb36347804bcf890e39725c6c60d1719152e0288bce84bf152c12f4f3385063cca788c4871e213c2e18c8f0a9d5700d47554efb87223bea74bc27f1d2d2b7e30f8ade9c470e447114d6f898e35ba74dc5951d35350e2ce8d42855f0c9c157465381c2194a7a4c61d1121358e6b181349e8f2af454386bb157d3d1602484071ad93d0e06e81a09e8313140ac84e69e7f0e6415f4f3d86460f4212fc65d04be168271bc3471c6e050279dc5151c8d3ce6070847108ee32fa79bc62b0aad1e8e1e987a29e1300d47844dfd810237f2625c40918953ac601b8eb0905f05744174f358d0e3b946e0819c9dcb13140af84e88683055c1a1817f028106060c08ee4853f09ec1a0829f04c13b962658ee49e6716541a082649e63147423284f890c700cc4314d6d806a35b2797c3a505713cb608c840c9e5714cc0ddc0f303753ca629984289e4f02cc0144f25807635e2791c75b0c093c8620f889d87aa2272437c14d10dd3c7e2cd8264815f03c40a680ae9e3b27d42488aa09e37187c31e4f198b2a098a78bc3fd13651f5602187d48d230e44326833d0e9e1a4278ac09b02811f761e980530fb92e4607084a50245174e2e9841e8eb319243ac8b909e27192c3344f1189e23582787c5a70ccd3c36304863495d3187c57443b5863a182432583b50eb31d643334f0b8c1e0b92745c60f1d153c2611f82069e0f186c31e4f058c921a4a781c39f069d3c0600f800d19f2366c10441bd829e06f23a1c7a50f71083e10787428dcb18243724eff874e386a77ec67f09cd3bee32686929df318b46d54ef7864a18ac0fe82f8911322244dd84db1311264e0a88c109113222426b84d91325222643a84d51111227e27784f3113d3bd640a881300513bce53e89a5155d3bc63198aae9dd33ba4545474780661d1a777c223057d3bb634d818b0a153bae6be804110a626ca774c57f155d3b9e37c87909dcb055c0a14ee39b2a01c2770c0891c060b3a76fc2f1172d3b7601a82eb0482080a76dc1d51ae93b6634286049daf131c2834e3582b638d276ac9c7052a3b42769c2911a0e3b4670182cc9d9f0a441664ecd882e1752725c3d31c9525b62b2829312d93b2e36981d293bf05344ef46d983aa0b3436c87328b87013c2e14ec19d82021a764c46d1c153b1e02480749d8b01044d94ec3882e00a20b8c2a71c3d00fe01f8171010932fe65f84590191244e00589129d831bdc3d785c09d7f00642a48d9c87c30ff42b283e11d7b1d8c3d785bc9a3b00bc68e496d92da0f8275dc0351acd3ae62df87b18e5a1ec275bc4071d6b01246ce4b538a8215aa40bc441173513ee37a878b09f51ca601e83fd0e522d4c4d9471d878e205a0dec16d0e3a06f2759c09f02f6050a758c2f104053abe13f8dac9d5b05841e583809d5708e40eb82029d530a2c2ca8e969d4f15542a9860492fb023c6c9816b051e25f22e1c76f0ece1ebc3a284fb09ee05ac231809507de0a3c2b185c29d4b0f2c1e385ee9d470c9c06081249d4300dc17882090046075c4b74e9f868e099245cc07f099e0d2c45c4e9d8232074274dc28117993a66103820503b60bcc3024df99c8a01046fc87648263053c0984e9783b20d1c1334e95883216ac2744e93880a10aa1f0c03d07c106fe1d78535037d3a460ec8260877f023c0e8804b009a0efa747c0ef03a53a36051843c968706243de45f5897e3822224c4bf0f29110e22485f508850c5e18b8b429ac303646b04e8b863218d26c5c0511b153a2606e85089d0f14c42144e8583b2082a741c42f08893a061e9841e9cff013c1f44e7d81c211fa73dc03d195522e645c8146920f285c507848914210ba648382e89cf3008c1044da99b5201c273bc1750f9939d60b380ca9ce70ea43534ad7890a11f43ba405d80762b5c02e4e7182ca0df2734c0dd03450abe0608e6881b7)))) (q (q (ReplayFast.packedGroup 6 0x1f562108cb488d711ac6f547a98262307c5de87a79bce2fea3d0c03d1e2d1e6e6e08d6f1db11cae2328e7b0d1a13de3b0878b09ed1c4626581930285162e017858a8d4f026c7d3458b84621ca224fc42518a5090e2128d28826304c43ea8c588263090c0988dcb020a010c7b589688487090c2c58131093e109c6e58c5716e22dcc47a458b8846127e60f81310486127c6278f451899127e0988dc707e2127c47a882b051e05ac5fd8c511792159462a85bf1c9a1e9c606870d13bd127e09880431266313a1e0ccb720210a9636d858a85471c4443741318faa04c462c423b8a3a08ea098c131048723d415182a505b2377211dc465173d04c602181311b9a090c47a882b0546060c5e8823b00f2101c62680430262373412188f5054620ac0c1823b16c232ec5e88079080e37643ea857118a231542b284651545090e0988243189e10848028c52848704c462784231976010c62a8c5118ae14644be868d03cf179462d413182622b542f38c56826330ac09881e71c3e31320f3c131183e0a8c15281e71bae090c62641e7854a0a8c150828f0262313c24f826b15aa010c3ea807d0d4e06547b78dff011e08ec6268c5117f6315c2f28c0d07fe14cc0798c5b029a18cc0f385631b3a1cac1e0807108b6314c19a881683cf16fc0f387a10f511cae6ce83c100d605a456246a7854a313c56a87d518a22fec62b8c550a6603cc2f28c5b0d4e18cc3468bad1b2a2bba098c8f515aa127c62783f50aca09ac021828f05420a8c152872b1bae2fec60f8c570b7e1e9c3d4870d0ebe26cc0038b8918aa06547b7808f047630340b5807902621e6c6294b898e1a10844378c530f0740d4606472b851e313c1fa85650e56309461085bf0f521e840f386330bca309a395c3d90faa0a8c2b88c4f07ea1594628840d0a662e22388cf8d0e221e42391c3f919ed127e61580310086313c7988c051c3e2fec60f8c351e9a07543958eb90e461e0c2b18d9d07de0fc4204846318a214cc079849f0ae615ec0f64f31808631342b28d931d730a3c75c8f4c979311947988bc907b9275e75c89d68b130fd42c44ad595aa23d4150901b985609c61388c3495ab2b5416c88f495ab2b547bac423189d2b5647a82a3054a2d847208ad496c3102c80d4ad591ea30ac3ea82a30ae2168c0948c51207a17a416a85511eea2b545b48f1b092a2d8281ec82b1e960cd447a8c2b0faa0a8c2b885a302520b547bac55116613d5607084809e9b0a3c15089d7186900c65fd803118553cd62b285be9b23146c4be4b7385460a946eb4b71850e371c2068e1f05460a946c842438812090a598cb71166215ec5b94ddd9e9a37726c8cdcb081a3cd40ca8dcb0faa10340918f750b52364279ac7bd01ba06747aa830e8f37010c0478193032a1e6c2f287d500fa12fc1e0903d1e6a01c425080130a0e107c2c986a287831a1c25f840d07a6107c2c885930ada0d3c1f7847309c611743168f5707820de27aacf7505d60cb42d78f54a07b010c08484af1e6a023a81dcbd306f140e606e819ca06f11f4301856ca06b1a1c7fc50338cfe3fe276cc6751db13dc62968f70a06309ec131502f82c240b61788376a057113c04e80c8a05305843438fee98970124625477182c61dc2700ce01028d409e1b780cc906712fc4195025847a08dc187502388a6397a810c45309c9407e024840707d1407618683050245406e6eb8078a033028c0a350179c52088418748ff898a05941a38e71028e19d43428023014623fc13340778092102403b88910979233e25f88ce9747119428d868d17454056263850ea02705b409850118d0e16da807c1751c8d399e3438e669267102c6b6479b8f3624ca763c4071d8d1dce01b801900961dca4e1c03705e2270c758802303b63694067500d81ba047a796c68b12521ad435b8aae9c2b01c47968074879b3d8c1528e11009a041c5fc83cd1c290ec644a83b093a308fc4e8500b8f5e0a3c4b2500980920fb2803c6230d113aee11f8ebaa00b046438e50039b1611e41f744a38076128a800cde112c93ffe13c82668ee31314759877093870a1479c477182c600dc03f84c51386026c3b84ffd83a603740e74ae58c3e12c45724ffb9ece05226d7c10b1b5d1cfe228873e9ff313140af84e69f170bc47c54f8f82ba3e3a750c1611d413fde0218f6b19713fd60b384ea9fe70d1c6e24e5f82ce397a7f8c39f04ae0ae27f7c45309d53fb60b284e69fd7043c0b184eb039a0d9c0654115806e04527f4c2330e51396e3498e5b0a753f9e0b284ea9fcb05f47ec4fe386460c3a7f0c53708513f7e70f82231e5d3f7604e84589fb712fc4534fd99d2e0d1c0ab8419028916262b285889faf0d4c1ae81d29fab095c1464fd3886a11727b5c035022e3daa7e8c217048d3f3e0b5882e9f9b008c5cb4fc7889a3f1a7e5c4531f253f262b483ee9f8f02746b74fc19f82104a7e2c1db0a993f0e1f784631f193f0623683ee9f7f1a743304fbd8412008c0674fbb83b209fc175820a9f730dbc1044fb7894e1b5a7dac30b061a0ae27d9c3850dc93ec604f80289f5f15947c34fad848208e41874fab8562364a7d4c4570c093e9e0ad81469f4b03741874f9f83b23e7a7d1c3a106f53e86014809912693e7e13f8eb09f3b059c2724f9b873e0ae27ccc0e90ab53e5e28286d685df00d412082ee9f2b) (q (ReplayFast.packedGroup 6 0x7141e581191d4a37ec2db842b083a10642c88593080e2e3c285856b162e2be454e8d491932345c69d905f1a9d264e5ff899318d5390e72182baa103105c2db507f80fa38a46c9507d9eca142a7aac36706c60c9c7aa82af018208e408f81251cb712bc72d4f5586c60d9458cce671632314a72dc5b70856163c7524b1986ca0d9c6f483671539202e77a881f0926202a58bc4ed1eaa1f7257ec64909e60e5472d48e9871e23a257dc4f3072a3c1257ccaf915fa2c6257ccb1715f215cc57d4b178af6160458b507b941e183450b4bdb98ee2f6c61d50799432286c3568a16a0ef0b145004fc991863bea793c31f1719352e2498a169987285450b8581140129365268a570afe2952587c049081201d257bc42518ad2bce50989ff09e6286a554cb11161e160457b4a9d82962bcc54e4a31998618cc6624a278d72352a3eec7dd155228c42778a26955313c42798aa89c3b07141cd819c95c70e641108fe28a9b2b8c2a64b41838a2d02700c88510ea3142589cb1116261ab458a4d6180a63f2243ac875092621ea5d8c1d7040d2d4636a822a969b13d46b047dd95662a8427a8a288adb1f742b64b4187362d02392c39d1fc508d618f82350e4a18d2111c39904463f8a5a0cb0b03312c365868b40963715a4580840e961b2c342ba85830afe2d42586cb0d0af215f45a74b0d969a16145d84afd963615dc57e4b0b9c02050210fc21f044a086257ac04d1b252bce26d84d915312bc65788af3161613d458a4af389e613c45864af195e62bc42778af49bf701340474de9953a284c26a8a0e953b286454e84d715612c0e24f8c569603089c2b48e1495ff2c0458184d515fd35666ac8d9d0905086605f8f26842b086410a47d78c960e4470e86910fae09bc6f44d659c5a0fba38cc049023237ea0ddcd650e3206ea83ac5cf057141ce2cc841ea013118c2b19008919f114c467507182e637da837c06f06620b641254215842a00a2836cda50c061172835c6570d4141a60b38e66893b119428d849ca0cf085c15f4d8380fa360a674c69b074a142a240c7bd011e012c2404bdb8b2a09925eccbdb19d208cc5ec4bdb845e08c45ed4961852e2582832c3d30821414e30185ff09a1410e29785350a4635227f5c6030bf61162669ccd30aa2331a52ec385070e2972790c6ef00520f9407584809ca717a43224e0782ea0172338c6710b561a047904b67830a062c7d6499b8312065404988ab133611fa5b2ce07085111462288dc0964b01e403a80471bad26ae21a8433028d266e30084c720a6142a455c5090a1a1324829466d8c52117c3018da48cd7192c3338e53067d17ce10b9042871719ac2f9866c82070c4c081838a913f227c4df899b09ea228244fc89f135613c44554ae389da14945714b2196422d9459184f516dd2c865b38b2109de2c925b3c4f109e62d9a152c2a50ec534fe35a8d3e93bf10044ef4e3788a63faa671c2831c6d14b62968ce2876b0e141da4edb84da3b6a09bc553026d37361978dcc920b026c4824d29872234a27ffc1d91ffd3f6e0c58fda8f77362c3dd4def883237ba831c657083d41862e585069bc7271c14a8de28ddb1b6c37640638de608cc031505f87f23baa82ec0f11f41416e0be87bc8e8f10243a35059812238945fc4e4b880a392a0edc0011a0d04de0ed8567026d267e13981ec813f014404f83e901d2267a5e6c27f1799415e1928754a0ab042c0b081c890a7214c1ef49619d8a258479a4bcb82ea2f2a7dccfb9040d414e2e783a70d4541461c0825706f5413e007801700e9004600c801100e94136629844117f5412e1cc83a503a1412615d839f04cd411e3018d54a08b0e9415f5043874a3d5a820c6af16fd40fe626804117d540f662b8c411fdf09cc6154fd198ae3ec62a88c2a9da33b440434fa785b23f420ddc51d03753e860b984a29edb014c2a34e738a461a345148e7315653d361e181d2958713140ae84e48ba3174411185469367133c4d9470b82de2b0c385886e9e63120c25c4db19b62058c5e483671fdd38264aa8e089e5701242a08d9c9e2f3b04236868b1c153af62658eb980fe3a02167c737059d15662ca859d0ab139ee30f86429c9b064c2854e0f8a6a298a6ffc3af04a5379e02180949bbb01f40ec8fa0979711945e583de9b9b1b5431f4dcb8c7a19142fd83050ad9350601b82f10415037e06e80df011d2b8e5718d4b0a2635026e3c52515422abc2448a989a7f1ab45424d3d9e5a2aca571c5150a3e34f22a6c5251a9a34fc2958d48826f16442a640b781c604dc05b8ae290d712fc34c886b1069365e6bd8d759c1a10a26b7cd93074a023a694c64d067933de01a8207064a3eb440d8fb081cb10e407280a497c3013c6ce4bc982c6043c22980ca973f1a1c7f34b898b1e38625b9c4011b092dc66ba82930e4f1c9c1664b6185160de2034c06900ca00a2561c14d1e55069e56181af034e2c12561cad903562b0a5a9c4cb1ed92bbe30a8f1295ab032419380ce93bf0ffc5f049b381360d2c7d3497d88fa1804707496981d211f22a3c5470ad924ce1d487c6902f054c6294533983e04c42998bbc8f53365c5a98549040d14ce62787a900fa395c1fb87a10ebe10843b58c53085214cc2908c51102e315247ac42118a522962b287a10d1a3af212fc02704be107a40bc4bf08a63f1c6e086811149) (ReplayFast.packedGroup 6 0xe646248265940a41dc5014211864e14e4193819f05e2048c24281e30df6015c0f0836306ca0d9c108423582621a4c1e84211940a280450c907b142e284c50182c504221ae411a419f80aa18ac2ae835106c6015431583270a7209941b28bd3022602cc05f82af0df60d9c30183d70bfe15042a281910cd6135c1ce83b7033e012473e850d09d61c541f2419f86ca0d9c27581e100523804444819f1ab2227c63a44d79fc6206c11342658ab209921f2c4eb09ae0f9463a4715953a119a37dc055064e07f417083d10612091a316c6ad1489169e79988b50abd14e61cc82db07a1119e6188c4704da30ea1f2c4ed16420b8e1ce86a485a7307c40b8bfa8433211c6098c01029a308a0f0c0550c563732058c6591b0101966068c5302a22fea02ac327144e030402a84b102460f2c67c4055944e03041578363064e01541e3811f024600d411f84af1469015651380c100aa0d8c1b2835106ce0c9c05880651d46047c24284af094a06940e283cb03c105de06c84f102ed07860f08219156229dc5178aa7055713c4096838f01b205de0bb87170e2a1df43a484670bee23a210cc4d91dd22aaa0f0ca151406286450b8a130b4e1ae4641406581620d941b18a27055e0304316821906ce0c9c10f83e5024612bc586853900ca10d422f406580ca07cc01a81e11dea1fa426c8824843f00d410f40b194720d8c10c83ab01de311c0588a5514ae0aac11482d30e6a182c2bf8a4d00c201bc5e042ab86c6088e52b8a550b0228ca058c21900aa31dc058826f187502c610c8a270c5a0abc21f836306ca0d4419380ef05c63a445e6839904462b8c49a82ab0b3a167c7f18bef18f2181410b89ab08620f3c60983ef0056025c62f80b11afa35a437d4a39944e030410c8c008d4f1ae452941919e2a1a9c5a08191082a28e2423caff108e2fda57fc153029e2fd2513c36506ce2a7410c8c528f932a7463b469387360e646f3441d9ef22d02130ca5114b229245298b510d26296c3e484ef1f91088620e81dd0442098226bcaff144e135c5b64a2789b613645af49ff94b2295c54e8a5313fe289a5a8c6b90d5e2dda58cc6a71366327220ec1dd083a099a26bc4d716c527fe5298a570926293a349ca591492295c3048f12883b1074761466b8736066409883d0887b131426080a484e330ac1388c56843301541b28367064e13ac06082191d46047c25783cb078e10ac2f8421986ca0d9c27582af06c600d410c821f84722ec210cc3e506ca0d9c27582af006a03041b183270246112c10c841b082a131426180a503c23a6210cc36506ce139a0f0c03500ca332202ac36306ca0d9c7b284e700aa0d9c1a8836506c6087c7b2814507363f8a02ac32706ce0d441b28363043e1c9402a83e51eca19ac0f089ff15e628645048a151406286c509864b071e18443578f0f1cc21a4a0f0c36706c6087c39283271eca01541f2866b1a76420421e885f1fc616dc215812307323ccc2c8806705e2078410c466b87363d5c283819c887b0d9c1a8836506c6087c392805516a2168c83e866b1fc60eec1db854d022610f403784a91d4a1f7460a466b8cd628a41c78a708cd728a45588aaf14e22acc09686090d5a19aa21ec36706c62d4402a832706a20d9410f83e502463d940a28d3b210210f401a8b0d00ca07cc01480e5014a10d425a4b0d806a28d64898074887b0c9c157824716310f961dc8bd080ab087c02a83b91fc509166618bda80ab087c1b38363064e047c17880550b6e16442ca81e080ab087c193811f05e228d4122836706c634ec840821906a2030417a80b3024e1c945a88bd51eca0e6c1dd83e5073201521f2cf650bb216dc2a38cb7161a12a421e40558bde024c2c780550baa19841f285671ba12f5610f8fe2946b087c1db8fe2843f0d8c193821f078e28d417881d71e12047a58cca9d1d4a304a51ac36306ca0abc58c421f9eaa0d9c1b1908106ca0d441938b51043e396c7338bd5017e02cc1788a35168228e60268c98946b168c54e8bd91402290c51c8a41147a28d450e860d0d720e3c096866a997b2eec1188c2897ab399c7b2811f038a0f2c0a28ea517aa2a7654e8de897ab2f546628cbd0466290c52086b914793a965ed8cc31c8628042c08a149cb7087c1b38363064e03047518e5b023d087e7aa8363043e0abc0eb8035040d087e1b38363043e163c2db4e4398f605446014cc39986353c0968a130d7228626a7ca770d7229c2661ca290d7228ba5edca1714ea04b45164b1794260e4635c8a16843f0d8c1b28309064e206c1b38b511eaa42042d18351162e0f443a986ab043e044c5ed8d930446330c5d88c9905f217f430380a502560e4454e8d4f07162adc55d857b1485353e3e787c90c8e1cec6a78e23157a2acc5228f27153d353e53a8a3514da3c9c53843919432282450d83910cd5330e0358b0c97b7087c089832706ce0d8c1b28f5506122d4458b87531cce206c2d183511a9e003c01a806b16820be425a907d0bfa35641118cc3153a29346238c3104da2f6a6a7c21f02260d9c1b1832706120d947aa8b51162e1d4c733881b06a22ec403a82f9081212a42fd856b1a9e008c72182269a9f2d0483e87dd15f22a7463a421f86ce0d8c19383651eaa2d4458b8e671a764204091821f15f22a746294d3b883a16da64cc30920fd2c5e73383092102))) (q (q (ReplayFast.packedGroup 6 0x1b1c7984a098aca2072502c6230aad280e00983d5004a042c65f49ff80fa1324839483981ae0c8424888390c6921fe183887e82a3303c5fe815118c9275e03f84c51b4d031627180c509cd25a60658fdd018d25667a48e309243028c75348eb98a623a62108c4e8da31b441c748df898e3a9a45ac4c91d4d22a668486e5192d1d2e198874a85ff13bc4618db51e0a0bfc5e7489f86560b843a948898d5a1924710488383b209fc76e44478c5241b2008c241006a01e40088327040510be2658e4c871710cc22c433b87360e6404940fb885e03ec19d844685cb182435c863485af0e6416b83d081b70e2c72a82e480d30cc406d80690249211e30e8dcc902f00ec769480b8c3e0e3a3edd063171d1f4600e800d018d1f3e4ac80948f932fec60f814d18191dfe6fe8f228efb037470e4777889e115c49046fb84da30d2372c291052a33f225dc6fb0dc911be25b846f09751d4633e82f105163ab23a5c21705cd0f0614583c08e9310242b38eb48ae32ac455786bb14f91276319849c844b15c46ea82251b251d0e5fc81071e991cf63468a448e573e0c7c2844b1db11c9e4aa8f888e4b1a1c33f85ea8e2f2eb45d786bb17011c5635c84d515dd1bee37d8b5b0d5a2d6237dc6b50d622dd2372cb7916ba1aec5bb40c9a04e0322371c28b1a811a9e339868311391a4e0ee82a91e31129613684a48cd708b401784668cd30c24181824a8a0314044b4464181c235620d7c495035d0e1e1c386e48c27055c671460d82ea358c73b45f7910639da249c4931ca1169e2cf83491799156604e803702ce0bc422780ce8a8b131c20f45419ade0ae227ac34704ce077c58c44f189e22c1c58486b3160913c62788b1d0d6e2c42278c6b50d7e2c5226cc2331da9135e6b7819c8963014c2b48d9c894b0a4c4eb449387d6021a244c7271db5119e01d8e5107d635ea222c0db0245110e02484091ad910761ff842887f700dc6ee41af89aa06bc3578afc833f136424980ad033d0e560e28f4a871f0cbc31f433f873a24ea18bc2f1006e3ef217cc3a515b90b9e1d28fa4855718541724269895a3c6a130c61f066a12c432042578992141a07ec0d701f9091627a8395169a3c143bf87da846b188419482f881d703ac737422184ae0d3a107c49501aa06bc18b40fb81ae122c07d41e181ae10bc0558469115203ea0cfc61305ce1cf437187770fa211142fb86688323146c1fd872a82ef09a414640c1831220fa05fcb37126e1ac435d86bd175902ce14a8ed080cf14ac2978cca80ab067c03381e106ca0d441b3832701b2047c05f80c1016601541e483b7153a06447f1841d1826091463d412d955e2ac43568ab280ab0d8c1b28067064e036408f80bf05e202cc06080a7024e12140cf81e100aa0d441b38a9d025a119c5278a591492295c0bb860d1e261f3c3a88442825b18ac1b1835104423f8c1cc85a681b30f2c1dc83c7033e019c0f0836306ca0d441b3832701b23a8c09280bf01660bc44ff8a9d08ce08847f140d9838a067c0f08055064e043c5e980d9094a0f2c1b2835106ce04b4122836706c60d441b283c7079604b40bb8a9d188e304c7ec8141028a028c61d84cf04de3a9c3e4417794b21a9c52b412d953a31ea06cc055021e3bdc24283cb038a06940cf81e106ca0d441b3812d153a05dc63d80d915622aec5538a77145e330c13040d9846a2abc51e8a7114522a8418f86ad19860e3c32580d915660cfc392820f0e9508d635c8a75154a2f6c1308a2c82ef08d458b8a18825b01540878ef7090a0f2c0e281a5033e07841b2835106ce12bc155812d142e1614500412d825a29c453a8a7714de287c6a784d909e2390c6628e2b1aa104b60968a1d0b0a28b2096c12d071e12240bb8aaf0b0a28f2244ca3b0b0a2a920cfc06700aa0d941b3832709d60abc0608ea3023e12bc1e383cb033d0aae5358a891516288c1558a0c84c30e3c0bb419f8856324c2f8406780aa0d941b3819f0216046403384eb0c56117426084e680cf067c085811908b601540f0819f0796042c08c832717a607dc10082611dee0ee40e2836506a20d9c54e848918d6019c5098d4b141d122640d807480cf019c2448a25101a2a6c54c8a6d025a00a42468a3109ae2a5a244c541155e3bd45388a29091204b455084d714611506243849310422a9401480e509af10e47158d5484c3007400a8c5108b6202a11aca9d09ad067e1b28367064e08d4178805504c2067c1a881e103fa048c25784eb0d562a7416984d7941e280450c907b142e28245098f130e863c9a130c055046a098410081fd00e90f96620826f18690986193819f0776206a11ac19f07760f240f080550c560d8c1b28367064e2f4c1578e5f022609841f2881b04690f960408e0118a2222423388df11c2124c475426187ae157211ac055064e2f4c05980bf00521514108c62b0ab9067e1088327033e0bc409186fb03c201541b1836506a20d9c11a839b073a0e641db8e9107ca005c0a0821909d6324c5c8821909a614343ee826118fa30f41378c4887cb080426b8074846b0c9c11a8365033e0844178812300aa080437d835106ce0f94585904f09af12bc27582d287cb048c10c84eb095e2c92108c327033e0bc4091805504021bec1b1836506a208445c884af046a01d48278b41008e1c942868af107ca0edc59243e587a2) (ReplayFast.packedGroup 6 0x222e44387788b07157c2a7888b113e160c30fc61f0ef1227e3bc841504d2138a445c55f0192169230fc4150c3d157e3bc855f110f0f5c1ea8ed88abf2064064855f1445220662d886110e71aec4124869874e173c833461f9122187c27145a58b4a315a430c2df10091de662d80c90ef2211662b866518a51de63f48027002620941b98375108a1de41054845882e03241ba802706c2099c13887f48abf0f5c30e855e9063186c32786888dcb0f9462b42df8192316c20a80251062315c16f83c70be21b94422836306a60dac0a3841509ce004c012842b10c20194063810f14064192430c88b110e1ae443e484581920b7c1e385eb18ae20c462d8417004e1fd481e83e504c62f342e78357145d1b961e38417004e0da41b6835504ce0f9447142df8192315c20b802705be0da41aa82670dca0f943fa46e5882e0da4013835504ce0d9462b82e11ec2406c3fa42df8192315c4188417004e004c42282df05b60b8481886e5040e406c47688b10b02239a422c0c918ae20c462d841710c21fd481e83e5179a3a5c1a883571089218620a802506c60d4c1b58147108b004c0128821104a1fa435687c91052031c196875290630cbc6e9883106d20e3c30f841509d200941a98147002608ac06780650fd120c61c7861d0456032420b80270026082c3fa8c572036098c16d903c84130f5c1e982088fab25e440e458391a225fc2c189c88dcb0f5c01380130252155c17982028b0b0e6415c43b7876e2092160c2c10b090c5618a89628d4f0ea45eb458593b21afc4de456f915215bc372857b852e33ca2b7cc8d0526323a18ac6b912a50b0635d8930844f380c16840c98d4e0322104c5cb0ad507a61058fa681f70f5c1e9895b0caa22f2064c0fb0192089c62d83d707a607a411482090ad615bc2e685cb0bb20c542bd8983081e0b042c089c90d5a2732160c309060a316c0138013003627644ee86b10582257a2bdc5830b0a271218ac3d307ae089c06480fb03d208242b585d90b9617342b7822918b616c42bd89d91216277447682c50d6233fc680895f07ea0c544bd457b87a60f5c11380c901f607a4104856b0b9a15bc2ec85cb0452316c2c28983062a34fc38b89e10d7a259a18ac3d3081e0c2418280270026006c160cb0107a1082662d89cf13a61ae44da41e981f6032462d881d07ae0f4c2b583d707a619542e588cd11a21ab446a40fb844e316c20b83d7004e004c01283d3045603ec2b586550ade38bc2e582c10bb2082418283091ba618fc32285b70c3e0c5427f83d11fce0da4067883103d222dc462857b10d107a62c181e912fe24ac4ca84b30faa2182418c013004a033c4c78923110215ee0568bfa83d3004c1eb83d30ade19542b580270036160c58d891712d621cc0f484db19dd13fe4b189670d5e254a18ac22b0026009c1048c5b062a13fc4e4890f059233940f4892a89ff316c1dbc6bd0d62270218ac8d10d62235207dc81d0193316c0138013076e03ec06483152102082c27f86270af620c442285730d6a273444ec64f113921161db80fb062a420427f88209063257c2b989568af70edc18a90810192009c009836704150c5614580c885570c4c15540c9876e032440c85731041084e44f832b0a721752064c22701f609241db8417131a366c2db885f0666091c1848fa71b36224430f85f9131a08ac124856318b6004c01285ef1d9a1a946e083150af620c449188450192084c42a48458232019c4d848318aea245c3ea88450232019c4b847d58026009407780c9042515ee4b58575131d0c56448861f1b8208ac1248013004a01bc06487e50ffa2034109c0ab0faa32c207dc3b7044e009c00983d3145a16cc41885770af615f44e489c512ea08ac13482091246263c18a8615042610342078485094e12cc02b89a101f62152109c577131e272420a85d911de26c4271822f042520c6009801b119615d42b988c1119a09a411588b710623b8c8324831918a234420a8013004a12cc27188c9019220c426a80ab196928b61db86a721010ede2d88a2d076e25e207dc0ab01f528be41488250d5a2082516cf490b5e288e62d80270026006c012882510421ae477a498392f625fc356898291df0f4c684856519fd238e47788ed0d72238a4bcca230fe125262b28c58876f0f5c01380131c6218742ae429d896601c2113c417004e006c2f385db044e0a7416c90311b260edc1e98948853b0f4c2f3801300360a741f8807517b9252662683f5189d0a7614484170d4e16dc1eb855d0c3a0f4c2ed856b0bce25e4206840f02620a741dbc3d317d6313461a8c59207e0a5c2b289ae853b105c01380130036098c14f829d1bae01c2113c289082e1a9c2db85db0bce009c00989491c62080c17583d307ae15ac00d8a2d044e0fc46b6422787a60f5c2b5822713a627642bd88d0844f0f4c1eb856b18b60edc4bd840d044e257c498c6bd13710ede62d83d30d7628bc206822712b615ec45e4227804e006c1e38539076e089c6eb8930945f006c6b64a2d87a6103c5ee8979918225ec2bd89789293316c1e9823f1e920b842078bdd129225ec35d897e80cf019c6918537199d0b5e19582d6944f12141ea83d31042126c24687e51cfa2042512cdf91901288e2bd8820943f10542854a1d87a62f747be4a0d87aa006c1e98d93011e38440c182a90e96)) (q (ReplayFast.packedGroup 6 0x3a2a069c0c9085602b42f1842707a6034c16c84ff00de040c2088485095e0b744028821034a0b941c483870382224a172c0ad0d560c7431a87c10f320e1c05686ab120623f443684db0a7d0b761e580ac81a702b41e580d284231b2c1c9410387ae181c30486110aae271207cc85910ca2144108885c81a7069405680c90bba109c1eb829d07aa006c0e880d30dae0b741d4881101f213b4708869720ce181430380ad0d560b940f48315104218d43e087990a7a205207cc29d019202b42ee81a501a61b5c0e882dd102210ac2f183d71c2e17e42ab810305ca0c5407c86090c22271218ac3210636257a07cc1a505ca07a405686ab01f203ee31a882081f307a406b81d105ba06941ea83d30f8236f407e80f900ae029c20884b901f6117a172c84110a2217441b848d070d040e05685e307ae17740e88e170bf2155c64381a507a6195410b83150c4e1d5482b8311049a040c420885110ba20f42468fb2849b185430489268207040c0f4c491091e26e2081c0d7049e06942158427015a1aac1ea83d30e0203f407c8057014e1044506845f09a6040c29f89b5137215cc4d84103815a1aac3cb87930c8e1cec31a838481a70694064842b015a178c355829d082e10541eb83d507a60ccc57486c90b06138c0f486610c0a181c31b862101a60c2c776847f02062034013801300360094280882909aa3bd2069c42b20ca07440e9842701a6055c12640d380ae07440d280ad0d5608e47d68f5701a60b92081c9ad109a253c4c3891b0156040a280c48b090e214226ac4ef09aa3522172c0270026006c012880510521f9477a880d10220c6c24a84ef0f39093620a83d500360f4c1238fa7061a364c23f8507034507a619981d103a6105c1eb802700260f541d08139049a18141a786211fae07a4131424d866610ac20a85f90c86102c253824b0a0e0c342ef40c9815a1aac1e980270026006c01280c90d160b94126840d090a14040d286d715d2129c77a880d102213bc29d45df80360c3c0d185bb842e364a29dc4d505fe1e4c29d4501849a1de41e9840d05ca032434580ad082a009c009801b004a1b5c77a87c315d2129c271880d1022141c26a84ef19bd093606483d707a6195412643db85760e7c74d424d8d16105c009801b07a620744048a1d00e609343a585d50ff216ec68f83f51a49093640e868b07aa006c1e987ed143e190440883db04990b9605683d707a6195436a8861015a1b5419580c90c921aac1eb83d30caa009c009801b004a103c206877900ae121440e88211dea1f9419082e50f6e1f044618dbd0a020e4c3f687f90be6204427780fd1df606d440083550fd1084605686ab07ae177c3ec86471d1615cc41d885503fa08422efc649015a1aac280882d072620dc2ef85f30b722134277868e872716ec1c940c9815a192c05683d707a6195406488290d921f0c3bc8861903a20242bc88208ef30f4c3bc47c3804e004c00d802510c11de6037840e819303244148315015a1b2401380130036009441088051dea1fe451383868193004c00d8d93011e03243a580731439032614e87790036364c10b808f015a009c009802507a613fc207840d00ae121441486c90b9e189c16e84b90bda093c2d180c91d36091c18887010f8621864028ef503721f923e1c7c3129e269c1da89388f8703f4420883d076a2172380c0ad0d561c04384873b0f863c341c2c95f070a2502064c41707ae0f546dc8ff101911de6056864b8d9a20a21c2c64b070a0cf22efc21720890b7605683d507a603a47cb848285b312cc0379064853b0a740568417004e17942f482d905ba287413187f5047e09c214ec01300360f4c056829d0bd228742068074853b02b42ef8821053a17a450e429d8026006c14e45df815a18c41eb83d30bbe15ac3ea429d853a01d23b9c485095e12a4406881109aa3c4474187ed014e4032368c30d060a049a16fc4c105bd1ad620c8dea8c4f0e9c83a42ff8d5e0bfa30fc1651df915161ea85448c3b0aa457a45a587fa25b22afc4bf1f3914063578afa872b0cb41ca4221873e088227fc21720dd11ae30d86d0876f10dc280431585b221a216fc60108d50b06026877284c30c1c801415382a635da0c0c4191efd03ee20a8fec819318a42db40ad98b60b7c0c080ad076e13fa056c887015a186c07d82c10296032420b86891172019207dc0fb015a0b040a58013004a033c13080c683030604056861b1139060605682c102961054009802501f60c5413084e9019e060218ac2c1029603ec0098025018e060420a84e68303060416040fb845602b641080fb0b4a0c542af80ad0c4e227218ac0fb10e6316a07dc2df18b6257c18a82df12be169444e862312ae16042b980fa8abf1694160814b002600942af80cf0c4a22722d2cc5b05be227c4a5455f81920d6c16f8c5b082e009c1b882f10abe099c13886b511b9157e313889d082e009c1b882f104ce09c447940ad98b60f5c1ea86b5015a189422e845f113e193c39f40ad8582221c5fd80ad03030b4c160814b082a00940328147030216d2056c999015a24ba160cc5b0ef221842af88870581160e1eb85a48abf160c3f4855f01920f5c01380131f72169630e85568b07222c30f455f8192157c2c1888b110216944ec48819116220244fc89f13821ad44dc489f8d7e1adc4ee45838b06) (ReplayFast.packedGroup 6 0x183a309c2ff0b16316217fc42105fd14c62ca85308c1f175c62d453185063a7a279cbeb1976315217fc2ff177912962988ef087bb0b942c442ff87ba395c25285db00820fd4620822f05fe13cc60f856d0a02314a279cc4118a608bc17f84f30a0331543078c3485ff09b417f44f3845e13cc61a86fb05fd13ce02083f50bae316c28f84290ece35a46c38c9102d6184c60644a587ba395c1fa8c590aca3b1417287630eca1d7c3d786f90ed616f46c3842909e619021eec62707ba2fac62080431f2208bc6c9828f186a1bec36c43dd9cae0f7460f8c591882159425285010c83314c2c4cc3507763152280c22f07ea13b429084290ede1b6c2c4854f18a614ec28043dd9cae31645f58cbb18aa3104117856507ea19042a785890f3e1b6c3ae87870ede0f742de84ef085119066208565094a314c29d8c34842320d4108816b08c6214c6c34635898a0ec2313c13117d518865fd8fcf1819185e26183148c232f446e141a181ce0682307c0810829181e0be86128be7130427145df80820a722e9c51f08510b3e37b8291059d166602382be8b07165c39545778a4221bc38784288adb35e42908d748ad7132418a455785163ce229fc4c90b320c52280cc55186a1484280453b8b2a0a0c808452d8e1a21ba280cedb0e5a10a227fc7b112c91146340845089b7168418a42638562098a172c04105c90d261a4826689ab0e4c2684013802627fa24dc0130efd124600987268913004c3ed4069802601a2073c01301cd0be600982f888c3004c80b40eb802603aa222c0130889085600982148893004c6c1443980263c8220fc0131aa5105e0098cf6882b004c5c443fb80260fea1ebc0131b750f560098ca687a7004c2e943bb802611221d8c01311310e4e00986508713004c70c4387802638a21c2c0131a890c860098706863f004c230431b8026357218ac013083d00a6009802885ff010476942ef8982130c7538f6485d314b467042e5852e26ba16ec01905dd0b66009804303b20a044c082ef07f50aae43584e4853b0fcc28c8b651955093619c8f1e848b2a0c099421b88763a9a108c4bf0d310826149822d04da12220d6c21b11f506a60098794834f069c0d881ad03522b120fcc4370872369c2b641e98c5224520d7cd031a0a1104657419f89da05cc739418f9c1a41c20bbc279040904e6009893b20c61a92095c4010851047e0098081083e1d6c6f74109846608c4675410384c636b465640fb819e12bc06340ad8c2a0aac72a86668157234c7a5402784a21a42012c2c70762185a00dc4110855004e01380250026006c77a80fb015a316c05583d707aa19ba056c0ad100a02ac35b889d105103ee0568805015619e430d8c5b0d7e2082056c0ab0da602b2055c0ab0fe202ac08180fb0026006c0388075096602b408486d704121f52084c0ab0026006c081807100ea03ec25481090966121441280ad0d561b3402a824d02ee047c20a8507063e18d43db87b90e761e94095818f12360bfc497412b882a141c4ce89c1048a228c3be812b1c46222449e813910f9063e0cf8715031e24e41aa8878831f36d478882ff115a251444781390ef905de05580130036040c038807501f612bc406411f8156004c00d810300e201d407d84b3104103ee0bb80ad0156004c00d810300ea047c07d41778156004c00d810300ea02b440e83d707a615ac2ee840c823f0f4c2f1840c82070f5c1e980ad143a178c2ee856b103a03ee05587f10aee25e42c1881881f3183c16e40ab81562092064c307061a092a055c0ad019210ac08f80ab090a03ec07c86c9144e205207dc0fb15d2040c42685011091040e0818501091e262a081c99d092a261a07dc0fb03d2267424d89a681f7214442e848d109903e620a83d507a611ec069c47f01d2142a055c11f015a03242f1829d01f606bc056811f04221f0c064842b0bba178c14e840b02ee02ac05685e3207a1fd2055c11f04221f0c05683bb053a03242f185dd01a610ac20583d707a6195436a86cd02ee015c081832b0d56105401380130036009411c81f91b2603e416c836506aa082c6d284e3019a3eb40b481491eae063c05588291022135440640ab937226744c5891f015620e216cc815036a1fa20fcc0ad07760cac14e8417082a004c00d802520ce0ae40478bcd068e17cc1aa83510a0e139c063845b043221dc447887d09aa21e20bbc6cd0daa0cac0bb821707320ae413f8fa682ef105c20a802706d20d4c273866102ee0f5c00983d5004a07ec0fc80c708b62442108c0d3019210ac108840b1999084607d811f019202b42f1829d035f02b435583d707a6195440e88050fca0cac36a86cd0496040c4108829042e0c8431a864904221fe207dc11f01a6032421580ad0bba0f5c1e98655053a10540138013003600941d587c305b2102c33480fb15d21b2425386c70a0e0c3410b8d93034220a43f28ef5101a06bc3f642d987a633745048cd681f702b406485e302060f5c1e98655053a09240f180fb103a1ff441081fd0ae6206207dc0ad0d560c4c15588950f7203ea08fc0d3019210ac05685e3053a0f4c19882d900de040c12484111b46078c242830d023e029c17284af015a1aac01380130036009477a880d05d2208418e8b8c85d31edc3dc8db510e21dca172c0ad0d56208416e87fd00aa201216ec31905d2))))) (q (q (q (ReplayFast.packedGroup 6 0xdc04c8f0102023dcc07644d780fe135a347cc650d1e319a38acf6702851c3e19680708e1736cc1f44707803e080a36fc7a31bb60fa2364c40117c5144e364851f0a2634da364cd330a5634e2363cf671d7103ee07d841285d33dc417444938076124a340c6830b6d169635687d68aef1a0c302417182e22cd2282c04f1f822f82280c3a91c35135e7b38da6826b04d4627417196921ac45a54135985605c409a8bbc82e31b7c200817109ae23d44eb802f04622fac7038c0c82e314040b886c70ad9140609a84d702e2169462085d718b6174c3b78737059a0a3c70f44d791ea04d42ed82490b4a1fbc34043ff8a0a0fba09ac135189d093626b808e826b04d403e824d082a23d2126c501026a093436f842118a601f46d38c550a423034261813100860ffc204874907d212c439f846305462fec6258113048e0c9473a43ff98aa148403e8da7098231441ff870b1e522fec3b387451f1a118c34381671cd6124422b84ea8a0304d42808cbb183d140636f81350842307c021807d105632e46c9818318a6045c6d384c30982140423e84090e9201e439f8333097914067358e2f07dd093609a86c911e904d66278beb0dbe23d409a83bb049a275c2768c2b181a14040b685db188215b411782911c0904d636f8049026a0fc41f4846307fe093447a89d7181a3154628852105461c1a09ac24d0dbe23d44eb85db026a303462a85770e0f1c1c5fd424d849a307a383c0490e8d1c060198666849b313c5f586df11ea093436ac1650e921caa126c5db1ea2275c09acc5118aa30ac6068c410a320ffc0ba822f08521da43b787670e1a1cdc6b486d519da324461a828f000e0a0c12681348dc70ffc74346df8a82313236cc54111ea346236ac26d1d9d03fe01b82f102c203fc5c9408b8df2022a369d04b056d07960f281d086930a0c1a44215842a091a365c28b1ebd1b2626284488d8f163c7d582830032098a34ec1730dbd1a6614582e500463502348c18b114d1a3e28a8c68848b05d4122415b9c6a13d44d984cb08aa056a167c2cf1a0d15767ad855c8cf312ec1658b8320822e122aed05309a217f42ae466f8b4a08bc5db409d813a026c268415b8bfa0bd4268809b02b6033a333c07f013600a232ac0290c8710ec05245df8bbe2f7a320c0170281183e8268c508bbf08cc1188ce68b4b08cc65e45898892004c46f456d98821bec6154541807a313a228cfbb126a3aba1fac0b10a190d3623087ce85ff0a144e142e585e205845cb42df996e0c5216cc5411b2504ae0b086e305e2042c7e6403d8846315c1fa82d90256010447a803d0aca0b942b6858885b30bfc62c412b97d6108c16f8c5718aa0bfc62c8427007a06942998c410a4201f447a812b07ea10a42d2876f177a1ebc01a80431f5e30d416c81d91d360a042ca8bfb0052327c2bb8c0d069a2482225c4571b9d0b7e21183f509da0bfc47a84d3007a069421382df18b2315c5f5880f0a6610a47a78c590c823ebc62042df85fe23d45f584bf00fa315c2288315196e0b7c22585f488df15647b489b31f510bfe72b803d07ea0bfc020856d18aa109c1fa88f502560f6420a8807082a007425f858f07ba154c206879b0942246439f43f789823a9a17fc12b11ea0bfc1fb8beb19361124261868702ce0a2c178837f07020e5c1a743f78b1e0fce03f84c506290bfe01e88f507ea0bfc62a8beb089213145fd857718190f7e75383dd8516404217fc4bf082a112400e8015001a007c2eb8bf30a6e3bd216cc2d918690a7634e892c807b108c1ee82ff1882108c62b829d07e600f447a83dd0bbe1954333860e853b19bc628803d07ee0a74379875f07be118c30583d9084e015c20782330c8601842378a368cdf00f447a83dd183e04ac6288bbd07ea0a746b487670852190c62d851f18aa10547ed89a31f5a0162321c5d707b90a76321812a807b108c47a83dd18ae19bc01e8c410cf22fac03e8415053a315233ccc5711ea0f745f5867900fa1a0620a8c548cf319bc47a8c5707ba31445f584490982109c02b83d9081e13b41fb82330bae316c28f85d3167e1dac064860b09060184237c0ef08dd19be5de8c1f07ba04ac7fb8bea8ccf1d9c7434655825635a43ae8d6b1b0e306c1ef828f02d6118c4c0820d1879190e60d86431ad517ce339838087bb395c62c85f3183e23d41ee803d07ee04ac2b28beb135e0b94321c28f09e7260461a43dd8c8619542b283f5177a0f7427946558aca04ac14383d9177a00d43d48aad0ca31794325c51f18b5190e62083f51dd62faa2c9c00f1cf115ae2c9856a8c2716447e245f38be6307c47a85a518b231541f0868b0181169662c803d07ee04ac2b283e1135e1a341478c5b1302179461a85a5188117ce2d183d9183e04ac21383f511ea134c2f98bbd197604c43098c7f0aca17bc54786ab0cf62ab455b8643157210340218f6b006a121408c8afd00e228ac11c87548be723d41fa83d902562ef40988613129213b426985a3084e2a3c2f786ab0cf62ab455b85190c862ae42778afd154628ac07489250be6120a321cc870d9a1b245398a81076a2ad2309c03505161ea2095c12b185511ee21b847a825704ac309842305ff176c62b412b8846315c21082ff00ae092430983f50462109c1ec812b081e314c62a88bf082904ae17f86131a3a182c3b5812b0a3e) (q (ReplayFast.packedGroup 6 0x3646c680bf0bb60c2c2a6804900a203ac20f837881d704d42eb8da7001e0c7c6c68035026e163c1cf83450742175475381f908661f746e38798817f16bc09a81370aaa00d426b82570516175c06c854d0092176c0f48051063e0bc40fb83d701d602fc22d84450eea34c212bc03505160c0c44182eb066e07a40888673069e05a41bb40d9826a00d45874077826a003c2aa828b0bae0ffc31f807704ae0ee4258858f01b203e47d68e81030a00742a544b1877212c22f9c3451d4d095e6fa8135051604dc2aa803509ae163c2b881fd047216bc07d80f906f23a9c3488db904ae11e418745718516175c2c780f91d02007c1018eb118a2116c2d780fb0d723a9c33c877d06b2144e43a888480ef04d42eb8555001e0ffc31f8077026a00d402483b90bae144c11c81f50a4a15342b8831f003a3bd22b8c1350516175c2a681f503fa0ee42ed80d90b5e16e41d981370aaa135c2eb8355099e1c9c4dd89b7137e21ec35686788a4b10243854513877204d4258c03500920a2c06c8070892f125c6284077826a0a2c2eb800f00ee15342aa83ff0c7e078c2d185af096207f40fa83790b6a1c5c2678951137626fc324877e899f369c32f821a896316bc09a828b0bae003c03b854d0aaa0ffc31f85db00a20c7c38b8778883f0bc41eb405191c2254446386b900a107a61458203111a0de400f834f0cbe369a03bc55507fe18fc0248035051604dc204811900ee1ee41f482f102c217cc0f443ff806a09043d8831984820bac1e18117066d041623c8e8881b3041406c8eab17a10b8e1ac877c82a31fcc40187ef00b201461658d0a801f003c09a828b026e163c02885b70d0619cc30280fb88e6131c2848e810a0e00541ff4051826a175c2ed800f00a203ec0a883d1073603e44534151826a003c2ed805102a203ee2d78589083e0a2c2c783c30656234c07c850b1d02173c3d44051801e04d414585d70bb603ec2d781350b12163c07c8e810762014435c87f310060c244538d0b0e061b720a8c13501f21a4402840fb826a163c18283030b1216bc06480f9898e22d2064ce8107621ae43f98803014f0adc36e8d0a813b0cac36540519b16014428483ff0a0d014623c846d061e104c258400f8bb6014409a828b0bae163c00785b70ce60d9c17180fb0409003e2d785db019201442eb800f009e027443f824c813b0f0c82c400f826a0a2c2eb80510aaa0e3c2ed80c90b1e0c640cd80a702a2369c19f809d01f20864178800f01f70cac10b40f9a0f22bcc1748d46813b0cfc1c785b914260ecc10c83510cbe027407d40a78632176c09a828b0bae01442aa838f0192078c2dc835506ca05a405380f91b4e0cfc1d9806780ce1d221d9cab3155e294c5388ab1025a18243eb8d0a81f3204c40f81e50ff6149407c4151803a204c3f3815105e203ea18cc05107860ee42ed81350bae15541c7858f0ef2079409c812d042e1f14289862d04662f7a0f2c3b31045016602c88f90dbd033633c826480a3032402885d70ef1032609a828b026e163c03f8da7099a133c7b38ea70d0101462ed81350516175c2c780c90b6e1a0c339852b019a369c26884371ac2014420987c11b46244c1f785cb022b24a47968d3d0d7e2af2028c3e91c4e014448982eb0cd21eea066c00d003e0e3410386691c3503262d78115026a0a2c2eb86b91b4e032401b82f106f2197c2da84d1013a12d43a38433082612cc06640c9826a0a2c2eb86b91b4e04542aa85db03ca326c18c8571017e07fc0fa80c90ca915c6115863f06f20c0c32f834e83cb1f0c25a841303ca15c4289868e83cb18fc25981e4896b2a4c54586bd14f104562d781350aaa0a2c2eb86b91b4e12d417883790cbe16d4753809d0e8e10cc6c681150c7d12d609a828b0bae1ae46d384b50f8705a410c84b79432284c35e8a0a896b04d41f8855505161f0c3ea8ea7086e10cc25b84b5023618fa3eac6590cbe1d1c11583788d73003400f8959038d12d61f884b50f8514ae1158891040905460a886790a56147c63a43918722286233cce43182d12ee5b48b7d05962d1a05fc4bb0e2e02fc3e28679059634fc35c8b868b0328f42c08aae8f9f2aac55785731559085e33480c90496357c10b85d48f8b1f1428a852b1a1d1f1668b851f1a191f0e4ef8c4e8e17362c38547c1886e10cc25c43198b9e24cc49d41e1940e285c4f18a0f120e284418c81e08437012401a80290436369a3dcc049081212f41f4843113b50f5e1eb86431b4d1ede7a487b19c663632393c0350e4e25a47d68c4a8cab01f4027865508911ea63f980bb0fde0b143fb400f801e03ea36fcf49103d03ee01b80cf01f62e5c2588da30406006436f89d488ef11dc07647a5816a003e0078f948f3f01bc6aa87c48ebb023c6b7875c8f3701246cd840900e61e6c3e2479d8c8a18ba18fc0490b963ad41f78409063d1e6e2558d948d931b2469347998a9a04b46a647958392143c1a8877d0c0918b6521862d1481125e4c489b7092e213a3c3c0490b961e1c2048eb48f0f172c6c483ee87530ea409c450f88e6131c1f785cb0a1d1dfe48e80ad13751df62648fbe8ef323d463443ff8b960ffa3b9ca910d5a2a5222ac45501951c5e38b8d3f17561ac45bf475d9c3e02442e68f588e930ba469347479e5a3d1a39dca7d14c60b1c529472d83b20a0410547278092) (ReplayFast.packedGroup 6 0x398c36e85cf104d027601a87b70092059436a8e71070213a42da82f103fa36ac34a83ef1a161734037c06f013a22bc16388b2813b0b2c16488d680df236c45d82c511ed00362eb8135001e009403785db0b1e02742c785db07ba15541458687026e25540068da70a721ea204ec87f0cd20cac6af821280df175c2ed800f09a604d409b858f0b460a2c1ee86870aaa25546d38015013a104c03785cb1b3902760f181511046200c02c81fd0ff6185418980da804b003c09a858f004a0f7203bca6b14f22a4c1da8a9080df104c72e86950d92201a006c137064625546d3800d0e0d009609a800f0aaa04dc012402792aa06a2012c1650d0e2554273400f826a04dc145800f006a012401385d7004a01dc6fa806f013a029c11f83d1073a0e6c066907d0a1e15da053c28b0b1e08142ab80d106ce0d4422d8f650efa36fc74c406f826a04dc037869f019a029c30284731dad029e14582f30d060de41d0907c80df04d42eb80a704820a2c10f8049026e0c3c23c826107d201bc05f86830ce6181426380a108ee1e1c28340bf9eca4182053cdf5026a00d41458049026e1b2c102855705e601c40918f4b08f20fd40824077804a04d401385d7001e0a2c0f185a300ce01dc04e80a7047e0b5c1e88a6307060e5c1ce8a5314e22acc128864d067a1d343978276814f175c14582050aae0344115836706a20d947b2814704322aa203bc135004e175c0128067001e0a2c0248057026e078c2a08077019208fc53e8aaf063a038403789f5017e0fbc5508f1d014e035c34186730c0a10b4234877b0f0222543848f0b01fa29a40d983731425038601385d7004a019c55580771dd10326064830306160094013800f009204d401a855700ea01c42048122819301dc09a80270bae0094033800f0516012409b858f019208fc1208fad01c20fa41f7806f014e1a0c3398605014211dc4d48e81099a1d740cd40a7814e173439d8d0a81c3012401a80e1017e01ca064c077026a009c2eb802500ce003c01a828b043e012409b86cb040a155c068830f05e601c406e80e107de03241b987150432284a064c0a70bb6342c2c084ba80ef04d400780350516009c2eb822b0f360812012c135001e00d41458027043e175c02481370b1e04ac0128df508b6014418c807701f62f4418780c9030a152c011820b06ce0d943ca40fb8d3e062c066860508e64052066c58f0ce60d143be40c9806a0a2c10f81370b1e2f4418781850a96008c050820b0c0a072433982e280a308ac6cd8204804b04d40078027025600d4145821f0bae04dc0288241004a0ee45e88fad0a4a367c2a6845b019a082c064802302ae05ec75987150d063d92066c03503e60d9424b80e70395032609a800f004e04ac145821f00a2090401283b90a4a116c2eb8d9f17a2033469880c90ee903360128051026a003c013828b0256087c12083b90a4a116c2eb8d9f17a2015c2a080cd06da03243ba899303c1033609a80350416008c10f852508b615340248bd101920fbc30887750b96070c4c98b128193012409a821f006a2f44039854d017f0f8c3e7407785e61a0c3174025826a04dc0078049004e014405f807702560a2c2eb858f004a15342048119097a0fa4218868108bd02fe145807f02ae02fc17981f31ece105c1a1817f028902fe0ab80350516082c1c0837700461a0c1a1871502f63eb2012c07700a204d4007803500920a2c01385d7004a19e405f81f3019200a407283e9081201bc698845b0ee9032669d837310f502fe09a80270bae0a2c00780250bb601dc028803500923fdc10f81370b1e082c396801f0e32116c05f806f019102fe38c804903a201cc3818d310eea0f8c6c485d4804b01dc02881350bae003c01280cd00de07440e98373017d03360f98049006a3ad41f480e50052172c1c6402580a204d4007803500920a2c01381370416007c012806f0232032675a83e903f21e7a012c135001e00d4013828b0e5a01dc7fb85db034a087c2eb86d303a2074c05f836114fa294c5348aab14c6264452e8024817f1e1c38b40a78b961c5a03bc00f026a0144120828b004e175c2c78dd30b6d014609a800f006a01241458027043e01441dc8bd100e1014609a800f004e155c01a85d70516081c00f820504560bcc02485db026e163c2db84d71b4e0c7c33983730c0a10dc1f785cd022a03346854027801e04d401a81370aaa175c26b8077004e37d46c68051047e07f41208239014e0f441ce839b01f2142a053c1350516175c2c7858901f216bc07d83790be60322028c28b0b1e03e4740801f04063ac410c857106ca314422d8512804f01dc09a800f0aaa0a2c2eb85b900a20e3c0338027047e09041e88397073a16bc1d9402780a2029c2d7839b056a0e641ce8397026a0a2c2eb807700ce15541c7813709ae16e406c8b2f164e2ca459180bf004d036606c8c9519a203ae0b68cc081b31a74645816f191102fe5978b2d0d5a2caa053c135001e00d42eb805100ee01242ed870f07a1014609a828b0bae01dc0078049006a01440fe81f51e92029c05f821b003a26a477a87eb1006207c0d886bf05d2336205fc673068a0de2053c135047209042eb85250a9a16bc09a828b0bae3d240fa823903fa08fc1bc85b5099e1a5403e808112a2029c47040518b5e04d4145800f00ee175c09b855509ae))) (q (ReplayFast.packedGroup 6 0x100411984d90dee1bcc3358d9708ce09ac39b860b185600ac016805305a201840ec8981016200a45fd83ab037203bc3d281d3183d0796213800d010a0b0c5f5804f1c3e35bc15488f50352131410d815b08260fbc10381e484372f847ef815b850614ec3498d8e804716541418ea902b6008a029c5950032014c1338d111e31085e7ef850480b316541408058842705941e3871d1ffa0c9c092415b82b60d1c5d04085810a3102105c07d097e3d8c1e980c0835b05944a34085810a2ef20c8c5211c8d021621381ad08420644042420782ca1d0a0c8c42718a631640c88c1f0a663dd46268c570802081c62a8521085203840f3420780fa109c25f85050ad60c542c88547040e11b439f85f50d69081e2008c1f084e314440784130da203dc56d419198b2108c62b820718aa06441058c4d114a079a105ce9502361c720c8cc590846315c1038c55084e3144209820b189a06440f3420b9d2a2f8473f8307060a40da103cb430182313434583e0810b108404241fd8c4a36aa0fccd671e6e22320fac3c703e902166298beb03f2307c200808508463f840f38c56810b00ec3b3876b1ad2182c0428ddf00b618820fcc03d189a2fac01d8c591cae07e4628840120522fec01681fd1856077c2f2808718b635a43b385d31e2e31520fec401007a313401d82311b0a0174305816b0ed620cc214865118a907e601d81f916e630ac0ef80870bca35a462d87670dc507e6305876b0dc6079a0fbc1cf0f5a074a0fac27b11fd07ce3348d1482871bbc23e84cd028507ae14b896483d30ce481741dd8cba07720f2c04f08e211b412641e1879240b20efc28f052e13ca0eec65f0629008e14185950a620d1c133802303ba077c15f8f3f06060e947fd8683207616da0d0c0351f5a01c205ccc4111d602e40d08c4f035a17b40e3c67b05160bbc30f40b9817215b46158c3503aa313c117842316e2315c0d9c00d18b106c625686371c11068e805878c817323ac0d18c4f028e06842f68049036219ec04081650a760a0c30f876d07963994260838108ba39b405c8033005106c6204867b02ca14ec7958f82835b003472b41a3801a3962066c0cd19d906862f8800d0bdd062e6ca8cf91b3636346d440c982ca13141a380c91d2e16746f7417f93020f6c777417b87860ee4187415782ae073a0aac2f508a903c607880f71965054641784c500fe00dc0ae89050341051e01e8c4c828b05540e5414186da050209bc22f0aa2267a09acdd909010476377811d019d04ae1548754823f0fac03d411d930a031a08cc55119e1041622b844f092103f6119881681f7118c2b183ec81db41ac35086590629038628f868d0b85036e14a803b1d81035e73b80cd9dce403a064c157203102fe4c080b187b6419a056c4bf023d01466c680508143167c1a4409d8b36098a03bc5530c25019e2298ff480b3003464f4025861a3de200fcb431335003e07381a2801b02b434385d7026a163c02c8135001e16242ed801f004a003c006858f0b6201dc0338757013a1ea2033c015010204d42aa8553006a00342c78e15047206b40f5829d0baa1a7c033401f826a163c02c800d081e007a012c5d70049019e0338604804b04d4012858f00b30a2c2db4025801a0094206854100ee01646314025826a00342a08c6300ee00947a481fd0d2a15845b04025826a009401a8077002a01d203bc135001e163c07c831480cf090411c8fad16ce206c5e88475014203b2012c00d081e00345ee8541096a318a00fc135001a2f7400781e30a82168c2a98555003e02c44038320801f175c0074011806a01d4008881a801f04d4145858f0b6e00342a08c63001e211c0f280670a820034056800f0b1e04d42db8c63004a154c03b84e309ce0d54330873e80ef04d42aa855312a900962c785b7108e00342a0840d004a01da007c58f0a82003405681350b6e318c2aa8553001e02fc3a38955038e0c82062cb6f16ae1ac45b640bf806a3d246c6863f1c62047465440ad801a1b6204ec1ad042500967278d18801f04d4007858f07ba04d42aa8553001a003c2078bdd0b1e201c4aa8314803f0094115838f0159003e006840f003e003c04e800d17ba172c5478a8d0ae62a4205dc3230409027600f800d17ba1504012c02518c5007e09a800f0bb6007c145809c803f04d400785db0516163c00f40ad9526299454a8a790c921ac4056409d845614ac10285f90cd21a9200fc22b00a214ac1028639042d003e2a0800d1a42007c5ee840f001e01de403802500cf0cfc19040258ee62a4a007c01f001a2f7420785a3004a16d403b81a5001d00962a0800d1a421d1c00fc5b1026a155431f8311071e08ac0068bdd081e168c5498a7914ca003c1bc8615034a16d43ac8a94801f019c545400d801e1a1c2eb800f013a105409a85db004a208c0068df50b1e007c72e8803103e1aec304831d1a16134c0f185a305160f7406d87f30ff60b2c0fe87ee813b003c343809d0bb602fc2eb801f801a04d401a800f026e163c2dc828b07ba15543db89551b4e007c05d8edd1046207c3f983d10ea618241cb88270b4a1ffa05fc00f1fda04d4007858f098613041ef40a789c6031477c409d8bb6003409a8035001e275c26981370b1e16e414583dd0d0e175c2aa87b712aa369c224809d0336200c3f9881f1046225c47c86091a16) (q (ReplayFast.packedGroup 6 0x313475b8049080e3afc2b180310e0231040d9cde5181906b66f28c0680633104615803118ae0026117829504e600220d1d0471ab5067e7208c4c83230fe44b08c34831f2fec62a82a31819061614a857a8207040c28440cd819a2ed20a9cc450cd630ba0a3cc410cd630aa003c0070bbd04de003853c8117314c01fc03f183d01663ad81f8808b02041dd8438807f017c01f805901160114023c18118a101161f881631b5e042c43180790396011c0228cf507363eb2045c13717d60a540458163177a271c11986f70de61cdc30582d100c20eac747413780b2310207dceeb1899022e0b18e411b5e042c1d581cb02d60e6c07d8beb021600cc14a8eeb1bee3b8437b826b0e6e0b44114822f0fbe272c16e8c2c80b3212c5f5808b02c638ec2f385e91ca6051c0948058807f00fc09b8c5102a606062018bbc823f00ec08f89c682a72fac5fd8c4101c22ef2066c51b019904de02f803f026e3144720814987f2313209bcbeb1c8204dc6228eeb18b904de72080c9989a01ee82f8c40807f017c01e884b17d6006c628813701922ef45fd8c35007600fc03d41378bd2179c05fcbbd18562fec62d8c57006200ec07a80be807f1b9c14b87b4807b017c4258c5100be179c02f8e410586313462b803f007a316a004c0b3059a002409b8732828f058c71d8e530bd2314462d8633028e086c11b82e103ed051e62d85b918aa1a3428d8bad136e03b202ccfd118a22ef46158c5718b600ec01782310c662d3c02c82e11d1d032606481d904f217a472085b9078e059438e8213053e073c1c08bd71cd21a147058dab0359040e353850681f7022c62040bf8c660162042cc5120be2faa02fc007189d0166118855100be1bb42c64051897e20fc283818510ce06b201fcbeb1d8a25842b286330ec630d436d85870a9e3aec7d8403d8bd23102003c0fb11ea01640288007007e307c01e8e57010a31346fa840918aa39fc5f0852108c6158c05f8c351f0e1eac3c58148817f109c72b800d02b5001e0038085084e189c05c40a1817e3e7a02cc8f5028e01441618103007a395c21380850172001c5f5880f03ea3134021876f0ece1ebc3a28059186a3e1c2b183ef08c6028462a81499f1a1e0a050ce57051601f40428427001a15ac2398ea7043e3cba02cce57084e076402c81a901420fda0a3c0510586040c01e8427010a02e40038e57001a30ac5f5880f03ea31340e380430ece30d43a283bb035231542628c0d02b63f0a081c42703220212028c0511881022e1e38dae80a30214098803f97d6001e2138e57001a001c62c4039875e0b3a003c03f000e067c01c403f91ea001c01c81a50106063c4078102800f021472b8039028e00fc0ef80071bea31540b980890dee1ebc4b281e6800f021472b8039028e012401f81df034a31440fa87690ece1ba46bf8d69010e02240048001000e05ac0b68173181a31540288c5302a62fec3808f5d03b20ce412a8c3480a3132c0428e57050e08fc1dd8ebd186a095419c8181029215540684039810a109c0c88051183e00fc042823f084e00d42218e151cae00fc04289d107e200e40ef8c4d077a3b1474e876502d6022a028c427010a01440c8c0b9183d01460d18e57007e0a1c0288c51094a316a081c4271cae00341dd82bb0ade298a01fc0fb032200fc081819f810a051c6fa8409033d064647a803f02060644615419f988207cc62a41918322063e0d28c4103ea063c62a4191834a07540fa403f807e03ee21381b31cad00fe0818c2b007e067c47a403f810a395c0d18c5b0a6e051c02482c30b4637d42048c5502e61a3407d8fe103221e243c687910e421ebc3c786f912ca16f401f8d7905320a6c2be85750af2002400081ef03da1b0418983010e5e355c13a40fb8ede1d9c3d7874501f5067e72b81a318b60694213800d03ea07540cf8c5483ab1d9c6b487691afe395c1dd8c35052e07546ab825502d605b419c8c0d02be38aa0fac80f083a31420d1c5e51cad040e11c8c1f084e23ac72b8427001a31640428427017240140428e57084e02e462a8c2b020630d414b81d505120f1c0b2868706fa179419c8c5b09fe0952081c0851cae109c05c8c5118aa14642ca827d0bca316c0b2853b0d0e07d47bd8c0d0c56403c0d181028473307c21388eb1ea2395a07dc5bd01f613f209bc721026d086e0b382fe842f1d3c77d4209985a310c0e38c3683e71484042907102e60a5437b86f50f5e1e2c2df900909f1071e11781c6810b108c042814683cb174418a41c783aa09b45b84085810a2ef20d8cfb504990386119821a810b315c21380850586038410481e5001a0aec2b78c59038e2fac62a803b010e378c76084210dee158c345868d18a61cdc03b8c5b0cf610041198a5f05a2104c0d887be838f02140f280e1084e003462c82c30ade0aec5f5803b1d821a2c2008a5f11d63b2420940e18412079462b8427001a3164213800d010a0b0c10b8c350802038460f8c550466148470f81f3147903860428293009e109c62a8233038e1dbc07087370f5e316c1688f870b820eac2b1868b17c20fbc33e8fb70825071e2138239038e23aa11cc4290c96315210bc085084e003416182168413079462b8085084e003462c8c2b041230d210dc02d08cd036e34680da83cb315c0f28427010a0b0c041803b001a020462c8d7b052a) (ReplayFast.packedGroup 6 0xe60078485177a011c02d400f98ae00e47ba80f30106027c0078148815712fc486883e801f17742428eb7001e172c1c48385107e02ac469884f0c8a126442d409f81e600e47ba81490bba121480f86ef08c63adc2b380a70106027c3e4819b01b202c41d887b3098225540948fef1aaa11f45638ac1060e0dd41b784df0f3902c60c78d391bfe33ea01ccf7501e6029c2428083016202fc62684bf07620b0c3728041042230d401c8c5a817f3adc203800f07120e142e58843015620fa058cf7501e6121404180b1189a37e462a40b1880e407c75b809f0336036444d8ac91aaa17142608e80813f057c203901f013e1bbc6f68142814f3104030800380063162040c1670ab23b64478407b80fe13140ae882f1b8a24141a58f430eee032c1ad8f8e804301fc01040618bc2017a010c53f098a01fc3bb8ac2801f171475b40038006003a002c2830b2a3adc2a48f1920923bba001c485010600040108005000616e404180a7052a01ec079806080f700845fd4061890a134c220845b14c227c480e82bf06160c0c0914021890a020c000805f0162029c03080050b72020c03d803701422ef40108eb7080e012475f85630cce06ca03dc0a70162017c2948295000a16e424280bf006630ac03d81c7189a30d475b901f010216542a484391d7a178c62d8c0d075e06f2064c0810b2a3a0205fc061177902c62428af701060002053c005188101860018c1f014e03dc00285b9090a020c0008147188214a414a89c7023e1bcc5fd860b00c208a47cf82bb14c5029e02b8180811740442259068801f000c60f4005800a02b402f4005810612140004003817e020c2dc80d1001e000c002808b014231044e38c350dee1ebc3a881eb18b5022e045808301a2134c2dc8485209a116c05382bb030a2982053c08b000a02fc001800f0076134c74d8339068e01941228c0c800b001462a400f977a000c05f805f001e020c06880050b72121405380c90041003e001800518aa2ef4045851109a61214041845b209a02fc06880050b72003c15d818516f5003e01a808105023a6c4c081d9073e02c41a3800f04060d641a881ce80070694041800281a302fc066c5e700bd03262ca82811d3626040ec8d13073e16643ef40a7806a029a05fcc57084a022a053c4070092407c75b8ec7034601ca045c1a5010612140454005834a020c002408781fe3a82042c03503150096182802480631334746402b8bb20032002c003006202140538181090a000414a82c30b722ef411984d9010e271c08f826b000a00ac37886f717f635fc39b82d10756109462b80bf186a07a412a40bf810207642ca8053062a344c01480f901a1029e82f8c4c810b121400080a7010900c6620803100bd02b62f38af6814f390447440878466100c233406387261a2201ec5650549000e001803d00c612146158bbd008e19aa042c485010a3132031c485010a067a01ec03d188100fe24f8d34807b000c018c5e7090a2bdc0004003800623aa008c947089e02b2001c485007d0006629808b00be00045f58c510022000c043806300622eec5e190710dee1e3c01e85e3178d00f628e803c80c716e41dd842b0576178c0318bbf188a31cc14a89c704660ebc11340638bc60fc40318bbb178e0a5470740878bce000e5f580110006021a018c0f7008e00c2043c42b07e22ef4628806381ee00c66208063138d0026345816b107d000e6288009002206942dc80c901ee011c02d80870062000c62a8c0d0a3a368406b860d0296316c19c828503c1016e01d805b1ad23c9462a408780fe13140a8825f1b89002600880bf0b72032402380a7001203dc01d8c35052e021c379860b00c208a410d40a7802202fc0648047007612fc2dc805b1ad21f34043816b051e0a5c41f850908f211cc61a84bf04f23a4424d865b074619dc8128dc1014e111c0bb40c980222ef2004c037097e0764004875b047a08dc6ad829f04c20c3a02dc6e7177a016c5fd40bf88561044008cbeb00223142059c2951afa01666f08f34808b05cc075403d875e18cc34686c08023390406485e717d6314401a85e9031600f47a2801118c2318c28e8ef0802316e47a2803d0bd200d40c58191047e00d475d827903f222342ff85430d423ffc4b9835b073e0d44008874707e22894631403d806a08fc25f80091e8a00860c88c4c801309e402c400180be022c0048021000200f45f68bb317ca2fa41168249038e2f9c1dd8bf10a3a28f201ec021007a2efc0238152807b0084000803d1856092421585e307e219ac65e8d0b0a6a28f201ecbbb052a2edc0e38bb9077606a42f18bc3098a03345e3400180422fac000842b07e2051a000cbc5177600045db40218bce0082018cfa101d6128a010cbeb18a22ef40238c2b005e03dc251816b02da30342f4882f017d002602f808b007a2fac2dc8021188a30bc11781c7187202040008c6f0b2a002462e901f1d6e101c1dd8e811d7e31b4262804520e2304401986f10a5a2ffa004c2951afa1bdc39b82d1075e178c6394001845e09cc0048001016500862dc807b0062072c01080330192407c75b8049080e3afc2b18701008a06b40e38de51811008601980211886407c75b84071d7e10e425f8389089619c46e041cb988230ac0e38c4d203e118c61a83bb03523154262818f8a3a063a018c07b0b72)))) (q (q (ReplayFast.packedGroup 6 0x139c20d8b9f1ea200844e386f70bc61cdc62d80ed05a201841d586bd02e101660028c52808b008462c8c1f1882017c749829500be009c002804518be35f437b87370bc631ec1d7822f05a1011614a805f016240d402c804501121bc438685e318aa400460b886f1805016601381e307760164104402780be30ac62b80050006020c0138001800202b2013c005004e314a02cc0591869009e42f802680ef180c2fd85530781009e0138bbc8083008462c40278042316401080830082179c0bf80770a7615540134041986a015c06185e7188231542f180408187008400a842b07e225846264015880a005205fc6b5016a141a05cc601099202d40698506816b132432b83148143180c2d08544800b1094002405386f20df406180b50051001662b8021000a31540668c5900ba014c02f805b07e2102c04185e3080a03ec60e8bbb1a16310c297858b00b215946148c3302fe2ab202dc42b00bd00160018c51019a31040118005019a00ec62c804198b6036c5de40238bc6017a002c05f0bc6316c05c8283183e05cc2ca8c59019a017c269800301061a3479d805b0f121e4438686f920e231145dd8023000a302c621814f202604cc02080a0817302e428b8c1e8173316404180cd057603340c28a62815b008463840a387fa215a02cc29700b237c2050c339025e37ca029c0a100be2fec57b885f177a00b40108c590106179c62084d91fd2271c070826b189a1bdc1f887a307ce1ebc02985631f0e30d2050c05f0042316405080ad18810286161803b021e3f1c010808301462ef44e386f30ebe109462b80a1185613643d0866b04d631341f880530f45028e61a8bbd138e1bc46bf8edb18562bdc0b082f10fa21a642b58ea6803b00740518f6705bd02c63438066802b1e8c00a83e70f463db41c440a79bde0fca04bce170dad02161ae8b5302d1020603e834c80f7013c5a18e1f0f7a414c1db8d6480b705cc02d8f2480c324dc5aa8b4910161adc59c405d80063142010c0030042314201dc85f01710086015803b00ba00844678b02804300840158c568043168c030805d00be217c01d8bbd18aa31040408c2b045a01ec0108c52810300ec02e810f1f96127a03fc66f197901ee0b0810f1792114c8108e37204608ac26084b9097a03a4202848280bb00ac62b805d00f600ea02ecc1f18aa05cc62b803b010601740cd849f183e408c62d85231451017662b808300ba00ea03dc49f08a6157a02ec07b093d016e28b84fa807700ac62b805b0076018424f8c41097e0ec41f280fd186900ee5fd800300763142023c7d3147d00ee62a803b093d00867d8824902522d1c28a802080770214053805b005a00ec620823300fe011c6068c35012e05d42cd85f70c1a01740a5833907fa1cac5e680811899029e62a805b1eea00b460f884b20b902162f08f748103159c0948d4280ff01fc7a08e1307e60e4c040405b80b62ef2040c5970e7d016e0018c5110be3962007c3f302be160a001c0030056003a028c6250715003e040814900a2314c72c800f18ae02fc040805b188212140428bbd082208cc2ee8c5b0a4e18cc59f8d9b1715021662b8c53090a177462d85270cca18cc0428c5718563ec4094822f168e366c5d24085890a02144db8bab0a7e1a2431280a7209a2e6a028c0bf1882396462b808100b612fc1d88c350522003c25f83b10dca12142ee8c5b00a202c431985cf11ae242472e828c80b7052424f8c55189a008472287610f0a003c28d805b087e384c5e58c0c8103315c24f80bf188239647208bbd030208cc06b80d1097e0ec461a86e50522020206bcbbd188208cc62b8fb10252092451f40d19cb202fc620800f1c822ef40c0823318aa03445fd84850ee2303473b86f30c1600fc0778163006e40ac07f82f11f260b9423e87d1020a005c73540d181ea00b4251849302ea0a446068635186902fe2f08e58816312fc1908050814f042c01b816101fe0bc417280cb12d2005c31281a107723e8c82a409f82c20bb2040c2cd0e621cd46b4860b03b63942037c4411941016e1fc849c801f003c60f404989aa0c52007c0030056003a01cc4bf0071003e0078002807323c433f8039020500fe201894c801f2bdc00740218bba316a007c049007e3964242801b0106003c72c8021014e315c041806f0336011402d8c5480df059c25f855f0bba0ec422b844f11ca204c3f38535036e06ac1298c3e80b71474514404998ae127c72c800f014e0b0c242808302ce00840248081013e12fc2af88f100b6113c33a80ab0d3e01bc284865310ce21fc382877680df19d41d8816700660b0c469873903320c3404c81010eee0adc06382f106e2091c037409f9cb214d428e85dd1901020624280a70586003c72c80490106059c04084bf0abe23c402d844f0cea02ac34f809f0a1202c4329886710fe069a04fc02102ce00cc0cc809f0132040481e82f1018d02c625f88a10eed027e33a81670066066404c81010eee031c1b888e08103003c04180210106066c040816d14510206041809f033628a2024c0331d6e407c02484070ad2159c0408d70813f05cc60a408182ce0bc4040811c8043008403d405b897e0aaa023c26f1da5003e5fd8c57001e127a01cc94703fa23c2007ce59090a003c09080f3014e1f8c01c84bf0bba0e241d889f50b9214d44f58291187d) (q (ReplayFast.packedGroup 6 0x27d2080caa1092a27ca07cc22500c103360308009019900f601e87a081b72b4c5688acf159613bc10b8d2881ab018403e80da819b2ec448982d8818b0184004830d00960b62061c061009a16ea056c009060a0c241e840ab80fa01841d480ad0125027e4fc89f5091a27ca041c0611baa364a040c00906fa3cf41bf407780fa0a2c03b402583821dd2010c06100fa39fc5f08e1f0f7a0edc0f2401b821a027a001c07d097e000a004c009019a315a004c05f0bd2316c00d805f001217840008e9318aa316406a8c50803701840988bbd00be00242f485e1000202aa004c06100be04c45de85e90bc20024055805f0bd2316c03e806100be127c01285e10012006c027824d0f7a03ec6b78f57132e151c0108e931ca6387c17380c5010617a407680810a36148c610408180c23a4c04087171a5e13743ba408398aa002603e806100be127c2f085e90856030c25f80090912020c170811518b5020e03e806100be168c2f485e1093e10ac00480250186065425f830f01f212240988bbd0822031470f8c05183e316c62882d501ee14d4319808315da09c410d812081f301f425f8003085612a42508dc1128e01fc07c40fb860e36da06ac061009e1a346c840d380fa1aa432b8616818b018416d8e1e817f1ef403040a193c627d40db89ec8037017c2f485e1085601840988bbd0036101405080ab98aa316c62688a518b102860698060803717a42f085e7017e006c07d406381aa0182029c6330aca02aa00dc061017e028407f85e70262006c82d87bd1c3e301416d82d500c611f402940638bfa180430185a10d8d014e030807d009e0fbc71685d10a92372c30185fb1fd600840318ad7018a014c090401b80c204c400d40bf80c2028407f85e7004a0fcc2a38101017e04140818c84820b01840278c0512fa0fba081c061014234e40ac813518c6309c2b2823a817f040408180610a36316405f80811899040e0508c54820301840ac80a118e634bc695806102622ef44528061199a346c291808081ff0184025818d011d03f61ab814081f7090c69640f986e60cda023c129008d01be667806f199903d60ca847e814303e4475806101ea064c04982a70bce0a8403081930996012c0278021014211fc3a040f980c22d4c49f813d00c2057c38840f59ede0182079ca051b4a3702050c07d0c02028203ec07d00c103be2038bbc80b3053402c40eb81ee06fa074c43d09c9038630185fb08b9036e6b783871b2503560be815681a30eb46c9808f078604aa062c3a1027e0672060c51b017d02ae5d48f07174d020e5b58f070189020634687bd1c3e05ac14780d0808307741a7402180fa0c5200fc001183d003602f80611c963132000c00100c1002625f808304d2129c08184e2800f12fc00180b9014211fc055830b0d4500060c481951ec6007c00080411269000600f83cd000e00040068008803f000400f40078002003403e8007016a028a003c0c111d500060038189001a020400088eb107e1a5c25f80db00fa2d0c7b182a1032a0efc23f86530c0617d426d40078312020447580db0042059433f83cb0eda3d440e682af0ca60e041bd8fd50f8d000606d818908da000432983be80030f3406d846d090a020401086ab197606240d284ed01aa001c124840f17ba2d1458f8b3f167a04dc3cb87930c8e1c4c5c682fb05fa000206ac3cd01b611b42428081004206243558cbb034a13b425384ab000e09245ee8b1f159a2cfc59e80d5026e1e5c3c986190e26083c0008b3305f60af411a40db8102062410688ea810306245a181951ec60efc0408ce9074e036c2864081831237ec1df8107168632ec00d40218312008402f8b43032a0efc06d8eed0bd2020206dc4c7085612a423f40819c22006400580171ec606540c48dfb001a01f408382b908c21f2c034832704fe080a010c18919760834286869b0042384400b800b009e0134025808101b6006c47540db820e18ea010c0db0042384206dc189041a17a4475402183121424286869b098e13243a0820d001a3d8c025804d00160ae40bd84511ea63a9c336400d841600340c485dd003e10ac7b188ab0952008482c40d98c361a22044c0890d7a1adc5aa405982de016206bc07d0ce2138a05fc68d017d034e5a9865b085d03464bb89648187065c7bb40bf88ca13dc39140b385623eac049801900960acc724819c81471a8c0cb80a2812f10145f0400582ca17ac392861f000a23c41e584c30162025c0e740b182ca26940e98d9515ca1db2056c3a702710256781834f07420252052c1b11b25028e1d380928117013c7ef83ee81132cec3578b3881073c1c78d8dc080ff13941b684e280ef01dc04585590aaa0f52006c00d18a50006000817880c300045f5400d801a2bda02ec5fd0b260bdc0524059837621ba020c11b00430f0c0e84015802e002c06340098312007c2158f631bf622ac15c8585095238f2001c0bf062900060008f750006315402e885f002a01640208021177a25241f080090145005602e802100b20054626404580be009e42f8bbc800b38fc3b684af0855000e02f802118b200140018c4101663132002ce9300b9000e02e85e90042316442f8bbd18b63a4c4528c4c8003315c02f85e7000a000c04180010042316402f885f177a310414a805f008a217c01381e3049201fc02c81650d0e) (ReplayFast.packedGroup 6 0x29e0dc8a4a8073000c021815d206604fa018c04300be05dc0478039006240e201cc42b00d6000c021815d027e023c0c381cd004e06bc0b5825b022200e4014408380be010c0ae808f030e07340138083035e05ac12c825d014e04441ca832703260de2053c003010606bc2ce80f30086023c0c3816b003e035c0bf81028107000c021815d027e40cc041403180be07341f9825b098a1d6c21580ef004e04d4001804302ba04fc047818700d6029c0184083803e010c0bb808f0006067481c80e3016e020c081c9f7155629540da81b9142a0da453f40838086023c0ce80e700db000c0bf401f8006017c021815d085604fc0778177011e009c00f806d026a00c40ce903901c602dc0738cd30105039e01a81d901cd02de0218129028200d40384083800604fc04180319dca0fcc01886771201020e81c8c2101062e745cc848b15d5020e0418ae1091e2e52041c495090e2b9a036c00302ba04fc33f8dc0803f007c02f804302ba10ac0778083011e061c0e680270006051c09480b7006601b40018cd3027e040c3678e7b02e73fe407d41038006040c5988259206604f426f87c915f102de02f8043085603bc0418003004e07340c381470252350c0bb808f014e096c1f9903901f63e9c03840a78052063421a80b7014e03ea0a3c043011e00d40ec8029031a02640e58447079d03d608f819d04b206ba06bc035028d03060e68043006605cc0d1807081130da40444077836201860a88a00808b00cc038400380ee011403b802b18a2017c2f180c900c2000c045cc4d18aa31640608c5a80c3018407a843101ad01de02f85e318b6041403b8e9318a218cc0458c1f075e14d4779408b80ee3a4c045407783d200bc0168c2b00ee2fea0f4c02b03cf31340de8c5883cb31343d38c5883c70cbc09b414d880605320f0cf99076e138a095c04d0086389c48983250255077e05983b083bb013c02b8153039a17240d783f30339076e05585c7035d04de0c7813681cb063c07241c7834a0cac199811483630694198894283070edc0c141318262041c04940a994ce02a44f841a5818604aa076c1990409025672c8001012a06c409a8c5518a231340d28c59038e03b45d18c5a834b05f40708035034906c605c800481a7173c06941a5822e051a0a6c3fd1a35051e0e5807081c310ac04a805681bb0cac095407580860734089803500ea023a05cc147012206c2003c1af0172001c2d0867f034a03846e04095809e001203ec07d012902fe18380e301ba039c03881f10345025e09e81850b9204fa027c14d017e17342e48097009d075607b8c1e83a30cb409341cf860a0c0c09c41cd8086047a066c199019901d603a874b00e50326077802081170004015808b0191015e02b8410824b015c092412780ae049a090c057024104ae02b812a8247015c091407380e62ef203ac075177901c60388bbc80f301e45de4117822e2ef2088c1111779072e1208bbc80db01b45de411388162ef2085c113177901ae0358bbc8137042c5de403b80762ef2019c033177900d601a8bbc8087010c5de40478b46011a012c4df0049026604d8098816b02d407641c78bc6001201fc03f020906fe37d8104837b054439441bb8d8a20c2028c4dd00a106ae0258ae280e7010c0394075808601d2038c04300e1056e0988f3282a308cc0824103820630941398c18829f303460f814f18a503961958136807319fc81980391b82039405b820c809f013c0a8408b817e013c1db83ef02b6022a064c02b0192035c04580c50ab505461f783b702a1026600b8099033902d605a80a2828b04740a241a582ce19fc4784185827a06142ca81b282e301041bd40a5834a05c40d58a7d014a27d20b8ca2113ca02960c7832d026d00f6119803c811302240b84061897e11ea004c009014a0182059c0b300c1022e004808b00c101f603e81dc808301f402040a3814601820d9c00905b2018204bc09700c103460688060812b025403040058012001206bc0d700c1001e03e8006817301f405c40b580fa02d209ac13500c100ee004803a80f701ec0304085810a0182024c07d009106c61038060835f01f41c441ad801216120adc15b00c1069e3038060834701f400482148343002467a40ed80fa03b20cfcca500c106761268060813b02740304109801204220cdc0090dc906660048d148027004c0304197801221fa0cac07d0eed064e0048724832301f4244406980fa01a20c7c33b00c1039e03e80e6831b01f417c418b80fa11820c4ce3900c1061e30e8060830b11240304183890201820c0cdfb00c105fe004903c82fb41640304179801206ba06fc0df00c105de6b7806082eb00247cd417387f601820b7c19500c105b6160806082d7372403041639fca01820aecfab00c105660048f2f00c1055e5fc806082a73e04030415180fa3a020a6ce1f00c1052603e8392828f38940304091812201820a1c93f00c1050603e831a827f00242f5404d809a0182025c04b00c104f603e83148273002415c408d811a018209bc00907a104ce004828c82630ab4030412f8012091a095c0090495010e021806082470024124402980fa00a2049c09300c1023e0478060823f364c030411d82fa0182086c18300c1041e0c38060820b0024620410380123072027c04f00c103d603080f50269040608084870916))) (q (q (ReplayFast.packedGroup 6 0xc40e2832d01be060418740318006000406581451b32257462b85ad02790086023804100021aac05587470082011c02785f90bfa1aac000805f015600c40288645066a01e4010814d15262a543588a7880a3000c00081530c8a047c0c4830509a2025a027c6ab0c79011e001801f0b662c0a020c041003e0414023804f183e0ebc54280031089013e00f8041008e1aac0128044808f000c02386ab06ea0dc402780bd1ae6032c00a83051b3201440c280d8809f1aac023804f022a0016001837106be0dd40b780250c9e028c34480910d3e00143128623061e04cc0658331062d013e023804f00061aac08a80450c3602f467c8d7306ea0d7c18380cb002a06744d58458809f1aac0554047808e1aac02780070155013e02386ab0156000c0a18219009d015e77f85010125013e001845b1416283c0bc83af00dd011e022837500061aac023817900de0ebc08a8a0b14fa02f40da89ec808f000c22d8a9f14f61adc54c4045808a2a1c54286af14f901160228abf0d7a2aca022c6b10d6e2ac2020c01f0d560da409b80e506c60dac197832d005a0104027804700060114082862d025a08b48218cc6809f011c04c8b96808f000c22d9079025a2a74821806f0152328a020c0030d56007c0168137065e0dac1b4814320f2086400186ab003e0da4072836b026e0cbc196802d02860d8c0cb80cb008a0414316822d008e25a4063862900ba0102023c6ab003e03941b58137065e0cb40168045020a18b41168037008304b40018c190a5e314a019c10b006601ca01fc00118aa05f43468c588073023c00b80fc8063030c6cd8333034a01d4097401f803e1aac016c0ab016a1a7c0c885cf0a06024a012c02b0169004e0018c528023027400c815c801f04743208188800b00140ae40078006000404240058032067a001c00300221aac02b400380be004c001859b076206bc05940038006066c00980110d5600140ed81c7003e001c0078132800f004400f8007000a3fe403387c902a20224500400f8022001c001819b000a004c35581db003e071c215837506d6045425684b3001e3e4c3e48060803f294c52d86b30d6e1abc52b8a4b08d62962009c0b9000d00460088007002636c460f401398b600c400380050bba3a4c5fd802d03cd004602f80070022408c62d4011800e3a4c0028c5b0bba0792003cc51009e0014082800701ee059c0af8bfb181a00b402c8c55097e004462d867f1b8210fc05786ff0dd600fa008c005005a009400381670242013c07b814b0a6a0ebc0758ad90e3601fc374843f015d002603e837e800f001c0048005004a037c0938331064e0c0c182812103a20ddc1c0801f00223fcc04c819d2072002c0498ad504ba004a00fc1050006066c0208a4b14660fcc1648a470b9205d2003c009000a009406f8127064e0c0c0e881210006007c0998559006e001c01c89470132033a01cc45711b204f41f984dd02e1001e002802501be049c1988303060a0484001813902b206cc0b68093000e40e41f9854308dd007e0048005004a037c09383270606074409080111fe603d481c80990016024c56a825920a2004e26e813c801300e400f804f008e0024012800300d612fc2af8013032901ae0ef80991dbe04ca023c0f100090026002801f009e03dc0828003001208cc09180471a59015e001813e801300e4012827f1f160bc400a8009032623c2027c025183d007e02780390cfe3c1c4fc805f000a05444f3812303f627dc2bf89ef003e064a027c04f00be00944fd88f100ae177421589f509ce13ac0a984c3098a060c0478e1701f627cc56f89fd09de027c66d4057804a001405589fd00d6015c4f6406b804a1ac466a404f809e27d202bc0e502a2279a027c025009e278c01c81b7014202941b5813711e205ca027c03900be009400286ab0bba10ac4fa80a102a60dac366811f011e139c47881e113fa106426184c5001227cc11080fb049e13bc5e681a50212036a01cc005004a013c01c89e8809f075462840398072054400240398006066c0c38005004a279c60f80dd014100c60018e58804b000c72c80050006038200fc04f00ad0016001801f00be00940488004804b007c012805f0086023c086842b00d600c40bd81d28063059400f4025803e00ec000804300be07340478177019237640698031007201c4061806d010602540e986d7004a025a04ac003003e00e403880c3012a0682041c039003e000401d805f0192010c0478dd9006201b43ba80710186073426e84e11d96025a036c01f0076314201cc01f0086023c0868177039a00ec08b809b038200e403680e901a901b63128fd3031500e600f809b0086000c047803b072a045c01881cd000205dc06986d702fa04fa018c01f007602c200fc05f0086073400f803901be009c21580c903ba01ac01881b300120874333901c807307340218177011e000c00f802708560324018813501a600e40998035017e01c40ee81988073066c52989e914a2296c24784ef1a5500c600181af0b92001a00fc043000607340c3808f02ba04fc00f8031007206bc0b5825901ae0f140bf8a53014e27a201cc0310106153c00f805f085603bc021808f039a009c00181350072067407d80e301ce03047d3806d016e096409e8c570f9204643e9851d0202284c26f8a98816f088c52989e9134a) (ReplayFast.packedGroup 5 0x8bc62c8123005e06f439e800d18a9003e002817f00061654341800504d60044003800f05a613d40a7400f820a017c0038c1f18a214d41d786630c661b0c00787e1189a1c7c07580c8801f314462c86ab07b203e40294007800a09ac3558001000e003c0bf80150022069c0d48c510116000c03d4015837e30aa007c005001e062408e8163002e0134049819b068200ac09c400f800a003c0cd85af0006001413586ab000e003c0cd8015023e05dc00d800100ae00ac78380cd033200dc102806506ce13c200dc373005616bc07640158d560014003800f033619cc000805704d6007c00d801506e616bc713401b8086006400580171d62006c0d2401f80860d9c1e181a50df900560018065000a09ac3558015020e0d3c1bb8cf909e10056021804b012607247818125064e0dda007c0030d560014003826b030e076400780170016005434181a91d3626041c5836106b60d5c04680cf0dfa01a40e440158006169c098868902ae188c7dd400f8d5600141358011027e000c047810d0d56001c2d381870262000402b81a91d3613441b08357087625bc0328f0709e1001e02f86ab000a09ac007811b000e066c008813e800f000c003803b020a0004015842b1d260fc42d5813d00921f043188c4d007a3162007c6ab000a003c00080571ba60452007c007031e0db41b383c3001e071400f8155019600542268003000203440cd8cb70091007e00180470075003e0c08156800f047401c8062800b1aac00f8031000a01041b580050d56017c0108031000e043c007816102aa0e3c0d880248063017c0108007001e007c355800501ca0dac0f186ab005a00960a8862c800b0094010805b000e007c3558031000a0dd408a84ad0966032a018c6ab005a0112012c01f0d5608ac1b183710d5600b43a34005800a015a007c1130065001e00386ab015600c4012800f0042017c3558747026e0394196862d02a200fe089807880631aac00781e3004a011435580ab000f000c012801f001e1aac0038143043212dc5098137065e0e42012c003003e003c355836b06ea00c40a182191416284c35b86bf1436285c01281ba8063000c0a486ab003e0dac02b85b301b20452007c003001e000400f86ab00c60194018805706ea00fc50d86b7142500fe01081d3023600fc5844031801e000435580ab0089003e00180210076007c0188353001e011e032807680830004055403186d2007a010c01f00420da4001803108b60084020860f141e000c032818901fe01340bd40318042007c1b180410062168c1b480030786063c0ab80c30302061c0e281330196021c01b862912d100c61b4818f06c6)) (q (ReplayFast.packedGroup 4 0x389c1a88e91000a09ac004801b0356389a00dc6ab005a003c0048e85002d003e004800504d6001c355800f005a1d1c09b80e50175003e35581e3005a003a004c0070d5600b40048044801f001c022400b8652055a004c009030e1aac0c7800f0016039419581568017063c355800504d6061c44683230015003e355802d006a07fc0048187001e0cbc0038024802f000c04780070312070c0329078801f063c355800b82ae04da004c00504d6001c355819b005615540168017001e002c100811f011e06cc0e7801b015a070c0c4800880371aac31f8114802f1aac002819b005a001c01580c3112206cc02181a506561d1a007c003000a09ac0cd802b018a1aac00781b3002e1bf4082822b00360c8c0d68055026e024c1728365023a0194132401b8d56006a007c00504d6066c01580c50aa6155402681d70052080c00e82f10c8616a409e40078d56003c1828dd3000e02b400dc02d0229003e00180050036066c0a486ab04d6003c370801f805604ac0d9401b800e307c082801b000a09ac008800f0d563aa409f401b8006001413586ab075e003c00385a7003e05a410c8a0b003603941b38e9b200e081200fc003001e169c35586e11d09006e1b083571415003e00780150009003e007800504d6004402f86ab020a00b4013800d9856) (ReplayFast.packedGroup 3 0x1084a004a000cc570046316c0028009002a00140038009000209ac355817f0b2a06a40ad8003068e099c04080190276023a001c0030012017c002817f000e09ac2ca85b70d5600b40ad81a9020a061c008855d02de0c3c005822f001e3d246c68335001a00fa007c0070e8e001c00481a10c59002e0048c2a8003000c1358001002a05fc2ca81a9034e15742db4009800a09ac3558009001e002c0cd802b005a04ac00f811f02ee030c0668205006e08ac00b81148017003c004800504d6061c098801b0016055c199820480371aac01680070e8e0024002826b0036))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24929 : (runProg 6 (evenMask 217) (s24929,get4 s24929 0) p24929).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1081 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1086 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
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
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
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
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 50] [4] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 50] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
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
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h6 h8 h34 h38 h70 h72 h94 h98 h103 h112 h116 h120
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u39 := (R u38 (R u37 Z1873 37) 38)
  have u33 := (R u38 (R u37 Z1874 37) 38)
  have u45 := (R u38 (R u37 Z1875 37) 38)
  have u53 := (R u38 (R u37 Z1876 37) 38)
  have u5 := (R u38 (R u37 Z1877 37) 38)
  have u102 := (R u38 Z1905 38)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6061 u6 6) u34 34) u70 70) u98 98)
  have u89 := (R (R (R (R Z6062 u6 6) u34 34) u70 70) u98 98)
  have u59 := (R (R (R (R Z6063 u6 6) u34 34) u70 70) u98 98)
  have u123 := (R (R (R (R Z6064 u6 6) u34 34) u70 70) u98 98)
  have u52 := (R (R (R (R (R Z6997 u6 6) u34 34) u70 70) u98 98) u116 116)
  have good : Claims4 f s24929 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4004 u8 8) u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z929,(R (R Z4752 u8 8) u72 72),Z929,Z929⟩,⟨(R u52 Z1837 52),(R (R Z6911 u6 6) u70 70),(R u52 Z1837 52),(R u52 Z1837 52)⟩,(R u121 Z2940 121)⟩,⟨⟨(R u101 (R u65 Z239 65) 101),Z4168,(R u101 (R u65 Z239 65) 101),(R u101 (R u65 Z239 65) 101)⟩,⟨Z1128,(R (R Z4854 u8 8) u72 72),Z1128,Z1128⟩,⟨(R Z2221 u123 123),(R (R Z7030 u6 6) u70 70),(R Z2221 u123 123),(R Z2221 u123 123)⟩,Z3201⟩,⟨⟨Z593,(R Z4394 u112 112),Z593,Z593⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),(R Z5095 u112 112),(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨Z2421,(R (R Z7644 u34 34) u98 98),Z2421,Z2421⟩,Z3432⟩,⟨⟨Z754,Z4586,Z754,Z754⟩,⟨(R u94 Z1552 94),(R Z5737 u112 112),(R u94 Z1552 94),(R u94 Z1552 94)⟩,(R u52 Z2662 52),Z3724⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4040 u8 8) u72 72),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u91 Z979 91),(R (R Z4773 u8 8) u72 72),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u38 (R u37 Z1907 37) 38),(R (R Z6939 u6 6) u70 70),(R u38 (R u37 Z1907 37) 38),(R u38 (R u37 Z1907 37) 38)⟩,(R u121 Z2976 121)⟩,⟨⟨(R u65 Z447 65),(R Z4226 u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1177,(R (R (R Z4876 u8 8) u72 72) u112 112),Z1177,Z1177⟩,⟨Z2251,(R (R Z7192 u34 34) u98 98),Z2251,Z2251⟩,(R Z3258 u123 123)⟩,⟨⟨Z613,Z4446,Z613,Z613⟩,⟨(R u27 Z1404 27),Z5214,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2444,(R (R Z7740 u34 34) u98 98),Z2444,Z2444⟩,Z3489⟩,⟨⟨Z775,Z4628,Z775,Z775⟩,⟨(R u91 Z1591 91),(R Z5820 u112 112),(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2748,Z3795⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4080,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1029,(R (R Z4796 u8 8) u72 72),Z1029,Z1029⟩,⟨Z2130,(R (R (R (R Z6972 u6 6) u34 34) u70 70) u98 98),Z2130,Z2130⟩,(R Z3101 u123 123)⟩,⟨⟨Z501,Z4276,Z501,Z501⟩,⟨Z1200,Z4904,Z1200,Z1200⟩,⟨(R u101 Z2307 101),(R (R Z7357 u34 34) u98 98),(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R Z3289 u56 56)⟩,⟨⟨Z665,Z4504,Z665,Z665⟩,⟨(R u94 Z1475 94),Z5376,(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨(R u121 Z2516 121),Z7802,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3572⟩,⟨⟨Z804,(R Z4672 u112 112),Z804,Z804⟩,⟨(R u94 Z1643 94),(R (R Z6725 u6 6) u70 70),(R u94 Z1643 94),(R u94 Z1643 94)⟩,(R (R (R Z2830 u39 39) u53 53) u56 56),Z3863⟩⟩,⟨⟨⟨(R Z166 u8 8),Z4116,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1089,(R (R Z4817 u8 8) u72 72),Z1089,Z1089⟩,⟨(R Z2169 u98 98),(R (R Z7004 u6 6) u70 70),(R Z2169 u98 98),(R Z2169 u98 98)⟩,Z3155⟩,⟨⟨(R u91 Z548 91),(R Z4342 u112 112),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u120 Z1245 120),Z5023,(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨Z2374,Z7478,Z2374,Z2374⟩,Z3337⟩,⟨⟨(R u94 Z709 94),Z4546,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R u94 Z1536 94),Z5475,(R u94 Z1536 94),(R u94 Z1536 94)⟩,(R (R Z2593 u98 98) u116 116),Z3647⟩,⟨⟨(R Z878 u89 89),Z4732,(R Z878 u89 89),(R Z878 u89 89)⟩,⟨(R (R Z1788 u33 33) u39 39),(R (R Z6841 u34 34) u98 98),(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,(R u120 Z2895 120),Z3892⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4012 u8 8) u72 72),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z933,(R (R Z4756 u8 8) u72 72),Z933,Z933⟩,⟨Z1853,(R (R Z6919 u6 6) u70 70),Z1853,Z1853⟩,(R u57 Z2947 57)⟩,⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),Z4182,(R (R (R Z324 u5 5) u8 8) u39 39),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨(R u94 Z1136 94),(R (R Z4860 u8 8) u72 72),(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨Z2226,(R (R Z7058 u34 34) u98 98),Z2226,Z2226⟩,Z3205⟩,⟨⟨Z600,Z4410,Z600,Z600⟩,⟨(R u91 Z1387 91),Z5147,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R (R Z2430 u103 103) u112 112),(R (R Z7650 u34 34) u98 98),(R (R Z2430 u103 103) u112 112),(R (R Z2430 u103 103) u112 112)⟩,Z3439⟩,⟨⟨Z759,(R Z4594 u112 112),Z759,Z759⟩,⟨(R u27 Z1559 27),(R Z5769 u112 112),(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R (R u52 Z2670 52) u56 56),Z3752⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4048 u8 8) u72 72),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z989,(R (R (R Z4777 u8 8) u72 72) u112 112),Z989,Z989⟩,⟨(R (R (R Z2036 u8 8) u39 39) u56 56),(R (R Z6947 u6 6) u70 70),(R (R (R Z2036 u8 8) u39 39) u56 56),(R (R (R Z2036 u8 8) u39 39) u56 56)⟩,(R u121 Z2980 121)⟩,⟨⟨Z471,Z4246,Z471,Z471⟩,⟨Z1186,(R (R Z4882 u8 8) u72 72),Z1186,Z1186⟩,⟨Z2258,Z7209,Z2258,Z2258⟩,(R Z3263 u123 123)⟩,⟨⟨Z617,Z4462,Z617,Z617⟩,⟨(R u91 Z1424 91),(R Z5251 u112 112),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2448,(R (R Z7748 u34 34) u98 98),Z2448,Z2448⟩,Z3519⟩,⟨⟨Z780,Z4642,Z780,Z780⟩,⟨(R u91 Z1598 91),(R Z5845 u112 112),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u120 Z2780 120),Z3821⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4088,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1038 u116 116),(R (R Z4801 u8 8) u72 72),(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R Z2143 u34 34),(R (R Z6977 u6 6) u70 70),(R Z2143 u34 34),(R Z2143 u34 34)⟩,(R u57 Z3106 57)⟩,⟨⟨Z507,(R Z4288 u112 112),Z507,Z507⟩,⟨Z1206,Z4927,Z1206,Z1206⟩,⟨(R u101 Z2316 101),(R (R Z7424 u34 34) u98 98),(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u120 Z3295 120)⟩,⟨⟨Z670,Z4516,Z670,Z670⟩,⟨(R u94 Z1482 94),(R Z5401 u112 112),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u121 Z2529 121),Z7818,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3591⟩,⟨⟨(R Z824 u72 72),Z4688,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u94 Z1647 94),Z6731,(R u94 Z1647 94),(R u94 Z1647 94)⟩,(R u120 Z2836 120),Z3873⟩⟩,⟨⟨⟨Z181,Z4128,Z181,Z181⟩,⟨Z1094,(R (R (R Z4831 u8 8) u72 72) u112 112),Z1094,Z1094⟩,⟨(R Z2194 u59 59),(R (R Z7015 u6 6) u70 70),(R Z2194 u59 59),(R Z2194 u59 59)⟩,(R Z3181 u30 30)⟩,⟨⟨(R u91 Z557 91),Z4350,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1331 u25 25),Z5033,(R Z1331 u25 25),(R Z1331 u25 25)⟩,⟨(R Z2380 u102 102),Z7506,(R Z2380 u102 102),(R Z2380 u102 102)⟩,Z3353⟩,⟨⟨(R Z719 u70 70),Z4554,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R u94 Z1540 94),(R Z5488 u112 112),(R u94 Z1540 94),(R u94 Z1540 94)⟩,Z2639,Z3690⟩,⟨⟨Z898,(R (R Z4736 u8 8) u72 72),Z898,Z898⟩,⟨(R Z1813 u103 103),(R (R Z6889 u6 6) u70 70),(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u120 Z2905 120),(R (R Z3980 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4020 u8 8) u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u27 Z941 27),(R (R Z4760 u8 8) u72 72),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R Z1868 u98 98) u116 116),(R (R Z6925 u6 6) u70 70),(R (R Z1868 u98 98) u116 116),(R (R Z1868 u98 98) u116 116)⟩,(R u57 Z2951 57)⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4190,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1151,(R (R Z4865 u8 8) u72 72),Z1151,Z1151⟩,⟨Z2233,Z7111,Z2233,Z2233⟩,(R Z3233 u59 59)⟩,⟨⟨Z605,Z4422,Z605,Z605⟩,⟨Z1394,(R Z5175 u112 112),Z1394,Z1394⟩,⟨Z2436,Z7667,Z2436,Z2436⟩,Z3449⟩,⟨⟨Z764,Z4602,Z764,Z764⟩,⟨(R u27 Z1566 27),Z5780,(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R u101 Z2732 101),Z3757⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4060,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u52 Z1005 52),(R (R Z4783 u8 8) u72 72),(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R u121 Z2093 121),(R (R Z6953 u6 6) u70 70),(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z3052⟩,⟨⟨Z483,Z4256,Z483,Z483⟩,⟨Z1190,(R (R (R Z4887 u8 8) u72 72) u112 112),Z1190,Z1190⟩,⟨Z2265,(R (R Z7249 u34 34) u98 98),Z2265,Z2265⟩,Z3268⟩,⟨⟨(R (R Z640 u5 5) u45 45),Z4470,(R (R Z640 u5 5) u45 45),(R (R Z640 u5 5) u45 45)⟩,⟨(R u91 Z1428 91),Z5321,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2452,(R (R Z7753 u34 34) u98 98),Z2452,Z2452⟩,Z3545⟩,⟨⟨Z787,(R Z4652 u112 112),Z787,Z787⟩,⟨(R Z1627 u30 30),Z5854,(R Z1627 u30 30),(R Z1627 u30 30)⟩,(R u120 Z2792 120),Z3825⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4096 u112 112),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1044,(R (R Z4805 u8 8) u72 72),Z1044,Z1044⟩,⟨Z2155,(R (R (R (R Z6994 u6 6) u34 34) u70 70) u98 98),Z2155,Z2155⟩,(R u121 Z3136 121)⟩,⟨⟨Z511,Z4308,Z511,Z511⟩,⟨(R (R Z1226 u8 8) u56 56),(R Z4945 u112 112),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨Z2325,(R (R Z7448 u34 34) u98 98),Z2325,Z2325⟩,Z3303⟩,⟨⟨Z678,(R Z4526 u112 112),Z678,Z678⟩,⟨(R u94 Z1527 94),Z5409,(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨(R u52 Z2554 52),Z7836,(R u52 Z2554 52),(R u52 Z2554 52)⟩,Z3613⟩,⟨⟨(R (R Z828 u72 72) u112 112),Z4702,(R (R Z828 u72 72) u112 112),(R (R Z828 u72 72) u112 112)⟩,⟨Z1657,Z6758,Z1657,Z1657⟩,Z2845,Z3879⟩⟩,⟨⟨⟨(R Z188 u72 72),Z4146,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1102,(R (R (R Z4842 u8 8) u72 72) u112 112),Z1102,Z1102⟩,⟨Z2205,(R (R Z7020 u6 6) u70 70),Z2205,Z2205⟩,Z3192⟩,⟨⟨Z576,Z4366,Z576,Z576⟩,⟨(R u94 Z1350 94),Z5065,(R u94 Z1350 94),(R u94 Z1350 94)⟩,⟨Z2389,(R (R Z7526 u34 34) u98 98),Z2389,Z2389⟩,Z3384⟩,⟨⟨Z729,(R Z4564 u112 112),Z729,Z729⟩,⟨(R u94 Z1544 94),Z5494,(R u94 Z1544 94),(R u94 Z1544 94)⟩,(R (R Z2645 u116 116) u123 123),Z3696⟩,⟨⟨Z910,(R (R Z4742 u8 8) u72 72),Z910,Z910⟩,⟨Z1818,(R (R Z6896 u6 6) u70 70),Z1818,Z1818⟩,(R u120 (R Z2911 u116 116) 120),(R (R Z3988 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4028 u8 8) u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z970 91),(R (R Z4766 u8 8) u72 72),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 Z1901 101),(R (R Z6932 u6 6) u70 70),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u57 Z2956 57)⟩,⟨⟨(R u65 Z434 65),Z4210,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1167,(R (R (R Z4869 u8 8) u72 72) u112 112),Z1167,Z1167⟩,⟨Z2240,Z7158,Z2240,Z2240⟩,Z3245⟩,⟨⟨Z609,Z4438,Z609,Z609⟩,⟨(R u27 Z1398 27),Z5180,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2440,(R (R Z7733 u34 34) u98 98),Z2440,Z2440⟩,Z3469⟩,⟨⟨Z771,Z4620,Z771,Z771⟩,⟨(R u91 Z1584 91),(R Z5796 u112 112),(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u101 Z2740 101),Z3762⟩⟩,⟨⟨⟨Z88,Z4070,Z88,Z88⟩,⟨Z1018,(R (R Z4790 u8 8) u72 72),Z1018,Z1018⟩,⟨(R u121 Z2106 121),(R (R Z6964 u6 6) u70 70),(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z3094⟩,⟨⟨Z495,Z4266,Z495,Z495⟩,⟨Z1196,(R (R Z4897 u8 8) u72 72),Z1196,Z1196⟩,⟨(R Z2272 u112 112),(R (R Z7297 u34 34) u98 98),(R Z2272 u112 112),(R Z2272 u112 112)⟩,Z3276⟩,⟨⟨Z647,Z4484,Z647,Z647⟩,⟨Z1447,Z5371,Z1447,Z1447⟩,⟨Z2457,(R (R Z7762 u34 34) u98 98),Z2457,Z2457⟩,Z3563⟩,⟨⟨Z796,(R Z4664 u112 112),Z796,Z796⟩,⟨(R u94 Z1635 94),(R (R Z6718 u6 6) u70 70),(R u94 Z1635 94),(R u94 Z1635 94)⟩,Z2806,Z3859⟩⟩,⟨⟨⟨Z161,Z4104,Z161,Z161⟩,⟨Z1072,(R (R Z4811 u8 8) u72 72),Z1072,Z1072⟩,⟨(R Z2164 u98 98),(R (R (R (R Z6999 u6 6) u34 34) u70 70) u98 98),(R Z2164 u98 98),(R Z2164 u98 98)⟩,(R u121 Z3143 121)⟩,⟨⟨(R u27 Z531 27),Z4318,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u120 Z1234 120),(R Z5005 u112 112),(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨Z2345,Z7467,Z2345,Z2345⟩,Z3320⟩,⟨⟨Z701,Z4534,Z701,Z701⟩,⟨(R u94 Z1532 94),Z5461,(R u94 Z1532 94),(R u94 Z1532 94)⟩,(R Z2589 u116 116),Z3619⟩,⟨⟨(R u65 Z862 65),Z4724,(R u65 Z862 65),(R u65 Z862 65)⟩,⟨Z1765,Z6800,Z1765,Z1765⟩,(R u120 Z2888 120),Z3883⟩⟩,⟨⟨⟨(R Z192 u72 72),Z4160,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1122,(R (R Z4849 u8 8) u72 72),Z1122,Z1122⟩,⟨Z2214,(R (R Z7025 u6 6) u70 70),Z2214,Z2214⟩,(R u94 Z3197 94)⟩,⟨⟨Z588,Z4382,Z588,Z588⟩,⟨(R Z1357 u89 89),Z5082,(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨(R (R Z2404 u39 39) u45 45),Z7572,(R (R Z2404 u39 39) u45 45),(R (R Z2404 u39 39) u45 45)⟩,Z3390⟩,⟨⟨Z749,Z4572,Z749,Z749⟩,⟨(R u94 Z1548 94),Z5508,(R u94 Z1548 94),(R u94 Z1548 94)⟩,(R u52 Z2655 52),Z3716⟩,⟨⟨Z920,(R (R Z4748 u8 8) u72 72),Z920,Z920⟩,⟨(R u52 Z1826 52),(R (R Z6903 u6 6) u70 70),(R u52 Z1826 52),(R u52 Z1826 52)⟩,(R u121 Z2931 121),(R (R Z3996 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4006 u8 8) u72 72),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z930,(R (R Z4753 u8 8) u72 72),Z930,Z930⟩,⟨(R u52 Z1838 52),(R (R Z6916 u6 6) u70 70),(R u52 Z1838 52),(R u52 Z1838 52)⟩,(R u121 Z2942 121)⟩,⟨⟨Z300,Z4170,Z300,Z300⟩,⟨(R u94 Z1130 94),(R (R Z4856 u8 8) u72 72),(R u94 Z1130 94),(R u94 Z1130 94)⟩,⟨(R Z2222 u123 123),(R (R Z7035 u6 6) u70 70),(R Z2222 u123 123),(R Z2222 u123 123)⟩,(R u94 Z3202 94)⟩,⟨⟨Z595,(R Z4396 u112 112),Z595,Z595⟩,⟨(R u91 Z1379 91),Z5100,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2424,(R (R Z7645 u34 34) u98 98),Z2424,Z2424⟩,Z3433⟩,⟨⟨Z755,Z4588,Z755,Z755⟩,⟨Z1553,Z5750,Z1553,Z1553⟩,(R u52 Z2663 52),Z3727⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4042 u8 8) u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z980 91),(R (R Z4774 u8 8) u72 72),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u38 (R u37 Z1908 37) 38),(R (R Z6940 u6 6) u70 70),(R u38 (R u37 Z1908 37) 38),(R u38 (R u37 Z1908 37) 38)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u65 Z450 65),(R Z4228 u112 112),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1180,(R (R Z4878 u8 8) u72 72),Z1180,Z1180⟩,⟨Z2252,Z7196,Z2252,Z2252⟩,(R Z3259 u123 123)⟩,⟨⟨Z614,Z4448,Z614,Z614⟩,⟨(R u91 Z1421 91),(R Z5215 u112 112),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2445,(R (R Z7742 u34 34) u98 98),Z2445,Z2445⟩,Z3491⟩,⟨⟨Z776,Z4630,Z776,Z776⟩,⟨(R u91 Z1592 91),(R Z5822 u112 112),(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2753,Z3799⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4082,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1032,(R (R Z4797 u8 8) u72 72),Z1032,Z1032⟩,⟨(R Z2139 u34 34),(R (R Z6973 u6 6) u70 70),(R Z2139 u34 34),(R Z2139 u34 34)⟩,(R (R Z3102 u116 116) u123 123)⟩,⟨⟨Z502,Z4278,Z502,Z502⟩,⟨Z1201,Z4910,Z1201,Z1201⟩,⟨(R u101 Z2310 101),Z7377,(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R Z3290 u56 56)⟩,⟨⟨Z666,Z4506,Z666,Z666⟩,⟨(R u94 Z1476 94),Z5377,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R u121 Z2519 121),Z7803,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3575⟩,⟨⟨Z806,Z4674,Z806,Z806⟩,⟨(R u94 Z1644 94),(R (R Z6726 u6 6) u70 70),(R u94 Z1644 94),(R u94 Z1644 94)⟩,(R (R Z2831 u39 39) u56 56),Z3864⟩⟩,⟨⟨⟨(R Z167 u8 8),Z4118,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1091,(R (R (R Z4819 u8 8) u72 72) u112 112),Z1091,Z1091⟩,⟨Z2170,(R (R Z7008 u6 6) u70 70),Z2170,Z2170⟩,Z3158⟩,⟨⟨(R u91 Z550 91),(R Z4344 u112 112),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1307,Z5026,Z1307,Z1307⟩,⟨(R (R Z2376 u102 102) u112 112),Z7482,(R (R Z2376 u102 102) u112 112),(R (R Z2376 u102 102) u112 112)⟩,Z3339⟩,⟨⟨Z710,Z4548,Z710,Z710⟩,⟨(R u94 Z1537 94),Z5479,(R u94 Z1537 94),(R u94 Z1537 94)⟩,Z2594,Z3649⟩,⟨⟨Z883,(R (R Z4733 u8 8) u72 72),Z883,Z883⟩,⟨Z1799,(R (R Z6847 u34 34) u98 98),Z1799,Z1799⟩,(R u120 Z2899 120),(R (R Z3974 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4014 u8 8) u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z934,(R (R Z4757 u8 8) u72 72),Z934,Z934⟩,⟨Z1862,(R (R Z6920 u6 6) u70 70),Z1862,Z1862⟩,(R u57 Z2948 57)⟩,⟨⟨(R (R Z326 u5 5) u39 39),Z4184,(R (R Z326 u5 5) u39 39),(R (R Z326 u5 5) u39 39)⟩,⟨(R u94 Z1139 94),(R (R (R Z4861 u8 8) u72 72) u112 112),(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨Z2227,(R (R Z7072 u34 34) u98 98),Z2227,Z2227⟩,Z3211⟩,⟨⟨Z602,Z4412,Z602,Z602⟩,⟨(R u91 Z1388 91),(R Z5165 u112 112),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R (R Z2432 u103 103) u112 112),(R (R Z7651 u34 34) u98 98),(R (R Z2432 u103 103) u112 112),(R (R Z2432 u103 103) u112 112)⟩,Z3441⟩,⟨⟨Z760,(R Z4596 u112 112),Z760,Z760⟩,⟨(R u27 Z1560 27),(R Z5771 u112 112),(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R (R u52 Z2672 52) u56 56),Z3754⟩⟩,⟨⟨⟨Z35,Z4054,Z35,Z35⟩,⟨(R u52 Z999 52),(R (R Z4779 u8 8) u72 72),(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R (R (R (R Z2059 u72 72) u102 102) u103 103) u112 112),(R (R (R (R Z6949 u6 6) u34 34) u70 70) u98 98),(R (R (R (R Z2059 u72 72) u102 102) u103 103) u112 112),(R (R (R (R Z2059 u72 72) u102 102) u103 103) u112 112)⟩,(R u121 Z2981 121)⟩,⟨⟨Z475,Z4250,Z475,Z475⟩,⟨Z1187,(R (R (R Z4883 u8 8) u72 72) u112 112),Z1187,Z1187⟩,⟨Z2259,Z7210,Z2259,Z2259⟩,Z3264⟩,⟨⟨Z618,Z4464,Z618,Z618⟩,⟨(R u91 Z1425 91),(R Z5295 u112 112),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2449,(R (R Z7749 u34 34) u98 98),Z2449,Z2449⟩,Z3521⟩,⟨⟨Z781,Z4646,Z781,Z781⟩,⟨Z1606,(R Z5850 u112 112),Z1606,Z1606⟩,(R u120 Z2781 120),Z3822⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4090,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1040 u116 116),(R (R Z4802 u8 8) u72 72),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z2144,(R (R Z6979 u6 6) u70 70),Z2144,Z2144⟩,(R u57 Z3112 57)⟩,⟨⟨Z508,Z4292,Z508,Z508⟩,⟨Z1212,Z4940,Z1212,Z1212⟩,⟨(R u101 Z2317 101),(R (R Z7445 u34 34) u98 98),(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3297⟩,⟨⟨Z671,Z4518,Z671,Z671⟩,⟨(R u94 Z1483 94),(R Z5402 u112 112),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u121 Z2532 121),Z7822,(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3593⟩,⟨⟨(R (R Z825 u72 72) u112 112),Z4690,(R (R Z825 u72 72) u112 112),(R (R Z825 u72 72) u112 112)⟩,⟨(R u94 Z1648 94),Z6748,(R u94 Z1648 94),(R u94 Z1648 94)⟩,(R u120 Z2837 120),Z3874⟩⟩,⟨⟨⟨Z182,Z4130,Z182,Z182⟩,⟨Z1095,(R (R Z4839 u8 8) u72 72),Z1095,Z1095⟩,⟨Z2197,(R (R Z7016 u6 6) u70 70),Z2197,Z2197⟩,(R Z3182 u30 30)⟩,⟨⟨(R u91 Z558 91),Z4358,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u94 Z1344 94),(R Z5036 u112 112),(R u94 Z1344 94),(R u94 Z1344 94)⟩,⟨(R (R Z2381 u102 102) u112 112),Z7507,(R (R Z2381 u102 102) u112 112),(R (R Z2381 u102 102) u112 112)⟩,Z3355⟩,⟨⟨Z724,Z4556,Z724,Z724⟩,⟨(R u94 Z1541 94),(R Z5491 u112 112),(R u94 Z1541 94),(R u94 Z1541 94)⟩,(R (R Z2641 u116 116) u123 123),Z3691⟩,⟨⟨Z901,(R (R Z4737 u8 8) u72 72),Z901,Z901⟩,⟨(R Z1814 u103 103),(R (R (R (R Z6891 u6 6) u34 34) u70 70) u98 98),(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u120 (R Z2907 u116 116) 120),(R (R Z3982 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4022 u8 8) u72 72) u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u27 Z945 27),(R (R (R Z4761 u8 8) u72 72) u112 112),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R (R Z1870 u98 98) u116 116),(R (R Z6926 u6 6) u70 70),(R (R Z1870 u98 98) u116 116),(R (R Z1870 u98 98) u116 116)⟩,(R u57 Z2952 57)⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4200,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1152,(R (R Z4866 u8 8) u72 72),Z1152,Z1152⟩,⟨Z2235,Z7113,Z2235,Z2235⟩,(R Z3234 u59 59)⟩,⟨⟨Z606,Z4426,Z606,Z606⟩,⟨(R u27 Z1395 27),(R Z5176 u112 112),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2437,Z7668,Z2437,Z2437⟩,Z3460⟩,⟨⟨Z765,Z4614,Z765,Z765⟩,⟨(R u27 Z1571 27),(R Z5789 u112 112),(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R u101 Z2734 101),Z3758⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4062,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u52 Z1008 52),(R (R Z4784 u8 8) u72 72),(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R u121 Z2096 121),(R (R Z6959 u6 6) u70 70),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u52 Z3069 52)⟩,⟨⟨Z488,Z4258,Z488,Z488⟩,⟨Z1193,(R (R (R Z4888 u8 8) u72 72) u112 112),Z1193,Z1193⟩,⟨Z2269,(R (R Z7250 u34 34) u98 98),Z2269,Z2269⟩,Z3270⟩,⟨⟨(R (R Z642 u5 5) u45 45),Z4474,(R (R Z642 u5 5) u45 45),(R (R Z642 u5 5) u45 45)⟩,⟨(R u91 Z1429 91),Z5342,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2453,(R (R Z7754 u34 34) u98 98),Z2453,Z2453⟩,Z3546⟩,⟨⟨Z789,(R Z4654 u112 112),Z789,Z789⟩,⟨(R Z1628 u30 30),(R (R Z6713 u6 6) u70 70),(R Z1628 u30 30),(R Z1628 u30 30)⟩,(R u120 Z2794 120),Z3830⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4098,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1065 u5 5) u53 53),(R (R (R Z4806 u8 8) u72 72) u112 112),(R (R Z1065 u5 5) u53 53),(R (R Z1065 u5 5) u53 53)⟩,⟨Z2156,(R (R (R (R Z6995 u6 6) u34 34) u70 70) u98 98),Z2156,Z2156⟩,(R u121 Z3137 121)⟩,⟨⟨Z512,Z4310,Z512,Z512⟩,⟨(R (R Z1227 u8 8) u56 56),Z4951,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨Z2329,(R (R Z7450 u34 34) u98 98),Z2329,Z2329⟩,(R u120 Z3305 120)⟩,⟨⟨Z684,(R Z4528 u112 112),Z684,Z684⟩,⟨(R u94 Z1528 94),Z5415,(R u94 Z1528 94),(R u94 Z1528 94)⟩,Z2574,Z3614⟩,⟨⟨(R (R Z829 u72 72) u112 112),Z4704,(R (R Z829 u72 72) u112 112),(R (R Z829 u72 72) u112 112)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6759,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,Z2847,Z3880⟩⟩,⟨⟨⟨(R Z189 u72 72),Z4152,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1108,(R (R Z4844 u8 8) u72 72),Z1108,Z1108⟩,⟨Z2207,(R (R Z7021 u6 6) u70 70),Z2207,Z2207⟩,(R u94 Z3193 94)⟩,⟨⟨Z578,Z4368,Z578,Z578⟩,⟨(R u94 Z1351 94),(R Z5066 u112 112),(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨Z2392,(R (R Z7568 u34 34) u98 98),Z2392,Z2392⟩,Z3385⟩,⟨⟨Z733,Z4566,Z733,Z733⟩,⟨(R u94 Z1545 94),Z5496,(R u94 Z1545 94),(R u94 Z1545 94)⟩,(R u52 Z2649 52),Z3708⟩,⟨⟨Z911,(R (R Z4743 u8 8) u72 72),Z911,Z911⟩,⟨Z1823,(R (R Z6900 u6 6) u70 70),Z1823,Z1823⟩,(R u57 Z2915 57),(R (R Z3990 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4030 u8 8) u72 72),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u91 Z971 91),(R (R Z4767 u8 8) u72 72),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1902 101),(R (R Z6933 u6 6) u70 70),(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R u121 Z2973 121)⟩,⟨⟨(R u65 Z437 65),Z4214,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1168,(R (R Z4873 u8 8) u72 72),Z1168,Z1168⟩,⟨Z2242,Z7173,Z2242,Z2242⟩,Z3247⟩,⟨⟨Z610,Z4440,Z610,Z610⟩,⟨(R u27 Z1400 27),Z5184,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2441,(R (R Z7734 u34 34) u98 98),Z2441,Z2441⟩,Z3470⟩,⟨⟨Z772,(R Z4622 u112 112),Z772,Z772⟩,⟨(R u91 Z1585 91),(R Z5799 u112 112),(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u101 Z2742 101),Z3763⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4072,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1021,(R (R Z4791 u8 8) u72 72),Z1021,Z1021⟩,⟨(R u121 Z2109 121),(R (R Z6965 u6 6) u70 70),(R u121 Z2109 121),(R u121 Z2109 121)⟩,Z3097⟩,⟨⟨Z497,Z4270,Z497,Z497⟩,⟨Z1197,(R (R Z4901 u8 8) u72 72),Z1197,Z1197⟩,⟨(R Z2274 u112 112),Z7336,(R Z2274 u112 112),(R Z2274 u112 112)⟩,Z3277⟩,⟨⟨Z648,(R Z4486 u112 112),Z648,Z648⟩,⟨Z1461,Z5372,Z1461,Z1461⟩,⟨Z2458,Z7782,Z2458,Z2458⟩,Z3564⟩,⟨⟨(R Z799 u8 8),(R Z4666 u112 112),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u94 Z1636 94),(R (R Z6719 u6 6) u70 70),(R u94 Z1636 94),(R u94 Z1636 94)⟩,Z2824,Z3860⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4110,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1081,(R (R Z4812 u8 8) u72 72),Z1081,Z1081⟩,⟨(R Z2165 u98 98),(R (R (R (R Z7000 u6 6) u34 34) u70 70) u98 98),(R Z2165 u98 98),(R Z2165 u98 98)⟩,(R u121 Z3144 121)⟩,⟨⟨(R u91 Z541 91),Z4326,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u120 Z1236 120),(R Z5014 u112 112),(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨Z2348,Z7469,Z2348,Z2348⟩,Z3326⟩,⟨⟨(R u94 Z703 94),Z4536,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u94 Z1533 94),Z5462,(R u94 Z1533 94),(R u94 Z1533 94)⟩,(R (R Z2590 u98 98) u116 116),Z3620⟩,⟨⟨(R u65 Z866 65),Z4726,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1773,Z6823,Z1773,Z1773⟩,(R u120 Z2889 120),Z3885⟩⟩,⟨⟨⟨(R Z193 u72 72),(R Z4162 u112 112),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u94 Z1123 94),(R (R Z4850 u8 8) u72 72),(R u94 Z1123 94),(R u94 Z1123 94)⟩,⟨(R Z2217 u123 123),(R (R Z7026 u6 6) u70 70),(R Z2217 u123 123),(R Z2217 u123 123)⟩,Z3198⟩,⟨⟨Z589,Z4386,Z589,Z589⟩,⟨(R u27 Z1363 27),Z5083,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R (R Z2406 u39 39) u45 45),(R (R Z7592 u34 34) u98 98),(R (R Z2406 u39 39) u45 45),(R (R Z2406 u39 39) u45 45)⟩,Z3412⟩,⟨⟨Z751,Z4580,Z751,Z751⟩,⟨(R u94 Z1549 94),(R Z5552 u112 112),(R u94 Z1549 94),(R u94 Z1549 94)⟩,(R u52 Z2656 52),Z3718⟩,⟨⟨Z922,(R (R Z4749 u8 8) u72 72),Z922,Z922⟩,⟨Z1827,(R (R (R (R Z6907 u6 6) u34 34) u70 70) u98 98),Z1827,Z1827⟩,(R u121 Z2932 121),(R (R Z3998 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4008 u8 8) u72 72),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z931,(R (R Z4754 u8 8) u72 72),Z931,Z931⟩,⟨Z1849,(R (R Z6917 u6 6) u70 70),Z1849,Z1849⟩,(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩,⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),Z4178,(R (R (R Z322 u5 5) u8 8) u39 39),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨(R u94 Z1132 94),(R (R Z4857 u8 8) u72 72),(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨Z2223,(R (R Z7036 u6 6) u70 70),Z2223,Z2223⟩,(R u94 Z3203 94)⟩,⟨⟨Z596,Z4398,Z596,Z596⟩,⟨(R u91 Z1380 91),(R Z5141 u112 112),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2427,(R (R Z7646 u34 34) u98 98),Z2427,Z2427⟩,Z3434⟩,⟨⟨Z757,Z4590,Z757,Z757⟩,⟨(R u27 Z1554 27),Z5751,(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u52 Z2667 52),Z3729⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4044 u8 8) u72 72),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z982 91),(R (R Z4775 u8 8) u72 72),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u38 (R u37 Z1913 37) 38),(R (R Z6943 u6 6) u70 70),(R u38 (R u37 Z1913 37) 38),(R u38 (R u37 Z1913 37) 38)⟩,(R u121 Z2978 121)⟩,⟨⟨(R Z455 u89 89),Z4234,(R Z455 u89 89),(R Z455 u89 89)⟩,⟨Z1182,(R (R Z4880 u8 8) u72 72),Z1182,Z1182⟩,⟨Z2253,(R (R Z7205 u34 34) u98 98),Z2253,Z2253⟩,(R Z3260 u123 123)⟩,⟨⟨Z615,Z4450,Z615,Z615⟩,⟨(R u91 Z1422 91),Z5221,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2446,(R (R Z7746 u34 34) u98 98),Z2446,Z2446⟩,Z3512⟩,⟨⟨Z777,Z4638,Z777,Z777⟩,⟨(R u91 Z1596 91),(R Z5840 u112 112),(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u38 Z2770 38),Z3818⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4084,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1036,(R (R Z4798 u8 8) u72 72),Z1036,Z1036⟩,⟨Z2140,(R (R Z6975 u6 6) u70 70),Z2140,Z2140⟩,(R (R Z3103 u116 116) u123 123)⟩,⟨⟨Z504,Z4280,Z504,Z504⟩,⟨Z1202,(R Z4914 u112 112),Z1202,Z1202⟩,⟨(R u101 Z2311 101),Z7387,(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3291⟩,⟨⟨Z668,Z4512,Z668,Z668⟩,⟨(R u94 Z1477 94),Z5379,(R u94 Z1477 94),(R u94 Z1477 94)⟩,⟨(R u121 Z2523 121),Z7807,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3577⟩,⟨⟨Z809,Z4684,Z809,Z809⟩,⟨(R u94 Z1645 94),(R (R Z6728 u6 6) u70 70),(R u94 Z1645 94),(R u94 Z1645 94)⟩,(R u120 Z2833 120),Z3866⟩⟩,⟨⟨⟨Z175,Z4120,Z175,Z175⟩,⟨Z1092,(R (R Z4828 u8 8) u72 72),Z1092,Z1092⟩,⟨Z2175,(R (R Z7010 u6 6) u70 70),Z2175,Z2175⟩,Z3172⟩,⟨⟨(R u91 Z554 91),Z4346,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R (R Z1329 u25 25) u30 30),(R Z5029 u112 112),(R (R Z1329 u25 25) u30 30),(R (R Z1329 u25 25) u30 30)⟩,⟨(R (R Z2377 u102 102) u112 112),(R (R Z7502 u34 34) u98 98),(R (R Z2377 u102 102) u112 112),(R (R Z2377 u102 102) u112 112)⟩,Z3341⟩,⟨⟨(R u94 Z713 94),Z4550,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R u94 Z1538 94),(R Z5481 u112 112),(R u94 Z1538 94),(R u94 Z1538 94)⟩,(R u52 Z2600 52),Z3651⟩,⟨⟨Z894,(R (R Z4734 u8 8) u72 72),Z894,Z894⟩,⟨Z1811,(R (R Z6887 u6 6) u70 70),Z1811,Z1811⟩,(R u120 Z2900 120),(R (R Z3976 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4016 u8 8) u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z935,(R (R Z4758 u8 8) u72 72),Z935,Z935⟩,⟨(R (R Z1865 u98 98) u116 116),(R (R (R (R Z6922 u6 6) u34 34) u70 70) u98 98),(R (R Z1865 u98 98) u116 116),(R (R Z1865 u98 98) u116 116)⟩,(R u57 Z2949 57)⟩,⟨⟨Z343,Z4186,Z343,Z343⟩,⟨(R Z1144 u70 70),(R (R Z4862 u8 8) u72 72),(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨Z2229,(R (R Z7097 u34 34) u98 98),Z2229,Z2229⟩,Z3219⟩,⟨⟨Z603,Z4414,Z603,Z603⟩,⟨(R u91 Z1390 91),Z5171,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R (R Z2433 u103 103) u112 112),Z7661,(R (R Z2433 u103 103) u112 112),(R (R Z2433 u103 103) u112 112)⟩,Z3443⟩,⟨⟨Z761,Z4598,Z761,Z761⟩,⟨(R u27 Z1564 27),Z5774,(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R (R u52 Z2673 52) u56 56),Z3755⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4056,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1001,(R (R Z4781 u8 8) u72 72),Z1001,Z1001⟩,⟨Z2064,(R (R Z6950 u6 6) u70 70),Z2064,Z2064⟩,(R u121 Z2982 121)⟩,⟨⟨Z478,Z4252,Z478,Z478⟩,⟨Z1188,(R (R (R Z4884 u8 8) u72 72) u112 112),Z1188,Z1188⟩,⟨Z2263,Z7221,Z2263,Z2263⟩,Z3265⟩,⟨⟨Z621,Z4466,Z621,Z621⟩,⟨(R u91 Z1426 91),(R Z5296 u112 112),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2450,(R (R Z7751 u34 34) u98 98),Z2450,Z2450⟩,Z3525⟩,⟨⟨Z783,Z4648,Z783,Z783⟩,⟨Z1616,(R Z5851 u112 112),Z1616,Z1616⟩,(R u120 Z2783 120),Z3823⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4092,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1041 u116 116),(R (R Z4803 u8 8) u72 72),(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z2147,(R (R (R (R Z6992 u6 6) u34 34) u70 70) u98 98),Z2147,Z2147⟩,(R u57 Z3118 57)⟩,⟨⟨Z509,Z4304,Z509,Z509⟩,⟨(R (R Z1224 u8 8) u56 56),Z4942,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u101 Z2320 101),(R (R Z7446 u34 34) u98 98),(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u120 Z3299 120)⟩,⟨⟨Z672,Z4522,Z672,Z672⟩,⟨Z1493,Z5403,Z1493,Z1493⟩,⟨Z2537,Z7826,Z2537,Z2537⟩,Z3594⟩,⟨⟨(R Z826 u112 112),Z4692,(R Z826 u112 112),(R Z826 u112 112)⟩,⟨Z1649,Z6750,Z1649,Z1649⟩,(R u120 Z2839 120),Z3875⟩⟩,⟨⟨⟨Z183,Z4136,Z183,Z183⟩,⟨Z1096,(R (R Z4840 u8 8) u72 72),Z1096,Z1096⟩,⟨Z2201,(R (R Z7017 u6 6) u70 70),Z2201,Z2201⟩,(R Z3184 u30 30)⟩,⟨⟨Z560,Z4360,Z560,Z560⟩,⟨(R u94 Z1345 94),(R Z5039 u112 112),(R u94 Z1345 94),(R u94 Z1345 94)⟩,⟨Z2382,(R (R Z7524 u34 34) u98 98),Z2382,Z2382⟩,Z3357⟩,⟨⟨Z726,Z4558,Z726,Z726⟩,⟨(R u94 Z1542 94),(R Z5492 u112 112),(R u94 Z1542 94),(R u94 Z1542 94)⟩,(R (R Z2642 u116 116) u123 123),Z3692⟩,⟨⟨Z906,(R (R Z4740 u8 8) u72 72),Z906,Z906⟩,⟨Z1815,(R (R Z6894 u6 6) u70 70),Z1815,Z1815⟩,(R u120 (R Z2908 u116 116) 120),(R (R Z3984 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z4024 u8 8) u72 72) u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u91 Z964 91),(R (R Z4762 u8 8) u72 72),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 Z1898 101),(R (R Z6927 u6 6) u70 70),(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u57 Z2953 57)⟩,⟨⟨(R Z352 u103 103),Z4202,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1158,(R (R Z4867 u8 8) u72 72),Z1158,Z1158⟩,⟨Z2236,(R (R Z7132 u34 34) u98 98),Z2236,Z2236⟩,(R Z3237 u59 59)⟩,⟨⟨Z607,Z4430,Z607,Z607⟩,⟨(R u27 Z1396 27),(R Z5177 u112 112),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2438,Z7671,Z2438,Z2438⟩,Z3462⟩,⟨⟨Z768,Z4616,Z768,Z768⟩,⟨(R u27 Z1572 27),Z5790,(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R u101 Z2736 101),Z3759⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4066,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1010,(R (R Z4787 u8 8) u72 72),Z1010,Z1010⟩,⟨(R u121 Z2100 121),(R (R (R (R Z6961 u6 6) u34 34) u70 70) u98 98),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R Z3075 u59 59)⟩,⟨⟨Z491,Z4262,Z491,Z491⟩,⟨Z1194,(R (R Z4895 u8 8) u72 72),Z1194,Z1194⟩,⟨(R Z2270 u112 112),(R (R Z7251 u34 34) u98 98),(R Z2270 u112 112),(R Z2270 u112 112)⟩,Z3271⟩,⟨⟨(R (R Z644 u5 5) u45 45),Z4478,(R (R Z644 u5 5) u45 45),(R (R Z644 u5 5) u45 45)⟩,⟨(R u91 Z1430 91),(R Z5366 u112 112),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2454,(R (R Z7756 u34 34) u98 98),Z2454,Z2454⟩,Z3547⟩,⟨⟨Z790,(R Z4656 u112 112),Z790,Z790⟩,⟨(R Z1629 u30 30),(R (R Z6715 u6 6) u70 70),(R Z1629 u30 30),(R Z1629 u30 30)⟩,Z2797,Z3854⟩⟩,⟨⟨⟨Z139,Z4100,Z139,Z139⟩,⟨(R (R Z1068 u5 5) u53 53),(R (R Z4807 u8 8) u72 72),(R (R Z1068 u5 5) u53 53),(R (R Z1068 u5 5) u53 53)⟩,⟨Z2159,(R (R (R (R Z6996 u6 6) u34 34) u70 70) u98 98),Z2159,Z2159⟩,(R u121 Z3138 121)⟩,⟨⟨(R u27 Z518 27),Z4312,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u120 Z1231 120),Z4960,(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨Z2341,(R (R Z7452 u34 34) u98 98),Z2341,Z2341⟩,(R u120 Z3308 120)⟩,⟨⟨Z698,Z4530,Z698,Z698⟩,⟨(R u94 Z1529 94),Z5417,(R u94 Z1529 94),(R u94 Z1529 94)⟩,Z2585,Z3615⟩,⟨⟨(R u1 Z836 1),Z4706,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6773,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R Z2858 u103 103),Z3881⟩⟩,⟨⟨⟨(R Z190 u72 72),Z4154,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R (R Z1119 u6 6) u30 30),(R (R Z4846 u8 8) u72 72),(R (R Z1119 u6 6) u30 30),(R (R Z1119 u6 6) u30 30)⟩,⟨Z2209,(R (R Z7022 u6 6) u70 70),Z2209,Z2209⟩,(R u94 Z3194 94)⟩,⟨⟨Z580,Z4370,Z580,Z580⟩,⟨(R u94 Z1352 94),Z5072,(R u94 Z1352 94),(R u94 Z1352 94)⟩,⟨Z2401,Z7570,Z2401,Z2401⟩,Z3386⟩,⟨⟨Z739,Z4568,Z739,Z739⟩,⟨(R u94 Z1546 94),Z5506,(R u94 Z1546 94),(R u94 Z1546 94)⟩,(R u52 Z2650 52),Z3710⟩,⟨⟨Z913,(R (R (R Z4744 u8 8) u72 72) u112 112),Z913,Z913⟩,⟨(R u52 Z1824 52),(R (R Z6901 u6 6) u70 70),(R u52 Z1824 52),(R u52 Z1824 52)⟩,(R u57 Z2917 57),(R (R Z3992 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4032 u8 8) u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u91 Z973 91),(R (R Z4768 u8 8) u72 72),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1903 101),(R (R Z6934 u6 6) u70 70),(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R u121 Z2974 121)⟩,⟨⟨(R u65 Z441 65),Z4218,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1175,(R (R Z4874 u8 8) u72 72),Z1175,Z1175⟩,⟨Z2244,Z7182,Z2244,Z2244⟩,Z3251⟩,⟨⟨Z611,(R Z4442 u112 112),Z611,Z611⟩,⟨(R u27 Z1401 27),Z5191,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2442,(R (R Z7736 u34 34) u98 98),Z2442,Z2442⟩,Z3472⟩,⟨⟨Z773,(R Z4624 u112 112),Z773,Z773⟩,⟨(R u91 Z1586 91),(R Z5817 u112 112),(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u101 Z2745 101),Z3764⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4076,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1026,(R (R (R Z4792 u8 8) u72 72) u112 112),Z1026,Z1026⟩,⟨Z2112,(R (R Z6966 u6 6) u70 70),Z2112,Z2112⟩,(R (R Z3099 u116 116) u123 123)⟩,⟨⟨Z498,Z4272,Z498,Z498⟩,⟨Z1198,(R (R Z4902 u8 8) u72 72),Z1198,Z1198⟩,⟨(R Z2275 u112 112),Z7337,(R Z2275 u112 112),(R Z2275 u112 112)⟩,Z3280⟩,⟨⟨Z650,(R Z4488 u112 112),Z650,Z650⟩,⟨(R (R Z1469 u25 25) u30 30),Z5373,(R (R Z1469 u25 25) u30 30),(R (R Z1469 u25 25) u30 30)⟩,⟨Z2460,Z7797,Z2460,Z2460⟩,Z3569⟩,⟨⟨(R Z801 u8 8),(R Z4668 u112 112),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1640,(R (R (R (R Z6721 u6 6) u34 34) u70 70) u98 98),Z1640,Z1640⟩,(R (R (R Z2827 u39 39) u53 53) u56 56),Z3861⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4112,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1083,(R (R Z4814 u8 8) u72 72),Z1083,Z1083⟩,⟨(R Z2167 u98 98),(R (R Z7002 u6 6) u70 70),(R Z2167 u98 98),(R Z2167 u98 98)⟩,(R u121 Z3149 121)⟩,⟨⟨(R u91 Z544 91),Z4328,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u120 Z1240 120),Z5021,(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨Z2361,Z7472,Z2361,Z2361⟩,Z3331⟩,⟨⟨Z704,Z4542,Z704,Z704⟩,⟨(R u94 Z1534 94),Z5463,(R u94 Z1534 94),(R u94 Z1534 94)⟩,(R (R Z2591 u98 98) u116 116),Z3642⟩,⟨⟨(R u65 Z868 65),Z4728,(R u65 Z868 65),(R u65 Z868 65)⟩,⟨(R (R Z1786 u33 33) u39 39),(R (R Z6839 u34 34) u98 98),(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,(R u120 Z2893 120),Z3886⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),(R Z4164 u112 112),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1125,(R (R (R Z4852 u8 8) u72 72) u112 112),Z1125,Z1125⟩,⟨(R Z2219 u123 123),(R (R Z7028 u6 6) u70 70),(R Z2219 u123 123),(R Z2219 u123 123)⟩,(R u94 Z3199 94)⟩,⟨⟨Z590,Z4388,Z590,Z590⟩,⟨(R u27 Z1365 27),Z5085,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R Z2407 u39 39),(R (R Z7595 u34 34) u98 98),(R Z2407 u39 39),(R Z2407 u39 39)⟩,Z3413⟩,⟨⟨Z752,Z4582,Z752,Z752⟩,⟨(R u94 Z1550 94),(R Z5732 u112 112),(R u94 Z1550 94),(R u94 Z1550 94)⟩,(R u52 Z2657 52),Z3719⟩,⟨⟨Z924,(R (R Z4750 u8 8) u72 72),Z924,Z924⟩,⟨(R u52 Z1828 52),(R (R Z6909 u6 6) u70 70),(R u52 Z1828 52),(R u52 Z1828 52)⟩,(R u121 Z2933 121),(R (R Z4000 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4010 u8 8) u72 72),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z932,(R (R Z4755 u8 8) u72 72),Z932,Z932⟩,⟨Z1851,(R (R Z6918 u6 6) u70 70),Z1851,Z1851⟩,Z2946⟩,⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),Z4180,(R (R (R Z323 u5 5) u8 8) u39 39),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨Z1134,(R (R Z4858 u8 8) u72 72),Z1134,Z1134⟩,⟨Z2224,Z7056,Z2224,Z2224⟩,(R u94 Z3204 94)⟩,⟨⟨Z598,Z4402,Z598,Z598⟩,⟨(R u91 Z1381 91),Z5145,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R (R Z2429 u103 103) u112 112),(R (R Z7649 u34 34) u98 98),(R (R Z2429 u103 103) u112 112),(R (R Z2429 u103 103) u112 112)⟩,Z3437⟩,⟨⟨Z758,Z4592,Z758,Z758⟩,⟨(R u27 Z1558 27),Z5752,(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R (R u52 Z2668 52) u56 56),Z3750⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4046 u8 8) u72 72),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z985,(R (R Z4776 u8 8) u72 72),Z985,Z985⟩,⟨Z2011,(R (R Z6945 u6 6) u70 70),Z2011,Z2011⟩,(R u121 Z2979 121)⟩,⟨⟨Z459,Z4242,Z459,Z459⟩,⟨Z1184,(R (R Z4881 u8 8) u72 72),Z1184,Z1184⟩,⟨Z2257,Z7207,Z2257,Z2257⟩,(R Z3262 u123 123)⟩,⟨⟨Z616,Z4460,Z616,Z616⟩,⟨(R u91 Z1423 91),(R Z5228 u112 112),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2447,(R (R Z7747 u34 34) u98 98),Z2447,Z2447⟩,Z3517⟩,⟨⟨Z778,Z4640,Z778,Z778⟩,⟨(R u91 Z1597 91),(R Z5844 u112 112),(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2771,Z3820⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4086,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1037 u116 116),(R (R Z4799 u8 8) u72 72),(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R Z2141 u34 34),(R (R Z6976 u6 6) u70 70),(R Z2141 u34 34),(R Z2141 u34 34)⟩,Z3105⟩,⟨⟨Z506,(R Z4286 u112 112),Z506,Z506⟩,⟨Z1203,Z4922,Z1203,Z1203⟩,⟨(R u101 Z2313 101),(R (R Z7401 u34 34) u98 98),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3294⟩,⟨⟨Z669,Z4514,Z669,Z669⟩,⟨(R u94 Z1481 94),(R Z5397 u112 112),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u121 Z2525 121),Z7811,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3589⟩,⟨⟨Z815,Z4686,Z815,Z815⟩,⟨(R u94 Z1646 94),(R (R Z6730 u6 6) u70 70),(R u94 Z1646 94),(R u94 Z1646 94)⟩,(R u120 Z2834 120),Z3868⟩⟩,⟨⟨⟨Z176,Z4126,Z176,Z176⟩,⟨Z1093,(R (R Z4829 u8 8) u72 72),Z1093,Z1093⟩,⟨(R Z2193 u59 59),(R (R Z7011 u6 6) u70 70),(R Z2193 u59 59),(R Z2193 u59 59)⟩,(R Z3180 u30 30)⟩,⟨⟨(R u91 Z555 91),Z4348,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R (R Z1330 u25 25) u30 30),Z5030,(R (R Z1330 u25 25) u30 30),(R (R Z1330 u25 25) u30 30)⟩,⟨(R (R Z2379 u102 102) u112 112),Z7504,(R (R Z2379 u102 102) u112 112),(R (R Z2379 u102 102) u112 112)⟩,Z3351⟩,⟨⟨(R u94 Z716 94),Z4552,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u94 Z1539 94),Z5487,(R u94 Z1539 94),(R u94 Z1539 94)⟩,Z2632,Z3689⟩,⟨⟨Z896,(R (R Z4735 u8 8) u72 72),Z896,Z896⟩,⟨(R Z1812 u103 103),(R (R Z6888 u6 6) u70 70),(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R u120 Z2901 120),(R (R Z3978 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4018 u8 8) u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z936,(R (R Z4759 u8 8) u72 72),Z936,Z936⟩,⟨(R (R Z1867 u98 98) u116 116),(R (R Z6924 u6 6) u70 70),(R (R Z1867 u98 98) u116 116),(R (R Z1867 u98 98) u116 116)⟩,(R u57 Z2950 57)⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4188,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1148,(R (R Z4863 u8 8) u72 72),Z1148,Z1148⟩,⟨Z2230,(R (R Z7108 u34 34) u98 98),Z2230,Z2230⟩,(R Z3232 u59 59)⟩,⟨⟨Z604,Z4416,Z604,Z604⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R Z5172 u112 112),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨(R Z2434 u103 103),Z7662,(R Z2434 u103 103),(R Z2434 u103 103)⟩,Z3446⟩,⟨⟨Z763,Z4600,Z763,Z763⟩,⟨(R u27 Z1565 27),Z5776,(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R u101 Z2729 101),Z3756⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4058,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u52 Z1002 52),(R (R Z4782 u8 8) u72 72),(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R u57 Z2067 57),(R (R Z6952 u6 6) u70 70),(R u57 Z2067 57),(R u57 Z2067 57)⟩,Z2998⟩,⟨⟨Z481,Z4254,Z481,Z481⟩,⟨Z1189,(R (R (R Z4886 u8 8) u72 72) u112 112),Z1189,Z1189⟩,⟨Z2264,(R (R Z7228 u34 34) u98 98),Z2264,Z2264⟩,Z3267⟩,⟨⟨Z630,Z4468,Z630,Z630⟩,⟨(R u91 Z1427 91),(R Z5297 u112 112),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2451,(R (R Z7752 u34 34) u98 98),Z2451,Z2451⟩,Z3531⟩,⟨⟨Z784,(R Z4650 u112 112),Z784,Z784⟩,⟨Z1626,(R Z5852 u112 112),Z1626,Z1626⟩,(R u120 Z2790 120),Z3824⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4094 u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1042,(R (R Z4804 u8 8) u72 72),Z1042,Z1042⟩,⟨Z2150,(R (R (R (R Z6993 u6 6) u34 34) u70 70) u98 98),Z2150,Z2150⟩,(R u121 Z3132 121)⟩,⟨⟨Z510,Z4306,Z510,Z510⟩,⟨(R (R Z1225 u8 8) u56 56),Z4944,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u101 Z2322 101),(R (R Z7447 u34 34) u98 98),(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u120 Z3301 120)⟩,⟨⟨Z675,Z4524,Z675,Z675⟩,⟨(R Z1499 u89 89),Z5405,(R Z1499 u89 89),(R Z1499 u89 89)⟩,⟨Z2541,Z7835,Z2541,Z2541⟩,Z3596⟩,⟨⟨(R (R Z827 u72 72) u112 112),Z4700,(R (R Z827 u72 72) u112 112),(R (R Z827 u72 72) u112 112)⟩,⟨Z1651,(R (R Z6754 u34 34) u98 98),Z1651,Z1651⟩,(R u120 Z2841 120),Z3876⟩⟩,⟨⟨⟨Z187,Z4138,Z187,Z187⟩,⟨Z1099,(R (R Z4841 u8 8) u72 72),Z1099,Z1099⟩,⟨Z2203,(R (R Z7019 u6 6) u70 70),Z2203,Z2203⟩,(R u94 Z3188 94)⟩,⟨⟨Z565,Z4364,Z565,Z565⟩,⟨Z1347,(R Z5041 u112 112),Z1347,Z1347⟩,⟨Z2388,(R (R Z7525 u34 34) u98 98),Z2388,Z2388⟩,Z3382⟩,⟨⟨Z728,(R Z4562 u112 112),Z728,Z728⟩,⟨(R u94 Z1543 94),(R Z5493 u112 112),(R u94 Z1543 94),(R u94 Z1543 94)⟩,(R (R Z2644 u116 116) u123 123),Z3694⟩,⟨⟨Z907,(R (R Z4741 u8 8) u72 72),Z907,Z907⟩,⟨(R Z1817 u103 103),(R (R Z6895 u6 6) u70 70),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u120 (R Z2910 u116 116) 120),(R (R Z3986 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4026 u8 8) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z967 91),(R (R Z4765 u8 8) u72 72),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1899 101),(R (R Z6931 u6 6) u70 70),(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u57 Z2955 57)⟩,⟨⟨(R u1 Z411 1),Z4206,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1164,(R (R Z4868 u8 8) u72 72),Z1164,Z1164⟩,⟨Z2239,(R (R Z7135 u34 34) u98 98),Z2239,Z2239⟩,Z3240⟩,⟨⟨Z608,Z4432,Z608,Z608⟩,⟨(R u27 Z1397 27),Z5178,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2439,Z7673,Z2439,Z2439⟩,Z3463⟩,⟨⟨Z770,Z4618,Z770,Z770⟩,⟨(R u91 Z1580 91),Z5793,(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u101 Z2738 101),Z3760⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4068,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1016,(R (R Z4789 u8 8) u72 72),Z1016,Z1016⟩,⟨(R u121 Z2102 121),(R (R Z6962 u6 6) u70 70),(R u121 Z2102 121),(R u121 Z2102 121)⟩,Z3090⟩,⟨⟨Z492,Z4264,Z492,Z492⟩,⟨Z1195,(R (R Z4896 u8 8) u72 72),Z1195,Z1195⟩,⟨(R Z2271 u112 112),Z7294,(R Z2271 u112 112),(R Z2271 u112 112)⟩,Z3274⟩,⟨⟨Z645,Z4482,Z645,Z645⟩,⟨Z1446,Z5370,Z1446,Z1446⟩,⟨Z2455,(R (R Z7758 u34 34) u98 98),Z2455,Z2455⟩,Z3550⟩,⟨⟨Z793,(R Z4662 u112 112),Z793,Z793⟩,⟨(R u94 Z1634 94),(R (R Z6717 u6 6) u70 70),(R u94 Z1634 94),(R u94 Z1634 94)⟩,(R Z2804 u102 102),Z3858⟩⟩,⟨⟨⟨Z141,Z4102,Z141,Z141⟩,⟨Z1070,(R (R Z4810 u8 8) u72 72),Z1070,Z1070⟩,⟨Z2162,(R (R (R (R Z6998 u6 6) u34 34) u70 70) u98 98),Z2162,Z2162⟩,(R u121 Z3142 121)⟩,⟨⟨(R u27 Z522 27),Z4314,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1232,Z4988,Z1232,Z1232⟩,⟨Z2342,Z7454,Z2342,Z2342⟩,(R Z3313 u112 112)⟩,⟨⟨(R u94 Z700 94),Z4532,(R u94 Z700 94),(R u94 Z700 94)⟩,⟨(R u94 Z1530 94),(R Z5457 u112 112),(R u94 Z1530 94),(R u94 Z1530 94)⟩,(R (R Z2588 u98 98) u116 116),Z3616⟩,⟨⟨(R u65 Z859 65),Z4722,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z6796 u34 34) u98 98),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R u120 Z2887 120),Z3882⟩⟩,⟨⟨⟨Z191,Z4156,Z191,Z191⟩,⟨(R (R Z1120 u6 6) u30 30),(R (R Z4847 u8 8) u72 72),(R (R Z1120 u6 6) u30 30),(R (R Z1120 u6 6) u30 30)⟩,⟨Z2211,(R (R Z7024 u6 6) u70 70),Z2211,Z2211⟩,Z3196⟩,⟨⟨Z583,Z4378,Z583,Z583⟩,⟨Z1353,(R Z5081 u112 112),Z1353,Z1353⟩,⟨(R (R Z2403 u39 39) u45 45),Z7571,(R (R Z2403 u39 39) u45 45),(R (R Z2403 u39 39) u45 45)⟩,Z3388⟩,⟨⟨Z747,Z4570,Z747,Z747⟩,⟨(R u94 Z1547 94),Z5507,(R u94 Z1547 94),(R u94 Z1547 94)⟩,(R u52 Z2651 52),Z3713⟩,⟨⟨Z918,(R (R Z4745 u8 8) u72 72),Z918,Z918⟩,⟨Z1825,(R (R Z6902 u6 6) u70 70),Z1825,Z1825⟩,(R u57 Z2924 57),(R (R Z3994 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4038 u8 8) u72 72),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u91 Z977 91),(R (R Z4772 u8 8) u72 72),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R (R u101 Z1904 101) u102 102) u103 103),(R (R (R (R Z6936 u6 6) u34 34) u70 70) u98 98),(R (R (R u101 Z1904 101) u102 102) u103 103),(R (R (R u101 Z1904 101) u102 102) u103 103)⟩,(R u121 Z2975 121)⟩,⟨⟨(R u65 Z443 65),Z4222,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1176,(R (R Z4875 u8 8) u72 72),Z1176,Z1176⟩,⟨Z2248,Z7188,Z2248,Z2248⟩,Z3257⟩,⟨⟨Z612,(R Z4444 u112 112),Z612,Z612⟩,⟨(R u27 Z1403 27),Z5198,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2443,(R (R Z7739 u34 34) u98 98),Z2443,Z2443⟩,Z3475⟩,⟨⟨Z774,Z4626,Z774,Z774⟩,⟨(R u91 Z1590 91),(R Z5818 u112 112),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u101 Z2746 101),Z3793⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4078,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1027,(R (R Z4793 u8 8) u72 72),Z1027,Z1027⟩,⟨Z2117,(R (R Z6970 u6 6) u70 70),Z2117,Z2117⟩,(R (R Z3100 u116 116) u123 123)⟩,⟨⟨Z499,Z4274,Z499,Z499⟩,⟨Z1199,(R (R Z4903 u8 8) u72 72),Z1199,Z1199⟩,⟨(R u101 Z2304 101),Z7338,(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3283⟩,⟨⟨Z660,Z4494,Z660,Z660⟩,⟨(R (R Z1470 u25 25) u30 30),(R Z5375 u112 112),(R (R Z1470 u25 25) u30 30),(R (R Z1470 u25 25) u30 30)⟩,⟨Z2461,Z7798,Z2461,Z2461⟩,Z3570⟩,⟨⟨(R Z803 u8 8),(R Z4670 u112 112),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1642,(R (R Z6724 u6 6) u70 70),Z1642,Z1642⟩,(R (R (R Z2829 u39 39) u53 53) u56 56),Z3862⟩⟩,⟨⟨⟨Z165,Z4114,Z165,Z165⟩,⟨Z1086,(R (R Z4816 u8 8) u72 72),Z1086,Z1086⟩,⟨(R Z2168 u98 98),(R (R Z7003 u6 6) u70 70),(R Z2168 u98 98),(R Z2168 u98 98)⟩,(R u121 Z3150 121)⟩,⟨⟨(R u91 Z546 91),Z4334,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u120 Z1242 120),(R Z5022 u112 112),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨Z2362,Z7474,Z2362,Z2362⟩,Z3333⟩,⟨⟨(R u94 Z707 94),Z4544,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u94 Z1535 94),(R Z5474 u112 112),(R u94 Z1535 94),(R u94 Z1535 94)⟩,(R Z2592 u98 98),Z3645⟩,⟨⟨(R u65 Z875 65),Z4730,(R u65 Z875 65),(R u65 Z875 65)⟩,⟨(R (R Z1787 u33 33) u39 39),(R (R Z6840 u34 34) u98 98),(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,(R u120 Z2894 120),Z3891⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z4166,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u94 Z1126 94),(R (R Z4853 u8 8) u72 72),(R u94 Z1126 94),(R u94 Z1126 94)⟩,⟨(R Z2220 u123 123),(R (R Z7029 u6 6) u70 70),(R Z2220 u123 123),(R Z2220 u123 123)⟩,(R u94 Z3200 94)⟩,⟨⟨Z592,Z4390,Z592,Z592⟩,⟨(R u27 Z1372 27),Z5093,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2420,(R (R Z7643 u34 34) u98 98),Z2420,Z2420⟩,Z3417⟩,⟨⟨Z753,Z4584,Z753,Z753⟩,⟨(R u94 Z1551 94),(R Z5735 u112 112),(R u94 Z1551 94),(R u94 Z1551 94)⟩,(R u52 Z2661 52),Z3722⟩,⟨⟨Z925,(R (R Z4751 u8 8) u72 72),Z925,Z925⟩,⟨(R u52 Z1835 52),(R (R Z6910 u6 6) u70 70),(R u52 Z1835 52),(R u52 Z1835 52)⟩,(R u121 Z2939 121),(R (R Z4002 u8 8) u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24929 ok24929)
