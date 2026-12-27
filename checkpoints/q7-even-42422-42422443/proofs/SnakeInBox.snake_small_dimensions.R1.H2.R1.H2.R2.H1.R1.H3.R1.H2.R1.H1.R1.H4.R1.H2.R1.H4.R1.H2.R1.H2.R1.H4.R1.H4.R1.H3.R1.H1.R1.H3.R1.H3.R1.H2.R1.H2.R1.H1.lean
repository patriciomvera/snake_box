import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s37974 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1040503) (lf 720657308803399700) (lf 90117)) (node (lf 106113677910169) (lf 3441023) (lf 106113677910169) (lf 106113677910169)) (node (lf 4228341791) (lf 8855392004271011168284) (lf 4228341791) (lf 4228341791)) (node (lf 53332689936415) (lf 135800424169504) (lf 53332689936415) (lf 53332689936415))) (node (node (lf 927837191354310790) (lf 14093884494345342271550) (lf 738678305187987488) (lf 927837191354310790)) (node (lf 128104984289445) (lf 878300894658461736) (lf 128104984289445) (lf 128104984289445)) (node (lf 7896134315035445444742) (lf 8486313014205142695976) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1099008067021611234) (lf 6493893502061884063756) (lf 1099008067021611234) (lf 1099008067021611234))) (node (node (lf 10671546503) (lf 3277083) (lf 891809487940780080) (lf 10671546503)) (node (lf 62126769446953) (lf 1135014321366990912) (lf 62126769446953) (lf 62126769446953)) (node (lf 1695823) (lf 8412670162993851039802) (lf 1695823) (lf 1695823)) (node (lf 9150666052579048063176) (lf 846753701665669132) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 121506572230797) (lf 3408215) (lf 129749620490308) (lf 121506572230797)) (node (lf 4362543129) (lf 9371846792941266337816) (lf 4362543129) (lf 4362543129)) (node (lf 66526963769431) (lf 8855473108646722584676) (lf 66526963769431) (lf 66526963769431)) (node (lf 62129856913457) (lf 7305631307199385174030) (lf 62129856913457) (lf 62129856913457)))) (node (node (node (lf 1335443) (lf 9445854497302812360888) (lf 8117414150532183326740) (lf 1335443)) (node (lf 1351843) (lf 900827138058944536) (lf 1351843) (lf 1351843)) (node (lf 35738221944865) (lf 9298185919634883772444) (lf 35738221944865) (lf 35738221944865)) (node (lf 9371954918371161194654) (lf 1071955129416925232) (lf 9371954918371161194654) (lf 9371954918371161194654))) (node (node (lf 5436219405) (lf 141304358969537) (lf 87966836359200) (lf 5436219405)) (node (lf 1548465) (lf 1116999921246863400) (lf 1548465) (lf 1548465)) (node (lf 5436416069) (lf 9150449844055423057960) (lf 5436416069) (lf 5436416069)) (node (lf 9076870068535266394310) (lf 6936642381429482881036) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 101165808427158) (lf 3375413) (lf 96762929479728) (lf 101165808427158)) (node (lf 483379) (lf 1035944475614822484) (lf 483379) (lf 483379)) (node (lf 16040714383) (lf 9150611983537613340730) (lf 16040714383) (lf 16040714383)) (node (lf 62129722712165) (lf 891789697939456012) (lf 62129722712165) (lf 62129722712165))) (node (node (lf 8117414155484147122316) (lf 3440993) (lf 1044943972181147718) (lf 8117414155484147122316)) (node (lf 11584834534455804051482) (lf 8412426952121298173980) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 6376104027) (lf 1112492471449255948) (lf 6376104027) (lf 6376104027)) (node (lf 132507057856689) (lf 792711604306575374) (lf 132507057856689) (lf 132507057856689)))) (node (node (node (lf 11074183301) (lf 16846119099) (lf 720660608680460314) (lf 11074183301)) (node (lf 11342749829) (lf 878307490923020316) (lf 11342749829) (lf 11342749829)) (node (lf 106115288670369) (lf 9150341752166807830558) (lf 106115288670369) (lf 106115288670369)) (node (lf 12986944728738600517664) (lf 135805524607044) (lf 12986944728738600517664) (lf 12986944728738600517664))) (node (node (lf 83417800140907063963435012) (lf 9482770506747171569856) (lf 8191345248612301635616) (lf 83417800140907063963435012)) (node (lf 15906349221) (lf 878304193998700596) (lf 15906349221) (lf 15906349221)) (node (lf 647235) (lf 9150548923247225389096) (lf 647235) (lf 647235)) (node (lf 66528037642341) (lf 6493974566855176880140) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 981886983818403986) (lf 3350935) (lf 8781641067768174051376) (lf 981886983818403986)) (node (lf 9002857885867424759956) (lf 1117015865977405536) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 51133264076869) (lf 9150593976835685220424) (lf 51133264076869) (lf 51133264076869)) (node (lf 16980484325) (lf 1044912086343942156) (lf 16980484325) (lf 16980484325))) (node (node (lf 122606352326807) (lf 3309933) (lf 1044956066809086032) (lf 122606352326807)) (node (lf 68723570860061) (lf 9150341751067296202780) (lf 68723570860061) (lf 68723570860061)) (node (lf 68725987057755) (lf 806232303759261710) (lf 68725987057755) (lf 68725987057755)) (node (lf 2007251) (lf 8781496933888400261134) (lf 2007251) (lf 2007251)))) (node (node (node (lf 598057) (lf 141304224719037) (lf 84667764604954) (lf 598057)) (node (lf 11745419427) (lf 878300893987373086) (lf 11745419427) (lf 11745419427)) (node (lf 1859779) (lf 9298113863140357341214) (lf 1859779) (lf 1859779)) (node (lf 8634112179769926238370) (lf 130853897093200) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 6641530511650192507012) (lf 3260685) (lf 891802891542118436) (lf 6641530511650192507012)) (node (lf 11745419407) (lf 963877535123947578) (lf 11745419407) (lf 11745419407)) (node (lf 1925339) (lf 7896107279136445759534) (lf 1925339) (lf 1925339)) (node (lf 128108608659625) (lf 8707601870102859120652) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 33537319477261) (lf 3260743) (lf 103359999246396) (lf 33537319477261)) (node (lf 1564851) (lf 1135043458626453624) (lf 1564851) (lf 1564851)) (node (lf 52232775721031) (lf 8855446078252865290324) (lf 52232775721031) (lf 52232775721031)) (node (lf 140203907735783) (lf 6493920524759159963662) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 2214846489) (lf 3408249) (lf 140752387293272) (lf 2214846489)) (node (lf 106115557138589) (lf 8412553052910864777244) (lf 106115557138589) (lf 106115557138589)) (node (lf 139103053766813) (lf 135799618863124) (lf 139103053766813) (lf 139103053766813)) (node (lf 8389566549) (lf 1044913185855569934) (lf 8389566549) (lf 8389566549))))) (node (node (node (node (lf 286731) (lf 2089207) (lf 6493992585651732906004) (lf 286731)) (node (lf 123705863938201) (lf 107212584452107) (lf 123705863938201) (lf 123705863938201)) (node (lf 8523341855) (lf 8265105201110486532124) (lf 8523341855) (lf 8523341855)) (node (lf 105784551419033653416149022) (lf 891811143516471332) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 5435940877) (lf 141304358887615) (lf 792721501253402656) (lf 5435940877)) (node (lf 8560118009301034123428) (lf 878307491728326696) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 44535120453701) (lf 7084387486198430908456) (lf 44535120453701) (lf 44535120453701)) (node (lf 1099008066820260004) (lf 639588118269378572) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 2214797333) (lf 3440927) (lf 999895880608284720) (lf 2214797333)) (node (lf 11879702697) (lf 1008916280780783688) (lf 11879702697) (lf 11879702697)) (node (lf 5436465167) (lf 9298113878533520130106) (lf 5436465167) (lf 5436465167)) (node (lf 9150666052578913616040) (lf 8707709956493916209164) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 121506840682645) (lf 3490139) (lf 129749620555844) (lf 121506840682645)) (node (lf 12953526453) (lf 8265105198911463276568) (lf 12953526453) (lf 12953526453)) (node (lf 66526426882073) (lf 9150666050922397696102) (lf 66526426882073) (lf 66526426882073)) (node (lf 62129722499121) (lf 8560009904213916385294) (lf 62129722499121) (lf 62129722499121)))) (node (node (node (lf 1089541) (lf 2056315) (lf 990873288056635412) (lf 1089541)) (node (lf 1351717) (lf 1026927927625547800) (lf 1351717) (lf 1351717)) (node (lf 11806208975238779568160) (lf 9298194926834138529820) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1843297) (lf 103366106153020) (lf 1843297) (lf 1843297))) (node (node (lf 5436219425) (lf 141304224751857) (lf 140748226330656) (lf 5436219425)) (node (lf 1351821) (lf 878304193596047406) (lf 1351821) (lf 1351821)) (node (lf 57730333810761) (lf 8412616109902717845544) (lf 57730333810761) (lf 57730333810761)) (node (lf 9076870067985174806694) (lf 8781316788803793485836) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 50029859676187) (lf 3506485) (lf 1062946276331094064) (lf 50029859676187)) (node (lf 1466515) (lf 1144030866671910996) (lf 1466515) (lf 1466515)) (node (lf 7583965257) (lf 8412616123096857378880) (lf 7583965257) (lf 7583965257)) (node (lf 62129722662989) (lf 8707754992490189996044) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 52229017165851) (lf 3391845) (lf 8781650087062056714310) (lf 52229017165851)) (node (lf 105016045559963) (lf 9297870667660967264284) (lf 105016045559963) (lf 105016045559963)) (node (lf 6376087579) (lf 98415686582284) (lf 6376087579) (lf 6376087579)) (node (lf 1085498367919587504) (lf 8117360104038119899150) (lf 1085498367919587504) (lf 1085498367919587504)))) (node (node (node (lf 581639) (lf 68726792364093) (lf 6936768489915630878746) (lf 581639)) (node (lf 15369412773) (lf 1008892084880957468) (lf 15369412773) (lf 15369412773)) (node (lf 7121298999747529801888) (lf 7896044219945569435678) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 141302345490653) (lf 1112519963132674118) (lf 141302345490653) (lf 141302345490653))) (node (node (lf 83418980840616371454885892) (lf 3162371) (lf 792723698934480932) (lf 83418980840616371454885892)) (node (lf 1433647) (lf 963877534721294388) (lf 1433647) (lf 1433647)) (node (lf 876611) (lf 8855464068462118993960) (lf 876611) (lf 876611)) (node (lf 66527500738601) (lf 720652911562194956) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 18143888236557) (lf 3473729) (lf 8781695110963702595632) (lf 18143888236557)) (node (lf 466983) (lf 1080989267981631588) (lf 466983) (lf 466983)) (node (lf 102762974726248130400632852) (lf 9150611991234194735176) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 69826572574827) (lf 8191345237617185357836) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 87421577519247) (lf 3285391) (lf 1044957166320730192) (lf 87421577519247)) (node (lf 68723570810909) (lf 7379481341585722294300) (lf 68723570810909) (lf 68723570810909)) (node (lf 68725987057749) (lf 806241099852414990) (lf 68725987057749) (lf 68725987057749)) (node (lf 2056419) (lf 1062927584633323534) (lf 2056419) (lf 2056419)))) (node (node (node (lf 122891) (lf 139104664527069) (lf 84668301574170) (lf 122891)) (node (lf 15503515783) (lf 954870333990141982) (lf 15503515783) (lf 15503515783)) (node (lf 97926681079912863791333380) (lf 9298185920734395400222) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 59930430971973) (lf 135804584968280) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 7822230220957683957892) (lf 3178773) (lf 1044925280483409956) (lf 7822230220957683957892)) (node (lf 16040452239) (lf 1080971125435793466) (lf 16040452239) (lf 16040452239)) (node (lf 7315529805) (lf 9371846805035894243374) (lf 7315529805) (lf 7315529805)) (node (lf 136904835915977) (lf 7305703363693911605260) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 51129237020685) (lf 3195211) (lf 1062952873400860732) (lf 51129237020685)) (node (lf 1564823) (lf 6641584554839210524696) (lf 1564823) (lf 1564823)) (node (lf 122609976631495) (lf 9298239993616737894484) (lf 122609976631495) (lf 122609976631495)) (node (lf 140203773452463) (lf 8781316789903305113614) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 53330676293663) (lf 3506553) (lf 8781713156148537688168) (lf 53330676293663)) (node (lf 139101174472861) (lf 9297996768450533867548) (lf 139101174472861) (lf 139101174472861)) (node (lf 139103053717661) (lf 1112492472388780058) (lf 139103053717661) (lf 139103053717661)) (node (lf 7852433461) (lf 8781641049076476379150) (lf 7852433461) (lf 7852433461))))) (node (node (node (node (lf 77978150488493595035746308) (lf 13872496543863466164312) (lf 792714903646765076) (lf 77978150488493595035746308)) (node (lf 1008894837821505688) (lf 138551552344075) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 17114341567) (lf 8412724189696705167388) (lf 17114341567) (lf 17114341567)) (node (lf 140202833862871) (lf 98418102501424) (lf 140202833862871) (lf 140202833862871))) (node (node (lf 3288604687) (lf 9445881521099733975230) (lf 8707655924293503942688) (lf 3288604687)) (node (lf 1044936280432255140) (lf 963877533915988008) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 48933703852103) (lf 8412553059507934543912) (lf 48933703852103) (lf 48933703852103)) (node (lf 108203214782563847118798918) (lf 8559928838321111941132) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 5973155865) (lf 3408169) (lf 140749300072496) (lf 5973155865)) (node (lf 132503030849705) (lf 1117002671837872200) (lf 132503030849705) (lf 132503030849705)) (node (lf 7449862223) (lf 9150548933142830039098) (lf 7449862223) (lf 7449862223)) (node (lf 15906726115) (lf 76971720081420) (lf 15906726115) (lf 15906726115))) (node (node (lf 103914386137229) (lf 3277149) (lf 1071984262045827140) (lf 103914386137229)) (node (lf 12953526441) (lf 6198817663272125448220) (lf 12953526441) (lf 12953526441)) (node (lf 66526426865737) (lf 806229005090111500) (lf 66526426865737) (lf 66526426865737)) (node (lf 13577312605488242360368) (lf 6493992582353198022670) (lf 13577312605488242360368) (lf 13577312605488242360368)))) (node (node (node (lf 565253) (lf 8523833451) (lf 140747421122580) (lf 565253)) (node (lf 10773132748219717271556) (lf 1135014318682636312) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 106115691323553) (lf 9372026939125384740892) (lf 106115691323553) (lf 106115691323553)) (node (lf 53332690018385) (lf 5369266227) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 10403111059) (lf 141304224686273) (lf 999887084515360800) (lf 10403111059)) (node (lf 1941645) (lf 963877534318641198) (lf 1941645) (lf 1941645)) (node (lf 15570903238) (lf 9371846801737359360040) (lf 15570903238) (lf 15570903238)) (node (lf 57731273498697) (lf 6936669403027247153164) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 85232590957988797898440714) (lf 3522871) (lf 999895880608448560) (lf 85232590957988797898440714)) (node (lf 93091568025198314593337380) (lf 1035945575126450262) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5839167571) (lf 8265096218100487585864) (lf 5839167571) (lf 5839167571)) (node (lf 13429788193594314408012) (lf 990868890010124300) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 86441664369572614550798358) (lf 3408231) (lf 1153051260267364422) (lf 86441664369572614550798358)) (node (lf 16845856923) (lf 6862945485923151052828) (lf 16845856923) (lf 16845856923)) (node (lf 16846135515) (lf 1112510063635562508) (lf 16846135515) (lf 16846135515)) (node (lf 1007733) (lf 8781442890692871716878) (lf 1007733) (lf 1007733)))) (node (node (node (lf 11208351879) (lf 14020088513050138345532) (lf 8117360110635189665818) (lf 11208351879)) (node (lf 1368103) (lf 1080949679992627228) (lf 1368103) (lf 1368103)) (node (lf 9445602263833815416992) (lf 9297996769550045495326) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 140752589668572) (lf 135804450734160) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 117110136283283) (lf 3383707) (lf 8117360116132747804708) (lf 117110136283283)) (node (lf 91277957943850287122137102) (lf 1080971125033140276) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1679555) (lf 9150666016837537234984) (lf 1679555) (lf 1679555)) (node (lf 62129453998121) (lf 8781370831999322030092) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 33537051025429) (lf 3195205) (lf 103359462277180) (lf 33537051025429)) (node (lf 516119) (lf 1080990367493259366) (lf 516119) (lf 516119)) (node (lf 134705007206549) (lf 9371981927318366765128) (lf 134705007206549) (lf 134705007206549)) (node (lf 69826572574767) (lf 8707863078881247084556) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 122606218043535) (lf 3457393) (lf 1062977062656868432) (lf 122606218043535)) (node (lf 11658900736126696718364) (lf 8855220867485170778140) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 68725718556701) (lf 135799216144398) (lf 68725718556701) (lf 68725718556701)) (node (lf 1728691) (lf 990869989521752078) (lf 1728691) (lf 1728691)))) (node (node (node (lf 112160656171140) (lf 9445872513899808129212) (lf 1062934181703188506) (lf 112160656171140)) (node (lf 57727649128485) (lf 1035935127282958366) (lf 57727649128485) (lf 57727649128485)) (node (lf 56630687899719) (lf 9372062969021915398174) (lf 56630687899719) (lf 56630687899719)) (node (lf 59930162274341) (lf 1112519964609069148) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 5838675991) (lf 3293461) (lf 1153049058962374692) (lf 5838675991)) (node (lf 1450033) (lf 900827140743299136) (lf 1450033) (lf 1450033)) (node (lf 5167947789) (lf 8412616116499787612212) (lf 5167947789) (lf 5167947789)) (node (lf 132506789388457) (lf 8191147079233580695564) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 88521223397525) (lf 3342667) (lf 8707908141265799938108) (lf 88521223397525)) (node (lf 2023575) (lf 7822176175558769311768) (lf 2023575) (lf 2023575)) (node (lf 1108003719927611542) (lf 8855446079352376918102) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 9372026984762365821102) (lf 693632413846421518) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 53330676293661) (lf 3375485) (lf 53330676293661) (lf 53330676293661)) (node (lf 16980091037) (lf 8412616103305648078876) (lf 16980091037) (lf 16980091037)) (node (lf 9298167940976811278492) (lf 1112519960179884058) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 16712114357) (lf 8781713106670514438158) (lf 16712114357) (lf 16712114357))))) (node (node (node (node (lf 1597573) (lf 13872496543862660726840) (lf 8707655917696434176020) (lf 1597573)) (node (lf 1008911880453062808) (lf 878297595049787416) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 12819226783) (lf 9298167905236374257692) (lf 12819226783) (lf 12819226783)) (node (lf 122610245099679) (lf 990890336124108848) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 401421) (lf 141304359002337) (lf 846764696245076000) (lf 401421)) (node (lf 1925307) (lf 1080956277062393896) (lf 1925307) (lf 1925307)) (node (lf 5973286983) (lf 9371783751342576058408) (lf 5973286983) (lf 5973286983)) (node (lf 128108608643271) (lf 5682263784414951669772) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 828750302635278484) (lf 3359023) (lf 8191246178216592326704) (lf 828750302635278484)) (node (lf 16174817457) (lf 1144024269602144328) (lf 16174817457) (lf 16174817457)) (node (lf 16040714439) (lf 8855446063959214129210) (lf 16040714439) (lf 16040714439)) (node (lf 16846282987) (lf 1062926485121695756) (lf 16846282987) (lf 16846282987))) (node (node (lf 6936696433977169445004) (lf 3211615) (lf 1044943972181082182) (lf 6936696433977169445004)) (node (lf 16711622825) (lf 7379409283991684235292) (lf 16711622825) (lf 16711622825)) (node (lf 66526963769369) (lf 806234502648332300) (lf 66526963769369) (lf 66526963769369)) (node (lf 141303419363561) (lf 8191093037137563779086) (lf 141303419363561) (lf 141303419363561)))) (node (node (node (lf 4630683653) (lf 16980599019) (lf 8707908119275567382548) (lf 4630683653)) (node (lf 10773348927599102173188) (lf 878297595318222876) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 106115557171361) (lf 6862945487022662680606) (lf 106115557171361) (lf 106115557171361)) (node (lf 53332555800609) (lf 16576610372) (lf 53332555800609) (lf 53332555800609))) (node (node (lf 29139004497941) (lf 141303956119745) (lf 140748226428960) (lf 29139004497941)) (node (lf 12685025421) (lf 1080971124630487086) (lf 12685025421) (lf 12685025421)) (node (lf 15570903238) (lf 9150539916047970631720) (lf 15570903238) (lf 15570903238)) (node (lf 62129454243881) (lf 8117261023746805940236) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 120409073901723) (lf 3522875) (lf 140749300236336) (lf 120409073901723)) (node (lf 101716973625493) (lf 1144031966183538774) (lf 101716973625493) (lf 101716973625493)) (node (lf 14698602707) (lf 8412679177889687191624) (lf 14698602707) (lf 14698602707)) (node (lf 139104396091621) (lf 1071933684510752780) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 88521357615247) (lf 3178861) (lf 129749620555856) (lf 88521357615247)) (node (lf 35738222026781) (lf 8264898035527627112476) (lf 35738222026781) (lf 35738222026781)) (node (lf 14698569883) (lf 1062947927746248716) (lf 14698569883) (lf 14698569883)) (node (lf 111830139851395718072385586) (lf 846754800640425998) (lf 111830139851395718072385586) (lf 111830139851395718072385586)))) (node (node (node (lf 891803995751956615) (lf 141304224768189) (lf 8781442897289941483546) (lf 891803995751956615)) (node (lf 11342766243) (lf 1135014318951071772) (lf 11342766243) (lf 11342766243)) (node (lf 680003) (lf 8855337962174994251806) (lf 680003) (lf 680003)) (node (lf 7181492323) (lf 135805256138832) (lf 7181492323) (lf 7181492323))) (node (node (lf 117108257235077) (lf 3326217) (lf 8781442902787499622436) (lf 117108257235077)) (node (lf 97318524477583) (lf 1144021519816441908) (lf 97318524477583) (lf 97318524477583)) (node (lf 1794255) (lf 7379508373079091216430) (lf 1794255) (lf 1794255)) (node (lf 108807751488355205353373736) (lf 738667310608580620) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 51131384569883) (lf 3342661) (lf 8191246184813662093372) (lf 51131384569883)) (node (lf 1564857) (lf 1117024657037197379) (lf 1564857) (lf 1564857)) (node (lf 134154714497172) (lf 9372081006510169096264) (lf 134154714497172) (lf 134154714497172)) (node (lf 110621361578709332567834702) (lf 8781695091172493295628) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 8191210140627843072142) (lf 3391859) (lf 140753326932048) (lf 8191210140627843072142)) (node (lf 12685107357) (lf 8412526031313100505116) (lf 12685107357) (lf 12685107357)) (node (lf 105181121517887267174711324) (lf 140749502005262) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 8121131109) (lf 1071934784022380558) (lf 8121131109) (lf 8121131109)))) (node (node (node (lf 95668115988614) (lf 69827243663455) (lf 999883785980543002) (lf 95668115988614)) (node (lf 97318121824421) (lf 1144021518340046878) (lf 97318121824421) (lf 97318121824421)) (node (lf 127008023060679) (lf 7084360464600666636328) (lf 127008023060679) (lf 127008023060679)) (node (lf 130307497681061) (lf 5460875833932270125068) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 10268893319) (lf 3522841) (lf 8560136023695180660784) (lf 10268893319)) (node (lf 4362477615) (lf 1026927930309902400) (lf 4362477615) (lf 4362477615)) (node (lf 15906611405) (lf 8412616119798322495546) (lf 15906611405) (lf 15906611405)) (node (lf 136905372803273) (lf 1153018271025725452) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 86322065875085) (lf 3260753) (lf 5906235460) (lf 86322065875085)) (node (lf 3825639465) (lf 7896107267041817853976) (lf 3825639465) (lf 3825639465)) (node (lf 48934106603593) (lf 9298185957018279116896) (lf 48934106603593) (lf 48934106603593)) (node (lf 62129856946281) (lf 6051252710184853962766) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 6510092321) (lf 3539325) (lf 6510092321) (lf 6510092321)) (node (lf 4362592303) (lf 9298059818845317169180) (lf 4362592303) (lf 4362592303)) (node (lf 53332690034719) (lf 87966299349024) (lf 53332690034719) (lf 53332690034719)) (node (lf 16443547861) (lf 693635711844433940) (lf 16443547861) (lf 16443547861)))))) (node (node (node (node (node (lf 155653) (lf 974951) (lf 720657309608706068) (lf 155653)) (node (lf 123705863954585) (lf 3473791) (lf 123705863954585) (lf 123705863954585)) (node (lf 8523341883) (lf 9150539909450900865052) (lf 8523341883) (lf 8523341883)) (node (lf 69825498701855) (lf 1112510064977739808) (lf 69825498701855) (lf 69825498701855))) (node (node (lf 122893) (lf 141304358985967) (lf 792721499911225376) (lf 122893)) (node (lf 128105521160357) (lf 878304193193394216) (lf 128105521160357) (lf 128105521160357)) (node (lf 8486430125394151096454) (lf 9150395800859894513704) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9003074085041039229092) (lf 6936615359831718608908) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 14429708439) (lf 3391773) (lf 96762392510512) (lf 14429708439)) (node (lf 7583703081) (lf 1144021520621748288) (lf 7583703081) (lf 7583703081)) (node (lf 5436465223) (lf 8486457139288823463994) (lf 5436465223) (lf 5436465223)) (node (lf 9150666052579048063144) (lf 8117414146134136815628) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 121508719730843) (lf 3424599) (lf 130849266335812) (lf 121508719730843)) (node (lf 8120705081) (lf 7896161310237346398232) (lf 8120705081) (lf 8120705081)) (node (lf 53332287348761) (lf 9150621013826612281444) (lf 53332287348761) (lf 53332287348761)) (node (lf 62129856716849) (lf 720654011073822734) (lf 62129856716849) (lf 62129856716849)))) (node (node (node (lf 1597587) (lf 1153058410315284664) (lf 81369229721620) (lf 1597587)) (node (lf 15235063971) (lf 954870333587488792) (lf 15235063971) (lf 15235063971)) (node (lf 35737953509409) (lf 9371972895929856196636) (lf 35737953509409) (lf 35737953509409)) (node (lf 9371954918371161129118) (lf 1112519961656279088) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 401441) (lf 141304358904033) (lf 999887084515262496) (lf 401441)) (node (lf 1450125) (lf 1135014319756378152) (lf 1450125) (lf 1450125)) (node (lf 57730333745221) (lf 9298023796645367906344) (lf 57730333745221) (lf 57730333745221)) (node (lf 9076870068535266394278) (lf 666609716033650700) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 101165808427156) (lf 3391797) (lf 990888681219424304) (lf 101165808427156)) (node (lf 1482931) (lf 1080980471888609364) (lf 1482931) (lf 1482931)) (node (lf 7583965263) (lf 9150666026733141884986) (lf 7583965263) (lf 7583965263)) (node (lf 68727060930667) (lf 8117459182130410602508) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 8117414157133615890572) (lf 3490145) (lf 8560280150977884684358) (lf 8117414157133615890572)) (node (lf 11585104751533025091634) (lf 8486213928416270598172) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 6241869907) (lf 98415686483980) (lf 6241869907) (lf 6241869907)) (node (lf 141303419347121) (lf 7305703364793423233038) (lf 141303419347121) (lf 141303419347121)))) (node (node (node (lf 90169886736517) (lf 9372081034554964132026) (lf 8117288053041151606810) (lf 90169886736517)) (node (lf 15369314469) (lf 900827138327379996) (lf 15369314469) (lf 15369314469)) (node (lf 141300197695665) (lf 9297915704756752678942) (lf 141300197695665) (lf 141300197695665)) (node (lf 12986944728738600452128) (lf 135805658841156) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 83418980732527781374738436) (lf 9482770506746634698944) (lf 8707908125872637149216) (lf 83418980732527781374738436)) (node (lf 15906152589) (lf 878307492533633076) (lf 15906152589) (lf 15906152589)) (node (lf 745551) (lf 9150593959243499175976) (lf 745551) (lf 745551)) (node (lf 62129454227529) (lf 6936696424625011425292) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 981886983952621714) (lf 3375425) (lf 8707863098672456384560) (lf 981886983952621714)) (node (lf 9002839869819446395028) (lf 1135030264486920288) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 51133264076821) (lf 9371954905720602493000) (lf 51133264076821) (lf 51133264076821)) (node (lf 9298240007368016167116) (lf 1062926485121859596) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 105014166282383) (lf 3342701) (lf 1062970465587003472) (lf 105014166282383)) (node (lf 35738221977629) (lf 9297915703657241051164) (lf 35738221977629) (lf 35738221977629)) (node (lf 68725718605909) (lf 1112477078420455438) (lf 68725718605909) (lf 68725718605909)) (node (lf 2007219) (lf 78070694838286) (lf 2007219) (lf 2007219)))) (node (node (node (lf 4899282969) (lf 141304224653533) (lf 990876586591420442) (lf 4899282969)) (node (lf 15503515811) (lf 878304192522305566) (lf 15503515811) (lf 15503515811)) (node (lf 55531042054213) (lf 9298122870339612098590) (lf 55531042054213) (lf 55531042054213)) (node (lf 1876069) (lf 135805658841168) (lf 1876069) (lf 1876069))) (node (node (lf 7822122132367603810436) (lf 3293453) (lf 90165859713060) (lf 7822122132367603810436)) (node (lf 16040452263) (lf 1008913531397734458) (lf 16040452263) (lf 16040452263)) (node (lf 1053962173398220994) (lf 8412616113201252728878) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 136905372803303) (lf 8781388846397831544844) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 51129505521677) (lf 3293511) (lf 990895278289190972) (lf 51129505521677)) (node (lf 1466535) (lf 1144050657881211000) (lf 1466535) (lf 1466535)) (node (lf 103367511432038939215151174) (lf 9150593983432754987092) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 132507192058031) (lf 6936642382528994508814) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 35736342749209) (lf 3424633) (lf 8781650099156684619868) (lf 35736342749209)) (node (lf 139101174472885) (lf 8486340029205837201436) (lf 139101174472885) (lf 139101174472885)) (node (lf 139103322218709) (lf 990890334245060628) (lf 139103322218709) (lf 139103322218709)) (node (lf 8389566517) (lf 140747018534926) (lf 8389566517) (lf 8389566517))))) (node (node (node (node (lf 286739) (lf 2023655) (lf 738671707312914452) (lf 286739)) (node (lf 123708011454621) (lf 107213658325003) (lf 123708011454621) (lf 123708011454621)) (node (lf 12953575611) (lf 8855401011470265925660) (lf 12953575611) (lf 12953575611)) (node (lf 105785658228184424664121374) (lf 98417297195044) (lf 105785658228184424664121374) (lf 105785658228184424664121374))) (node (node (lf 270351) (lf 141304358756543) (lf 8117360113933724549152) (lf 270351)) (node (lf 1044931881915957412) (lf 900827139132686376) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 48933166964805) (lf 7379535391378320605224) (lf 48933166964805) (lf 48933166964805)) (node (lf 1099008067021611172) (lf 639588118806249484) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 48930482233365) (lf 3227941) (lf 1044931877553078320) (lf 48930482233365)) (node (lf 12953460911) (lf 1026930679290298440) (lf 12953460911) (lf 12953460911)) (node (lf 6375989319) (lf 9371900854828492554298) (lf 6375989319) (lf 6375989319)) (node (lf 1925227) (lf 1153024868095590412) (lf 1925227) (lf 1925227))) (node (node (lf 103914654638221) (lf 3178845) (lf 17180590148) (lf 103914654638221)) (node (lf 12416622761) (lf 9150548914451132366872) (lf 12416622761) (lf 12416622761)) (node (lf 53332287332425) (lf 98418102820912) (lf 53332287332425) (lf 53332287332425)) (node (lf 62129454063665) (lf 8707583856803861233678) (lf 62129454063665) (lf 62129454063665)))) (node (node (node (lf 106501) (lf 8523849851) (lf 999880487445594132) (lf 106501)) (node (lf 29139809902627) (lf 1035935126880305176) (lf 29139809902627) (lf 29139809902627)) (node (lf 11806208975238779502624) (lf 9371981903129110954012) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 53332690051161) (lf 135802303152188) (lf 53332690051161) (lf 53332690051161))) (node (node (lf 1204243) (lf 141304224751841) (lf 891800692518862880) (lf 1204243)) (node (lf 1941669) (lf 878307492130979886) (lf 1941669) (lf 1941669)) (node (lf 5973352521) (lf 8486403086197690269736) (lf 5973352521) (lf 5973352521)) (node (lf 1908841) (lf 1153002877862707212) (lf 1908841) (lf 1908841))) (node (node (lf 50029859659795) (lf 3522869) (lf 1071953475720052784) (lf 50029859659795)) (node (lf 1482805) (lf 1008923970718318603) (lf 1482805) (lf 1482805)) (node (lf 7584096337) (lf 9371846814931498893376) (lf 7584096337) (lf 7584096337)) (node (lf 68727060930637) (lf 8781541968785162420236) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 52229017165839) (lf 3424613) (lf 8707908146763358076998) (lf 52229017165839)) (node (lf 12685107355) (lf 9371657643955939688476) (lf 12685107355) (lf 12685107355)) (node (lf 104576584825608357357961242) (lf 76973800554508) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1153054011731837104) (lf 8191147080333092323342) (lf 1153054011731837104) (lf 1153054011731837104)))) (node (node (node (lf 4764852231) (lf 14020088513050675347548) (lf 792718201376342042) (lf 4764852231)) (node (lf 15369281669) (lf 1008913529384468508) (lf 15369281669) (lf 15369281669)) (node (lf 9445602264933595545776) (lf 8264979101420431556638) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 123710025212065) (lf 12013207632) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 83418980840616371656237060) (lf 3318163) (lf 7305703376888051138596) (lf 83418980840616371656237060)) (node (lf 61026184060967) (lf 1008913530995081268) (lf 61026184060967) (lf 61026184060967)) (node (lf 876635) (lf 9150611973642008690728) (lf 876635) (lf 876635)) (node (lf 57731139051561) (lf 8117288045344570212364) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 33537319477275) (lf 3522881) (lf 8781713125362212110384) (lf 33537319477275)) (node (lf 466967) (lf 1117018065000661092) (lf 466967) (lf 466967)) (node (lf 102762974708232082422267924) (lf 9371972920119112007752) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 69826572574823) (lf 8560280119092047478796) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 122606218076311) (lf 3309935) (lf 1062971565098647632) (lf 122606218076311)) (node (lf 11658630518499585720348) (lf 7822203199355556839452) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 53332555767837) (lf 1112485874513608718) (lf 53332555767837) (lf 53332555767837)) (node (lf 2056403) (lf 1071934784022282254) (lf 2056403) (lf 2056403)))) (node (node (node (lf 221195) (lf 9445872513900345131228) (lf 990876586591518746) (lf 221195)) (node (lf 8486285992611741450374) (lf 963877533244899358) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 97926681115941660810297348) (lf 9150666011339979096094) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 59930430971941) (lf 135805524607064) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 7822230220957885309060) (lf 3195157) (lf 1062939679261327396) (lf 7822230220957885309060)) (node (lf 131403384938639) (lf 1116999922454822970) (lf 131403384938639) (lf 131403384938639)) (node (lf 5436448781) (lf 9150593962542034059310) (lf 5436448781) (lf 5436448781)) (node (lf 136904835915945) (lf 792710505600253964) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 51131384569877) (lf 3244363) (lf 1071960072789819452) (lf 51131384569877)) (node (lf 2023615) (lf 6862945483724127797272) (lf 2023615) (lf 2023615)) (node (lf 118211661586583) (lf 9298276022413756923988) (lf 118211661586583) (lf 118211661586583)) (node (lf 9372026984762366017742) (lf 6493947546356924235790) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 35736342732825) (lf 3539321) (lf 35736342732825) (lf 35736342732825)) (node (lf 12685058205) (lf 9371783744745506291740) (lf 12685058205) (lf 12685058205)) (node (lf 9298167940976811344076) (lf 98416626106394) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 16980582645) (lf 1153042460416114702) (lf 16980582645) (lf 16980582645))))) (node (node (node (node (lf 1106053) (lf 13872496543863466164280) (lf 792714904183635988) (lf 1106053)) (node (lf 8265006124671624773784) (lf 878287699444989976) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 12819325103) (lf 8486511165991677591580) (lf 12819325103) (lf 12819325103)) (node (lf 123710025162911) (lf 135801497845808) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 5436088335) (lf 9408965512754617893054) (lf 8781442900588476366880) (lf 5436088335)) (node (lf 1433763) (lf 1008913530189774888) (lf 1433763) (lf 1433763)) (node (lf 57729796874311) (lf 8855274917277769089064) (lf 57729796874311) (lf 57729796874311)) (node (lf 108203214782563847118798886) (lf 8707502790911056789516) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 84628054252200188107210772) (lf 3424553) (lf 891809488611885104) (lf 84628054252200188107210772)) (node (lf 132504104607919) (lf 1135017070347386952) (lf 132504104607919) (lf 132504104607919)) (node (lf 6375989263) (lf 9371909862027747311674) (lf 6375989263) (lf 6375989263)) (node (lf 16846266603) (lf 990868890010025996) (lf 16846266603) (lf 16846266603))) (node (node (lf 121506572181645) (lf 3293533) (lf 108857557385286) (lf 121506572181645)) (node (lf 12953526425) (lf 6420178592157042720796) (lf 12953526425) (lf 12953526425)) (node (lf 66526426865689) (lf 1112473779751305228) (lf 66526426865689) (lf 66526426865689)) (node (lf 13577312604388730732592) (lf 738668408778031118) (lf 13577312604388730732592) (lf 13577312604388730732592)))) (node (node (node (lf 1409392645) (lf 8523833435) (lf 990873288056700948) (lf 1409392645)) (node (lf 10773348927599102173218) (lf 1144021517937393688) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 141300197744817) (lf 9298275991627431346204) (lf 141300197744817) (lf 141300197744817)) (node (lf 53332690018337) (lf 12013142084) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 14161240211) (lf 141304224555201) (lf 1044923081460154400) (lf 14161240211)) (node (lf 12685025445) (lf 1008913530592428078) (lf 12685025445) (lf 12685025445)) (node (lf 1646790) (lf 7896161319033439420456) (lf 1646790) (lf 1646790)) (node (lf 57731273498665) (lf 7305604284502109274124) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 85232590957989897410068490) (lf 3359035) (lf 1044931877553242160) (lf 85232590957989897410068490)) (node (lf 93091568025198314593337364) (lf 1080981571400237142) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6107619411) (lf 8412670170690432434248) (lf 6107619411) (lf 6107619411)) (node (lf 13429788191944845590604) (lf 999876089399083020) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 86441664369572614550798350) (lf 3424615) (lf 120952453791824) (lf 86441664369572614550798350)) (node (lf 9224227824150620029082) (lf 7084306414808068325404) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14832853147) (lf 1112511163147206668) (lf 14832853147) (lf 14832853147)) (node (lf 958563) (lf 1153018271159943182) (lf 958563) (lf 958563)))) (node (node (node (lf 13355835527) (lf 14020088509751603462204) (lf 8191147086930162090010) (lf 13355835527)) (node (lf 3154452519) (lf 1080971123422527516) (lf 3154452519) (lf 3154452519)) (node (lf 1597507) (lf 9371783745845017919518) (lf 1597507) (lf 1597507)) (node (lf 123709958095008) (lf 122057803939920) (lf 123709958095008) (lf 123709958095008))) (node (node (lf 99516339658901) (lf 3178761) (lf 8191147092427720228900) (lf 99516339658901)) (node (lf 11879702695) (lf 1116999922052169780) (lf 11879702695) (lf 11879702695)) (node (lf 1794253) (lf 9298275998224501112872) (lf 1794253) (lf 1794253)) (node (lf 66527500509225) (lf 1153009474932572172) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 51129237069845) (lf 3227973) (lf 1044938474622844988) (lf 51129237069845)) (node (lf 319511) (lf 1117019164512288870) (lf 319511) (lf 319511)) (node (lf 134155184283858) (lf 9150666034429723279432) (lf 134155184283858) (lf 134155184283858)) (node (lf 69826438324327) (lf 8781650055176219508748) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 122608365592719) (lf 3482023) (lf 1071984262045827152) (lf 122608365592719)) (node (lf 12953559227) (lf 9150368772665060474908) (lf 12953559227) (lf 12953559227)) (node (lf 105181121531399715726983244) (lf 1112510063769780238) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 9224480056518695862450) (lf 999877188910710798) (lf 9224480056518695862450) (lf 9224480056518695862450)))) (node (node (node (lf 1171471) (lf 9335178535360133824700) (lf 1071941381092147226) (lf 1171471)) (node (lf 7046766629) (lf 1080971123556745246) (lf 7046766629) (lf 7046766629)) (node (lf 98531217821735768226848834) (lf 9372080983420424912926) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 107598678076773038304280612) (lf 140753059078248) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 5838725143) (lf 3326229) (lf 846773491532791856) (lf 5838725143)) (node (lf 35737416622121) (lf 954870336271843392) (lf 35737416622121) (lf 35737416622121)) (node (lf 7315628109) (lf 9371846808334429126708) (lf 7315628109) (lf 7315628109)) (node (lf 136904835899593) (lf 8560081960708442816524) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 88521223397517) (lf 3178833) (lf 108857020432452) (lf 88521223397517)) (node (lf 9076653869361316282518) (lf 7379481339386699038744) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1108007568553853078) (lf 9150593984532266614870) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9372026984762097385646) (lf 8117261024846317568014) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 4362346521) (lf 3391869) (lf 4362346521) (lf 4362346521)) (node (lf 9298023808194401697948) (lf 8486403079600620503068) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 9298167940976408625308) (lf 806241101060374560) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 16980549861) (lf 5903651739295679725588) (lf 16980549861) (lf 16980549861))))) (node (node (node (node (lf 1204359) (lf 141303956283625) (lf 8781442893991406600212) (lf 1204359)) (node (lf 1335331) (lf 878300893584719896) (lf 1335331) (lf 1335331)) (node (lf 17114325167) (lf 9371954881531346681884) (lf 17114325167) (lf 17114325167)) (node (lf 140202699579551) (lf 1112510066051481648) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 663565) (lf 141304359002305) (lf 8117414157129253093408) (lf 663565)) (node (lf 15772115119) (lf 1080971124227833896) (lf 15772115119) (lf 15772115119)) (node (lf 7047028807) (lf 7379562412976084877352) (lf 7047028807) (lf 7047028807)) (node (lf 131407277777095) (lf 5903624713299868942348) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 87971199107220) (lf 3457327) (lf 8560181059691454447664) (lf 87971199107220)) (node (lf 1080969475564880040) (lf 963886881576763476) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 13893165199) (lf 9150593969139103825978) (lf 13893165199) (lf 13893165199)) (node (lf 1958123) (lf 1071933684510654476) (lf 1958123) (lf 1958123))) (node (node (lf 8117288054694580748428) (lf 3277151) (lf 1062958370958999622) (lf 8117288054694580748428)) (node (lf 16711622809) (lf 7822131141761518780444) (lf 16711622809) (lf 16711622809)) (node (lf 66526426767385) (lf 806241099718197260) (lf 66526426767385) (lf 66526426767385)) (node (lf 132507192074417) (lf 8560027918612425900046) (lf 132507192074417) (lf 132507192074417)))) (node (node (node (lf 4630814725) (lf 16980599003) (lf 6493974574551758274586) (lf 4630814725)) (node (lf 12148056227) (lf 810733699330375708) (lf 12148056227) (lf 12148056227)) (node (lf 106115557105825) (lf 7084306415907579953182) (lf 106115557105825) (lf 106115557105825)) (node (lf 53332555735073) (lf 127555362160708) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 46731190542357) (lf 141303419248833) (lf 999887084515426336) (lf 46731190542357)) (node (lf 15906349233) (lf 1116999921649516590) (lf 15906349233) (lf 15906349233)) (node (lf 1900745) (lf 9298113868637915480104) (lf 1900745) (lf 1900745)) (node (lf 66527500755017) (lf 8191048000041778364428) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 837756402579759250) (lf 3277117) (lf 8191345257408394657840) (lf 837756402579759250)) (node (lf 134702322458773) (lf 1026943873429831776) (lf 134702322458773) (lf 134702322458773)) (node (lf 14430134419) (lf 9150548940839411433544) (lf 14430134419) (lf 14430134419)) (node (lf 16175177957) (lf 140746884251660) (lf 16175177957) (lf 16175177957))) (node (node (lf 105014166282395) (lf 3195245) (lf 130849266401360) (lf 105014166282395)) (node (lf 68723839311931) (lf 8412471988117571960860) (lf 68723839311931) (lf 68723839311931)) (node (lf 16846119067) (lf 1071955127001006092) (lf 16846119067) (lf 16846119067)) (node (lf 2023669) (lf 8117414147233648443406) (lf 2023669) (lf 2023669)))) (node (node (node (lf 335879) (lf 139105067180253) (lf 1153018271965249562) (lf 335879)) (node (lf 11745435815) (lf 1144021518205829148) (lf 11745435815) (lf 11745435815)) (node (lf 811075) (lf 9371846796239801221150) (lf 811075) (lf 811075)) (node (lf 15504023779) (lf 129754385449040) (lf 15504023779) (lf 15504023779))) (node (node (lf 117110136316053) (lf 3178765) (lf 846766895268331556) (lf 117110136316053)) (node (lf 131403519221927) (lf 878307492936286266) (lf 131403519221927) (lf 131403519221927)) (node (lf 1925327) (lf 8264979110216524578862) (lf 1925327) (lf 1925327)) (node (lf 132506789404901) (lf 8117306059743079727116) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 18143888187405) (lf 3162439) (lf 8560181066288524214332) (lf 18143888187405)) (node (lf 1515687) (lf 1117024662070427760) (lf 1515687) (lf 1515687)) (node (lf 1098999269653364884) (lf 8265105231896812109908) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 110620845065368920025317422) (lf 8781713105571002810380) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 8191210140077751713934) (lf 3539315) (lf 140753461166160) (lf 8191210140077751713934)) (node (lf 16980091067) (lf 8855247889082935050268) (lf 16980091067) (lf 16980091067)) (node (lf 105181121531399715324264476) (lf 806241100255068180) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 8121131093) (lf 140747018469390) (lf 8121131093) (lf 8121131093)))) (node (node (node (lf 113260302033030) (lf 14093884496544902529118) (lf 8191345245313766752282) (lf 113260302033030)) (node (lf 128104447402149) (lf 878297596123529256) (lf 128104447402149) (lf 128104447402149)) (node (lf 127007083520135) (lf 7379508369780556333096) (lf 127007083520135) (lf 127007083520135)) (node (lf 134706081112293) (lf 5682236762817187397644) (lf 134706081112293) (lf 134706081112293))) (node (node (lf 14429659287) (lf 3162395) (lf 8707709976285125509168) (lf 14429659287)) (node (lf 62126769446959) (lf 1035935129564659776) (lf 62126769446959) (lf 62126769446959)) (node (lf 14832738445) (lf 8855337977568157040698) (lf 14832738445) (lf 14832738445)) (node (lf 136905372803241) (lf 846753700323491852) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 103914386186389) (lf 3391829) (lf 120952453726276) (lf 103914386186389)) (node (lf 3825639449) (lf 8265042148516679974936) (lf 3825639449) (lf 3825639449)) (node (lf 66526426882133) (lf 9298194964217533874272) (lf 66526426882133) (lf 66526426882133)) (node (lf 62129856946257) (lf 6493974567954688507918) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 88521357631641) (lf 3359103) (lf 88521357631641) (lf 88521357631641)) (node (lf 4362592287) (lf 9371846795140289593372) (lf 4362592287) (lf 4362592287)) (node (lf 69825498701911) (lf 98417028759584) (lf 69825498701911) (lf 69825498701911)) (node (lf 16443547829) (lf 8117261028144852451348) (lf 16443547829) (lf 16443547829)))))) (node (node (node (node (node (lf 286725) (lf 974935) (lf 8117288049742616723476) (lf 286725)) (node (lf 123708011454623) (lf 3506559) (lf 123708011454623) (lf 123708011454623)) (node (lf 4228243487) (lf 9298113862040845713436) (lf 4228243487) (lf 4228243487)) (node (lf 69825364418591) (lf 1112511164489383968) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 2214715405) (lf 141304358985951) (lf 7305703374689027883040) (lf 2214715405)) (node (lf 128105521225897) (lf 864783491727163403) (lf 128105521225897) (lf 128105521225897)) (node (lf 8486466157489704943750) (lf 9297969753449839362088) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1062977070778040484) (lf 639588117464072204) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 1253401) (lf 3522845) (lf 96762929381424) (lf 1253401)) (node (lf 7583834161) (lf 954873085252239432) (lf 7583834161) (lf 7583834161)) (node (lf 6376005711) (lf 8855392020763685584954) (lf 6376005711) (lf 6376005711)) (node (lf 8855486620552901755048) (lf 8191201122429109239820) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 88521223348365) (lf 3490135) (lf 17180524612) (lf 88521223348365)) (node (lf 8120639529) (lf 8265096191712208519192) (lf 8120639529) (lf 8120639529)) (node (lf 66526426882121) (lf 9150666049822886068324) (lf 66526426882121) (lf 66526426882121)) (node (lf 62129722695761) (lf 720654011610693646) (lf 62129722695761) (lf 62129722695761)))) (node (node (node (lf 1597603) (lf 1121531563521933496) (lf 891794095449096212) (lf 1597603)) (node (lf 1368227) (lf 963877532842246168) (lf 1368227) (lf 1368227)) (node (lf 96716463925156082222497824) (lf 8855473069064303984668) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 9371954918370892693662) (lf 135802303053884) (lf 9371954918370892693662) (lf 9371954918370892693662))) (node (node (lf 663585) (lf 141304358904001) (lf 1044923081460056096) (lf 663585)) (node (lf 1941681) (lf 1144021519011135528) (lf 1941681) (lf 1941681)) (node (lf 5973286981) (lf 9371810772940340330536) (lf 5973286981) (lf 5973286981)) (node (lf 9076843046387410583718) (lf 8117234002149041668108) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1269787) (lf 3424565) (lf 999895880608383024) (lf 1269787)) (node (lf 1532083) (lf 1117009268907638868) (lf 1532083) (lf 1532083)) (node (lf 7583965261) (lf 9298276008120105762874) (lf 7583965261) (lf 7583965261)) (node (lf 68726792478821) (lf 8191246158425383026700) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 1302559) (lf 3514795) (lf 8781641079862801956934) (lf 1302559)) (node (lf 94905178124558541550665754) (lf 8855148809891132719132) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8255152219) (lf 1112497969007476748) (lf 8255152219) (lf 8255152219)) (node (lf 141303419314353) (lf 792711605111881742) (lf 141303419314353) (lf 141303419314353)))) (node (node (node (lf 1105927) (lf 2072701) (lf 6493992588950267789338) (lf 1105927)) (node (lf 125906229469349) (lf 954870333855924252) (lf 125906229469349) (lf 125906229469349)) (node (lf 141300197695649) (lf 7379481342685233922078) (lf 141300197695649) (lf 141300197695649)) (node (lf 12986944728738332016672) (lf 108863664291910) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 83418980840616371656237074) (lf 9482770504547611443392) (lf 8781713116566119088160) (lf 83418980840616371656237074)) (node (lf 15906349197) (lf 900827139937992756) (lf 15906349197) (lf 15906349197)) (node (lf 876623) (lf 9298167911833444024360) (lf 876623) (lf 876623)) (node (lf 62129454227497) (lf 720652910756888588) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1286173) (lf 3408193) (lf 8781650074967428808752) (lf 1286173)) (node (lf 9002857884217955877012) (lf 1144037463741677664) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48933972254741) (lf 8486529204579442917448) (lf 48933972254741) (lf 48933972254741)) (node (lf 1957999) (lf 1071933684510818316) (lf 1957999) (lf 1957999))) (node (node (lf 122606352326799) (lf 3211631) (lf 1071977664975962192) (lf 122606352326799)) (node (lf 68723839311925) (lf 9371702679952213475356) (lf 68723839311925) (lf 68723839311925)) (node (lf 68725718605853) (lf 806234502782550030) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056439) (lf 999877188910612494) (lf 2056439) (lf 2056439)))) (node (node (node (lf 9740205152083657146372) (lf 141304224653501) (lf 1044919782925172762) (lf 9740205152083657146372)) (node (lf 11745419399) (lf 878307491057238046) (lf 11745419399) (lf 11745419399)) (node (lf 97926681115943860034904130) (lf 8412724190796216795166) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 59930162520133) (lf 17181335632) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 7822230220957885309074) (lf 3326221) (lf 990882084149657636) (lf 7822230220957885309074)) (node (lf 12819226767) (lf 1026927929907249210) (lf 12819226767) (lf 12819226767)) (node (lf 5436448837) (lf 8486403089496225153070) (lf 5436448837) (lf 5436448837)) (node (lf 132506789404873) (lf 6936768482219049484300) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 51131384602653) (lf 3342663) (lf 999902477678149692) (lf 51131384602653)) (node (lf 1466519) (lf 1144052856904466556) (lf 1466519) (lf 1466519)) (node (lf 103367511432038939215151126) (lf 9298167936022699835476) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140203907735727) (lf 666610815545278478) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 4362346527) (lf 3449251) (lf 1153043565162250332) (lf 4362346527)) (node (lf 12953559197) (lf 8855274910680699322396) (lf 12953559197) (lf 12953559197)) (node (lf 123709890928797) (lf 1112519959777230868) (lf 123709890928797) (lf 123709890928797)) (node (lf 7852564565) (lf 8191345238716696985614) (lf 7852564565) (lf 7852564565))))) (node (node (node (node (lf 548883) (lf 2023639) (lf 738671708118220820) (lf 548883)) (node (lf 123708011454617) (lf 107214463729675) (lf 123708011454617) (lf 123708011454617)) (node (lf 12953575599) (lf 9150548916650155622428) (lf 12953575599) (lf 12953575599)) (node (lf 123710025195735) (lf 98418102403120) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 401423) (lf 140204578824415) (lf 8191147090228696973344) (lf 401423)) (node (lf 1044936279962468516) (lf 954855485616971816) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 57729259987013) (lf 7822257249148155150376) (lf 57729259987013) (lf 57729259987013)) (node (lf 1892455) (lf 8117206980551277395980) (lf 1892455) (lf 1892455))) (node (node (lf 5972893717) (lf 3309861) (lf 1062946276330995760) (lf 5972893717)) (node (lf 16174686383) (lf 1035937878545055816) (lf 16174686383) (lf 16174686383)) (node (lf 7449731143) (lf 8265105217603160948794) (lf 7449731143) (lf 7449731143)) (node (lf 7449976939) (lf 891789696731480076) (lf 7449976939) (lf 7449976939))) (node (node (lf 121506840682637) (lf 3195229) (lf 1044956066809086020) (lf 121506840682637)) (node (lf 12416622745) (lf 9150593950447406153752) (lf 12416622745) (lf 12416622745)) (node (lf 66526963769429) (lf 806222408020246540) (lf 66526963769429) (lf 66526963769429)) (node (lf 13577312605488510992464) (lf 8781370833098833657870) (lf 13577312605488510992464) (lf 13577312605488510992464)))) (node (node (node (lf 172037) (lf 8389615707) (lf 1062930883168305172) (lf 172037)) (node (lf 29139809902597) (lf 1080971123154092056) (lf 29139809902597) (lf 29139809902597)) (node (lf 11806208975238511067168) (lf 9150666010240467468316) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 53332690051153) (lf 1112510066856788028) (lf 53332690051153) (lf 53332690051153))) (node (node (lf 1812111379) (lf 141304224751809) (lf 87966836457504) (lf 1812111379)) (node (lf 1548429) (lf 900827139535339566) (lf 1548429) (lf 1548429)) (node (lf 7047094345) (lf 8855337967672552390696) (lf 7047094345) (lf 7047094345)) (node (lf 62129454243941) (lf 5903651734897633214476) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 85232590831888008332066826) (lf 3359031) (lf 140749300170800) (lf 85232590831888008332066826)) (node (lf 33538930286613) (lf 1008923977362178134) (lf 33538930286613) (lf 33538930286613)) (node (lf 101553901350691461298487368) (lf 9150593972437638709312) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 13429788193594314408036) (lf 1153030365653811212) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 52228882915351) (lf 3457381) (lf 8781695123058330501190) (lf 52228882915351)) (node (lf 12819325083) (lf 6420223628153316507676) (lf 12819325083) (lf 12819325083)) (node (lf 14967087323) (lf 135799081926668) (lf 14967087323) (lf 14967087323)) (node (lf 1153054011731804336) (lf 8560081961807954444302) (lf 1153054011731804336) (lf 1153054011731804336)))) (node (node (node (lf 4764917767) (lf 14020088513050675347516) (lf 792718202181648410) (lf 4764917767)) (node (lf 125906229436549) (lf 1026927927893983260) (lf 125906229436549) (lf 125906229436549)) (node (lf 9445602264933595545760) (lf 8855274911780210950174) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 141302345490593) (lf 16576610384) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 99516071190675) (lf 3514795) (lf 792723699739787300) (lf 99516071190675)) (node (lf 11142112670088899641358) (lf 1026927929504596020) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 99740291233317385855844362) (lf 8855473075661373751336) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (node (lf 66528037642313) (lf 8560009903114404757516) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 51129505521691) (lf 3547567) (lf 1153052358302613552) (lf 51129505521691)) (node (lf 516147) (lf 1135032463510175844) (lf 516147) (lf 516147)) (node (lf 102762974726246480931749908) (lf 8855473093253559795784) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 62129856897103) (lf 8707854071681992327180) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 105014032031887) (lf 3375473) (lf 1071978764487606352) (lf 105014032031887)) (node (lf 11658900736126696767516) (lf 8264925057125391384604) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 68725987057693) (lf 98415820701710) (lf 68725987057693) (lf 68725987057693)) (node (lf 2056371) (lf 891790796914212878) (lf 2056371) (lf 2056371)))) (node (node (node (lf 1155085) (lf 9445872513900345131196) (lf 999883785980477466) (lf 1155085)) (node (lf 1384489) (lf 1008913529518686238) (lf 1384489) (lf 1384489)) (node (lf 97926681115943859833552900) (lf 9298239963929923944478) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 57731139018789) (lf 135805658841176) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1237015) (lf 3227925) (lf 1071946878650286116) (lf 1237015)) (node (lf 131404458745999) (lf 1135014320964337722) (lf 131404458745999) (lf 131404458745999)) (node (lf 6241755205) (lf 8264979113515059462196) (lf 6241755205) (lf 6241755205)) (node (lf 128108608430249) (lf 792710506137124876) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 51131384569869) (lf 3260747) (lf 140750105477180) (lf 51131384569869)) (node (lf 1368215) (lf 7084306412609045069848) (lf 1368215) (lf 1368215)) (node (lf 1108007568553951430) (lf 9372081013107238862932) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9372026984762366017710) (lf 6936669404126758780942) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 4362346525) (lf 3187075) (lf 4362346525) (lf 4362346525)) (node (lf 16980091061) (lf 7822320292945868685340) (lf 16980091061) (lf 16980091061)) (node (lf 8265136760400524181660) (lf 135800021516314) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 16712114405) (lf 8707863079980758712334) (lf 16712114405) (lf 16712114405))))) (node (node (node (node (lf 1204357) (lf 13872496543863466033208) (lf 8117360107336654782484) (lf 1204357)) (node (lf 1008911880453079196) (lf 878288798956634136) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 12819325087) (lf 8855446047466539712540) (lf 12819325087) (lf 12819325087)) (node (lf 140202833862815) (lf 98418102566960) (lf 140202833862815) (lf 140202833862815))) (node (node (lf 5436219407) (lf 141304359002361) (lf 1153018272367902752) (lf 5436219407)) (node (lf 1532079) (lf 1026927928699289640) (lf 1532079) (lf 1532079)) (node (lf 5436416071) (lf 9150422822457658785832) (lf 5436416071) (lf 5436416071)) (node (lf 108203214755541699262988326) (lf 8781289767206029213708) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 88520954929301) (lf 3457321) (lf 891809489148756016) (lf 88520954929301)) (node (lf 12953460905) (lf 1144024264971190283) (lf 12953460905) (lf 12953460905)) (node (lf 7449731087) (lf 8412724206189379584058) (lf 7449731087) (lf 7449731087)) (node (lf 1941739) (lf 999876089398984716) (lf 1941739) (lf 1941739))) (node (node (lf 121508719730837) (lf 3342685) (lf 990900775847329862) (lf 121508719730837)) (node (lf 16711688377) (lf 6641539521041959993372) (lf 16711688377) (lf 16711688377)) (node (lf 66526963769417) (lf 806232303625043980) (lf 66526963769417) (lf 66526963769417)) (node (lf 132507192107241) (lf 738668409583337486) (lf 132507192107241) (lf 132507192107241)))) (node (node (node (lf 2483134469) (lf 8523833403) (lf 140747421188116) (lf 2483134469)) (node (lf 10773348921001831055364) (lf 878288799225069596) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 141300197744801) (lf 9372062967922403770396) (lf 141300197744801) (lf 141300197744801)) (node (lf 53332689952801) (lf 7986610244) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 7748434236364146507923) (lf 141303956250849) (lf 1062937480238071840) (lf 7748434236364146507923)) (node (lf 11879620749) (lf 1026927929101942830) (lf 11879620749) (lf 11879620749)) (node (lf 15570903238) (lf 8265096200508301541416) (lf 15570903238) (lf 15570903238)) (node (lf 66528037642343) (lf 693631313797922828) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 102815008792731) (lf 3391803) (lf 1062946276331159600) (lf 102815008792731)) (node (lf 93091568007182266614972436) (lf 1117010368419266646) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 5839151123) (lf 9371900862525073948744) (lf 5839151123) (lf 5839151123)) (node (lf 13429788193594314358860) (lf 1044912086343876620) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 86441664369572614550765582) (lf 3539303) (lf 122052099637328) (lf 86441664369572614550765582)) (node (lf 1548349) (lf 7379454319987958022172) (lf 1548349) (lf 1548349)) (node (lf 14967070931) (lf 1044933529236733964) (lf 14967070931) (lf 14967070931)) (node (lf 1007715) (lf 846754799835119630) (lf 1007715) (lf 1007715)))) (node (node (node (lf 13355901063) (lf 141304224768237) (lf 8560081968405024210970) (lf 13355901063)) (node (lf 6912548903) (lf 1116999920441557020) (lf 6912548903) (lf 6912548903)) (node (lf 565315) (lf 7822320294045380313118) (lf 565315) (lf 565315)) (node (lf 140752589668512) (lf 135804584968272) (lf 140752589668512) (lf 140752589668512))) (node (node (lf 117108525703317) (lf 3211529) (lf 8560081973902582349860) (lf 117108525703317)) (node (lf 11879702671) (lf 1135006070465912884) (lf 11879702671) (lf 11879702671)) (node (lf 1925325) (lf 9372062974519473537064) (lf 1925325) (lf 1925325)) (node (lf 108807456308923179341512744) (lf 6493992581253686394892) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 33537051025421) (lf 3260741) (lf 1062952873400762428) (lf 33537051025421)) (node (lf 93696104730989123072213014) (lf 1135033563021803622) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 120960574963860) (lf 9372026963314640552008) (lf 120960574963860) (lf 120960574963860)) (node (lf 69826438291535) (lf 1153043559793541132) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 7010483411371519295630) (lf 3539313) (lf 140753058463824) (lf 7010483411371519295630)) (node (lf 12685107381) (lf 9297942725255005323292) (lf 12685107381) (lf 12685107381)) (node (lf 105180088500219139439820828) (lf 1062947927880466446) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 2007157) (lf 1044913185855504398) (lf 2007157) (lf 2007157)))) (node (node (node (lf 3154370575) (lf 9445872510601273245884) (lf 140747823775770) (lf 3154370575)) (node (lf 7046832169) (lf 1116999920575774750) (lf 7046832169) (lf 7046832169)) (node (lf 98530627489893313900199942) (lf 6862972514117985091624) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 107598678058756990325784612) (lf 140754066145384) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 10268893331) (lf 3375385) (lf 846773492338098224) (lf 10268893331)) (node (lf 3288719401) (lf 963877535526600768) (lf 3288719401) (lf 3288719401)) (node (lf 6241755149) (lf 9298167918430513791028) (lf 6241755149) (lf 6241755149)) (node (lf 136904835899561) (lf 8707655913298387664908) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 103914654638235) (lf 3211601) (lf 108857557303364) (lf 103914654638235)) (node (lf 1515577) (lf 9150395792063801491480) (lf 1515577) (lf 1515577)) (node (lf 9076798001593970114710) (lf 9298167937122211463254) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9372022478413690945710) (lf 8559982882616152113166) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 6509830169) (lf 3416479) (lf 6509830169) (lf 6509830169)) (node (lf 1564735) (lf 8855337961075482624028) (lf 1564735) (lf 1564735)) (node (lf 1826911) (lf 1112485875721568288) (lf 1826911) (lf 1826911)) (node (lf 16980549845) (lf 6493947549655459119124) (lf 16980549845) (lf 16980549845))))) (node (node (node (node (lf 1335431) (lf 141303956283577) (lf 1153018271562596372) (lf 1335431)) (node (lf 6644080675) (lf 878304192119652376) (lf 6644080675) (lf 6644080675)) (node (lf 17114325151) (lf 8486529180390187106332) (lf 17114325151) (lf 17114325151)) (node (lf 9371954918371161194702) (lf 1112511165563125808) (lf 9371954918371161194702) (lf 9371954918371161194702))) (node (node (lf 3288604685) (lf 141304358969585) (lf 8560136014899087638560) (lf 3288604685)) (node (lf 128655344124066) (lf 1116985074618007563) (lf 128655344124066) (lf 128655344124066)) (node (lf 48933703852101) (lf 7822284270745919422504) (lf 48933703852101) (lf 48933703852101)) (node (lf 131407277777063) (lf 6051198665889813790732) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 828750302635278484) (lf 3522863) (lf 8707755012281399296048) (lf 828750302635278484)) (node (lf 1466419) (lf 1008922877850550356) (lf 1466419) (lf 1466419)) (node (lf 16040845519) (lf 9298167921729048674362) (lf 16040845519) (lf 16040845519)) (node (lf 1925347) (lf 140746884153356) (lf 1925347) (lf 1925347))) (node (node (lf 8117414157133615939732) (lf 3318163) (lf 1071965570347958342) (lf 8117414157133615939732)) (node (lf 1531963) (lf 7895918118056491204636) (lf 1531963) (lf 1531963)) (node (lf 103971162662587912732344344) (lf 1112485874379390988) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 141303419363505) (lf 8707601871202370748430) (lf 141303419363505) (lf 141303419363505)))) (node (node (node (lf 10000375941) (lf 16980598971) (lf 6936696432321592819738) (lf 10000375941)) (node (lf 125906229436579) (lf 878300893853155356) (lf 125906229436579) (lf 125906229436579)) (node (lf 141300197728433) (lf 7822176178857304195102) (lf 141300197728433) (lf 141300197728433)) (node (lf 53332287299617) (lf 135805256138820) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 46732801155093) (lf 9482770506747171700960) (lf 1062937480238137376) (lf 46732801155093)) (node (lf 15906250893) (lf 1135014320159031342) (lf 15906250893) (lf 15906250893)) (node (lf 647245) (lf 9371900844932887904296) (lf 647245) (lf 647245)) (node (lf 66527500754985) (lf 8707556834106585333772) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 981871590655615122) (lf 3309885) (lf 8560280138883256778800) (lf 981871590655615122)) (node (lf 6936804533563976614036) (lf 1035951072684589152) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8043744303020015894674) (lf 9371909869724328706120) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16980517101) (lf 990868890010189836) (lf 16980517101) (lf 16980517101))) (node (node (lf 122606352326811) (lf 3244397) (lf 17180590160) (lf 122606352326811)) (node (lf 33539064504349) (lf 8486258964412544385052) (lf 33539064504349) (lf 33539064504349)) (node (lf 1810525) (lf 1112519959240359948) (lf 1810525) (lf 1810525)) (node (lf 2056437) (lf 8560136005003482988558) (lf 2056437) (lf 2056437)))) (node (node (node (lf 335897) (lf 141304224719085) (lf 846761397710192666) (lf 335897)) (node (lf 11342766215) (lf 878294296917508126) (lf 11342766215) (lf 11342766215)) (node (lf 1630403) (lf 8265096195010743402526) (lf 1630403) (lf 1630403)) (node (lf 15772475619) (lf 135805524607056) (lf 15772475619) (lf 15772475619))) (node (node (lf 117110136348821) (lf 3195149) (lf 891802890871013412) (lf 117110136348821)) (node (lf 131404458762415) (lf 900827140340645946) (lf 131404458762415) (lf 131404458762415)) (node (lf 1794243) (lf 9150422825756193669166) (lf 1794243) (lf 1794243)) (node (lf 136904835916005) (lf 8191093036038052151308) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 33537319477269) (lf 3211591) (lf 8781541995173441486908) (lf 33537319477269)) (node (lf 1515671) (lf 1135039060579942512) (lf 1515671) (lf 1515671)) (node (lf 134155184283796) (lf 9150548947436481200212) (lf 134155184283796) (lf 134155184283796)) (node (lf 110621361578709332567638062) (lf 5682263785514463297550) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1318945) (lf 3252619) (lf 999920069864292440) (lf 1318945)) (node (lf 139100906021021) (lf 7822257242551085383708) (lf 139100906021021) (lf 139100906021021)) (node (lf 139103053766869) (lf 98416223453204) (lf 139103053766869) (lf 139103053766869)) (node (lf 8121131061) (lf 990869989521817614) (lf 8121131061) (lf 8121131061)))) (node (node (node (lf 113261375774854) (lf 14093884496544902529086) (lf 8707908122574102265882) (lf 113261375774854)) (node (lf 128104984289447) (lf 810740295393411083) (lf 128104984289447) (lf 128104984289447)) (node (lf 127008023109831) (lf 8264952085320225423400) (lf 127008023109831) (lf 127008023109831)) (node (lf 130307766132901) (lf 5903597691702104670220) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 10671546515) (lf 3195163) (lf 8781496952580097933360) (lf 10671546515)) (node (lf 7583703087) (lf 1080971125838446656) (lf 7583703087) (lf 7583703087)) (node (lf 15906480269) (lf 9371846811632964010042) (lf 15906480269) (lf 15906480269)) (node (lf 132506789159081) (lf 7305757406889440149516) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 121506572230805) (lf 3490133) (lf 122052099571780) (lf 121506572230805)) (node (lf 8120639541) (lf 8412616101106624823320) (lf 8120639541) (lf 8120639541)) (node (lf 48934106603545) (lf 9150666047623862812768) (lf 48934106603545) (lf 48934106603545)) (node (lf 62129856946225) (lf 6936696425724523053070) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 106113677910173) (lf 3383707) (lf 106113677910173) (lf 106113677910173)) (node (lf 8523358271) (lf 8265096193911231774748) (lf 8523358271) (lf 8523358271)) (node (lf 53332690001951) (lf 87968916832288) (lf 53332690001951) (lf 53332690001951)) (node (lf 16443416757) (lf 6493974571253223391252) (lf 16443416757) (lf 16443416757)))))) (node (node (node (node (node (lf 286727) (lf 2040055) (lf 8707583860102396117012) (lf 286727)) (node (lf 106113677893785) (lf 3539327) (lf 106113677893785) (lf 106113677893785)) (node (lf 8523341871) (lf 9371900838335818137628) (lf 8523341871) (lf 8523341871)) (node (lf 105785658228184424664186958) (lf 806241101328810020) (lf 105785658228184424664186958) (lf 105785658228184424664186958))) (node (node (lf 3288457229) (lf 141304358887647) (lf 792721500716531744) (lf 3288457229)) (node (lf 828759099802173604) (lf 864783491928686632) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1646665) (lf 9371756729744811786280) (lf 1646665) (lf 1646665)) (node (lf 1099005867797004452) (lf 7305550241306580729868) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 5972893719) (lf 3359007) (lf 990888681219326000) (lf 5972893719)) (node (lf 11216124835161333678120) (lf 963880284506996808) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 7449747535) (lf 9150539925943575281722) (lf 7449747535) (lf 7449747535)) (node (lf 9150666052579047833768) (lf 8560136003903971360780) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 103914654638229) (lf 3211609) (lf 127550328864836) (lf 103914654638229)) (node (lf 8120639513) (lf 9150539907251877609496) (lf 8120639513) (lf 8120639513)) (node (lf 48934106505241) (lf 9298276031209849946212) (lf 48934106505241) (lf 48934106505241)) (node (lf 62129722695729) (lf 8117288046444081840142) (lf 62129722695729) (lf 62129722695729)))) (node (node (node (lf 873787397950718084) (lf 1153058410315186360) (lf 81369766690836) (lf 873787397950718084)) (node (lf 1859747) (lf 1008913529116033048) (lf 1859747) (lf 1859747)) (node (lf 11806208975238779568176) (lf 9150620974244193681436) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 9371950412022486253726) (lf 1112497972228702268) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 663601) (lf 141304358772929) (lf 1062937480237973536) (lf 663601)) (node (lf 1548453) (lf 878300895061114926) (lf 1548453) (lf 1548453)) (node (lf 7047028805) (lf 8265042157312772997160) (lf 7047028805) (lf 7047028805)) (node (lf 9076870068535266164902) (lf 8707529812508821061644) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 32437673631771) (lf 3473717) (lf 1044931877553176624) (lf 32437673631771)) (node (lf 1466531) (lf 1135023667417153620) (lf 1466531) (lf 1466531)) (node (lf 6510223433) (lf 9372062984415078187066) (lf 6510223433) (lf 6510223433)) (node (lf 68727060930661) (lf 8560181039900245147660) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 18144022454287) (lf 3539297) (lf 8707863110767084290118) (lf 18144022454287)) (node (lf 11585104751532957909018) (lf 9150296715071022415900) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6241869851) (lf 76971183071244) (lf 6241869851) (lf 6241869851)) (node (lf 1153054011731837160) (lf 792711605648752654) (lf 1153054011731837160) (lf 1153054011731837160)))) (node (node (node (lf 122887) (lf 68727329366077) (lf 738675006653104154) (lf 122887)) (node (lf 12148056197) (lf 963877533110681628) (lf 12148056197) (lf 12148056197)) (node (lf 141300197630113) (lf 7822257243650597011486) (lf 141300197630113) (lf 141300197630113)) (node (lf 12986944727638820388896) (lf 135802974240838) (lf 12986944727638820388896) (lf 12986944727638820388896))) (node (node (lf 83418980840614172431630340) (lf 9482761497348356702400) (lf 1153052357228871712) (lf 83418980840614172431630340)) (node (lf 1062952877964951692) (lf 954870335466537012) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 647179) (lf 8486529186987256873000) (lf 647179) (lf 647179)) (node (lf 66527500738633) (lf 7305631306099873546252) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 18143888236565) (lf 3440961) (lf 8707908134668730171440) (lf 18143888236565)) (node (lf 516153) (lf 1035953271707844708) (lf 516153) (lf 516153)) (node (lf 51132995510293) (lf 8855464086054305038408) (lf 51132995510293) (lf 51132995510293)) (node (lf 62129856929895) (lf 140746884317196) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 122608365609119) (lf 3260783) (lf 140752253059152) (lf 122608365609119)) (node (lf 68723839311901) (lf 6862972507520915324956) (lf 68723839311901) (lf 68723839311901)) (node (lf 53332555767885) (lf 792711603165724686) (lf 53332555767885) (lf 53332555767885)) (node (lf 2023651) (lf 1044913185855406094) (lf 2023651) (lf 2023651)))) (node (node (node (lf 106507) (lf 141304224522429) (lf 891797393983979546) (lf 106507)) (node (lf 15503581351) (lf 900827138461597726) (lf 15503581351) (lf 15503581351)) (node (lf 97926090784102505085681668) (lf 9298167906335885885470) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 59930162520101) (lf 120958292295768) (lf 59930162520101) (lf 59930162520101))) (node (node (lf 7822230218758660702340) (lf 3162383) (lf 999889283538616356) (lf 7822230218758660702340)) (node (lf 16040583343) (lf 1035935129162006586) (lf 16040583343) (lf 16040583343)) (node (lf 6241787981) (lf 8855337970971087274030) (lf 6241787981) (lf 6241787981)) (node (lf 132506789404841) (lf 792710504794947596) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 33537050976269) (lf 3162443) (lf 1044938474622943292) (lf 33537050976269)) (node (lf 1564839) (lf 6198817661073102192664) (lf 1564839) (lf 1564839)) (node (lf 103367511432038939215052822) (lf 9298185950421209350228) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 131407411994799) (lf 8117234003248553295886) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 6509830175) (lf 3473785) (lf 8707908159957497610334) (lf 6509830175)) (node (lf 16980123837) (lf 9150422815860589019164) (lf 16980123837) (lf 16980123837)) (node (lf 139103322218653) (lf 806241100657721370) (lf 139103322218653) (lf 139103322218653)) (node (lf 7852564533) (lf 8560280120191559106574) (lf 7852564533) (lf 7852564533))))) (node (node (node (node (lf 548899) (lf 2039929) (lf 792714902841458708) (lf 548899)) (node (lf 864779649745649816) (lf 107215269134347) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 12953575583) (lf 9371909845535072895004) (lf 12953575583) (lf 12953575583)) (node (lf 123710025162959) (lf 135801497747504) (lf 123710025162959) (lf 123710025162959))) (node (node (lf 663567) (lf 9445881521099734106302) (lf 8560081971703559094304) (lf 663567)) (node (lf 1044936280432255142) (lf 954870334661230632) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 4899528773) (lf 8264979106917989695528) (lf 4899528773) (lf 4899528773)) (node (lf 61029942616135) (lf 8190993956846249820172) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 5972959257) (lf 3326245) (lf 1071953475719954480) (lf 5972959257)) (node (lf 106114751783081) (lf 1080973874818842696) (lf 106114751783081) (lf 106114751783081)) (node (lf 5302181903) (lf 8855401027962940342330) (lf 5302181903) (lf 5302181903)) (node (lf 16040960235) (lf 76971183210508) (lf 16040960235) (lf 16040960235))) (node (node (lf 121508719763613) (lf 3244381) (lf 1062977062656868420) (lf 121508719763613)) (node (lf 16711622837) (lf 9298239960631389061144) (lf 16711622837) (lf 16711622837)) (node (lf 53332287332377) (lf 1112467182681440268) (lf 53332287332377) (lf 53332287332377)) (node (lf 13577312605488510992432) (lf 1153009475066789902) (lf 13577312605488510992432) (lf 13577312605488510992432)))) (node (node (node (lf 303109) (lf 8389615675) (lf 1071938082557263892) (lf 303109)) (node (lf 55528894308389) (lf 1116999920173121560) (lf 55528894308389) (lf 55528894308389)) (node (lf 11806208974138999439392) (lf 9298239962830412316700) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 53332690051105) (lf 108863664209988) (lf 53332690051105) (lf 53332690051105))) (node (node (lf 10403094675) (lf 141304224686305) (lf 990879885126402080) (lf 10403094675)) (node (lf 1941693) (lf 954870335063883822) (lf 1941693) (lf 1941693)) (node (lf 7047159881) (lf 9150485872852442087464) (lf 7047159881) (lf 7047159881)) (node (lf 66527500755045) (lf 6493947545257412608012) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 85232590957989897477251082) (lf 3424567) (lf 990888681219489840) (lf 85232590957989897477251082)) (node (lf 33538661720085) (lf 1026938375871692886) (lf 33538661720085) (lf 33538661720085)) (node (lf 1728595) (lf 9298167925027583557696) (lf 1728595) (lf 1728595)) (node (lf 13429734148749317144652) (lf 76971720179724) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 52228882915343) (lf 3359079) (lf 8781713137456840015942) (lf 52228882915343)) (node (lf 16845889723) (lf 6641584557038233780252) (lf 16845889723) (lf 16845889723)) (node (lf 14832853203) (lf 135799081992204) (lf 14832853203) (lf 14832853203)) (node (lf 1153054011597586608) (lf 8707655914397899292686) (lf 1153054011597586608) (lf 1153054011597586608)))) (node (node (node (lf 10134610055) (lf 14020088513050675216444) (lf 792718202718519322) (lf 10134610055)) (node (lf 8412526037914533249156) (lf 1035935127148740636) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 9445602264933595480224) (lf 9150422816960100646942) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 141302345474209) (lf 120958292295760) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 117108257235091) (lf 3547567) (lf 792723700276658212) (lf 117108257235091)) (node (lf 11142328850567662002214) (lf 1035935128759353396) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 1695949) (lf 9150620980841263448104) (lf 1695949) (lf 1695949)) (node (lf 66528037642281) (lf 8707583855704349605900) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 15944730714125) (lf 3178821) (lf 891816085010546748) (lf 15944730714125)) (node (lf 516135) (lf 1144039662764933220) (lf 516135) (lf 516135)) (node (lf 121510330785941) (lf 9150620998433449492552) (lf 121510330785941) (lf 121510330785941)) (node (lf 62129856897071) (lf 8560289126291302236172) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 122606218076303) (lf 3441009) (lf 140752387293264) (lf 122606218076303)) (node (lf 11658900734477227950108) (lf 8412499009715336232988) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 51132995575837) (lf 98415820800014) (lf 51132995575837) (lf 51132995575837)) (node (lf 1859795) (lf 78071231807502) (lf 1859795) (lf 1859795)))) (node (node (node (lf 9887797112474035109892) (lf 9445872513900345000124) (lf 1044919782925271066) (lf 9887797112474035109892)) (node (lf 3288670245) (lf 1026927928028200990) (lf 3288670245) (lf 3288670245)) (node (lf 1630279) (lf 9298275992726942973982) (lf 1630279) (lf 1630279)) (node (lf 64328745918501) (lf 1112511168515915868) (lf 64328745918501) (lf 64328745918501))) (node (node (lf 2080579607) (lf 3277077) (lf 140748494864420) (lf 2080579607)) (node (lf 8781505959783715618958) (lf 1144021520219095098) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 7315497029) (lf 8265006135112823734324) (lf 7315497029) (lf 7315497029)) (node (lf 132506789388489) (lf 8117360102938608271372) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 85837127663781805736230924) (lf 3293515) (lf 990895278289256508) (lf 85837127663781805736230924)) (node (lf 2023591) (lf 7379454317788934766616) (lf 2023591) (lf 2023591)) (node (lf 1108007568553951382) (lf 8486511197877514797142) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8855513644349823500462) (lf 693632413309550606) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 6509830173) (lf 3219847) (lf 6509830173) (lf 6509830173)) (node (lf 139100905971869) (lf 8265042150715703230492) (lf 139100905971869) (lf 139100905971869)) (node (lf 9298167940976811344028) (lf 1112510064575086618) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 16712114389) (lf 8707908115977032499214) (lf 16712114389) (lf 16712114389))))) (node (node (node (node (lf 1335429) (lf 113643491687329514818043960) (lf 8560081965106489327636) (lf 1335429)) (node (lf 1008911880453079192) (lf 878294296514854936) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 17114325179) (lf 9150593952646429409308) (lf 17114325179) (lf 17114325179)) (node (lf 140202699612375) (lf 135801497911344) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 270349) (lf 141304359002353) (lf 7305757417884556427296) (lf 270349)) (node (lf 1532067) (lf 1035935127954047016) (lf 1532067) (lf 1532067)) (node (lf 57730333745223) (lf 9297996775047603634216) (lf 57730333745223) (lf 57730333745223)) (node (lf 131407277777123) (lf 1152999579327774732) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 101715631349909) (lf 3522857) (lf 8117459201921619902512) (lf 101715631349909)) (node (lf 16174686377) (lf 1144024264971190339) (lf 16174686377) (lf 16174686377)) (node (lf 14966972615) (lf 8486511182484352008250) (lf 14966972615) (lf 14966972615)) (node (lf 16040943843) (lf 1044912086343778316) (lf 16040943843) (lf 16040943843))) (node (node (lf 121508719730829) (lf 3162463) (lf 999907975236288582) (lf 121508719730829)) (node (lf 12416524441) (lf 6862900449926877265948) (lf 12416524441) (lf 12416524441)) (node (lf 53332287234073) (lf 1112477078286237708) (lf 53332287234073) (lf 53332287234073)) (node (lf 141303419363565) (lf 738668410120208398) (lf 141303419363565) (lf 141303419363565)))) (node (node (node (lf 4630618117) (lf 17114833147) (lf 1153042460818767892) (lf 4630618117)) (node (lf 10773348927598900822020) (lf 878294296783290396) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 106115557171377) (lf 9372080982320913285148) (lf 106115557171377) (lf 106115557171377)) (node (lf 53332555800657) (lf 16576544836) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 1220629) (lf 141303956250817) (lf 1071944679627030560) (lf 1220629)) (node (lf 15906250917) (lf 1035935128356700206) (lf 15906250917) (lf 15906250917)) (node (lf 15570903238) (lf 8486457129393218813992) (lf 15570903238) (lf 15570903238)) (node (lf 62129454243913) (lf 693631314334793740) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 102815008776339) (lf 3440955) (lf 1071953475720118320) (lf 102815008776339)) (node (lf 103916265447573) (lf 1135024766928781398) (lf 103916265447573) (lf 103916265447573)) (node (lf 14430150867) (lf 8265105225299742343240) (lf 14430150867) (lf 14430150867)) (node (lf 16980484331) (lf 1062926485121794060) (lf 16980484331) (lf 16980484331))) (node (node (lf 88521357615255) (lf 3309929) (lf 127550328864848) (lf 88521357615255)) (node (lf 35738222026805) (lf 7822176177757792567324) (lf 35738222026805) (lf 35738222026805)) (node (lf 14967070875) (lf 1112516660705427468) (lf 14967070875) (lf 14967070875)) (node (lf 1007699) (lf 7305757407988951777294) (lf 1007699) (lf 1007699)))) (node (node (node (lf 13356032135) (lf 141304224768221) (lf 8707655920994969059354) (lf 13356032135)) (node (lf 6912598055) (lf 1134992876326379548) (lf 6912598055) (lf 6912598055)) (node (lf 581699) (lf 8412616104405159706654) (lf 581699) (lf 581699)) (node (lf 6913040483) (lf 127555362160720) (lf 6913040483) (lf 6913040483))) (node (node (lf 99516071190661) (lf 3227913) (lf 8707655926492527198244) (lf 99516071190661)) (node (lf 16040468655) (lf 1135014320561684532) (lf 16040468655) (lf 16040468655)) (node (lf 1695939) (lf 9372080988917983051816) (lf 1695939) (lf 1695939)) (node (lf 108807751456828358694338600) (lf 738667310071709708) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 51129237069837) (lf 3293509) (lf 891816085681651772) (lf 51129237069837)) (node (lf 1515699) (lf 1144040762276560998) (lf 1515699) (lf 1515699)) (node (lf 1098999269653364884) (lf 9372062992111659581512) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 69826438291503) (lf 8707908114877520871436) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 8191210140627843104918) (lf 3359091) (lf 1071986461069115472) (lf 8191210140627843104918)) (node (lf 139100906021045) (lf 9371729701549977747484) (lf 139100906021045) (lf 139100906021045)) (node (lf 105181121531399715726917660) (lf 1071934784022142990) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 8389599349) (lf 1062927584633421838) (lf 8389599349) (lf 8389599349)))) (node (node (node (lf 81605370723245044522893318) (lf 2089087) (lf 990876586591584282) (lf 81605370723245044522893318)) (node (lf 89464347826477860678582308) (lf 1135014319085289502) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 98531217785703672605851654) (lf 6862999535715749363752) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 130307766132963) (lf 1071986465699643500) (lf 130307766132963) (lf 130307766132963))) (node (node (lf 10671562903) (lf 3490073) (lf 8191201142220318539824) (lf 10671562903)) (node (lf 62125695688745) (lf 1008913531800387648) (lf 62125695688745) (lf 62125695688745)) (node (lf 7315496973) (lf 8265006138411358617658) (lf 7315496973) (lf 7315496973)) (node (lf 128108474212521) (lf 8781442889593360089100) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 121506840682651) (lf 3244369) (lf 1044943972181000260) (lf 121506840682651)) (node (lf 4362543157) (lf 7822320290746845429784) (lf 4362543157) (lf 4362543157)) (node (lf 53332287348821) (lf 9371954913417183887446) (lf 53332287348821) (lf 53332287348821)) (node (lf 1974385) (lf 8781343811501069385742) (lf 1974385) (lf 1974385))) (node (node (lf 53330676293657) (lf 3441021) (lf 53330676293657) (lf 53330676293657)) (node (lf 4362592315) (lf 9150485866255372320796) (lf 4362592315) (lf 4362592315)) (node (lf 69825498701915) (lf 1112492472791433248) (lf 69825498701915) (lf 69825498701915)) (node (lf 16980549813) (lf 6936669407425293664276) (lf 16980549813) (lf 16980549813))))) (node (node (node (node (lf 1597575) (lf 141303956185273) (lf 846758099175309332) (lf 1597575)) (node (lf 11208532131) (lf 878307490654584856) (lf 11208532131) (lf 11208532131)) (node (lf 1581121) (lf 9150611967044938924060) (lf 1581121) (lf 1581121)) (node (lf 8265145767599913156766) (lf 1112516663121346608) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 5436088333) (lf 141304358969569) (lf 87966299488288) (lf 5436088333)) (node (lf 1450149) (lf 1116985074618228776) (lf 1450149) (lf 1450149)) (node (lf 57729796874309) (lf 8265006128515753967656) (lf 57729796874309) (lf 57729796874309)) (node (lf 131407143526599) (lf 6493920523659648335884) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 101165338640532) (lf 3211569) (lf 8781541988576371720240) (lf 101165338640532)) (node (lf 434227) (lf 1026937276360065108) (lf 434227) (lf 434227)) (node (lf 14966972559) (lf 9371954898024021098554) (lf 14966972559) (lf 14966972559)) (node (lf 1941613) (lf 891789697402585100) (lf 1941613) (lf 1941613))) (node (node (lf 8117414157133615939724) (lf 3375457) (lf 140750776565830) (lf 8117414157133615939724)) (node (lf 34638710399003) (lf 8264852999531353325596) (lf 34638710399003) (lf 34638710399003)) (node (lf 1794139) (lf 846775145632071692) (lf 1794139) (lf 1794139)) (node (lf 141303419347177) (lf 6936768483318561112078) (lf 141303419347177) (lf 141303419347177)))) (node (node (node (lf 11074117765) (lf 17114816699) (lf 720660608143589402) (lf 11074117765)) (node (lf 12148088997) (lf 878304192388087836) (lf 12148088997) (lf 12148088997)) (node (lf 141300197728417) (lf 8264898036627138740254) (lf 141300197728417) (lf 141300197728417)) (node (lf 12986944728738600517712) (lf 129754385449028) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 46732801187861) (lf 9482770506747171700928) (lf 140748226494496) (lf 46732801187861)) (node (lf 12684927117) (lf 1144021519413788718) (lf 12684927117) (lf 12684927117)) (node (lf 876621) (lf 8265105207707556298792) (lf 876621) (lf 876621)) (node (lf 57731273269289) (lf 6051252709085342334988) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 981886983952629915) (lf 3326269) (lf 8707854091473201627184) (lf 981886983952629915)) (node (lf 9002857885867424759972) (lf 1080987068958376032) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1744981) (lf 8412724213885960978504) (lf 1744981) (lf 1744981)) (node (lf 16175177933) (lf 999876089399148556) (lf 16175177933) (lf 16175177933))) (node (node (lf 88521357582479) (lf 3260781) (lf 999920069864292432) (lf 88521357582479)) (node (lf 68723570860085) (lf 8855193845887406506012) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332555817045) (lf 140749501988876) (lf 53332555817045) (lf 53332555817045)) (node (lf 2007267) (lf 8707709957593427836942) (lf 2007267) (lf 2007267)))) (node (node (node (lf 598041) (lf 141304224719069) (lf 8117414153830718210074) (lf 598041)) (node (lf 15503532199) (lf 878297595452440606) (lf 15503532199) (lf 15503532199)) (node (lf 1728707) (lf 9150539910550412492830) (lf 1728707) (lf 1728707)) (node (lf 15504007331) (lf 130849266335795) (lf 15504007331) (lf 15504007331))) (node (node (lf 117110136283269) (lf 3244301) (lf 90165322743844) (lf 117110136283269)) (node (lf 131403519221903) (lf 954870335869190202) (lf 131403519221903) (lf 131403519221903)) (node (lf 1925315) (lf 7379562416274619760686) (lf 1925315) (lf 1925315)) (node (lf 128108608659657) (lf 8560027917512914272268) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 51129505521685) (lf 3227975) (lf 1153030368875036732) (lf 51129505521685)) (node (lf 2023609) (lf 1144046259834699888) (lf 2023609) (lf 2023609)) (node (lf 1761367) (lf 8412724220483030745172) (lf 1761367) (lf 1761367)) (node (lf 110621361574202983892762670) (lf 5903624714399380570126) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 35736342749213) (lf 3375481) (lf 140752253059160) (lf 35736342749213)) (node (lf 12953559221) (lf 8264979100320919928860) (lf 12953559221) (lf 12953559221)) (node (lf 121510733455517) (lf 98416223518740) (lf 121510733455517) (lf 121510733455517)) (node (lf 8389566565) (lf 999877188910776334) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 113261375897743) (lf 14093884496544902398014) (lf 6493992592248802672672) (lf 113261375897743)) (node (lf 101716705222821) (lf 810740296400142376) (lf 101716705222821) (lf 101716705222821)) (node (lf 8486466157489772093634) (lf 8412526037910170271784) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 134706081079461) (lf 6051171644292049518604) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 14429642899) (lf 3244315) (lf 1153024870511509552) (lf 14429642899)) (node (lf 4362477609) (lf 1116999922857476160) (lf 4362477609) (lf 4362477609)) (node (lf 129757137707148) (lf 8265096210403906191418) (lf 129757137707148) (lf 129757137707148)) (node (lf 136904835670185) (lf 846753701128798220) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 103914386186381) (lf 3359063) (lf 127550328799300) (lf 103914386186381)) (node (lf 4362543145) (lf 9150485864056349065240) (lf 4362543145) (lf 4362543145)) (node (lf 53332287348809) (lf 9298276029010826690656) (lf 53332287348809) (lf 53332287348809)) (node (lf 62129856913489) (lf 720654010268516366) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 123705863954589) (lf 3408255) (lf 123705863954589) (lf 123705863954589)) (node (lf 4228341807) (lf 8412670146501176623132) (lf 4228341807) (lf 4228341807)) (node (lf 69825498701903) (lf 135800424103968) (lf 69825498701903) (lf 69825498701903)) (node (lf 991351) (lf 6936696429023057936404) (lf 991351) (lf 991351)))))))
set_option maxRecDepth 524288 in
private def p37974 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x614812854323254d4e1c98448a6a3029c9a7c0a321554d360d281c503724cfa4e0c01d262d238e26384c3097a26e44e089ed133a23ec471812d000601ba9a5c0a72693026478f5347814602647635343a68606e4833815902a24d168ca924720494d0e0a2932300f6465400d801302b201c4833934189a604f2965c4c709864b2a99fc501098e131426184bd2336465c83387310a2226e48ce933d93da23ec998d331025d4cee009932ca67314fc2ec53378552438299ac9c9127523964a088e4a66702847925331873a4cbe174871b053a007403e532d85d201f2994c8870b5a13ec0c986490bda4ca430e532b8f32220c3b8498d93de2632994c54f0ae14c9e38d829d004a138a992c04f0ae14c8e988801300f54c862d68622a63f16b444386490c454c7632584fb031a16b431185ed0be2223498dc7f510d94c660578874a62f1c6c14e5315815e16dc09e5313a2be221c8ae531189f60634038530f901a2024313530d901a202430e49b7936e11a2985c2df00f924064e48900a613088416353078f3a1dc2982c22105394c0e443862290b3216443087d2a6034bc44c952ff886a11141b951dd86520c9c013463da4321cc2118c26f046118ee31d86370c7a430231dd1dd0c7642ea97ec8c70eca230297dc1c50c3d4be697c86310c6e479297cd1c70c56473a917c4f9245d4bde0df81c306e54bd612a91eaa5e713dc019806f24321cba978c99d138118961cb81208c43189426c8620a5df03fc2b7528b9012105c945489190122242976c399051d4bae41588010ea221f2974c32301a60e341a052e7831e061c2ab52e586ba0d640ed52e38c9617c24b8c97109994b864a88974a5bf10442254823900e208a46bc9dd11ad4aa629f85ea93f74aa44fd52dd93de26ea913c807244d4b6e9468332a5b30e6c91352d78bf644c296ac0d502390e96190812707494b4e19083a4a5a30d741ac81d4a59f250c966c9fd13f54b2e056812c92a327bc4a852c9825a4b1e90d88daa58b040c961c5370ae14b06472894112b1252e4a5894d13f124964f28924a57f02f4199493393fa24ca95ec6e72575446e893911b0912442a95dc25f0d494ae61b48118a56f19dc3e952b5a5360cca943c80707324a1a410c8070dea2082959c80707321fac37d882093af1bec4eb52b181b617b2957c7ff0fb6484440b897fa55225fa495c16b1d71233e467892a86670c7c199497b93ea25ea956c08f1d194aae19183e307121fdc1a052a993fa277a48ac9d312294a9e39e8870a54b251c4f1c9e513c54a8e46689e8868b0c8c1a252a1922a274c4f3529f86460e241a0529d8e7a21b294dc92313c14a660a98eac9fef3fdc0ab9020a52f1fdc4375295919e252a949c65b0d014a4605b811293af201c3f8838f1041234646889d70f714a3e32d86a4a51b2514491c9f512454a2e41f8890925b23444968354a513251c489c9e5122526be4fe89aea50f1fac41049d193a627427f9c1631fe54a163e68372a50736a40418dce91ef055c0a49004919b233447b5281864a202441f87d2867f0c8c19f434386460d0a93fc82f07470c841d1524da49a020c93ec08f011a3baa65fccbf24f7020c0478ed6a4f327f44bf5277906e223a93ac0c324e72554477c9c911dd49c629b855890eb16cc09e433d86460cf2438c8750f7a21c2937cbb318f20ef4644526d901a03ec29b856ea4d7201c3f68b86a4c3201c93052698fea21ca932d26524cf025c0528e88a4cb39f404d8f82a4c7328464e858d193d48761fc842d06aa48744a14cbf9cfe026c7ca468b900e32fa342c7bd0f96155a228cfeb0c6e3f6a091c6850f7e1a2a08dc12306ba046a227c45106b2113a930c3990fde209292fc39702420db4146525d815e04f292dc7f90d014966090811f24af061492ac03d00e1494e09081c706e549461c982010241493e221843306e526de4ab86d51197232c4db524da49a029c04d8e80a49b3e9404c8e88a49726f4924c9dd12a5159e4028566a48f13ec01e9245832601c24c3c95113de261a241c45d0905209e4038399104d15761c88397042d15562aa87c10ab9246e3de87cb0aa50a464e9891a85170a2c1ad8290970f0e644124b85970a2e1c5c585771719490e06d855899830e6c4134cbf87362092659ccb31982330c2bb8cb8996732cc65f857b196932ce2c0858d19652e165c18b890af62e125c1c5810b1a2e0a920c2670cb61a8a91fc2d70edd48f622a84ef0cd200c4234523b89de19a439752398712113291bc8e1246b27244c8523388aa13bc338803b08d148c63f987d2a45f1c542714237807611542348237245b255c486c99d121948ae20c8372a45316dc27152278fd6208a912c2d500f9488e1cb8288a44327b44ad521f8efa1cba90ec9fd1259239e4f688e6a43727b447d521993822674471521791be48564ee890a86970d2c1a88428a42717243f0884e934726944d152118a621592907c5cb03de1902906c80b04be0dca905c417107e0eca904c5210101481e1cb920581f6047a901c393040e0472900c3fb03d210b28ffc8090ed247f613386a8a3f71d3c12b82cea3f347e46c486c5199d47e635686b319a147de35686b11aa547d635686570ce547ce07d856ea3e30a1413e8372a3df015424251ed86ee0edc21351eb8cae1a4a408c7ff10212dd61bb838116e9) (ReplayFast.packedGroup 6 0x26f44df89ed13ba272447d890b13224b2c09685d91eca02ac00580030a7e061401e80e906560aa41188f949377140c287850b1fa614347ec88e3037a3dbc0d284c5097a13ec0c692e3108a1cc44dc89ed11f64b2c84b48e3837a3dbc0e081a51ba2140426284bd1d12238c398884510923f6c7e8864d110e16b430e89bb1faa48647e149bb8f32230c2b881fd0a6e17ba228ce270a1a143c28183071fb2142c7e980b30a0211440a28b8f1d1226ec7e8815902d63dbc98a8f64971f05140aa816702da3dbc7b293191fa11146713850f0a060c1c7eb850d1fb2142c7e980b30a02131426184bd01323a244dd8fd110921cc44df89c91322175c2ec85030a1e14042858fd30a1a3f647e88b8f08a23f3a5c7d30309a6495c7b285471f8526ee98f931c860f02cc713850d0a16140c2809379060e26ec0e281b9239a41b499d8159237d26ee2808e270a0602cc9bc93230a1a0c1c03d801300364cfc8ac91c502b241ca183c0b326f2389c286850b0a06140426384c5098612f418381a5038a06e48e691cb20da4cec8df88490e624cf44dc430781664de4713850d0a06140403f82e9060d16d603d804f0c9a221c9a386210b6a26ce4068570923f27944d943078a0201ec03f82c9009e014499182f1098a130c25e91d71cc2398c8e288490e6226ec4df89ef1392247c4c885d90bae18a4172837326fa107c2228393060e21c43d5805d171d4df610a8185205e150c8dd53798166389c285850326f2071404c8f32a6f70854108839308954de6713915f0a1a140c9bbc0991e714dc640f83728167389c28180b326cb028c84c5325858e0ba438d930493b327643dc40b39c4e142c28184c5098612f40599325237e472c858884902ca1cc44df89c91322175c31c91b4a64b389c281932526c7028c85a53318e361dc2992c0a30166389c286850f0a06140426384c5098612f48578f83216e212439889b913da23ec99281a5039e40fc0ac9330a6c3050c9a4c01b00f54c9e174871b26c14c9671385030a02143c7c1850d22b242da8afc50122b30ba403f5097a48e3d92059ce271276389c05985030a1619249b2495382963ad2059ce27016624ee0518503217102ce713850d0a1e142c28185010166396c8e58fd723ae42d42d6931f03a6073c04e8f3709f64d2442b83b322bd02ce713850d0a1e142c2818501098a12f44a98731137226fc4f689c911f624ec84b84fb22b237446e78fd31fb23e0c2d68887263e108430e81a502064ca47b2815d25960f347b7839d030205042f880230166217c9b15159a2b2140c91dc50b26c9456625e84c50e6226e44f688fb014645628afc2e9264d456628685030a0237fc85b931f034a073c0e8903f2652400c0a892caa12f389c2878503212e45648af50978a16140c84b51599c4e12f426289530e6245642818501263e06940e780a31d9240fc0aa88e2a2b31434281915892a7389c286850f0a16140c280884512a613ec91d8953108a389c2858503264a4d9605190b0a64b13ec28685030a024d24989c0a3216d48ee6e88fd31fb216b49b2495392a6389a8acd1591e71254e287850312a6457e744809d1f05254e422850b0a06254c84bcf33013a42c24a9c50d0a060bc428084c7098a130c26084bd22be3b2479c8f0f263e425c0d281cf0f323ad479a814b091a19a491d89b9137a27b44ee88fb12a604b40018468a2bf143428182f10a02456498f9097039e1e6404e909f207e42cc0aa9218a2b3027485b5097910e4dc2791c6390ba9389e79191570a0a45648af8e270c9a425a713cf2322ae141c28291592626457c2848fb722ba389c2809097038a4d1c03d86210b6a4c929bac1cf26294dce4dd89ef12e94dc646188bd072a11240e982ed0c4613843b850978152425a9a4d31f03a24d22475c8d513de23aa9b7c105042d4db61b48448a4a303dc9285219898e131425e80372476486403752c5901a4b129b5c80d020615c29b4c9dd11d926864f189a0a6cf23ec4f6894e930727944c153378442093a999c4610e3a138a791d337108a140479180a726664d9c9ae91970a263f3499d934ea6cf467c27d85ad0c9217c40c6934ea6774cec98852e38b5a4b8a9b2d31f110e17ac962861ca6c73cb427153498b5a192444385eb0c3a4b0e40692c29e5b1c6438b87d29e474cdc7968f2301424cca9a3c1c526054cce8cd884923293c8e79488491e453cb699b93471e5a4d249995361853a00740405349908a131c26184bd0b5a192c2f885eb028a06240bb853f014e3c7c8129067006602b403788db11be27b44ee88fb11da04c41df80c89e5b3cb4999d33326914d7e97f8373103e231a999c50526653cb69a393490a123cb40508e869e5b141c2698501038a028479693031e554d768d4919d0a22465a8d4c5070a0a46a299bc0a7266e02347e6535b8b6e04fa9acc22705394c0e3269302a6af1efc3e48872a69b230c31188c510764d163f58872a68711843e953418e36138a99bc0a722ae4d2c0538501266e4d0c855815d02ca4d1299bc0a726964d4499b934d0a0201ec00d801320ce4cfe0b9934100e14cde9a880a7024a4cdc0d281c5267d4cde9a880a7266e4d2a9aacc97076e321299bc50100fe0b2499184c5098612f48cd91950e6226ec4df89ef1392247c4c885d90bae18a49aa841f060e09bc99b5355842a)) (q (ReplayFast.packedGroup 6 0x148481e9326a3ef43d40a2916909ee062480f803300de236c90d817720ba02b40418fb9235247da908c51b00a601ea8fbc2d500fe01e426d851f003a0a748b2839d0b5204c28f6c0871f712e3e5c791eb813243d28d4c1a5038a27cc2d491649ebb14849934b8f828a45a427b8189203e00cc03788db243605dc82e82f112b64b2c0d293771707140403f807b05be014c8b5850d22ad26de22a89b693fb03dc92943078f8a0c1a4fac06725e527ce01992c893df15ec957486d8a4221b24f6c7192655279628e930293bb200c97a48f7829e23da4edc7fd248527662cc8b82900b200c8f5469590061a52348c8030d211a4e401869288cf1154233446b88aa11aa236c45508d9119622a846488d3115423443a786420e9a1d0c3210741158e40285628acb20142b249d3900a484240ac7ff102920663ff881890271ffc40948178ffe205a43fc80110fd2206400888090f7200443d487d900221f2099c06b026504c60358130825f01ac097447388ae11ca23bc45708ed26b635791f6825b01ac0964331863e0cc219ac31f066901de034807688eb115c23a49ab87ee47b2037c06700dd242e0b8890a933b26747ae49a98a4248624d2c51f171d267628191a8929b147498f4939929a24e248ec94d1239245e4a68916920b253448248f9929a23e21aac9e506a925064f289aa927f250449f490f9282243a479c94111e5259e4f789668b5726942d54985934a26124bec9a512f9265e4e989ac931327d44ec496f93ea27ca4b6c9f5135124d64fa8934920727d4481491993fa2462483c9fd120d24f64ce893c92bf27744af48c993da2322008c9ed002125ae4f689968f73276c3dc45ab931216aa266c96d099925a64b584cc92cf25a4266492f92de1332464c96709990d56497835480232324008537f88aa129c334803122bf13bc8af52d9900e4b62975c40725d54aee40592baa57b202c95e52ef8a764bba93bc80924ed20861cc8820a51f202c9474b87900e2e1a920c80b248148f6253923c890b1174242447f88ba11fa8f7c45d23dd2dd61c18b7491272024449488f9012223a29ec45f0a7920964038824816b0ca405a434186460d02352c80b0d4947f640591fc8d53202c35446a190161a82351c80b0d451a9e40586a689031174240466188c219828f9c80d23e515b6406856c8aeb20342ba456f901a15ba2b9c80d0ae54d162909344a56722a4959526b8dea49aa4add0f512b6482a9bec53f0bd9256e4ad915721ea4ddc4e4c0530a3648924e3c75d0c16271c4cdc9c913354b26033814f015a4b24037537980420a5c0a0537781063ee29b6c373022e0ce407051a78b62469a4add0f505463bfc041895b1f7123b64ee88ed0185256e8b482a31dfe13dc22b8049005645442479161053e436c338846922be253c38689ed22d6256c29082df08ea01fc2b081c522c94d7626784d90bd94d660dc8875042a006c0588431088201e49a7c2d906e5272e4ce89caa5f7147c2d6864b25f54d36290930aa67b122c8b0532f8e1a1d72905c2a31dfd457e234893ba4961cba46cc94111b116d642485d6816702cc2da893b1eba1ddc280920b267a142c722915f03724cba8afc0b30b6a24ec8af8f5ca67b457c0dc877726794d1e1418372a68b0144175807ca67b394c280932fa07a4cba98ec7f310e54c4e1c4839301c148ee0e48372a41702cc2da893b247602cc2da893b269d469e2d787d2a07b482c90c4f5da6ba142c28691cc9277140c2828789234d16d605985011276071403f85b5207a140c28682e923b516d6280893b038a01ec027805100fe02cc98e93130b6a193405987770a023d742868e6123ae398c97f878723a64d3432692ff042e222c442837326be15741cd88730f7e1fcc8fe8702a62714040e2931f26463d742869376927702cc989893b20793cb6796876aa6530e4c1c480e692a74ca40b08952a6533b240aa903ea6271404989888701661ddc90c5313a6524c74989533b865e0322498c355129a24c2989c50d26254ca605987770a023d744439218a63b148c059531591864d1446248fd93de23f290cc2e92661052e0a5815902ca40fa0a5d0af029641aa8d8c391089146be38e9358a12f1c24383865b0d5141ee2598704a07b46c43c4919e9ebb3d748cd8507235d3d763be878923392e3e2db81cf171d3aee75d8ec31d6205347814ebb9d7605240b1905e9d77426c0ab903c91bb27bc46e4e2784860a2a660c45f09c5130e261815902d63d72261cf6702a23dca260c325241512f601c84c3098212f42a385d908ce26464c889c912a92e3e9a4813c937726ec7a481591d7526ee0aa816d20f5242e0dc931891f70e7498b48e390921cc2172c2e506e5223607381a090db2224176877082334db408c43b3864a10541d944c7898e05840a581651d7115c600d82e92411131e263816d02b23ab2263cecb02aa410a228c80719810c1e3e487190d4a1dd2118c325076507063e98f2d08c2138a059ce270a06070428080b30a1e3ee42859165038a14348ac916a838302cc713850d0a1e142c2818501060e37447e98fd91fae11440de81c11ede08c40a2815502a205647448f651fa24ca427d864b0b5a17b42f887f50a9e21b42b8888d0c3908c6281850f0a163f4c0de8f6f034a14347ec84c7098a130c25e88e313763f4442487311372) (q (ReplayFast.packedGroup 6 0x50264038702a80f11d495785830185501628f81c500f5500e431864f0be213843a15401821a030a9ffc8c912e5243e48789c2a7fb25cc29653fb90c617aa9fcc95f12ed4fde04d8500a7eb147c30f53f38b4e259a9f8c1c525e54fbe32485f08a2f145c24152298e3648a2387c70f0ee14f7e3fd93dea76f1c6c9db475b8eb624ba9f6c83d04614fae38693e727ad4fa691682349e4700c42768541094a3c8c4c8846683a3074403d53e7a5e224ba9f2c03b0ce211b29f1c95f12d14f8601e817900e14f7e124833ea7bb13ec0c08070a7b70df440953d989de119a9c9c51f039e4e4a77fc5f10bda1fd441c87d28a03140477f51eb807247aa9b2c96f10994abe2c5857708e91406957850126c93c8e2a08f22a7af19c490f53d591ca01ba9e9c1030ae5487e386921e930f15842cec467130e16729e8c7f30d054f3e28888c8a69f01ec9a7807ca79b0e341a053c78a8a4f1c9398466932b23cc4ca42eb85d60bb41b947118a9e1c42172c2e105c94d3e20c934ea13305f405781409dff3bfc280809721311ee649c87b8a79716a409652c9809e01441b9523b8a1a4b224c0c1cd2475159629885650a9225ec4c053c78a8a4f1a9e4c05706e54f1e08580c2a78b1c343a7872e8cc3089c33053c3871a0482921c519248523fe9b488fe81d71fc407553c181c21ff407153bf907a0eca389c64f0be11c4638987110fa54ef607080e30ffa0cfa9ddc95f131d4ee62b08474a76f0ba414e4e2b8a1a38aa1d8c5bb07620502075c38f10450396075801501c94ed62dc87d2a7674bcc16f9345038606fc97b91f108820c6a4d8c9b112da19ca660c4f90e8621a442d91a719821f4a9d8c1b9272947ae27691eaa75f146c03e53ad8a8e030a9d5c54508cd4ea6290932ca73713e44318742a3d7151c2334501a3d60ac428051eb8a023bfc15291eaa56f224c461520b918e23148b5c837112545a620b883f1125459633d92b6a2c7196c351486f912a21ba8b0c07b009e0dca8afc5370add455e47780c89203240426651518b4e04c287ac5a12735436e23a905d08cd38ae336848d1c554176910894e9f7319b425384689c5711a4347894f244211da5c1c609133625824adc7f510dd234e91088d28a03256c280920b1f7238ac4ad8b83242202cc87a49e58f3227944439396a03f221c30e495b92b63bfc8b4915f24163ee40dc9151203e1c2c386916b054614849a282e921ea01f400e8053053a455c15483b30982123c86d87bd0f920c1c4d487750ce209bc34492bd0dca32a280fd01f22c645a44ad8eff24163ee48a884ef08aa457c0e29165037241742d4806b12d2492415490db007619c48b05219815a054c096501fa2d2256c77f920b1f724544277845522be07148b281b920ba16a403581a509f64c449238029003200fc80f90db015a19c4151921921ea13344b8896904de24044879249047204b405f846ca4331c2c386916b0a420ba4271807d24324e9e42083b2a74b03f40808026a74702b4096539f8ff21a228b0d16108d9457e8af920b273d4e864a785a711914e7e7dc939d8a4245629cdc62b0ba948a628e9228a7331fe4341533d871a0cfa8b6c5212645457e4ad8eff22d245ac9cc920b1f72256c77f921122ae115c8b4916b0e1a45448b680010552436c338933d22bd45b68b4916b0e1a45b48b1920b1f72256c77f921122ae115c9cd9151273a13cc46489b90e5e19c415490daa73b169c2d0905d134a45929cdd20b1f72256c77f921122ae115c8b4916d22c613cc8b5870d02e6061482e901f00d6169c464894f22a200e42a3848f08cd45b64ad8eff24163ee48b4916b0e1a45b498893230efa00a401f851b22a2436c8ab84550ce2123c8af53998efa4abe15190f4a417482c04690f4a417256c905516d92b63bfc0c690f522da193c95751618a8245829cbc4e10ed54e560b8925c9c531f2c4d9495b81063ee44ad85011c5638a44ad539188524c2e49a894492b745a40418fb912b6458c27b9391034a07140dc916520ba16840ab930b11b600ac037530b92b6458c0ab916909ee01b4033921b265604bc386839d22d60ba498b852123da00749855391a2d2256c8b180831f7247ac27b806725e645ac9c89387203e00ac037814502ae417492e84d927270b5403f53918e1a239416a807900fe014c28f915722ca115c2d08970a71f1504233538d843e009a9c5c4470f3a0c6a9c4c939140d4e1e0b4803300dd4e1626585d6a70716dc4f253818cb61a0a9bbc88711854db6020936c8eb7272c3ad532ba436169c096800d11914c7e2d392f5815a04c2964c68f08ed46a63ad89cb12c5459e43b855f0c41256e4ad85012592020c7dc8e2b838a4594288850b22d6455c029932c9c53020c7dc8b8323d5256e97a895a971f47c418d495ba3d64b244ad8b8f22d213dc7148e2b01063ee40e181b920ba459c8b5934523524bdc80f8441260608628b3c1b920ba06fc0e1877709ee38a4715877922da459c22391f104320c6c16c91a92606407a984c5a913e54c0e08a811706e54b2696492f58c9e45b2964c099171e4b22979c2df2597148403f52c9a1ea45b4957c4470429256e04c895aa4a7146c0298080a433007414e51f78d3a09aa8f6d309262d2e3e5c787770312407c0bb916923ee1df48b5921923d9490e34d8482a433417427b8e292352) (ReplayFast.packedGroup 6 0x136440588090ee909063fe83428203040477a8e93012a3cda080c101225202247d741018142021c7eb40778b6608442ee80770202217c14940778b5a16cc10880770bba4b9400b8241262e0b8c16b82868bbb4e9c1e9821880ef08442d985ad09ba01dc2ee8415052e4e940ed45dd80ee0844080885f0bba17ba080c5b30b5a1374a4d81db06e2040407e94591aa5177610880770bba0a4e10c85b30b5a134c26e843f086a111c03881db06e2040407e802704420a4c1638d531a82525a03bc017042216cc03b82a105ae509a03bd46900ed092e76f86711ead01de03b8b8d042216b42d980171a76076c081837106ca41f427084d9274e2e2c98b876923de19848d3885f0bde1fbc3818b8880ef2e3410885ad0b66005c69d81db02060dc41b2802925ca06942cf84e109b2198c1258d41234e33e432d8fe10f3219dc3b782c905ae0a5489982c7007a086444d8cfb0bde1c1c29f848700ee11aca4ed33b290f440c9d1c08d1f854cee04780a71f4101de4a788e724364cec9d18509008e01da9d1d3a3014e3daa9d1c0a71ec2521c9d1533b92aa23bc4a788e7293a4cec7b7549da93202348895133887e219c1f985ef01be0d0a7f0c5ad042216cc00b8d3b03b60dc41b28d41234e196c26c84e11fc21dbc16b913329070ac492651338496048a7f0c24b0f2e048a6a0c85f0ff217ba5c6c2110b5a16cc00b8d3b03b6040c1b8836520fa138426c8b8d0ee21dac16b8d410bba217c8d38697043222b44ec8fe09a83138426c876b0bde22f43f791a70d2e35046b9c08d014e3f526a0cfad011e449a69dc419082a4c5a5c6d46917171e643ce801720fa08442d985ad09b24e9c98b821905ce1d8c45b81db23de2e262588fe116ff2e245c58b8d16f616045bf4b8d8b12160c6a04b8b971234dc5bc85991a752e265c68d73171216545c54d738b36165c6b94b8d8afe16142c38b8c9fc346dc7f08095226541f62d685b304224b9426e84d90d5641f42f7886710be4e9ca41949b03b60d941b68371020203f48d38d53044e33e416b8027293a527c35584b8a9434b344cf549f8d56138426c88250432226c458876b0cb632b2a4ec2410511526e1b584191aa541f683e8218a3cf19ac654507da0fa134c22385af23cd5266025850f00ed33e634f91ee97e333e45f883bd19e1479e2ac9257249945c60438fc2a0fb177410885b30b5a13643df87f90fde525ca3493a720fa111421a844703b60db4081810122e247b45c2810306da1aac8f784b1051e522a8b8c6ab09b20aa414484bb09021a94a45507d8b664e9c35585ad09b2230446388890ec21d943ce81db262e0d741b6810304420a248f78cd18976522a254c4a919a140e628286310a592f666108bd9077e2f82657c03928c12e5681c917120fa479c5ca8fee995b32bc656549789c2134c3cb8742a7b71f749ed54958fc60f241998853119e27e2a49c9e3139d524635e8c24a91f24cc4f8548d89c2136424bc80b10121daa249c493092e12348bc548b9aba32aa99dc5011eca3e540a8802f015a4ceaa44c0550905521e7b081511f3d357624d84ad095e464a67dc4e109b2228445b876a972b06bc0a88ba9172a0efc5cb4c5999f62fd40938c589aa74c5c8d78327234d2e163b48763117927665c289d91aa6160c2be8d629aa735742c78d7293b3164c4ec85891ab5334624f849322e932be6578cd10da21b0c6654cd1995e33443658d84995f1b3436986c7199132b66568caf1a8e1b246a94caf8d8a1b3c6a44cad995a32bc3608ca8a90b3bc42b08eeca90720342d985ad0206076c9d38361083246bc8d354818b6216cc26984dd09b20ba4a14947f274e47b498b8017262151fe1099449264d51f6386850711914c1e4439306a8f7168428289668be7012c23b45ef8bde134c2f95479907a50d2a3bd2350bb551d61cb828c8c7b13dc31e806ea8e705dc43a54718ac251be0258474a63f4c7c06483bf0bb151b642485d8a433169c90c546b8a8643d2874c9910bb1435686a90e8a8d310fc10c5467822e110410c546588ce26442ea546389fa4952a30c4e508cd517e0248474a8bb00c425293aaa1ab517405382a321a9517604d8edea8b70eac0a054598526009a944c7d91021477601391dd04c20dca915d289085920ee3e687c504ce48aa41cc8391076138aa2bc39b02415156203887ca8a71abc40242ed85da070c03f545189f606342f6544f918a230c3f58b86a89b1f7440b544b906a4b4aa24c40b0461511e3f085d1109d511610583e108994ebe02993aea88720ac43e54418fc20e041e292bea5471f6c2c9811325462052a1fc3fd085150f61fd8428a5d315ec4e943ef87de4ba2a1dc58d102950e60778593286f02f40895435826a0eca655d435195e32ac3578ca8a86b50d436486bd1a8950d66a786b31a9150ce1fd9431870620549528428a85f20dc448542d8b5a1474271542b8c5a14b2a14c2d50e3614849a692f309c600740dc94269e13026c7845427a74e4c5a36ac6d51196258aa12c41d1125508e4d78692a84300fc988541f8bda17cc2cf8845283b23244dc8730a83709dca0cc915124d4ece3cd93b2a6b305dc9ac53f58b5a4fd2a0bc1770b6617b2a0ac4e10bd9504e027924ea823204c9528426a81f192480f540d82f2497280fc51d203d133626692350ba5502e0b881bd24b9)))) (q (q (ReplayFast.packedGroup 6 0xe3c41250bb871e1fc419f48e1a66a23827efc7fd01ba4a7a0d3c1a71f0a06a47ef41a7835e069c85d54c189ee01baa5fd24912d152f622e845f17294b7e1ca88a125bd04661c98207023152ee0dc8173267e01c400d84cf00f552e63f7868aa96f222c0e38622a96b097c14454b387ca113aa58c5b328b552be2608620a95b014c01354ab89be1dd2a54c51b00a6484424081a50abe1822a53c36d050d5216a42910d294b029c8c054a38a3e0714991549f871a0cf2853c0a9214d51ee273947aa937157c24248ff91fe04b2a4bc6ef0245523616f93aea917026c8c05485a3020a8c04d8f18a7ff4ffc2965481a782154c071547f8a1a4ae28d4c50d23524ae2999c6a10d4e1f248d7933306ce16dc118546f8cb61a82475c06511d60302469c8d300c902c605881b7027951a61c5833ca86f014c92146798cfe19e43e949c780f601f40d282c9138d50a61be8334a7f72124386863ca7930c842008930a71f09549bec6570d294cf6252938e88eb12640248561170611d2993c1650c5e4bf62d084f30b694b9601884a128c14b1e278803708cd4ae60248476a54305149be526d9316263c90d9249025a000c233525b88ce26442e9524180f6085c027805125fd47b6081856ea34f1b6c9205189837248428bac1c5242144ce9248464a1f316b432493faa0ab16b4917503d86f650da4e9c0f313a521ee415887aa02f0df440a405580aa4f227f7c9eb102d3f8613b92a1102d3e6e99b82c69f2714c42a44e0784ee506419a4d539aa646e425091889aa71294255918097e3014c28d848097b30e4c2264b9581f626ca4b6c96d13c12e1695c844c8ec34a6c19a47358082039c010824e8d3b143ca3746978b261f6c40a45e18bc61fd443545df8bbe3e4c7cd86691f39177e2ef866d0ce23fba2efcfc90cd63f1a28bc9b30a2e15ba1aac7ff070e03bc1aa45dd81363f5a2b2c4ef09ca3cda098c0ad006604c4963806e88ff376c1978e0685cf0c9419192e4852f521477441db8956129424c917280ef010c8c984a122e9010e247849522f1005e00b886710be0a5c0218077113622c44d4924c80ef01dc00b886710be076c2f08214852717f42b241db8b6616b49d3949b05260ba40ed42978b66138426c82d70f3a0a4c26087708087005c42f886700ee0aa499e8042844f0a444a44043802e219c2f085b10b66010ca2493a70429010e00b85e105520a8c42f886710c644cc113829305d2010c4058763234e1a5c32d869f051612d465690d51ae6442c88d90f9228e19c45f840438b5a16cc03b801710be0a4c17482e703b6178415488632266138426c8043234e198409187990ed6226c10a41db81ee076a021c371291a076c4588214802f16bc26994290086495c2ac84d3008650a42ef8077052e01c400985ad24da136411385b30b6211fc1548241055a40f400b9317170a12147f082e3050e495c100932305621fe4259948b0d3a2e5486a8d73221643e482a90170ce205445ec429789a6089ca1485df008616cc2d882ad207a4bf4a34424181b60902021c47f285244cc113807709c2177421f88c711824bf43cb879910121d846a98043234e1984153812280871544153829700861cd408f4d538bbe0fcc3fe82928bbb089c2d985b1207a3f8403b91ed04021364993924c88ff50a41138fe100ee16bc2d684d906be045c1c9839723e6231c46092fd0f2e1e643b084bb08fe354c3df925b2916177415684d32852177c03b822707264bf42d885b3207a51a698b801700e145de252849922ed354e2d78559274a354a2eec5ad0bba0264a2cc09b224d50a62f7818d2851354e2d984e109b2354c26087748e6b137407ac0f901ea009a396c72d097e1cd2a14d3a5044e01dc2d885b30bde3f8481e820723db231c97e879723d9509ea138d8f012a36b2a13c08701423742899c3250f860a4c17482d719f6373c0468e109c770ab42804cfb814e023c6e44b8b895a128471d469d8f321c22113c0770b6616b427084dd09b2201c1cd8b8b044e44cc0c48115104a1e64a1485ef01b2033c013869d28b2016434d876f19f6509aa2cc4e105d221b46a9832506e51a7627084d90d3a0b8c3b754298f32138426c88ad112a26a43b8942785ce076c10a53a5831e219c2f752e5831e10fc43383f2a45b09c466451ef8d020aac3435133971601dc1cd8825100e44cc0c6811f06ca03dc8d3869719f60852899c39b104a1e6440384e109b244cc36e876f05ae0ba4926513389c244cc8d38365023d44ce34b8660971716c42d984e109a6137426c885f0fde17bc0c78189031a2e2c926807710360e6c27084d905ae1e7414f938b0ede41f612f828ca07b1304a2488c09fc3111c3ce88c680ef3f842d985b100ee063c26984d909ba13840c4818d17160a7c9264fe189a6136426e84e10b6616c403b818f031206345c585e10b5a493422382d70f3a085c9c5876f118e4b9412f86eb05193b7e960806e9a833c3c04a8e8499f311a491682388cef19dc8d34227864e089c8d342938526354a5c6d4352892085a5c5c2e900fa50a4009801d00a6014498b8325098208c481e877506b21e5c3cc928f058e1a94147824f0f7e0d0203bc5b10b66136403b82e9052651a4a40947f10c6525c9d38d411aa52e263c3878b2301177625c8f4f1e823c9c2b08f350c6212ac69b429389c2) (ReplayFast.packedGroup 6 0x29c154954b0a42139422a80a5210a41fc2819233129e488495c868d05d201f403f8013003a073c81d806b2b3223242d3908b09662deaaccc70b0eea4c5ca03c2ad09812dee84280490a06422401884e509f6491c0388ffd023605140c0945d0a8a04345bb903b129e25542f280ad244223bca038b7aab2f47ac2a3815f28ef51dc4aa5595814e029484844818902121434d84baab0701acac153ef8b5a4fbaac9c69b090911962658951131a119439285d29363195c4d88692ab23029c0528ec0aa7701aca9d558f91a2277aac6c5211012202c174871b0ee9562e85b90812b131c34ac3c77d2ae15616919895725e24f5c9d48f3891f7008405588faa78f02b40a393c6ab07169ca3e5559aab214b2ac0c973207155fe2a980e6aafb255c978872caaf719c49f45579881e0f942245577878a52daabac6712ac555ce3388b48aae300ec338893aaadf0c8c193824ea233140c2829118aadb19a45a4556b847e0e2c1f5833ca5374a6ca145567a4424ee22ced5692ace1672ab4c0390a8a1672ab3d0190a82491c89f413781ee0dca07ec07d09ae136c28f8027053a01e407e8136aacb21dc99755638e1a24eaab0c7850ef645228f4d03925c232ba31dc7830f1647a231ac6350c75426e28d909aa75b05340188109015a4eb29b0c51f039e4d8247dc8fb0265556e2d3955aa83b1c343be941c927f24fc4e1555f891e466aaaec03f27b9556e0a685d4a3ef08948fb53eb88aa4faaaacd47d12e54d1e13d9346aaa71284aab80a32aa5555e2529120aaab4bc43995553894a42b290ac4a52375002690a80090469554625291b4aa9f3b240518eeaaa7301aca9c554d8ce21cbaaa5c2e9275d04de20a813703ad552625084a7091e4662aa3cf35091a3c7a84cc5b32131410e806854521c53fce0b08167200523de47b8ff302b605a48214ff391ee3fcc7fd552f834654bc0cf41d1809e0742aa2c0971bf5550e404880d038a189a9b3c051269d4b060299211037e4d3a84dc80b101a014c2425005837204fa7ffd00502da05a47ff5005a136059c80252198a6e154a8f1c06f2582119a733d1eb26ce48626f1c5070a0a478a6efcde30a8e15046ef4de39bc615147335541a3d64b04977553f89f21d0c27085eaaa7b1434a2f553b8a0a54e62d488c8aa6f129425391b6a477012491d51a58a0e140c8d241a98b4e1684836412f8b5206a4097553586520c940a05349834a04ca470c8770c150f2e03788e1079521d60bb81b9269221d2a99c96b0c0d16ee2dd93b4837706ec9c6936caa63147c0e2807eaa5f02bc0a1552d8ff60cfaa95c7bd0f921a1a8b0d2f722c154a6406810306e550264059408aa13061c981820eaa031fcc3434caf8a8a32baa7fc0f7269d15ae07b811c81ff03fc2b553e980764fa29e3c039278d4cae035932aa9e30c04a7844758a1611d2098c14f026151f6274947ca80713e4a0152a3870e4a8aa1cc37b287150ce3eb94329c5700ec71549e58a3a279287ac4ed21e952de1be9508a8e31934a5b533d8a1e51c20edc031267901de0ed8076808712640215177895e45da00bc64f002d51161c49444a8771f6ca1d4fb9805e3ee29ebc4ef27ad4e262079388a9cf15dca8054e58d5a53faa2bc37d29cd51361fe94d48be7143c2f95079880641e29c7c6b3271d50a63ee94288acb13c42b253a58c9e4e929f2c4ef27c9512e1be944ca70f03eca2b53838806512a176c52105d94bbe27a93869fbf06f49c149dd8d66277249dc4ef127611a21f0c3e11fbd4b661f194e48e3b22ac96c46618e3a1982120c38d04810fbe3fb83eea58703ec9614e5f901a4bba410c7ed1041375e72f8dd6a477123491d552781ee0762a92c5b302ee17c2a40c40d05dd18262d086088ad703ec2b59480aa47150424592c6aa43192c2f64e5f811e397a98cc17d2631547e281849525715476970852caa37157c30f49b78d1e26daa8cc5430ba9545e2449232aa2b04f426c807a8eb714443ad50f58a8243d2a89c0cd004d544646889f1109d543e271934388be4d0a9bac17926e9502e38d879b247d43fe22b85a10a162322785c5010136029c78582a321fd4e9e2db940a827304e49d353e9a7d211a24c3c10d130d4f3e2d093ceaa1b126c91d550b860e08c29c4c20117b11dce201883507464e2443e476d8ee6136c3b65509a9ce4a6c9ed52fd8c5a51f44c592fcaa0f02bc09d538d88ba015c9c653b98a164ee2a82c0fb023953a641594e9287d540e417884e9d771f7c41787271099131e2638ebaaa0317f44e953cd8ffa036c9e654ff84ae1d3c40254fd8fb21b24a7dc38510251a5e1c38696a9f30e143678818a9ef1d1443e54c588065312a7ac0f10225534e3ee94d2a9e73fd40ab8e9ea9e30dfc36794118fba5042a77c7d70d9e204aa76c7e3066553ae1c187d7077620bc21494e992962132a73c7dd066153961c494e38fee0cfa913c8ad072a489aa70c0d30239537e0698198a9bb24cc96954db8b32405e3ee9016a9b31d4441a9454a9af20bc96954d5905621fa342c6850bc1534e9529016a9a3250ca67d2cd10f953361c08a07252a10b2a65c815109e25bc4f054318fae50c2109c64b0425532643385f0a0f320d443f41ab835641e2a63c38b0ff609141a154c5906a180c43f529f8fe24a7aa61c40f089948ae1bf922b04ed4cd61c78340a53f)) (q (ReplayFast.packedGroup 6 0x4a4009803f007a5454a0290d30a0a1d744bb905916f641124bbc9770e1a436480d82ad2466151405690fd12aa0cbc0a8915692ef141427284552b4a54e43bd95808ebb11548279137219e182e03585a90e1a50aa094c59d014e315401884e508aa52ec98881291bc64ff4acb877b055a568a094d311297616740538c5509ca115428f81c522ea50140e895310966006c02882c90eba04a40ed85410c6e2554924923512ee182c92b818509a6550c62c852d0a0e140c88f4c598ef64534710864d25fe0852094c45509ca0b243ae84b30062450470d90511c3246943bd870d0252495c0c284d3127619c4868936d082651c43d58c588ebb413c89b912f222a01ac2d3877b0a0e1c34ac1896712e625744e2852d28be1d74314916698ab565427284552976562c62a85051c2a18c470b85a10002076c2a0894f12aa48d42e988490e4654e415690489c2f4c44a5d934505da148470d90511c3216a48b08e1720a640540c293032b3e069423a954b222d414e08695689c2f14842af856126c6445a70ad31129764d1417684e5225e385470b904f0c5a5684809818526060ba49d482ad003600740719317123608c262ad3112976139489d913120a6076c2a086370b4e255491a85d310920ab487b460b89ca1554698864d203a567482d412980d600c422a8555202a1514086945d015a31544a78955119223bc09480c28b3b00c42728455014e44d4a308013007a5454a02901920ae450ca2e810d00d6141431885a9129e49242ce88c912d625dc2af85612072447428d9211090206948a587490c15518689a84e529764c4482b913f0c6e169caba854112aa48d4a3085d4ab4b115482c90d92a72253c91950d3a1a62dec8a255638ef6558aad1c5a10c5a1414272845520b243f4035884902b2175c4c5898f246a2324924897908d21c849e355a1a3d62644ace5515802600540dc81732a29567e03d801b01c20e24107559d8b4e151c0a985d4ab2f139422a93c7000225cc8279583226d4ff68989053228a18dcac1877b27f9378e897913b1bc641448a0863100d616a43bd9558a7fb141c9fe5461855a056487d52e1a5c25182acac0132751562e1749530a27b44f488b868f2281554e40688090c41546e9a282ed0a420c8c1c491609ebb212439644658942052c05384650a06141477491751de111960538eed1dea13940a5845508ca3bc4318951b1dde150400081db0b421dec4a789551dee48d42e98723109254e47728eaf03720eac7ae551b814e052c77a8eed08ca3bc427284552a363bdc3bd870d207225d44b989512a725174757890b1d3d546e0538eed02963bd42328ef10c62366c6ce85211df20bb49a2864f22c20d74a8d954b1dd1546e2378561096615cc69b446589ca0714a8d8eef0c6e076c4a79249244225dca0291750a5a011477487850ef611dc7798ef908ca3bdaa8dc1c50a3e4bec32585ad0abe188c43b951b1dee554ca2f91751dd1554e3bd896313964cbc1649530aa373be40e2894ca85752fc91949e5909205642eb44658d1a2792000c5410c6e139422a903912ea25442329461000251ea9e3c50528554eb644d9276a6eb06e4a39534992ee40e2996c29507e54c9e9e683410fee17ba791c45d0a364ebc90881c325ee47741338e5f0909269612d828891c31034225414baaa62384996814b2252421c27789a5219a48cc338895712aa4bc491a8f23224638ec9938849224a1ccc396870d0eee44ac4d4888722593c8e89490cd24662554477867109de0ab4280958b00620424197815d269208da4d2c14b2252421c4d2912526ea448c2d082bf0a0205947915375807e4f1a4d2c14b210e44a4aca9123134a40449ba904d0b4e0534791cf232241269628f84ef275a47ac0af904d129e26940e785b7244205fc908850122262124acb84bd0c52546ca2f5595807e052c89493c789de421c89093c72b17491c80853c7a78e4f7482653e989de11a49258732829700c40a580a3216a13bc9f4958b21021484919867104de255c4ac957b121a2364003821b0472019438d82e9053a0cac082807d00fe006c009804f1a760ab40eb8501026a0cbcaaec0e120054fa685a84ef216242b49f490af0b42076c2a0862b12aa48d42e988492b294fa685690b52aba4fa2accc0492771557601f84ef006204342a2945d12aa23bcacc93dd207d4fa69239002a6c7014c2405349801603020a5c51f26c613bc051955d26ea40fc0a5958b210248cc338826f129e4fa490d800b0436491c1749317215e01fc1ce85a72691052e05193632aba4dd481f90ad09de567485781db0a82169c4aa9235057e14040a5946cab3b028c9b192472abb42b4277803120060434a2e854512aa256447788d92aba4204338826f27d2566e0038064aabb42b4801810d0236566481f81cf2aba15545bb92110965566605680c302a2565615f8500ab231c3428688c892cf1c342868966aaeb13b40ed53ada3d649cc9d6554f8ac215b4583532d91c2553a845c521008a4cb2470d5532b22029caca88e100620aa4052909320fe2dee3bd957491c356540538b7b2a9614842729119014a421484682a920fe48cc4a79249244225ac4bb82e925721a34acc908b0b4218b4296807f0eee0694470876cab3341fc91982e9129e1484272845500fa004c00e93dd2b3254e481d4b7bab2a) (q (ReplayFast.packedGroup 6 0x236403781450432041416b938b04da566cabd48dd8106026c7ec870d1ba2373c32787a5088e00dc278829f1f2a19c491993e912b2211447288c300de051410a8219083a03dc9af8875a3e20b4c18d47358a321a6ca054439806e13c446e895100de4a849ec4339820a0192099c26523b9045e01b84f112b22394037894f00ce115438695910b8a4fa2072c0370bd617c429f814523c502ce70a80b3022e44a2059c0b31c2a039404d912081cb039408bc09b0165039670a80b309e200dc03384551c22384c25280e5219a48cc04b894f12b2421c91088e5026601bc43a814520220ce402780532226566489281c5274e54c482681572246192c172811704210ce69d49405225644943868c5481cb129470a80b309e200dc072901128ba025c4a78959210e488447288750267146c28f91132b324492072ce151c26384405984f1006e025c84380e50036013c02880532226393489281c5274e54c48268133224655d40ab8ede82670624325936d081a0852072c041094a384c70884f1006e50148928e4d222648440d281c3037e06e4791904d06b60ce408b85a90e6a253c4ac921b11ca01bc0a2815702aa4db407291230a0202ac21c813304320e742f183f28e6b384c70884f1006e48f423492c7224e198c29f93470e69393625284f1006e56644ae88dd12a201bcaba9123121641340aa8e3b854e140270ac0990165316685a8671210131569e78e172246242c826487580de4bbc0a7912310ea41324bbd02b1c2e3fe247fc1890bdd23ee285953891a7025c859460b8c16474a3b4c77d0f0e474a111c4610446009a3adc32301cd182e246919c8bab099c35344818fe61a220edc9fb10f9052e43f94a10c8104a61c48372816711540a581290166121c0ed85710baa354c03b921509de014c28d917509064ebc386868d0592554430584810efa555a305c4a520d117560598487025201dc02992432a6d120603585a90eb5076e0598129094a3cba059c129029602cc24085d50ae241c4834904d20e613bc386877d2ae2411c01f9311057e41ac0ed85008bab120405981290296159479b8eeb1e5e3ad479c870d0efa55c476b82a70a02175479881db91c626f492481da8bab06e49ba890b02ee16cc00d8ea3200a406c4ab92f10e62211414a8f3b0102193c26785f0890302cc094814b090215c483890690552411c919894f24420ba4a9893af20da56648334571aa2a52ea240c0b30252052c7978eb50372120427f8f312aea253c91082e924a6482478f801f008a4ee49148f32890306e42b89374816704a40a5806b090202cc0098029007e00f4a0285d509de1da430588d311f63154056854520362554477810d0186054471d48fb899616a487395872399234e03589770b5246d23b4d595016517560a584810166004ca02803d007e00a40949129237243ac81691cb04de04342ea81a52422466c02488d3277117562d480ad021a15141568501065e054447f80ca8167052c240806b0252115498885d509de23ec9088769273a31642d38e15055a14040598159109250748dd90ed0a8243a49194de382b251b23aec5410eb923ee2ea84ef02961204988806b025206940e2876911f6182c62c85a7055a14040ac884912ee150493685d892ef13bc87191b512ee46ea47dc769029607140e181a50baa13bc2409311025223ec6f185a70a820ab42808159109243a427781da9bc746fc8729233129e488417493a9275e01149dc919491f74d1427793111c9a438c72591b32466169c733894f12aa409c90d9235030a4c0c15682e90a0223ec0ac88492672038a3b4c2a909011d7687495748bab052c2409311025244a48dc91c309da15042d3875d24221da48cd82a921d600ec233894f12aa2564910923511b20ba48eb82ad0a02056487a85d523965014022826f2a7a160c032475da622470c8dc854109da07148e5875d21d600ec2338955246a43d40ac8e3a8ebb4c448e191b9057e14040ac9575132243d2240c1290296159479b8eeb1e5e1d7400995851dae01042408ea328ba253c910940524223cccacc8f1e8903071479985a9037e06940098f2f08aa0104751945d015a399c4a78f3124364884096959902a23c7c280851b1bc6120479c870d1c2f1444a9c4de38ade14dc9d28f3a8ebb04a47978eeb1e6e1594035814b08aa385c79c877d205e484478f90491e661d7479895750b4e378a824cf2f00d611542d4856112ce2574a9e475da4223c7c28f864b2a620b243ae502f82523cdc7758e171e721c343be95711dae3cbc6d68da90aca01ac0a58455038607140df8f330b521444a9c8969129e257c80d8ea3006248f42348f350cc64d1cacc8f1f00a64cdc19c8f22a03700e49d54e1b821a054c0614e1782523cbc79b814b1c2e3b5c919894f24420ba484593af1e3e54c49dc8f329c2f14848ac8129024a4d1429093a904420ba402982a7262e13041d9830713da3cea70ac4ef08aa433489591132466378eac8894e98b343948e295892245182e2778455224a433489585110c153156277902b201a40bc4bbc51127d51da6908919b09da54c403f91cb099e148492b91d7205a568473391eb0bfa4174a9e475d8a1a4bec2d6855f0c4654f443b896313964cba2cec77d0e1a47ac92588e288cb1d943b48702825312840a5846509ca00c42ce80a718aa) (ReplayFast.packedGroup 6 0x89414e45dd810617723adc08500da499a2eec1170bb90b7604f82dc85b70dcc16d831b0a6710443b842dd81123df216dc2db05b910e6194875a886f202c403870687671c6c91f42dd85ba0dca1d7d4ff00f5060e0c194b082530c8c094422785ae4c5a08bc09b000e00dc27881170cd248f44ab8959121a239446c809701063e0c914806f216e4d3400d8013008a089c14f9080844f0514139823900ca0cac05c81052ab9045e04d8117000e234a10ec2d72661045e04b81168437488446d41178136089c003871f006e13c46fc8dfd1bfe37ec1d7826d050209f4142908118b248ccabd895704360874486823913920b548558117216e14843cd83b2822f00dc278895911ca01bc4a7922100ce115438681172b2254f49f4882d0a661f8c1e49510875f0a7c113809b000e37ec6ff803709e24204919895911ca01bc0a283af216e0b7c290879b269a4d1418d807f0036004c027840f06e610dc1c983890a0203847f943af806e13c4113809b000e0ebc855908124662564472806f028a253c910871f18b237ec6ff806d00ce115408b959128fe42e492190af0b3e1a3416a831b0542110c2808ff312a64c644c0937900a209aa1d9c07f13020ce21d7c9c9044f001c072c06d01064992003c00724124ebc03b800701ca4d3400e92f30372089c3ce833985be4c5c4d482a1107e0eca113c29f000e039419c82df275e12d49a6801300364d14979874500e60774178871f006e13c409190f108d2338c4ac88e500de089c6a383af063634a4146839707160e641fc837516fa33c46a4842d0fba02e41e192da875f051421d916708721e1488b422785e20c5c18c8ca9044e34a219cc00701ca1e6c9a6801d05be4ebc9a292f30e3e0ebc9c58281050a412419c43af800e0394290879b05be54c4176915b0e3222443b6880b12ee4eca072c0e5000e0ebc90493af2a62026c8e991cd247a253c9109158844f0fe4129837f05a2089c21643af81ca482446e8281075e1f1a46ec00724121c7c9d780e50f8e237422387a5063609f4142833900f2013c00e801b00fe136c26c82a1053a2f241d693b126ea47c46f295411ce12f2601b84f1013643b428090732466055476f433989660ce246ec09b1cc11f1e04d91da8873111c2208e731cea4bda072c0e52412001c9d7829f096a00dc914870d0e3e13c409190d319c611a4ab1893b129e46643a7922128fd039614f80e4875f111c3d2831a81cb48249218007275e54c44ce90ef088e0c6c142827d04da0a841d788dd01ca026c21c90e520b2438a21cc70d006e13c422a8671246624ec4a7904f0e9e4884a3f91948673070c0df92f7241a1eec3e388070d121c02072c4d9099e1c3401b84f10c9e10e479180e511aa21149f48671234a4bdc19c48ddaa621c3401b84f108aa01f403f801b002606e45e4820303fe4ef404d850111ba410a5e4c70d006e3c8c97b87cd284a230c42293e90ce246921d7d209000e490c9d7953121de111c150831b050a09f438f8cd9099e136426d8cdf075e12cc673877b0a022f2403c8c45003a013c14e857322d23384674860521ce465c8df8671022e48ca5e4c1b903fe2f24672c16d02aa41aa1d7c44705420c6c142827d2a623c8c6728079003a013c14e832522d247c41d7931499bf09b4a9880370c9e10e467288d5067301e410b804506713366a9893af00fa01fc00d801319ca080c0ff84b3277a2f246738cdf067a1dec66c83c30a0133960e18f2324164bdc37f86eb0f9a339c67288930e9633a2877c03721de19c49199563129e473c8cf92212b3246f2921c70d006e1ddc3d2893b0ce243ba914c70d0cd21de449d49778136399246ec94f12b223744bb50ef813643ba90ac3fd2455482616a80069fc30e147f051a58136382a8cec67127d1456e16f953105da125c8ad8770a2cf10ec22082012779456e9d987cd112145668ce95992375455e16a9530a1e319c433490f0a29b123c8ad51438a2623228a0c0831f9944de4aa88ef01951a6634c86609f2f12747cb5135a74247aa898c593102d445e2808167206143f6404876ca1a719c433490d4a0874f649199042a11719c4abe923283771f2c2ac40078106001a058c68d0a3a502a003c00701363f6a057c16700dd01062d980b1031201042d99395015e06ea791c807101223121d5c1bd02ea0eac9ad48dd82ce4f522efd0d30431001e04184f1006e237404d829f0e3e177c845846912b2239479188dd0136422c01b84f10e3e0a7c2ef846912b2236447284471faa00dc2788f951fa209cc327806f2af6051400383390431434e07b8214a19f1c343bc937ea117129c7ea50678a82151c81350598e1a00dc278806708aa55042a0900d27b2253c46493cf0b4e439c9d39046a09f019c4ab894f12b24bc446488e50e66171403740578f4a146434d8057291239348f85049864a4c5a817c70d0ef61cc280dc70d0ef61cba02bc7a500ad16ee2dd8142a00b00dc278952302da3b7a70ac16d27f5237604188dc98ab38543f9870891bb23742508c5491bb020c14f88dd006e13c4036809b197e3f44919895911ca3c8e037816d1ccf0a8428040578a321a6c92187072912015c40f83731c9b0b74444876c9c2b1c24383865b0d112376041809b11ba31562528fce91bb026c041864f088e00dc27888dd053e3e54919895911ca))))) (q (q (q (ReplayFast.packedGroup 6 0x1f74904512daa9245dc8c351118ea21b3ca759394a12b1d4480ec87d0f22274450147b38e9e1e444e7891f13c61a4c3d988129f671b2c11790d49df30d9c1ac82868ebb13b43ae4cafa25a44e477c80a5011e42547d98caf203a13f40599110a273026c8964caf995e444282dcfbf277651aa4cac0ad0b4e00b44ca501ba6e6406a657d12d29fe00e4a87909522721514086912d016632bc4aa88ef2a2215c4162905b1e1602b40a880c2a4eb02b401c814f24ea4b1aa88c09b1df1543e052912caa1b0f14a0854ff811e3ecaa77c91f139d53aea498790a9770eec213894b1d7552c6417884d291f523c969518b8716538a429c25b2315214642887b110a524263609288836303cc2c081b1121220528b5c41b22d510be1f6842b847e42ea1a3c42f068e10aaa56c59528614b6e1bb92db287d4ad63ee92b527b54d8695293daa5f317d497c9360a04309bc13a90d482b7058c0ad90208e2713e438951ad877e46b29bcc38126f1379627a8de4a3d312748f448fb88ae23eaa50c4ed2b39406e274901a8ed31e243b4502f89d240ba31dc7890c7552263c49560a3ef0b8c8fb53c789ce4f1aa3fc1fd2af118d60ee8634a8db3654aa24dd5a1363752a30c3f729d543ee32590faa6c71fa49b14e3f880638fa8b3c4eb22cd32be24e8caea857004c9ee53d5870a53ba97ec10327a937ee6ca8dfa9cb736e472d49c78a22271a8aac4e725f923ae01688ea9dff138477f4fbf89325662784c5011e1245524cac5431f7e265470d4fbf89ce18dca8c4f099e120a8c7df50fb8b5a51427dfd0fb0a0202cc04a8fbea72f1a342af901f910e407c28e9396a83f14849a282ed22c1410e24c9042a827115cac853078a3a4c1a09cc521027143de9a6934528253c169fe90f70a02026c782541989422dea9fec0a70a014fee27993e78e1a4f9c90f4f0585463c129f5c7cf0f7e155a09cd3a90e360ba400e801f09c601fc09c9316a7a314fca0f51a78ec6469a39cc73927a14f56309915ea78b05b401a41af8b4e18ac0d7851299bf048c1258cdf1a654eae20c82eea3171064a945035a3be462c2a39034a0274414897854720254e861b287d10add092e1258ee18cd219b477049a5862226923b3c07b00fe004c13293032b3e458232ec76704ce1972389c8630e254e760c8925491c71c34279877d11c54e160de9472a6ef1fbc41250f98c9a4dda7f7c4f921f1197e131865f0d492e0e9c287328a27144c2b08b830d39166e077859b27923fba9cac6cf27b54e2e1318026a6f3078ca1e536386f602f419a4de982ae37a28f4c4e523d103e607b80f900f53ac67818ea102a63ac29b0d1df0c5a46f29a4d1211dda02247d352c5a5f247824a6c5ad203e4b144a652c180fa106403d4e3f906a0e8a6eac51b258136e604d8db88907014c28d84829b7337549a48db89bab023c1588e3f1baa0a8c059535f807a491c0c29336a6930a9499c5347864a0ca40dc817102754ce60538d9a9c7f38fc05382a51c194cde3e187d106460ca42a980e8a66315642f54dc99c424a846e444fd89fa495a193c32706521174a56532f82ee46aa993c325065206e40ba813aa5430c9c19293b6a50b224c45e526d864a0c8c1828ad1076e2ba2933c7410d1137ce1e18c769b2b029c6f982a3014a026c6ca524389121772113c327064a089a91fc4a1092a38ba0c0c181235548ee2db9360a4130edc96d89aa9be702946f951ad8fc6540a0cdc125033546ae2d99534a34b038c1c680e8a2cf13d4278917a895b128425684ab230d456e25081168bb705942ed5159894a045a32ec65d0d4544de3fd87d2a22f029448089c9012e3c7a6c8d41906612dce2778d9092030a8c48049638c6e14b2480c96312022dcc04d90f1854a3b3a4b1c901092a2dcc04d8ec516f60a7c75f46778cf619da3acc75912c543be1c9812096e70a8c0528901853e2dca434c4f110d104be2d48901025d41ceab3894ea0b3139ca3d8975278d119e89b8466a09f0e34993490993c62422824c8632a7d257e24a895f2b313fce024950c9dbf02947624b7396e60a9485a8e73812e3cda5b9ce7316e6123c08b82a31dad2dce7398ff308de01dc25981171dbe0a8c23780772466256446c894f2442045c01d850d009224fc087959925723cd40328f3304da0744346923312ae4bc408b8671007613bc386893b278a1ddc79d8707103e0b540908b729ce739cc84f504388ae16849f195989ff70c6c028924e9ce7025c7394ff3891e045c7f9493fa47a417491d46d58d1e1de424d82730cd61b54a3f472d927e1cb27fbc38504ed176e42485da9fe70a8c7644edf85463cba73ac7f7068939ce1518f0e921f243c3974dfd85463d126fcc51f20a937960b492ef246e51aa6c9c155006b00d40374d9189ee13a4787474788e61d1c81c495f92be4d22678c0fb0ae5127e244849f2359339e67391d1091a466a673c489093e46aa0e8c51f03a12dee01d8b7a99c3364c6c88372936f19b44db4cdfaa8e122424f8f2690d313942768f3090b7053c82f473790b621a439b950e99b3111c327821898b33fdc0aa816d1ff51d664e58758988b1f14942427f82860682020c189008109e613f827906e52f26044808520052df68ee826506e52dde086854516ed25de04480852165254e8569005215d23762d681892a41234e15285dc8f8f) (ReplayFast.packedGroup 6 0x1b4c6568bbd0d6a2efa656c6cf29211b4e5e08c2d0d72309a02cc31900b11b0e36186bb0da62ef2361cbb50d7a2fca29ec53d05b7210c3e9426b9012104409440598d860c5416d826b061609241c68b2b0476091c656805904d2333ca898ccb0681333e54a86cf1691332e13586a7871a0cec08f447b8b9642ba02cc80b04d61aac1c68129081e10c402c811d019a088ca89845d0d49016623d805925961a9a655c40d1016099c09442db99560b6a663cbf717821afc61349ad841a048216dc3150d8609ac355838d064608ec12483191696307c6568b2b101626b42e7951308f61a9435380590e2e148416d49ad8d8603f4690838d2556361c1e08f0b088e04723dfc20729c11b0e18a87be853326b43618d4f0d8235320d7c663053206ba655c0d3240524ae655892b1d320564752492b82a224aa655c16718b11efe18c87be8d8f1b1c65540b586821f0405a47bf8cc632b435584ba84d70e3419f87bb04d61efc09446c7998e1ac436586c7199d331e66386bb0d7e332a663ccc70da6360a604cc0919be36043668d8299bf1aec35b8d84981335246a286b51a8d1b0e36186c71b111efe1c686ab051a10441c6833f0f7e42eca9686ab18121a94351851906320872135c38d293e033406b90bb2a5a03f413595390b9e3022668cc270d662f022e7c2630b9d09ae01284df04d60c3c14e484188ba1aac25b8d5d161626b4586426b804a007c420826b06262caa420c26705a7137c012829c85331b243608a9a835f2a845ad86c5169503f61c6840b035e527ca96833f2176035c06987bb0f7a04a4a2482250cc20a64355884105a6334426b801f09a2137426f925d2712080418a80fd04d60764983933299a3089406680d72a2654e41348c0986322cae66691f91b0a53fc6c148418d56527c1c6833f0f76198406990bb2a5a1124100925d05161374a89826919a10a6620581af293e0e3419f87bb02521ef411286612892034c06680d705321124100933f24ba1374a898051249919861c6832308ba0154a89429988160e340d7833f0f761ef4a24949f217654b49e68129044a0b4c15280d3019a035c96c93c3041a080447f933f24ba558426e95132a7209a418c8703225a12e414c86611e2e3d042a08cde8cc3020c2ee8fc68b9f09a4a8940fd844a014407e45b781063f1a1e5c0931e690a668e08f4b2346490c8c641af835e4f0a0b1c1631b2e36c40b28da082c7058c71681611c05058e0b1816d1bed06be2058221041a0804103955701ae033419d83cb0b9e302414c81af173a16dc09482a91b6516de78293cd041a080498c82070b6e512441e82a91e7e3d2433086371e65198660c884905563d422e7c40b2aa63dcc9c68128835f0f2c9e6820d0402555c98c833b019a035c103838d081608846048299035e04a4622944924ba4cfc26e84d31b6236cc6d795130b9e48446c7829f011a36722e7c62b101601646d281390ac2142c6de8d771ade2cac6ad87530b9e410a0d7c3cb279a083410095572632033406b820704424e342db82a9053e0a54ab081af0b733bbc0468e8c835f16e40ac81af1e0916e6757808d1cf506be0ac8f011d063bf424c81ae8b6f0dbc19d832324ba137442085b92a261f4c12482690cc10f2e9e6820d0402555c98c80cd01ae081c110806d27ee374c737938d1ee60f2c0b681551376497426e85b72a253dce9d38f731c5251221e5d557279a083410093191ba60f2c04d91be9ee74e9ca5743cb89ea4fdc1ce841f065600ac1e54e6f88160e7420f832b0252554c737802b09ea05b41e54dd3a7ee4f3410682012aae4c6419d8207081608842fa8c0905322e740b681551ee604a46f7925d09b20a5403f80831ba53dce5ce815502da303c2dbc33b064609242db4c0faa26135c26e807b181d16de1b7805104d216dc4208c0fa4ba020c7b945b7a892497433093b48533102c19188092516130441f88a502524d0c14a82990b6e544a604d557040e0804205880d2a8e04a25cecb9d181e30243028c1a981f180c2fe8c0e973b2e7c5ce85fb17550b6602882d900f14c6698c88ff107a5122ab8c0a10a0145c677780951d193506ab88d41014245c2ab8cee7220602247d05569aace443c3bd9102aacf1e243be91828b6f006c134813d09b216dcab1c76f22d155860288078aabb13cc27b8f12aab31b943d449b18e9e26c2aabc38d023d5546424816b0a8e3012aa3c0d7019a4e342ba87cb0a724974a24551381ae544aa9cc25d2a714eee4998e3ea773122c87a93bb27713e7e27495589c3700b42a18e1a9dcb43cc2808f9f27ee3b94aa2c2b101653e7e0478f9eaa8713c42344f0791a63c1aaa0cec301263a0a8c5c23f231553d62c494f4aa7f0e5c37e8311051d54e612c8026aa531f643608812800b0cbc002541584b60bba9b2c4a7022d410632788630bdd3dc626a94148357484403d804f0ae5069e0d3904103563dc211cc5e707d221c2119c7dd27b64d944f0400584720014119533da67a41749194d2f88ba12da67accf5076e34baa90c61327a554661ca88249707263496e8b82a33b00ec8ce55158a16410aa88c7bd0f921a22a7fc6b919953336a7f951119921abc66655118d921af46c0550f8d8253aea758812a9ff1b3c35a86c1198d51ae3569208a6e71bac95d52098e9640728c3d01d22ef1d148fe51398706)) (q (ReplayFast.packedGroup 6 0x30045d28c15177a2efa369c2fd0da6308c61287511f6103ae5c98bc7080203aa369c7270fbe0bf44d88be31856304c41783ff1b111b0e9ef870484d3087c1b7826904451ade355929f0d860e3402c802106ce11241038201041a112c9e68bbb1956558436992ab11621ada369c9ad0bde2f445d08bad17862e445db85c90b1a01d47ee46c38d560e3402c802106ce112c224820706de03f49e687fb2a5a08f41268341019a4a7c9c686b7114a22c4111826909721b0a35bc6ab253e1adc3698d2f0b9d2f865268026979f290c0134ba18d9230845e78ba117fe2ef62e4807517792f466018c3317a636145e085c9177b0bd47d44bbb9776334460f4bbb97a22eec3578bbc97a31af43648c1c91c3135ca5546d18ea25152094c1290132026c84341299d82029c764402180b200843688129081e238407e838d29c6493403f84db2609164630185908f7f16348b746e797c22e846118bff183e30443018e1d181116464088c0913be2fa496694d48a7b2f143018b9084d708fc373828880432f446568020824330dc6028db11832302461940218da204a402c838d024210d4657802101323d1a010c129071a048421a853d0da21efc9e685ef0042103c470826b00b23a345f6859118653a3629e86d10f7e4f342f780210252103c470826b00b20e34090843517da16342c88c18998f17d46788b9c97a30e34094836b06461fc4663882281d72f2c5c98bc717ae2f545e78bcd0fca20bc30185c929aa30244ff8bd312de212c3938bd1116e03aa737c1ad074d30262c68c089c5b1bcc94f4e1d8fb61f8461947bf840e537a368c6d1248e1efa6f7c385287537a636794fa8da31b441c682a929c536263a8852b20391b460108129081e0dac470826b00b203f49e6838d1b12113c10682070da203ac5f685911866163460c459181d637bc5e68c170b222fbc65782fd05ea30546f48bb89bdf16342e48ba7186a36143018feb2a6247925f6c0eb17fa2f2c6018595195e2fb417e82f518022edc6f4c23f0dfa0a22368c44f040e08340ee93cd071a37a45ee8b9b17fa2f2c6038603298a32bc50282fd05ea268c6008bb70c82191411f82890dfa149c3684de9889e081c1068def1bd22f546d8807523c254c47f14de99bd22f3403a8caf1fc640d417e951b28c61eac60a4def97522e7c6f4c5c923bd374e2808495229d36c660c8ba90c0630da6c4c38d064604a41b58cc7a5fe0482361c6c3198d36165d3807517a51efe154949e8a7b04a420780fd071a14f427087bf027d357e6af8d85012202548594d859faa02a47c44d818a023b940548d808a7b0e343df853c9abf423c7d68093224d302640889fb20f126b660b8c110d922ee229ec8e101fa04a42079507260a527a14cc299181100861c689ad00410cee19d85cb0b9a359a19dcd5f0ba235e2111c33b019a035c19195130446137426f94bd0a7936067728501012a3df242dcd810b71133e0a2949f26b602d411d802709ae137431140218252103c470805901fa216c0a2904f293e008401f8071099e134c03f813f098736146c38db10986362404a90289b633eec04a85009b13130c0a8809520d5361e772901502a241426c2cd831b0a0254772816b02b23fd26c2c4c31ec6054c7b64d838a0205ac0ac8ff880430514495813b027e0084270829c9b0336040438ee502ce40526c0cf6702ce3eea6b7cee5202a059c777485b8252051420788e100b203f41c6950710b6351c6b78d771dca41440aa8eee9aef02640538f309adf4964267807f1a9f353c6adc08d014e3f426a7cfa9011e448a6a3cd4724b2133c03f8d4d02b2353c826808f1ed5353e04680a71edd35369fe8ee49a8f35149fe816d02b2029c75a4d459dca05b40ac8eae97e716348ef4b2b899e134c31149bb93763c1242dc145279a4d7403f8221a48e4932094c8e104d6016407e93cd071a1124094820d0402081c3dd833f0682541c11082a9053a35147b8885a91c3016407e93cd071a1034224820d0402081c20681290f760d04a83833f100e2384655826b05560aa46a2885b0bde3dc49ae88b127be08fc381849716562fcc05982ee9a8b554c4068b9d1b66026470e44b7890a12da218c40d04ca04a205ac38d019a02d2112d2f92589016614f838d00b2555c19f87bb024212cc2188661044a04a2670cbdd17ce16345ef44b78e0612da4bbc91f0d250f2e62c8977079531667c489771d9924ae0a2904f02d1216e42d892b1bd238b2495c16d02aa37ba42dc36f06d636c467081591b4117b626884dd0bd905a64958d4518b205a442d4d4592563ac2667c2531fc12fe676889011d8d1a9e932808f01163b2216ec2dd2a81016618c93cd071a2fe43fb86a7293e034c02c89ad0bdd274e30289d297eb092c78b405997f21fec9e686a7293e034c3f887f70f76016407e8323195a4f0c21882010252541c16c8cdf199e2fd4690c4ad199645fa66fd1f10e11333e6678cdf011e3f9a66fccdf02b2023c7de4cdf811e3dd2667c501238205648374ccb895a54da5facbef0da22fd429591c0995b08349e14c25974201d45e746a78d4e2fe61c6829f067d2fce832915302aa3c5a5dac807101222f2368cbed17f217245f740598d564a7c02c46b78d6e2fd45da8a430d72173c5f946b78d6e294c5df85cf0d7e309235bc6d10d6e28dc2e78bbc8da7) (q (ReplayFast.packedGroup 6 0x20ac3018409029502d62e8838d00b200841b3844b0892081c100820d03ba094407e80b506422b8c131830305ea346466d93df114a32ac13282611a2a347c68b95130d9253f4204949f0682277c12387c1135e4b34267937d29aa11bc30285751a19098e7728263024a05546c38eef28c6441c891808f01663ea2190c0fd00b20e340108367089611240ee820d0402174405a858d1bde277c4f492791346539c32386410bea180c897838d00b200841b3844b0892080407e813b8a56025419088a50276343a190cd13027733c49088fdc816b312c2c68def13d2268c32386410a5617d462688a518a617ec6248cf1225e484404a8fdc802b04841c6805900420d9c2248207041a4f342f780eb040200542e887e1078220bc0d68ee513ee27c44fc89e31266241409d83410ff604fc05a87bf187e53f463240b5a93e016477280eb071a00841b384490402112c6208a75060631ac12388a5016a31c40d9c125270504fe20083a48277077405b809902dd0056190812101d60e3402c802106ce1124100820d03ba094400a8d7f198a2d0c63387ff0fb60e1420081272aae035c06685cf1af61af4a7d89df13ce26bc483892d122a03cc6ba813b067e08a49c68ff719e202342fa81b282771f043fd89b31af211bc9be401581d604842e5838d00b200841b3844b089208040ee801518de310c9ef858d0fb637bc63489e113d21b244bd89a307fe191c2fa852b18da229463985fb18c647cc29787c10a9202dc1a0401581d604840938014816b527c10f80b5004e0144261401581fa01641c6802106ce11241008207041a4f342f785cb04c60054a8380a720d5005607e8059071a00841b384490402081c10693cd0bde172ca4f801512560b0c83180b3098500562e5813b027e005400d84d909a601ec038885a84c74144a83813b027e35bc00a84d300e10486075838d00b200841b3844b0892081c100820d04a203f49e681211aca35ac6848c611976049c1c293df1ace1b24a7e89df13ce4b3448a94c51ada22946b4852b060609dc114949f2a0e4132090c38d00b200841b38449040e08349e685ef01d6080407e8121196a358c62e8cff0fae100409383c1105e4b4c49b893913c627e4a7e81ad27be0cea090c0eb071a016401083670892081c10080fd279a17340908c5f1a0e100409383c1105e4b4c82f89392a0e27e41a087d50359048607585cd071a016401083670896112410080fd279a1f5c09082630d921af429d83c104ea3b9229dd3cd071a2b7c6808d030ff6173c1a042638fae173410094fb13be2784966896f035a311c13188a51a1611e6301840929a9098e2e687d729f627844b781ad08f234120d6c3c12a05048661e8c8d0802049c1e0882f291e540a075c38d00b200841b3844b0892081c100820d01fa4f3435b80eb024206b45ee8b9b17fa300c5db87d729f6277c4f392cd13a2531460388a518020c0c29587930e4e4f7c5ff41ad871a016401083670892081c10693cd024221142f780eb0d6e112c10081dd04a20dbc07e8e1d04c622942c885c90a7a14ec2e487ff0b1a20444f489eb1346191c29581ad070a2efa0d6c5f50a562f945d293c90bfa06b46058e5f027641da2c8c251071a292c60b8c15177237a418189df13ce26bc48a8ff727be01841148c1117de527c2e78c130e064df423784b88a7b211470e81dd0b920ffc29dcc2d178211e6295830322450ffe2c6881104d326843204263908a38749e688bd04c62e5c5f58bdf19c22f9c204859084c7211470e81dd064220bc1318b9f182e306c5dc84010ffe0e14a7d89df12664b344968e6f10fd098e4178321108a38749e685ef071a17241318ba7186a2f044008603298a27fc5008a0512de247c4c189a31096539c3208643181a162c9ef8bf70dce09a459583ff136614bc3e0853913120d04311866524aa147c6a043ff88de11e49c78c2684d344ec678809524223f92131c5c9105e211470e93cd0bde0c8c3ff858d1022277c4f089e913d625bc4d1884b0c82191c38f85f5173a14f4293838504c62eac9e491f3035a1f043e7853b0b7641da131cb9d0bea4b344178321108a4f341c684030c06510c5cc874527be55648f986e7174614bc32b88d0824303ac35b838d00b200841b38449040e0804106844b01fa4f34131826917d230146178e1d114a0482134c89b116230046168be5174a305461887db0c063022131c0eb0d6e0e3402c802106ce11241038201041a112c1b780fd279a098c13494e32556226c10f80d7019a4e3466386612a2610c45e58bc7179a2f4c1ff8bd68cc328fc5228a5b14960ffc52a426984a24f3452c8bd5180a30cc5e18c1904ca098470e95130b1a0c0ca4f82291fc1098e1c683670892081c100820d08964f34164956104d2098c5d48c0518662f0c60c80750b1a0bd47d3426384c6081c100820d06ce0dbc955889b0b9e198451f8a4514b6292c52a8cc707ff1f6c6044269871a0d9c2248201059255843bb844b040e0834128826911361db41ff82fd1f62023c89543ff8ea21d3c615426998662f0c60c8c29070a0bd429587b281d71adc1c6805900420d9c2258449040e0804106825106de03f49e687f121764b7c45b88ad068208a410f85ef253e09a4111843100a21b0c71680eb0da62fa461b8bc3185e306441a83ff05ea3622369c76d0da6) (ReplayFast.packedGroup 6 0x22a4727863918fa330c5dc815f2569052e0a3841f0a7a0c9419188450b7214041f9814b1c9606040c8c191032e06d20c8cdfb0f860d5c3e883651c9e06d40c88ddd023a155c085854316e10ca604e8da883031f0c3e882e703164b9c0c38e4f1b5237742a18de5196a1934729414b828e107c1928323108a16e428083f30862173c3d48e5b0a7a1f341b086290b1623044498181029606440c381b59b5202746fd414b8bea107c1928323108a16e428083f31cb637740a581dd05ce062c0ba86451c9e36a46f5899f134e13cc2e08087120e4a5409889f306960fdc0da41818f9a0d84218853d0c52107c42288c1112606042dc8501083e0c94191884507e616446ee8629118205141948cb30c2e186c0a18deb015a1984173818b1c9e36a42e4803325de32e446f859911d919861ab83651bf604740fb81e916cd162e20f8325064621142dc850107e610c4730853d0df222743718e4b0302162c2c8c187032a37ec31c8e4e8b17392c20f8325064621142dc850107e61c346ee858b05ce062c7278da909e617042e4806725de2a3465b8cbd11b61d54464458b86ae0d946fd811d03ee2dbc2c58b708303107c1928323108a16e428083f30f861f44973814b83f237ea0a3c4310b9e1ea4355853d0f860d5c3e88365064a0c8c0a58501028e21140c086f9116e22d47258c9b07e6327c2c58597193a16445b641818d56051c28087c30fa20c94191818118f23224650882f06fa4f6c95a89df13c202dc4b791ad0b7a4eec65288a3193e484c2ab8c9c83030c8c21f88a5117637ec0c08c7d07ca07bc5d74181864a060466183e503de2f020c0c7e306fa4f6c95a89df13c24b344b781811932323c1f2882b176217344274181a35a057c1f28bb9178a18bc20194d4828f140419283230c86060421f88a5116237ec66b8c97190a334c41a840307ca0df49ed8bc3256a277c0a394dc8303190c2808325064631e46448ca31942219c1f8889706fa4f6c7278bb3194a4ad44ef8153106a100ca6e414b8862173c3d48e5b0a7a052c0c08643916e22a465141818a7a173c72d84310f52052c1da86ab1cc21f343e1836106ca0c94191821f24de31e46448a8719462a1465088af10e6225c3ee93db193e16f42f48ca513be27a49318c9d259a268c60494c50c8e17d42fb85ff18760774a0e81d709ee06046d4421f876a0d841ab83250646229445888bb0892335c64b8c8519a633141de93db1786277c0fe92cd298a310a0a5c3b50d560d841ab8325064621244238643114a22dc45d844903ba1984377821f077e0f2464c8c8f192a322c5d8859503fa052c61c421f98fa320c63d8595043e2042330c1dd064a0c8c3308c7f18ee31f464183c104422ebc2cc820716d119860ee83bf079232446478c9517620884103859916d5190e192832318f20efc64445cf856204822ddc32506464d542dcc32506460eec1e28c768a7b10c43d5871f0a79164697392d4899f1aec5a54431899e1e742188e11254233ea29ecdb91cc9133e267808d25423762267c4cf044e384229dc03f2add14be1568ee489a7023c04d8d8c899f133c6dc871f044e1eba267c7450f3610c4708808f1b9110c6053808d2542373a1ffc3ff0803366c04d8e1087ff04840509338824302646d440eb824203aa1d2c3a51d362f247af43a5874a39e40498ea2874b2f2404f8f648677210c9a14321829a055c6cb429388222242072c0e50d4d098647b82611d723a940a38eca8043147c010427b81664932090c1211bea02846ff42659aba44b2131c0a91e1d098613092991d3509860af814d1d3109760a98eae84b3023c7d44223a776277a110d289043f26843234155840201ea09dc06d012e04a2099c0990136448a090c09d013e384a07ec07b249903ce1c680db023903ae6cb8d9d015236b206bc36f26cd00561ef8014819b3bcc1398ed4816b3a9481480a12029016604f80a101123dea010c05100f500561c680fd00b200841b38449041a08041038015016a047c9e685ef04b6558412c825d071a02dc06b80cd2a0e03ac0798d47004e134492a85b9181e05546bb8ee481e754e4a5e8a45146a29645258a55148e38742e4858d01e60a4a075d0bb04f64a7a05ad18b002b0e3402c802106ce11241038201041a0dbc07e93cd01d60054a7192ab043e035c066812102764c4492b80b509a204ca09dd5071a8a098c2f6924d00a2009a090c36708920804103950706ce0dbc090826523ba135c268807b24aa4932090d5611a8e08846ad401581d60e3402c802106ce11241038201041a03f49e685ef002a1fc485d92df0682541c090813b2ac2351c6ad413b843e0dbc132822282430e3402c802106ce112410f8207041a4f342f7820106de03f41118431016b541c6a38262802b0e3402c802106ce1124103820d279a17bc075844b0402077407e8121002a02d468e8d2518a2325c2e5858d1bde098c4ef89e924f2268ca7386410c8e17d4301813a816b03ac1c6805900420d9c2258449040e080410681dd01fa174405a8d1b15d6313c64a826306060bd46918cdd114a09941308d272a26052ca4f83410aee091c3e08d11099e47ca05ac7e101d617441c6805900420d9c2258449040e080410681dd01fa02d46478c390b1a098c0a58c99114a324c29582fd0c8e31d44d18cab27be27a466688108297)))) (q (q (ReplayFast.packedGroup 6 0x2be4154949691cb1cdc7c58f7f0ce2233e1548f7890971cdc7c58afd0f123e0a3f0cf7f100a1f8239bc737054a3dea39bc45d1f02118439b8f8f119e3e34425879f15fa1e0c7c1473789ba134422f84d71b86370439b8f8711ca2bcc476c7f50aa523967bf85411f09233e6e18dc11f1e1e5c57e88cf1f121e2c7c148cf89be13443cb874309ba118422f84d70cf61f4c4f6888311230a54421485b90aa21749a1484b8d423e243478afa908f02647bd4839813239f2402cf7f08ba3e043f2c4891f051f8608b87bf854639f23d9cef923611eae3fb83408f4f02b42d3854723d6253c4aa921b11de48d498f476d90724c6a30cc61923d90bde12982f71fed1d5612b875710091d4e069949e8e93103c0ec474784a60bcc13b4731a6ea06e400d8078899b168428884cc8e5f139c31685a127fd1b9e0568e1a8dc70c3403e46d38da6140213cc27906351b4e04d8f01014e0a8c77246c382f2518a35bc5090a0e140c7e093af22b904fe417813e8d4f0e44332c25b050d18f6094813b014a3baa2f7c5ef0c7a40ea330c4ef109255d42a094768c87090c380463d814e40fa30bc0f5023917be2f782a31d5917be04d903e8b9f1e14a8e923c8b8301a48a14431879202fc21845bb86fa1f7449b8935124a278c4a2945729f609c421345b9870e16643eb94ca8b230e0c0efc1df2879162e20a80f70c2a080c8b4934503b115362c481eb286115263ed857b13a625fc40a453d83d602ec2c9943106a24a8a16ec2dd0a0114ee3f28333119e27e4494897d288e4ad4a4a87b70cd2153209bc419026d134e3f183c5066113160fb83fd022621fc96688f4897f1ec43db85488813181420489d329aa26145024485883e22fc785447f8fe24cd2228c4510d161fac461445b932e249a1eec3dd27d910c63f083331252233c4be89f90a921edc4274423909240ba210c561099612fc26284910c6210844cd86070e921d4c81c93f908e510862488561097e13144b089790e8d10060cb8e33028e026c1518da286cb111c87c431d8bc6154a0cbc19706390d2e24792b8844f1c3428a8970832f0d940cb822728da36a20cbc1471b2a001c1a5819706cb0a8c0a3434b828e0a8c0a38d95000e0d2ca0c8d9886970a7c0a3431d9cb60a940a34227828e38cc0038da8843f06e49794197844e36ea0c8d0732ae9051e7088db90e3e051c706414b840a01ea090c12102960a9472d41878a3e192c0e293208297064409081970f4a052c0c3831d06960d94151821e86cb24042478e65000e2dec1518d98869739147178e09247e2dea18ec1211392052a173c51b00a62fc43728484832304840cb82b5030e052c0c887a5043e001c6df421f843e38ca0cbc71f0242061c21887770f4e065c1518b8b0e1a087c08b937f1b69087e04d8da2832f065c7194191a22e37ea0a5c19102964a0a0cbc18702421e8c72b90cf1cb506460c381210eee134c15a8191011e37320c8cdb90e1a065c3388190832f00c46dc84a1127506460478dc4830f10c4730814b013636ea0a5c2a3024104c647d88da824304c4708814b024204c41b18357050e0ffc16180b31c6505d63478b0c826336e438f8131028f02cc67d4131814e3832090c121014e051a090c147026209bc7058e33029602cc1618120829702346e74147828e376c7088db90e3e365470680b326be49320a3c777086238446dc871f0f56051c1da8e210f9a1f0c3e880b7029605d470c88731c1a156caa84175816e36e438684e91b2a141c19191ab0c9e379c03580ad02a205d427d802d030e40bc4de9369032211fc51d93d1019106466dc853b1c1a198c25093e8830f00b427d91ab1bce054405680b71b721c342748323108a17bc2f8853f0b3e061c4dc88e90e5e0324331853b08fd061e0a8806b243651f497a83bf147505d68d58de702a236e42748d9b006618f4037884511be17bc924853f25ca38320a5c4311c22051c710814b032238620a5c0b7076a36e438f8d950f9a1f0c19185bd109221cc81789b9138623949778d9b02e6379cac18ad5055211fa0a3cee5055a1002098c4310eee0c94191853d028e38847088d951b72052c77282e7087e386409883f3108a22a481789c311ca0ab47088d951b364bbc0ba81571bce4c9c9264175864a0c8c5e08baf176244e45d941319dca36e43868d9503ba13a46c5831d028a062c0ba81871b36379c6ed85a725de27d4019813111b618f4ac187df105e116c22c8a87131206064a28346829710c40a38e111b721c7c3d486ab0a7a1f343e183b50296064470c8873109206020c8ce111b2a06341ff4147814e051a0c0c5bb0c86087c651414b864a0c8c0cb926f116e087c0a583bf07822eba0a5c325064631dc1e48bb0828f14f42188777064a0c8c73085cf1cb61ea438686ab028e107c0a5818103ba06440cb850105ce0fcc7278897115213cc39889b906960ddc1b28c99192a4d84a1f436586ee0fdc21489471286278c96693db153a2a7c66a93cf20f10d2e192832314fa29fc63b8c83190e4f3c1c1943f259e41e20cbc3250646065c1dc8df2832f0c941918baf076e2ec20c8ce5b0f9a1f0c0a281970a0216ec4398189031a06420cbc1450316061c0c841818302392a0c8cda91bba00cc31e4181828e37ec21085010846107c21885cf0f521aac29e8325064606441f98867115e) (q (ReplayFast.packedGroup 6 0xa5467e8a0514fb0edc4e58d5725661bec6ac82890452134a51dc3b507d60fb45fd813f1ab1281667989f5847e0a1a4e5d3db28ae1aac1148288936334ac17c8ce905fe32c41828d5503ba272c1cb89b113e70ddc1c18cf31aae08fc37d89a4939734ac17c8ce905fe32c40ee8b81070226c62fc89ad87ee10a41da83b7077633cc8c58d58933f0be41fc842c8d6f0ed435b492da4c234d23ffc6fb253d1ade0fe8d2b076e0f1467e94791ab11a167b1856f810e3a8223dc23f28d1101623d8cb0859f081c9a941b186560e1440782f1272a06c434286bd1aa210146a58d550d0a1aac39d880f059e1fcc94942cf9aaa0c3467483191a560fe46a5873b05e235641e28f0b1e12266c460879d128618a428089190d6e13a4296901b059d1016407832b05e206c46a58385272a355418c8d2b061a33a434286bd1aa2196c355873b063e1ffc1da82b30d061f043fc8d3528761a5c80b899b1a862e042bd89431a7a24b42b78613080a316a342c7dd102510962128947124a0ccc41c80b71a6a178c342440592321012496c0ed01ee267c496455787220c54224419b87760fdc38f82c528c252c40ee819a81b31624067c5570a6e34f202ac37d1632405ca1d85990b0234d45c08d3d2a0a4b0c40680fb0a6e0364067805506e64e2c28b499b87f2109a0d8c1b11a561ca6679822f1aae1b2439494b690470c346744729845e1b241c283b719fa0a5467487290e8d06c6679822f1aae1b241c281b119d2094c13b8729922e27aca7e4405880a01d416641b1861633cc1178d570d92208c02e8b8107261ca477281dd045e1b243ec838529fa279c4f0891512463fdca14834f016e01745c08207041a08049028bfb1a86316c69e81510bfa06c2489c38907be1122411cd570d920c2c2068cf3045e208c23d4817821e042494d881690474d4c394c3b5296d1c1620683e7133517e614a8cfc869307e46aa8305034a1c144d88913069232c41bf9201129227442fc847b80ba2e021a4c7050d5606946a58d550a560c141a49201129227443c987270e5235621a4cd551a961c14355852b060a1bac6a889a719d20e640fc89b1123e0694314841f06920ddc1c0937d19e62e0423787f1135a18845ca92c3104614e469a88c30c460fbc9ae8bfb042a11ea4d8c947068e48041da837506ee0dfc6798cb1125f1fc411f833e8ebf0ddc94f8cf28e0b18a420f8451034a352c31481f91aaa14ac20f8217217242cc46186c50fd62e1c65845f99a9618a46aa852b060a107c35587930e4e35643948cb10e0a27cc34682150bf24e1c31047298d5618a40fc8d550a560c1420f86eb085e354467989a719d20a541848cfd210e0edc4d882148c030e0c21692a52a5117e63148d550a56316c0f283fb083e2c5458b8cb106fe10b44a38949122627443c987910e4e1c843948d5913e6085485890870c0217e418d892f0592272c3af49f386fe0fbc1f88cf30a0208bc1db89d38e8e270e67e89b7852a33a24d6c6291aaa14ac62d81e5083e1c14380839904b626b42008215136e34f42fe8309224926de4038629083e03ec8f983730f82104c4118cfd11860fbc67983b713630fc44d049ada16217f49c38d3c934f1d3ca7294ef0f2126866aa8d430a5614024cfc40518b5266e1858448931316b42f84985a59202024c1c37b29d902ee05f80bb143525fe51b8a3d045e2932134c269102916e62e685b88cbf045400a454f8ed6099c3b8415f82be059475040278cbe1a9423080268383153c2a881c08b370e1c2cd497b8eae45224bcd31705421304a854971894a234a4b0c25b026d24ae32794c891ef1c4c3cf88f691f7224c46048f78cee500a472c271136d1d6634787591fe5233e24785dc829f026c0a781670132399c826484786ba0d640ec4839817e0cca402c57b1f251f8607b841d24191efe1ac835d03fe04d40eb42e38f7e3dec41c82ad11ee3e2c3f08f7b013239f44678f7b1efa201447b8f8b11ea3dfc012923312ae4bc49eb8f8d108e0b8c22448478816103498b42e385c623dc23082290d121fec3fc8f7f00763e2c331880509de23d400c80230726039c7af832f04de33e2171c8f71f1623d447d88e51ef20b8c49587e11ef611241c8826f15290b8e47b82e31ef6211c15c8e7c85c73dfc47b8f8b100a23947bc923312ae4bc447d88f509ba009400c80231b8637049eb8f8d07ca0f7c1e982ad262e29340a08ae51cfa0b8c2f78127029e29bc7af92d1026e0382472c2a711ca006401288f512c224ac224496187120e44127492b91ea249e26f8025120d23ee47b8f8b11ea3dfc26f8025003219c47bc88fb049e23941ef8389124d23ee7bf88f71f1619a47c486711ef223d426f802507220a0447d89278892241e2058905881a0a7247dc8f71f163dfc3388f790cd23e241408f7b057e20e247bc2b124c923d67c188f51ef61efe15288470f7d23d67bf873711ee201447a8f790076139417f80a11cfa23ec7be8cf9078a0ac47c58789211523ee05082ad1cf923de7bf88f51ef219c43368f8b1f1223dc3cf8f8e91ef23d47bc8f7f0ce23e2c33184df09a2370c6e0874310b63e3a47ac8e51ef60aa441c48e5856e0ad44238e7c9097563c40948479efe20142ee47e586fa4ad239bc7e51cfa1cdc7c587e1108d1f967bf845d1f021f9439b8f8b0fc23dec578884b11ca) (ReplayFast.packedGroup 6 0x33cc30780df1961044e0688d59076a044c34b90171a6a16243fa92191a79044e0f183f9070627a44f588cd252a50e42168d3505f6256c4578d5481a30ed41c183c7078a0eec5fd8cf319fa03445c080df19620e2c23d823f01ba0cfc69a87bd0d2e50d44f48c5b119a044a06fc3b50706037c6a587fb04924f7c1a2835d06b2037469a869713be27ac48c929502dd044e07781e30225037e1c194fd13be27ac48c929501be0d741ac816f936e0fe41798253085a07740f18c5b026a075403982cc81bf53f44f5929513ce245436483b507060a5467483f905e61d1c216822903c60cfc62d87bd2869034658c8209071a034c3a982470476185a02acd571a560e0c02a8cf301a2279c48a80df071a05bc1da93df1a9606046ac83c707762fec67e80d32ad61d4c65882290d921d1c4db4181871a0ed49ef8d4b07060fbc30794e317f632c411483b90d92274a0b7c05519e6037c1c68d5701a227844818d2b1a8606043fb83ef0c1e0fb45fd8cb1279a4f7c1a081f11a6a352c05b858d0b961b24110809b02dd06066ab805519e603444f0896f1a86356446087d71e160f541f58cfd17f61734a8140f587ee49fa06fc40500aa33cc11f805519e60e2c6a18d2b170207dc6ab859901a227ac94a838301b60ed419e833f29c61ff46ac88c11a6a17245f988ff217d036e214834707f20bc43328ce881a334ac6a18383163250ec69a80db1702166440a88190fb21aac6a580f51962531c1c5824501a2037ca9c828c81eb0e0c40a87d91a961f5c6ac88190d5653e435e8d551aa2196c124873881b734ac1c18d43287634d458c838d0482036c0c08cb129fa03d46a541819a560e0ca1d8d3501b6531c6a587d9102a1604067c0fb1a7901566ab8d2b1a860e0c0f48055287634d202acd571a8634ac0f490170b0234f41268b81019e1f741c1805504e232c407d80b701aa0ccc5fd892303e2060207dc39701f60d2408e42719aae4f6c35587dd06560e0c39493950d7a352c6aa8d510ff2196c8d38ce91336251c492833104521a1a02acd571a56350c1268b8103d2405c2c08d3d27b6033c3ee838304e2248c4a281f900a909c6198833304e202dc9038cb080ab34ac0678383085234ac1fb8cfd064a0fd41268b810bf20bfc02a8397196107a66958d431aae0e0c06789eb252a07e40f4424d819e0e0ca6d81f713d64a540f4c42907f20fdc4e140cf87060ed41e183c5076e2fec6ac8cfd052a51e46748c5b03d2033c4f59295133d08f62f49268819f536ca1d9017170234d42c080d50bd21fd406740f5847a093407a40d98b2634d43fe85e501b1044e05b80dd0226164c69a40f581ea047a217d2fd1a7910962838f9e882b04d420a83dc869317e469584251aaa11f46ab854d1a8614ac1a48d5911861a8c657882113420aec6a5872723b10d262128d551a5617e423e8d570a9a350c2958399100e10040ee842f19e60ddc4d6894913a20d244d083f1043208544b08ce908a21aac37587910e9e35421a4c42f19e60f0c5fd86b718b649ac1a4454d83ba15346ac86a3068e251c492869f253e33cc496860d8fc60ddca20860c8d470e641da83c5125e33ca34fc6f51a961c9c3ef86eb1aa2247c4a094e523ea33a4114869f068e0ed41e290bb19e51a7e4a2896f052a33f41dd8eba8a9b10bc38e88ab19e62e04657928710420dec18486eb1a9626b46748d51128e247ca72447d884a35542fc8d2b03ba0e0c23e854d0c1e26b467989470fba278ca9488131a961aac35a82430fe61d049c08d508a9b34ac6aa8383101e07746ac88bf0fae32bc1848ce907f2267c30089471a9624944f1824310261aac35a8d510cb6097c351928f0a321c3c34187f90ff634d467983c5136111f66958d550706203c6a188c50a5632bc1848ce907f2267c30089471a96278c121943b1a6a1fe42a68d590fae204c40a86ab0d6a16046a88d3d0cb6097c351928f08fa1c3c341454d8ff2090c307874119e6476480b93db29b61de42c086ab0d6a2e048ed8d3d0d06354434f92c2884b17e469581dd062e10946a1854d1aae0e0c65788c10c1e33cc4d68947124a278c53f90172876160469a8d3d0fea14dc18b828b045250a405b85588ebf160480b454d862e17e469581dd25661bec6ac875f0ffe33cc1e28347128e24944f984d2884b34ac2128377070633cc4eb8d56884b0c5c2fc8d2b03ba1094679838b047e183c6ac89d71aae153469a8a05170208241018bfb18b60f1c2c88ee512860f54499813f19f9281634b89eb252a26b64cf89ad1385153669587fd04820cfc5c083b507aa0fac67e8bfb041e0fdc97e854d1a79275e45a89d6884b10943f187dd1ab24acc6ab4425862e17e469581dd084a35641e28347128e24944f184d314fe27ce114828a93631a5c306c839170208245fd4425915e1cf430683b507e20f6c5fd8cfd07ee1092306c8711dca179c1e18bfa8bf334ac17f82f9060a32c46748d550c1a17e2307c3ed2315178669a85e312361782306c37513e517e64d8894713c6249469582f919d20bfc65883051aaa0bc458c8a05170229fc2fc835d07160e646798d5729b61a5c80b8d431a6a162469e915f0c1e183432687af0f5a1cfc9a045f994fe096c144823f19e629f42fc4a7f8d561bec3788d571a961f644094a0585f233a417f8cb104b60c146aa82f1072e))) (q (ReplayFast.packedGroup 6 0x1a9a06fc1e700ea3e0a06dc33108b647d206cc7270f25034e180842681a3082408d40cf8afa03c481e405580aa355c695838301a203cc0698cf3019e03646ac83f101b635549ed89eb252a0c144d5899b1385036606780d319e603cc0688d571a56211406c8cfd07b2121406f829502dd03669ed89df126603d2067cd5701a633cc07980d100aa34ac06c83d907e233f46ac83f7019e16ec93f40cf9a560fc46ac83d919fa0fdc0678921126649fa067c3d919fa0fc46ac8cb1019e34ac41783f70d561f741c18331066608a405b819b01f634d49f59399029a352a07dc7dd1a560e0c19980b71962183495f8b81072e34ac07d856b1a7a316c2bd81e52865033e69587dd070616f40ca85e5235a34d44fb892513c64afc80b8b810af6033a06ccd5701a633cc07980d100aa34ac06c80df024e32c469580df027e05be17c8ce8827f34ac06d8d5901be1aac3ee8383027e352c14a8cfd07ee20bc0a6d27f126e24e449289f9066219ac426413f85e2389a093cd570e521af41798d4b1aa2469c67440df87063b940938317061a251c6588ce913c6094c0d840db8bce05ba06cc0db1aad034e07980d11a56355c1f580d301b2036e6aa81e30909036635583eb07063c2c06c8ee5024e0c5c3ce89471962278c36486bd03be352c6a8835b22c5036635582f905fe33a4658838b047e2692069c0f307d6034402a8d571a560e0c06c80df1ab21f5c40989eb252a04fc658838b08f608fc0698b8103e6036a09fc38307d60bfc093cee51336208a06cc0f307d6034402a8d571a560e0c6aa84850c1e0fbc6588b810602049c4a389e310321a5c06c80dd1a69049e9bc842718b60fdca3c8cfc81e7034402a8d571a560e0c5fd81271ab21f5c0ea8cf301e6355424283d519fa0fdc09f881313be27844f5893312de4a54a6b81ad029a10a209fc6ab0d9e1b0435a8cb11a9635441c582450ff6097c32d828905761a0a079c7d717f60e0c0798813102a07a45c0853d0b1234d469e92fd18b616444a18933027e33f41ea81df071610120efc1df27be352a0f4c6ab0fae0e340ef8d4b0ff6092439d81e92a5a1a0c12089f107aa1f3c69a893319fa07c451d8c5a83bf53f43578cb11aa20c5c12f826a81e71f5c5fd838313c227ac4b7929503be316c0f58b81040603dc0798d350ba206b467e829504e107ae1c189eb252a077c62d89e9119a07ac29e8429068e34d41fb92fd19fa34f41ea94f5016e11ec17f8cb083d309241c682412a5a34d41ea85d1035a33f20eacd571a56049c6ac87d717f6034402a838303d2204c95a89eb016e02e494a8b8103be075462d41e99aae01540688bfb024e35640f48d55024234ac3eb83830d5608ec62d82471a9607dc4918945049a32c418b8e2684e333a417c899a849b0e0c35e8d51234e33a4179899a83ef0cc411481f6848f0cac6ab8d2b0fae01541c187290d5e32c46a8880b04be093480b89e11246091c199424d8fae0e0c1238333124625141268b810a7a16242178d34849b03dc1cb837312c20fd467482f9084d091e05b80b91702080c1cb856a84771aac6ab805501a22fec0938d5903d235541958d2b0fae0e0c2c88947124a0cc4199822901722e040fb8d4b0e521abc6588d51062e0e5ca5a41f78d561cec09141e99a561f5c1c181e918b60fec2c894f1128e32c449289e306620ccc9ed822901721aac35a8b811aa20e5c83e41e9870607a469a85d1017e10c4a4a853b256a07c438f8d4b0d561f043e7868083d31f5c1c192fd1a7a07a49ea952927b6405c6588d4b0d5616241218b810406497a0f4c38313c2248c19980b701722e040eac2030235049e5fd80d100aa355c6958383024e35540f181e91a6a07540fb8cf3256a4f6c05c89eb17024a5410181df18b507de0ee83830c1e0fb49e68cb11e162e04180864d068e251c36989e30b1254a469e8d4b22be0d749ef41e983c60e0c3ed881313c227ac4919295107233cc3078cb1060207b41a341e38d82078c3f98d4a83ab34ac6ab8d5501a201541c185e30fea075467981e3256a02dc05c811b1701078e35586cf0d821ad46588d4b1aa2090c3a0938083ab35546ab860f07da4f346588b810d9e07ac84e870904921d04a88811283034a541a3412780aa22bc39e85e11aae34ac02a80d117f60754457873d01be33cc3ee8383107224a44be892313c20f6c67e892112660fdc1d0818107460f6c67e812718b61edc05f87dd055a0a9c0f185bd02ae21ac3e087f31a9607a40f8c5930af62e0469e861323e507a63ee944b1dc2152a0f1c805097e34f42c986131702080c32a41d580aa03444578f0a830320a441e83a319f9037e45783ed1e15034602a8d2b1aae0ed40688d5901be2fec1dc83c319fa33cc41e87f703aa178c69a87db03023554457929c83030ee467e829519d20f0c679860f19620bcc1fc83831bd2279c4f58915252a060421681eb170107560688d59077233f414a8ce9078633cc3078cb105e60fe441e83b5070605bc0898d551a9654a430089e703d624540c08b8081bf355c695805501a235641da85e701be0fbc67983b719fa0a5441e947919d2316c1fc81131a9605bc6aa82fb03ca18020b7c8af254d044e3a0931c81bf355c695805501a235645c080df19fa0edc679860f00ba32c206fc3b501a235642f38295107a51e46748c5b0226) (q (ReplayFast.packedGroup 6 0x475a1eaca81078a2a22133c26704e3117413285d084cf057417884df09a2118400f845d07aa08a4365871f057a1e8c13387430d0e54ac30687d504ca12d45878b1129f6279c4e887930f1e1d143508b0d0e9e1d2c5568b1904e2106c44946cb87aa08a453f86cb04ce08a409184d108ba099425a8b0b161e1c9c11791d1231e2b14052895b0136430c1c6824b24ae0ae419e46cb87aa08a4091815d08ba121413284b5161606bc15186b988ba12d4091826516161ae45fa90d30b6d1ae622e948519ce17862ee8e93011e3cda1eac29f02ba118422e90d5035e099c3ce87a30d42048c2f08b4684cf05740d782670d7218341ea46b996921ae45a3460d88c21832133c15d09be118426b845d0d4a1a841338771063622841f685f9854a048a0d7c4df08c2135c22e86b30d961b142fc81af16a21a9435082670ee2228418d45f988c211743ce86a10bf12a1e5428aa28dd31aac13b825500c22d543748b12893f007c26b845d05921d3c03e9191093e17747ac4a8580c22c4a53fcaa314fb117403084b316250cee208833a85f7163417d47e1872e1f82495c18f12550bde36782f686cb1e741b2499582a6265251dc12124d90e1e01b954281eb0e1c07a4a0589de557230cc25b2a7d08e645982388a7314e430c492188224eb2188c311124104be035812e93ef13b489a49f38b424552233c03908cd27c627694648b3b13cc2ce44d589aa3bfa21bc437212d2536324894c8bb713cc2ed460b83ba445a020d32f0081127e24f860a93af13bcaa64001893a00024b3c45712cd274e99793589387081453b482188c211749b94313862620821d7c01f09ae0e4c1d749b788ba01da4d8c3d30539256e02e80611441179622f80dd0bca256a3f7c45f0fde156a4d6ca8300ba28724d2c14b249926862de855a93070174517497d80e2493219dc4df09ba0dac205833a92f3117c4ed496988ba552220fc45d0965020600f84d70102107c55688d314cd2586230845d161a4af4545495b8ffa156a4a0cacb017e2c7205dc0bb158e02e45114939964602fc568492f8fea117c2a9492d8af6287ca5e8af492531374011945a882f105c14e492188361d94a0a49038ff61a220ecc0f70c2a07620bec17d154523d623087ed0d11234e0f2807511e921ae07085589073017454d454d8fea117c2ac45338a9a0a8c07244bf804a00643f984be87c70f8c91c417d80ba28c20bdc4df09ae1034299417982f205ec0be844d2986102ca9748238a9a0392410c07d01ca0f6c402c319089d1ffe78c8fc9011246023e7caa316262d347d98ad687db06bc1f6414b803e135c0a547c188ba437424a90de8ec7118422e876323f91ede88087a789224412031c06316251e562bd8b2c8cfb009400c867d049d1d1e1db8dd28e732c8c18ec7f506391cc677d957121e51ca6555830515711c7603e924c8e1f137c26884d70f2a1dbc37087428dd7102c16946e39b7238ca364c26515e11afe05490a48d6f102c14e46a788c211745ab92bb15491a8e230845d15f64aec544469f9a5e2c4234bcb530d822d1a2c8c05d145911f623e859116b51a0e40488372685199657f86af15f1196e56284d386ee134a2ddcb4d0d622c4a267c5bb099e2c2a2ddc6b10b75195635e86bf162118d6881861781363b9a309c45d221e1a3c880460d8fda1a1a2fcc4b11619178635f84b1161517462588a8a8b771abc58843d587aa2d6c5a885918d7a2a6a2bfcb110d9e2a2a2b5c4b1161d153600f84d7061601f213fc4dd004607ec13f406380c628c22a5c54b0b2a15fc59a454b96221604583453d89ba135ca5e86268a77293c2388a4687ab1aac230853b152e1b143678b4707aa2d4a29dc4610d6a1ae43568aa107aa2a5223ec6b50d722a821eac7ed03ed07a612f86a882bb07a40ae847d07a912fe3fb824e890b007c26b86e288fb026c0528ed287ab07a40ae8f3b012e42e20f4c2a303d20ac40ae90b907aa32bc05980911fb5116e268801900e20af4a59445195860efc56d44318bca10be06a855487db2d2454a86cf16950f568c281e983d20f521edc4d100320f9403841e985620bc40ae80a9215202cc04a82e282bb07a48c283db02b907a60f48caf05460fb40f48caf003e135c217808f244a3a5a217c09b07d910160478e9687db46f422e919f09160f6c79d81e9195e117c00f88d309665014aa791ce87b707a41eac2a3195d07a60ee84d10032117404c80a71e7646148cf931124ae01c48e3903103d2062c83a8f0b0602122c8de43a18fb620421a4c70d21a624ea180c15106010c3e04c8cae861b2c7417d8b24860313b401c87a685f7117c22e85990b02288c5ca8b1a85e718d48d9862f23690b3616b8978851b17ac06e85f082c3029c779415d81363c720adc4ed24b504fe0ad813f02c205940ae8ea484e3023c04d80a51d225014766426b8bfa180c69e425da0ce46cc5bb9028849b18dc69842478a8a40a211dc4af22f1080e6dc8e5683ef1a1c15b868083e30b5439841eb8e2a1d0a0f4d0b902e63cea0f1c73d115221c20efc92513c6204c335833083ab0e5c4b041b1829e0974777419b880e0bf484a4195881e07f4224416f86fa54a20afc0bd1305056e7ff813f1d3605ac765414d907a21ca09fc13f02b6057c781413f9ffe3b0a093d13312d103ee36f946e81eb1f6c89840f3861e) (ReplayFast.packedGroup 6 0x11c494489df135e49e43488695059609441a98aab0ace0c4417784191606181453247478dfa2bc4a5e805f143d19d62e48d5a86870a040ae879f0dfa03643a3834315e219d43e08b6f16e302347ca4b6f812a3e5a3a3c0b321be029c86443438e8e0a040ae87990f3e1bec37e80d906862c4433a82f90d632dac55d467588ba4334865848921910d0e37d86270d560e0c40989eb252a279c4cb95770de21bf4230845d257a13443588b6b154e2adc55a8aad0716195c33a8463155e1ff41a1833f273a49325b5c25b1df20bba421c4291c7e07945314747850205743cc879f0de21bec37e86ab08c2117495e812101b2137c26e845f16aa2c4c5b08b4d0cae0e0c3ec881313be279c4f58933132e4a5433a80b308c62c9c3588abd04b60c44177829516ca210c1b58aed0fa638fc3fe83b715ad1ac617c899f219a024c7c8428182ba1e7c37d86fd0d5608fc14080d90d3f0aa492642818452036400f84d708ba02cc03e8295054e0a045808af115862b6c1df8dd2850311741408b1315ae1d1c576428188ba0a04abb83c51ba62c42140c45d158a2b041dd8dd283ef2d3457c8b4b2aee2b3206cc1f7062e03620fbc0d908c211740fb86ab25760a043588b6b0d5625a43ff86b50d3d2dae358828108ba118406c81f70d564aec5b495490d561ffc3568d2f16151ffe6978b0c8d63117423080d903ee1aac95d8b510ffe2d6c5b48b490d6217825b4c2430c191ffe22e846101b207dc35592bb16a21aec2f0cd2f161d127e2958b3c8503117423080d903ee1aac95d8d2f04ca0c245868b0f09ae137c00f807d0ede2dac55641f785e203640fb849f050209f42f083150612135c00f807d0ffe2dbc5b8841f08ba2da25b8c4df09ae1c9c5808abd16e21dbc5aa89a70e9e023c7e54b6f89be13443a184d7169a2d2457c8ab516ee1d143b788210dda189c5a58b6f16152dde5a4846108ba1aa45a38b6b8e9e3f2c04791828fff07dc2f0849f01b20a0426b801f061201f415187fe962f27ac1dd9295084d1ffe22e8cbf0ce212cc03b8b0a8bc3036426f84d103ee1d0c15187ff062a17823ffd48b1e3117863ff82a301b2127c142827d09be13440fb874305e211740cb8b17083e1c0440380770bc2007c26b845d258245845b580a51ce52dae5fc809b21692c5e17881970ffe0a8c24f84df09a207dc3a1801f269a2c5c24385e0962f135c26f876b092e118422f870102ba220c58b47ff8546036424f827d09be13440fb874305e2118400f845d10421aa4376934d02ba1ffc0728b6b117e07748ff8077161e2c445568b0b07f218025b8c46108ba208435486ed16c21d1458987d916df0e0c5b6c52929d52dae22e8afd15e214a4aaf45f98dfe10ac2dbc9b71589127e26f84d103ee1d0c24f82a30bf1127e06c81f7093e2d745a482a30612135c00f807d16d616dc78b4b6b862a2bf422e90d3047e0acc56883c5229a3c1a24fc4d709be117423080d925760c243b781f709a21d0c5b58b47156a0a8c24f4b6b88ba118406c92bb0e4e2d5455e874f2322127c15a90d28bf33d5c04d91d083ef036422e85f924d62d6c0fb86f716d301dc58741f796ba0bc42308315061207dc57e8ab90ff62b441fc83832a190f2e1e58c591faa027c74845f981b22da412185f896d303649358b690dc21bdc4db8b1316222c343eb82f1062a0c245788aad07061d3c40994930f1d2da606c82f108c21c7c9358b6905021bdc34487fb136e2c4c5888ac506fa4f6c4f5831506124a545788a9f953e2ab25b4c71f0486048a54fc3c513351d263a2878e8c4f11843ea87df0fae1a245a543af96222b7456283bf0fc90c2e53183bf14c109ae5838b050812299a133c4df09ae0c2c3b840d9953e03640d3c45d0966256a06cc15d01b2111c54f82670f4a1aac17884dd08c2117c26b845d297a069c40388b91142206c30e8401075e1f4c414874904d601842598b0884d709ac313474981ee1d22313ca7314f214ac0cd830b14bd09ae0f382e303ce1174030808f096609ac85841a7a97a057406c8447153e099c3d282f109ba135c22e8627117a100440483af00c2494408d80e50966187ca068b090a96069c533462781b2057445394bd088e13742688019003e135c928811b00f6189c07292450ca52d9e114871f0d112cae02e8a28962f206c3e94b15878a0eec5604ad583e628b206cc0d904ce05743d2845d08c20c6c45f91ff083e1c1a069c37f01a5224602e8a1f145e0dfc9ea89eb252a26b4069c3f70776034a06cc2f102ba099c3d2831b01b2227c403840108c2117c40d87d309be13744484a7f80c22c3a06cc15d04ce1e9454f845d01b2252603084b3161d03662308a7f02ba099c40d845f0f4a230c9408a9f05e20364294852b16122bdc57186f306fe0fdca5d8b3a81b3118453f815d04ce206c22f87a511864a0422e831b23fe201c17884010fa6036456a846114fe0574133881b08be4a0456d845d0f4a0c6c8ff881f076a0efc4a48ac281b3201c178840108c2117c0ae881b0fa6207c3d286ab08ba2c5457181f901b20ed41e28ac112934f7c83d40d985e214041a382bb05662524a8889d101b22b9258ac80705e21004230845f02ba206c3e987a508ba0eec56ac50105760acca88907a953f117454ec4b3151b01dc54546cb88ba23d42598a9515161c9c6a945d18e4e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9b422e8b030d4e07e46af8b45116a2d8c35d84b516310a06165805508ba0bbc258828085df015422e84b10622057444e82ee86171aec2938595236d037e22e86bb22360be455994bd01be2ac2177c05504da036422e826512c22bc45568b1105f20fe471384cf16ed0b2e02a80d9003e135c03e826b05021d943d482ab05150a0622e8265163109ae02a8d2e8447088c0f981f515ed088e50f81f9144d037e35d852708e2466202ac0d9003e135c02a80df044609ac140815d0de222945a786ab0df62d8c37e8b1911762d142ca928913be26bc230845d257a2d5c3cc879f08160e44a0a8abf04ae0f4c9be8449091e0bba135c0550446037c37e83910df6036416583d302ba229445d924d0816112426e84d10032117c26b845d00e2495c988817328fe081ca2486230f7a156c2b6807716fe09aa177c019290a35049888d4d267621248bd42cb81be007c26b8281852a01f2111c05501be1bf437886fb0d56118422e92bd16aa2c4c5b08b4d02ba22ec4528b4316ca165494489df135e1d5414a8abc81bf037c3cc815c81bf1bf402a83910de21bec355846108ba4af4090815d1176229406f822316aa2c4c5b08b4d15da2d0c2ca928913be26bc966875520f2531455e85fb14ee214c59b42238d561bf437d86f100aa0e440ae88bb114a037c3cf80d9044607741408add15ca2bac57185950a4e4a2411089df0b9a4b3451f847928fe298a140c435072222ec415880104da007c26b828112c22c445858b09059601ec533941508f22ab4500891f0ea90b2e0128019003e008ca3f8201179e28841e085b8850310fc21a846108ba4af4090801f09ae0a047728501012a0b2c03e807b016606fc12d8e2525fd0b2e22e8fb509123eda140c39109a2007c26b83c1077e0a04a3f820700f6505492692572ad60c2c5538ad3159e286c12b87d70b350a06268801900e228f411f82c6844701541c880d909be009411189050891088e35586fd0df61bc402a88bb114a037c26e84d100460ed41ed83df07ca17c40a082ef05020d0c1118aeb15820b2c51f4343804a006400f802316962b341658be08503008c26e8141004a006400f83af05022f3a177cb411596292c165c7e5050302dc13042238df6149c1118a5503de173485742238d561654111928881bf2d945b18b1915de2d3c5a287d70b2a149c94489e112de0a0406f8557076a0f94a8185cd14b5037e00f84d7081e10349608a7901be2afa140c1dd087e088428085cd0b920efc52d8b2907c22b6202ac28102ba1e7c37d86fd08c2117495e80d9003e135c1a182cb00aa02cc03e807b052a1a442048b5516260bbc59b440981661aac31384090706204c4ef893308262b9c56e82ef15c1104e41783f707760e8a204c0b316a62c4459a82ef8ace11c41a940558a760d0c165828102ba1e6437d80d908be117417c805508260ddc1c1838115a62d8455d8a2f0482096c18882ef148614f45928b6306d229d42ba8b350af21022209c53b06860b2c17c828102ba1e6437d80d90d6214ec1a182cb05f20a040ae879901b2104c5b58abc882703641408343059614ec17c805502ba1e643cf86f10df61aac230845d257a134400c86271026277c4d792cd08261a445218ab7156a2ac4421865708e221dca268695118217d4128924d050e01c40ff88469487096c9d548438f3e117455b8ab5157e2ac4451847115660d4c29386712335104e355815d05021bec3cf8627102627a44d189df259a03641a182cb0a760be402a87990826210c18888a314be2acc1fd81e50b2a149c32294ad0bea0eec8b48aa890872dac55f44138a760d0c16582f9050205743cc80d908be1174a2685f516d6297c3028ab10aea0d74a53405582ba1e643cf86fb0dfa1aac5898b11155a189c1c1825b06220bbc209881300aa0fd420c8add13be27ac1dd8933252a210a29dc34305960a040ae87990f3e1bc437d86fd0d5609b406c853b12c22c4c5888b0b1006189c1c186571026277c4f59295162e07e40f281ed03e62c245338a431442228c2188b6f0d2201545828093160e20ac2988dc711a12dbe881867122512c5e1c18b77133e0fd4a0a8aac8a77036422e853b2202444c3d3c49d222914ee1a182cb050205743cc879f0df61aac230845d257a03643a387a716aa2d4c3138383102627ac94a853b16d62ada29dcb5307062d5403a899b133e29c41da83c7078a07cc348853b159e1d4c51547a781b21d1c238815d0de21bec35587a707f22c5c03a869114ea2dbc5bbc383085a251c4f188130fae1f645a64b6f83ca07cca5e8a14962f0fe459a8b37165e1f5c1c1881313be27ac4d792950eaa10b459c81f911462cb23d3c15d0f321bec35580d90f4e2cd459b8ab10fae0e0c12d82ef0826204c1fa8b1715c11e9e140815d0f321bec35580d90d223be4a0a8abb157a297c3eb838307f6079440992a508590b2e140815d0f321e7c37886fd08c2117495e80d915f22bec57882cb0ace1f043d38b6b15551f0622e91010ce244723d3c47115ea1a4453280750e8f3e842448fa48d23117c22e936a8acf117405991010f4e440a165c6fd15e2118422e92bd15f605743cf80d908be007c26b82cb016601ec1a9847126d62bd21a9c45d014e45ca165c6f115f2118422e92bd15f6195c37e8af10df62bfc0ae87990d5603643a38af50b0a) (ReplayFast.packedGroup 6 0x273c39387d513c62c2c59d8b4b0b2a204224fc25f08c2117435286ed05c60e4426b801f00fa134400c8ab9161e127c03a8a7328fe25f224fc45d1f9a123c7e142e385c62cfc2938b0e85c714a42958b0885a70b8c8b482d285c7015406f815d0096229c44282e315722acc295839109ae007c03e80d9249a0f6c224850109a20064038925702e655aca248aa7077e2aa2171c059072207a402a8b3f01b20e441718527083e2c3a171c4d7003e01f426f802500460b8c7e1829d07a608c422493a7270a3d947e885470aaa2c8a171c4df004a01d4539829d07a608c40de844883b3134400c82e322563f64048808700ea42dc79c81d914e50b8e26880190a4e127c7d88fcb015202841718e95087e01c4988817324ae3f047f48f7706023da224fc4d10032025404980750112424c53981d91ded07a626b801f00fa0364268801905fa020459e874f22563ec4044809300ea3bdc8498a6d03b307f4038408185fa1374268852b22563e943a7807514e251fc2f88a4f0b9a448a02cc46108ba07a2025c4d7003e01f402a80d908ba05d402581d900b20204171908500ea299424f908d09522bd42b09088893f2bf430a90870a562bda040c0d908ba15e42cd841f15e101660ec805502ea012c0ae80d90a2e135c00f807d08ba0164040849f0b371d1c049858fa206122c890408180b2135c00f807d09a200640528fa5010a0204775405989ae007c03e84d1003211748429083210e01642448ec1010301c426f8461004a135c22e829d055a20fc8b494350ede020412f85878dda1a9228bc4d7003e01f4469805502ea036422e88870af2145c8419093210e01642448ec105520ac483f8b7b2121145e02a80d903e607b40fc8587118e29b4410861b167a145c59684711611161e44f86150c22285453a8a6b146a10c4534857b2242024c7d34579a10a127e7d180932225076602a81750096135c00f807d01b21174555849f210a07940fc858703b1127e555805502ea012c06c849f0af242240f281f90b0f297c30a8ab28af3015455c817501b2107c55685290916440a28bc05508ba231c37f84b0893f135c00f807d08be11740ec908d211215842b68ab083b307cc0f28a192a4e297a0bac72905f20bf457e404b80aa037c0ae887709ae007c03e80d908be117402581750c52193432791190ada127c28b8d41269212242bc80891de20a5c8b885a103b115e67408fab1f52548c2d085612a66253a28bc4df09a2009400c807102e6144ea03829c893f1174135417581b2015426b801f00fa037c0ae804b09be117446388210ede05d4135c08f1f4505d602a815d118e208424f80d909be13440ba8b690e8609aa24fc49f16a109ae135868f0c26452c3c2956c84d7134400c845d1f5a022477991472622495ca44913d0fde2c8c2e48b3e82eb134400c86ff249a4cec03892570912062c23d8ac515e20f14772404b82ba137c230802508be135c7d2804b118e20843b7912b02ea4a0414e417588ba444c881881b224e5524258817480971174889804b2206057422f86290c9a193c890856d224a448c2458561277217140eccab100ea144a06fc4d7003e01f402a80d916ba2af417e826b02ba2c041fc81d90af2057455e8b5d05fa137c26b8fa500ea29dc28b88c710421dbc06f8b548a2f1174889864d2242548428b91248af3077422e85290a562c4c5a1889f09622d8435586f716ed0766580805516ba0bf406c88d314ee0764171808f210d145e2b08b3683b307cc0fc8a3103b22d0a135cabd00aa2d7417e84d7003e01f406c839102ba229c5a1852b1f4a01d453b826b0892421c1ed80851dd509ae06c84dd09a2006421f81fd1dca296403885f11dd605b489140df8e9e44aa02ac26b01be0154230845d257a0364589858f0a2e2cdc2c385850af228c45b094b9164d145e22f801f0a2d163e06f8b1308c2117495e8b5500aa036422f801f0b3611c459b85178b1e145a2cdcb1308ba46842dd86bb24d62d822c7c35d06da0a3a2becaf71566234c53642fb861a0bec2c9858f16810bee51382fb145d0b2e2be8a250596288a2bec57d0596160c58e457d965a163c58d43438afa0d0c5968599166915f65138a2f0b022892081c4dd08be135c22e856d1366040c311453b86fa1d8480b44a988be1174081857489272d8c2fd8b4088131f8c3eb8ad2868716242c18b4086231abcabb42cb8afa15dc51340df80aa1174258805501be0c4406c83430596117489642cb88c2117495e887704da2584578840904b60a2c16592ed04520e2c58895771589102643b84df09ae1dd455682f912f50d0e02a80df062209b406c834312c22bc420487450eae1ea4556871f04b6124c1559222892721dc51082cb25da07cc1c0838b16222b143eb83c529d1102606f831101b201541a18af107fa21dca2189ff12460a2c16582290716196a1d7c1fb00e10d0e249845d2a92117425491728623036402a80df10ee0e44165430b840203ac0ea42ef89a2006403883db059d0b2e230845d257a137c00f84d705160a3c12d807d0eea493416187a885031d5ca2a40df82ba0154136845d01be22dc45d88a516c62d1435384b106162c6206fc2cb02ba0154230845d257a09b406c828103ba0bbc44e88a30622088c69780df0d462bfc57886bb1abd037e0fc8b3d1682037c58442ef83ba)) (q (ReplayFast.packedGroup 6 0x12c12d80d9050d08fe230890283ef0e2c025825b01b227d206dc05509be134406d8743047e07dc1c593de83ef012c04081f7052a081411f80d91a9908fe15780da8203118422f8323226d036e06d82ad01b607dc11f838b00964cb402a815d0732231c06c801f09ae040403d80b303fe0a0211fc0db0096096c06c82ad03b5036e06d8f0903ee0204025838b052a081658a845081b70364025825b01b60a1a0fbc0db01e6012a0edc2830201036e12180550102057414882d3040a137c26887430452012c12d80d9047e036c1cc81f681b70574230845d117e47fc0ed809d01b50b4e4038809117d0a4626f805509a21d0c025825b01b20e441489481050702cc720828285230e4426f805509a21d0c025825b01b2135c24b81f783ee0a0e72d801f09ae01ec05992f7050344348539180840b137c02a84d10e86012c06c801f09ae081420682ef050201ec0804281881a0bbc72d830a840b137c02a84d10e86396c02580d9003e135c102880703aa01ec0fb420589be015426887431cb60574025801f09ae22fc40481d500f6015426f84d10e8603640fbc2a90201036e0fb87df01b62bec57f8ac323ea25b40b740db8fbe2dd41028b5315a60f1406d42058fbe204cabb89e7159e265c8fa41e9813a2d443578b4883b72d4457e8b5b16920c44568409d8d2e1ab435a8b4a8103107c22e8461009602048ff805516ba02741828b011626076c450815c83b71174132864301e50206025805509ae137c040825b0ed602144db8b1281bf028c84f409d810201545ae804b04b6036426f84d708ba02743b5808501bd027606c805516ba117404e80df962614a42c79112813b1174230804b23fe2d5406c814700aa135c26f8081092e1d145ae84d11a5e1aac37b86ff0e862d345b087d902ba037c58088a7168614ac5b794eb219a0df404e40df870654a44ef89af28a60d3c30081f303ca28c40ea8a76810b118422e8586810301545ae804b01b2137c268846108ba47f45aa80810e962d9420d9415010a1d0c06f81d9816655a488640df96ba03643c1877d01664602042c04b00aa2d7404284d7003e0364025846108ba47f45aa805516ba02043a58b650836505403d8809028e0754518805f16261bdc25840818096118422e91fd16aa01545ae80d90102037c5b086b503b2452437b8b130a5244aa0ecc08100aa2d740258085860a2c0412180f2810301545ae804b04b6036426f84d10032007c26b874301020c14580829507225204576807b28fe2964038808516ca1dcc1da83bd058e027611f8ad6810b135c00f807b101202140599566810b39dc7ad92f7013a4312040c04b08c211748fe8b5500aa2d745a686ad09be13443a1825b01b2007c26b81471c46447c887914b229219c414a90d915da0a0c11f8ad7091e2c4c37f8b6101022d9420d9415055201ec97b8ef7012e424a040c403106a076c9ed404b80aa036426f84d700961dc402c808501be02045ae8abd16aa2d345b282fd0ea21ab44d391490a521bfc589408189be0154268808501be1d0c1cc84d700961dc402c80d9010205d40ec8b5f16ae2afc1aa8b4e83b3015402584d709be1dc402c80850732037c040817509a21d0c06c882b03b207a45a88b4904ae1d5c1408657221e452c500866912ed07a606c805509ae137c025877100b2021406f84d10e860e64040817503b21d448a58727225614a4a4486ff1615076655c8ab7156a1d2c169408189be13443a1815d09ae1dc400f807d01b222e404081d915722acc55b8ab50e9614ac2e841d989ae007c03e80d903d22d4459f875703b1020626b84df0ee22d7c5a28081157d0216025815d00aa135c26f877100b2007c03e80d909a222fc45e80850e860a441028b5f16ae2afc5a782fd06ab1d3c169420589ae007c03e820515722adc55a83550e961c9c7f8914b01224312102c82b040a2d445a382fd0ea20b4e393914a840b095c3ab82811402247c1028b5b28a62d22102c2811402247c3ab82fd29ca3ec45a580750d6a29bc0cd82050126424a148c4d709be1dc45ae8abd16aa2d345b282fd0e961ab44d38fb1012601d44e19092810b015426b84df00961dc402c801f00fa036445e808516ba2af45aa82d316c102160258055117a135c26f877100b2007c03e80d9010a0d841b383f50676102c20787fb082e0a445af8b5705a62d8a148c05905222d4453882fd0ea201d47d8429190560e4414089ff1402280c49189e30522127c5ad8ae915a20efc4e5449f85fa47ea20bcab9157e2aec55b8aa70e96510c35a89fb27b502161c884df004a021455f841706ab1374268801908be008c22e843f0c9a193c10582050ada01c451c813d14be2ac430289ba810b135c26f877100b2007c03e808516a22d6c5af825710561d5c20382811bae280424f820d040a28b41aa8a72893f0e4426f8025082f26c422440858722016417e84170e9e0b4c7d88075010a29d220bc2fd16ae1d447d8807514e20216102844921260f6c0428ef685a70bf43a786b522923ec437b8075225614a40498a67040a424a06fc6f516d1012e025802509be105a025c80900aa036426f846109ae117406f815d0096229c45082d30e8a1dbc441825f0d4a1aac37686e10e1e0b8c24f851705fa2acc55d8aad156a1654393890929261e3228bc46108be051c3c891290fa6) (q (ReplayFast.packedGroup 6 0x1c40a4c71f01b2052492680b31dcd052606c81490136440a0a4c71f04f502e606c804b004a0064127814f00aa034c38484870e061a3405c814502923b9426f84d10e863e6c86b817f208a43240c090d126224334052907e83030c042d3884915ae2d843ae87dd0a7505fe06c845d21964324268801927ba4f848689009109247ac25e894f24424ae20a7c4df09a21d0c06c804b003205247cd8ee50172051406980550e12121c0a7910d02fe05cc9ee93e1212244fc80c84ed065e151c084846682ff012c012801909be13443a180d902923e6c02a815d01a61c0c230845d02fe22fc8ff851282ff03640a48ee509be13443a1804b00323e6c0a780b908be008c0bf828103022a8c54083bf065e2a0c80c94490326039c3de8552829f03640a48ee509be13443a1804b00323e6c1de82a702fe0c420a4c0b9009601540698703004a137c230845d07ca0f640ae814f117d02e606c804b00aa034c26f84d10e861aac00c80711f360ed405c892902922a8c56b8b61045e52da0a7d1ff053905261da84df09a21d0c0ae8149077a1c9c1854149804a00641278ef521ae415c4bf84dd09a2055c0a4913f1256424205cc3b509a2009400c801f004611745a58acd17c205743f280b7017e02e458f8a2925862cbc2aa93ef0306053c14b40d380aa012c06c84df09ba1344012801900460fd43a183ed049e43541aa9147221619c45a68b4b159a034c038897f1f3611441e487e528b6053a069c3f50096036402a83ed06aa442c0128019049e435426f84d10e86451c3388a9516962d345a493d513d64a541c3831115f23b9406983d915c90e1e1aa80d900aa012c1fa83ed2216009400c824f21aa137c2688743228e19c40a283871de60f940bf82a68963012c551830316b90d56025835485fb0c0c17e8a7a87eb012c1aa83f4893f28dc1818a5288a3012c06c845d1dce3ba4779848d0bc234bc2bf438789e200dc03788df249225a41c343f587ea036402a804b08a2105ca2c8ef288a3118422e86a50d424d1406c924c87ab0f54551441788fa2a5c5a886cf16a50fd615482b1024507de0258d2f12b609c2054c461082d015623080a90fda0fd40fb8055082f1a1c161868080ab036402a83b501520fd4268801903ee01c402586f3136e2a2c5898ac5077e0f1456e8af108160b3c4ad43f580960d543798081136e0c0c545435588ba34bc138826506062c3a0fbc0a90fda201c06c846108be051c3e983552a561a0411481f686ab135c06c8147100e007c31e924d00fa01ec96082e102ba06fc9b841f781521fb423091ef0096036433e8ed501364332054c055076a012c06c84df09a2009400c8743049e0b1c02580250032093c26f84d10e8601541da80d90152135c0fb839b02fe0c441aa83bd24b203e47d7808f22510ef6160822f15a21c9c56b43558736134406c84d724b203e47c8808f21990c465a68acd078a2be20fbc0a90096009400c824f09be13443a180d903ee435c16dc28105820174518872714590b06551872715350a9e025828083ef012c0fb828196562a520fbc4df09a21d0c02580250032093c0c08aa30d962a6a0c0c05d045e286a054c04b004a006412784df09a21d0c02a83b501b2007c26b80db072a4b7c0ae88b91f3601c4a3f807b015206040f4c0a7011a3f5a0c0c0d903020a0499d4181809602347e1826f0ce22a520bfc4d1003201c426f8025059e081435b40a989ae007c03d84df09a21d0c0548b7109ba135c3118789012a2d7c59f8a730c063e62054c4d7003e01ec87580951f39015602a80a8804f137c00c801f09ae008c22e854f004e1daa06dc0db15360bfc57e40db86060c1454440a98096137c26880a90e8618343798a8709be13443a186f30e3e201c02580d908be057404089b715162b1418187e3028e3b948b282c5105218f442681dd087e27e40c08af08153012c06c845d11ea02a425a826504e21f3c06d8b0e815323d402580d908ba02a42598081136e1b2c06dcb0b158a0c0c117872721ad02a60258aa316ba2b5c5a6830306f21f9c1178d910dd1015602580d908c2009400c824f0fda01545518b5d06063b9415f82c10d021bcc58985672499015602580250032093c3f680d908c2015434082c11a9901560ae804b004a006412787ed04521aac37986dd00aa02044db8a8b15e22b14586830306fe134c12a941a810329fc54d4055900e036426f84dd08c2117c45088b905c6140415f83d307fe0b6a025c0d909be135c02a804b04b602040ae80db0e3e07dc0bf82290152090c18881e9104222843b5948101660aa4153873086230c443938ad1077e0d3e14a8ae886232b341df829515c907a6230845d03d21c9c5a58acd296e1aac95d809c83d3118422e8ad116b652dc35592bb03d10c2e56894b716b50a0e35586bb0ad502a60bf81f701b60204025805501b20a9c054417f83ee036c040804b00aa03640bf80f301530a540544205881a0bba054c2051dca14043c480a915fa2b44574837707ee4e4420942818f1255ca0bfc04b01e6012c12d80d902fe0e64143417f8506057402a88c702fe07dc06c801f09ae0fcc0ff818b01f905fe140835d072e0a0c0fb83f3009601540ae88bf0836231c06d871f01b2007c26b829100f602cc30a81d702fe0ba4ab4812915aa2bf2148c2ad24990a0e14a804a8503) (ReplayFast.packedGroup 6 0x2c2c15481228103036420f81490166493404082a9219905262688019003e135c881933b12b6026c052807b02033b9c1d7908281030364926808f05523e42031d10b224e02cc0478fac80ab103c00c802307120cfc19e8449032a1ff432f80e28023018c0ae8055118e004406c845f08ba12cc04087fd13b6154c2ac89b71442193c9238af103e604a202ac15d00aa004406c84dd09a2117c3f880810aa6156414692470c9e18f2040c08100c6057416980550022036426f84d1004a006400f84d70046117425989b716262c14578814f0e8604041248829029201f403d815f0c7a07740be8bcf078e511c4a5834682fb0fac0ff90bb118d057e16282951dca0eec56e41498022137c26887430492117425989b701b200640a4924d00e20b143a990bb1442164c588414fa21a44a4059808f1f5d020638f8011009611742598081136e2c4c393812b1615052606c80551f4e023c890412b849208fa08dcaf303da291205cca2303e62bca031c01107be012c22e80b900c6252454d40b980220e24191804b01b2118422e844906d20d9c19d817b002a1fec3f886a90e0607da031c15d086a004426b801f017201f41c480d927be4934025801101720e24095805501b2134400c807105de495c1f0820b067a11fc1a0806304520fb417d87d5029214ac08d41499682333c559411b85b644a205cc011071204ac02a832301b2134400c840d0892046c92680b900e1046e00f84d700f606fc08d412b89be13449ef8742823702cc0ec8e0f05d5034e99281d8817300441c480d9003e135ca3f807b249a03640088389081a1124268925705520cf2031c4df09a21d0c02a804b01b22a5454982c10a5644a202ac0110096036426f84d1003e135c06d84b10712015454d82fd07be4f7c3a18a95052a0b045418f090782127ca3f807b03d1015625880110096036c1c480d909be134400c830305ea2ae41ef93df081a1d0c14a8ae900aa01c424f83c10a02028404a8efb01663a0a02ac4b10096036c06c801107120f7c22484dd09a2007c26b83e128fe082c591807b0bd619d459f401180960044258811900aa0efc031830305ea2ba414a8ab880c7012c00884b1023201541df8a9b15060a5417e40558096004408c84b101a61aac02a80b927b627844b789230812036c06c84610fca52dc05b822900c60f6c08d830305fa081450b815f151e04ac78483bd273e2a52095c4df09a2117c38f87430cf62684428411b8096004406986ab00aa02e408c94b704de2a6a031c119296e08a4031811b15360bd455c82c70e3e0a54119882f15d1046ea5b822906060bf4163871f052a08cc4178a8282332a041818ad080c70f4c0ae843f07ca018c24f40b995420c0c5ad4063804613740a0815d09a24f6c3f289e1016e25bc13085bd0be2213c0d688a710562bba008c063045202e406986ab00aa012c06c801115462a6c5408aa108120df440989e713d22744466811902360ed41e483bf146e2a0c20582cf142e04ac0a481e114ba50d41589510829311840a487930e3e1a24a8887f9286a2a3ca1c8a5c829311740a4412b803e135c14a871c8237057406c8ee5087e0f6c06c863c8233034c355804b00aa00445508aa315020df4204881313d64a540ae80d9028e0b4c45f88c707aa2a24a088347133626ac1fd81ed03e629ec5418a5d146e285c2c586150f7e04da008c05508ba018400884b31621004602e811b0022034c35580d900aa018453e840929f627ac94a89df259a05741c2804b08ba04ac45384b3161e2c6408c92eb040a2ab2095c15d08c2117445f841f0e0e2b1457891ff153d046e00880d30d56036402a80b900c229f420494fb13d64a544f389d102ba0e140258a1b145a288436f811b114e224450f83c513360a5450c411b945628b426f84d714661dac3a5910f0f221e3c047871f00b702cc7d8401181a61aac06c80550172018453e840929f6279c4e889e902ba0e14031822908c2114c22e88c7117a104408d8a1b145a28245108a27045608b436f852b1456440c3c994eb2226016c38f87230e5648cc3a2874d0e9e1a24a8880b3129e1fe44498fa511ce488400888c9144617d4a4c953d0a6a04ac41685c30b55046e06c82ef0233007c26b924d02aa18f2031c0b901a61aac02a804b00c62a8c56b8b6100c22c4c36f8b5504aa3fdc48b89eb27b5018e05c80d300aa012c08d806301a61aac02a804b08ba046454d8aa127b6279c4e88793029314a42598a8a8233015420480630172034c355804b08ba018408c93db13ce24544e88ff704a2107c5878749086d04661bc86ab16b62c4436f8b5304aa09dc488891712462754198878f077e1d3c57582951575018e0ae80b901a6015402580d909a2006422e811b02320524038818b1dca053c1058209117e0f540bf84b300c5053e268801900e2062c02588c7117a081c0be41198096015406980b90236053c06c811882fb05f40bfc0d91dca00640258849077e26b4a0382a927ba434208dc6ab15022b4456b8ad300c24f5456289e70dbe245456782551fed0466355811915422d8402e806106f210245178b110dbe2d4c08d8255016e381a08cc6ab296e4f6c3ee837d076a279c4f08915124650a405b817f07aa28dc08c8a17102e0434844417f8d5601740308ff704aa046c51086df1455053e2688019028a)))) (q (q (ReplayFast.packedGroup 6 0x2d42079d227002103661f3801080ab00440ae88b1113622cc45680550d56036454d8aa515262a84295858d074227a44d180f303ba191408cc1ad0c062972079c01102ba22cc02a80d9152622b4550858d0d5622c454d852b11362a9426f84d701e61dac54b874b237503ce0ae88b3152622b4550858d0742279c4e888b1153614ac44d8aa508c2117407982f10f221d143a891fd14f503ce0ae88b1153622cc549852b11362a94230845d01e647f453d82fd0ea244aa079c15d11662a4c4568aa10b1a0e844f389d111622a6c295889b0a7e137c00c84d700461d140bd87710f221c1448983930232285c07381f5017a400a06cc01102ba22c4459846108be0e4418a80d91016097c02c86ed02f60b8c079844907b604061ff885881e70e4429f8019003e135c079807b22c208040fe84391c6617b46ef40f387221a7c14340d982ba0c5400888b11136137c26880250032135c3b58101086a0364a0a924d00e205cc1ee829c81b3004426b88b1115a007c22e807d01b203ca080c1010722004400f84d70e0a01f2080c01102ba22c418a88ad08ba03941ed87b301b3090c259870081132cec5a08acb0fb214ea02ac01102ba22c445988ad1136015421e84470866155c22e8461004e1a8454d8aa51526105c54b874b0a56474a02ac01102ba22c445988ad11360154222843504e2117423080270d42057426b808910820364080814916be2cfc5ad8b51169216341d089df135e1d5455c941504b645840598e3c82930524893876923a1052631d9489228d04061b1828e81b3004438f80d90406216a06cc36f1c3e396414480a1058636da044c01108c21fcc8f74063a84e372c6ce80891c25015622e8461002222c444d80270d4222b422f8055082e21041c887f30d0202a4343885510ca03ac33c836108910156008801f09ae357c960805501662194224839104e1015688586bf22fd012e5a586bd168d00460ae80630022012c22e80550d5609c425a826505fe0bd45788aad116e1d8c32a8b0c80ab018c008804b0292015454b876314f60be454488bb116e057c5498aa10096018c008876314f60be454484d7003e01f455180d9249a09c41ed86e50db635345458a951092165429380a30441015602581491546015403180d90032060c080924d055a35344248d5b0146029c046931102fa427a0c1c4d7003e01ec06c804b0022018c02a81491546060c314827101661e640f081951512229455281ad03de501405380de83df029c8be41ad8bea17ec2548a90832b2a8c0fc819503590786008804b113a1be40818a8b06a611c454841ad83f22a8c55086910fae0e0c54888130b0227a44d180a70c8906562fa84a9152217ec552889d22d22a84541858107ee0eeca184183952622d445d8aa115121f5c17c8383102629ec4ef8933052a104c541414980c6004417f82f50292060c0ca876315f622ec59e4195956622ec55541838022018c17a814903060bfc00f84d7032a01f455588a5116e057c55f8abb0fae53ec4ef92cd08f2029c52f81ad0bea17ec2548ab0835b0bd43bb845d10f61c34046806123523f320cac0110ec62bec45288b716ae2d4c3eb94fb13be4b3423c8a71032a41e414a8ae6832b17d42fd84a91661060e55e876316a9052603182ff0022052458088a5117622dc5b08195014e060a0cacb430b02040c59b41838292004403182ff160222945b288bb168606b445b8b61070a057c508877708a620644ef89e9259a268c31f819503061cb20d6c5f50c0617ec53b84a9166d065658090790c8a2bb40f783d3079a14020c1c4f3259a26bc40186570fb24e3c4ee850d283a20cc2fb85a310fe0d34468414988ba12cc0a4806305fe06060308af082ff117425a86c8829305240af884900c6015406c801901460264053808d02fa3c3c8bd9311213d05f613d80b31f064c446ad415f80aa018c06c81008293018c06c80a3014e05241ed85008293140421f812882035214040c0b303d10156031801100960364230845d0e3e05743cf879704e212d413286a105fe2c345898af1114a22ec45b873b16322c2458886c7161620ac3eb94fd0cae277c4f389e1259a265c4b784790ce621345338229045e0ed402a8ac480c70574025801100c6020406c810108c211743cf8797096a1a845868149224e444c347912a8293256c22e84610d422c3400f84d7014a026c047814900f605f4139815f21960b0c774417d89a2006484783af1de5057e22e84610d422c3435986550d1e2c2c3f680a91ded05267d68fa30d1e3ec2040c08104e1040622e826501031e7c0ae40638022012c22e80810452018c0808a95292e2a32080c0d900960044031814f14162a8c040877708a6006400f87c116de1c9433885032676029404d849521063b9c9889405220e1cbc8844063810200443bb80d908a6006400f8101029e018403187c116de1c9433885032676029404d90831dce4c44a028571220e4424825806b0e5d018e06c815f00c601840a78081045200443bb817d292e23d411f86db158a05245868b1127b608b412a893b13be1964386942282fb018422e84b31615040606c8011010208a40be8b4d09a2006400f84d7029e2dbc338933b00ba029404d807b020228c20bed49715090206025845d01022a720afc6ab01b211740a78061096a05240598669249a) (q (ReplayFast.packedGroup 6 0x5720cac0ef02aa17b400a8a4502be004400f889b285e112c9bd9405037a06b4261415582be00443fa815511361a0c1ab844a82ab007c26b81a702aa06540d3801102be03bc0d6844b115a1fd4230801908be008c0708211277a0c8c0818343055602cc0f088571c721f4a0f0c1bf0646135c00f807d002249a43e282e4835b00640119312834f057c268801901de25f20cac54d0021060e1af836b089105ee26e8023107a215c0a084c682bf057422385328297117c18e40f988be1ce2077c15d01de004400a845f116603e458e40f38a56421a077c0ef00220fa400a815f02f6060c1c983ef0e0a03cc44d88ad01aa2c8c29582fd02962ca206ac0d50239052e5478ac7155e444459240f3830600441f480ef02be03cc00a84dd27122f6420584112a5e17a45948b230a56052a0c1c01101de03cc1f481831046113a0c1c0ef01e6208c00883e901de03cc0bd84610032117c01189270892244c1af835710b60b1c25f87d310ae55fc0d1417b87d20e442ab87050dd5057e458880481e7004422f815f248e23b407941499466017455240f38c5203bc00883e9002a03cc0ae88b1115a2c8c1868b250a56052c20781490aae280454789e329f1052e43b862909ba135c0a5415f8c5203bc00a801109ba135c955811d158e03cc43b815d116222b4591830d164a14ac80b89df259a05240a5ca690c46079c30190b08293105456f90790bea17ec2548b1a81e7004400a8183165103be00883e9002a134400c820b040e07f40799257262205cc08e8b1d144603bc5348b1d09ba135c43b86230c063c140ae88b100be2c8c295917d237e41b4180902a823b1fd402a40f38022082c00a80f3163a17a40088015125e2c72079c0f30416135c00f81fd00f6004400a84dd08be03bc43b862301f2021e5918a690a56180c0ae8f331fa6111c043912481df005400880ef06460f843fb8683165103be008811d03fa081c0ee801502ba226c4568a3315b203bc5b188f913d6536a08ec2070416117c91382fb01f31fd42f4855281df2ca453c8a330fea0154077837b252103ce00888b102b903b602e8a8e80ab117c2f4855a802b01540768011002a0fbc0d34015802203b4955853f09a2006426b802300e2038c00a865f01f20392076c01101e622c429f814b01da17b41f392a681f7250452540f3803214fc01180ed01d2052c2f680f300aa00445298939167e172c07d903681db052c07980550022057c0a488b1113622b407d8ad1167e2d7c5ad831f06f202f44008def145a27ac1c982070e0a2ae41298407126203b408e4179803e135c03d80e48293052400883e9003e135c0bc8313089d05e60a4801107d200640fe817926224a9a0bcc4d7003e01ec0a483192499052607980550b2200441f48393040e4e240a4844c82bf00440a580f300aa02dc0af80fb88c222c44568ad1167e2d6c3f4858d0a7608a411780fb1691057e00c80230a7e039c103839300220fa4226836902bd0526208840d06ce052c079846108ba2ae4539817b16be2cfc0f386a90292431a0afc019004614fc87780e6829714fc00884dd0032008c459814b07d2082c2f38239032a116c0cf932902f1052e29f80110032008c0a592ab02be038c1b480148297134400c807101e6015429f8011004603a406c81ad116607840a5845d249a01dc2598319161d078622783190b2106b600888b3072608345c24195802222cc1f4820b0bce08e422d81a282bf4aac4598019004651141f1820d01c503ee3f9926681e7004407988b302b903ce02a83030eee00440af86cf0fb6060c6f489e7122a03cc01380fb1fee018412a87fe81f7004402a80f308c208a496c950100c234bc585822f158903ce02a815f0fb6004418180f31bd2279c4e886cf08c203ec29587930e3e0654114848101e600443bb805502be1b3c18187db1bd2279c4e880fb0a561e4c38f826d032a08a462a8487070a53ac386874502ba2114230801f09ae117438191fd00fa4674ab48fc3088e022c84f419586061b3c3ed83850a5653ac3a28de913ce24543bb826d08ba3fdc12884b3086d03ee02a815f0fb60044181840101e6060c6f489e713a224544ef92cd070a1b3c1368461168a06540d681e101f62cf412a874b04ee2d9c3c740fb8eee118422f845d101603ec8fe87d305c62acc414819a83c31ddc26f84d70e8a1dac3c886df05c506b63bb846108be1174a0487030fa620a441e86d115c62acc20194f723f9065602a815f0fb600443bb80f3030637a44f0892313ce24540ae838504da14fc230845d10c21fcc3fb8b3b0e062b2c1179363066a0bdc51389411566292c20691fd04ce0b3a0c1c89b02b9057e079805506061ddc200826d0022007c5a0852b02be226c49086830fe61fdc25f83ed16962b4c11790d5219a11949a68abb1f2a0f9c03a8a752712069a0afc0f3168214ac02a83030eee1004136801108c2117c5b1815d02be202c01386ab030605f49188708804f118422e80270d41060e02a8303080203cc5a08b6302ba0044136852b02be202c230845f0d561b7c5a5817d0fa6217c3fb84bf15a608bc87290df0a82438a0bec46108ba20a441e819b15d62aec201918682bf2d8c20087770022137c23084d70ed6105c5a9874b2256398c8e9918310b61c1c38191d7090e1fcc08b8689056a3ce20a4c7510eae) (ReplayFast.packedGroup 6 0x515a08ecad316c62bac1bb83b7287e03be9858e3e817707741c187d901762d5c5678ae7076e50fc78481df128d02ee3ec838303ba21143578657010e277c4f389e113d64b344cb8923252a19cc50280bb158250a405b811d04fe2b7c9b18a1c8177114c1fb842d08520edc5068ad9106a41e443e85ff0bee5072044c15d0022225c454805f002a118422e8aff16060fc439e82c7045202ec57c8089257a183c57d8ac30cca4f6c4ef89e1135e24cc491875528522aac05b829503422b6c0928403106a0e9a044c0150022009400c824f15120fbc04440bb8022005423087f323de090c377818115110276544808980ba287a031c05f01de018c008846108be022419280ba8113017c0cf812502ba022400a801109ba54bc04e88a9112e2bfc5758b6307ee20d41d3893513fe21fc2fa849301c712a459a409d813a051c6ca81b4813b00540ae8f2309ba017ca978063011202740cf81250022137c230802508be1a0c3e98829053a038c57e8ae916be0fdc1d3893513fe21fc2fa85fb09522cca071c01508c211740718b0315b6100c1d3893513fe21f40b1c7450e9603ae8fe8afa813b00540088af7168222a459f83050c790226031805f002a004426f8025101e05740448dfb0d0623141f8819f0346027409280b715ee2d1439e838307fa053443982c715c620a4114829d074e1d8c49b8b3d124a278ca148087159604ac59d40bb907a03ac3e9409d80be068c05b819f024a018c0ae80891bf6005440780110d06231404e84dd0e7a053443982c72a5e20a411480bb124624d4a14816307ee0e9a0b1c01115820fbc30789ac81770e0c4ff89e1287602ec57783fd10fe17d42fd815f89522b8205dc94513fe00441fb8429085a0edc081815f20f217ec05d8ac882bf2b6406e8b28813b0044341815d002a1374581809d033e049439e814d10e654bc56d882908060e9c49a89ff20f205562fa84a901b10276008846108be21646fa80991b2d0226008805f002a088c06a880f01e60fbc03184df08c2009422f845d011207e45798ac303ce1f6c80b8a6513ce10544e880ef034602dc29d8229058e1c7c42a873d0e820a747918afd118a47fc3e9852b013a0ca43c940ef87e20042044c011002a088c06a880f01e60fbc57b8acb03ca405c53689e113d61054491929515c626ac1db830528ae2cfc11483f10e7a0b1a031c05f002a00443ea87f50fe61fac3fb806304460554079815d10c221740d180b701e207e4077808881e303c45614155802a2bfc0fc8b4082330bec079c30d297a0462031c15d00221fdc3f587f500be006401188610346039c0798063061a52f408c8141968215dc59a41198b1a1e52079c0110fee1fac3fa805f002a2b2c5618ac715a60e0ca1d89eb252a267c08c8aa680c742840088861034602dc42e87eb0fe61f5400a80f315fe2d2c1bb8063066a248c4a2899f157604663fb801900461fd443081a301ce21743f987c30f7613747cd829503aa54ba079c0b70022217443087d501e314ec077c229058d018e33890bc80bf005400880190046018c111821902ba017c3ea87f510c21fcc3f587f72782217417d813f142629145268a55147a02f480090070ce214ea02fc0ef002a018c11182191bf60044341815d09ba118422f802301e629045098a5b01f6216442d87d3029a20a40a085ef02060e0452d84dd09ae1874523858301e217ec2628f052146017c18090c081f7137426b880d261a38142fd8a4681e7057400a8063044608646fd801101e6058c7018321125217ba079c46108be216407940ef82ba00540318223043237ec008846108be292c077816301e705ec3e940ef802a2bdc1da801108c2117c43283ff10b21a0c406880b100e3c8c5a28b2d167a2d041fe83830852251c4f1808716761a0435586ef1032161458440878fb21abc409406382ba021c008846108be21941ff885900c602cc71b80a71c1d021e0438023002213741d881412a6a0054230845f297a03bc3fb9297029a1f4c791873d002103be008892f004613740a08015003203a40778a4114962914523857720260be414a8a3881df0064008892f004603a426e813d0282005409f81b901de03ec0798af315ea15dc2e580bf206503ee5648ac70aee172c819916f02ce3cf2079c3c31dca0be434280bf052a2aba077c019004603a457b8acb01f60f0c7b1856f1dc9038e0fc830501e5021e00a8087098e290452581f90251021e0088015042a4efc26e801909ae008c0438169266e52f449780e90fee1a0c30e89bb01c62b8c57085fb15dd038e00a801101c62bdc1dc8ee505fe183c54940e3802a004406c83b901763b9206ccaf50bf62c0a05dc2ff0c1e02d608c8aa4810f004400a8215277e177c5208a4b016a021c17f82f9060a28dc51c8a53072e096c39e8121188a0dcc3dd8872816b137c01284190539021e0a380110032007c01194bd125e291c522857720263bb407480830fee3e9c341940525ae296a00ac4df004a241c06c815f09a2006407780710022005445989a5089d00560af84d1003203bc0388011002a1124227818306ae216c31e813b025209ec131401582be134400c80ef00e20054008801f09ae055458e8a450bda065459481a7089622c4591852b0a0202d4100853d00f6021a05ac0190046038c95580bb016a05b475141a7888a))) (q (ReplayFast.packedGroup 6 0x2ba429580fd0257040c4978ae10aee2b7a080c05f010a0bc4200815d002a018c22f801108c23c8c42c9315105220f406981f9020214041a3852b12862d7c96690790c621b4a080c01107720edc08081df14a5040602f808505e210040ae801500c6117c00884611e46216498a8829107a034c0fc80890a56040451e812b14360e042168943259a04fe56c813788c21174368887d154e1d143a591fd159d04ae22e81fb213e42ac4a98ec88203017c04282f10802057400a806308be00442308f2310b24c54414883d01a607e404488c5071e42ec114810107de183c0958a370636293409b86c504a248aa080c05f05e210040ae8015010a117c00884611e4621640319315105220f4069852b020624bc16580fda37245e479780072159034e00882f10802057400a88c508be1184791885900c62bdc59f8b4515c6022406980f1159603a41dc8a4b07de183c0c040e98a0203a41a340f1876e26ac28080e99e12250c3bd94ce81a7005457b82f10802004400f84d703ba088c0f6839b01ee292c9a783ef05ba0edc565408580be0bc4200815d002a004400f84d7112a1a0c3f987f701a602145a08b3f15962cec1c1816f13be27ac4d7929513562b8c14a807d06362acc4cf94e503ba088c59e87e10af90216069801100be0bc420086830fe6117c0ae8461002a3c8c42c8063106e49a444a81f9010a03c45928b23163e18041fc83f7155e0a5456f408581a607e4008805f05e2100434187f708be057423080151e462164031883724d2137400c84d7004603a4042861f01fa068ca5e80e681fb137426b861f002a52f410b408581a607e407484d7003e01ec22f805f05e210040ae801108c200547918859112a11740bc8217020209fc8b482d707660c6c12f808505c615b407e410188be117408a857509660b8c07ec54b1f9e020c79740e989ae007c03d80d30022017c17884010d061fdc3f9845f02ba118400a8f2310b2018c41b9269112a137400c802301d2085409e813f05ba13042f78a5314aa293451f839f0c0103c606981f90022017c17884010d061fdc3f987d508be057423080151e462164031883724d2225400c801f0046107407888930e8a4d3407e80e9020204fc16e83a514a629545268a3d065a14aca874101802220dc20e889305e2100400a84d704320b5c1d987e1063503f617884010032008c22e80e503f6039c17d81a1036e12cc66f82e304ca09748bc40f181a6004402f82f108021a0c3fb87f308be057423080151e462164031883724d2225430d80f101fa067c0e780e481fb006401181fb037a2232078c5f50032008c07480f1027e06f40b440f194a629545268a4707061b04300835113dd034e008805f05e2100434187f70fe61f5422f815d08c20054791885900c620dc9348895108a2bdc57e8aff15e62be4561852b0d820df40b7858d29d6277c4f389e90e8a49e44e889a30f261c8404385f5111619140ee81e70c160f2c53280d3241e2902069c2f10802067c0d181cb016e47c4384853b22f2121c8ce408788be1174449942506d229942ba94e715e9018e00a80111e46216a02fc015002211740ae80871e46034c57b8afd0a5604040fa805f0e3e216c3718e4f1b5239148028e4a80bf057400a80871e46034c0808af700c6017c00883ff01fa06d441b88950d0649a457f87d50fee2bcc561858d01e202dc05e827f143d06d601284df02ba00540438f2301a6040457b80fd053a00440fa8afd0a56135c46281b501b6096c41083990ed6076c13d9566836b11740da41018022118422f810081a700540ae80871e46017c00883f101a607d62808ee5014202546cf8efb1d06216c05940d3810e117406981ef01fa2b8c574852b036b3bac0da910281fb004402f801f09ae105407e41ef802a05d4182834e81a700540ae80871e46018c0ee801107ee0edc0f080d310b628ec0a341e180221fcc3f587f7159a2b4c56883050c01034e1db801100be0fc4043815d002a21cc41b88c501a6036c215830515a1034e043801100be0edc06981df95a20fbc30788391459034e008805f07e20e74069924c836b444c8919005224106b6497819585f606520d3c0d501e6065680b881501771f6c563408987fa0fdc57740878022018c02f83f10e7a021c09580bb125e022205dc01f09ae07ec07e408980c6017c00a80190046085c07381a1037209ec6a040878022017c1f8873d058e02240ae88971152018c0ee84df004a006405d84bf049e053443983ef053a20a43b180dd010e260c5504087870606040ca8087030605220cac383169e2a5458f81831bdd037606e8054810f53f40438a9683070ff44ef89eb259a4a5443f80b5885a0bfc05a41819526017451340bb8022017c1f8873d058e08a4044815d112e22a4230845d257a183c05d8b41168a2cec5658b3d07061abc04394b713be0edc4d78ae30eaa0a5455940bb8022183c230845d257a017c1f8873d058e08a4044815d112e22a403181dd002a137426b80bb107a50d40a6829524d2085c31187d511c2047455d8b5316c629d417c87570c06451208ec4d708be137431191f3070603cc40a89df13d64b3494a817b023a267c55f411d87060ff42fd811d11022c843ab8aae82f7267c558411d8bf615244408a710eae297a05dc1dd023a0e0c05d8acd15ca2d3c1db943f251a) (q (ReplayFast.packedGroup 6 0x2d143ee80a9047a046440a89df13d624cc94a80d315c6105414a8a6d156607944cf40d3876e38fa054c0bd02ba00445658085112e2d141fe801909a2012c03883f103c62d043ee83770f7a20a441e8ae3076e034c08c80a913be27844f5893312464a5496983330852049405b81dd0339034e00a801100aa035405b822325b502160ae80f106ee004400c84d1009601c41f88b3f060a034c57183f7076e3c24280878528222d043f5889510e602145a240d382ba03c4008801909a2012c03883f1002a20f420a931514da079407440bd83f2004400c84d1009601c41f8815d01e202f441b8895112e08f443980d306ee03a407783f7076e10a428089470a56278c5ad81a7032903be008801909a2012c03883f102ba03c441b88730faa044c11e8897112a07e40f78aeb15d22b7c57281190a5650ec360860113d253ac1fc89a30e8a2aa432285f522d503a6008889700321344025807107e2007c26b839d280e10540f793e102e601ec15482a31ffa41fc1978d8081a700440f083fb07ee298420a8ac0817b07e4025801101a602f43de8829107a022408e80e916ea038c05489df13d64b3494a842901de0edc56c887f298a17d42fd8a6109522b22077caef10fe17d430185fb02be298a074c0e90022034c08e80bd107a022441481f900321344025807107e2078c07e8377020207bc18283b716be03bc214410186ee004400c84d100e20fc40f1808903f2118422e8169085a0edc4a18ae915de4b34080887c81fb2b4450d813f060a5332074c01101a6047405e883d011220a40fc801909a2012c03883f101fa078c0b480e914362a9c09f8381259e267a074c08906ee0edc07492cf028505a6008801909a201c41f886d282872ba457786d1155104fe09f8ad0823b040c49782ca81fb004405e883d0112034c0fc8b7501c603a44a389e3035902a640a901710321f6435580a9159903a6214899f154e0edc55440bd81a60574078801100321344025807107e2005411e811310e64c543ea87eb01d22dd417d81f9017a0a54044842d128e278c40a80e2817b2dd400c802301ce04ac4a3892513c6047440a80fd164a2b4c5a58a2f062e02f49b1900f0ce24062095c42d133e0ff455f411d96ea278c40a898281fb29ec5408aa129a6267a074c0a701d1038e56980e315d503a6069815d01e2134400c804b00e200441f8823d10e61fac17d802301ce005498a8501237203a43cc845d204e46ec8d9917900ee1672074c04b02ba03c400a80110032134403883f1262a034c11e88730fd60bec17f811308c211741388265096a4af458684cf236d034e0ae80f101d2034a078c01100321344025807107e21c7c15e873d00c6051c6dc8a3b0a0103a600884d10032012c038815d03f20fc400a846108ba1ef4414883d011203a446280fd06ee03c40f78ae915de10b44a192cd0da221f455481018e8a1d2c8fe8ae681fb07e45688ad9060a04dc5039295085a0dfc54085f90d1503c60fc8377076e10a428089430a564b345af9079020617ec59940e983f2004400c84d1009601c41f881e301d203c40718ad281e320f404487cd0f8a07e41c181a713be27ac9669295133e10b421482ff01e103a6008801909a2012c03883f103c620f4044882908be2bac560812b15de405c4ef92cd10fe17d42fd91f315c1034e0ae81f900220064268804b00e20fc400a84dd003e135c4398113262a1fac0698ad316c6038c5758415052a01ec3118a75157601d430182f905463eaa071c37716c60edca1f8943259a41e4a6285f50926038c53a40d380221fac3ea87c30f76134400c804b00e203540fc8383023220544ef89eb259a4a544cf80d3011210b421482ff01fa03a456f40fd8f861eec078c3b715022b6455394c503aa2982074c4dd09ae2aa45418ae515de18640ea8add14c6188c29384630c0645f2069c38303f200442688019009601c406a8119102a27ac94a899f08c2117420a8295023a297c95e920105fe29ea042c82901e1017e1e183468097017c008846108ba0214069826d01d21fcc3f5815d0f3a1e9444b804a81d3034c042805f02ba0484008868304da118422e879d0f461e94454868100971a8407481af009503a622e84610f3a1e94350848501d2095425a8265161903a63d287a305e2005422e83cb03ba05fc25a82650d722c64114921481a7021402f80d302ba1e9413840d3810a0c5c02f408580be0bc400a801109ba118422f840102ba3c8c0318859010a4c54414883d01a603f457b8b3f168a2b8c536808901e2079456580e90772040452540fd80461374008805f05e210040ae801500c6117c2308f2310b2021498a883d01a6050c26b862301fa14ac57e8ae914e62d7c3018f0513760edc5298ad1020354bc1f7821681fb1374008805f05e210040ae801500c6117c2308f2310b2021498a883d01a6135c311850100be00540088103125e03f4165812b01d60ee41db81010aee2b1c1f78a448203291c1f78ac881d72bd42bb8af281a7004402f82f10802057400a806308be11847918859010a4c5441e8829118a1fac22e80d302022bf45818adb0a56100c0b486ab033640749048aab0e8a03aa07ec2f301f905a65818afd08c2009c3408afb28d62be2080c05f010a0bc4200815d002a018c22f801108c23c8c42c9315105220f406981f90202) (ReplayFast.packedGroup 6 0x18c216894713c6204c3ed814b16410176026804b0706008c0088899115e009c5ab830507fa015456787f700ba27ac94a842d00c707b40f98a4f07de28aa02ec4612a52204c5a387db0d022c84431892e80ab0e0c9ed941113d60f0c1db9295149e2b9c216841503ca29c2026c0230022226445786ab0d9a009c3ff404b8046004445588af002a2bf457f804b0d561ad436786a2809700540088023115e2bf444c8b03009622ac57f805d08c2117c03187d3107a2b6c02a8a0113c6215c02683a101ea24b2031c0150046004444c8b0311562bfc4578afd0fe61fdc57c8ac302de277c4d792cd00aa2b6c0318afb29ca0a545554063802a008c00888ab15fe22bc57e87f715861fcc57c816f13c2248c3fa8af300c62a2411793632852287c05b80bf01a22902031c011004622bc44c801515fa2c0c4558aff0fee2b0c3f98af902de277c966805515b6137c26b8059052a1dc202ec323064a2b0c56d837d0fba015450089e31bd2204c35586b50d45015641a840308c21174368887d02c62aaa025c0150046004444c8b03115e2bf426f84d71016125c57d874b1c86012c7388e6d002a00442a0804d925e2bca025c0150046004444c8b03115e2bf44058afb0e96203457a84d709be125c4558aff0bc62bcc2bd8e6c80470054008802302ba012c454805515fd012e008804b02ba215c42f804d002a008c57b84610032117c57e8f230a561f4c719819705e20ffc05993111b9e02446fd4055802a008c0ae80110096215c42f8af709ba118422f84d70242225c3e9880d261a2bd406c809c809b012c008886302b9008e025801109a2118400c845f02ba219c42f885710c6013402a86830fa6008c2f4807100ba02140318f091b42389400380991dc9018e26e84d7261a201c40685bd00c6021c1e18ac915a601ec04ec5811cd1021e52a8a3d14b6291c1c187dd0bf61604134408589ba135c986880d1c0a37dc031807b078603ec52d407b95b217ec564406395960f0c525405d83da07e4525405580960044433801908020bc451d83ff0a024c446ca4023809617b40ae8055009a004426e84d7101a0dc41b5880710124c3402e802315962c745a28b2d16820ddc80b854913be29b4499841503f62b8c0eb83b70365008e00a815d1e462024403880d00aa013402585bd002207e40118383034e27a44f589a3252a1904323852700c62ce40bd8b0707fa186405a406383f2267c2fd85fd157e2c6453c8619082a2a9404482ff0859008e26e84d7261a2024403836b101a008c5b18b3501c617ec20a83dd28e6381202ec807101a03cc0a0830c80ab015402e880d100e276402a84dd09ae4c3400c8023009a039c00a82230096004443184d11c0237847348e6b1c72085ca28941709de06946d793091bd9017602a801504460044025885710be219c26e846108be1f4c2008dfb05e228eca2881f480ab0134025801110be006422f80230bd221aa026c0110096215c42f8867002a118422f83230fa620341af88070f560134111834300aa17a410c8e0080ab201c40683430bda0624700404d89ba13441f792b0809700442688019009601c402683230fee0fbc307868302920134008801909a2012c03883ef0c1e0604008801909a2012c03883f1009a1fdc0ae805501e20c8c341814d01120fbc00a82230c1e0374031805d01d9018e50e8a1705fe0dfc2168943259a531483c8a150bea17ec2548a2480bb004400c84d1009601c41f8804d0fee057402a80f110e620a4191868307de0054111860f0702060ca1d805d0022013419187f70d06134400c804b00e20fbc08e80150446183c1f88aa103c611fc54d92570a5642b202ac011009a134400c804b00e20fbc00a860f0139013602582b100c617d400a808500220064268804b00e20fc402a8b0300f62bfc41b811315f220245618af710e208f44398897110e2bcc08c87c3202e2bf44ef89e713d214ac4d7927913a2268c322863f0446079c2e385bf14ca186c57a853125d2158c026808701522bc4231917881532bf457c8aff0d821e4c5328a0f003e135c24391bb0a1a259c4ae84770d1a539455581d5096d021e00a80db03aa05d2031c45f08ba15b400a808500321344025801100e20fc402a8b03106e044c57c807b15fe018c438889715fa1b0457b852b10e61f0c11e8af310122b0c57a80bd13be279c4f4927913a2233404394e70e8a29943c880db02ea075411180cf143d018e00a80851586004400c84d1009601c41f88055160601ec57f837d106e044c57c8af70e3e1cf457e852b02ba1b04a94806313ce0d844e888930e8a1e3203dc8370fd621ba02ac015010a2bdc00884dd09ae21dc03d873d02ba217446281030c3a036402a407b90ee0054042807b15b62b0c57b801100321344025807107e2137426b80a91402278c081861d15ea036405e87bd00aa1d7c57f4055802a2bdc008801909a2012c03883f103c62bf429580e900aa035492b8223216103a600a8af701d646d205ec011002a08f443980eb0fd6405c57f40a9906a100c43b94c510fe0554532407b802a2bdc008801909a2012c03883f109ba007c26b883d082a0a54089807b14ca2aac57c81e700ea1cdc0b984c11606188c15482b10c063f147f686711f310216008801909a2012c03883f1017a2b2c1bb815d01e202140f188971682))))) (q (q (q (ReplayFast.packedGroup 6 0x12c15180a72109012e04d8ec6804f05c4a83402589b201fa011c4f31705007e884801981663eaa001c0cb0006031200ad3e52496275a008c15d0022008c45788ab004a009c3fb805f002a0c8c025801f0706135c26f88990d1a1dac23084530032117c02683fd00b2109c21683b503da07cc042807b0fb6204c4ef89e7259a274402a874b10fa2204a75878f105220d441885230a4a027c3e9812f1b7a1c7c43993dd1be10156216805500b9017e34684610d5611f442082450d0d01664a192cd128e278c02583fd003e0e0c0128011004622bc40987b10fb621f43a580f8802b009c0088023115e0054043404d804e012c00f83830046004444c88af16be0c14026805913d64a5421681ed03e6296c1f78a3280b3007c0128023002222644578b5f0d6a012c1c188130fb6052c594404d8022012c011889907f2022414a8abe804f007c012804b0046004444c88af004e2d7c56c86b5060a4f6c4f5929513562bbc02683fb14f2105452d81ed00bd01369ed89eb252a26ac5778383282210b41e181e514b6105453c40278022008c457804b004e07bc41a801501b60bc41fe801f07060c140ba8ad104b61f741db83a3126e24d449289e3128a272c199901708520e5c0858a2c804f012c1fe801f070600940088023115e009c02680591402281c4f1929527b610b435a805d80ba2ba202cc04b07fa007c1c1802500460044457845d00b22ba402e842d128e278c14193da80bb07b40f28a53082a29ca02cc01f0fba012c1fe83830022008c45784d709be2264012868d0ed6134400c874b0d6a53ac43e888127b650443da85f513be27ac1e18401135e4a54349842d04aa095c0ee81f303ca027c02c8071142628dc51a8a391b7a075202cc0230022179c329404d8096007c1c180250046004444c88af15a22b0435a804d027e1ec440989eb252a10b40f681e5147a1054530404d8706280450389e3252a204c21687db03da07cc5638a3d0862286a013c04b07fa007c012868d0046004445588af106a01345688027026d01361c18461076e26aca0889470d56210449287f30d0e08a4a2b40278706280450389e3252a26ac213842d15a20ee40f986b5147a286c40984310175007e012804b0046004444c88ab115e2d6c5b183050e960ff40138ad3003e2bac41a94d11355007e0258023002222ac0138ad306ee22645b183fd004a22bc5ad874b060a135c26f868d0ed6118422f801f064a20f414a807d1576095c02687d30fe621045a589a729ca26d494a891d085a024c168404d88ba20347118e431c922cd423882a3054a17746de40278046004444c88ab16c600944578b5b0e96012c18284d709be1a343b5846108be0c8c3fb802715d620f41eb87d306be388c14f94e2804f0ff441a887d140e4a54030837f0c1e2a82012c04b0046004444c88ab115e118422e802516b62d8c5a9830507fa009c3558059105220f40be8aeb0a5201745888ad30dda2a841bf804d00c3109c21683b903e629541f78a2e80b3008c00888ab004a2d4c405846108be016456983230fee1f4a02cc023002222ac0128b531016012c4578b5b060a22645b1846108be017457583250fa60a540128023002222ac3f98b4b009622bc5ad830516a622645b1801509be135c3b88abb00b21d4425f831b154208bc86c405d87fa118422e89ab106a01364a192cd29b221f48bb8aba804b012c0118011113222bc230845d070601345a88b5f004e0ff4355805d15a24f6c4ef89e713d624cc9668915252a0184012832506c62ba4354883529ed00960088023115e2b4444c80270d56202c5af804b09be118422f84d70fa61fcc0698ae903de0a543b88059004901860258023002222644578b5f07fa0054414883d10fa2ba43a289ab00b2036a02ec011004622bc44c80270d56012c5af83fd10160e0c00a846108be117419187f70fa620a441e885715d201744ef89eb259a4a5443e80550e8a47f40ba405d90261f6c48d8b2280ab109c21683b903e6294c1f78a2c809b012c0118011113222bc026805d00aa018c048809d00c22b6454083fd01522b34a7e860113be07b40f292cd147a298409f8415106a2b02054c6df0b6d0186405809d0122012c008846108be4f6c4f59295135602a43f986df08021f4c41e8add00c22a0a054c09d00c6024402593db13d64a544f389150fba0e0c01180111132118422e802523fa0a543a2808929d602942164025804a0064405804b0046004444c88af002a137c268846108be135c22e8771063604ac354814703ca094442c885b1f360a74038841514ba29bc1178276813b018c048880b0046004444c88af09be118422f84d700b21bb437087450ee2100442c804b07060a541848ee5013a2b3456287d916d902761c187dd076e53ac2948adc81230c1402540638022008c457801500c6021e30780da80c7008c00888990096202c3fb846108be0c8c3e9883d01120e0c03189df13d64b3494a842d10161fdc230845f06461f4c41e8089105211740f681f303ca021c1f78a330da221f48bb8a18810f20a452d8a13146a1b441c680f7107628e2042c5e512f2284a03dc0150022046c1f780b880c7004440587f708c2117c19187d310ae012c1c1952910261f6c48d8b1f0dbe1b845828061151d0156026804b0706008c008889916ae0c141fe8055159e) (ReplayFast.packedGroup 6 0x15c4923904b201e047c7728151020255a460a4091818e052c06f80b30942062c047803f1f52052427d8b7b0122016a06fc4e90a0a18b406f933b2422069429785712096039c0ac898b02fa4caa06fc0b3006212840478fa701be14ba0a5c0c709d212cc07c819102964414880910702ce257c2b0864f2ad234dc99d93d322d9052e27480b30316052c047803d1f4e3d84318856120a5064607c84e903224414880895f2ad2040499d41918166052c047804903223e9a0bec70d02f9062e988825882fb040488740f9833a1eda063c2ad22064484252803109de3b9406f9123248e0aa480890cd28ba1514197810d16de002e4aa823711de002c06340df8b4221240d940af800209ec31a4033806602ba050c7791c29003e8f48eec8003003ca5280a7001e037c0538001036a06340079185290e15c4154924720c2437c811826f023e14040a8832f0202559c5df847b17b5003e05380b303d202cc007811c802b1c3400a400f8166003c00080b3249a0aa492384ef023e14040468f651f2a3f3c197867104de12940be40818a164f8c7df400f811a3f6a000c001294a000404040098a32564a000c0a700020aa407c800f22f600040ca90df0142037c2b8906100d61aac27985a1230a38cc71b8e311c6a04048c195670e1a062c288800922e6199c337851b275e484402992c105c206fc8b092ff06ea207c9058629138e21dc43c88bf108a507422c884b16b1062e38684f32a2a45e2080c571055a040207cc00f290d028614581230359003e05980f9016604740ca800f011a00c42d080b31f9e12942a0862b02b6212471d400f832a168427780b3000202347ed8f9504de19c400781c1036e1a6c28c80b31f2a19c401885a109de1c6c3b580a10a02062c21f8fcf094a1504315817d02b60cac42281ae814302cc7ca80a11f9d07067ca826f0516048c7ea8787199106de0598f951f9a123c919894f24423efc7e741b38a8218ac0ad412f89164cf2050c54127ca26440d34095918e104445e400183660004050812e800306cc3c481950166028404a917100023a2a0dac1b3014209ec09741ada2fe437c3c381ac836709ec04c8f0e83574f4c0d54017802e24aa0d7c3f3265a558a0d6c66b2459003e7ca800f1fb1069e2d084f30c5621242e9400f8a2200263be826f005e003c004411f8c9e063c21f88670bbe0864463839b023d002690f93e7001226f20cac195034e06b40478faa835b01cc00f41a7814e06568be80b30329068e07392af0bb1024628c80170121050604d81408343069423a41938136064a0cfc6991981067624487a68337066c04c82b11e71066e053810303360a94895419b82060a9404d82b11ded06567e9808d2249064e0478e9481c7459c43480e31e1d060e27c84e10b6216bc33c8742809b13cc02641818a1a1d6203ec49d00f9017eac6805e82f713940bd417580d605d201bc4f1006d039e27980e681b3272406c40d786c6035a0bfc79d1c9905f601d8cf882f7129c2e741798ef610920bac45513ed05be034822681af0db406b413f827e450478f4169809642aa0a0c1411e3d059e88286312211058e2569537047634820afc0a702bd05560aa8500806f00dc8f1416182c233d468e416182c20f141df8cf682c333b41dd8cee82bf026479d415d81360582078c0f10a0105560aa8f3102d63a8a0aac16d02ce40a2078cce501e23cc2071c4eb01c5053604d84048297029c1354149814e023c7c8412b82d604aa0a3c7351d21050e0478e848283029c774413f8136023c7434063893a018a09cc3651d2d040e0818137854a048208ec0fb023a3e92097c0a71dcd04ae2a3803913e1040e157812b0a420ba409c807f03721cfc081412d825e029c096412f9b5a0264709412d81363672095c2a5290504a62d389f0824b086c7df41218562046a08ec0a31f05046e09480a30c7904660538f608217029c04d8e9e82070abc080c2e913524ea426089c081fb01cc07240fb811a022c84340f99ab6448a07bc08d219903d6aba80f3a0ba3efa078c1591d6903be2a089f081db408489382732199027604e898481d7154438840e99fbe3a5a073c5a713c9038e27284e71e2503760a8812c81b71dfc3c58ef681b314849a692f3003a01440dc81c30599035674593f11e89034e3cd82df00b24eca068cfa70a823ea2067c71b0111032e1ac833c818b1c6c16b9306817f1c2c04440b98c9602e205ec863176a23da05dc12323cd02e628e85ad261a13ec0448719032607047b840b7a8564d3205ac5ad0a3e0212011c84902ca008a054c2df00b1000e1978002813f01ac9f9401180221db204ec01116f9024e0089054812300449a04089802250b2043c011245d021600884e280fb1504970807c801f003c264890f046901f6273896280f700ec47240638a8218dc4f8405f85be148403f934d003a34ec38d829d009e1e6c8f8821d06720c6c41f81cf21ee0a4a025c0630252039404d8bf9269a007416f852100fe4d1402f804b1d8a01ec75f9517129e4884a8f868d05be148438d940b07660a7469d8775059a1e740e7928a80f70a7c0944071854204e2031c063011e029c1518f7a80c70a8c02f871f014e02cc8414061855a04e202fc09b00be43c4094405f8546029c158909080bb00446fc4059901643f202ac5ad281d01360b685b48097)) (q (ReplayFast.packedGroup 6 0xb841728d4503624bfc19b932c8043026c020812d249a100428f81c50c9a07448ba924100424bfc10a8eef00c23bb4259842f0339010615182a5008201c4030840100aa02944e480e90096026c7948ea71ea200c425084e51e8603e4079404b81d2272402580c701ba456c06c813e81bb456c7a78f25127e03647a940c7853e034c06384a122b6267401884e501ba3aa40d98f2b1e8a14ac079c545130d03768ad84e50ef603740a189d30c9e068a063c0d3018d03a64e4804b09ca1154074809b12163d447948ebd01e63d0c07c85a903424bca079c90b1ea23ca475e8f5b00d616a47a18421010103a64e4804b031213948ad80e901e604e409f82df269a4d14176801b009e4db402c8777028504fe272813f1eb23cac7a2878512bd04fe3bd813f1e4224fc7a0413f8a0a1394318895f027d050e0eb8da482733d3c7928db3127e3d4c9a6934505da006c027936c81e7456c4858031094213941258469129e4884079850501ba036409c413f82f63c9a09ccf2b1f7e37f2079c4e5094200c4234894f2442255c4658edd1e9e3c9479f82730f0a140ca2f86d90b0205f2074c0d3053e26748ad890b0942031c06e8f2b03b23b8a06ec4a109ca1dec06e8eb712be3aca06ec77b0e1a139422a806b0b5254ec9ff894f0c6248cc76c40c7a2b6128476e8b7b1ea50156052804122ae077a020c2a30081004627d818d25c643ec32585ad0a3a4c3400880551299010604d80c700e20184200808f01ca3a3c0208e930206037474881c31d161284272903912ea25447dc82b71cfd03760818e8f0f423a5c0f288631d16063c15b863102c23a0a020ce8f03160104748817b0c623a2a020ce8f0942010474a8e8b053e1cd473f8e8701e648ca020ce8f1d161dec3868d8f0942139422a895f23d240e409f8e7912ea25cc4a88e17246639ec0208cbe818f026c06e80c7032603140a640c7818e018206ac545021a119a063c29f283232fa057c4bb0aaa34ca038c2a3013602bc08184ff00e203940578061011e4ab4063818b1d1e035474380f51d1503560818e930c5a05ec0a340c7811e4ab43a2813901aa00c425086370a82056c2d380e91cf502be03080af0286026c05282a5018d077e4e4804a818f3d347678f5b09420b54a988f510c5a16840638ebd03720a8403f8f0909b204ac9d88ea6818f0b54a988f5113923ca4283806b018e3d0a0a1c0af0136037604782a51d2502be14f806122b6128406e80af014a012c0a18ee31e5607840ecd23303be253a0a1d15b0062141c3bd94191db601f476c40dd93920184057ccbf2832064a030c143015e441c0f784fb01ba01840f9405589f6022438b8519031a43ec32592e309aa00442b4805481bb07cc0a180af220e07bc06e9101056244340ec80a509d2012ca51910912be441206ec14303e607bc0579107014a484484181b92946412c158910d03b213a488485a9248e403c05681a5220a12ac81c8975055a23f406e8ee483e7050c99d41ef8286185a098c1311b25050e151814283db00bc016900a8287026c0f6840102863b7c0818f1909d2523406993f11e1a3c5c78a878512be3c420f6c1ed01363b7c1528f1b1e321dec2748f1105aa2724a988f0d12be3c520f6c09b028507963d0864f11ee111c79141d79b66257c6d74161888e193c46188c722d242ec0b041c39d221dfc74a4179815a054419788ea81f33d0c3188f50815f070c05781ed02f2185c07c80a50096562c2b8904b0206443488481e70c5a4f1c4ba898d01cf039c297417983da02bc0e184e70c2e03e4880910f08ae140c052804b0ae2412c03585a705620764886870d12ce05e482c895d138a18a4884953d2a6207142af82c92aca1882057c1c303da02bc0e191050c6e12ac0f2810303da44240f393c712e625ac2d085050a36014c90894a9034a12ec0eb869b293502be8ba80ae83cb070c0f681ef015e4414887857122ea412c884806b132a403c0c284fd221a0ab4772815903c907be0e1861683db070c99d41b18b7a06c4a7941e78eee0002048c777012106d628481b483cb18b4424877b0b7a27cc5288a4914ae22bc32841e380d654520f0c2d52a623d4a0efd2211f7e3d120edc01d00f1075e282862d0c11072e06980d88273211409c41c38546026c0e18143014a3b140e591571e29075640f843683972724786849503aa25d496e81cb08460a8477d41d589ce18b4283852d0ef6072e1528f188387026c78d81430b7a040c27f8070836f2124276867127ca06dc4ab84cb2aa907063cc8000836f13b487493e4836b141c7d841b39d523d148f48f52835f0d1485d833d07121ef447d41ad99022ebc35085d50f922e348d741a39eaa3aac8f48f46833b12742a0824c832b492c7ae41918f5e040c3d6414b8296528203dc48d00f5062e28485051d1d05f6274850309125474a8b411f823e091c8d941678be64e5c34e414b8b2e030a08fc11f0a86151c8bc411fa04e1504811409f9092115c2d3809f119225744c581a2818f18c42b084910842031a06fc039065e07ac064866311de255423540c788ae168482c947b12ba2664239874b0c0d025604a9284800300040a780910002031c000809101be0406052808f1ef5037e843808b1f49031e0599103015f02948414091832a000465780af018e052c06f8091220e059c327818d2676) (q (ReplayFast.packedGroup 6 0x169c2d185a50f720e9a01ac1550069000e0aa80030519002e2de8083001500ce27b803281230ad408e403b805207740724029801600a41518d4e8053033c005c02904d6002c08e40158efa0052005c1f70016129406d400b81b600c40fb924705720ad4106828d02ba04342a2832f057a093c16484ef0ce2002a014c029012200ea08fc245094a0922048c09101e61294113409181221294151808d04890246151949c807700a413d84a501a100a601d924700520ac427d818d055203e4113812d005a0364386919d0ce2211449d92e30eee0a8c000402985624c441548029011a047c151814f02c2092438682c1012224ea164c4ef28b9047e27d818d05524b8c42282a3029e0584124870d2339003e007811e81e3003c0784155801e055208ec00f023903de00780f681db003c07640fb801e03ea0d4c00f03510b060078b6e854f003c6c14297801e53aa14ac00f23ad0a4e0078e5c851f003c728428d801e1402144c00f1b510a1e0078da68507003c79c4281801e36aa13fc00f1e6d09ee0078f2e84ef003c8344271801e42da135c00f1d9109a60078eb484cf003c79d4263801e398a130c00f1ca9097e0078dd084bb003c3c8425b801e43aa12cc00f2335095600791ca84a3003c8ec424f801e42d2126c00f2059092e00791b88493003c8814247801e44aa122c00f2241090e0079122847f003c709423d801e470a11dc00f236508e600791c6846f003c8df4235801e3cca119c00f239d08be00790b0845b003c8da422b801e45f2114c00f22fd089e0078fc28447003c8114221801e45e210ec00f1c65086e0078e368433003c8154217801e40a2108c00f1d45083600790028417003c8084209801e460a103c00f2375081600791cc8407003c8e24201801e476a0ffc00f224907f6007908683f7003c85c41f9801e42ba0fbc00f215907d6007906083e7003c7fc41ef801e3dba0f3c00f20e10796007904683c3003c83641df801e41aa0ecc00f2099075e0079126838f003c8db41c3801e47220dfc00f216506d600791d48367003c8cb41b1801e40920d1c00f21c106860078f1e833b003c8ca4193801e464a0c5c00f222505f60078e4682f7003c8714179801e437a0b8c00f21cd058600790cc82bb003c840415b801e43920a6c00f201905260078ed6828f003c8764143801e382a0a0c00f1dd504fe0078f348273003c6d6412d801e3d9208cc00f1fb104560078f828217003c7e94101801e3f5207cc00f1f2903ce0078fce81d3003c7e840e7801e373a06fc00f1f9903760078e8881b3003c7eb40af801e3f6a03ec00f1f4900ee01d807d015e493414f80d9001e06246d48dad11ee3cea06cc00f01b2193c79d40d9801e3cec0078ed71e6e1c347998745088e1e947878b7308aa48cc8ce894f108a385c4618eb522d24262057d24d001e192c0c494671b5236b405781151e76192c22387a5042a071c43a89fc815f003c0c48cd91e7501f60078f2f249a0a7c0078ea3005a043476b8f0f0a8a399c0078f0f054a003c1978f370aca19c400592328077003c057803b1ab646cc79891c1215e448c27e82b522f6470c87284a300f900ee0079247249a037400792471e5e3cd478784a3054a003c01d924724523cda057c00f015e0bc46ad924d023a35cc3c09311005200fc06c8ccb06920ac40f440af81be003c8918f31057a003c8bd91b32382128c08f91c30cd202bc15a812281bf003c06f80e7210e42cc07482bd216903a6007870d0ef24dfc84f40e785624c4401482a3001e449c88191212252128c91440df801e3bac152800f1dd6003c79a8f2f095e3a8c016810d1d12011c79b80df00ca23544a8923d1e1d037e0078f3504e6037614f8ed681b7003c84f40d9801e4e8a068c00f1e1d033e0078f30819b04340bc40c7801e45ea05fc00f0546440a053c00f2309029600791728137151c0b581b6811f13ec067407d807648a2038c8630c9e17aa031c03d030a4692030c65d0109016e29c921080ab043493a404b8372009c9d88171075a13643b3400f814e003a020d4371995007e3cd8b8e803334ec166400f803e003c923804b011e010403080550166006408c81e723d23e9a02ac2b1001f0104657809b0082003c76a8061055609ea007c041013601540258ef100c208a402d800f0215016e00f809b014a0104760864f00c209ec0258ef11b3a1284200818911ee3bb425d80cd051618c465340558082026c030827b0206007c27c8d9d014a3b0425084010eee036c657815d10c6193c05e9525028a06240c78eaf02163b94056871505564e6c76a86772552037a025c01f00820184025810100ba02ca025c01f009613ec047804100c21284a51818d21f64b8c154853f108a0524972895725e20ac40a7902f233a02fc02d404b811e026c00f804100c23a0402e827a804314742b4869b1e59007e02080610042007caa28100803f007c010804100c2023caa28fa8803f008402080610942012c04782b10166053c00f81e7278e25d44a8923305520522025c02100820184025814f0166023c01880d11f4e4b9431b8955246a01546578fdf01ce3daa02ac0b300b606d43bd807c80970ac4010c04102360104657804101363bbc0108ef11dda16843168041025a49340308031094210042a0806301ea056c0a28141108a48449d781b9037e) (ReplayFast.packedGroup 6 0x1a61578037807600dc1468069010702cc041409b8092027a044c06d049a000c12d40698166031c10480d1049252142b888e309e621240fa89b9137e01ac2d38159246a504c2eb80a50c5645d41154037855600dc0cd8246806f0a3401d8037011201a40ad8149034615c427e849903ca0534180817880d302241468069019e090c0ce857109fa09bc24c804903be033410b406980d2022427e8141034200bc13780d100921264aba854101ea253c4ac8235244223649d3953d00ca09a407885830251022604482b10291022604482b1019d0226044806985620a34108815501a2038c0344089851a13f484d80d10112012c1344089aaea255491a815921ea45d411a4037851a00ec04184a5026605b401b40838132092201dc0f3040e020c01d80890496026c05c828d057209ec0038220817302e414f817a817302e44e481930e1a13dc16a81f12a6209dc098822c811b023413d40b9854609ea04dc1f70546182a01dc03b02f60a7c041403b81060a8c041823b040e09ec044824b0c1607dc38684f500ce0b544e49531032608b487f88db0076049a046c09703ed02261528083810602cc110408381060ac413d408381320912039c1030495002e041800a802306fc9b281fc80170234005801105460912008c27b0017002c0088083050601cc15e808880e701cc044c0110016023412340738546004407d800b00e60a541048283008f001c92640118206004201bc541006d00867df82588023011c0088073054605d2008c08d00420a3407d804701fa041c0088089274e04ac05f884902460a8c0ec4021811a0082044c18509f64b8c04480b9108a1c2c10e82c10285008602380fb057203f40838401011e092411f811f025600c42a080eb27b2253c9108caf0c9a221c21f879921f2059c430818b00421a6c80f4011820e03f402380fb025e023405f828d029e2124091801103ca026c0f94011880200442aa828d02220a8c105414f88020044095412f81fa011c07d808d017e023c095957512aa23bc15183ab04161b9c0ec40eb857212ec075412b8546090a083c08d020d048e2d381590eb9041e07e804701f610040838123274e0ad40ec82490486169c27795750a820afc4aa828d246a378a091c401020e155415f828d02460a7c124811f04160c0408881d882470ad4121408989f60222088c1731fbe21c4aa84107857e0042007c00f036d03f607e8047054605bc0468cae81fb058c25d804705460aa4075c123051603b465480b1a1a608a4335817880eb00ec026d2370099011e0418073249a0344252827f050e0a0414f82d7029248cc4a79221008e04fc39a81a10a1e04bc058834a808f1294919895911b2255c465867105e200c402380fb03ba1aac13984bb024601946548ce30222041c03a80eb01fa1b5c6a48257104e48742238d2881fb164c2c485991a6634e497e8d3e816302c411a40fb80e6047415180fc81ef18cc31c823681d7332c25d90d30246315a055c02f005a3a72045c6390bb502160758084806b16f427a8a0504fd002e01a800b01f500d6041803480d30cbc06a40358546022c135800b810601a400582c301ee49f2005c0f7015601a401a81dd00e6002c0de84a5054e02342d0862b09fa082c09582c5051903de03482b700d2077403982bd001502ae0ee8073010600a2034c0ab03da03dc0c68069011a053a034c07303ba01b40148035054e18ac276854108aa01a438684cd109204f207bc07303ba02ac036802903da150401a818d054e168407b817583d2053a07bc17501ed0a9e04681fe83db06340dec08d0491063615180aa82970ab414640ab80e602ac926856508aa07740398035094a177411a802904fe1684aba870d0b82253a055c08301a100d601a82b1011a02aa09ec2bf051902ae01a80ab0546053a055c035055a01cc0ee803500da00a40f684ed0a2a01a422a870d2aea253c46485a7094a0a3442480ab274e076415a919d03c902ae03981dd006a01b4014828d109207b4276851500d211543869575129e23242cf895511de12942a0814b037a05cc09e80ab031a082c15a919d029906360b5818c82970a3403981dd006a01b401481ed09da145403484550e1a55d44a788c90b4e076415382b5029507b60468249054600d60ee8073010600d20a5c541036e05340f280390295027e279809e8103115c040418d805a50020bac4ef0319012e9a3804a81ab129406a416f8206070205ec64f017901c627c807080bf4a8402f4153806207b206bc35b01ad02f63cf80bc80f71e0403d4035811a00d20a5c70d0a8213b422a851500d2169c0ba8153015a05bc46488f31316052a01ac035053e05020b7c4f302dd030e279884902d617644c5898f11924da400680c2831b115428a80690e1a063201ac035010609aa093c2a1051900ee27a93c4806b020c005d27d007649ec16482bb001649ec01d851500d209fc279870d01a2115425285412aea19c44a78127279e169c01a42c9854a0a3413f870d10920344160c4a523390636a5f93e4806b09a49d382348007150c27a803511be4da408680028017020c005924d029200ec0c682af042204342a1800311de2554aba80d0831b00ec0a4821105020a1c2a1810d04fe0a8438684f302aa0a34001832f109223c49b492f1127a263c39983d1079e1764337866707ee)))) (q (q (ReplayFast.packedGroup 6 0x1407d401b806600140708029003500ce00280e100520392002c08b000a493402a80d90206026c002809f26ca03aa00bc1110065001602a80d9007e0014151811c800b008406184fb002e040c04d80d50cd609cc01080c3051a015c4868005248e039a02bc1030136255c91e80ea807f008401f80c280ab040c06e81c100aa027c04981030136015c39a80ae80af03347df849912ba254491980ea80ab040c0e0809b0eb6015406f402180424934010809f00ae03aa010c2ad01d603e4081809b051a008406f80cd02ca03d202bc08b01f2040c04d80b901e617744679365090e02bc02b80d8804303e4081809b051a022c009809d01aa01f401082a3013d008607c802f002603742d081030042026a04ec013051a022c07c810301360a7c03ec07d0382036406b80ea804304040104093856a0352048c5a101dd01d600e8075026a4eda047c7170d49013e06581ae8027004c02785bd001e023c03e80c50115023e009808b009e004c2de800f0206026c0668fdf01d2023c1468849024603aa047c2f10521013e0098047013e013c00982a50136015600380ea809f004c9264047818600a404780e0803703ac04d8047013d004e8ba958b001e006c97d80132b16147c0e88e290121006eac58187001d004e00981c52b16147c007932322ae006c04982c680370714ac5800f0236004c0c78867087e4e94109824125864cb4929401582c202640a44013802a004c200821d05e202ca009c013023645d496181c50c9a554c28f9240802b046c009801b0a6e562c2a9801524e1006e009811b22ea4b0c0e2864d2aa6147c3e192408027046c0e2864d2aa6562c28f94050036004c0298051009e12cc00789b30b5a3fbc99193210fa251c443b809d00aa0a7c05940558c9a562c0e280a5290a08240688055013208a42ae82490f4a075208dc64d038a4fd4ac5800e82330264068411781320a2208ac30f04cd03be31580ee8123223c0e980908223485c002410b8f8e0a7497b81da820f4efc10a41018c56033207ec099031503ee07080292499024620d807e807f00fc9888090805300a4151807c80531d1401480f98b7a003a014c0a300da00a207ac6390cc1035e334923d0f0e065203bd09b02f9010608b8487008201da00cc52105aa035c4e4922500be01fc00e801881b7025c06d810304fd036e04b8027023502fe3ce82df0a424d3403f90f7009e073413c403b81b6025c06880a3017d002e005803a8007002c0014037801600da079c00b04bd03c600582d081d7002c11340e9801607ba073c00b02590386005811881bf002c08a40dd8016042a06cc00b0201035600580f8819b002c07940c3801603a205cc00b01cd02be00580de813f002c06e409b80160362045c00b015d01f6005807c811309ac3178234810b11b423584f109160682041c097049d003e005800e80f3025c4e4802480df002c03740758036004c070406f8206003a02ac70d0ef2060201ac24703ae38ac0b040018f52000200ac18909f2147c0e285ad030e4b8c987871324ee0d8427c851f0b5a021446e400f801e0ab401b400f806e0054001803b051a03a41138055025a05ac01a80d9001e0ad407c403582d613b406a832f00690156113828d0a8255d44aa9235057a036442481a70246042c0f793a701160452010c16d004100de001803701b9012e2528054806f000c00a803b12e2089a01ac2c301f1005601a800301d200ec1138015025a01f408c84a5056203642ce814a802b00ec00180e9044e150401a807d0232012c08a8639006e07bc36180d9002a03e409e85db2602238a01bc00301d2089c276803b023200d402581150c721504aad899325e201f41588036809701f411380e92aea255c978818528c600de06c93d711c604f407c4035a49a000e01d803700060a8c1478203019e27240ce8901006a012c10b82a5047a0b541509531051a08dc0928032806b067448080cf00ce077c152823d09ee1c340069157046d00362d48080800700dc15180370076000c026803500190136135860b050500d64e48036804f0a0c48081a0804b09c44808168801b003404b8168801b240404b827080070a841528025001a46248ab8155006a000c108823520b60682001c29f0056055404494c111b648840138219000605c2006c02502aa0a948ab828d006a06a4006821104fe0a0c13482350a860434016870d00d6144406140279f7e37940d84021809a5302006c1a9051a0b5414f89c9001a0a5410281470c5601d2006c99d00ce003412a81e103661c3404d400d80ce06a431580212a2a11d438681a5001a079a010c25900ea068a006c02b00ce01fc03c84db003a0a741ce806f11b6486c010800d22a10096178840101c6009421d8083013e06e401383a905b25424149821b22b204e204fc09f290a0824068870d00ce0b544e49531014a5454115409faaea253c16a89c92a6206a404f827f05061c3405c409f88aa019c8ac80210529020e15d8025854a0b544e4953100ee020c0dc80252761020e4ce828d01e206a40419485041203440fa80a50e1a019c04d40838a8200c44f8875d0c56212412a4037806e020c09080b30491020e09080a30166036a034c2b104d500de01b80690106027a05cc2690342078c11a409f81660ab4068408380d2020a010d221133a2324386802104a9) (q (ReplayFast.packedGroup 6 0x540d0803f802e01cc01b4007800e015c03a84f9002a00340204007800e00bc00a934a800f00bc25d803109f2001a017d24700de01d401f803b018e015c11480a90026019c13a8b89005e08ac0fa806b01260aa4104804d005602c42888a9927f500fe03a80a5002b005401f806d004a0ac403dc075007501b600a80a3014100fe0418015807e003c0818075002a00c403682a901a100fe0218015055600c603a8034802b00540c4804300f601d438f803f00963efc4ae8951006214fc820809e806311bc03a848f00624b1c04282890292099c33680bd027d012e009804b013208d203dc01500a700d4021c03d262100d608c8056802b01242378043096a0994015808d006a00540bc822900a613f408c4053817602a200ac049008600d403a810309fa00540718099027e01ec141403580a6015c2768075020600d2021c01308de003c02184b300b602440818651044a01d4110822b0ac2026c69b40a980ea5212050c03b00ea01de0418068800b01dc0024003800603f204fc003022900560018014813b02d40024035800600d204dc1ab0009000600180008127552c0024091800605ba047d3b70009023600180ec81170b9c002408980060ffa041c003027502060018cae80ff507c002405d80ba001203ec483000901e6193800480eb001400180b280e74ea400240678ae20012030c2ed0009017e9a2800480b7148400240598006064202bc00304910156001824480a7000c12140518006082a026c0030f51012e00181fe808f000c0fe404580060762020c003031500ae001828a805301fc0024027839e0012012c0030281008628f80048033146c002401780a60012008c05b0009003625d8007800a146c5f88483275e484429c806080070a940028019000e00340098021001e098400181e1045a0bc42008017005213dc16a89c9053e06cc0b8804909320a841468d9311be235c11984470c9e1e94008831a80330014003800d0026008410280290386272414f81b30daa05c2006c00d0009001e0028007001b011c001802700320092003c0050052005c003804700560bc420084f700ce0294110800d0e1a072c104402b800600a400b827722b207d2014c02929090046002801700560042014c0170106001400b803f0006079c00d824d005208f41498041094a13c417881970056019c0098dd5283e062412a8259133a16a402480810ac21c2c86d82510a7e4e94223864f05aa042c08388fe8083001401f8029002e0bc40cb800306be0d6c1ac81e7047a006c1268027049e004c220818926060954a33820f0b5218a40d2847513920962014c0290082000c0f340418026005c01581571aa600fc0488254805f06a411b85a903bd00a60418016804f025c00bc2a3002e009c09f87a504cd009e00282a500420a0c14f814904fe1b544e481a08043009c00240178546001402380170042009e0018018802f001402381a104f6126402482a504fe000c09c82f10802004c11a8fbf12ca236416a8019053e0a0c0078149005e1b54133813f088e193c18d801184da0a1413e806525ee4dba001c2a300520a8c00180170206004410f8004802f001401582a1051a000c00b804103e20a940138250808301e40024029802e099a013c239036a02841004023a4220012010c0270009007e91d8004800700141788401000615c40698037000a07c4001c029000a000c05b8017003d000e002800300be001200fc267012e07ea00bc00505e21004010804d0082003c32987450a42040c16f879d00b201140398075003e022400b86ab0046493c98a888923e2015c1ba881f00fa231c2b9926910e632cc3ea804b1a5a33ac6be83f904a6097407889191399012e14b8d710af63582011c00504fa01448fb4017800a0134020800f009601cc01180550f3a008400b4023895e008a044c0050a42220c38c877080fb001429089ed0d36207c3818113118d01560028041001e1e7416f805900a9007e0028041001e148416f807f000a073421e82f108020104007879d05be01642908045003e00140268041001e1e74010807300960acc01184af002f523400b407581ee07e4315822e80e7012c026808c8097001417884010082003c3ce82df00b214840228103009a0084329934d291a4bcc9a290f700964f4c0e68057057247c4a278625073212e444188c716fe044c9ab81c70d4a0a62020c04d008200a6005803b054a0a8c0144041800a0bc4200879d05be01642908045016e0134010803b008201cc13d8235021e129403a8573096606842b08b79269a18940254075a91a0012039c005009a02dc01d809700830014081826b0082093a008c03b012e0042026c0050372111c979800302ee193c10a401185e209ac008824e80973fec0024045800a0d741b481c91309008e0df8097027d005e9a28005009a0b7c290804b05e2100402b84430636001416f81030a4209b41c59475269a01fc0228075002e036c12740178046025c10681bf02ba19ac00b81268047033c135813f0112052410880ab0cd6042403288d50046049a02bc0051302261202ac2f1080202fa026c00506ce21b4047817e8097001403b89010152098a023c9c9000900fe039800a80670ba40024029800a01348ac808280434e4c002401b8a8a012a002c0050026008402380e4800b0014152801a800b) (ReplayFast.packedGroup 4 0x52433186f30dba0cbc03e80c924e60212012c5f50562040c01084f9013e009401387bd0cfe0254824881d26ed009e081800309f2009c0149519012900a63e585b12661009e5da8103000613e446388c3104a0d5c1ac8183112606ec2f54025820607aca9580950fda20941ac8395256d0086158800710c6057a002c003020600844318005026e193c04a87cb0f7a16c42ac8070800b00844318003056213e4009809d0c922624002819880430ac404f401f9cea013a00dc05b060d00660518006802f026400340158006088a008c0030421002613a800780ae01d4081800f00ae01d4158802500060144003804500360152003c5b300ae01d41588025012e011c0bb8713010100160138021003e0a6c0144003800a005400380030341001e0028015000e13f403a80a4800f00bc002c005007e1002002c017001200ec03a8019000e00540028715010e004433b808b033d004600b8009007601d400c8011010d005e004803b00de01d2004c037020601d40298007006e004c00b80091cbe4e840818075002a001401a803d030a01fc07f915f00c500de00780430062062400380370102100405e403f80f200f408b403789fa022427e8103006e06240038015000a23dc0af402f802a4d440204007809a0054001802f000e00fa026c02f000e))) (q (ReplayFast.packedGroup 3 0x23a001c005000601ea002c0052842000c0184005800601d40098035248e0ab40338153045605e41108015051a07d40868151065e02b406088e9243648849e58fbf034a008c05240038562005c00280030f3e099a001c00309f20032001c13f0342126c0048049000e002c0518005020613e400180590506004413588631fe61a3c009864f2a4a259413482af05562364146801f029200ac0328151065e04140d6400b805a0042002c2af00320014158804b00ba08ba002c005000e0ac403b864f02bd00160108025000a0a34158810309f2005c1338289002209ac06880bd2a4a00e4005814504d2151405682ab03d6) (q (ReplayFast.packedGroup 1 0x6001806f0012000403a800700f6001408c400980060024007400580ce017c002809300c200cca0382ad003608c2004c09100ea029a002c073003a) (ReplayFast.packedGroup 0 0x19002e0004009806900f5)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37974 : (runProg 6 (evenMask 217) (s37974,get4 s37974 0) p37974).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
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
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3898 := (m.poolC true [11] [4, 32] 0 1 (by decide))
  have Z3910 := (m.poolC true [19] [4, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [25] [4, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [4, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [4, 32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4279 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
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
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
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
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [24, 58] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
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
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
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
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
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
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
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
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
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
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h4 h8 h64 h68 h85 h86 h98 h104 h108
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u21 := (R u85 Z1042 85)
  have u22 := (R u86 Z1095 86)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s37974 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u57 (R u27 Z3012 27) 57),(R Z7192 u98 98),(R u1 Z4 1)⟩,⟨Z809,Z3883,Z809,Z809⟩,⟨(R u27 Z1565 27),Z5161,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2391,(R Z6324 u108 108),Z2391,Z2391⟩⟩,⟨⟨(R Z352 u69 69),(R Z3236 u64 64),(R Z7403 u104 104),(R Z352 u69 69)⟩,⟨Z1028,Z4264,Z1028,Z1028⟩,⟨Z1813,Z5347,Z1813,Z1813⟩,⟨(R Z2588 u98 98),Z6889,(R Z2588 u98 98),(R Z2588 u98 98)⟩⟩,⟨⟨(R u91 Z555 91),Z3446,(R Z7643 u98 98),(R u91 Z555 91)⟩,⟨Z1219,Z4548,Z1219,Z1219⟩,⟨Z1958,Z5674,Z1958,Z1958⟩,⟨Z2694,(R Z6985 u108 108),Z2694,Z2694⟩⟩,⟨⟨Z706,Z3718,(R (R Z7745 u98 98) u104 104),Z706⟩,⟨(R u27 Z1400 27),Z5020,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2229,Z5853,Z2229,Z2229⟩,⟨Z2866,Z7073,Z2866,Z2866⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3100,Z7242,(R u65 Z31 65)⟩,⟨(R u85 (R u65 Z862 65) 85),Z4084,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1620,Z5181,Z1620,Z1620⟩,⟨Z2431,Z6486,Z2431,Z2431⟩⟩,⟨⟨(R u8 Z369 8),Z3297,(R (R Z7446 u98 98) u108 108),(R u8 Z369 8)⟩,⟨(R u86 (R u85 Z1123 85) 86),Z4304,(R u86 (R u85 Z1123 85) 86),(R u86 (R u85 Z1123 85) 86)⟩,⟨(R u4 Z1831 4),Z5370,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2641,Z6906,Z2641,Z2641⟩⟩,⟨⟨(R (R Z616 u68 68) u108 108),Z3563,(R (R Z7660 u104 104) u108 108),(R (R Z616 u68 68) u108 108)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4604,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z2000 101),Z5695,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2754,(R Z7002 u108 108),Z2754,Z2754⟩⟩,⟨⟨Z722,Z3760,(R Z7778 u108 108),Z722⟩,⟨(R Z1468 u21 21),Z5067,(R Z1468 u21 21),(R Z1468 u21 21)⟩,⟨(R u37 Z2278 37),Z6060,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z2898,(R Z7108 u98 98),Z2898,Z2898⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u121 Z3150 121),(R Z7300 u108 108),(R u65 Z69 65)⟩,⟨(R u86 Z921 86),Z4148,(R u86 Z921 86),(R u86 Z921 86)⟩,⟨Z1649,Z5205,Z1649,Z1649⟩,⟨(R Z2458 u64 64),(R Z6560 u98 98),(R Z2458 u64 64),(R Z2458 u64 64)⟩⟩,⟨⟨Z480,Z3313,Z7474,Z480⟩,⟨(R u86 Z1139 86),Z4424,(R u86 Z1139 86),(R u86 Z1139 86)⟩,⟨(R u37 Z1878 37),Z5394,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2658,Z6934,Z2658,Z2658⟩⟩,⟨⟨(R Z669 u69 69),Z3613,Z7676,(R Z669 u69 69)⟩,⟨Z1356,Z4664,Z1356,Z1356⟩,⟨Z2128,Z5771,Z2128,Z2128⟩,⟨(R u86 Z2797 86),(R Z7018 u108 108),(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨Z757,Z3816,(R Z7804 u104 104),Z757⟩,⟨Z1510,Z5085,Z1510,Z1510⟩,⟨Z2332,Z6110,Z2332,Z2332⟩,⟨(R u121 Z2933 121),Z7126,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z160 4) 8),Z3197,(R (R Z7354 u98 98) u104 104),(R u8 (R u4 Z160 4) 8)⟩,⟨(R u91 Z973 91),Z4204,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5283,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2537,(R Z6622 u104 104),Z2537,Z2537⟩⟩,⟨⟨Z506,Z3376,(R Z7531 u104 104),Z506⟩,⟨(R u85 Z1186 85),Z4484,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u101 Z1901 101),Z5543,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2677,Z6956,Z2677,Z2677⟩⟩,⟨⟨Z685,Z3647,(R (R Z7705 u104 104) u108 108),Z685⟩,⟨(R u91 Z1383 91),Z4724,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2175,Z5798,Z2175,Z2175⟩,⟨Z2837,Z7041,Z2837,Z2837⟩⟩,⟨⟨(R u8 Z782 8),Z3859,(R (R Z7826 u64 64) u108 108),(R u8 Z782 8)⟩,⟨Z1538,Z5132,Z1538,Z1538⟩,⟨Z2365,(R Z6208 u108 108),Z2365,Z2365⟩,⟨(R u57 Z2952 57),(R Z7154 u108 108),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R u121 (R u91 Z3038 91) 121),Z7203,(R u1 Z13 1)⟩,⟨Z816,Z3898,Z816,Z816⟩,⟨(R u27 Z1572 27),Z5165,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2404,Z6366,Z2404,Z2404⟩⟩,⟨⟨(R u8 Z357 8),Z3246,(R Z7427 u108 108),(R u8 Z357 8)⟩,⟨Z1037,Z4272,Z1037,Z1037⟩,⟨Z1819,Z5352,Z1819,Z1819⟩,⟨(R Z2592 u98 98),(R Z6893 u104 104),(R Z2592 u98 98),(R Z2592 u98 98)⟩⟩,⟨⟨(R u4 Z576 4),Z3463,(R Z7647 u98 98),(R u4 Z576 4)⟩,⟨(R u86 Z1228 86),Z4564,(R u86 Z1228 86),(R u86 Z1228 86)⟩,⟨(R u37 Z1962 37),Z5678,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2699,Z6989,Z2699,Z2699⟩⟩,⟨⟨Z710,Z3739,(R (R Z7751 u98 98) u108 108),Z710⟩,⟨(R u91 Z1421 91),Z5029,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2233,Z5863,Z2233,Z2233⟩,⟨Z2875,Z7078,Z2875,Z2875⟩⟩⟩,⟨⟨⟨Z35,Z3105,(R Z7266 u104 104),Z35⟩,⟨Z883,Z4100,Z883,Z883⟩,⟨(R Z1629 u64 64),Z5185,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨Z2435,(R Z6502 u104 104),Z2435,Z2435⟩⟩,⟨⟨(R u8 Z373 8),Z3301,(R (R Z7452 u64 64) u98 98),(R u8 Z373 8)⟩,⟨(R u86 (R u85 Z1127 85) 86),Z4376,(R u86 (R u85 Z1127 85) 86),(R u86 (R u85 Z1127 85) 86)⟩,⟨Z1835,Z5376,Z1835,Z1835⟩,⟨Z2646,Z6915,Z2646,Z2646⟩⟩,⟨⟨Z622,Z3569,(R Z7664 u104 104),Z622⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4620,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u8 Z2030 8),Z5711,(R u8 Z2030 8),(R u8 Z2030 8)⟩,⟨Z2765,Z7006,Z2765,Z2765⟩⟩,⟨⟨Z728,Z3776,Z7789,Z728⟩,⟨Z1476,Z5071,Z1476,Z1476⟩,⟨(R u37 Z2291 37),(R Z6070 u104 104),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R Z2908 u104 104),Z7112,(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3178,Z7332,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u86 Z927 86),Z4163,(R u86 Z927 86),(R u86 Z927 86)⟩,⟨Z1653,Z5250,Z1653,Z1653⟩,⟨Z2464,Z6596,Z2464,Z2464⟩⟩,⟨⟨Z484,Z3317,(R Z7502 u98 98),Z484⟩,⟨Z1148,Z4440,Z1148,Z1148⟩,⟨(R u37 Z1883 37),Z5404,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2662,(R Z6938 u104 104),Z2662,Z2662⟩⟩,⟨⟨Z673,Z3617,Z7683,Z673⟩,⟨(R u27 Z1364 27),Z4680,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2140,Z5776,Z2140,Z2140⟩,⟨Z2808,Z7022,Z2808,Z2808⟩⟩,⟨⟨Z761,Z3823,(R Z7808 u104 104),Z761⟩,⟨Z1519,Z5105,Z1519,Z1519⟩,⟨Z2341,Z6122,Z2341,Z2341⟩,⟨(R u121 Z2939 121),(R Z7134 u98 98),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3201,(R (R Z7370 u104 104) u108 108),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u91 Z982 91),Z4220,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1735,Z5301,Z1735,Z1735⟩,⟨Z2553,(R Z6636 u108 108),Z2553,Z2553⟩⟩,⟨⟨Z510,Z3412,(R Z7542 u104 104),Z510⟩,⟨(R u85 Z1190 85),Z4500,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u37 Z1908 37),Z5550,(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨Z2681,Z6973,Z2681,Z2681⟩⟩,⟨⟨Z689,Z3663,(R Z7709 u104 104),Z689⟩,⟨(R u91 Z1388 91),Z4939,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2207,Z5812,Z2207,Z2207⟩,⟨Z2850,Z7051,Z2850,Z2850⟩⟩,⟨⟨Z787,Z3863,Z7849,Z787⟩,⟨Z1542,Z5136,Z1542,Z1542⟩,⟨Z2374,Z6252,Z2374,Z2374⟩,⟨(R u57 Z2956 57),Z7161,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3073 u64 64),(R Z7230 u104 104),(R u1 Z18 1)⟩,⟨(R Z825 u72 72),Z3966,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u91 Z1586 91),Z5172,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2414,(R Z6462 u104 104),Z2414,Z2414⟩⟩,⟨⟨(R u8 Z361 8),Z3260,Z7431,(R u8 Z361 8)⟩,⟨(R Z1041 u68 68),Z4284,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨Z1823,Z5357,Z1823,Z1823⟩,⟨Z2615,Z6897,Z2615,Z2615⟩⟩,⟨⟨(R u4 Z585 4),Z3509,(R (R Z7651 u64 64) u98 98),(R u4 Z585 4)⟩,⟨Z1234,Z4580,Z1234,Z1234⟩,⟨(R u37 Z1972 37),Z5684,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u101 Z2732 101),(R (R Z6994 u98 98) u108 108),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z714,Z3746,(R Z7764 u98 98),Z714⟩,⟨(R u91 Z1425 91),Z5057,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2237,Z6038,Z2237,Z2237⟩,⟨(R Z2884 u64 64),Z7083,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R u57 Z3116 57),(R (R Z7271 u64 64) u104 104),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z904 u22 22),Z4116,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1640,Z5189,Z1640,Z1640⟩,⟨Z2440,(R (R Z6537 u98 98) u104 104),Z2440,Z2440⟩⟩,⟨⟨(R u65 Z443 65),Z3305,(R Z7463 u104 104),(R u65 Z443 65)⟩,⟨(R u86 (R u85 Z1131 85) 86),Z4392,(R u86 (R u85 Z1131 85) 86),(R u86 (R u85 Z1131 85) 86)⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),Z5381,(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨Z2650,Z6921,Z2650,Z2650⟩⟩,⟨⟨Z643,Z3579,(R Z7668 u108 108),Z643⟩,⟨Z1329,Z4632,Z1329,Z1329⟩,⟨(R u57 Z2067 57),Z5754,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R Z2777 u22 22),(R Z7010 u104 104),(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨Z747,Z3786,(R Z7795 u64 64),Z747⟩,⟨(R u85 Z1493 85),Z5076,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R u101 Z2310 101),Z6080,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 Z2915 57),Z7116,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3182 u64 64),Z7337,(R u65 Z126 65)⟩,⟨Z936,Z4175,Z936,Z936⟩,⟨Z1658,Z5256,Z1658,Z1658⟩,⟨(R (R Z2482 u104 104) u108 108),(R Z6608 u104 104),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩⟩,⟨⟨Z495,Z3341,Z7506,Z495⟩,⟨Z1173,Z4456,Z1173,Z1173⟩,⟨(R u101 Z1890 101),Z5412,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2666,Z6944,Z2666,Z2666⟩⟩,⟨⟨Z677,Z3633,(R (R Z7689 u98 98) u104 104),Z677⟩,⟨(R u27 Z1372 27),Z4696,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2162,Z5782,Z2162,Z2162⟩,⟨Z2815,Z7028,Z2815,Z2815⟩⟩,⟨⟨Z768,Z3829,(R Z7812 u104 104),Z768⟩,⟨(R Z1526 u22 22),Z5111,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨Z2348,(R Z6140 u104 104),Z2348,Z2348⟩,⟨(R u121 Z2944 121),(R Z7146 u104 104),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),Z3208,(R Z7374 u104 104),(R (R Z295 u69 69) u72 72)⟩,⟨Z1002,Z4236,Z1002,Z1002⟩,⟨Z1773,Z5311,Z1773,Z1773⟩,⟨Z2560,Z6668,Z2560,Z2560⟩⟩,⟨⟨(R u27 Z522 27),Z3418,(R Z7563 u64 64),(R u27 Z522 27)⟩,⟨Z1201,Z4516,Z1201,Z1201⟩,⟨(R u37 Z1912 37),Z5611,(R u37 Z1912 37),(R u37 Z1912 37)⟩,⟨Z2686,Z6977,Z2686,Z2686⟩⟩,⟨⟨Z698,Z3670,Z7727,Z698⟩,⟨(R u91 Z1392 91),Z4943,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2220 u108 108),Z5819,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨Z2856,(R Z7061 u108 108),Z2856,Z2856⟩⟩,⟨⟨Z793,Z3873,Z793,Z793⟩,⟨(R u86 Z1546 86),Z5151,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨Z2379,Z6288,Z2379,Z2379⟩,⟨(R u121 Z2976 121),Z7170,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3077 u64 64),Z7235,(R u65 Z23 65)⟩,⟨(R Z829 u72 72),Z4068,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u91 Z1596 91),Z5176,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2421,Z6470,Z2421,Z2421⟩⟩,⟨⟨(R u8 (R u4 Z365 4) 8),Z3293,(R Z7436 u104 104),(R u8 (R u4 Z365 4) 8)⟩,⟨(R u86 (R u85 Z1077 85) 86),Z4299,(R u86 (R u85 Z1077 85) 86),(R u86 (R u85 Z1077 85) 86)⟩,⟨(R u4 Z1827 4),Z5362,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2623,Z6901,Z2623,Z2623⟩⟩,⟨⟨(R Z612 u68 68),Z3536,Z7655,(R Z612 u68 68)⟩,⟨(R u86 Z1242 86),Z4588,(R u86 Z1242 86),(R u86 Z1242 86)⟩,⟨(R u101 Z1996 101),Z5689,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u101 Z2740 101),(R Z6998 u98 98),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z718,Z3752,(R Z7772 u104 104),Z718⟩,⟨(R u91 Z1429 91),Z5063,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2242,Z6046,Z2242,Z2242⟩,⟨Z2890,Z7090,Z2890,Z2890⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u121 Z3136 121),Z7287,(R u1 Z44 1)⟩,⟨(R Z909 u22 22),Z4136,(R Z909 u22 22),(R Z909 u22 22)⟩,⟨Z1644,Z5196,Z1644,Z1644⟩,⟨Z2448,(R (R Z6544 u98 98) u108 108),Z2448,Z2448⟩⟩,⟨⟨Z471,Z3309,(R (R Z7467 u64 64) u104 104),Z471⟩,⟨(R u86 Z1135 86),Z4408,(R u86 Z1135 86),(R u86 Z1135 86)⟩,⟨(R (R (R Z1869 u68 68) u104 104) u108 108),Z5387,(R (R (R Z1869 u68 68) u104 104) u108 108),(R (R (R Z1869 u68 68) u104 104) u108 108)⟩,⟨Z2654,Z6926,Z2654,Z2654⟩⟩,⟨⟨Z660,Z3596,(R (R Z7672 u64 64) u108 108),Z660⟩,⟨Z1347,Z4648,Z1347,Z1347⟩,⟨(R u121 Z2102 121),Z5762,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2790,(R Z7014 u104 104),Z2790,Z2790⟩⟩,⟨⟨Z752,Z3810,(R (R Z7800 u104 104) u108 108),Z752⟩,⟨Z1503,Z5081,Z1503,Z1503⟩,⟨(R u101 Z2320 101),Z6090,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 Z2929 57),(R Z7120 u104 104),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3188,Z7341,(R Z139 u68 68)⟩,⟨(R u91 Z964 91),Z4184,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5273,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u57 Z2499 57),(R Z6616 u104 104),(R u57 Z2499 57),(R u57 Z2499 57)⟩⟩,⟨⟨Z500,Z3359,Z7510,Z500⟩,⟨Z1180,Z4468,Z1180,Z1180⟩,⟨(R u101 Z1895 101),Z5511,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2673,(R Z6952 u108 108),Z2673,Z2673⟩⟩,⟨⟨Z681,Z3641,Z7700,Z681⟩,⟨(R u91 Z1379 91),Z4711,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R (R Z2167 u98 98) u108 108),Z5788,(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨Z2827,Z7032,Z2827,Z2827⟩⟩,⟨⟨Z775,Z3835,(R (R Z7816 u64 64) u104 104),Z775⟩,⟨(R u86 Z1534 86),Z5121,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨Z2354,(R Z6166 u64 64),Z2354,Z2354⟩,⟨(R u57 Z2948 57),(R Z7150 u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨(R (R Z347 u69 69) u72 72),Z3225,(R Z7378 u108 108),(R (R Z347 u69 69) u72 72)⟩,⟨Z1016,Z4252,Z1016,Z1016⟩,⟨Z1799,Z5341,Z1799,Z1799⟩,⟨Z2574,Z6884,Z2574,Z2574⟩⟩,⟨⟨(R u91 Z546 91),Z3439,Z7639,(R u91 Z546 91)⟩,⟨(R u8 Z1209 8),Z4532,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u101 Z1939 101),Z5666,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2690,(R Z6981 u64 64),Z2690,Z2690⟩⟩,⟨⟨Z702,Z3692,(R (R (R Z7741 u98 98) u104 104) u108 108),Z702⟩,⟨(R u27 Z1396 27),Z5013,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2225,Z5841,Z2225,Z2225⟩,⟨Z2860,Z7068,Z2860,Z2860⟩⟩,⟨⟨(R u8 Z797 8),Z3879,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨(R u27 Z1558 27),Z5155,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2386,(R Z6317 u104 104),Z2386,Z2386⟩,⟨(R u121 Z2980 121),(R Z7180 u104 104),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u57 (R u27 Z3014 27) 57),(R Z7194 u104 104),(R u1 Z5 1)⟩,⟨Z810,Z3884,Z810,Z810⟩,⟨(R u27 Z1566 27),Z5162,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2392,Z6328,Z2392,Z2392⟩⟩,⟨⟨(R u8 (R u4 Z354 4) 8),Z3239,(R Z7424 u98 98),(R u8 (R u4 Z354 4) 8)⟩,⟨Z1030,Z4268,Z1030,Z1030⟩,⟨Z1814,Z5349,Z1814,Z1814⟩,⟨Z2589,Z6890,Z2589,Z2589⟩⟩,⟨⟨(R u91 Z557 91),Z3452,(R (R Z7644 u98 98) u104 104),(R u91 Z557 91)⟩,⟨(R u8 Z1220 8),Z4552,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u37 Z1959 37),Z5675,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2695,Z6986,Z2695,Z2695⟩⟩,⟨⟨Z707,Z3719,(R (R Z7746 u98 98) u104 104),Z707⟩,⟨(R u27 Z1401 27),Z5021,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2230,Z5854,Z2230,Z2230⟩,⟨Z2869,(R Z7074 u104 104),Z2869,Z2869⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3101 u108 108),(R (R Z7249 u98 98) u104 104),(R u65 Z32 65)⟩,⟨(R u65 Z866 65),Z4088,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1623,Z5182,Z1623,Z1623⟩,⟨Z2432,Z6488,Z2432,Z2432⟩⟩,⟨⟨(R u8 (R u4 Z370 4) 8),Z3298,(R Z7448 u98 98),(R u8 (R u4 Z370 4) 8)⟩,⟨(R u86 (R u85 Z1124 85) 86),Z4308,(R u86 (R u85 Z1124 85) 86),(R u86 (R u85 Z1124 85) 86)⟩,⟨Z1832,Z5371,Z1832,Z1832⟩,⟨Z2642,(R Z6909 u104 104),Z2642,Z2642⟩⟩,⟨⟨(R (R Z617 u68 68) u108 108),Z3564,(R Z7661 u104 104),(R (R Z617 u68 68) u108 108)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4608,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u8 Z2021 8),Z5702,(R u8 Z2021 8),(R u8 Z2021 8)⟩,⟨Z2755,Z7003,Z2755,Z2755⟩⟩,⟨⟨Z723,Z3762,Z7783,Z723⟩,⟨(R Z1469 u21 21),Z5068,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u37 Z2281 37),(R Z6062 u98 98),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z2900,Z7109,Z2900,Z2900⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u98 98),Z3155,Z7301,(R (R Z87 u68 68) u98 98)⟩,⟨(R u86 Z922 86),Z4152,(R u86 Z922 86),(R u86 Z922 86)⟩,⟨Z1650,Z5206,Z1650,Z1650⟩,⟨(R Z2459 u64 64),(R Z6564 u98 98),(R Z2459 u64 64),(R Z2459 u64 64)⟩⟩,⟨⟨Z481,Z3314,Z7483,Z481⟩,⟨(R u86 Z1140 86),Z4428,(R u86 Z1140 86),(R u86 Z1140 86)⟩,⟨(R u37 Z1879 37),Z5400,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2659,Z6935,Z2659,Z2659⟩⟩,⟨⟨(R Z670 u69 69),Z3614,Z7679,(R Z670 u69 69)⟩,⟨Z1357,Z4668,Z1357,Z1357⟩,⟨Z2130,Z5773,Z2130,Z2130⟩,⟨Z2800,(R Z7019 u108 108),Z2800,Z2800⟩⟩,⟨⟨Z758,Z3817,(R Z7805 u104 104),Z758⟩,⟨Z1512,Z5086,Z1512,Z1512⟩,⟨Z2335,Z6112,Z2335,Z2335⟩,⟨(R u121 Z2934 121),(R (R Z7129 u98 98) u104 104),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩⟩,⟨⟨⟨(R u4 Z161 4),Z3198,(R Z7356 u98 98),(R u4 Z161 4)⟩,⟨(R u91 Z977 91),Z4208,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1726,Z5290,Z1726,Z1726⟩,⟨Z2541,(R Z6624 u104 104),Z2541,Z2541⟩⟩,⟨⟨Z507,Z3378,(R (R Z7539 u104 104) u108 108),Z507⟩,⟨(R u85 Z1187 85),Z4488,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u101 (R Z1904 u69 69) 101),Z5545,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2678,Z6957,Z2678,Z2678⟩⟩,⟨⟨Z686,Z3649,(R Z7706 u104 104),Z686⟩,⟨(R u91 Z1384 91),Z4728,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2191,Z5799,Z2191,Z2191⟩,⟨Z2839,Z7042,Z2839,Z2839⟩⟩,⟨⟨Z783,Z3860,Z7835,Z783⟩,⟨Z1539,Z5133,Z1539,Z1539⟩,⟨Z2367,Z6210,Z2367,Z2367⟩,⟨(R u57 Z2953 57),(R (R Z7157 u64 64) u108 108),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u121 (R u91 Z3040 91) 121),(R Z7205 u98 98),(R u1 Z15 1)⟩,⟨Z819,Z3910,Z819,Z819⟩,⟨(R u91 Z1580 91),Z5168,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2406,(R Z6370 u104 104),Z2406,Z2406⟩⟩,⟨⟨(R u8 (R u4 Z358 4) 8),Z3247,Z7428,(R u8 (R u4 Z358 4) 8)⟩,⟨(R Z1038 u68 68),Z4276,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨Z1820,Z5353,Z1820,Z1820⟩,⟨(R Z2593 u98 98),(R Z6894 u108 108),(R Z2593 u98 98),(R Z2593 u98 98)⟩⟩,⟨⟨Z578,Z3491,(R Z7648 u98 98),Z578⟩,⟨(R u86 Z1229 86),Z4568,(R u86 Z1229 86),(R u86 Z1229 86)⟩,⟨(R u37 Z1969 37),Z5679,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2700,(R Z6991 u64 64),Z2700,Z2700⟩⟩,⟨⟨Z711,Z3742,(R (R (R Z7753 u64 64) u98 98) u108 108),Z711⟩,⟨(R u91 Z1422 91),Z5033,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2234,Z5907,Z2234,Z2234⟩,⟨Z2878,Z7079,Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R u57 Z3106 57),(R Z7267 u104 104),(R u4 (R u1 Z36 1) 4)⟩,⟨Z885,Z4104,Z885,Z885⟩,⟨(R Z1630 u64 64),Z5186,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨Z2436,(R Z6504 u104 104),Z2436,Z2436⟩⟩,⟨⟨Z406,Z3302,(R Z7453 u104 104),Z406⟩,⟨(R u86 (R u85 Z1128 85) 86),Z4380,(R u86 (R u85 Z1128 85) 86),(R u86 (R u85 Z1128 85) 86)⟩,⟨(R u4 Z1836 4),Z5377,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2647,(R Z6916 u64 64),Z2647,Z2647⟩⟩,⟨⟨Z631,Z3570,(R Z7665 u104 104),Z631⟩,⟨Z1307,Z4621,Z1307,Z1307⟩,⟨(R u8 Z2031 8),Z5716,(R u8 Z2031 8),(R u8 Z2031 8)⟩,⟨Z2767,Z7007,Z2767,Z2767⟩⟩,⟨⟨Z733,Z3778,Z7791,Z733⟩,⟨(R u85 Z1481 85),Z5072,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2299,(R Z6071 u104 104),Z2299,Z2299⟩,⟨(R Z2909 u104 104),Z7113,(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z3179 u64 64),(R Z7333 u98 98),(R u1 Z101 1)⟩,⟨(R u86 Z928 86),Z4164,(R u86 Z928 86),(R u86 Z928 86)⟩,⟨Z1654,Z5251,Z1654,Z1654⟩,⟨Z2465,(R (R Z6602 u104 104) u108 108),Z2465,Z2465⟩⟩,⟨⟨Z485,Z3326,Z7503,Z485⟩,⟨Z1155,Z4444,Z1155,Z1155⟩,⟨(R u37 Z1885 37),Z5405,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2663,Z6940,Z2663,Z2663⟩⟩,⟨⟨Z674,Z3619,Z7685,Z674⟩,⟨(R u27 Z1365 27),Z4684,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2141,Z5778,Z2141,Z2141⟩,⟨Z2811,Z7023,Z2811,Z2811⟩⟩,⟨⟨Z763,Z3824,(R Z7809 u104 104),Z763⟩,⟨(R Z1521 u22 22),Z5106,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨Z2342,Z6124,Z2342,Z2342⟩,⟨(R u121 Z2940 121),(R Z7135 u98 98),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3205,(R Z7371 u104 104),(R u37 (R u1 Z212 1) 37)⟩,⟨Z985,Z4224,Z985,Z985⟩,⟨Z1736,Z5307,Z1736,Z1736⟩,⟨Z2554,(R Z6644 u108 108),Z2554,Z2554⟩⟩,⟨⟨Z511,Z3413,(R Z7543 u104 104),Z511⟩,⟨Z1193,Z4504,Z1193,Z1193⟩,⟨(R u37 Z1909 37),Z5569,(R u37 Z1909 37),(R u37 Z1909 37)⟩,⟨Z2682,(R Z6974 u104 104),Z2682,Z2682⟩⟩,⟨⟨Z690,Z3665,(R Z7710 u104 104),Z690⟩,⟨(R u91 Z1389 91),Z4940,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2211,Z5814,Z2211,Z2211⟩,⟨Z2853,Z7056,Z2853,Z2853⟩⟩,⟨⟨Z789,Z3864,Z789,Z789⟩,⟨(R u86 Z1543 86),Z5137,(R u86 Z1543 86),(R u86 Z1543 86)⟩,⟨Z2376,(R Z6262 u104 104),Z2376,Z2376⟩,⟨(R u121 Z2973 121),(R Z7162 u64 64),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3074 u64 64),(R Z7231 u108 108),(R u65 Z19 65)⟩,⟨Z826,Z4052,Z826,Z826⟩,⟨(R u91 Z1590 91),Z5173,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2415,(R Z6464 u104 104),Z2415,Z2415⟩⟩,⟨⟨(R u8 Z362 8),Z3263,Z7432,(R u8 Z362 8)⟩,⟨(R u86 (R u85 Z1069 85) 86),Z4288,(R u86 (R u85 Z1069 85) 86),(R u86 (R u85 Z1069 85) 86)⟩,⟨Z1824,Z5359,Z1824,Z1824⟩,⟨Z2616,Z6898,Z2616,Z2616⟩⟩,⟨⟨Z588,Z3510,(R Z7652 u104 104),Z588⟩,⟨Z1236,Z4584,Z1236,Z1236⟩,⟨(R u37 Z1973 37),Z5686,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u101 Z2734 101),(R Z6995 u98 98),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z715,Z3747,(R (R Z7769 u104 104) u108 108),Z715⟩,⟨(R u91 Z1426 91),Z5059,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2239,Z6040,Z2239,Z2239⟩,⟨(R Z2885 u64 64),(R Z7085 u98 98),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u57 Z3117 57),(R Z7272 u108 108),(R u1 Z40 1)⟩,⟨(R Z905 u22 22),Z4120,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1641,Z5190,Z1641,Z1641⟩,⟨Z2442,(R (R Z6538 u98 98) u104 104),Z2442,Z2442⟩⟩,⟨⟨(R u65 Z450 65),Z3306,(R Z7464 u104 104),(R u65 Z450 65)⟩,⟨(R u86 Z1132 86),Z4396,(R u86 Z1132 86),(R u86 Z1132 86)⟩,⟨(R (R (R (R Z1866 u68 68) u98 98) u104 104) u108 108),Z5382,(R (R (R (R Z1866 u68 68) u98 98) u104 104) u108 108),(R (R (R (R Z1866 u68 68) u98 98) u104 104) u108 108)⟩,⟨Z2651,Z6923,Z2651,Z2651⟩⟩,⟨⟨Z644,Z3589,(R Z7669 u108 108),Z644⟩,⟨Z1330,Z4636,Z1330,Z1330⟩,⟨(R u57 Z2076 57),Z5755,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R Z2778 u22 22),(R Z7011 u104 104),(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨Z748,Z3787,(R (R Z7797 u104 104) u108 108),Z748⟩,⟨Z1496,Z5077,Z1496,Z1496⟩,⟨(R u101 Z2311 101),Z6084,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 Z2916 57),(R Z7117 u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3184 u64 64),Z7338,(R u65 Z127 65)⟩,⟨(R u27 Z941 27),Z4176,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1659,Z5257,Z1659,Z1659⟩,⟨(R (R Z2483 u104 104) u108 108),(R Z6610 u104 104),(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩⟩,⟨⟨Z497,Z3351,Z7507,Z497⟩,⟨(R u85 Z1175 85),Z4460,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u101 Z1891 101),Z5415,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2667,(R Z6945 u64 64),Z2667,Z2667⟩⟩,⟨⟨Z678,Z3635,(R Z7693 u98 98),Z678⟩,⟨(R u27 Z1374 27),Z4700,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R (R Z2164 u98 98) u108 108),Z5783,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨Z2817,Z7029,Z2817,Z2817⟩⟩,⟨⟨Z770,Z3830,(R Z7813 u104 104),Z770⟩,⟨(R u86 Z1528 86),Z5112,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨Z2350,Z6148,Z2350,Z2350⟩,⟨(R u121 Z2945 121),(R Z7147 u104 104),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩⟩,⟨⟨⟨Z300,Z3209,(R Z7375 u104 104),Z300⟩,⟨(R u4 Z1005 4),Z4240,(R u4 Z1005 4),(R u4 Z1005 4)⟩,⟨Z1786,Z5312,Z1786,Z1786⟩,⟨Z2563,(R Z6698 u64 64),Z2563,Z2563⟩⟩,⟨⟨(R u27 Z531 27),Z3420,(R Z7633 u98 98),(R u27 Z531 27)⟩,⟨Z1206,Z4520,Z1206,Z1206⟩,⟨(R u37 Z1913 37),Z5616,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨Z2687,Z6978,Z2687,Z2687⟩⟩,⟨⟨Z699,Z3689,(R (R Z7733 u98 98) u104 104),Z699⟩,⟨(R u91 Z1393 91),Z4969,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2221 u108 108),Z5820,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨Z2857,Z7062,Z2857,Z2857⟩⟩,⟨⟨(R u8 Z794 8),Z3874,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨Z1549,Z5152,Z1549,Z1549⟩,⟨Z2381,Z6302,Z2381,Z2381⟩,⟨(R u121 Z2977 121),Z7173,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3089,Z7236,(R u65 Z25 65)⟩,⟨Z830,Z4072,Z830,Z830⟩,⟨(R u91 Z1597 91),Z5177,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2427,Z6472,Z2427,Z2427⟩⟩,⟨⟨(R u8 (R u4 Z366 4) 8),Z3294,Z7438,(R u8 (R u4 Z366 4) 8)⟩,⟨(R u85 Z1083 85),Z4300,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R u4 Z1828 4),Z5363,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2626,Z6902,Z2626,Z2626⟩⟩,⟨⟨(R (R Z613 u68 68) u108 108),Z3540,Z7656,(R (R Z613 u68 68) u108 108)⟩,⟨(R Z1252 u72 72),Z4592,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u101 Z1997 101),Z5690,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u101 (R u85 Z2742 85) 101),(R Z6999 u98 98),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨Z719,Z3754,(R Z7773 u104 104),Z719⟩,⟨(R u91 Z1430 91),Z5064,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2243,Z6054,Z2243,Z2243⟩,⟨Z2892,Z7091,Z2892,Z2892⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u121 Z3137 121),Z7295,(R u1 Z45 1)⟩,⟨(R u86 Z914 86),Z4139,(R u86 Z914 86),(R u86 Z914 86)⟩,⟨Z1646,Z5197,Z1646,Z1646⟩,⟨Z2450,(R Z6554 u98 98),Z2450,Z2450⟩⟩,⟨⟨Z472,Z3310,(R Z7469 u108 108),Z472⟩,⟨(R u86 Z1136 86),Z4412,(R u86 Z1136 86),(R u86 Z1136 86)⟩,⟨(R (R (R (R Z1870 u68 68) u98 98) u104 104) u108 108),Z5388,(R (R (R (R Z1870 u68 68) u98 98) u104 104) u108 108),(R (R (R (R Z1870 u68 68) u98 98) u104 104) u108 108)⟩,⟨Z2655,Z6927,Z2655,Z2655⟩⟩,⟨⟨(R Z665 u69 69),Z3602,Z7673,(R Z665 u69 69)⟩,⟨Z1353,Z4652,Z1353,Z1353⟩,⟨(R u121 Z2106 121),Z5765,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u86 Z2792 86),(R (R Z7015 u64 64) u104 104),(R u86 Z2792 86),(R u86 Z2792 86)⟩⟩,⟨⟨Z753,Z3811,(R (R Z7801 u104 104) u108 108),Z753⟩,⟨Z1504,Z5082,Z1504,Z1504⟩,⟨(R u101 Z2322 101),Z6094,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z2930 121),Z7122,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z147 4) 8),Z3192,(R Z7342 u64 64),(R u8 (R u4 Z147 4) 8)⟩,⟨(R u91 Z967 91),Z4188,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5276,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u121 Z2516 121),(R Z6618 u104 104),(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨Z501,Z3372,(R Z7514 u104 104),Z501⟩,⟨Z1181,Z4472,Z1181,Z1181⟩,⟨(R u101 Z1896 101),Z5525,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2674,Z6953,Z2674,Z2674⟩⟩,⟨⟨Z682,Z3642,Z7701,Z682⟩,⟨(R u91 Z1380 91),Z4712,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2168 u98 98),Z5789,(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨Z2829,Z7034,Z2829,Z2829⟩⟩,⟨⟨Z776,Z3841,(R (R Z7817 u64 64) u104 104),Z776⟩,⟨(R u86 Z1535 86),Z5123,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2355,Z6186,Z2355,Z2355⟩,⟨(R u57 Z2949 57),(R (R Z7151 u64 64) u104 104),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩⟩,⟨⟨⟨(R (R Z348 u69 69) u72 72),(R Z3232 u64 64),Z7383,(R (R Z348 u69 69) u72 72)⟩,⟨Z1019,Z4260,Z1019,Z1019⟩,⟨Z1801,Z5342,Z1801,Z1801⟩,⟨Z2578,Z6885,Z2578,Z2578⟩⟩,⟨⟨(R u91 Z548 91),Z3441,Z7640,(R u91 Z548 91)⟩,⟨Z1210,Z4536,Z1210,Z1210⟩,⟨(R u101 Z1940 101),Z5668,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2691,(R Z6982 u98 98),Z2691,Z2691⟩⟩,⟨⟨Z703,Z3708,(R (R Z7742 u98 98) u104 104),Z703⟩,⟨(R u27 Z1397 27),Z5014,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2226,Z5845,Z2226,Z2226⟩,⟨Z2862,Z7070,Z2862,Z2862⟩⟩,⟨⟨Z804,Z3880,Z804,Z804⟩,⟨(R u27 Z1559 27),Z5156,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2388,(R Z6318 u104 104),Z2388,Z2388⟩,⟨(R u121 Z2981 121),Z7182,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u57 (R u27 Z3015 27) 57),Z7196,(R u1 Z6 1)⟩,⟨Z813,Z3885,Z813,Z813⟩,⟨(R u27 Z1570 27),Z5163,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2401,Z6332,Z2401,Z2401⟩⟩,⟨⟨(R u8 Z355 8),Z3240,Z7425,(R u8 Z355 8)⟩,⟨Z1033,Z4269,Z1033,Z1033⟩,⟨Z1817,Z5350,Z1817,Z1817⟩,⟨(R Z2590 u98 98),(R Z6891 u98 98),(R Z2590 u98 98),(R Z2590 u98 98)⟩⟩,⟨⟨Z565,Z3458,(R (R Z7645 u98 98) u108 108),Z565⟩,⟨(R u8 Z1221 8),Z4556,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u37 Z1960 37),Z5676,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2696,Z6987,Z2696,Z2696⟩⟩,⟨⟨Z708,Z3722,(R (R (R Z7747 u64 64) u98 98) u104 104),Z708⟩,⟨(R u27 Z1403 27),Z5022,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2231,Z5857,Z2231,Z2231⟩,⟨Z2871,(R Z7075 u108 108),Z2871,Z2871⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3102 u108 108),(R Z7257 u104 104),(R u65 Z33 65)⟩,⟨(R u85 (R u65 Z868 65) 85),Z4092,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1627,Z5183,Z1627,Z1627⟩,⟨Z2433,(R Z6496 u98 98),Z2433,Z2433⟩⟩,⟨⟨(R u8 (R u4 Z371 4) 8),Z3299,(R Z7449 u98 98),(R u8 (R u4 Z371 4) 8)⟩,⟨(R u86 (R u85 Z1125 85) 86),Z4312,(R u86 (R u85 Z1125 85) 86),(R u86 (R u85 Z1125 85) 86)⟩,⟨(R u4 Z1833 4),Z5372,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2644,Z6911,Z2644,Z2644⟩⟩,⟨⟨Z618,Z3566,(R Z7662 u104 104),Z618⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4612,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u8 Z2027 8),Z5705,(R u8 Z2027 8),(R u8 Z2027 8)⟩,⟨Z2758,Z7004,Z2758,Z2758⟩⟩,⟨⟨Z724,Z3763,Z7785,Z724⟩,⟨Z1470,Z5069,Z1470,Z1470⟩,⟨(R u37 Z2284 37),Z6068,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z2903,(R Z7110 u104 104),Z2903,Z2903⟩⟩⟩,⟨⟨⟨Z88,Z3158,Z7308,Z88⟩,⟨Z924,Z4156,Z924,Z924⟩,⟨Z1651,Z5225,Z1651,Z1651⟩,⟨(R Z2460 u64 64),(R Z6570 u104 104),(R Z2460 u64 64),(R Z2460 u64 64)⟩⟩,⟨⟨Z482,Z3315,Z7486,Z482⟩,⟨(R u86 Z1141 86),Z4432,(R u86 Z1141 86),(R u86 Z1141 86)⟩,⟨(R u37 Z1880 37),Z5401,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2660,(R Z6936 u98 98),Z2660,Z2660⟩⟩,⟨⟨Z671,Z3615,Z7680,Z671⟩,⟨Z1358,Z4672,Z1358,Z1358⟩,⟨Z2132,Z5774,Z2132,Z2132⟩,⟨Z2806,(R Z7020 u108 108),Z2806,Z2806⟩⟩,⟨⟨Z759,Z3820,(R Z7806 u104 104),Z759⟩,⟨Z1513,Z5087,Z1513,Z1513⟩,⟨Z2339,Z6114,Z2339,Z2339⟩,⟨(R u121 Z2935 121),(R Z7132 u98 98),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩⟩,⟨⟨⟨(R u4 Z165 4),Z3199,(R Z7358 u98 98),(R u4 Z165 4)⟩,⟨(R u91 Z979 91),Z4212,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1733,Z5292,Z1733,Z1733⟩,⟨Z2547,(R (R Z6626 u64 64) u104 104),Z2547,Z2547⟩⟩,⟨⟨Z508,Z3380,(R Z7540 u104 104),Z508⟩,⟨(R u85 Z1188 85),Z4492,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u37 Z1906 37),Z5546,(R u37 Z1906 37),(R u37 Z1906 37)⟩,⟨Z2679,Z6971,Z2679,Z2679⟩⟩,⟨⟨Z687,Z3651,(R Z7707 u104 104),Z687⟩,⟨(R u91 Z1385 91),Z4732,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2193,Z5800,Z2193,Z2193⟩,⟨Z2841,(R Z7045 u104 104),Z2841,Z2841⟩⟩,⟨⟨(R u8 Z785 8),Z3861,(R Z7836 u64 64),(R u8 Z785 8)⟩,⟨(R u86 Z1540 86),Z5134,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨Z2368,Z6228,Z2368,Z2368⟩,⟨(R u57 Z2954 57),Z7158,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u121 (R u91 Z3041 91) 121),(R Z7207 u104 104),(R u1 Z16 1)⟩,⟨Z822,Z3922,Z822,Z822⟩,⟨(R u91 Z1584 91),Z5169,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2409,(R Z6454 u98 98),Z2409,Z2409⟩⟩,⟨⟨(R u8 (R u4 Z359 4) 8),Z3251,Z7429,(R u8 (R u4 Z359 4) 8)⟩,⟨(R Z1039 u68 68),Z4279,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨Z1821,Z5354,Z1821,Z1821⟩,⟨Z2594,Z6895,Z2594,Z2594⟩⟩,⟨⟨(R u4 Z580 4),Z3495,(R Z7649 u98 98),(R u4 Z580 4)⟩,⟨(R u86 Z1231 86),Z4572,(R u86 Z1231 86),(R u86 Z1231 86)⟩,⟨(R u37 Z1970 37),Z5680,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u37 Z2703 37),(R Z6992 u98 98),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z712,Z3743,(R Z7755 u98 98),Z712⟩,⟨(R u91 Z1423 91),Z5039,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2235,Z6030,Z2235,Z2235⟩,⟨(R Z2880 u64 64),Z7080,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R u57 Z3111 57),(R Z7269 u104 104),(R u4 (R u1 Z37 1) 4)⟩,⟨Z897,Z4108,Z897,Z897⟩,⟨(R Z1631 u64 64),Z5187,(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨Z2437,Z6512,Z2437,Z2437⟩⟩,⟨⟨(R u1 Z411 1),Z3303,(R (R Z7461 u104 104) u108 108),(R u1 Z411 1)⟩,⟨(R u86 (R u85 Z1129 85) 86),Z4384,(R u86 (R u85 Z1129 85) 86),(R u86 (R u85 Z1129 85) 86)⟩,⟨(R u4 Z1837 4),Z5378,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2648,Z6917,Z2648,Z2648⟩⟩,⟨⟨Z640,Z3572,(R (R Z7666 u64 64) u104 104),Z640⟩,⟨Z1319,Z4624,Z1319,Z1319⟩,⟨Z2032,Z5735,Z2032,Z2032⟩,⟨(R Z2775 u22 22),(R Z7008 u64 64),(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨Z737,Z3780,Z7792,Z737⟩,⟨(R u85 Z1487 85),Z5074,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u101 Z2304 101),(R Z6072 u104 104),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R Z2910 u104 104),Z7114,(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z3180 u64 64),(R Z7335 u104 104),(R u1 Z103 1)⟩,⟨Z929,Z4168,Z929,Z929⟩,⟨Z1655,Z5254,Z1655,Z1655⟩,⟨Z2471,(R (R Z6604 u104 104) u108 108),Z2471,Z2471⟩⟩,⟨⟨Z488,Z3337,(R Z7504 u104 104),Z488⟩,⟨(R Z1169 u21 21),Z4448,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u37 Z1888 37),Z5408,(R u37 Z1888 37),(R u37 Z1888 37)⟩,⟨Z2664,Z6942,Z2664,Z2664⟩⟩,⟨⟨Z675,Z3620,(R Z7687 u64 64),Z675⟩,⟨(R u27 Z1367 27),Z4688,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨Z2142,Z5779,Z2142,Z2142⟩,⟨Z2812,Z7024,Z2812,Z2812⟩⟩,⟨⟨Z764,Z3826,(R Z7810 u104 104),Z764⟩,⟨(R Z1524 u22 22),Z5108,(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨Z2345,(R Z6130 u98 98),Z2345,Z2345⟩,⟨(R u121 Z2941 121),(R Z7137 u104 104),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨Z247,Z3206,(R Z7372 u104 104),Z247⟩,⟨Z989,Z4228,Z989,Z989⟩,⟨Z1737,Z5308,Z1737,Z1737⟩,⟨Z2557,(R Z6648 u108 108),Z2557,Z2557⟩⟩,⟨⟨Z512,Z3415,(R Z7544 u104 104),Z512⟩,⟨Z1194,Z4508,Z1194,Z1194⟩,⟨(R u37 Z1910 37),Z5591,(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨Z2683,(R Z6975 u108 108),Z2683,Z2683⟩⟩,⟨⟨Z691,Z3666,(R (R Z7711 u64 64) u104 104),Z691⟩,⟨(R u91 Z1390 91),Z4941,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2217 u108 108),Z5816,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨Z2854,Z7057,Z2854,Z2854⟩⟩,⟨⟨(R u8 Z791 8),Z3866,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨(R u86 Z1544 86),Z5148,(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨Z2377,(R Z6268 u108 108),Z2377,Z2377⟩,⟨(R u121 Z2974 121),Z7164,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3075 u64 64),Z7232,(R u65 Z21 65)⟩,⟨(R Z827 u72 72),Z4056,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u91 Z1591 91),Z5174,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2418,(R Z6466 u108 108),Z2418,Z2418⟩⟩,⟨⟨(R u8 Z363 8),Z3291,(R Z7433 u64 64),(R u8 Z363 8)⟩,⟨(R u86 (R u85 Z1070 85) 86),Z4292,(R u86 (R u85 Z1070 85) 86),(R u86 (R u85 Z1070 85) 86)⟩,⟨(R u4 Z1825 4),Z5360,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2618,Z6899,Z2618,Z2618⟩⟩,⟨⟨Z592,Z3512,(R Z7653 u108 108),Z592⟩,⟨(R u86 Z1238 86),Z4585,(R u86 Z1238 86),(R u86 Z1238 86)⟩,⟨(R u37 Z1974 37),Z5687,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u101 (R u85 Z2736 85) 101),(R Z6996 u98 98),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨Z716,Z3749,(R Z7770 u104 104),Z716⟩,⟨(R u91 Z1427 91),Z5060,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2240,Z6042,Z2240,Z2240⟩,⟨Z2886,(R Z7087 u104 104),Z2886,Z2886⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u57 Z3118 57),(R (R Z7277 u64 64) u108 108),(R u1 Z41 1)⟩,⟨(R Z906 u22 22),Z4124,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1642,Z5191,Z1642,Z1642⟩,⟨Z2444,(R (R Z6539 u98 98) u104 104),Z2444,Z2444⟩⟩,⟨⟨Z455,Z3307,(R Z7465 u104 104),Z455⟩,⟨(R u86 Z1133 86),Z4400,(R u86 Z1133 86),(R u86 Z1133 86)⟩,⟨(R (R (R Z1867 u68 68) u98 98) u104 104),Z5383,(R (R (R Z1867 u68 68) u98 98) u104 104),(R (R (R Z1867 u68 68) u98 98) u104 104)⟩,⟨Z2652,(R Z6924 u104 104),Z2652,Z2652⟩⟩,⟨⟨Z647,Z3591,(R Z7670 u108 108),Z647⟩,⟨Z1331,Z4640,Z1331,Z1331⟩,⟨(R u57 Z2080 57),Z5760,(R u57 Z2080 57),(R u57 Z2080 57)⟩,⟨(R Z2779 u22 22),(R Z7012 u104 104),(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨Z749,Z3792,(R (R Z7798 u104 104) u108 108),Z749⟩,⟨Z1500,Z5078,Z1500,Z1500⟩,⟨(R u101 Z2313 101),Z6086,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 Z2923 57),(R Z7118 u98 98),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3186,Z7339,(R u65 Z129 65)⟩,⟨(R u27 Z945 27),Z4180,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5268,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R (R Z2486 u104 104) u108 108),(R Z6612 u104 104),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩⟩,⟨⟨Z498,Z3352,Z7508,Z498⟩,⟨(R u85 Z1177 85),Z4463,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u101 Z1892 101),Z5416,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2670,Z6947,Z2670,Z2670⟩⟩,⟨⟨Z679,Z3637,(R Z7694 u98 98),Z679⟩,⟨(R u27 Z1377 27),Z4704,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R (R Z2165 u98 98) u108 108),Z5785,(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨Z2823,(R Z7030 u64 64),Z2823,Z2823⟩⟩,⟨⟨Z771,Z3832,(R (R Z7814 u64 64) u104 104),Z771⟩,⟨(R u86 Z1531 86),Z5113,(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨Z2351,Z6158,Z2351,Z2351⟩,⟨Z2946,(R Z7148 u104 104),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u8 Z308 8),Z3210,(R (R Z7376 u64 64) u104 104),(R u8 Z308 8)⟩,⟨(R u4 Z1008 4),Z4244,(R u4 Z1008 4),(R u4 Z1008 4)⟩,⟨Z1787,Z5328,Z1787,Z1787⟩,⟨Z2565,(R Z6700 u64 64),Z2565,Z2565⟩⟩,⟨⟨(R u91 Z541 91),Z3432,(R Z7635 u104 104),(R u91 Z541 91)⟩,⟨(R u8 Z1207 8),Z4524,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u37 Z1914 37),Z5636,(R u37 Z1914 37),(R u37 Z1914 37)⟩,⟨Z2688,Z6979,Z2688,Z2688⟩⟩,⟨⟨Z700,Z3690,(R (R Z7734 u98 98) u108 108),Z700⟩,⟨Z1394,Z4988,Z1394,Z1394⟩,⟨Z2222,Z5821,Z2222,Z2222⟩,⟨Z2858,Z7064,Z2858,Z2858⟩⟩,⟨⟨(R u8 Z795 8),Z3875,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨Z1553,Z5153,Z1553,Z1553⟩,⟨Z2382,Z6304,Z2382,Z2382⟩,⟨(R u121 Z2978 121),Z7176,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3091,(R Z7237 u64 64),(R u65 Z26 65)⟩,⟨(R u1 Z840 1),Z4076,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R u91 Z1598 91),Z5178,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2429,Z6476,Z2429,Z2429⟩⟩,⟨⟨(R u8 Z367 8),Z3295,Z7440,(R u8 Z367 8)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z4301,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨Z1829,Z5364,Z1829,Z1829⟩,⟨Z2627,Z6903,Z2627,Z2627⟩⟩,⟨⟨(R Z614 u108 108),Z3543,Z7657,(R Z614 u108 108)⟩,⟨Z1254,Z4596,Z1254,Z1254⟩,⟨(R u101 Z1998 101),Z5691,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u101 (R u85 Z2745 85) 101),(R (R Z7000 u64 64) u98 98),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨Z720,Z3756,(R Z7774 u104 104),Z720⟩,⟨Z1447,Z5065,Z1447,Z1447⟩,⟨Z2245,Z6056,Z2245,Z2245⟩,⟨Z2894,Z7092,Z2894,Z2894⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u121 Z3138 121),Z7296,(R u65 Z66 65)⟩,⟨Z918,Z4140,Z918,Z918⟩,⟨Z1647,Z5199,Z1647,Z1647⟩,⟨Z2453,(R Z6556 u98 98),Z2453,Z2453⟩⟩,⟨⟨Z475,Z3311,(R Z7471 u108 108),Z475⟩,⟨(R u86 Z1137 86),Z4416,(R u86 Z1137 86),(R u86 Z1137 86)⟩,⟨(R u37 Z1873 37),Z5389,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨Z2656,Z6929,Z2656,Z2656⟩⟩,⟨⟨(R Z666 u69 69),Z3603,Z7674,(R Z666 u69 69)⟩,⟨Z1354,Z4656,Z1354,Z1354⟩,⟨Z2112,Z5767,Z2112,Z2112⟩,⟨(R u86 Z2794 86),(R Z7016 u108 108),(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨Z754,Z3813,(R (R (R Z7802 u64 64) u104 104) u108 108),Z754⟩,⟨Z1506,Z5083,Z1506,Z1506⟩,⟨Z2329,Z6096,Z2329,Z2329⟩,⟨(R u121 Z2931 121),Z7124,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z158 4) 8),Z3195,(R Z7345 u104 104),(R u8 (R u4 Z158 4) 8)⟩,⟨(R u91 Z970 91),Z4192,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5278,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u121 Z2525 121),(R Z6620 u104 104),(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨Z504,Z3373,(R Z7522 u98 98),Z504⟩,⟨Z1183,Z4476,Z1183,Z1183⟩,⟨(R u101 Z1898 101),Z5529,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2675,Z6954,Z2675,Z2675⟩⟩,⟨⟨Z683,Z3644,Z7703,Z683⟩,⟨(R u91 Z1381 91),Z4716,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R (R Z2169 u98 98) u108 108),Z5793,(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨Z2830,Z7037,Z2830,Z2830⟩⟩,⟨⟨Z777,Z3854,(R Z7818 u108 108),Z777⟩,⟨Z1536,Z5129,Z1536,Z1536⟩,⟨Z2361,(R Z6202 u104 104),Z2361,Z2361⟩,⟨(R u57 Z2950 57),(R Z7152 u108 108),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩,⟨⟨⟨(R (R Z349 u69 69) u72 72),(R Z3233 u64 64),Z7392,(R (R Z349 u69 69) u72 72)⟩,⟨Z1022,Z4261,Z1022,Z1022⟩,⟨Z1808,Z5345,Z1808,Z1808⟩,⟨Z2580,Z6886,Z2580,Z2580⟩⟩,⟨⟨(R u91 Z550 91),Z3443,Z7641,(R u91 Z550 91)⟩,⟨(R u8 Z1211 8),Z4540,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u101 Z1941 101),Z5671,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2692,Z6983,Z2692,Z2692⟩⟩,⟨⟨Z704,Z3713,(R (R Z7743 u98 98) u104 104),Z704⟩,⟨(R u27 Z1398 27),Z5015,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2227,Z5847,Z2227,Z2227⟩,⟨Z2863,Z7071,Z2863,Z2863⟩⟩,⟨⟨Z806,Z3881,Z806,Z806⟩,⟨(R u27 Z1560 27),Z5158,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2389,(R Z6319 u104 104),Z2389,Z2389⟩,⟨(R u121 Z2982 121),Z7190,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u121 (R u91 Z3029 91) 121),Z7199,(R u1 Z10 1)⟩,⟨Z815,Z3886,Z815,Z815⟩,⟨(R u27 Z1571 27),Z5164,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2403,Z6354,Z2403,Z2403⟩⟩,⟨⟨(R u8 Z356 8),Z3245,(R Z7426 u104 104),(R u8 Z356 8)⟩,⟨(R Z1036 u68 68),Z4271,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨Z1818,Z5351,Z1818,Z1818⟩,⟨(R Z2591 u98 98),Z6892,(R Z2591 u98 98),(R Z2591 u98 98)⟩⟩,⟨⟨(R u4 Z574 4),Z3460,(R Z7646 u98 98),(R u4 Z574 4)⟩,⟨(R Z1223 u22 22),Z4560,(R Z1223 u22 22),(R Z1223 u22 22)⟩,⟨(R u37 Z1961 37),Z5677,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2698,Z6988,Z2698,Z2698⟩⟩,⟨⟨Z709,Z3726,(R (R Z7750 u98 98) u108 108),Z709⟩,⟨(R u27 Z1404 27),Z5026,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2232,Z5860,Z2232,Z2232⟩,⟨Z2872,Z7076,Z2872,Z2872⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3103 u108 108),(R (R Z7265 u104 104) u108 108),(R (R u65 Z34 65) u69 69)⟩,⟨(R u85 (R u65 Z875 65) 85),Z4096,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R Z1628 u64 64),Z5184,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨Z2434,Z6500,Z2434,Z2434⟩⟩,⟨⟨(R u8 (R u4 Z372 4) 8),Z3300,(R Z7450 u98 98),(R u8 (R u4 Z372 4) 8)⟩,⟨(R u86 (R u85 Z1126 85) 86),Z4372,(R u86 (R u85 Z1126 85) 86),(R u86 (R u85 Z1126 85) 86)⟩,⟨(R u4 Z1834 4),Z5375,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2645,Z6914,Z2645,Z2645⟩⟩,⟨⟨Z621,Z3568,(R Z7663 u104 104),Z621⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4616,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u8 Z2029 8),Z5706,(R u8 Z2029 8),(R u8 Z2029 8)⟩,⟨Z2764,Z7005,Z2764,Z2764⟩⟩,⟨⟨Z726,Z3764,Z7788,Z726⟩,⟨(R Z1473 u21 21),Z5070,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨(R u37 Z2285 37),(R Z6069 u104 104),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R Z2906 u104 104),(R Z7111 u108 108),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3176,(R Z7312 u104 104),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u86 Z926 86),Z4160,(R u86 Z926 86),(R u86 Z926 86)⟩,⟨Z1652,Z5249,Z1652,Z1652⟩,⟨(R Z2461 u64 64),(R Z6572 u104 104),(R Z2461 u64 64),(R Z2461 u64 64)⟩⟩,⟨⟨Z483,Z3316,(R Z7488 u64 64),Z483⟩,⟨(R u86 Z1147 86),Z4436,(R u86 Z1147 86),(R u86 Z1147 86)⟩,⟨(R u37 Z1881 37),Z5403,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2661,Z6937,Z2661,Z2661⟩⟩,⟨⟨Z672,Z3616,Z7682,Z672⟩,⟨(R u27 Z1363 27),Z4676,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2135,Z5775,Z2135,Z2135⟩,⟨Z2807,(R (R Z7021 u64 64) u108 108),Z2807,Z2807⟩⟩,⟨⟨Z760,Z3822,(R (R Z7807 u64 64) u104 104),Z760⟩,⟨Z1516,Z5103,Z1516,Z1516⟩,⟨Z2340,Z6121,Z2340,Z2340⟩,⟨(R u121 Z2936 121),(R Z7133 u98 98),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3200,(R Z7362 u104 104),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u91 Z980 91),Z4216,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1734,Z5296,Z1734,Z1734⟩,⟨Z2548,(R Z6630 u108 108),Z2548,Z2548⟩⟩,⟨⟨Z509,Z3382,(R Z7541 u104 104),Z509⟩,⟨(R u85 Z1189 85),Z4496,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u37 Z1907 37),Z5547,(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨Z2680,(R Z6972 u98 98),Z2680,Z2680⟩⟩,⟨⟨Z688,Z3661,(R Z7708 u104 104),Z688⟩,⟨(R u91 Z1387 91),Z4921,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2195,Z5805,Z2195,Z2195⟩,⟨Z2845,Z7047,Z2845,Z2845⟩⟩,⟨⟨(R u8 Z786 8),Z3862,Z7843,(R u8 Z786 8)⟩,⟨(R u86 Z1541 86),Z5135,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨Z2371,Z6246,Z2371,Z2371⟩,⟨(R u57 Z2955 57),Z7159,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3052,(R Z7228 u98 98),(R u1 Z17 1)⟩,⟨(R Z824 u72 72),Z3930,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u91 Z1585 91),Z5171,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2413,(R Z6456 u98 98),Z2413,Z2413⟩⟩,⟨⟨(R u8 (R u4 Z360 4) 8),Z3259,Z7430,(R u8 (R u4 Z360 4) 8)⟩,⟨(R Z1040 u68 68),Z4280,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨(R u4 Z1822 4),Z5356,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2600,Z6896,Z2600,Z2600⟩⟩,⟨⟨(R u4 Z583 4),Z3496,(R Z7650 u98 98),(R u4 Z583 4)⟩,⟨Z1232,Z4576,Z1232,Z1232⟩,⟨(R u37 Z1971 37),Z5683,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u101 Z2729 101),(R (R Z6993 u98 98) u104 104),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z713,Z3745,(R Z7763 u98 98),Z713⟩,⟨(R u91 Z1424 91),Z5052,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2236,Z6032,Z2236,Z2236⟩,⟨(R Z2881 u64 64),(R Z7081 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R u57 Z3112 57),(R Z7270 u104 104),(R u4 (R u1 Z38 1) 4)⟩,⟨Z898,Z4112,Z898,Z898⟩,⟨(R Z1632 u64 64),Z5188,(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨Z2439,(R Z6534 u98 98),Z2439,Z2439⟩⟩,⟨⟨(R u65 Z437 65),Z3304,(R Z7462 u104 104),(R u65 Z437 65)⟩,⟨(R u86 (R u85 Z1130 85) 86),Z4388,(R u86 (R u85 Z1130 85) 86),(R u86 (R u85 Z1130 85) 86)⟩,⟨(R u4 Z1838 4),Z5379,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2649,Z6920,Z2649,Z2649⟩⟩,⟨⟨Z642,Z3575,(R Z7667 u108 108),Z642⟩,⟨Z1324,Z4628,Z1324,Z1324⟩,⟨Z2064,Z5736,Z2064,Z2064⟩,⟨(R Z2776 u22 22),(R (R Z7009 u104 104) u108 108),(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨Z739,Z3784,Z7794,Z739⟩,⟨(R u85 Z1488 85),Z5075,(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨(R u101 Z2307 101),(R Z6076 u108 108),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R Z2911 u104 104),Z7115,(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3181 u64 64),(R Z7336 u108 108),(R u65 Z125 65)⟩,⟨Z933,Z4172,Z933,Z933⟩,⟨Z1656,Z5255,Z1656,Z1656⟩,⟨Z2477,(R Z6606 u104 104),Z2477,Z2477⟩⟩,⟨⟨Z489,Z3339,(R Z7505 u108 108),Z489⟩,⟨(R Z1170 u21 21),Z4452,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u101 Z1889 101),Z5409,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2665,Z6943,Z2665,Z2665⟩⟩,⟨⟨Z676,Z3632,(R Z7688 u98 98),Z676⟩,⟨(R u27 Z1371 27),Z4692,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2150,Z5780,Z2150,Z2150⟩,⟨Z2813,Z7027,Z2813,Z2813⟩⟩,⟨⟨Z765,Z3828,(R (R Z7811 u64 64) u104 104),Z765⟩,⟨(R Z1525 u22 22),Z5109,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨Z2347,(R Z6138 u104 104),Z2347,Z2347⟩,⟨(R u121 Z2942 121),(R (R Z7145 u104 104) u108 108),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨(R Z272 u22 22),Z3207,(R Z7373 u104 104),(R Z272 u22 22)⟩,⟨(R u4 Z1001 4),Z4232,(R u4 Z1001 4),(R u4 Z1001 4)⟩,⟨Z1765,Z5310,Z1765,Z1765⟩,⟨Z2559,Z6656,Z2559,Z2559⟩⟩,⟨⟨(R u27 Z518 27),Z3417,(R (R Z7545 u64 64) u104 104),(R u27 Z518 27)⟩,⟨Z1199,Z4512,Z1199,Z1199⟩,⟨(R u37 Z1911 37),Z5601,(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨Z2685,Z6976,Z2685,Z2685⟩⟩,⟨⟨Z697,Z3668,(R Z7712 u108 108),Z697⟩,⟨(R u91 Z1391 91),Z4942,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2219 u108 108),Z5818,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨Z2855,(R Z7060 u104 104),Z2855,Z2855⟩⟩,⟨⟨(R u8 Z792 8),Z3868,(R u8 Z792 8),(R u8 Z792 8)⟩,⟨Z1545,Z5150,Z1545,Z1545⟩,⟨Z2378,Z6272,Z2378,Z2378⟩,⟨(R u121 Z2975 121),Z7167,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3076,Z7234,(R u65 Z22 65)⟩,⟨(R Z828 u72 72),Z4060,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u91 Z1592 91),Z5175,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2420,(R Z6468 u108 108),Z2420,Z2420⟩⟩,⟨⟨(R u8 (R u4 Z364 4) 8),Z3292,Z7435,(R u8 (R u4 Z364 4) 8)⟩,⟨(R u86 (R u85 Z1073 85) 86),Z4296,(R u86 (R u85 Z1073 85) 86),(R u86 (R u85 Z1073 85) 86)⟩,⟨Z1826,Z5361,Z1826,Z1826⟩,⟨Z2621,(R Z6900 u64 64),Z2621,Z2621⟩⟩,⟨⟨Z603,Z3515,Z7654,Z603⟩,⟨(R u86 Z1240 86),Z4587,(R u86 Z1240 86),(R u86 Z1240 86)⟩,⟨(R u101 Z1995 101),Z5688,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u101 Z2738 101),(R Z6997 u98 98),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z717,Z3750,(R Z7771 u104 104),Z717⟩,⟨(R u91 Z1428 91),Z5061,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2241,Z6044,Z2241,Z2241⟩,⟨Z2887,(R Z7088 u108 108),Z2887,Z2887⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u121 Z3132 121),(R Z7282 u64 64),(R u1 Z42 1)⟩,⟨(R Z908 u22 22),Z4128,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1643,Z5192,Z1643,Z1643⟩,⟨Z2446,(R (R Z6540 u98 98) u104 104),Z2446,Z2446⟩⟩,⟨⟨Z459,Z3308,(R Z7466 u104 104),Z459⟩,⟨(R u86 Z1134 86),Z4404,(R u86 Z1134 86),(R u86 Z1134 86)⟩,⟨(R (R (R Z1868 u68 68) u98 98) u108 108),Z5385,(R (R (R Z1868 u68 68) u98 98) u108 108),(R (R (R Z1868 u68 68) u98 98) u108 108)⟩,⟨Z2653,(R Z6925 u108 108),Z2653,Z2653⟩⟩,⟨⟨Z656,Z3593,(R Z7671 u108 108),Z656⟩,⟨Z1345,Z4644,Z1345,Z1345⟩,⟨(R u121 Z2093 121),Z5761,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u86 Z2788 86),(R Z7013 u104 104),(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨Z751,Z3799,(R (R Z7799 u104 104) u108 108),Z751⟩,⟨Z1501,Z5079,Z1501,Z1501⟩,⟨(R u101 Z2317 101),Z6088,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 Z2924 57),Z7119,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3187,Z7340,(R u65 Z130 65)⟩,⟨(R u27 Z954 27),Z4183,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5271,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u57 Z2490 57),(R Z6614 u104 104),(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨Z499,Z3353,Z7509,Z499⟩,⟨(R u85 Z1178 85),Z4464,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u101 Z1894 101),Z5417,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2671,(R Z6951 u104 104),Z2671,Z2671⟩⟩,⟨⟨Z680,Z3639,(R Z7697 u104 104),Z680⟩,⟨(R u91 Z1378 91),Z4708,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2166 u108 108),Z5787,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨Z2824,Z7031,Z2824,Z2824⟩⟩,⟨⟨Z773,Z3833,(R Z7815 u104 104),Z773⟩,⟨Z1533,Z5114,Z1533,Z1533⟩,⟨Z2353,Z6161,Z2353,Z2353⟩,⟨(R u57 Z2947 57),(R Z7149 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨Z326,Z3211,(R Z7377 u108 108),Z326⟩,⟨Z1011,Z4248,Z1011,Z1011⟩,⟨Z1788,Z5340,Z1788,Z1788⟩,⟨Z2568,Z6702,Z2568,Z2568⟩⟩,⟨⟨(R u91 Z544 91),Z3437,Z7638,(R u91 Z544 91)⟩,⟨Z1208,Z4528,Z1208,Z1208⟩,⟨(R u37 Z1915 37),Z5656,(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨Z2689,Z6980,Z2689,Z2689⟩⟩,⟨⟨Z701,Z3691,(R Z7737 u98 98),Z701⟩,⟨(R u27 Z1395 27),Z5012,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2224,Z5822,Z2224,Z2224⟩,⟨Z2859,Z7066,Z2859,Z2859⟩⟩,⟨⟨Z796,Z3876,Z796,Z796⟩,⟨(R u27 Z1554 27),Z5154,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2385,Z6308,Z2385,Z2385⟩,⟨(R u121 Z2979 121),Z7177,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3096,(R Z7240 u104 104),(R u65 Z27 65)⟩,⟨(R u65 Z859 65),Z4080,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1606,Z5180,Z1606,Z1606⟩,⟨Z2430,Z6480,Z2430,Z2430⟩⟩,⟨⟨(R u8 Z368 8),Z3296,(R (R Z7445 u98 98) u104 104),(R u8 Z368 8)⟩,⟨(R u86 (R u85 Z1122 85) 86),Z4303,(R u86 (R u85 Z1122 85) 86),(R u86 (R u85 Z1122 85) 86)⟩,⟨Z1830,Z5366,Z1830,Z1830⟩,⟨Z2632,Z6905,Z2632,Z2632⟩⟩,⟨⟨(R (R Z615 u68 68) u108 108),Z3546,Z7658,(R (R Z615 u68 68) u108 108)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4600,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z1999 101),Z5692,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2753,(R Z7001 u104 104),Z2753,Z2753⟩⟩,⟨⟨Z721,Z3758,(R (R Z7775 u64 64) u104 104),Z721⟩,⟨Z1450,Z5066,Z1450,Z1450⟩,⟨Z2276,Z6058,Z2276,Z2276⟩,⟨Z2896,Z7107,Z2896,Z2896⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u121 Z3144 121),(R Z7299 u104 104),(R u65 Z67 65)⟩,⟨(R u86 Z920 86),Z4144,(R u86 Z920 86),(R u86 Z920 86)⟩,⟨Z1648,Z5201,Z1648,Z1648⟩,⟨(R Z2456 u64 64),(R Z6558 u98 98),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z478,Z3312,(R (R Z7473 u64 64) u108 108),Z478⟩,⟨(R u86 Z1138 86),Z4420,(R u86 Z1138 86),(R u86 Z1138 86)⟩,⟨(R u37 Z1876 37),Z5390,(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨Z2657,Z6932,Z2657,Z2657⟩⟩,⟨⟨(R Z668 u69 69),Z3604,Z7675,(R Z668 u69 69)⟩,⟨Z1355,Z4660,Z1355,Z1355⟩,⟨Z2117,Z5768,Z2117,Z2117⟩,⟨(R u86 Z2795 86),(R Z7017 u108 108),(R u86 Z2795 86),(R u86 Z2795 86)⟩⟩,⟨⟨Z755,Z3814,(R Z7803 u104 104),Z755⟩,⟨Z1507,Z5084,Z1507,Z1507⟩,⟨Z2330,(R Z6098 u64 64),Z2330,Z2330⟩,⟨(R u121 Z2932 121),Z7125,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z159 4) 8),Z3196,Z7347,(R u8 (R u4 Z159 4) 8)⟩,⟨(R u91 Z971 91),Z4200,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5282,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u121 Z2529 121),(R Z6621 u104 104),(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨Z505,Z3375,(R (R Z7523 u98 98) u104 104),Z505⟩,⟨Z1184,Z4480,Z1184,Z1184⟩,⟨(R u101 Z1899 101),Z5532,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2676,Z6955,Z2676,Z2676⟩⟩,⟨⟨Z684,Z3645,(R Z7704 u64 64),Z684⟩,⟨(R u91 Z1382 91),Z4720,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2170,Z5796,Z2170,Z2170⟩,⟨Z2832,Z7038,Z2832,Z2832⟩⟩,⟨⟨Z780,Z3858,(R (R Z7822 u64 64) u108 108),Z780⟩,⟨(R u86 Z1537 86),Z5131,(R u86 Z1537 86),(R u86 Z1537 86)⟩,⟨Z2362,(R Z6206 u108 108),Z2362,Z2362⟩,⟨(R u57 Z2951 57),(R Z7153 u108 108),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R (R Z350 u69 69) u72 72),(R Z3234 u64 64),Z7399,(R (R Z350 u69 69) u72 72)⟩,⟨Z1026,Z4263,Z1026,Z1026⟩,⟨Z1812,Z5346,Z1812,Z1812⟩,⟨Z2585,Z6887,Z2585,Z2585⟩⟩,⟨⟨(R u91 Z554 91),Z3445,(R Z7642 u64 64),(R u91 Z554 91)⟩,⟨(R u8 Z1218 8),Z4544,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R (R Z1957 u98 98) u104 104),Z5673,(R (R Z1957 u98 98) u104 104),(R (R Z1957 u98 98) u104 104)⟩,⟨Z2693,(R Z6984 u104 104),Z2693,Z2693⟩⟩,⟨⟨Z705,Z3716,(R (R Z7744 u98 98) u104 104),Z705⟩,⟨(R u27 Z1399 27),Z5018,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2228,Z5850,Z2228,Z2228⟩,⟨Z2865,(R Z7072 u98 98),Z2865,Z2865⟩⟩,⟨⟨Z807,Z3882,Z807,Z807⟩,⟨(R u27 Z1564 27),Z5159,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2390,(R Z6320 u104 104),Z2390,Z2390⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7191,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37974 ok37974)
