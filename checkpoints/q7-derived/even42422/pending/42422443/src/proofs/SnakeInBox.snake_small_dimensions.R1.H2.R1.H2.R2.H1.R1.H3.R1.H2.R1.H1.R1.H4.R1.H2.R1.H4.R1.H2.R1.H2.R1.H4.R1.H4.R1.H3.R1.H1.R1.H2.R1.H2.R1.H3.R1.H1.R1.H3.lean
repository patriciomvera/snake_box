import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s30243 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277089) (lf 120959567364166) (lf 57349)) (node (lf 10805813401) (lf 98965375549492) (lf 10805813401) (lf 10805813401)) (node (lf 35738356162593) (lf 954868681635692608) (lf 35738356162593) (lf 35738356162593)) (node (lf 66528037642341) (lf 990868891083964428) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 13490266249) (lf 3457381) (lf 13490266249) (lf 13490266249)) (node (lf 8560118009301034123400) (lf 117660831187030) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1958095) (lf 12013797408) (lf 1958095) (lf 1958095)) (node (lf 13577380161132188991536) (lf 9445453623052120358932) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 117110136348821) (lf 756690508633669660) (lf 117110136348821) (lf 117110136348821)) (node (lf 11215908654132681343016) (lf 8412471985918548705304) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 48934106505241) (lf 9445426594857286320136) (lf 48934106505241) (lf 48934106505241)) (node (lf 9445854497302812360920) (lf 127553684439066) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 18143888187405) (lf 1026913083346157608) (lf 18143888187405) (lf 18143888187405)) (node (lf 12416622745) (lf 756691605259616286) (lf 12416622745) (lf 12416622745)) (node (lf 9371950412022486253726) (lf 8559955859918876213260) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 70926889590881) (lf 122056797306916) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 1204363) (lf 3326257) (lf 140752253354076) (lf 1204363)) (node (lf 55528894308389) (lf 1026927929907249210) (lf 55528894308389) (lf 55528894308389)) (node (lf 17248559265) (lf 109958679756872) (lf 17248559265) (lf 17248559265)) (node (lf 128108474212521) (lf 9445426598155821203470) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 148437157003279) (lf 3449251) (lf 148437157003279) (lf 148437157003279)) (node (lf 1417261) (lf 9329049696) (lf 1417261) (lf 1417261)) (node (lf 14430134419) (lf 14496981080) (lf 14430134419) (lf 14430134419)) (node (lf 2056403) (lf 108861583835156) (lf 2056403) (lf 2056403))) (node (node (lf 10671546503) (lf 1026927927893983260) (lf 10671546503) (lf 10671546503)) (node (lf 1482931) (lf 7822257240352062128152) (lf 1482931) (lf 1482931)) (node (lf 136903762026697) (lf 8117333079141820743688) (lf 136903762026697) (lf 136903762026697)) (node (lf 16846250171) (lf 6272631663363885400096) (lf 16846250171) (lf 16846250171))) (node (node (lf 10805813397) (lf 864785695783780396) (lf 10805813397) (lf 10805813397)) (node (lf 12550758555) (lf 8412490009113151242280) (lf 12550758555) (lf 12550758555)) (node (lf 15772475619) (lf 6493974566855176880140) (lf 15772475619) (lf 15772475619)) (node (lf 141304291852480) (lf 1153011673151143972) (lf 141304291852480) (lf 141304291852480)))) (node (node (node (lf 10000375941) (lf 3350935) (lf 8560289168072744091736) (lf 10000375941)) (node (lf 8412526040113757855876) (lf 1035935129564659776) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 8486466157489704943750) (lf 9150621013826612281444) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 68726792429613) (lf 118756785979406) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 11879587977) (lf 711652313336627224) (lf 11879587977) (lf 11879587977)) (node (lf 11879686309) (lf 1144039659006836836) (lf 11879686309) (lf 11879686309)) (node (lf 1098999269854716114) (lf 17181892736) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 16980582645) (lf 990873289130475540) (lf 16980582645) (lf 16980582645))) (node (node (lf 119307280507029) (lf 837756401438113822) (lf 119307280507029) (lf 119307280507029)) (node (lf 16443154581) (lf 1116976278525575192) (lf 16443154581) (lf 16443154581)) (node (lf 14698569883) (lf 891787500258377736) (lf 14698569883) (lf 14698569883)) (node (lf 17249050845) (lf 8560081971703559094304) (lf 17249050845) (lf 17249050845))) (node (node (lf 88521357615255) (lf 1135014320024813612) (lf 88521357615255) (lf 88521357615255)) (node (lf 16980123829) (lf 8486529186987256873000) (lf 16980123829) (lf 16980123829)) (node (lf 134155989721252) (lf 6494019602851450667020) (lf 134155989721252) (lf 134155989721252)) (node (lf 3293449) (lf 8117540263416377835562) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11208351879) (lf 3473749) (lf 11208351879) (lf 11208351879)) (node (lf 26940786647049) (lf 1144024265844047944) (lf 26940786647049) (lf 26940786647049)) (node (lf 1044953874296258696) (lf 9395658764) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1144045712696983726) (lf 7969687075554907602964) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 7748434236364146507923) (lf 963853892469833752) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8781505959783715651750) (lf 1144052853146370172) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 122609976631495) (lf 630578721870413832) (lf 122609976631495) (lf 122609976631495)) (node (lf 2023655) (lf 8781388854094412939290) (lf 2023655) (lf 2023655))) (node (node (lf 32437673615379) (lf 1135014319085289502) (lf 32437673615379) (lf 32437673615379)) (node (lf 2023591) (lf 6420241642551826022428) (lf 2023591) (lf 2023591)) (node (lf 138553297895580) (lf 78074720927756) (lf 138553297895580) (lf 138553297895580)) (node (lf 9445881521099734106302) (lf 9445705831228323332128) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 35736342749209) (lf 1116988374428614702) (lf 35736342749209) (lf 35736342749209)) (node (lf 8523358271) (lf 94565516967980) (lf 8523358271) (lf 8523358271)) (node (lf 131407143297191) (lf 118756651761676) (lf 131407143297191) (lf 131407143297191)) (node (lf 3277077) (lf 11812044848) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 286727) (lf 3309861) (lf 130855172161606) (lf 286727)) (node (lf 1335331) (lf 1135006071473012788) (lf 1335331) (lf 1335331)) (node (lf 11806208975238511067168) (lf 1144019866924875840) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 57731139051561) (lf 999876090338721804) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 1171595) (lf 3285391) (lf 1171595) (lf 1171595)) (node (lf 32438747488291) (lf 1035945575126450262) (lf 32438747488291) (lf 32438747488291)) (node (lf 13893165199) (lf 972867687452180516) (lf 13893165199) (lf 13893165199)) (node (lf 958547) (lf 8560027921910960783380) (lf 958547) (lf 958547))) (node (node (lf 7822230218758660702340) (lf 783712106397941788) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11216124835161333661736) (lf 7822194189957278826520) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 53332287332377) (lf 8191075019440519381000) (lf 53332287332377) (lf 53332287332377)) (node (lf 9445854497302006923448) (lf 8117540254620284813338) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 10478164982626875818004) (lf 107213658914856) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 16711688377) (lf 774706003769131038) (lf 16711688377) (lf 16711688377)) (node (lf 53332690018337) (lf 5903651734897633214476) (lf 53332690018337) (lf 53332690018337)) (node (lf 70926889394241) (lf 140748495257636) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 1597587) (lf 3473717) (lf 140752387571806) (lf 1597587)) (node (lf 88255274414894044026257412) (lf 1135009370007896122) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1728707) (lf 9150548947436481200212) (lf 1728707) (lf 1728707)) (node (lf 1049465172316979368) (lf 9445453619753585475598) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 7600842271574514024582) (lf 3391869) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 24741897609229) (lf 138547794247776) (lf 24741897609229) (lf 24741897609229)) (node (lf 12544308438262711230546) (lf 14765416540) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 9224480056518695862450) (lf 127553281785876) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1253401) (lf 107212853608476) (lf 1253401) (lf 1253401)) (node (lf 1482805) (lf 7896107267041817853976) (lf 1482805) (lf 1482805)) (node (lf 1117012018962530504) (lf 96766150443016) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 70926889492573) (lf 8191093047033168429088) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 10537312397) (lf 954870334929666092) (lf 10537312397) (lf 10537312397)) (node (lf 12953542837) (lf 8412553059507934543912) (lf 12953542837) (lf 12953542837)) (node (lf 1876069) (lf 8117288045344570212364) (lf 1876069) (lf 1876069)) (node (lf 3227907) (lf 8117360119431282688042) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1006706695) (lf 3473729) (lf 9445777919608686968920) (lf 1006706695)) (node (lf 6912548903) (lf 1116999922857476160) (lf 6912548903) (lf 6912548903)) (node (lf 57729259986953) (lf 1135043453861691504) (lf 57729259986953) (lf 57729259986953)) (node (lf 69826572574823) (lf 9530343438) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 792721504878035080) (lf 774702708119928856) (lf 792721504878035080) (lf 792721504878035080)) (node (lf 1433647) (lf 1135033563021803622) (lf 1433647) (lf 1433647)) (node (lf 1098999269653364884) (lf 1153040260453556312) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16980549861) (lf 1071938082557493268) (lf 16980549861) (lf 16980549861))) (node (node (lf 101715094446217) (lf 963857191004717086) (lf 101715094446217) (lf 101715094446217)) (node (lf 1515699) (lf 6420178592157042720796) (lf 1515699) (lf 1515699)) (node (lf 53332555767837) (lf 972852293551194120) (lf 53332555767837) (lf 53332555767837)) (node (lf 70927023726687) (lf 122056528871456) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 122606218076303) (lf 864786795295408174) (lf 122606218076303) (lf 122606218076303)) (node (lf 12148121757) (lf 9150620980841263448104) (lf 12148121757) (lf 12148121757)) (node (lf 61029942616135) (lf 765688909715030028) (lf 61029942616135) (lf 61029942616135)) (node (lf 3244301) (lf 9445705836725881471018) (lf 3244301) (lf 3244301)))) (node (node (node (lf 7305658333200028598407) (lf 3195229) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 89464347826477860678582308) (lf 1026937272601968724) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1695883) (lf 972854491231969292) (lf 1695883) (lf 1695883)) (node (lf 62129856946281) (lf 8781343814799604269076) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 46731190542357) (lf 1026904287253135384) (lf 46731190542357) (lf 46731190542357)) (node (lf 8781505959233624260750) (lf 6420169582758764707864) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9076798002144061571222) (lf 6051198663690790535176) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 113643749955258445950943320) (lf 7969759136447480545306) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 6862900449933387776138) (lf 878296496611885096) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 4362543157) (lf 9297933718055750565916) (lf 4362543157) (lf 4362543157)) (node (lf 69825498701855) (lf 8559928838321111941132) (lf 69825498701855) (lf 69825498701855)) (node (lf 2105473) (lf 93469494558756) (lf 2105473) (lf 2105473))) (node (node (lf 53328528777241) (lf 1144021519413788718) (lf 53328528777241) (lf 53328528777241)) (node (lf 8523341855) (lf 1116987273641852972) (lf 8523341855) (lf 8523341855)) (node (lf 9076870068535266164902) (lf 9396125708) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3490073) (lf 8117540266714912718896) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1138821) (lf 3162411) (lf 127557845188696) (lf 1138821)) (node (lf 11208532131) (lf 864793392365174842) (lf 11208532131) (lf 11208532131)) (node (lf 96718788228421268019740704) (lf 9298276011418640646208) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 66527500509225) (lf 81373390077966) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1206988891270258692) (lf 3457393) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 1342104577746755618) (lf 1117010368419266646) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 1695945) (lf 12013928496) (lf 1695945) (lf 1695945)) (node (lf 2023669) (lf 8117333085738890510356) (lf 2023669) (lf 2023669))) (node (node (lf 2080579607) (lf 864776899690758172) (lf 2080579607) (lf 2080579607)) (node (lf 12953460911) (lf 9150359763266782461976) (lf 12953460911) (lf 12953460911)) (node (lf 66526963769369) (lf 90169080578056) (lf 66526963769369) (lf 66526963769369)) (node (lf 8523833403) (lf 8560280126788628873242) (lf 8523833403) (lf 8523833403))) (node (node (lf 10805813403) (lf 1135014319756378152) (lf 10805813403) (lf 10805813403)) (node (lf 9150449853405299277976) (lf 783713203023888414) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 70925010313249) (lf 7969687071156861091852) (lf 70925010313249) (lf 70925010313249)) (node (lf 70926084087873) (lf 8781623046772594769956) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 872488965) (lf 3408183) (lf 15972810860) (lf 872488965)) (node (lf 125905692598437) (lf 954868683447631936) (lf 125905692598437) (lf 125905692598437)) (node (lf 1468220762355195910) (lf 1117010363385905238) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 16846282987) (lf 7969759129850410778638) (lf 16846282987) (lf 16846282987))) (node (node (lf 1171597) (lf 3359103) (lf 1171597) (lf 1171597)) (node (lf 59926672416805) (lf 1035953267949748324) (lf 59926672416805) (lf 59926672416805)) (node (lf 12544308438262711230484) (lf 15570722920) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 8121131093) (lf 891794097328144404) (lf 8121131093) (lf 8121131093))) (node (node (lf 48930482233353) (lf 1135014318951071772) (lf 48930482233353) (lf 48930482233353)) (node (lf 11363716797751741530132) (lf 954846691403137048) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1117012018828214424) (lf 118756383326216) (lf 1117012018828214424) (lf 1117012018828214424)) (node (lf 14020102025499227553884) (lf 93469226123296) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 8117288054694580748428) (lf 1026915282369413164) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12550840493) (lf 9298023796645367906344) (lf 12550840493) (lf 12550840493)) (node (lf 13134604257418583777378) (lf 6272631652368769122316) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 3449251) (lf 118758665027626) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1543626759) (lf 3162439) (lf 8781650099156684619868) (lf 1543626759)) (node (lf 11745419427) (lf 1144021520621748288) (lf 11745419427) (lf 11745419427)) (node (lf 13490512009) (lf 12013600776) (lf 13490512009) (lf 13490512009)) (node (lf 1648386740367253606) (lf 8191327224318187470862) (lf 1648386740367253606) (lf 1648386740367253606))) (node (node (lf 1812127763) (lf 810731505138958360) (lf 1812127763) (lf 1812127763)) (node (lf 25841409253391) (lf 138547794247792) (lf 25841409253391) (lf 25841409253391)) (node (lf 52232641470535) (lf 5903588682303826657288) (lf 52232641470535) (lf 52232641470535)) (node (lf 16443547829) (lf 87971265249306) (lf 16443547829) (lf 16443547829))) (node (node (lf 6789122479188201341064) (lf 1026907585788018718) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 2023609) (lf 711654510547943452) (lf 2023609) (lf 2023609)) (node (lf 12839492374438441811996) (lf 8781641045777941495816) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 115457101795695841518534718) (lf 140748226822176) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 8191210140627843104918) (lf 963865987097739310) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 864793395117523100) (lf 9372080988917983051816) (lf 864793395117523100) (lf 864793395117523100)) (node (lf 61029808136231) (lf 7969786150348663422988) (lf 61029808136231) (lf 61029808136231)) (node (lf 3211535) (lf 1071950177185398826) (lf 3211535) (lf 3211535)))) (node (node (node (lf 9740205143286557491204) (lf 3318163) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 101716705222821) (lf 116557561593940) (lf 101716705222821) (lf 101716705222821)) (node (lf 1794187) (lf 12013649934) (lf 1794187) (lf 1794187)) (node (lf 62129856913457) (lf 87970862596116) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 83418980732527781374738436) (lf 83572212760600) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 62125695688749) (lf 702645112269930520) (lf 62125695688749) (lf 62125695688749)) (node (lf 1777753) (lf 8117233999950018412552) (lf 1777753) (lf 1777753)) (node (lf 113643749955258445145505848) (lf 96767358402586) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 8043618172539877081226) (lf 878300894658461736) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 4362543145) (lf 783712104586002460) (lf 4362543145) (lf 4362543145)) (node (lf 12913288357932668993566) (lf 6051198665889813790732) (lf 12913288357932668993566) (lf 12913288357932668993566)) (node (lf 70927023841345) (lf 8781415881189735350308) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 10625756950164884652056) (lf 954862086377865268) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 17114341567) (lf 7822284274044454305838) (lf 17114341567) (lf 17114341567)) (node (lf 66527500755045) (lf 8191246158425383026700) (lf 66527500755045) (lf 66527500755045)) (node (lf 3277083) (lf 8781623053369664536624) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 1138823) (lf 3178801) (lf 122060555403356) (lf 1138823)) (node (lf 8338730055520019054755) (lf 963872584167505978) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12953526449) (lf 9150539933640156676168) (lf 12953526449) (lf 12953526449)) (node (lf 136904835915945) (lf 6493947546356924235790) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1171471) (lf 3252619) (lf 1171471) (lf 1171471)) (node (lf 6862972516324592599178) (lf 1144031966183538774) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14430150867) (lf 13288128563) (lf 14430150867) (lf 14430150867)) (node (lf 2007219) (lf 96766955749396) (lf 2007219) (lf 2007219))) (node (node (lf 10268893319) (lf 963856091493089308) (lf 10268893319) (lf 10268893319)) (node (lf 864788446912544936) (lf 7822203197156533583896) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 119311441764505) (lf 738665112927502344) (lf 119311441764505) (lf 119311441764505)) (node (lf 16980598971) (lf 8781650062872800903194) (lf 16980598971) (lf 16980598971))) (node (node (lf 121506572230805) (lf 810742500255236140) (lf 121506572230805) (lf 121506572230805)) (node (lf 11585104751532957909034) (lf 900806793335734302) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1859683) (lf 8781343810401557757964) (lf 1859683) (lf 1859683)) (node (lf 141304224751809) (lf 9445723847825856102436) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 2483134469) (lf 3391803) (lf 1044943972449714246) (lf 2483134469)) (node (lf 8412526040113757855906) (lf 105562445185088) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 127008023044231) (lf 1135043453861691488) (lf 127008023044231) (lf 127008023044231)) (node (lf 1126030764498763946) (lf 8191147080333092323342) (lf 1126030764498763946) (lf 1126030764498763946))) (node (node (lf 1450127) (lf 3506559) (lf 1450127) (lf 1450127)) (node (lf 11879686315) (lf 1117018061242564708) (lf 11879686315) (lf 11879686315)) (node (lf 134705007239381) (lf 15972810803) (lf 134705007239381) (lf 134705007239381)) (node (lf 8389566517) (lf 972858890620960788) (lf 8389566517) (lf 8389566517))) (node (node (lf 84628054252200188107210760) (lf 774706006654812190) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12416622741) (lf 1026904284635856920) (lf 12416622741) (lf 12416622741)) (node (lf 14832853147) (lf 9127690248) (lf 14832853147) (lf 14832853147)) (node (lf 17249050875) (lf 7305703374689027883040) (lf 17249050875) (lf 17249050875))) (node (node (lf 52229017165839) (lf 107213927350316) (lf 52229017165839) (lf 52229017165839)) (node (lf 16980074669) (lf 1026913080728879144) (lf 16980074669) (lf 16980074669)) (node (lf 134155989721314) (lf 7969732107153134878732) (lf 134155989721314) (lf 134155989721314)) (node (lf 3178761) (lf 11409391658) (lf 3178761) (lf 3178761)))) (node (node (node (lf 10134560903) (lf 3293511) (lf 1071978764487721054) (lf 10134560903)) (node (lf 15503515783) (lf 1035937874786959432) (lf 15503515783) (lf 15503515783)) (node (lf 15638143177) (lf 1152996279988445192) (lf 15638143177) (lf 15638143177)) (node (lf 140203773485231) (lf 5903651739295679725588) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14161191059) (lf 878307490654584856) (lf 14161191059) (lf 14161191059)) (node (lf 105015105904783) (lf 1135043454868357240) (lf 105015105904783) (lf 105015105904783)) (node (lf 119311441748167) (lf 7305541231908302716936) (lf 119311441748167) (lf 119311441748167)) (node (lf 974951) (lf 6493992588950267789338) (lf 974951) (lf 974951))) (node (node (lf 7969822190145161576584) (lf 86870747643934) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1564839) (lf 7084306414808068325404) (lf 1564839) (lf 1564839)) (node (lf 138553297944788) (lf 1152996279988355080) (lf 138553297944788) (lf 138553297944788)) (node (lf 141304358756543) (lf 8191327234213792120864) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 1318945) (lf 1026927929101942830) (lf 1318945) (lf 1318945)) (node (lf 1135009372759752860) (lf 9150539918246993887276) (lf 1135009372759752860) (lf 1135009372759752860)) (node (lf 128108608643271) (lf 792710507479302156) (lf 128108608643271) (lf 128108608643271)) (node (lf 3326223) (lf 118759067680816) (lf 3326223) (lf 3326223)))) (node (node (node (lf 9740205152083657170948) (lf 3514795) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 6789194545579406164104) (lf 1135023663659057236) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 761869) (lf 806241100657721370) (lf 761869) (lf 761869)) (node (lf 70926084186161) (lf 8191075026037589147668) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 99516339658901) (lf 1134990678310223896) (lf 99516339658901) (lf 99516339658901)) (node (lf 35737416605737) (lf 7822131139562495524888) (lf 35737416605737) (lf 35737416605737)) (node (lf 53332287348809) (lf 84671522357256) (lf 53332287348809) (lf 53332287348809)) (node (lf 136905641107641) (lf 108861986488346) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 51129505521691) (lf 954870334661230632) (lf 51129505521691) (lf 51129505521691)) (node (lf 8120639529) (lf 7822320292945868685340) (lf 8120639529) (lf 8120639529)) (node (lf 1004422578034032798) (lf 7305577262904345001996) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 70927023743073) (lf 792723701618835492) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 10805829789) (lf 98965375418420) (lf 10805829789) (lf 10805829789)) (node (lf 12819226783) (lf 1035923578652721198) (lf 12819226783) (lf 12819226783)) (node (lf 62129454243881) (lf 8560262104693537964044) (lf 62129454243881) (lf 62129454243881)) (node (lf 3440927) (lf 8781641067768174051376) (lf 3440927) (lf 3440927)))))) (node (node (node (node (node (lf 155653) (lf 3293473) (lf 122059079008326) (lf 155653)) (node (lf 12953329821) (lf 107214464221236) (lf 12953329821) (lf 12953329821)) (node (lf 70922862583841) (lf 105560633245760) (lf 70922862583841) (lf 70922862583841)) (node (lf 62129454227497) (lf 8781641047976964751372) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 110512261243017) (lf 3424615) (lf 110512261243017) (lf 110512261243017)) (node (lf 8560118009301034107016) (lf 1026938372113596502) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1695887) (lf 16577200160) (lf 1695887) (lf 1695887)) (node (lf 974965) (lf 90169885884436) (lf 974965) (lf 974965))) (node (node (lf 6641530511650192507012) (lf 878294296783290396) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11216124826914795126824) (lf 756688307798474776) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 66526426882073) (lf 6493974564656153624584) (lf 66526426882073) (lf 66526426882073)) (node (lf 9445854497302812360888) (lf 10335649818) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 51129505521685) (lf 1026927928699289640) (lf 51129505521685) (lf 51129505521685)) (node (lf 16711622837) (lf 8412471989217083588638) (lf 16711622837) (lf 16711622837)) (node (lf 53332690051161) (lf 666609717912698892) (lf 53332690051161) (lf 53332690051161)) (node (lf 70926889590849) (lf 127554355527716) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 1335435) (lf 3375413) (lf 127558247841886) (lf 1335435)) (node (lf 55528894341157) (lf 102263910432826) (lf 55528894341157) (lf 55528894341157)) (node (lf 141300197695665) (lf 1117002666804510792) (lf 141300197695665) (lf 141300197695665)) (node (lf 136904835670185) (lf 87970459942926) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 1215997190170861574) (lf 3473785) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 26941055131685) (lf 13087146080) (lf 26941055131685) (lf 26941055131685)) (node (lf 8043744303020015894674) (lf 14496489560) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1859795) (lf 118757188632596) (lf 1859795) (lf 1859795))) (node (node (lf 14429708439) (lf 1035913685531148316) (lf 14429708439) (lf 14429708439)) (node (lf 1532083) (lf 7822284261949826400280) (lf 1532083) (lf 1532083)) (node (lf 119311307448473) (lf 8191120055436793167880) (lf 119311307448473) (lf 119311307448473)) (node (lf 16846119099) (lf 90170691190816) (lf 16846119099) (lf 16846119099))) (node (node (lf 121506840682645) (lf 878307491996762156) (lf 121506840682645) (lf 121506840682645)) (node (lf 16845856939) (lf 774711502401011752) (lf 16845856939) (lf 16845856939)) (node (lf 15504007331) (lf 87970325725196) (lf 15504007331) (lf 15504007331)) (node (lf 141304157634752) (lf 9445804912619148918820) (lf 141304157634752) (lf 141304157634752)))) (node (node (node (lf 11074117765) (lf 3375425) (lf 999917871780577368) (lf 11074117765)) (node (lf 1368103) (lf 105562445316160) (lf 1368103) (lf 1368103)) (node (lf 1646665) (lf 1117018059967430756) (lf 1646665) (lf 1646665)) (node (lf 7315693613) (lf 120955809267726) (lf 7315693613) (lf 7315693613))) (node (node (lf 1319049) (lf 878288798956634136) (lf 1319049) (lf 1319049)) (node (lf 11879686285) (lf 1144039662764933220) (lf 11879686285) (lf 11879686285)) (node (lf 990910679573217428) (lf 999917872518774872) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 16712114405) (lf 8781641052375011262484) (lf 16712114405) (lf 16712114405))) (node (node (lf 88520954912905) (lf 864777999202385950) (lf 88520954912905) (lf 88520954912905)) (node (lf 9002839869819446395028) (lf 1134990677303492632) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16846119067) (lf 8117540244724680163336) (lf 16846119067) (lf 16846119067)) (node (lf 16980549853) (lf 108862389141536) (lf 16980549853) (lf 16980549853))) (node (node (lf 105014166282395) (lf 1144008872681259052) (lf 105014166282395) (lf 105014166282395)) (node (lf 12953428125) (lf 1026913081534218280) (lf 12953428125) (lf 12953428125)) (node (lf 1892455) (lf 93467883945996) (lf 1892455) (lf 1892455)) (node (lf 3326217) (lf 8191327239711350259754) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13355835527) (lf 3490133) (lf 13355835527) (lf 13355835527)) (node (lf 57727649128485) (lf 963886881576763476) (lf 57727649128485) (lf 57727649128485)) (node (lf 1695939) (lf 12013633548) (lf 1695939) (lf 1695939)) (node (lf 1076488969238724782) (lf 8117261028144852451348) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1220629) (lf 963877532842246168) (lf 1220629) (lf 1220629)) (node (lf 8781442908838841073806) (lf 1144052856904466556) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 122609976631447) (lf 5460875831733246869512) (lf 122609976631447) (lf 122609976631447)) (node (lf 2023639) (lf 9445471640749164757018) (lf 2023639) (lf 2023639))) (node (node (lf 1270031589472165906) (lf 1144001176099864606) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 2023575) (lf 7822194192156302082076) (lf 2023575) (lf 2023575)) (node (lf 1826911) (lf 7305550241306580729868) (lf 1826911) (lf 1826911)) (node (lf 9445881521099733975230) (lf 990879886200242208) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 53328528793625) (lf 1116999921649516590) (lf 53328528793625) (lf 53328528793625)) (node (lf 4228341791) (lf 1116987273641721900) (lf 4228341791) (lf 4228341791)) (node (lf 9076870068535266394310) (lf 120955675049996) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3375385) (lf 130853695766576) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 286739) (lf 3375401) (lf 140750776959046) (lf 286739)) (node (lf 2885984291) (lf 1135014320561684532) (lf 2885984291) (lf 2885984291)) (node (lf 11806492703664705568816) (lf 1116998268758130752) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 66528037642313) (lf 8781650055176219508748) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1269899) (lf 3309935) (lf 1269899) (lf 1269899)) (node (lf 10994520702001000833058) (lf 117657073221718) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 16040845519) (lf 12013879338) (lf 16040845519) (lf 16040845519)) (node (lf 958515) (lf 8781388850795878055956) (lf 958515) (lf 958515))) (node (node (lf 7822230220957683957892) (lf 878297595318222876) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11879702701) (lf 774702705234247704) (lf 11879702701) (lf 11879702701)) (node (lf 66526426865689) (lf 8560009900915381501960) (lf 66526426865689) (lf 66526426865689)) (node (lf 2056315) (lf 8191327230915257237530) (lf 2056315) (lf 2056315))) (node (node (lf 10478164982626875817996) (lf 1116985075893731368) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 12416524441) (lf 9371720695450234617886) (lf 12416524441) (lf 12416524441)) (node (lf 70925010329633) (lf 6493947545257412608012) (lf 70925010329633) (lf 70925010329633)) (node (lf 70926621089889) (lf 8117540260117842952228) (lf 70926621089889) (lf 70926621089889)))) (node (node (node (lf 1597603) (lf 3506485) (lf 15570141288) (lf 1597603)) (node (lf 95119098552483) (lf 1135014320964337722) (lf 95119098552483) (lf 95119098552483)) (node (lf 1859779) (lf 116555749523540) (lf 1859779) (lf 1859779)) (node (lf 1117020816129196200) (lf 90169483231246) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 9597722761) (lf 3416479) (lf 9597722761) (lf 9597722761)) (node (lf 59926403964965) (lf 138551552344160) (lf 59926403964965) (lf 59926403964965)) (node (lf 12544200349672429731860) (lf 14899634270) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 2007157) (lf 9932996628) (lf 2007157) (lf 2007157))) (node (node (lf 18143619751945) (lf 1116978478823964700) (lf 18143619751945) (lf 18143619751945)) (node (lf 64324987297813) (lf 900803494800850968) (lf 64324987297813) (lf 64324987297813)) (node (lf 977398781112287384) (lf 7969786148149640167432) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 114852675792889672658419804) (lf 8560027928508030550048) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 121506572181645) (lf 963864887586111532) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953542829) (lf 7822284270745919422504) (lf 12953542829) (lf 12953542829)) (node (lf 59930162520101) (lf 8560009903114404757516) (lf 59930162520101) (lf 59930162520101)) (node (lf 3293443) (lf 8560081977201117233194) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1543577607) (lf 3506497) (lf 1071975465952837720) (lf 1543577607)) (node (lf 3154436131) (lf 1135012668542779456) (lf 3154436131) (lf 3154436131)) (node (lf 57730333745161) (lf 1144050653250650224) (lf 57730333745161) (lf 57730333745161)) (node (lf 62129856897071) (lf 130851414065166) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1204243) (lf 878296495538143256) (lf 1204243) (lf 1204243)) (node (lf 26941189349391) (lf 1144040762276560998) (lf 26941189349391) (lf 26941189349391)) (node (lf 1098999269854716052) (lf 5239505895649074839560) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 16980549845) (lf 1153002877058121748) (lf 16980549845) (lf 16980549845))) (node (node (lf 119307280490633) (lf 963877533244899358) (lf 119307280490633) (lf 119307280490633)) (node (lf 1564857) (lf 7084261378811794538524) (lf 1564857) (lf 1564857)) (node (lf 68725987057693) (lf 9445705818034183798792) (lf 68725987057693) (lf 68725987057693)) (node (lf 115457138711704186634747966) (lf 127554087092256) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 122608365592731) (lf 878307492130979886) (lf 122608365592731) (lf 122608365592731)) (node (lf 16980025517) (lf 1116985074618597416) (lf 16980025517) (lf 16980025517)) (node (lf 61029942616103) (lf 9445498654650347634700) (lf 61029942616103) (lf 61029942616103)) (node (lf 3260685) (lf 990885383758381098) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1122313) (lf 3162463) (lf 1122313) (lf 1122313)) (node (lf 89464347826477860678582280) (lf 1026937276360065108) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1794243) (lf 972854493312647180) (lf 1794243) (lf 1794243)) (node (lf 70926084202605) (lf 6051252713483388846100) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 46732801155093) (lf 1026927927625547800) (lf 46732801155093) (lf 46732801155093)) (node (lf 1450033) (lf 7084252369413516525592) (lf 1450033) (lf 1450033)) (node (lf 9076770979996205891734) (lf 6493920521460625080328) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 113643749955258445950943288) (lf 8117333089037425393690) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 8043492070650799079562) (lf 783718703467708456) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 3825639465) (lf 7084333436405832597532) (lf 3825639465) (lf 3825639465)) (node (lf 69825364418591) (lf 9445372553860781031436) (lf 69825364418591) (lf 69825364418591)) (node (lf 70927023841401) (lf 7969759141945038684196) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 53330676293661) (lf 864790093830291508) (lf 53330676293661) (lf 53330676293661)) (node (lf 12953575611) (lf 1135001672419770412) (lf 12953575611) (lf 12953575611)) (node (lf 9076870067985174806694) (lf 130851279847436) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3162395) (lf 8191327243009885143088) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 1204357) (lf 3195179) (lf 14496399448) (lf 1204357)) (node (lf 11476967587) (lf 878307492936286266) (lf 11476967587) (lf 11476967587)) (node (lf 12953575601) (lf 9372062987713613070400) (lf 12953575601) (lf 12953575601)) (node (lf 128108608659657) (lf 7969660050658608447502) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 10537246853) (lf 3482023) (lf 10537246853) (lf 10537246853)) (node (lf 1342104577880973346) (lf 1135024763170685014) (lf 1342104577880973346) (lf 1342104577880973346)) (node (lf 1687752) (lf 16577331248) (lf 1687752) (lf 1687752)) (node (lf 2056437) (lf 8560054943508725055508) (lf 2056437) (lf 2056437))) (node (node (lf 5838675991) (lf 878307490923020316) (lf 5838675991) (lf 5838675991)) (node (lf 11879686313) (lf 9297933715856727310360) (lf 11879686313) (lf 11879686313)) (node (lf 66526426767385) (lf 7969732104954111623176) (lf 66526426767385) (lf 66526426767385)) (node (lf 17114833147) (lf 8781641055673546145818) (lf 17114833147) (lf 17114833147))) (node (node (lf 121506840682651) (lf 1144021519011135528) (lf 121506840682651) (lf 121506840682651)) (node (lf 1531963) (lf 783713204097630238) (lf 1531963) (lf 1531963)) (node (lf 70925010280481) (lf 8117261023746805940236) (lf 70925010280481) (lf 70925010280481)) (node (lf 141304359002361) (lf 9445705833427346587684) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 1409359877) (lf 3424567) (lf 17180917868) (lf 1409359877)) (node (lf 125906229469349) (lf 954870336271843392) (lf 125906229469349) (lf 125906229469349)) (node (lf 1468229558448218118) (lf 136347495825504) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 16040943787) (lf 96766553096206) (lf 16040943787) (lf 16040943787))) (node (node (lf 11879440521) (lf 3383707) (lf 11879440521) (lf 11879440521)) (node (lf 59926672416781) (lf 1035953271707844708) (lf 59926672416781) (lf 59926672416781)) (node (lf 121510599237843) (lf 16577790056) (lf 121510599237843) (lf 121510599237843)) (node (lf 8121131061) (lf 8117540251321749930004) (lf 8121131061) (lf 8121131061))) (node (node (lf 84628054144109948558278664) (lf 1144000076588236828) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 93091568007182266614972436) (lf 9371900836136794882072) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14967087323) (lf 120955406614536) (lf 14967087323) (lf 14967087323)) (node (lf 14020088513050675347548) (lf 7969759139746015428640) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1302559) (lf 1026927928967725100) (lf 1302559) (lf 1302559)) (node (lf 12550840477) (lf 9371810772940340330536) (lf 12550840477) (lf 12550840477)) (node (lf 13134604255219359170596) (lf 6493992581253686394892) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3514795) (lf 120957688315946) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2617368583) (lf 3211591) (lf 8781695135152958406748) (lf 2617368583)) (node (lf 15503515811) (lf 954873081494143048) (lf 15503515811) (lf 15503515811)) (node (lf 128107668906183) (lf 16577003528) (lf 128107668906183) (lf 128107668906183)) (node (lf 1648379043718676526) (lf 9445705821332718682126) (lf 1648379043718676526) (lf 1648379043718676526))) (node (node (lf 5570256915) (lf 878300893584719896) (lf 5570256915) (lf 5570256915)) (node (lf 61026049810447) (lf 138551552344176) (lf 61026049810447) (lf 61026049810447)) (node (lf 52232641372183) (lf 6051162634893771505672) (lf 52232641372183) (lf 52232641372183)) (node (lf 16443416757) (lf 7969714100451206758426) (lf 16443416757) (lf 16443416757))) (node (node (lf 7969714099905612644488) (lf 1026927928028200990) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1564851) (lf 9371657643955939688476) (lf 1564851) (lf 1564851)) (node (lf 139103053766869) (lf 8781650052977196253192) (lf 139103053766869) (lf 139103053766869)) (node (lf 141304358985967) (lf 8191246169420499304480) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 8191210140627843104910) (lf 95666840535086) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1135012671697354924) (lf 783720899605282860) (lf 1135012671697354924) (lf 1135012671697354924)) (node (lf 108203214782563847118798886) (lf 8117360102938608271372) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3244303) (lf 1153014971686027306) (lf 3244303) (lf 3244303)))) (node (node (node (lf 9740205152082650513412) (lf 3342687) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 128104984289445) (lf 116561319690324) (lf 128104984289445) (lf 128104984289445)) (node (lf 1925259) (lf 16577052686) (lf 1925259) (lf 1925259)) (node (lf 70926084202545) (lf 7305631310497920057364) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 86321931657363) (lf 107212585173016) (lf 86321931657363) (lf 86321931657363)) (node (lf 35737416622121) (lf 6198817661073102192664) (lf 35737416622121) (lf 35737416622121)) (node (lf 53332287348821) (lf 8191020976244990836744) (lf 53332287348821) (lf 53332287348821)) (node (lf 141303956283625) (lf 7969786158045244817434) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1286173) (lf 878304193193394216) (lf 1286173) (lf 1286173)) (node (lf 4362543129) (lf 7822284264148849655836) (lf 4362543129) (lf 4362543129)) (node (lf 140202699612375) (lf 6272559594774731063308) (lf 140202699612375) (lf 140202699612375)) (node (lf 70927023808625) (lf 9445498667844487168036) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 10625756967207516225564) (lf 954870335466537012) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 12819325103) (lf 864786792409727022) (lf 12819325103) (lf 12819325103)) (node (lf 57731273498697) (lf 8560181039900245147660) (lf 57731273498697) (lf 57731273498697)) (node (lf 3293467) (lf 8191345257408394657840) (lf 3293467) (lf 3293467))))) (node (node (node (node (lf 1204359) (lf 3211569) (lf 127558113624156) (lf 1204359)) (node (lf 1351717) (lf 102263910301754) (lf 1351717) (lf 1351717)) (node (lf 12953526433) (lf 963880277863219272) (lf 12953526433) (lf 12953526433)) (node (lf 128108608430249) (lf 84671925010446) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1215997190170861574) (lf 3375481) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 8633859947400709554314) (lf 125353654517856) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14698586323) (lf 13289021510) (lf 14698586323) (lf 14698586323)) (node (lf 2023635) (lf 7969786154746709934100) (lf 2023635) (lf 2023635))) (node (node (lf 14429659287) (lf 85771235885084) (lf 14429659287) (lf 14429659287)) (node (lf 434227) (lf 783709904489005080) (lf 434227) (lf 434227)) (node (lf 136903762043081) (lf 6494019600652427411464) (lf 136903762043081) (lf 136903762043081)) (node (lf 17114816747) (lf 1071941381092376602) (lf 17114816747) (lf 17114816747))) (node (node (lf 10537361549) (lf 878300894926897196) (lf 10537361549) (lf 10537361549)) (node (lf 11585104751532957909018) (lf 86868935573534) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6913040483) (lf 9445426597056309575692) (lf 6913040483) (lf 6913040483)) (node (lf 141304291885304) (lf 8560289139485441769508) (lf 141304291885304) (lf 141304291885304)))) (node (node (node (lf 2483200005) (lf 3440955) (lf 1071965570348187718) (lf 2483200005)) (node (lf 8412490009117514285188) (lf 107215269396544) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8486466157489772093634) (lf 1144050653250650208) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 68727060930661) (lf 8560081961807954444302) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1155209) (lf 3539327) (lf 1155209) (lf 1155209)) (node (lf 11611234469) (lf 1117018065000661092) (lf 11611234469) (lf 11611234469)) (node (lf 121510599237781) (lf 15973376110) (lf 121510599237781) (lf 121510599237781)) (node (lf 7852564565) (lf 8781623037976501747732) (lf 7852564565) (lf 7852564565))) (node (node (lf 84628054252200188107194376) (lf 878296495940796446) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 101716973625493) (lf 83570400690200) (lf 101716973625493) (lf 101716973625493)) (node (lf 14967070931) (lf 130851011411976) (lf 14967070931) (lf 14967070931)) (node (lf 16980599005) (lf 7969786161343779700768) (lf 16980599005) (lf 16980599005))) (node (node (lf 34636696870927) (lf 1116987274916986924) (lf 34636696870927) (lf 34636696870927)) (node (lf 16980074653) (lf 92366493712424) (lf 16980074653) (lf 16980074653)) (node (lf 127558718603428) (lf 8191093036038052151308) (lf 127558718603428) (lf 127558718603428)) (node (lf 3211529) (lf 130853293113386) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11208302727) (lf 3342663) (lf 1071984262045859944) (lf 11208302727)) (node (lf 8486285992611741450374) (lf 109960491827272) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14564270217) (lf 806222408020246540) (lf 14564270217) (lf 14564270217)) (node (lf 140203773452463) (lf 6051225691885624573972) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10403111059) (lf 900803497686532120) (lf 10403111059) (lf 10403111059)) (node (lf 131403384971407) (lf 1135043458626453624) (lf 131403384971407) (lf 131403384971407)) (node (lf 119311441748119) (lf 7969624018563054534664) (lf 119311441748119) (lf 119311441748119)) (node (lf 974935) (lf 90170288537626) (lf 974935) (lf 974935))) (node (node (lf 7969822190145161560200) (lf 107212987826206) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1564823) (lf 7822176177757792567324) (lf 1564823) (lf 1564823)) (node (lf 121510666338460) (lf 9445804897225986129928) (lf 121510666338460) (lf 121510666338460)) (node (lf 140204578824415) (lf 8560262115688654241824) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 18144022470681) (lf 1035935128356700206) (lf 18144022470681) (lf 18144022470681)) (node (lf 4362592315) (lf 9298113870836938735660) (lf 4362592315) (lf 4362592315)) (node (lf 131407277777095) (lf 8781442889593360089100) (lf 131407277777095) (lf 131407277777095)) (node (lf 3178773) (lf 120958090969136) (lf 3178773) (lf 3178773)))) (node (node (node (lf 11342520453) (lf 3539297) (lf 11342520453) (lf 11342520453)) (node (lf 8560118009301034123428) (lf 1135023667417153620) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 892941) (lf 12013748250) (lf 892941) (lf 892941)) (node (lf 70926084153393) (lf 8560009907512451268628) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 117108525703317) (lf 1135014318682636312) (lf 117108525703317) (lf 117108525703317)) (node (lf 62125695672361) (lf 711652310450946072) (lf 62125695672361) (lf 62125695672361)) (node (lf 66526963769431) (lf 7969687068957837836296) (lf 66526963769431) (lf 66526963769431)) (node (lf 141303956185305) (lf 118757591285786) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 15944730714125) (lf 963877533915988008) (lf 15944730714125) (lf 15944730714125)) (node (lf 8120639513) (lf 85769423945756) (lf 8120639513) (lf 8120639513)) (node (lf 1144036915530088606) (lf 7969660049559096819724) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 70927023743041) (lf 108862657576996) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 10805829785) (lf 1026919680415924276) (lf 10805829785) (lf 10805829785)) (node (lf 17114325167) (lf 95665028595758) (lf 17114325167) (lf 17114325167)) (node (lf 66527500755017) (lf 972854492574449676) (lf 66527500755017) (lf 66527500755017)) (node (lf 3178785) (lf 1044931877821808688) (lf 3178785) (lf 3178785)))))) (node (node (node (node (node (lf 286725) (lf 3195173) (lf 127556637229126) (lf 286725)) (node (lf 12953329817) (lf 1116991672963498036) (lf 12953329817) (lf 12953329817)) (node (lf 35737953509409) (lf 1116998268757999680) (lf 35737953509409) (lf 35737953509409)) (node (lf 66527500738633) (lf 9445723834631716569100) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 7379454317793297612932) (lf 3457383) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1400875) (lf 1026938375871692886) (lf 1400875) (lf 1400875)) (node (lf 14966972615) (lf 12013830180) (lf 14966972615) (lf 14966972615)) (node (lf 1007733) (lf 7969732111551181389844) (lf 1007733) (lf 1007733))) (node (node (lf 7822122132367603810436) (lf 774704907143184412) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11216124835161333678124) (lf 6420241640352802766872) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 53332287332425) (lf 87970057289736) (lf 53332287332425) (lf 53332287332425)) (node (lf 9445854497302812229816) (lf 130852219371546) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 51129505521677) (lf 1035935127954047016) (lf 51129505521677) (lf 51129505521677)) (node (lf 12953526441) (lf 6420241643651337650206) (lf 12953526441) (lf 12953526441)) (node (lf 70925010329693) (lf 8781316788803793485836) (lf 70925010329693) (lf 70925010329693)) (node (lf 70926889525345) (lf 11006738468) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 1597579) (lf 3391797) (lf 14899052638) (lf 1597579)) (node (lf 88253503491431971867082756) (lf 107214866874426) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 9445602264933327044768) (lf 1144024264971386952) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1117020816129425608) (lf 7969714093854136991758) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 10671480967) (lf 3187075) (lf 10671480967) (lf 10671480967)) (node (lf 26941055131661) (lf 136348770959456) (lf 26941055131661) (lf 26941055131661)) (node (lf 1744981) (lf 16577658968) (lf 1744981) (lf 1744981)) (node (lf 1859763) (lf 120956211920916) (lf 1859763) (lf 1859763))) (node (node (lf 14429642887) (lf 1035935127148740636) (lf 14429642887) (lf 14429642887)) (node (lf 1466531) (lf 864774697781821464) (lf 1466531) (lf 1466531)) (node (lf 136903762026649) (lf 765686710691774472) (lf 136903762026649) (lf 136903762026649)) (node (lf 9372081034554964132026) (lf 7305649331493499338784) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 10805813389) (lf 900814492802809900) (lf 10805813389) (lf 10805813389)) (node (lf 16845856923) (lf 783718700582027304) (lf 16845856923) (lf 16845856923)) (node (lf 15772442787) (lf 7305631306099873546252) (lf 15772442787) (lf 15772442787)) (node (lf 3195139) (lf 96768432144426) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11074183301) (lf 3408193) (lf 8781650096957661364312) (lf 11074183301)) (node (lf 2751782947) (lf 107215269527616) (lf 2751782947) (lf 2751782947)) (node (lf 57730333745223) (lf 1117019159479058534) (lf 57730333745223) (lf 57730333745223)) (node (lf 13429788193594314358828) (lf 122055320911886) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 1450121) (lf 756688309610414104) (lf 1450121) (lf 1450121)) (node (lf 11611185293) (lf 126456924340326) (lf 11611185293) (lf 11611185293)) (node (lf 9003002018649834406036) (lf 1044953872819093592) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16712114389) (lf 8560289130689348747284) (lf 16712114389) (lf 16712114389))) (node (node (lf 101715631349909) (lf 878307491057238046) (lf 101715631349909) (lf 101715631349909)) (node (lf 466967) (lf 1143997876692451352) (lf 466967) (lf 466967)) (node (lf 1810525) (lf 8191327221019652587528) (lf 1810525) (lf 1810525)) (node (lf 1153060609606975708) (lf 118757993938976) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 122606352326807) (lf 1144021519279570988) (lf 122606352326807) (lf 122606352326807)) (node (lf 16980123821) (lf 9150611973642008690728) (lf 16980123821) (lf 16980123821)) (node (lf 61029942616163) (lf 7969759128750899150860) (lf 61029942616163) (lf 61029942616163)) (node (lf 3178765) (lf 972870985248866346) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13355901063) (lf 3359063) (lf 13355901063) (lf 13355901063)) (node (lf 57727112224777) (lf 116557561462868) (lf 57727112224777) (lf 57727112224777)) (node (lf 1794255) (lf 9396215820) (lf 1794255) (lf 1794255)) (node (lf 1144045712696787118) (lf 8559982885914686996500) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 29138736029715) (lf 83572212629528) (lf 29138736029715) (lf 29138736029715)) (node (lf 8781505959783715651726) (lf 5829873772398985314328) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 122609976533143) (lf 78074452492296) (lf 122609976533143) (lf 122609976533143)) (node (lf 2039929) (lf 6494019610548032061466) (lf 2039929) (lf 2039929))) (node (node (lf 1270046982634954770) (lf 1144021518340046878) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 9076653869361316282518) (lf 774704904257503260) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 69825498701911) (lf 7969633027961332547596) (lf 69825498701911) (lf 69825498701911)) (node (lf 9445881518900173848766) (lf 1044923081728786464) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 53330676293663) (lf 1135002772938129454) (lf 53330676293663) (lf 53330676293663)) (node (lf 8523341883) (lf 1135001672419639340) (lf 8523341883) (lf 8523341883)) (node (lf 9076870068535266394278) (lf 122055186694156) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3408153) (lf 140749300564016) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1161947396767268868) (lf 3424553) (lf 120960775323736) (lf 1161947396767268868)) (node (lf 2886000675) (lf 1144013270727770164) (lf 2886000675) (lf 2886000675)) (node (lf 11806492703664705568800) (lf 1135012667536048192) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 66528037642281) (lf 1071933684510982156) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1400971) (lf 3342703) (lf 1400971) (lf 1400971)) (node (lf 1342097980676988962) (lf 117660831318102) (lf 1342097980676988962) (lf 1342097980676988962)) (node (lf 14966972559) (lf 16577282090) (lf 14966972559) (lf 14966972559)) (node (lf 1007667) (lf 93468420816916) (lf 1007667) (lf 1007667))) (node (node (lf 7822230220957885309060) (lf 878300893853155356) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 106114751783081) (lf 8412490000317058220056) (lf 106114751783081) (lf 106114751783081)) (node (lf 66526963769417) (lf 9445453616455050592264) (lf 66526963769417) (lf 66526963769417)) (node (lf 8523849851) (lf 972862189155844122) (lf 8523849851) (lf 8523849851))) (node (node (lf 10478164980977407000588) (lf 1116999921246863400) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 16711622825) (lf 7379481342685233922078) (lf 16711622825) (lf 16711622825)) (node (lf 70925010313305) (lf 84671790792716) (lf 70925010313305) (lf 70925010313305)) (node (lf 70926621089857) (lf 8191327236412815376420) (lf 70926621089857) (lf 70926621089857)))) (node (node (node (lf 7158066364012550996100) (lf 3522869) (lf 130857453863016) (lf 7158066364012550996100)) (node (lf 125905692565667) (lf 1144016569262653498) (lf 125905692565667) (lf 125905692565667)) (node (lf 1630279) (lf 1117009263874277460) (lf 1630279) (lf 1630279)) (node (lf 1117020815994978472) (lf 7969732108252646506510) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 10805698701) (lf 3441021) (lf 10805698701) (lf 10805698701)) (node (lf 59926403964941) (lf 139647305891936) (lf 59926403964941) (lf 59926403964941)) (node (lf 102762974726248130400632852) (lf 16577708126) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8389599349) (lf 130851816718356) (lf 8389599349) (lf 8389599349))) (node (node (lf 48930482233365) (lf 1116999920441557020) (lf 48930482233365) (lf 48930482233365)) (node (lf 11363446580124630417428) (lf 9150485864056349065240) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 1117012018962530456) (lf 8117360100739585015816) (lf 1117012018962530456) (lf 1117012018962530456)) (node (lf 14020102025499227619436) (lf 738678307067035680) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 14832345237) (lf 94567328907308) (lf 14832345237) (lf 14832345237)) (node (lf 12953542813) (lf 864783493874843688) (lf 12953542813) (lf 12953542813)) (node (lf 64328745951333) (lf 720652913441243148) (lf 64328745951333) (lf 64328745951333)) (node (lf 3318163) (lf 792727000153718826) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2617319431) (lf 3522881) (lf 1153040260453466200) (lf 2617319431)) (node (lf 11745435815) (lf 1135014321366990912) (lf 11745435815) (lf 11745435815)) (node (lf 14564270279) (lf 1144052852273938544) (lf 14564270279) (lf 14564270279)) (node (lf 69826572574767) (lf 140747018862606) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1543675923) (lf 783709907374686232) (lf 1543675923) (lf 1543675923)) (node (lf 61026184060971) (lf 136348770959472) (lf 61026184060971) (lf 61026184060971)) (node (lf 1761367) (lf 5460866824533992112136) (lf 1761367) (lf 1761367)) (node (lf 16980549813) (lf 9445804903823055896596) (lf 16980549813) (lf 16980549813))) (node (node (lf 119309428007061) (lf 86870747512862) (lf 119309428007061) (lf 119309428007061)) (node (lf 1515687) (lf 711654509474201628) (lf 1515687) (lf 1515687)) (node (lf 68725718556701) (lf 8560280116893024223240) (lf 68725718556701) (lf 68725718556701)) (node (lf 115457138711704186634616894) (lf 10738303008) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 7010483411371519295630) (lf 900815592314437678) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 16980025501) (lf 1134999473396514856) (lf 16980025501) (lf 16980025501)) (node (lf 57731273252903) (lf 96766418878476) (lf 57731273252903) (lf 57731273252903)) (node (lf 3293453) (lf 8781641064469639168042) (lf 3293453) (lf 3293453)))) (node (node (node (lf 40134926082057) (lf 3211615) (lf 40134926082057) (lf 40134926082057)) (node (lf 97318121824421) (lf 1035944471856726100) (lf 97318121824421) (lf 97318121824421)) (node (lf 1925315) (lf 999897532962947084) (lf 1925315) (lf 1925315)) (node (lf 62129856946225) (lf 6272613642368306118676) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 46732801187861) (lf 1035911486507892760) (lf 46732801187861) (lf 46732801187861)) (node (lf 26941189365801) (lf 7822122132363240767512) (lf 26941189365801) (lf 26941189365801)) (node (lf 9076798002144061472918) (lf 81372987424776) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 113643749955258445950812216) (lf 8781415875692177211418) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 8043618172539944263818) (lf 878297596123529256) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 3825639449) (lf 7822203199355556839452) (lf 3825639449) (lf 3825639449)) (node (lf 1576312652513853470) (lf 5682263784414951669772) (lf 1576312652513853470) (lf 1576312652513853470)) (node (lf 70927023841393) (lf 8117333094534983532580) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 53330676293657) (lf 878307492533633076) (lf 53330676293657) (lf 53330676293657)) (node (lf 12953575599) (lf 1144008871808729132) (lf 12953575599) (lf 12953575599)) (node (lf 1908841) (lf 140746884644876) (lf 1908841) (lf 1908841)) (node (lf 3195163) (lf 8560262124484747264048) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 1335429) (lf 3244331) (lf 130856380121176) (lf 1335429)) (node (lf 15235063971) (lf 900822189384204346) (lf 15235063971) (lf 15235063971)) (node (lf 12953575585) (lf 7896161336625625464904) (lf 12953575585) (lf 12953575585)) (node (lf 128108608659625) (lf 8559955861018387841038) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 11611119757) (lf 3359091) (lf 11611119757) (lf 11611119757)) (node (lf 129204361732267) (lf 1135024766928781398) (lf 129204361732267) (lf 129204361732267)) (node (lf 1728595) (lf 990888681219186736) (lf 1728595) (lf 1728595)) (node (lf 2007267) (lf 8781415872393642328084) (lf 2007267) (lf 2007267))) (node (node (lf 10268893331) (lf 954848892238331932) (lf 10268893331) (lf 10268893331)) (node (lf 12953460909) (lf 9371720692151699734552) (lf 12953460909) (lf 12953460909)) (node (lf 119311441764553) (lf 8117306057544056471560) (lf 119311441764553) (lf 119311441764553)) (node (lf 16980599019) (lf 9445723842328297963546) (lf 16980599019) (lf 16980599019))) (node (node (lf 86322065875085) (lf 783720902490964012) (lf 86322065875085) (lf 86322065875085)) (node (lf 34638576050203) (lf 864777996316704798) (lf 34638576050203) (lf 34638576050203)) (node (lf 12987084341976450662432) (lf 8191048000041778364428) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 141304359002305) (lf 8560280132286187012132) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 2483101701) (lf 3473719) (lf 140753461313646) (lf 2483101701)) (node (lf 125906229502117) (lf 963875882702389312) (lf 125906229502117) (lf 125906229502117)) (node (lf 127008023060679) (lf 138546787516512) (lf 127008023060679) (lf 127008023060679)) (node (lf 15772442795) (lf 7969786151448175050766) (lf 15772442795) (lf 15772442795))) (node (node (lf 1171593) (lf 3408255) (lf 1171593) (lf 1171593)) (node (lf 59926403915789) (lf 125353654616164) (lf 59926403915789) (lf 59926403915789)) (node (lf 119311307530389) (lf 1466476) (lf 119311307530389) (lf 119311307530389)) (node (lf 8389566565) (lf 8191327227616722354196) (lf 8389566565) (lf 8389566565))) (node (node (lf 84628054252200188107210772) (lf 756691608145297438) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 11363716796102272647188) (lf 963853889584152600) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 14832853203) (lf 122054918258696) (lf 14832853203) (lf 14832853203)) (node (lf 14020102025498824900700) (lf 765699904831307808) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 18144022454287) (lf 1035935128222482476) (lf 18144022454287) (lf 18144022454287)) (node (lf 16980074677) (lf 900812290893873192) (lf 16980074677) (lf 16980074677)) (node (lf 128108474425509) (lf 90169349013516) (lf 128108474425509) (lf 128108474425509)) (node (lf 3547567) (lf 122057199960106) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4764852231) (lf 3227975) (lf 1071977664976093276) (lf 4764852231)) (node (lf 11745419399) (lf 109960491696200) (lf 11745419399) (lf 11745419399)) (node (lf 119310502125705) (lf 972875934930239496) (lf 119310502125705) (lf 119310502125705)) (node (lf 1648386740367253550) (lf 9445723835731228196878) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 10134659219) (lf 837753102903230488) (lf 10134659219) (lf 10134659219)) (node (lf 105015240155307) (lf 139647305891952) (lf 105015240155307) (lf 105015240155307)) (node (lf 103367511432038939215151126) (lf 6493884492663606050824) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 991351) (lf 8117288053041151606810) (lf 991351) (lf 991351))) (node (node (lf 7969822190145161576596) (lf 1035914785042776094) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1466535) (lf 6346436651858344083484) (lf 1466535) (lf 1466535)) (node (lf 139103053766813) (lf 1044909887589253128) (lf 139103053766813) (lf 139103053766813)) (node (lf 141304358985951) (lf 891800694397911072) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 8191210140627843072142) (lf 107214061436974) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1135012671697354908) (lf 864785693971841068) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 108203214782563297027211302) (lf 8191147079233580695564) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3260687) (lf 9445804915917683802154) (lf 3260687) (lf 3260687)))) (node (node (node (lf 79791760605869319544422404) (lf 3375457) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 128105521160357) (lf 1117009265149542484) (lf 128105521160357) (lf 128105521160357)) (node (lf 1053962173398139018) (lf 12013699092) (lf 1053962173398139018) (lf 1053962173398139018)) (node (lf 70926084186217) (lf 7969714097152671875092) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 117108257235091) (lf 1116976279800709144) (lf 117108257235091) (lf 117108257235091)) (node (lf 62125695688745) (lf 6346391613663047041048) (lf 62125695688745) (lf 62125695688745)) (node (lf 66526426882133) (lf 8559955857719852957704) (lf 66526426882133) (lf 66526426882133)) (node (lf 141303956283609) (lf 8117360110635189665818) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 18143888236565) (lf 864783496760524840) (lf 18143888236565) (lf 18143888236565)) (node (lf 8120705081) (lf 864776896805077020) (lf 8120705081) (lf 8120705081)) (node (lf 140202699579551) (lf 6493920523659648335884) (lf 140202699579551) (lf 140202699579551)) (node (lf 70927023808609) (lf 96768029491236) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 10625756967207516225560) (lf 963869285632622644) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 12819325087) (lf 900815589428756526) (lf 12819325087) (lf 12819325087)) (node (lf 57731273498665) (lf 8117540246923703418892) (lf 57731273498665) (lf 57731273498665)) (node (lf 3440925) (lf 8560280138883256778800) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1335431) (lf 3244337) (lf 14764834908) (lf 1335431)) (node (lf 29140078370853) (lf 107214866743354) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953460897) (lf 9150548940839411433544) (lf 12953460897) (lf 12953460897)) (node (lf 136904835899593) (lf 7969687072256372719630) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 148436083138566) (lf 3408249) (lf 148436083138566) (lf 148436083138566)) (node (lf 8633913990596238000266) (lf 125357412614240) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14295916691) (lf 16577511494) (lf 14295916691) (lf 14295916691)) (node (lf 2023603) (lf 8117360107336654782484) (lf 2023603) (lf 2023603))) (node (node (lf 10671546515) (lf 107212853477404) (lf 10671546515) (lf 10671546515)) (node (lf 483379) (lf 783709905562746904) (lf 483379) (lf 483379)) (node (lf 119311441666201) (lf 93467615510536) (lf 119311441666201) (lf 119311441666201)) (node (lf 17114816731) (lf 1153006175593005082) (lf 17114816731) (lf 17114816731))) (node (node (lf 121506572230797) (lf 837764098019508268) (lf 121506572230797) (lf 121506572230797)) (node (lf 12819325099) (lf 1116979577060327454) (lf 12819325099) (lf 12819325099)) (node (lf 15504023779) (lf 6051252709085342334988) (lf 15504023779) (lf 15504023779)) (node (lf 1157564759124410560) (lf 8781650068370359042084) (lf 1157564759124410560) (lf 1157564759124410560)))) (node (node (node (lf 10000343173) (lf 3506491) (lf 990910672525819992) (lf 10000343173)) (node (lf 8412526037914533249156) (lf 1026926277485690944) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7896134315035445444742) (lf 1144052852273938528) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 62129722662957) (lf 792711606990929934) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 1319053) (lf 702645114081869848) (lf 1319053) (lf 1319053)) (node (lf 95119232770189) (lf 1135032459752079460) (lf 95119232770189) (lf 95119232770189)) (node (lf 134704738771093) (lf 16577839214) (lf 134704738771093) (lf 134704738771093)) (node (lf 7852564533) (lf 9445705824631253565460) (lf 7852564533) (lf 7852564533))) (node (node (lf 88520954929301) (lf 783713205909569566) (lf 88520954929301) (lf 88520954929301)) (node (lf 12148056213) (lf 1116976278525444120) (lf 12148056213) (lf 12148056213)) (node (lf 16846151899) (lf 140746616209416) (lf 16846151899) (lf 16846151899)) (node (lf 141304224719069) (lf 8117360113933724549152) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 52228882915343) (lf 1116999921515298860) (lf 52228882915343) (lf 52228882915343)) (node (lf 12953493677) (lf 1134999473396383784) (lf 12953493677) (lf 12953493677)) (node (lf 1099005867797004452) (lf 738667311950757900) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3227913) (lf 140748897910826) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13355786375) (lf 3375445) (lf 1153052355081388140) (lf 13355786375)) (node (lf 1384489) (lf 1117002668079775816) (lf 1384489) (lf 1384489)) (node (lf 15638012041) (lf 806229005090111500) (lf 15638012041) (lf 15638012041)) (node (lf 140203773255855) (lf 6493947549655459119124) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 14161207443) (lf 954846693215076376) (lf 14161207443) (lf 14161207443)) (node (lf 131404458745999) (lf 1144050654123114616) (lf 131404458745999) (lf 131404458745999)) (node (lf 122610110881991) (lf 8190984947447971807240) (lf 122610110881991) (lf 122610110881991)) (node (lf 2040055) (lf 7969732114849716273178) (lf 2040055) (lf 2040055))) (node (node (lf 1269787) (lf 1116979578335592478) (lf 1269787) (lf 1269787)) (node (lf 2023615) (lf 8412471988117571960860) (lf 2023615) (lf 2023615)) (node (lf 138553297944732) (lf 5460875833932270125068) (lf 138553297944732) (lf 138553297944732)) (node (lf 140203773386943) (lf 972865487690727456) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 35736342749213) (lf 95666840666158) (lf 35736342749213) (lf 35736342749213)) (node (lf 4362592303) (lf 963864884700430380) (lf 4362592303) (lf 4362592303)) (node (lf 131407143526599) (lf 9445525676248111906828) (lf 131407143526599) (lf 131407143526599)) (node (lf 3195157) (lf 122057602613296) (lf 3195157) (lf 3195157)))) (node (node (node (lf 11342651529) (lf 3391845) (lf 11342651529) (lf 11342651529)) (node (lf 8560081976655523119240) (lf 1144030862913814612) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1695943) (lf 16577151002) (lf 1695943) (lf 1695943)) (node (lf 13577380161132323242032) (lf 720657311487754260) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 117108257235077) (lf 711654512359882780) (lf 117108257235077) (lf 117108257235077)) (node (lf 62126769446957) (lf 711652311524687896) (lf 62126769446957) (lf 62126769446957)) (node (lf 53332287348761) (lf 8117261021547782684680) (lf 53332287348761) (lf 53332287348761)) (node (lf 141303956054201) (lf 120956614574106) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 51129237069845) (lf 92368305651752) (lf 51129237069845) (lf 51129237069845)) (node (lf 12953526453) (lf 6420223629252828135454) (lf 12953526453) (lf 12953526453)) (node (lf 1144036915530023070) (lf 8117234002149041668108) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 70927023611969) (lf 118758262374436) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 106113677910169) (lf 1026927929504596020) (lf 106113677910169) (lf 106113677910169)) (node (lf 17114325151) (lf 1116988373153349678) (lf 17114325151) (lf 17114325151)) (node (lf 66527500754985) (lf 8781623033578455236620) (lf 66527500754985) (lf 66527500754985)) (node (lf 3211553) (lf 8781695110963702595632) (lf 3211553) (lf 3211553)))))) (node (node (node (node (node (lf 155655) (lf 3227941) (lf 13288439878) (lf 155655)) (node (lf 864779649745649816) (lf 1116999922052169780) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 70922862469153) (lf 1135012667535917120) (lf 70922862469153) (lf 70922862469153)) (node (lf 66527500738601) (lf 8560289126291302236172) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1155211) (lf 3195245) (lf 1155211) (lf 1155211)) (node (lf 32438747504683) (lf 1035945571368353878) (lf 32438747504683) (lf 32438747504683)) (node (lf 16040714439) (lf 16577232932) (lf 16040714439) (lf 16040714439)) (node (lf 958563) (lf 8117306064141126238228) (lf 958563) (lf 958563))) (node (node (lf 7822230220957885309074) (lf 878296495806578716) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 11216124835161333678120) (lf 7084324427007554584600) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 66526963769429) (lf 7305631303900850290696) (lf 66526963769429) (lf 66526963769429)) (node (lf 9187586568371679461560) (lf 140747824168986) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 51129237020685) (lf 92368305782824) (lf 51129237020685) (lf 51129237020685)) (node (lf 12953526425) (lf 7895981169550786134046) (lf 12953526425) (lf 12953526425)) (node (lf 53332690051105) (lf 9445399575458545303564) (lf 53332690051105) (lf 53332690051105)) (node (lf 70926889525313) (lf 130852890460196) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 1335443) (lf 3424565) (lf 130856782774366) (lf 1335443)) (node (lf 88255274378863047984037892) (lf 1116994971498381370) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1630403) (lf 963886874932985940) (lf 1630403) (lf 1630403)) (node (lf 1117020816129425576) (lf 8560009904213916385294) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 11745353871) (lf 3219847) (lf 11745353871) (lf 11745353871)) (node (lf 59926672416811) (lf 136352529055840) (lf 59926672416811) (lf 59926672416811)) (node (lf 51133264076821) (lf 14764703795) (lf 51133264076821) (lf 51133264076821)) (node (lf 1728691) (lf 122055723565076) (lf 1728691) (lf 1728691))) (node (node (lf 7895918115861830975622) (lf 85771236016156) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1466515) (lf 864774698855563288) (lf 1466515) (lf 1466515)) (node (lf 136903761928345) (lf 8781415865796572561416) (lf 136903761928345) (lf 136903761928345)) (node (lf 2072701) (lf 7969732118148251156512) (lf 2072701) (lf 2072701))) (node (node (lf 14832378013) (lf 954857688331354156) (lf 14832378013) (lf 14832378013)) (node (lf 9224227823600260169882) (lf 7084360464600666636328) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8634112179769926238370) (lf 7969714092754625363980) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3219847) (lf 7969786166841337839658) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1105927) (lf 3440961) (lf 1044953868054364248) (lf 1105927)) (node (lf 3154452519) (lf 1116998270033264704) (lf 3154452519) (lf 3154452519)) (node (lf 48933166964745) (lf 1144040757645934694) (lf 48933166964745) (lf 48933166964745)) (node (lf 1957999) (lf 127552879132686) (lf 1957999) (lf 1957999))) (node (node (lf 1450145) (lf 878294296514854936) (lf 1450145) (lf 1450145)) (node (lf 792728653582860428) (lf 1117019164512288870) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1098997070630109332) (lf 1071975466556833880) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 16712114357) (lf 8781650059574266019860) (lf 16712114357) (lf 16712114357))) (node (node (lf 119307817394325) (lf 954849991749959710) (lf 119307817394325) (lf 119307817394325)) (node (lf 93696104730989123072213014) (lf 6198817663272125448220) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 68725987057749) (lf 8560262102494514708488) (lf 68725987057749) (lf 68725987057749)) (node (lf 2089087) (lf 120957017227296) (lf 2089087) (lf 2089087))) (node (node (lf 122608365609119) (lf 878300895061114926) (lf 122608365609119) (lf 122608365609119)) (node (lf 16980123805) (lf 1035920280788975656) (lf 16980123805) (lf 16980123805)) (node (lf 57731273482311) (lf 8117333081340843999244) (lf 57731273482311) (lf 57731273482311)) (node (lf 3195149) (lf 8781623050071129653290) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13356032135) (lf 3424599) (lf 13356032135) (lf 13356032135)) (node (lf 57727649128457) (lf 116561319559252) (lf 57727649128457) (lf 57727649128457)) (node (lf 1925327) (lf 16577036300) (lf 1925327) (lf 1925327)) (node (lf 1144045712428351662) (lf 693635713723482132) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 29139004497941) (lf 107212585041944) (lf 29139004497941) (lf 29139004497941)) (node (lf 8781505959783715618958) (lf 6346382606463792283672) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 9076798002144061571270) (lf 5682263782215928414216) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 70926621024345) (lf 93468823470106) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 1270046982769172498) (lf 774711504212951080) (lf 1270046982769172498) (lf 1270046982769172498)) (node (lf 1515577) (lf 774704905331245084) (lf 1515577) (lf 1515577)) (node (lf 53332690001951) (lf 8190993956846249820172) (lf 53332690001951) (lf 53332690001951)) (node (lf 9408965512754617893054) (lf 6494019616045590200356) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 35736342732825) (lf 1135014320159031342) (lf 35736342732825) (lf 35736342732825)) (node (lf 8523341871) (lf 1144008871808598060) (lf 8523341871) (lf 8523341871)) (node (lf 9076843046387410583718) (lf 127552744914956) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3424537) (lf 891809490490933296) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1106053) (lf 3457321) (lf 122060286967896) (lf 1106053)) (node (lf 6644129827) (lf 1144021519816441908) (lf 6644129827) (lf 6644129827)) (node (lf 11806492703664705503264) (lf 1144019866925006912) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 62129453998121) (lf 1152998479011610636) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1155085) (lf 3441009) (lf 1155085) (lf 1155085)) (node (lf 1342104577880981547) (lf 1117010364661170262) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 16040714383) (lf 972870985987063850) (lf 16040714383) (lf 16040714383)) (node (lf 111830139851395718072385586) (lf 7969759133148945661972) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1237015) (lf 837755301926486044) (lf 1237015) (lf 1237015)) (node (lf 11879702697) (lf 774702706307989528) (lf 11879702697) (lf 11879702697)) (node (lf 53332287234073) (lf 6272631650169745866760) (lf 53332287234073) (lf 53332287234073)) (node (lf 8389615675) (lf 9445705827929788448794) (lf 8389615675) (lf 8389615675))) (node (node (lf 88521223397525) (lf 1134999474403246120) (lf 88521223397525) (lf 88521223397525)) (node (lf 16711622809) (lf 7822203200455068467230) (lf 16711622809) (lf 16711622809)) (node (lf 53332555800609) (lf 7305604284502109274124) (lf 53332555800609) (lf 53332555800609)) (node (lf 70926620958785) (lf 972867686713983012) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 1089541) (lf 3359031) (lf 140753058660456) (lf 1089541)) (node (lf 99517413531813) (lf 900825487919087680) (lf 99517413531813) (lf 99517413531813)) (node (lf 56630687899719) (lf 117655261151318) (lf 56630687899719) (lf 56630687899719)) (node (lf 16040943843) (lf 93468018163726) (lf 16040943843) (lf 16040943843))) (node (node (lf 11879440525) (lf 3539325) (lf 11879440525) (lf 11879440525)) (node (lf 26941055082509) (lf 139651063988320) (lf 26941055082509) (lf 26941055082509)) (node (lf 12544308436063486623764) (lf 15570108467) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 8121131109) (lf 140747421515796) (lf 8121131109) (lf 8121131109))) (node (node (lf 48929945329673) (lf 1134992877333479452) (lf 48929945329673) (lf 48929945329673)) (node (lf 11363716797751741530148) (lf 954846690329395224) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1117012018962432152) (lf 108860778528776) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 14020102025499227619420) (lf 6494019613846566944800) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 14832345229) (lf 107213927219244) (lf 14832345229) (lf 14832345229)) (node (lf 16980123835) (lf 864783494948585512) (lf 16980123835) (lf 16980123835)) (node (lf 59930430971941) (lf 9445453618654073847820) (lf 59930430971941) (lf 59930430971941)) (node (lf 3416479) (lf 108863060230186) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4764803079) (lf 3547567) (lf 8560289170271767347292) (lf 4764803079)) (node (lf 15503532199) (lf 1144019867797536832) (lf 15503532199) (lf 15503532199)) (node (lf 15638012103) (lf 666607519627640840) (lf 15638012103) (lf 15638012103)) (node (lf 69826438291503) (lf 8117540248023215046670) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1812111379) (lf 878297595049787416) (lf 1812111379) (lf 1812111379)) (node (lf 61026184060943) (lf 136352529055856) (lf 61026184060943) (lf 61026184060943)) (node (lf 52232775721031) (lf 5682227753418909384712) (lf 52232775721031) (lf 52232775721031)) (node (lf 16443547861) (lf 6051252716781923729434) (lf 16443547861) (lf 16443547861))) (node (node (lf 119307817394313) (lf 107212987695134) (lf 119307817394313) (lf 119307817394313)) (node (lf 1515671) (lf 8412426952121298173980) (lf 1515671) (lf 1515671)) (node (lf 8389369885) (lf 990866692060708872) (lf 8389369885) (lf 8389369885)) (node (lf 115457138711701987074490430) (lf 130852622024736) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 8191075032088930599054) (lf 954858787842981934) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 16979959965) (lf 1144006672785473576) (lf 16979959965) (lf 16979959965)) (node (lf 61029808365639) (lf 7305703363693911605260) (lf 61029808365639) (lf 61029808365639)) (node (lf 3162383) (lf 8781650071668893925418) (lf 3162383) (lf 3162383)))) (node (node (node (lf 9740061028098481635332) (lf 3277151) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 128104447402121) (lf 1035944475614822484) (lf 128104447402121) (lf 128104447402121)) (node (lf 1925339) (lf 1153057303689166860) (lf 1925339) (lf 1925339)) (node (lf 70926084202601) (lf 6493974571253223391252) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 83417800140907063963435012) (lf 1035935126880305176) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 35737416622125) (lf 702645111196188696) (lf 35737416622125) (lf 35737416622125)) (node (lf 9076798001593970114710) (lf 7969660047360073564168) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 113643491687329514818043960) (lf 9445498662346929029146) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 8043618171440365453450) (lf 810740301231980584) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8120639541) (lf 783712103512260636) (lf 8120639541) (lf 8120639541)) (node (lf 1576329145255452702) (lf 5903624713299868942348) (lf 1576329145255452702) (lf 1576329145255452702)) (node (lf 70927023841377) (lf 765702103854563364) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 10625612834976808796184) (lf 900818890849321012) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 12953575583) (lf 9372062976718496792620) (lf 12953575583) (lf 12953575583)) (node (lf 62129454243941) (lf 7969885229540465754124) (lf 62129454243941) (lf 62129454243941)) (node (lf 3244315) (lf 972874283783749680) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 1597573) (lf 3309867) (lf 140751984918616) (lf 1597573)) (node (lf 15235113123) (lf 954865384912748602) (lf 15235113123) (lf 15235113123)) (node (lf 141300197744817) (lf 954873078608461896) (lf 141300197744817) (lf 141300197744817)) (node (lf 136904835915977) (lf 9445399576558056931342) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 774704907278172292) (lf 3391859) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 129205167022243) (lf 1144031962425442390) (lf 129205167022243) (lf 129205167022243)) (node (lf 5839167571) (lf 990888683031461936) (lf 5839167571) (lf 5839167571)) (node (lf 2007251) (lf 9445498659048394145812) (lf 2007251) (lf 2007251))) (node (node (lf 10671562903) (lf 954870333855924252) (lf 10671562903) (lf 10671562903)) (node (lf 12953460905) (lf 7084333434206809341976) (lf 12953460905) (lf 12953460905)) (node (lf 136903762043093) (lf 8560027915313891016712) (lf 136903762043093) (lf 136903762043093)) (node (lf 16980599003) (lf 999883786920116250) (lf 16980599003) (lf 16980599003))) (node (node (lf 10537361557) (lf 878297596391964716) (lf 10537361557) (lf 10537361557)) (node (lf 67623924883483) (lf 864777997390446622) (lf 67623924883483) (lf 67623924883483)) (node (lf 12987084341976316444704) (lf 8559982881516640485388) (lf 12987084341976316444704) (lf 12987084341976316444704)) (node (lf 141304358969537) (lf 8781641061171104284708) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 1409392645) (lf 3359035) (lf 8191327255104513048646) (lf 1409392645)) (node (lf 6641602578041397330052) (lf 963877535526600768) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 118210990497927) (lf 139646433362016) (lf 118210990497927) (lf 118210990497927)) (node (lf 16846250155) (lf 8117360104038119899150) (lf 16846250155) (lf 16846250155))) (node (node (lf 1319055) (lf 3441023) (lf 1319055) (lf 1319055)) (node (lf 97318390292645) (lf 125357412712548) (lf 97318390292645) (lf 97318390292645)) (node (lf 121510330785941) (lf 2023532) (lf 121510330785941) (lf 121510330785941)) (node (lf 8389566549) (lf 8560262109091584475156) (lf 8389566549) (lf 8389566549))) (node (node (lf 84628054252196339615170568) (lf 878294296917508126) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 12416622757) (lf 9150548914451132366872) (lf 12416622757) (lf 12416622757)) (node (lf 16846135515) (lf 127552476479496) (lf 16846135515) (lf 16846135515)) (node (lf 141304224768221) (lf 96767761055776) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 52229017165851) (lf 94567329038380) (lf 52229017165851) (lf 52229017165851)) (node (lf 12550774941) (lf 954855486422417448) (lf 12550774941) (lf 12550774941)) (node (lf 134705812644005) (lf 7305649320498383061004) (lf 134705812644005) (lf 134705812644005)) (node (lf 3383707) (lf 127554758180906) (lf 3383707) (lf 3383707)))) (node (node (node (lf 9597689991) (lf 3260743) (lf 1153042459476721756) (lf 9597689991)) (node (lf 15503581351) (lf 1026930675532202056) (lf 15503581351) (lf 15503581351)) (node (lf 128106595147913) (lf 1112507864343838728) (lf 128106595147913) (lf 128106595147913)) (node (lf 140203773485287) (lf 1152999578523238414) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 10403094675) (lf 864774700667502616) (lf 10403094675) (lf 10403094675)) (node (lf 96218744414351) (lf 139651063988336) (lf 96218744414351) (lf 96218744414351)) (node (lf 122610110882003) (lf 76974940848136) (lf 122610110882003) (lf 122610110882003)) (node (lf 1040503) (lf 720660610022637594) (lf 1040503) (lf 1040503))) (node (node (lf 7969822186296669536392) (lf 1035935127282958366) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1466519) (lf 6420223628153316507676) (lf 1466519) (lf 1466519)) (node (lf 139103053717661) (lf 1071931485487726600) (lf 139103053717661) (lf 139103053717661)) (node (lf 141304358887647) (lf 8117540257918819696672) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 8191210140077751713934) (lf 1026916381881040942) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1135012671697289372) (lf 954857685445673004) (lf 1135012671697289372) (lf 1135012671697289372)) (node (lf 131407277777123) (lf 8560081960708442816524) (lf 131407277777123) (lf 131407277777123)) (node (lf 3293455) (lf 108863462883376) (lf 3293455) (lf 3293455)))) (node (node (node (lf 9740205152083657170950) (lf 3490145) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 128104447385737) (lf 1117009268907638868) (lf 128104447385737) (lf 128104447385737)) (node (lf 893021) (lf 16577101844) (lf 893021) (lf 893021)) (node (lf 62129722695729) (lf 8117288049742616723476) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 86321931657349) (lf 1116999920173121560) (lf 86321931657349) (lf 86321931657349)) (node (lf 62126769446959) (lf 7084261376612771282968) (lf 62126769446959) (lf 62126769446959)) (node (lf 48934106603545) (lf 8781316786604770230280) (lf 48934106603545) (lf 48934106603545)) (node (lf 136905641238745) (lf 8191147086930162090010) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 18143888236557) (lf 878307491728326696) (lf 18143888236557) (lf 18143888236557)) (node (lf 3825541145) (lf 864776897878818844) (lf 3825541145) (lf 3825541145)) (node (lf 1144036915530088654) (lf 81373255860236) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 70927023808577) (lf 8117360116132747804708) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 10625756967207516209176) (lf 963877534721294388) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 17114325179) (lf 954858784957300782) (lf 17114325179) (lf 17114325179)) (node (lf 66528037642343) (lf 8191327223218675843084) (lf 66528037642343) (lf 66528037642343)) (node (lf 3490077) (lf 990888682293264432) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1597575) (lf 3309873) (lf 130856648556636) (lf 1597575)) (node (lf 55528357437477) (lf 1026922978950807610) (lf 55528357437477) (lf 55528357437477)) (node (lf 17248559281) (lf 1035937872303882312) (lf 17248559281) (lf 17248559281)) (node (lf 136904835899561) (lf 8117261024846317568014) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 148437156880390) (lf 3424633) (lf 148437156880390) (lf 148437156880390)) (node (lf 8633913991695749628042) (lf 126456924258400) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14698602707) (lf 14496235571) (lf 14698602707) (lf 14698602707)) (node (lf 2056419) (lf 8191147083631627206676) (lf 2056419) (lf 2056419))) (node (node (lf 14429642899) (lf 1026906486276390940) (lf 14429642899) (lf 14429642899)) (node (lf 417827) (lf 810731502253277208) (lf 417827) (lf 417827)) (node (lf 136903762043033) (lf 7969759126551875895304) (lf 136903762043033) (lf 136903762043033)) (node (lf 17114816699) (lf 9445804907121590779930) (lf 17114816699) (lf 17114816699))) (node (node (lf 14832345243) (lf 878304193461829676) (lf 14832345243) (lf 14832345243)) (node (lf 12819325083) (lf 7084324435803647606824) (lf 12819325083) (lf 12819325083)) (node (lf 15772459235) (lf 6272613637970259607564) (lf 15772459235) (lf 15772459235)) (node (lf 141304291885248) (lf 1071946878650515492) (lf 141304291885248) (lf 141304291885248)))) (node (node (node (lf 11074084997) (lf 3522875) (lf 8781641089758406606936) (lf 11074084997)) (node (lf 8412526040113556504708) (lf 1026927930309902400) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8486430125394151096454) (lf 1035953266137808996) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 68727060930605) (lf 108861181181966) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1450125) (lf 878287699444989976) (lf 1450125) (lf 1450125)) (node (lf 11611234445) (lf 1135032463510175844) (lf 11611234445) (lf 11611234445)) (node (lf 134705007206549) (lf 17181335680) (lf 134705007206549) (lf 134705007206549)) (node (lf 7852433461) (lf 8560280123490093989908) (lf 7852433461) (lf 7852433461))) (node (node (lf 84122774184073) (lf 810734803673841694) (lf 84122774184073) (lf 84122774184073)) (node (lf 16443154597) (lf 1026904285441196056) (lf 16443154597) (lf 16443154597)) (node (lf 14967070875) (lf 7969885227341442498568) (lf 14967070875) (lf 14967070875)) (node (lf 17249050869) (lf 8191147090228696973344) (lf 17249050869) (lf 17249050869))) (node (node (lf 86441664369572614550798358) (lf 1135001673426501676) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12953493661) (lf 1144006672785342504) (lf 12953493661) (lf 12953493661)) (node (lf 134155788370084) (lf 9445471633052583362572) (lf 134155788370084) (lf 134155788370084)) (node (lf 3260681) (lf 891806191956049962) (lf 3260681) (lf 3260681)))) (node (node (node (lf 10134610055) (lf 3391829) (lf 10134610055) (lf 10134610055)) (node (lf 57727112241161) (lf 1135017066589290568) (lf 57727112241161) (lf 57727112241161)) (node (lf 128107668906121) (lf 806237801183264780) (lf 128107668906121) (lf 128107668906121)) (node (lf 1144045712696983758) (lf 84672327663636) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 14161240211) (lf 954870333587488792) (lf 14161240211) (lf 14161240211)) (node (lf 7010555477762724118670) (lf 1144050657881211000) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 122610110881943) (lf 8559919828922833928200) (lf 122610110881943) (lf 122610110881943)) (node (lf 2089207) (lf 8117306067439661121562) (lf 2089207) (lf 2089207))) (node (node (lf 32437673631771) (lf 1134993976845107230) (lf 32437673631771) (lf 32437673631771)) (node (lf 1368215) (lf 756690506821730332) (lf 1368215) (lf 1368215)) (node (lf 1135028616763703452) (lf 6493893502061884063756) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 9445881521099734106334) (lf 8781623044573571514400) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 53328528793629) (lf 107214061568046) (lf 53328528793629) (lf 53328528793629)) (node (lf 4362592287) (lf 9371909854331165917228) (lf 4362592287) (lf 4362592287)) (node (lf 131407143526567) (lf 108861046964236) (lf 131407143526567) (lf 131407143526567)) (node (lf 3227925) (lf 127555160834096) (lf 3227925) (lf 3227925)))) (node (node (node (lf 13490135177) (lf 3424613) (lf 13490135177) (lf 13490135177)) (node (lf 8560118005452542083208) (lf 117657073090646) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1827023) (lf 972862189894041626) (lf 1827023) (lf 1827023)) (node (lf 13577380161132323209264) (lf 8781370836397368541204) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 117110136316053) (lf 878288799225069596) (lf 117110136316053) (lf 117110136316053)) (node (lf 62126769446953) (lf 7822176175558769311768) (lf 62126769446953) (lf 62126769446953)) (node (lf 66526426882121) (lf 8781343808202534502408) (lf 66526426882121) (lf 66526426882121)) (node (lf 136904835801273) (lf 122056126218266) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 51129237069837) (lf 107213658783784) (lf 51129237069837) (lf 51129237069837)) (node (lf 12416622761) (lf 6641584558137745408030) (lf 12416622761) (lf 12416622761)) (node (lf 1144036915261587614) (lf 8191020978444014092300) (lf 1144036915261587614) (lf 1144036915261587614)) (node (lf 70926889590897) (lf 120957285662756) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 12953329823) (lf 1035935128759353396) (lf 12953329823) (lf 12953329823)) (node (lf 1581121) (lf 1135002771931267118) (lf 1581121) (lf 1581121)) (node (lf 57731273269289) (lf 9445705820233207054348) (lf 57731273269289) (lf 57731273269289)) (node (lf 3244321) (lf 118760544075846) (lf 3244321) (lf 3244321)))))))
set_option maxRecDepth 524288 in
private def p30243 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c0c1c7852b07060e241a7834b011602244ee89f113d623443be8111141a439449f49f18022008436e870307060e3c084838913e228c446b8a2f13eb03ac88049f18022008436e870307060e3c084834f0696022c04487910efa296408889f1128e439453e49f1822203ac4f8910114c127c638990ca93bb0084008810908e2022c04490db0ab204444ee89ef01d627c4525895f0efa075c2ba8ae093e31e242a38a8b145d27be53c878914612776504878913d50b964c590cf08e2006400886c30d821b1436382e513e227d44fd8a090a36147c04289ef13f21564468806d0c12151c6a642e580461b1c00886c3047a1b14360898b219e11c4010801913ba146c28f80850ab204241728a1511ba29a4529822100da182468b4a15942a08844748abd14ae03ac2a38a8b80da33c250aca1511d223e446d85470c123e5250ac0eb1d0e33a42a3806d14bd27763608a9314fe1e1454545c1871217044aac51711db28d453f87911515170647683890b8228c4532879114e123b61c1838913d627e446ac79114011706010801107060e3c08483891316006427886bf0b82296407588d50a360214627806d145e29543c88a5a91ab0c6c1b3834f0696022c0448a35066220943d787e5026a07640f081cd129117061c4834d0696262c867808d011223544768a3512aa170412389d105d2196c545877b152d23b6867898b14b203ac010801107060e3c08483890032146c04288ed145e01b467a860f148523b60088019071e146c04290cf1316235452c80eb0d7e00841c1810906ce0d3c1a6834b0dba11a40458089004a13c44ee869f0bce42a40eb8a8714aa339c4a648d591aa00840088383071e04241a7834b0116022450a81d711d9277652c80eb0d7e0d9c27889dd150e440e556877b15412a1e18d81ed026a1fa63f483310f6620aa4eec34b0692023404583a7002200641c7851b010a0e0c37c86dd1316433c01187610ec6196c26b86a90b3a08f417287911446277412385c094b30e3c1c488d7143323943c888f091ab00840088383071e04241c4834b0692023404582492206170446a895586960d24046808b14320e9c38f8719152e1dc454948ed803200444768a8712aa03ac28d808514b2339e0368ce6942b00840088383071e042400c8a1511da2a1c075851b010a2964880c06d19d92856010801107060e3c084838906960d24046808b0492440c2e0910111ab285446a90db0e320e9a50ac0eb142944061a5834908e211a4046808b14320e9c38f8576942b0e3c1a58349011a022c00c80110a3602148808a55142a1df41d3871f14c1440e1c783890032004451a88d70a3603ac0428a2f220301b42ff8cf48b831afc18d838f0df20d9c1ed8347105e1edc4118331065e03ac10d82210b8223a24c5d0cf131644044c3507b868e41ec3f1510192fa1b743c8878512ea263c1c490ff8d821c0a448c893112143f61f8871321f733cc3b150f9830a396226fc7910ef2293a093c0210032137c0e28126a1ef1c4c3544cf388e211a40458089004a008c00c80110af242740fe81cc99cf022c0448ce319e606f467342e591ca2a6c4fc8a5504420b9287ad0f50f221e1452550f594721e1c55450f3948e1e4455250f1a1e21e1c3b68a4ea1e3292c3bd8ae0a1df39640c28d6ca1db43ac6b781791af943ae0bf81771ced43a622c8492a1cf1ecc3f450e58aea075a871c3230dbe1c7c35450e186a61aa286fd0df043e08744fd50df936208844cc434386420d0a86ec023002208f41e5823aa1b7239447c878911ad43667f087291fb5435e00c801102960212869c08d010e434c7d6d0d51f5a0ad46e050d585520aac6ec4399863a0e62869c08d010e43467bc8db3055a3d9a867c459219b11a424950cb8ec615d44ac50c98efa290a863c47b1a71349638987609a330ad41548d249a1f02340438cd31a1e0ab468c42e580da3442171c2e306b20b92862c08d04260a6a861c38b21812c4658885071611430608d8156a17f2c2c59d863d16711f8644487e0a17b126426350bb8a7205aa85cc6e30236126427450b787ba10441a3907b1085422636e9088a16b1b8412985a30bc916ee34986a10989056e2dd86950b81054e0ad834f02a542ce3628706a163302461b878d187509fe1a5835904fd42be36785b8a15b0e2c14050ab870e07f40ac50a989ba10f2853c3890e1142964508832887f109c21f50a38dba42861c6870889972b74552877d148d130e261869709950a0e12785e884fb09f41a68282a13f0e34383509d822e04542bc84710059426e07f84c6a1130e3c3834813889242223d3c7a710260a3284cc1b5102f015404e47ad8f5a205a404c8711011425e837828ca12b229c40950938092027a848c055211f0b3c04f508d813e41be8378812a11714fc23a5089809e01ca843c2cd051942163608704a1070e3413c5081870e109244bc8ab112d21464528850a0ff201445387baa0fb0d1c411907b916620ba83cc055013d41de45287cea0eb1ee4839c8a50fd541c63f6906f914e1f42403c899100d41b62a386b70e5d21de43c8876a0d70f6c18e8287073103de24b84d481e703cc07b802ca0d3123c054506787be079420850658dbe196c12b85ea988b41946228603179141962f785f51795418e12785e4a0c3046c274505f86d2102a374c6d50dd1) (ReplayFast.packedGroup 6 0x291c2658a2713760f6c10e82f9065e20943d78845081207944ae89ef822e24fe1fe81cc91ab2b343bc8adc83a703ec4c580f7080628141b5847109e224ac46a81d303b2156c49f88f501ce285c41287af0fca04d409d811300da294c547493f81f6100c46a8a5903a523560108011095b12ec08541d381ee24ac0458089095a2a940f481df03d623d44ae8a47022e0fbc0e641cf839e0d6c0e944ad81ee24ac738808b010e3b440bd8da281f703dc0458087143203ec0d8892b072a2a94256888591aa061c3d9c17d1b1112b604580870b2228521cac08b010e27bc49f40fb895a03dc2018a051316433c0118011072a297486b87b3110a03ec1e788f5137608dc036821d0c1e345a442c98b01ee100c50c84ad0f660084008892b020614640a08a0d151e2a94502847108d2022c044802300220f144dd8237043a218c2bb8add039e15944ae81df1e51218e36f90fc8f672b64552878515990e5607184ad131603dc2018a0506d60c6c867808d0116008c010801109e2148c28a8aa511ea040c54786db022628341e383c3075a2b644dd8237144e1ae410e8331104a1ebc3f28135026e16447ca8f6d072a3b7a256ca19131603dc2018a0506d600840088a7514c212b456c87b302160f1c50647b38116021c0d8892b01da221449f44ad940a29d435f831b0116021c010801109e229b40d880e3021214741988aa5151e20ac2a384970f66218c2564a6181ee100c5028a1913160dac8678a5d0c1e2982536ca75140a0084008892b021603b42a6893e94c3281453a86bf06362984071833110561ecc43184f11e9612c42c88aa494c3022c04381b1125603b48768e6494bf1a7c3a24a199432296607b82051419286607b898b080613c450c892b04062832529c51514b9286647a81d9140a0dac0738a17104a1ebc3f2813502260444547895d03fe132c2ccc3fd0b31285e1b5831b065a0cc410e86b913762b641e28a0c909b1ed44264a15830205d46c9493f8116021c49f4a0da1e62b324f7d0ed21dd24fe8768e6291ab022c0438da91cee05ec76a486588e2022c043886491a311c42ad48858a922a92432c1b1079a15623f4ca470fcf2b643c38acc8f6f22843f3460f8c1e2b32201c0f708062b322ccc08b0112048c8724403954a1e1487983c115b103de86780f705ca27e436e84030e060e2446a89ea88071b04504878514010cce449888485cb1b7436383830e0503de01183290022433c36e80f70e061b0c11e86c50d82262c2cc82e514f21e1453842e5a19e262c17286dd01ee1c0c35586c30d821b140118329002208f42cc84030d260ccc55e878515690cce2388559099a1b74278822110ca0ccc2938a5f0ede29841f890fa866708841b5832900420044084833311f21e14478433386361b6c08980eb06663a1c41185850f6e24fa2ccc011065200845328a9b0442219452a8527021223940758e82880700441b5832906361b6c01084f10b321fa45328a9b04420cbc41287af0fca219452a85270212436c08980eb1d1204d409b840311a11fa62cc836b09e21e244f78abd04421fa486d852714be21963048f828fd30c6c08980eb03da0ccc51781348df322ac3f2459988e215645188a39147a292c11085471efd03de4c5836b06520b9436d84cd0dba433c238846901160224010801109e20d241a5834f07121be41c790cd0a4204243f48599146228e446b86bf01d6044c5068a11142a293c50b87130ec6158c2bc80f7039a21940ec87b70fc604d250bca310d7e28e4238808d0116156452585471d7e398c7488395872a234250ac6db099a11c423487470aca0f942bb88d11d892836046808b074e1c6438f8a4b0ede293a2ccc4cd004a008423884a300220ca4084834f06960d2436d8a190226283453284970d7e03ac2cc869f142a286c38c90e315521dc45564a158d7e0dac18d86db011602241ed88d10662385473288230f6e219407b8563037a075c4a6459986d60c6c046808b074e1aa450d859907b623441988e931cca208c1cb88958f6e22543474a0d86d61e445388113142924fe43280f691db07e41e8482f88e220ba3f4c2e5099a00948668521071e0e244c5836b0dba433c234801909e228342208a530fd22862417c1a70ab51fa61a6834b06920dac18d86db011a022c08987e914ca23b449f89ef0efa04e453e87e30e261edc1d3882f142e0f6c1a347e982260c6c35f80eb0fd204da529c6db146228e446b84970d7e03ac08981370fc61f943db87af10ca217c07b8585095928368668521071e1be41c4898b06d60ca418d82e5219e008c00884f113ea08f45068a3111ae28f435f80eb0226088409b8333145f25543f24a0d8042004419481091432044c5064a158d7e03ac5434a0d941a29945508a9b01d6180c1108e88941b0dac18d81ed0f2204e45388ab50fca1afc07582210f5e209419949f58b3a16e24f8c34d06961d8434f85e493bb16742f34955915620924a3c71f0ec524fe1a7834b011602240ec81e1039a251a476c249048e29b44e785e90cb629c43bd8a7c91a30dac18d826504be41f419945c18f6e20bc1a342e5a19e1b7417287030712170428d88ec8b83433c36e82e50e0617041c7838913160064008808512aa2342406c8a11019234636e870307060e3c0108011021223444fc8a6511ca27d452a48d18dba)) (q (ReplayFast.packedGroup 6 0x3f9487a81d29ccb113c2494a5983b23962529c91b0ede24ca3d7c7af1472294c47247af8f5e296446b47af83da1eba72dc1d908e211a47f28a870afa33a44a6876f12c539660438469011238e6249845b01913866012802300220064234811b2139385604580891c6a06d47794a11811a02241f68a109ae32564011801107860efc49c863f21a63fec13b823687370c740af839a9a2f0c741cd4cf581160224679c34f06960732543c08b01122a1a459c3db07c225044168962916322cc4584cf1847a0b1a674c08b011233a477b81b51c7133a60458089036e06e470c4ce787fe43d45504c4f8c1e291a56ec6dd071a1c0a568c1bd02c52b361ad8424952f274c14389ac83a7074c55049198b322462545c3fb05bd28561e183ad12722504143893d07da2852543c3ef084a0d3c0e64a7d8c46428253ac123093213aa538c3f905be29b61af81cc94c30154219809d14bb215444c87d294b702740038162904f22844134837916620da52cc1e51181294e0f081ed1299293e55481ed11f1286612682df069609ea506c3f905bd28160bf8e5e931f093c2f3494387da263a372c6cb0991196e7388d7702ee397a30ac7330661137e36e838d21fd03ee07d84df08d203dc07d87e9071a1b7436087030c32009423980231316169c04680890cb6198c1fd824d061e0b7a07dc0f7070a03ec364898b12862b3430a86e4928703dc1c280fb0d92262c30a86e512851856364847308d2023404486df07e234944c786630c2a27d24c7c24d061a0b7a4c5c6dd0c3e1c0a07dc0f7219e0f1400883c1004608fc1c280fb062e09ea4c3c6dd21fd03ee239846906b20d84126824f0cc6349437290ff01f5250e56e8779154906fe18e83e302be1b541bd8111037d053e0a7820691ab0e2c03e815090cb12cc354486387de1092412c24d05bd196e389876121c21c4c2388469144e196c3b047f987f6198a3f4c7e91542263c56647e9a1e61fa43c58a388fd31e343c78aa08997250c26547b18a42124a26fc1d3220628e20e9c4df21922b5207dc8d5154903de07b882503a603dc3f4878b01f613c44c383c5078226dc3d8886483a703dc3f4878f0eea1e2c07d81d31486261c56a8a190a3a218a3f4c0fb03a603dc4be87f90fd213c4431851d14aa0f141e08611135a1ec44fc47f9941a03da0dfc1bf068e42943fc49439316250a07dc0fb01ed0e564428394905b0fdc50247b58f6a20b2198c31b0661289e36f87130ebd2216071808b010e22140458087144d28c60be8ed0944f06040ba81831b252866306861114b5203e449880e942b02340448311142310941a682de940b02340458a0186461c7c1d349eb925e1dfc49347e5822604444a441d381ee074c3f280fb135a0f1450647e581ee1f9407d499982260444549859912bd1f963f280f70f16074c1e289b692df03b42a4815f1cc5250e527878f1559074e07b81d31049227e423882f9142227a32dc3fd09ae15e20e9c0f703a603ee07d877f0f162aa20e9c4f101ee074c150802300220f1c1e082370cb60044010810310ca1ec4417860d124d21964fc878b140120be10e87b10c1a20bc07388f0905f022c0438e871cb605fc6b8465b81ee25f43c589868aaf196c17441d388e2074c2ad81ad0aad1b9637287e9955a1dcc55046e58f161dd456a455781ee074c23885590ab6155c1e383cf1429155e07b86e503a614b423885590ab6008c00882a1105e21941e382371316155c3c789eb146225d446b8a4f043a03ac2cc8e6b0f5f078c4a145578542008c008823709e21fa20e9c0f709e212ec2ab81d30f5e25ba4c5c7750eee28e24b7c0f7104b28343f2ca0501ed1ebe07b802300220f041e2841d046e1ebc4d6878b136d1ebe07b90d30fca1eba3f4c98b12f91f9617d878b12f91ebe27889870f5e1ec450047af8bda181c0ad8ab48aaf023404380230022074c2ab87af118a25f4480878f03d225d41e083c512de259c11b80e71cd635bc1548e6c8f5f1fa450b87af13f223944d6891b01ce0f1451c81e71ce11ebe1bc87750f1e1ebc1e28905119226640f480e71ce11ebe045808913d6268452788d712220c6c35983b901ce07a450883311cb220940af87af12861f941fe81cd021e04d250bc3c1079628564d0878f13591fa63f483c1140a283651c878d154128163c5898f8f1e290a3f4c2a10046004411b87e9131727e43d885ed0c0e056c54d47e98f16280410e87b10bda181c0ad891f11d207a40738e6a83a711c42ae860f0786100c3f483bf03a51fa64be8781131d074e3f481d30f611fa64fc878114111ec61bc86d506361acc10e86ef065e1cce4aa889c8c1f183c55487831471183e3c0878f1495100e4d68781137d074e30680fb95a21e0455040f780460044867898b01ee100c502831b06d603ec2a281d3034e183c55287e90aae2b6435c8789148e0f0c1d689bb046e289c10e870f065e209c3d888ad0e6619040ad8ab88fd32a9447a8a0508e2008c010801114ea04242ac80eb078e0f3c52389bb046e07b410e8e6a8c1f03ec50680f70806281456c898b03a6069c8678471004600443f489bb046e087455285590ede1e2428c852315ba291c52e83f10c1e33cc795858b1f351fa60e983c301ee1fa4506c98b01ee100c50280fb03a6069c1b5831b011602242ab8aa514ea1afc1e383bb079e) (ReplayFast.packedGroup 6 0x28e4523c2c707ad28e60468089038e022c0eb835f05be021c0e9841b082a258c460813d021e049c0b98a2d067a11cc234882d0762199486989c3136e265432690f11bb6074c046808902fe38dc64b8fa9192a3ddc15489a1119226541b982d1216d28b60458011004202241ea810307ea04f40eb41c7810e074c20d841512c623040b98127011602340e38a2d0d321a4c1a083a707a928b604381d3083610544b181c5038e049c0fd8a2d0c1e1e8c7f24a2d80220084460817302060c8436e8365145a1c148678702945b1b744608011004205cc082812708d228b43d88706945b008c00c8469011a0224249879f0c46185c12d875705c5286e04e8a0980e21f9e3e788a50f71183e627860f0fcd258e6d0817f1e79230620d817308e2021c4608d7502fa15746e948c1883605cc238817f02f6157474e441b82e6022c0438d8b037e11e477a441582e606fe238855c824f230410184211fca049c48d892f0f0a249a093ca09118210847f28415083611c4101855d03fe08140e9808b08d2258c36f8a1b145a15242c685850a9629e447c895f1452057c63c8ef31dee049c2bc83650a2e090c0df8ad8945b022c0438011011a00846e98ef51f5205ec74e8103067a0ef47bb82a9133a057c49c4a1b8116021c008808d0042253450d815f1dca362c77a81871cba040c19e83bd1db20aa44d64963941223042108fe508e2080c2ae81ff1472258c556876d1541258e045876f0a96258c516815f1de928e6460846908e207fc2be808b1552257c5148ae102be15a477b4a09918210847f2841508e2080c2ae81ff040a022c0088469011a0084191882d074e0ea42be86a10d26040c51c8a47155224bc47c8a090b0a039c74f4a47802200840818fe514a6152c2a684c914c928e60458087011238dc6e98ef51fe63a740de817b11f9132e265893c946b0234044894293d71f24039894191321ef249ac9eb12551c2636e870891b70b7c12b865e9183074c79b44cb92720a1c4a041d38116076404484cb03a6236c0e78ce9129a235c46081e9078e23f246dc087011203242348e59146a124c22889350dbe0fc43ca88db1a4924d623884690afa39b42bb48db88e611c423486df07e21d5c2128a8714220d3c1a685790cc613ac35185e683a7076451c88db1cb224d426583ff03a6076423884691c2a257c7368d710aed28e60e9808d01120b8c4f281d911b6396472d493583a607640458089039e24d246dc1d31552076426588d711f2078c27e895f1cda2a4a265c1d311b6132c5258aa915c21df43cf8fe48997076472c84ca929311ec7fd4887914e221a265c8db03b2252467a84cb1fca1e8446d81d9129233d4238808b0112073c23485770dc61b043838a35810e11a404480c9142b117424944cb8ed2132c07d895d8dba4212470c08b011a022453848dd9f4e0ab47f748db91ba1ebc4ae88dd0dbe074c0ec808b010e023404481cf19ea166472c875701920b8c4fc879311c2236c51c89c9142a291a470c08d01120b8c47288e1146a233246dc08d01120b8c0f689d314fe236c72d49f9949e292a4aec6df03b2021c23480891fca252467a87e909263964064845d0e11252646e87ae926b33a44af48f5871e42120e9c1d311bb076446bc08708d20224064807f0925074e0ec808708d202340448a5903a6235c2cc87af129227e43cb893505c6124c064845d010225740f188cd11ea23c446e88c492bb023404482e31182257449e8a158a22396a49ac1d311ae16643d789f90f2e252452c81d9010e11a4044875719d2124c4ac88c112ba032422e80810a2224d47f649f99292074c46b85990f5e0fc452c81d91fca10943c08593071238544ae494983a6235c2cc87af07e220b40ec8023002202344728a1b129a33a40ed891b12921d5c50889f89293021c04480c9105a286c1f8802300220234171894913f310941e183bf070a08dc4d68a9713f225f410e8f669293023404482e313a611a43cb849315422a9422e808112fa23763068fab1c760b4c7fe48d783a6296439381d901160234044894907fa07341af82df11ae239453f89d311ba28e46b88a870f2e396c2818aa491bb023404481d312920ff40ec808b039a0d7c16f88d713a629fc4728cf5039e1b7c52c8727010e032446d8e5b0eae339c7f248db8a02140c27b8a55154a2a3c53248d7811a02240e9894907fa076404581cd06be0b7c67a81cf0dbe29643938087142a233447088d70f123f9406487571cb613ec27c84f311ea236c46e8a8f88ba42ca46bc08d01120ff404581cd06be0b7c46688d71ae22a1c3cb8a359cb613ec47a4a159292074c52c872703b207b40f48a151ae2396c2c9851109fa3f9454787971469396e04680891ced35c60458089039e1d5c7f28a8721ea290a50ac08d01120ff404581cd06be0b7c0438023002211a448489c90192124c1e183bf010208dc86989949293074c52c81d908e2021c234808d011215e43d78ce9129a23044a480c903d213f447e8fa7142a1e5c249895912ba35c404089358c1a24d20e9ca5903b211c404584690112074c2bb81cf19d225244a688c112c613f42b28fea83a7074c72d8a590e4e0764238808708d202243718e6d0afa0324249879b08ba11441c487070d2e139a73bcfa71c6a0b4c7f84e6d811602241f78e6b824607320e9c7270f3e))) (q (q (ReplayFast.packedGroup 6 0x444e3f087caa2231b1c887c3830e0944360de80a0a217040c3698104a213033c0bd8ad0a20f10cc16485c30cc54416154909aa207207c1815101899e10c284dc20b213543fe16d829ea1fb427487dc7e700dd43d6219810d94ba41e2083c10d0026041a879c17b217543c60de809ca1af0b2c87687d10f8e425486b80908ae7127c2b984e8a1df1e8c3d087130ecd43b61659078a1270b4c84950eb842e0a72872c213053943862b6885790de215a86dc8510f71435e002828ca1ab1d5c2bb50cd819e05f40b14121823a048401650cba0ee0272864c7f10faa027285dc0cf02c542e63e8809ca167425c05150ab84160a32854c6a30b7d429e2ed843aa14b0a2404f508b8916422a850c4dd0875427e3dc885108614236165908d051d4276024908e8baf08542eb418f831e41a284dc2d305190846108802c907f20fc45d4145808a0512842c5c9086541f64388858a0d3035c0b5505f809202722ebc5b50bae169a79ec48900c602a2147c2cb051d3afe0de8ad1000e027272ec2cf0ca9313e2ed843e94ff002405148ab80921f1483b809e90bf023402e84271e791bfe247885e8dfb1bfc37e485f811a217a454c48b15b1229e2458a4e914b122c62748a18546435244cc17b21d5224e24290a88db31b4c84d45d58db217522e9c6d90ba5135636d84d48ddb1b5437646f18daa1bc2375c6d50dd51bbe36a86ee8e9b1b5c3a6474f8dae1d3a3a8c6d70ea11d2e36b874a866b0c6c19a432d86360cb2197c31b065d22061ed905e90ff123c75f4879811a3972427c48b14fd20fe427883e8f4b22843d24841914221fa3ecc8410fb10036453800c900b229c40247f790f21fda43ec893110121ae45588a890ab22ac43e4839915620e23d4c8990f5120d644c8854906722944354347906a0d1a3d2c833068d00363d2800c8f571eac00647a98f520032831c08b0112073a47ac6dd11e929f636e8a7c86730f9c19c498f8dc2263a460c4a11181349636f8d2493170e344c549dd8dc22772830c08b21753ff636e90a69ff71b7484f42838dc20a0a0b6c08b02d905a6045816882df022c0b74171811605c214ec08d05390a6604682988883109c220443b884e10ea7f9c08920d102a604480a88ebf1b7c3af43a786460e9a3b3c6df0ecd1d8636f8760853f023414f429b811a0a6a0b5c08b02d5128e21484a2812f021c04b47078dba1c1a381c6dd0e051c0636e87008ecb1b7c3b240e1864e0382382c6dd0e09179e37085e68bd71b842f545e38dc2178a7f8c6e120c5179637085e48bd31b842f4443d884e10f22d3c42b0b4d0866192821898f31b8c83044e78dc6139a277c6e309dd13a637184e889db1b8c27646a5811a31e234ec69d0d4903ee3b480fa91670f7c45940f78ed203da444c519217121be444886e9f570adc862414586ca051419d81029f53121c23a4f9b8a6e3e6a79ec03f042600b2445c4650ab521c6438888a94a71d2432a405b80b2016c1b24897806604bc03847c390821f0a418c04f14a51a3e0278f3c84830d1c3478897106108e6120801504713e6e29a86a89f2b0014004806e9edb1bec29847ed914e1fb275fc2db1d7d31e631a8c788b3b18b4315859d0bd53d9e13380768f8f229c3e34f3d8262111c0384f2b80623b1252ac08b14a93ca651d8a510eea292277bc5330ab53bd638e876285b30b641b24ee5826201c2735c57707f239aa275c6e309d53b7e3548ce9085611d23f5c7eb01e222943ed48839142220a410c84110413b6625d855a9d8b099c4094ebf8c66199274fc041032a035c0854e9d822e0fe40e64e93803a08ea42fc2db0c66217a748c13100ed3a262c4813103e13a1e07887dd8f761ef645387dc80f322643de807780f2000403b4e77822e42aa53ac6e314e939b62bb86e3024613aa3efc8990fbd219e45088669cbb10ac31a84749cb718dc31a86a883df07bc71dc7eb114a1fea70ac6fb0f35376e299855c9ae311d4674c6310c5e1aa242fc29f003a02a237cc6f910bd339e0958033019e03ba64bc1a30ab53256014847498f3085c14f4c4f8eba15f256cc7570cc92ab647f81ff12252aa60438043057a025a552c42b0d512a5e31984749527084c11b480191122002408c811114a2062434c8a710d12a3e37d87a094ff14cc5274a718a6615f2532c2db0c66431252cc08b01ae42ea52ac0d70a7e05aa2c0c6e30dbe16024f8c6e30dbe15da352c3550d4a179237ec6df0dfa27c2529c03100e51fc644487f0949f1d5c2be4a2d8e721cfc35449638dfa14ba4afc327064a00b240fc871103d15fe1c581588af715fc232857a928f119c23785789183047c27447cf8dbe0fdc4a347638dbe1d8a20dc38d05010ce638686d70eda19343a541c7834e06842624149810e0044010808902e623040e38339020605140a480c8838f049c0e38a2d03a6257c460841b02e611c40438469011215744a689630a96081c6e98e370252050c6968031009202743e788a50f72291e0388a398886124a516c1c71182106c0b9812708e211a4044855d145a15f451c4a2d810e02344168a2c947328e40bf8e37037a3fca51cc0870112357c0de8dd4945b0f5c1ea833d058d10560a38206838f230420d8173024e074c043808d082a258c0e38a2d067a28e41fa8a46947323040938173010e074c20d841512c6071c516833d011a) (ReplayFast.packedGroup 6 0x49667a6925782ee3c0a13ac33704ea08da92ac3a102d9494e1058290a4a30984037524f826249362258076a49742741679244a4930b2c88b9245a3220c0a021c0432489491e3548ce9085646b2922c2c5012d473e21391cea4870e2c13c5241899a15b291fc35f04f142ee0ba90baa47b06a404b47a784160c0c3d3881aa14312148505233a466027a91dc4dd242548e6009816ea46f015484252358e924092749c00f1d2548ce3eb88710ca948c600e90b5087d48be22485c90866216642c88710ca148b623e845100ba10fa915c4791bd11f7614d8fb880eb01d43ee80eea4530a64013816ea44f44ac2c5874903721f54437856e9027013c224881321b642128aac1b522aa07ca0e0c0db038205aa912c33d046d1d3e23e846087d30fa43a752238372432a64ac08b0a860e9464a510780aa41dc4289107013d488619f86a8a307472402a918310b54386223804f099e438421851d190a241dc02a91c7013a13348e851b384260e8414e4433809e10ca344c4070b2607da258c213053112ae351869509910d162588689095504ee1b691b2826704ec1a28132a43f0dbc376513180ca44c290ed21d18161de4609521d8eea1e2c60751a9833a46a290dc47d08fe13ba90cc1c902e1485e24090e8a42b045c2bc52138a6612142bb5211889a4842026c04d0b81484626e8528a41f08747c24fa9884e3ea2906c063091210f2853c487214d482e08d84eaa4130d6c1a58158a40f013c880485590aa227264acc9502dd44fe007913ea40b009c11e5203899a471a900c1bd20bd47fe23e8492a3fb06b408351fb87fa1d928fcce2b1c9216bc72340fd835e025a07ac0fd01ea00b2865c049219601ca256c321064e12b2589c0ff162547de21087a28233111c8024115823204540164a098092282404f51f58e821e8a879c7410ac13afe1318bc2986316bc6f34c23a0e641dc75f4c1da21a476c3e8800318371f1c04847f1806e1fc259ec04900aa336259bc11f00592cd622691d2965b0e0c3d14b2b88f63c0a594c5dd08811fc6879817b0fe21f2c0484b138da60d0a36bc46123a5026e024809a8d1b22c436b83e7237a1a342e045018a022c4c5948b2b09f62cb2594c50309fa308a589c50118362ca42888c1c8a0314045898b350a1a2cda589c5130a1e30c2280c4f909fe140459e4b0d96262c3c31d8b0ca2f71acc8bd51f388de11948f8c6e10dbe197a8f7c04900e547b62378097002a0a728f5c065087d47a60228102a3cf035408151e588f635da8f1c47b1b19478630b85210e0d477e2d78c84a3bb0c148c89078a3b74434568d07115a1476623d9012a3af110c8e9405b80b602128eac47b2055474e2408492a3a306cc2bc51cf80c6224a8e6c055086529fe15382cb060a206c40c909520ee29fc8bf4a97811a2a5a8afc2cf22bd472e3a4856ea393133c8e3c0550861471602784308fb704ac0ba80cf01e21f6c83b9156a387003c00d8539033a05bc04b83b90ab947061d0816ea37f188c2908ffa8e2f14fc0b64251805a257c12883648a33126428c84ea8e2b1c5438b84748a3f0e3c28f8158a37b0f9c3a551bb801e007411f51b98d661bba8dbc7111a2d1b5635b854d0e5d1a2e386874a84bf1b5437686f102721a2c12f85c087bf0f7c20646918d221a6c26351b58a0e1bb28d9c0eb026946c63c183750dda227c20651af8e261d8a8d6c533091611d2864c0552191251e23389470aee0ff43b05169a2d241a28d5c193235314e42ad51a788de156a8d2c6eb113e102a8d1c0cb20c1468602081ab012d44660199118a33f0654834519d8726466e29c816ea1ab122c86a50cba1961ee28ccc6a30c710036105800ca173033c85c51978416089a8cac48d0af1464e18180a1232341dc40c518f837202826b8c4271ae1463629f81d4a31718cc845428f854e012414782cb0f5a1f5c04d508d854e423252ac1c914a943fe31990fea23f099401a85af223e41fc113509f888e427a8c4c53d0c6e11d28bec7ed212a45f40b151878a6606ac76c518586be07528c1c7d92255454e09891529ae3121c6b85181859e02828bfc2a70519115602e842708aa224a8bec00b051945ee1b786eaa2f30b4c83c5177836a015406790c8a2eb16842205171a2e203c28b9c55d0ab61b2c38a86a8a2e3001c038516f884e114c449516d819e451238fc71f07ee1d828b5c1b302c545a61fa816ea2cf06cc82f516590d61cb28b1c0670bca10ea89bc1b90b0e44da8b0c04f0066112484290db2231457e0da80a122bb194c8adc8710fad4566019804922321ee483b912ea2af06d482f5155a26602828a9c049227142e602a81b5001a42e28a8c4d304810b6616b82d8a29f06648a6c0d702dd427e347804f099e427a8a5c5330ab1138e27184a2a293208c1975147869607428a2c1b702c5450e02f806106c938ee0da81631c7607c28a0c1b5219343240b1513f803a08f20a6c14d02820d9289ec2d3220a44ee83780a0a27306e42c49137a25644d60f8913390021f52898c06706c944be0da809ca25b033c078512b83720272894c03d0976052c082512789ae128a892c213056e08ea891c2d30141422e045908aa243085c2d3511f84ca204a88ec131223701240385119825601c2627c487189d445e165809ea22b0a6c00a809681cb082c151822501ca1ea2314c5db0c51)) (q (ReplayFast.packedGroup 6 0x3f0c18782df114a0b8a066c373099602443e2804d20ee41cc029800b02c606d404689ad013a103418f8009108e1e948528c8e813b1da43c4878f137e26ec366910e80a702443e487c520e641dc26580a101a60894464890511ae0efc45589bf13420c741ed870f06e60334026809d000e012402987a9066e0cfc2d581b522d624e22d5c9a106e604e4873884b0b5610323d4c04d06e632242e087e3122a04e204ec8ab099602743d442d19ed60cf474740cd863a132c045808d1dd231fc68b8edd10760cf473080510f5203343d282d1013d014602880530f490136839804c93a3022c04481f9039d1eb60ec90630f5d16ae3b487050c1d0586046816086830e0c383422581a602443e284cb010e023446b83bd079224444978225058e08bc11a8901122224bc48f89270c760bfc7f7422588e6022c234808d05820c2c76e8f6b1212249c61182d30f0e3e347c88ad91f25034e04887cd0f5a20243e284cb065211cc045808708d2023410d822911ae034c1de83c9122224bc1128341058e3c34825830b1846199449390430f0e1d5c8264341811a44147e242258c76249a069c32901221f344048229120a235c4df80a111920efc4d088ab07b602344e889bb01a63f1431d89b681a70ca404887cd10120894114890511ae26fc05088c906ee0d041df89a111560f6c10d87c520e61eb43e484cb07061c141a1876901c6034c422840b05fe26da069c70f063a1ad441c886b1a2e1cb414685ab19460b4406949d18d6a46c448ac1ed13590d061df89a111560f6c38786b50116021c36383411376181c37791b10f0622740ec886b11fb06c42a2872e81a7034c024805120f604da069c7a9009a034c12048d7879a0f2c48248ab87920ecc4ce4403880626ea265c0891c81058623d8fc482af00c44558090813b058404e41438116055a07cc08b1df503be045808d1d1e05ec77440a181de03e407f83810116021c04680890286045c2658e1d1b223ba405081cd02b23b4c46883f91e1206144e889088997050c04384cb11ae07ec6d348d791ae132c0a180ef01f203fc0bf81fb11a23d5a46bc4cb028603bc07c80ff122a07ec47e88d1125e3d5c2a3891a8997050c08b80ef01f203fc1c0808b011207640e6815907f20ff41f788d111ae05dc4848911148e27442658e4e948f0234062807d1f4e0bcc48044cb8286022c044811703b2073407780f907f20ff407f88d111ae05dc484838102b227442658a791235274616580c503a5235e239808708d202340448dc51aca37d40bc890905a619946fe44cb81de03e4044833d0796235c71641438142050c26548fd811a3ccc0438da701de03e447e414381de03e407f8471010e02342ad81431b4e3ccc7ab817f123629e447ec33d07963c9c46bc2a91209050e238855b010e02240a18d651bea06d40bc88fc828711c42ad8469011205dc93d891b11fa393c0f2859114f2389448881431ca5132e05080ef01f203fc238808b010e11a46c88ed30ab63c240c2891b11fa161c0f2859114f23c2c4888f0f02871e542be40a181de03e407f8471010e023404480c70ab6132c0508d651c6238d472782a511ad028607780c708e203e407f855b010e02846e884791fd10286077847101f203fc2ad8087011a02846e284791f81028609480ef02860ca404380a119b6012419e8db904160a8c1308035044a41fc03740a1859604a4077814308e203e407f855b099611a415288d71a8600c40248a470f761ee43e3909520ee028404848d782fe246c93a83cb14f1132e04580871b22055e23c8f0881df0e04045808d011239440778e1d1dd2132c06180c72182055c70c8ef306b60d7c78582cb05be274449e856713a5132e0fd8e5081df394426581290652023404488d71c2638c401b80cf02f603bc3f087cb018e02441528e3491af39441c088d706b649e246bce51070249e446b84cb011a02241af81171cea0b7c75a88fd121206f470c8feb05963f0a75ac117011a05ec7478e9b0596386449e81bd1d6939d60638e5191ae132c1c08129065205540a9835b06be045c7ac80c51cea023404482df1ca139d604680891e6649ec7184e51811239447098e35006e033c0bd82a501de444c0484e51a4f639d479d817b1ca149ee0bb81b511f93d66045808d011238747308ee91da606040628ef305be3946165890891af08040a980c511ad38967ac8e25036e39427acc1bd036a3d6293bc2b31f89132e1c0808b010e02340448d7b1b8a35946c8927702aa054c6d3835b06be045c0ba81b511fa0ecc1e484cb018a0b7a93bc087011636446bd838108e249dc0b9817d1bea15741e0874112ba1fa46ff52798186055a93bc201010e022c6c880891aca0e042388469018607ec86088fd0af206f46fb428b8182055a050c0a1013e00240af828aa4eb08044825273854a435a938c92b123e1abc488892f121e0f6c8d84a79a4e215242a58a78a4e324542a3892ea4df109c214920aa4db02ec69c452b897614aa935d09100aa297484248738fb221ca8c8c0a123220c12934c1af0085499e0ce809690ab21542d852658416421a8e0c5392381498e3a186a8a4c314cc23f857ca4ab14e40cf925485b30d9416c839d0531497e92e8de8a49b04bc926404d81a204440b1404b8096013292ec4792039496e2ae855b08ea1d0c39d84b71549) (ReplayFast.packedGroup 6 0x20c86140d3810e023486982c7136103363a083d28143021c6f0409d82f24552028c6170cbd013604e817300a2013405080870792235c1df88ab137e23244d083db019a369c0b181a113760e0c3638707068603bc6e882730182259c66d80d300da2692077c0a100a20274043804d079223241df89a106e6033445583db02e6235c4df816313761b1c1c187050ed2103442188b1011636446d381a11af6033c0448d65011a371417582cb132a0b8c323868b13861d5c8ed8df6819b0284028809d079223241df89151341027602880a1013a241445e83bd1222033404e8051120a021c026808d1b8a02246b280a1117a03bc49783bd12220ec448783db06e6058c49583830d8e1c143b4840d108622c40998dd10596242417186470d16249c49982ff07f6209448041338142027445e8051120a021c02680ef125e0ef448883730762243c1ed816312561b1c1c187050ed2103442387b71b4e0b041a180e3026a1e7c1038113123103be04e805111ad027607783c101de0ed40288087011601346c880a1079623244d689a1133a0dcc0f5809d02be0f6c6ff840d12721d0442388431bea1edc458817d0a9204d44d3810f022626ac2cc8499138613a42b1820e81df0144043804d01de37fc8888133027103be043804d01163644238855d1bea05e46d380891aca02346e280a108421e7c1038143059603ba0a1c1b3010e02340268dc5011636440be8d7b067a36e410580510112359407c8dfd0eae37dc84b910c81f344ec84d4051809a021c0288dff01f20f0409c40f980a2444402680871bfe02346e28dfb054e374407c8d7b0116364430783bf083a055c0ba8da680a3013404380f91af6022c6c88471028601440b9817d0aba37d2028c143010e01340468dc51bf60a9c6e8841f0ed2022c6c880f91af6033c0448d6518d231ac0508157076606fc4788a4314460dcc1ed82870816211c42180511162476c6fb820f15aa1d5c9198dfc837f021c0268dfb0286055c1d9808d1b8a0a9c6e8841f0ed2022c6c880f91af6033c0448d6518d231ac050863f149623e4514837307b60a1c20589e5108e210c45891db1bee083c570875707f6266417482430f49055e493863f125d050e043804d011a37146fd82a71ba2107c3b4808b1b2203e46bd80cf0112359405083b5079a1d046fa817d121e244445e83db050e0dcc205884b10ee476c48d81ed0b2903e6043804d011a37146fd82ab067a36e2077c0c71ba10136026817308e2050c0298143009a05cc04680f902f606fc0ab80ef067a06ec16882b51f8906ee15482ad1f1d03be07782ad1d71058e35691b082af11ec888904d0796285c4dd4143809a050c0bf900c82670ef41e08402819b07b448d404d83760134066901708e2014e3a0855c809b0f241e68053014202341df83b302ae013409989f902c63f1431f8a4311e207b4550416380a6028404681330f5e33d40b181d3019a022c04482a9055a3e3c826833f0f461e7c38387570eb209cc0e6831902c30d7c1744133844a3cca026c0cd00a6028404588c9135a26844ce837303da0f6c769840d009a211c01880370f6e04ca0abc3bf014227440ab80a1077e05843d68225855a3d72107c7110e99055e0458089119224e44d08e2503c23b4a066c1390ed244441df83c11269014e066805302ae021c046822f02cb0c4c163415783b2028448088c5040607e44be897511660dcc0ab884b10ee11e409c859682af04e4206405388f60234029890502c6083a029c0a1011a080c0fc80c302ca23240ab8939135a268404e8d4900a63f120b2c0c702c9083e0638fee841b1b4c85e41bb88f24032026c0a1119201344d0405386e60444265808b006201240488053009a1f1418f820d18fe41dc2e08843222e419a0b2c08d11ba058e152927682af241410181f91166268209cc76922221fa2069c25d03b202840118011119224141bb820303f226b44d088b3127202740888411108e210c41787b704be04d44dd80e307061b1c1a083430c3a08ea066c0c71fb20334493820314860be44db83c9124d033617f813905ea0bec265808d0186034c066413983f207fc48840d3a1ae41e468f87d10062306a066c08b09960bec17a80c302720bac046808905fe034c1718647019904e660e815719f5034e4e482031211033600c80c3019a41146a2903704ce41042278c4e819b030c238808d0112033445382e308422722066c0cd01a6099c33d8d4a81a70b9482488d70fd20efc49a40cd88d2124c2278ffe809b132c04887c520ee014c004804d0496027a026c4cb00a602443e2907720e60024005816306e601340da81b318460c7c06984cb00a602443e290730016058c0dd80cd02ca0e4c1ff81b5011a1da409c8c8f0416322411a8337067e235c1e4870524e104e6029831f099602443e2907720e6002c0b181b5009a06ec066816506e6308c04680890f4a17041a388b71076211c3f18333027208941078289072e424c20490790ea20bac2ea83c91266248c48483fb04ae0b7a122c6c7068108961cc88d707921c3c497416581221f14839800b02c9034e04f8471011a034c85b8c8f1986332416988a7198d034e238808d211e445c7e38fc3114e3f22066c05301221f142658c2320e6002c0b181b301a603340b240d388e202340448243048a092c1068967132a)))) (q (q (q (ReplayFast.packedGroup 6 0x102430b884714ae2034036826a81830c5451e830b13ae0f741898981048e0dc455a82eb01421c9c3c3840b108e210c4228827105e219c458886b0f5a0ce455c8ac1222220b44fd8a1f06361ae4387833107aa038c20180c1040207e454d88e912a241b40888a690f4a1b1424a8c5881431da40508a1f105a2b0406883b9157a052418a830b147a275c55a83e1067222ec42685d4829320b456083b9157a1c34043808d058e0eac1db83b1043628f448f89fb07c205241b486b9065e208c3da88b1115e1a2c396866d156903464d880a1143e20b45608769011a022406882eb083e28f41f0828b076a2af4168898106e2102c42188b10d16191c18e83f3156a0ba4324825715610c7614580a1143e034420f89b106320b460508a1f076a2af44168ac108e6021c234808d061e2ad4332879d13ae18fc36383410c9a3f44706827305523e7a145c0a1143e20b456080d1083e28f41f082eb0ed2022c04689fb06d2102c4238843104e22c4077830f156a275c19c864d157a46f438c83bb0e821a141d3891f06620d6c1a580e7110a038c14588e881df0bac51e882d15820f843b489fb06d2102c4238827011602344c090df065e1ae455e8719074e0fcc18c40d19362008c00880ef047e034c0688023002226c4077823f01a6023404481c7147a250c0dd41c785fa2ad2077c08d01120ed41d483b3147a247c0a482f905de26044eb824d07e60b7a050c0a1147a071c1de89b10782107c0778126838f028451e8471010e008c008808d004202240e38315058e10841e283c3047a032448f807d020615741ca41c7814228f40118011136208fc20f80d301df03bc0ddc9d701ff0bc455a40ef946a03464c082fb1569028607780d107fe0e4c54d80ff014208041e840a187260ffc06889b101de2a6c07f88ed12a20f6c4fd83690ed2076420688470f6e209c0118011047e23a4103811103760284198832d026a1aac35986bf21be143c55c8a69130246fc52b40a193f603ac53481c721be260405085110a1e2ae452b82898d8a46fa0e3c023002208fc0438db907a61cfc0e384fd09322a0a0ddc843106e211c413828905a20cbc3428399054a06ec869812f0182343a168c08d055e0ad415490d31f8a03040978d188513210c41b8847104e0cc4196868505520e6207fc0ef13f603444d8876903f607940f6895101fe23a20fdc9b1011a0cdc18f40ff86d20f6c045808920c633d42b183330822045c4eb806b00fa05540e682ef1302038c1fe8881048e0ddc56040ef81a226c41ed83ff07261da40458089009a03fc077898106e20be42058843108a20dc458886b15360a244a881fb20c6158c1078ac10b320ff454181cd09fa386447441fb864211cc01181fb03f223a4288850f0a1213f455c8a5714d22a0c36e83830d8e478424c83d70b4e28b2144c3db07fe0c741688289123d0b460d98a9b02e6057c10391b71a2e0e04560870f16262af4534879305a10c7654d81e50116021c144891f02be362476b82b51d9d0a2654d83ff0ed20f3455e870f20da29a43698101165a0d0a077c0ff15360dfc02680ef14ae14142878a6904532c4c47440ff81a2004401180ff047505961bf804d04ee020403e8a5711d2144c0b28ab881ff01342348a9b092603be07780ff0c462ae2068c0d115690596363870681a317043a68843106e0f6c4238827105e059455e870f0732345c422886b07fe0c741c987690116021c3d482eb06260c2c4c089d706e2091c14487ad15722a6c8368a690d8a03442f6834113f60f5435c83310e5e038c2a280c703610346433880d104e0a84134826b006a125434186b90f4a012c11480d110121eaa24ad06d14d2022c043872f0a8a152c48f83c913f60cc407181b1098a08040fc8495093223a44a88a830fca04bc2b384d48f5b1ab430686ea8f53021c04687a9058d05963b48087011a1e4c55c8375079627ec359917b065e183410d816513011d4628888e88e9b0f6c1c98769010e008c008808d01121754163874d0ea20f244fd823d11020bdc4eb83fb10491d36043808d0ed2175416383cb0e9a27ec0ec836908191ea610d875907961e4c4fd8ab906d2165a3acc21b157a1d441e489fb06d21ae4197475187fe247c0a483d505fe08bc4c0474d810e022406484690e9917061ed83ff0ed2021c234808d01122b040df88bb109a17042ea80c9058e1e7c3a6c49301024372384c6b906611756175831308160dc44c045c18ed22b040df88bb109a22d441c83ff0b82247c1e7879e8b8307641ed91b7081a057c1b9895103f623a20dfc71107b6023404481bf0e96275c323830b05c516ae50f882d1581165e359832e89971e641c4895c882333d4208431f810e008c008823f1b3a008c008808d136208fc18f4411822e0562201ca1f13f6022c0438abd07aa1ae438788fc86ef211c4218827101a22c4198826b041e1acc2f687690e122ae21a3c11703990cde19b82b505523cd219bc087011a367c1558dac8667022c0448e9c863f3cb41568f2085a3141c55c425f834e014a125c5110d66487a121c15f123d08960458087011238846b5817b1c2d06fe326877b0e2246f20abc827066104e60af81bd143e20b41dc8ac102722af20a1c70f1a2d04e63b8870d0e9904ce1f983a681ff03bc55c86c71ff503be27d85070a222a0c53488e901fe) (ReplayFast.packedGroup 6 0x3ec55e8a3d0f0e2ad2050c76d156901b60458087011203fc03680a11ad638840bb8e28814301b407f80c11fca028416589d71422238451e895103ba3d42036c0ff01823f94050806d1362021c046891f07920f3c1e189fb157a28f41b486b9026a0b2c4eb88e112a20344197821b058d03461db8a1f07b60f244fd83691046255441b884501a603441ef41358112393207fc06d009a022c043808901fe35ac71081350272247c0d087f11c2d04e6044808b1c42021c6b58011004205cc112817f028e041425d8e54826b022404580ff1c4201b44d8813507560f0c1218a1e826b06cc07f804d026a05cc20a8224826b021c04480ff1ad6247c0d384791ca903fe0ec80c11fca028403689b10596275c09a895102862a6c0ab8a3d116603fc02684f1037a165443a887b1162213409c83df123e0da41e489fa82af03047f2806d1362022c0118011011a02244a183ab04060ef44c08a1f123e08f4130815f1dc5050e0608fe501420b2c4eb813512a201340608fe5011a022405082cb13ae0b8c32381d909e2022c0ab81bd0286260412682df07f62b041f488b910ee165454d4157818634020a1c0c11fca01b44d8825d011a021c0118011156a0bfc51e83bd19e104d60468089141a09344c081ff147a0bfc55a40d183b206d416840c180da26c4160806d1362030418a8a3c818303041ed83e10b55030603689b1018227ec06883c9123d034607f80c113f6028403689b10baa211c42287b710d6013427883cb07622af450f839702be254436a8a690da604d40b18ab90706149428b834311d22a0c071837301a104d60ec81e719ea08a207fc08b010e03fa060c08b010e030407fcd9b08f63c72069c3b7079e287c0a18abc81830bac1b4840b108a21ac423882f104e028403689b1010e03046df8e0f01a6247c1db83cf143e2af41cb86b908ee1cba069c04d09e205cc0698331243e03b40738ab914d2149447440d386520134043801100421acc35f832b157229a46c3852502050346089813481830bac1b4840b10922244050806d1362022418589d7156a030423d8e5681830b4c23d867c814302347de406d811a01b40438dcb08f63f4a036c2a10116021c011801102ae034c11f823b00da383c78e82a51fca0cf4765817b123e0c3c1d989d7050e287a036c02300220a8411f823b054e3f940368abd076a287c143830f13ad01b631f8ab4809b11cc0438023002211a4050806d136201340608ab901a2260418b830f147a2ad44eb878d01fe0a1c0ab8a1f01a620b411f8ac10cca0ed43268abd0c7e417207fc0c1157201340688981062e28f455a878d00da26c4050808b010e008c008808d1b963bbc7e9863f056a2af4069823f067a0f3474b817b123d034603689b10142021c04680d101fe055c6e582b51fa5055e15482ab1c1d03fe068806d0022008c12e823b1362028406940d1956a030455c878b1535030603689b10142008c0089111047e2ad40688abd0996257451e838d1302437c06080d3810e02347d08f73055a36fa068c47300da2ad402689b1014211a431f80d101a6260418b830f0c3228f44eb8ab10cc61e1c325905c81a703442f6806d13622ad431f80a1222227ec35c8023002208fc02682eb06d6437c1978fa110521e1c4078a3d04d20c4412389d681a301b44d88ab50c7e008c00880a1222208fc8518ffd130228f486f87871f41013603680870046004404480d1147a055c55c80d3047e08ec026816501fe0322069c1571572034451e806d13620284045808d01a601341d4837d07820efc50f8abd123e03fc5438a11084a25444eb83f102be0a1c560876b1ddd03fe10287511535034e0ab8ab901a228f403680a1002200844fd80d313ae284451a82050406260454d88e90206247c86f851101ce3a12069c0d300da03fc4d8415781a228f403689b10142132c1c49111024e1c1434981bb0116023450883ed04060e9c1ec40d180da26c405080230022034455c9111047e071c06940d181a21e3455a40d180da26c405081c71fc901b6050808d011201b40ab8a3d05162ae40df8abd0f063f940a48a1f07b609ac4eb82e30c8e0ba445b868b15820fec55a82df01a209344c042e980da02340ab8a3d05162ae40df8abd0f06021c1638149104e1d6455a426b85ee2ad20dfc157147a0a2c55c837500da028404680890772287c13582e907962ad44fd878d0d663f9417b89d7049a286416f85ed07f61bac560889b116206fa174c28b1572055c51e837504360284036826b045e27ec2cb8955108a0ee450f83db079e247c55a878d1fca103417b81d903ba275c168c8e112a10a2e050806d2222021c011801108d20234163823d14fa124a0abc0a1077a055c55c84cb07121c143628a69157a27ec238808b002200841d583c3143e247c085855f0a9a03b41ca8e6303fe057c4a84157877a27ec05083c507560f0c55e8a1f0e1e247c55e86b306de11c40458087153615743c0854b1c0a3c54397817b02ae22b2135c981156a034617f878d1fc903063c88a9a80db030455e8315147a0c2c4eb83dd156a0c4c4c082eb014211cc008846900420f2c1e789fb123e034455c88f500da23a40818ac10cca039c3bd864d1d9903461b8860d0d661e348d2406d93ae0f741238371014211cc23486c112ba23d4380834b11d217b469281e70cc6)) (q (ReplayFast.packedGroup 6 0x1b14292908890871f4c41a91c8907f13742428578907716dc2da86a89073156441bc4b910c920b629c819f0ab920a637d862c8aaf0cf42ab456d8b1215b220dc24d0835103e29f840e904b06b42b04823874211a240ac19914a920360d690f284830f6c1204809828e068c2b082070782041a3fcc04f00e11fce13388128fd7101c0fb47e98856085401647e58b16101c0fa431b8cf20c6a3f1c2db1fe51f6e12b85e88f6f14e40b847b582ee45123d8c6c90b7d1eb60a584bb0a611eae15782a51edd1ea60d982108f4b06a4021404b809645220f7c1b703de05223b2c6cf09811d6601391e88ea31264275473987e21d9225ac4b50e711d3625d85d68e971cdc39e92468a2f156428b879a8e73036419c472f80820afc91e45a7842a169a396c4d721a91c4639e85588e1b029c07746f1832a4532376c49704810b861a682e08dd30c84192823c8dab0d640e8468b87260a4a341c4bf0d5119f60cb816e8adb133c2b6466784260aec1124661835a156a32ec2bb14c9195615590aa8c17009c11b45d7867a47f216ec2dd1e791036244840c8bab0b3432a45c1835e0afc88a4139825605243f987ef1012250409c45ab8a6606bc2ad4599858a08922cbc12b029205d406787ea8adb06dc2b64595857e0e840cd91ed2472025a2c2c749181d155e06b819723d105b60ce853902d9147e8b984748a3306540684513880e0c2226ac4710ab61d0c7cd449588e21cf47cd44718aba158425c8f9a88d314e48a74415913210540c081871da9105644c90f91cc510461908325047d103e0e48ff3003605c2206c6e10dc6018c220440986420c8c1ec41c3864e0c8c0b7414581ae065c022833d021502860e180a10289100e00b802b046d0fce2e4866f0e92311a1f4c11702a90f9e19e823887cb113424943df88fa39921eec17922810f260bc8e3a81f30b4c07c439d8cda3972069c36f01a50e663bf87ac8233112c08c439780661f6a1cac6b123690a5e2d2829687070dbc2cb438188fe124a1bbc2bb23650dae2438b2886870dbc8dc43418236147a19cc53b224d0cde31a9120866b046c28c43338c5e175a197c6e311810cb6361898a82cf41c40b3432b884e11d218fc11703a90c7629c81930ab90c6e203830485d30fb417342d18cda194a14bc721052e18e2145c585239509fe36885b884d7109c44942438ff2197a114c08d2311089602292248423066452c420f8a72067c2af40f185720e7416a8298800f001c3fe87bd01e107ee2c484cf0ad9071e09681f0837f11f421e41bb890a11d20b2c8071029058e024912a82c321e4354415788522a920a7c88b092505260ba916c828704ac0ba912c827301bc0048226826b09840248035024f01cc07fc7b920ee445a07dc449210903de1f28711073220fc3a540ef8cce119c33040d38b2e1ccc8bd40d181ae05a2050c42700ce0842036c6590cba11d2026c3790dd5008e0508abd00da1da402684f1011a022407b8a3d00462b044168793143e2ae455a80d106ea211c421882f106e1bb437886850d6618342fb89fb13022ac41e5824f136241ac4eb83fb0aad008e069806d01422af439c80f7147a01340458023002202343a380fb143e0ee41da83bb074e03bc11f891f07ea25440ee81fb029e2a3c13f40fb81ee28f41f0806d0ed2022c046808901a21c4442188b1041e1d2c2b1864701f6275c07f895107f205840eb40ff8ad22a6a07dc71100da1da407b8a3d07c2034442188b101f61d2a069c0a1157a01b43a080f7147a1da4043808d0112034c50f83db01a2210c41b88b101fe2b0438891b707321d2c32382e313ae0a1c16982cd1362357c71b83cf02fe247a07fc0f7147a034c50f80d1108620dc423882f104e0f6c03680a1157a1da402684f1011a02243c98ab9156a0dd437686f10f521a1430685f713620e644c08ab1050e093c54589d681f7193455a40f780da013420f84211cb103461ed8a9b01422af4036876901a203dc206836913f60f2c0e389b081ef028455e81eb01ee247c4eb83cf05de26c2069c0a1157a022c0118011011a0ee41da8719074e26c411f83f321a60bbc4eb40d181422af4036876907b6220420789fb15360f340f5891e814301b43b4804d09e202840688a3d0f2e2ae455a86ad01a622b441786ed0dd20dec1bc85ed0bee182c47489811562295c1278083083e42b2069c0a100da034451e879715721ab455a8a9b105a287c38787690e5e1cb42a5863f123e0f0c4d840d1814220b450f804d09e20f6c54d80d111d20dcc0f6816301a62ae2068ca9b014220b450f83db009a13c4045808901a22ae40b181d903ca27bc4a840f783b207b40f288e906662542069ca9b014220b450f83db0e1e01b43b4804d08d2034447481ed081a2114435906d0f6229a2068c04d08d20306293849281430284393879f00d9028606080a113ad03061f6831108e611a4046808911b60b8a050cac10e1a1c9c0368769010e02341f38ab5067222d44aa883910d6028409382f1136205241de83c3058e287c4fd891f04361ae43978d1702fa0cd2050c41f00db013403680fb157a03040508ac08183013403680fb01ee0234044882d143e03044a1838507e2275c0688127084a2af4238808b011a022410181ff123e254454d855d02be152c70f82cb1dd50346026806d01ee0c5c060c04d00da) (ReplayFast.packedGroup 6 0x17ec2f986090c0a2f222fdc6110bf617fc5e24611978218446204169918a05a2621c6070c022622441c98d159e180c55d482f905e31146218883188136262a6854b14cd361e23c8de69ad711fc2bb4d5f86223eaa6a6c43509d52da623d8de496c72d945b4854716c5352e37d862a9a9347443dc4d19a0e61fec0e34d178c6211d2003c1b92272001c0e34d0fa38e2b64266846f21a933d60e087b8915f12ec4574cf1888e460a56ac05515a933260dc9180998f42bc35184c699871abc30086ea83ef07dc3fe88690aa1325e38d875e927f093417340658a661374135883f2426019449f4c8f871221d2644c6b322f631fe8b2889c987f00d40374c3b987e3ddc61d8d14987f30fc7fa82611a9930fe13182651a592f1e21384608d0f1a1c7a544ed8d2613b2447c6a30d2a1302441c5f9178920be4178883178617c45e348838c0e17f461f482f8c1a17dc3008bc08d0f3d342d78f228cff18644c744ed8d3e16fa21cc32f005a10e409284ec8ba7192c33f888f110620bc2e986870dd531b61ac834b04f126fe1659117054626fa635c6650cbe095c2f34c69842211a40cc8a9b11353176018909e98b74424838920098b314fc41f4b2f894e2cba61ec2ab21351cd60dc81c68e63127424d816e8d0b1cc4342873497bf1dec61e4bdd8906124a44fc6b30c2a45ea205c40b113e45ea5c5cfad21a12e1e5c38bdd171215ac5f34b8797be2e1c2b28b8a97bf159c2b48bde989f04ac88d4c4784c230ee1338f82985b11647b6482988b220a2404c4bb1011165e019859698530a8c9324c2781ae45a242cc54110b10e661bc8398984706b492d4075806601d260ec03322e1306e237917298331c6c23a4c17a13a0b3c8ae4c15819e05f48ed4c13888e481a596c44524d52ca616590aa962704ac52b4ae18ea6197a56cc0550eae122c56ac6650cbe0b242e190f494bb29748e64ac18002445a55ec03504c201ca55cc2b1044d27ee33889fa956b197c1218ef49563116c24945138cf6144a262c6a30d2a1312552c44f23a52a8613390ca9247248c3e84a9b80ca036c21e812320c11eae15987aa95170aec8724a87950e40ac819867b1fc12a1e5438fdf0cea3f92543c6790cee40ba541ca5d238d29f691b907d0ca529e61fd876089ff30c46da44f989fe13e460a850d185113e627c84fb1831297e3648a5f0b7d13fe6138c1709fe30b253acddf00aa3582534d245013d071e2c481c694b3060c89b4a5783721d6252ac447009e481c86d88969497019c2f24857897619f629c81990ab5150e2a1867c83f7440442b81fa948f18d487541bb8a7e022c21381ba948741bc1494a3d903e0c1228bc53321aa1d5c26b874b0a2d28d60e4857c945300c4048482b8336010a2d1c2530b46179a0c4c33103121fdc4154a238d4e1a642604a1f943e288c602877b1875288e3bc87911825287e3c6878b0ee6302250dc045067a08fa50cc53321aa29d44274a17836e3a223f5c5910fd5047e250811f01c10c96362870485330c9419182b7053128460318489087d041e0d181470976041a4dfd06f2155049e02481268327064c4df49fba10e0b34408c811060505c662d81b502e11d9e3b3879a938701544e14655a0de19524fcc9f903c6076c5ba49f9964a077c57547b786460c9c3db49ef82b2040a0b8c1b306460c9c62d8c5d037205c429f8c6c93cb0d4c1ab8323064e05a48c681c293af06744df49d1833e26fa4e1c0cf07b926fe29c81c28cfb035c1d2867c93771a848cc45e58b421792460c6d10d5121f60c18de28e9f0ae43a7485989b223022d9c87d0b6519be2e480fb0cde1d2442c429780560a5c23a49b7806a3b92460c0df118126c629f81c9232926ae8b08d76934f1bec4d2c41f23e903ee02780fa90db06dc4368148933b164458547f1836e1fc24ccc53f039205aa4c0c0351301262e06b867c93030994409497d88ee3d1a4a8c47b128711dc6f1493988f6335a49ac37904d11d3e29c819f0e9d24ce23b900c925f11dc752492b88ee3dfa493c4771a65248e3f690ba923f11ec803491988f640c248ac4772061244623b901a921f24246da82ad1ed1242615a82ab1b85241623d8de0920311ec6f348fd933608844d948f991f235dc01d8db491f300e401b8e828ca71724334865290db1fb4436856e91eb06b489448f18e8220b2476c73b24c523a615c829a91c31a5431c48dd870e055246dc33d07a1235e25b80d90209232602491188143068c05048c5a31a05ba460c4b3094522f6299883e917709c41368364917312ec40648b7875a05c20dfc05d08a206fa45ac35f069a055210bc2170bd522ce06f816e84ab094412a83648e9f0e8491444db89b6128a195c74f06561182458c50b0a122f8a0e0c47f038122be2998c96915711641c0414f88b212ec0a748a7837a472a452c3f10cc9226e1fa81d49133065c83448938dc21b74315488586420c9411b487b8366205a43bc19f23810f9623e83e490eb257438286c50abd063e022833d031e08940138215215e042a433c41f0631059632a8165232d21962ec8336909b44c427284408ddf142c37747598092286a1f3c33d07cd00560138015021518a6227862887cf1d6411241c18a664742050c539038202820c7c2c107cd02860d18045011614e40c780d70141212e36e86df0f412126898826a908b))) (q (q (ReplayFast.packedGroup 6 0x3c863898156826f27f453588eb150a0db407581369e3b151c48e4f0f884e3f8c2e48fd69e17109c6ef85c91bd53bbe2138faf0b923eea775cacf158a17f62fe89889dd3277c4f1877f13cd1c0e1a486990e053b8e8f88cbc9b7f32a405f8dbe9dbf1c4c6cf478393120884501460f8c1e2b4c567878314893b5676a8aa715561dfc5514ed7926224a43bf892c9dab3b54569878b15b53b563c28781159d3b4e3898ecf9b3e2b5c3bb8ace9b3f367c3bd878d15bd398e524878b1475367e52887731491183e3078c6d8f221e34553460f88da11ac231860f0f0a29324a2c8ed1071083e215842911da083a0f1c1e3129e07b44a241418282330c6f64a0980622822627c5f70bf22632502c24d18da0b7a294c3850a5123fe55b89830c1a2aea0a0c0bb028202c47264141884e402c69e804f140a3d4462784470892405c81781411d5e23fc7838175019e0e5c70e83dd094a40a42d5902091ff28147a881411d5e04ac01984272016013c47f819d20422964455902891ff109c805804f08d600a40b7816b017e0e4c0d98fe520be1f4c4a0806f04c2367a0a0ca05013211ac00b802911fe0654613919f0de2025c45581d5028238861d8810291ff02645028f5108d63c1c0da81a91db240840bc88ff1156073a627cd3d140a3d44213900b009e313c75780bf1fca388478390990fa6250455e87a51f11388605f8fe5084e402c027846b032a467c37881b30726417c3e98941157a367e7c48aa9206642347de4c4f9a7a28147a88427201611ac2318033189e04ac3dc87590372474481445ff894e237a0f1c1e303c228ea0edc0170052025c49481db03ce256c52283ab159a17fa6a6c2fb1345232e465890701ce266a660c2671bf932fe23d8dec940b3534502846b034e15742158429197e33044764d4d817a37b253bca6714ee345e21484270a2213ec46f920b14c5331e36485b8998711ec8194bef891a022429e8d1680b3017402c84ea959b0d3c5664bed890219925e2c4430701183e3078a3b08e904062ac81010ab9281623c9020830f2f140c38a051d492f9e12b89dd0cbd2f8e0638dcc97b31e642924b1196222f645f3877317c52fa67f18b8b1c952f663bc878b17dd2c465f48bed0eea2f82556c3590bce090a550c5e70bd216843ae848b0cc9147608d851d1a9915fe03e857e8d0b0dbc66146158f0a1a121bdcdc51901092e1bd80e70d6618541254a35962214242888bd88df3367c1538da08ddf1b3c66346b18a7e123451a449b89361302257c6b10ddd04de24b81370df212ba517c30d1c411a162a3868492df183441ec21d01a51fde89884408a970124924439b8d8a14920c5c033154100460108011020506260af854b0736062441e8e590fee062a384d143015103a62a4896f02be234c0748e62822322fc556890d1262245c1b6811101d628bc3844eb581da03a44694c2182be077c768465b8cb639646108da29d3b02c420a4c2182ea363260fc2052101095e32f82570cc92ed66108bb50bf2307a0b0c22902c1168e2d185e7085600b274bc4b7097e3b7a744c2312189372605d8da29b7b11dc7ed4b8b85960b3c7dd48a181761eae5c587ab1b9222846de4b8b8f562e2a73ac4772001398629b87150abd39766198c350f06300a63ecc7b18fa135623884d5096623b272cc17b1655395e22191fe8a3f3e6c28f46e38dc61b8421d4e5590f223b20c3c17b030e3bf2729c34f06960752728c0ed0661393e15f80fc9c7714cc50c8558913f0dbc44f4e3788da10ac21484630b6e184c57086a89c6b098401a8dfc9c631f9c84e4e2d86b20d2c14049358b16229a123c24705ea24d2714c3ef03a9097e299825e80cb01948e1916e9c4b14fc0b544578416447a042c05d08ae02126fbc2b104c237da1cdc70f073538861c2824d04f1387e23f847482cf06f40b392009c3b2b449004dff9bfe47ba70cc19f2335385e1598f4c9c2718dc1d18a8a9c1b036402281ad067a12dc0854e0588fe14ec23a45e18ce2099c925443f80ce178421f4dff8fce027a408c811185137f602491ef0fce423a6fbc66d249537d63199106966f07f41f4452587121c0a09dc6c5071e14943824125824a2cda088c5090222078c09d4137822613dc09b4ddd88fa11442494dc5818e32426dfc47918c50f2606783c89b6709949114db1818a32426d6c323064e14fc90c4da98a421e8a436c74910d9322e63182ad19153676882906f2125364e8ef8cb09b23099c5344d7d859e29a25cfc407173d35b6165865521d9311605f8de298873aac6f481811e9931066208fa5055a3732620c2a70566370a5f2c42b0b7d2f6e214855d0991262e29f898a97930fb4188842496c71b442df487d87e21d8a3d9cb631b4621f46bb4415882a1ecc6c98d7d02ea36a25e2cd8d1bc605f46bb4bc19bba1ca46ec4a31978228c47384bc182f2060c72f47b397821ecc6b74bc1830605e46b64b8b97160ac45e04b6396c63a940c08f4696c706140c38e70918b118c249454d96c615344628be48a9b15342a58bd697830a9c6d848c58a922f6a059c3ef039a02cc21248839e96060475447ab8f562e2a294cc6d0849038608f80e1093a14a21f1ccd51bae09946d9439b87c60e6a011c921004600b2308c3ef03a11826235855a8c0b0adc25845ff87de05a60b481cc8bf716a462188828be7) (ReplayFast.packedGroup 6 0x26e4235802b00520ea41df816f03b624a415482250cb502ce0bd80b30156057c0a0846d005602fc1e283af07820c9414e82a911f905ee059815f08c643a426540b38166057c2318fc121d24442059c0ab02be05040bd80b308da00ac1e183ad0c820a741a0c0bf064a0aa64878fb91bd20aa47c2432584e6100a060c3ed114902ce059838902be118c8748705064a1a4c361914b10fa02ac0a0846d0056005c05f831517920c5c14d823707d6243c4e0876d138902ce055815f016611b423188c50c2e0c4433140b382f602cc1c486dd02be0504060834108261bdc0ab8cb50cd632ea209c141002e00a4192810908263d3480e8eab202604b42ff44138cd6407c80a8ead1e9e1ca409688fa868311b423583ad0e4903061c483f10ec21ce434988ab0e0902ce05580b308c603140608152816705ec1c4819706820fbc08b80b302b207342938bdc868305ec0558413078606a41d683890156057c0a0846d08d600ac00b8463053a03141a084930af22f2418b85270c3a185c11b83eb0e0a198c335890f0d261d845c3902686fb088c7c242b58c7626ca0bdc01700520ad41be8fc102f604ec085437d82820ad400b802906fa19d6085813b1da90df605581db06fa050215ac0ab03b6050400b802902060ad40bd837d8cb624c43c2891c82f71b7405581db02be11b4235802b002e007c2318029038605bc64a83ab02ae1bdc3618c8f0f6624c4483817b00450ad605581db028211ac215842900523b5c32d87b3188605bc2af83150c8218f431f8abf15b61b3c3b990e315c5076e00b8315012d02ae1ff814108d6005c01482b507860ef41d583c502de0df42128389070a0e1c76b8f590206196c1628665015619e47a68f0302ea3aaa055c0170052040c4798a0301ce3a0c738826103b602ac67646659e6e3bc40ba8e9886fb11b4015801f08c60fb41f883ef053e19940548be913be27a43b689e6856b0504236842b0056007c2318427056a10941ac83ed07e20fbc14d866501522fa42f589df13d2276c3248fe30cf240c215ac15f07fe0504236802b002e0d441a48389070a0e1c1be8275056a3d64320867501fa220c774829b01623db417688e988ee3f8215ac46d0056005c1d783c7053a025c3d582b49107005c0af802b04ea0df41c3838906960d340a0846d0cea025c1d6829d01620b7a33ac64108da00ac00b80290f560a741d683a11f8519064e089bd0efe26e215ac42b002e10a401483c711da241c08187b2850f005c7d6417b8056005c11f846d0c8237a47c2821f055e0aa41118fe11f7225c418688e882bf0504236802b003e118c0bd815f056a0f0c1e383ad077e0a741438a870cea0e142128bc907de2ab449d4675950e050419f84030cea3f847c2826313110a1e236802b053a0c5c188833f080619d47dc8f85043e25a44b9828712d919d633a89b908332adc3208ad287d7100c6f48fb91f0a087c1548968856b057c0bd846b002e00a415a809711060fac20c8317067e17ec1728525130e1b14085855f0f6517ee2fd88fe867f10ac015801702b616e419f823687d70ad40af817b08da00ac00f8463150e0fac490842517920fbc556829b12773ddc4ef49218856109c1a683850bce3baa1f5c2e50712261c1ec83eb0849220e0bd8883062e24a448185f90c0618344928921125a1b0c4fa4883950e24a215ac315150e24a40af802908d60eac0b783c5062a0ef40a080170aba083c081810b0276307c1f88ade841f109c32d8e9d14620afc0218f7f1fb63ecc72190011ada40720afc46b002e00a420e820303fe0814543816b02be0ef41e281030aba24a405e818682bf2a1c1078929002e025c014846b02d6057c0c3420f802e0504014810307820b9476a415f802e025c014846b02d611b4215802b0852156c2ae90af0d960ebc1e0823f053a040c3d584c71276267c0af8c7c82f70504236846b002e00942318029205632cc658820f083a080c0ff82051fbe05ac78082b5012e379c159890702f605fc7548c2320350ad6235801700520ef41e281030aba3aa480d817d0e5224c2107c427200a40ac7a58fc7056a0c545438fdf041e379c15f80431f6e3e0c6b680b11c8d083e1078928856b11b400b80971bce083c48382b3055a0ad47ef8fb71abe3e0a107cf4b196232cc4418177030a3c0480d8543041e12fc0ab4fc7a0560504236846b0056005c1e183c7075a0a747db8fc70b22164c80d901101fa15646f384b9055a14944e0878113793f1e236802b053a3edc8158fc71bce0ab44d74fc7802e03f44884adf95be3f1c557876b15553f1e3ba878115c52b7e56d8adf0ede2a9a088c11112393f0e081865b1dad3f0676a81409f5b080c04b48fd937a1e2c4d7421f91fa087410f89fc9f3f29340a08f9b948a1e1451d4a0187ee2802767c3ff1d9d3e4e36584c09f2313d45404f8f95ae1df45514f6f9ede2b3a7bbc0a917d13dce3bb8ad69e5b0504636cc6d1e5a2b3a7b7c791154d34961fe8d2497d32fa47b78b8b05a63e927b7ce2f059a38ca7b6cfdb1f660b2c7214f6b937a1e3c4d74f599ed63d644c84f6b93120e145224e639cc629127acc77f1319313e21584271482263c4bb4601958e18045594aad88da10ac2318427155917f662785fd159d3d5e2fc89768beb17bc2fa89889e6b0504799c78d1e5b1e3c5514f278dbe)) (q (ReplayFast.packedGroup 6 0x19fc31f8a0301a62b3a33fc99b01a626f233ac0ab0ed210ac2f690af072a18fc4da85f78bee26f21caca0315462b3c539836f07061ccc1ca40238056005c00f8029004618ec494466188562d8a321c42b08520c8446046418dba1b7c3ce461f8c022b3c2f8c601158a17c455b461b885600ac00b8429047e104491046018c0217bc2fb8aba8b3b187c2ce460f849e186c2f3450986f6183c2858509154d183e27888e706da23da27bc60f11c613dc46f460f8c1e13dc27e8a668c1f2a042848a628bf3183c2fc8a810a222a42307c8e711ee13ec471460788d610a4231842709ce17fe27581230af917e628184fd154d13de27b84f311cd0ba612682e882bf057c7cf40838a4e020c5e3459d88561b0c2dc42b58832270415a89b8883310642b3c63f0c7a2afa2a4c15b050e086c0698a02895f045c714443f8ace2a6220ec64b1595105632489da88270d7c1a68158881300ac00b823d048a17ea1f5cab70bf22aca1d1c92d0c1a24a21bec46f128d087e1ab821e82771b0c09d437b89e229da1b6c5071a2d0d0e35f8e50868310a470242478c1a091a196c5330cc10c961c38b3685871b045ec4225890e10fa09cc0330271039640380e4843f0d3c426420391261672050c193014107be0ba81ee83ff10ac213867e838705bc20a417b843e260c4b8822312d104460de8ed081cf08c40ad40b39d6a27cc07388de815702cc0558141022205ec1014111816602ac0a0817b147502ce05581410166057c7cd8a4c81670444059817308d6118c36087131e4e1d141a4870321d221d20c3c5491555057e0a081ff02bd044679680ab0282183c0558a49044a044405981410586070c79386c90d9a28fc0c386070be2313a161c225016605cc0a0801700520c94161818702161b9c36584bb19423c9a112c1410156367c52281410156367c7b981410156367c56741118156050430785ed01560504088818706421b347938d9f1ee60c843668f27015608940a043258156050419086cd1e4e367c52283210d9a3c9c7674187816605cc0558141002e00a421381870216040c3658335058612ec7998a37147613ec3ba8ca1194a3c8452842c3816605cc00b802902161b2c05581410e8a1c4c7678225844a28ea0c3c0b3015610a479a89ed06de1acc0c382c3113a255472886e514650b0e1b7834309e2130c51984af09ea23649378a36830f050405580b30386061c79441c382e611ac65a81c318ea31ec52281750cf20dea0c3c7130dbe05cc23581570d96156a056c173002e061c04b82bf00860b0c056832d064a40740be8f02865b3ecc0be8ee6864b109c23b90011efe3f6c6b68e42822302ac0a08f6f149102ce05981411e6604440598f6f02810a1e215827e82f73e3c3c8877b155d04460598141022207fc0bd41118dba0444215842908c623b41a4870321d22572112c77514a102ce08880b3015605045228f9f08da10ac015842914761de43c58a5114921b7c36088ed21c606bc1e78cb513460a74645420394a21de45224111816602ac0a0802b002e04441018a4d079a0f3c1128237047e1b2419687451dbe2912112c46d0156080c52683bb00560f3c14e89a3079a27b452f82a9147e088c0744203828202ac7cd4111822205040ffc7890f0e2a8a088c0b3015605040158017022207fc1e683cf040608fc3648ed30e89080e23683cf00560eec14e814104060aa47b5420388da0f3c01583bb053a05040d281a903363dac057c42701d206248038fb91e9a3c0c75582a3041600ec7f090b9015e39220c4c2b1017e0622074cf851ed20a9c07441ff82223f020c4cfa505563dd2088c11102f705040afcad30f222aaa088c0b302821b041e683cf027604443bd8ab70ef60f34501877b079a0f3c01580170d8204ec11f815f0c8626e20afcf85044626e2088c0b3079a0f3c01580170d8204ec11f87450e2627145078111158618f41be413b885616e42df861f0805044636087450e262b5a074c0bf1ee902ce0558913028224743c88928815702ac1ff814108d600a420e817b02760ef41e183ab078a05bc05981ff040a3b542ae815f022206245158aab12c203a453d4189a1b2362433c901c82bf11ac3628bda827702ac10182250156005c014813b040a040a09dc22501560a1c0bd841d028211b4235842b005610a4014815f075e0a740b782a5120e061c2ad88fd02761b744658c7511d9057e11280ab050e05ec20e815f0282062420483d9054a0e8c19286790c7e373474c893107423962192c02b002e32dc7f08de902ae0abc7c285b7047d0896055828702f61074236846b005600a41e083a9077e0a740b78225064a0a966208fe11f720a946f44325864205042158641120e1b748888471030d0896236802b07520a741e08287083a050419e87ab031327043c289ae82f702ac236846b005600a40c482871372080c11283c107520a740b782a9067a05ea112c205002e00a4081892913720a1c20e846d08d610ac0158429005208941d7829d02de31040c38cb5196e23b2112c28708d600a40bd81ff02d5062605581d908d600a41de83c307560f14501892902de289456986b903fe08144ad88f315460db40c4417b925211ac2ae81868167050400b80290cea040a055c15f015602cc18a846d005605ec188829a82f70c5c4dc817b0681076e05f82a882f7) (ReplayFast.packedGroup 6 0x11b42318ee281d302ac3a0842b085219b4074841f02be36fc516415f909602aa074c0ab085610a46498c91145902b605587410e7e01342e1876908d600a456789b9078a0f2c1e783b9148a280c4948a2502de0f8444f838301c60bac056820e8047170c1d480e9043602ac2358029056a057c0c487a3078610840b7855d1e963c0480d8179004506260c480aa82bf0ad4055815f03130eac3d1415f856a06243138313118a0204055876908da00ac231815f070a0f0c517842104f2198c14f835f058e43a4058857f17d2092a0c4c1a5015503a61d485c301560ad40748f830c4e06240d2c3bd0f4506260558769031103a615a83a90b8602ac3b480e90c4e08bc0c4c5f106ea2b6a074c2b5058a2402026c5c3009a0ea40ed841900e902be154818901d101d615080172056189c03a83290552025c0d2819b035202ba194c8c5010202ac236802b053628bc3d14075918a020469c825d196e0a840158017047e09cc03a8e130c3501d61948427200e013c15088c50886005c152809702e60cf40d2819b1d563d34781812b019e01d20edc04d0752170c055842b085203b431381db064732d465b8a2c83b70a84236802b0c8619040ed8323190a324414e80bf1211076e150846d00560efc187829b03b51906150802b002e1902321c2a10056005c15885bd0c8310442a4823e8b7b02ac2158429190a321c51643bf815610ac2148c9314590ea62e1861e81db02ac2158429196632c4516404d81da097415080ab002e08cc02684030a920ea43218e1302be0efc20f88d887530a84055846d0056005c3208cb7077e107c1d48097053a31022a4c2a1015611b4215802b002e10a451683cd076a32dc04b829d18ce0ab4646404d8da203b4215879d0b7e198435585bd009a15222dec2a10d5a483c503404d81561da44b7804d1416228c44885bc8a9302ac3b48acf107a280a119c42b002e1a6444285be81db0a84462842b002e1b440768699196216fc310888481db230c36882a1118a02ac3b480ed0c4208cc815815b0d5a086c2a4863f06eb034c50540ed91861b440558769085626244c8898d0c7e0dd42df86610d9e25c43ba8979191203b4387890312e60eb43d143759312230c4c8863f196e0a8419f88c501561da400b84031c6e190c818870b1c26192c1ba896d12ee0c441df88d9812e0a92461c2a10b862314055846d0856005c214846311061e7431088851312183c32f89930c9232f451646d18bda0a842e188c5015611b423184271106056c19f80810f460e1418b8281049a198c7448f0f1dde0a9c80385c9206108ce368823317c91cce0d780528aeb11ec6ef41e38852109c2ba920b03c6230c47381e511b1182623584630c0e15da100c2010ab91326235855d099218222fac7330bea2912483c0bb1bc1107639b8932882b10744ef841d082a27a247fc0ab0ea6385412b44c9815610a436584c911f71cdc0ab46b38d6623ea47ec4cf204923de564864b13cd106e187841a91c7020431184608c071d54275835702ad0f86215842907c20f6c56b90e3144917d617989de87d70fac2fa8ac50c06261210ec21d13fd057e3d1815e91bf11ac2ae80170052232c08184c2919f1b3c215802b002e16fc8578621046d15d621484270aea139a465c46b077e157437b48bf922e02cc45f80eb1219230600b8029077a0f0c08546b391e618ec47545658806056c2b241878d6629ec0c389308d67362478e8916872b0a1c0ad821b07290e8e1d18ff50cd23fe21d1c66d0cee414a0e1c3bd08d6005c01486b30756042c0e183a2914b1b74236846b06421b1c0ab83a90e490fae1f58982912710ac213861f131e17ea389cf5d02563ae21bdc429084e1c4c1bd8509154e13cc9058a908bf310a4213835709d60d54236846b002e009400f80290656220c2d1807f0c3e17e466248838856331a440caa314760bfc4bf484d8c463fea423c081062e0a02265c4cb08b20b0a403c42b0c3a16e238cc3230e321ec23d9c92912060bd448547b18dba1b040ab479d88561ec23c1c783156d1dee23584630eaa15da3bcc2ff1a991cce17a82ff13951ab63568ada8ad70bd44cb45699b0635cc1538d7487d333cc1f4456582f63e0a0a0c7330f42050221fc565155e10fc4b245658ad2253c2b2894a8ad315a42b58a80849727544f188cf138e092c4854775931a227c4b84765953a254c6108a208d5310ac21486a88dd701f492146c988521d92356cacf0c7e26f2340c46b0d010dd6356837518fe1baa340c6cf17b5183e3648f268b7b18fc17d8680881710ac213860e87070dd421588810816211c2f6861f104e1b242de821b07051aa619086cd0d511dce2b28a8c8e6731b4731471389e214241bd926f0a0e3e42382c4291f25193e21584290c1a17ec370864d0d9243da326c42b084e095c2f1441d8c9a107456b464d8c9a193c562416987de045c0b444fb953e13ec5444703a4de10a427d836d150a1b6411089f68def10a436984c08dcb29ec31d8a72846b08d43304023804624c2359c3c3067d0e8e1d189028c1b17f44c28ac50c1a2b1a33fc6010442280c31d8a0a8c03264431d898884af11b400b8025003e118c014842704ae168c32f45f181561da421584270be218ec55d89fd01a617b44c786008be310ac2138a03159e034c2f6898f0be119d605587690cea))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10ac214884b0f4617e451640d3815610ac00b8025003e00a421380e70dc2034c2f1864d0b461d4c1aa8157031202fc18a87a30c1e1cf44a8804c831310a421380e701a61934055842b0bc61d5c00b8029003e00942d1835f09de0d341aa88c508c2102c0c4846b1fbe224c327815b215e1e8c2ac852d040a05443d281c281a72314073840b0dc20624055802b002e118c8748613034a3f846488fd901a60dec11e80ad1eea1e8c33f83c31576260c54e870311bd0696055846321d202fc18a87a302820dec4d287048283241480940e78312008c0558463158e039c0d290e903b63f646508313062a189c0a0860f0f4506968158fdf017e2402073c61f01ce18320c4c023118a110c2368463034a08bc1188189158a2b1c3368677046a43a48168de70cc602c41648e4714ba41e211ac8c5088611b423181db1bc234c480a80b1009e198c72082c921e9076e54f8429084e13ec288920b11dd06261178023034a2314015801708c61b84205818921d2184c0ed824901a60dec11e824b1a0a320479180ad0469092e05580bd18c602b48fb42499bc202f47a241db815610ac21381db20ca05041e2879a848f10ac2148a2c83b723141758023034a08bc3708463031243a430982490162102c11882470f66076c1e288810bea07ac4bb41db83b2231430980ab08c643a4205844308d600ac00b842900521e8c1de83ab047a05bc0ed88df0a3a39dc2bc87650cfe38ac7be91831f0109260ec80ab003e118c6318cd701923784054837b026202b43598e770f45091e05583c3079e1e8a0c4c8c5081608bc01181a50492091c04a8de70bf619dc0c442498492262433b8de7017a3d2a124c249017a335c1338de6849309246824247918a102c213842b0c9a41943d980170052007c01285a306aa178c055875708c21b8423582470bea1e541248471075634cc0b7817919f109261338c47058a379a123c1d9131225b44bf867705ee077c0f48de712ee24dc46380b1095d08c601188c5084e377c6978095017a3d0c118840b048e401413386771311091e462840b084e326c64e802b002e118c87486131ffe034c1bd823d015a3dec11ac2610cfe260a118c463084e2b1454f89250cee077c0f481eb200a255c4778a4121d239da117c02308f6069646282a10886109c8038d39034a37a42198427200e32dc65a846b08c6214c42d87c70f8628a4795847902e640ac80e90e90ab602b42ae41a5884e401c02788c5088602c472491cd10b61f0c3ec8abd21da3e1415e8fb8831310ac85780ab0ed20e52087c321015606243d140d3864211ac214837b0da6131c05681010ded0136449902a8047008c087902b009a034c055846321d21e8c465837b2025057e23c8dea809b034c19086cd1e4e008c02685c308da118c32f9031079626e432489c481a7008c055842b08520c8c069815f0349083e2139007118a110c12e80811a72013c01889eb145106960d280e3009a02ac3b489bd1336043c44f41a581a6008c2e18cb51d56043c81581a50c4e083c0af860f078605020afc15f0155083e2e18023021e40ac0d28627009a23140558769137226f4201899b0f3a45ec46789c1113a26a44358615135d0696011810f2056109c80380d302e60134462844301561da412e8621010234e4019804f00e61eec3e38a291bd202544dc89bd1366266c2cd86af10aa1a12087c04d0bda0ea42fe815b046217dc4dc40d380460134235810f01a617b41d481a51106056c2fe855f0462153480e41a5885642ba087c8c5015611ac00b80290216040c291807f196a32dc80980ad0aba1e8c80e82051cee3d340b5858f1e0605e448e40d38046034c7558023015610ac2148cb5196e043c264901d034a28b40c341a5918a148c261410f804632dc65a84630166132487484c2816702cc45f40d3a056008e011804d01561da4215810f159e26e411a8a0306de039c2fe917b113a2554069879d0b7e1b3c53983431252057e1e187a281a7008c0878acf009a26e411a80e70bfa280c05587690436034a073c8c50c42039a087c023009a170c462810f0c42220c0ad8287043608c433a89c0821f008c0d2810f02be083c44180ab0852118c213860f0f2a0d5c64d8c9121d219b465084eb19761d5c65584cf12f60bfc51b420f878a05020afc023034a220c02685c308da118c4de82330c1e197c4e2864921d2057c4d79015015a0db2087c023034a043c188830b0466183c0a0410f804606943ce82c10056007c2e1825b004606943ce821b009a02ac3b489bd12d208cc4cb831906f20924307864b048e105c21189c502be202c1b2810f0d1906962fe804d01561da40d282eb0f460c4418a89bd12d2265c1bc82490ba50696011842b034a056c2df86cf03b72314235846308ba43a42ac837b1fb240347be8d3104c226444bf854712f106962fe8023009a23140558463043606944de89c1067e25a42018233073209241bc88a3101e09a4336877902be38dc87489af11960db480a41a5846a2314055846b08c61e8c21083c30aba069403f81db030e230480d90e902a5076e46285230d910696235801708c600a42ae81030d02061c284901b21d240320c4c6cd1e4e0502074c30b1fbd02b605584290d9623ec2604023875202ac215842908c6008c3a080ad01d2057c5168cb121d23284511837a82bf) (ReplayFast.packedGroup 6 0x11b4278846b0852009423180a70106131c61184c0814f27dc542822112f5020e0268427010219fc47e900681032a742798a6a80eb01342788023118a00ac00b832106ae0d2434c8707109a187411e8c85196a1e0c33f80ed0cda2a1427e8dc51b620564359404d89e2008c46280ab08da005c23187930d82043c3048607109a013430b865f02be0c841a9835519761ba46558415190a10fc0bd80a706160b9a026c4f10156008c3c986070d821b74073870709ee0d24056401f804602ac041801f0f261e640878a51148a28fc09b864d04ae290432485ef2059007e04180230dba2314055801f0c3a1bec37986171942404c0ab82b501a640540848a450f2e03b4304860715ae1dcc807401f80462314055802b002e109c073801f07121e5c326825700ea148428d88a5009a0f0c09d80b3056a08fc803902b206226047c2407580461c1c3498074803f020c01188c508da11ac0128a45022609141959011003e02047ab8a408227020c52680230dba2314055846b085610a421385210dea146c2ac8a3314761e7c51b84970a8e438c36d84a9200232a4653901b142621740ab870f112a23fc2e385e31481039e01188c508da11ac012852700fe0caa041c023118a039c1b3837106e60da408981a5030e06240ff80830b3a0ad447988eb11de17bc81541898046062446241a580462314055861d0c461bec4c186012025061e01188c5030e062646389710a4e09120c3c023118a11b423181ff0102020c2ce831308361acc4798663205640c43388fe08227008c46286c1015e04dc38385270796234a073c023118a02ac0738793021e04dc3268257030e32c40898cba830f039c0afc0ab00461b7412341378156008c37d8ca10f62107480940af821e008c38c80ab0dba11b4215802b08520a740578a2c82270fac20a8081083502be01180ab002e32d465084110df6364c05789b2821f008c36080eb900e2312073c0e70642008c36e86c702ae2314055842701d6187437d86171ffe327c651901301a60ad480a8109021e403c3aa8608821f10a4213856309ce043a084c66d02123f6418588f6821f0c8401186dd0d8e055c3858ac507c22a342e885cf09a24542084c66d0c763f64559830b0c962762076caa3155618ec54e40eb8642008c36e86c702ae1c2c1ff88c5015611ac2158429084e0914290851b0ab21e7c3bd88ff21c6178c07586db01da4014657902d2036408c26884d302122a7c50e85d10b9e0902084c5871e9602f46c340ed918a008c290851b01d61b6c21584270bc611ac2ac80ed203e402465c902709a2134c08485871e9e02f40af4109953e28742e685c7048103b646280230a42146c07586db0856109c2f1846b0ab2149c07685c90b8a172c64c90032002042450e88e714ce0f6c08986ec8213109c2c38f43017a11e478540ed88d615645648ac5153e29bc33480ec81d710ac21385e308d6156454a8a6315022a242a390012036172480f40e780462314236802b002e118c213810f01d6042400f813b01ce0ad411f80810836401c8158d391f0a198c4c090308213043c01188c502121b0c4034109803e0a8401188c508da118c21380e70102020c14483130836198c230804d026e05cc04a8108826f008c462846b0a3615645408a8d152a298c2a383a281cf007c01188c501ce0fac542851b2021043e01186dd118a02ac01580170c3a188c37d86f30c2e08f465090131efa055c15a87830cfe034c5598983202a0bfc3258fd906162762075c3ff00462314055842b0852109c075806b08c2148429386f5003e1e7c02690e302e60f4c40382a1012a043c815810907d5043e0118427118a01ac230846b0a4215644a84109841e37a2026c029002e04242358559009903ae26680b3803e008c46280b30d26201c07590111ff60faa075c01f0166034c46280230d26201c00b8029084e14842938109026e039c0408d391a6e34ec6978ced0d661b942e480eb13fd039e0158017047a0fac815867f1f05034e055846d08c62b82059c0230dba231405580750dea201c0ab8c51196202041f5407580461b74462846d08d600941959011194202041f586c302ad007e01186dd118a02ac236846b0856005c012801f0052109c205864d0b46178c1aa875302ae1bd4361832b202210247be80c50f06404c33b8fd8809b02cc0c38ea48047008c46280ab085610a4069804d0bda039c310840b158a26d4559863d196a32dc516807481cf01340698023118a00ac00b80e70c2608cc5628985136a043c31f8ac90f3a152411b410f918a184c56289b505f6110c055846d0056109c65b90071fc2043c71b90310172392402a91cd10b61f6404f917905921f72087c661043a3e12073c04d01a602ac01580170c4e08ec07382b50f363e14055846d085600ac213906505363ee408788671fc1043e15189b90ad625a2073c0e70782043a073c0d3002e00ac11d817b0b79013606980ab0856109c0c4833f0bf601340738cb30aca0ad42f1864d0ea61aa20c4c0d3004611ac2158427131e2b144da8a9f01ce220c8578ac90ab229bc31f80ed8a8e4072073c02301a626d45628893009a03b42b340d3918a11ac21580d30102117405d807f08b6030c0738189110642bc2848559038640420c4c0d3118a02ec22e80810bf6240402640e781a6231422d845d0156)) (q (ReplayFast.packedGroup 6 0xdee36f837a861b0e14423421f890a087a110c63304410ba618682e8883b14ec20e442789762092032d1cf00c9108e1ac8aa0883b0374271441986a20d84140441589420bba208c24300a22f9a177c12509dd08362ac810104190bb6176841112ce0bbc4b5441185f20bcc4ca42ed934225d417689c888172c2c4588bd6881310247228f49036a3bfa204c1111c4606dc70d440389ca48521dacc33076a30d21f5cc0317c20be45dd43a98f0a0ea21f1c2e507a50f861728add04710f6e1fa82dc878330dc61a877118050efe009860a876b1dac61b43a98f161e4460843a387462ddc5af82f316e10e8e1d182f705ea2d621d1cb5705fe2daa1ccce5d073230e43c68c0687331e1c3c2877f18090e563b6878518110e0e1fe805086f71b2c87b4379943e42c4619877718050dd60248dfe86e704bc3ac43718256012452c436f975a2ef43b88bbe86db1ff43fd87ed20ee296a1a4c1b521750c9e01e8328827b011419e81a1027a479a190c32706420d5c1a489ee86d3032c8ce40e5806a0392088c1b902210d0e02a834281cb098488b80ff0fa603940374343908643c219fc0351b650cae203859118050a1e14391168653022c06b802c84870d644ee82428647117c37d87ac831f0b040c74315a15e0052189c33d034247a203ac0750bd50c2e0d981b504223c0a0c2c18503023b0a15ecccd182635fa0a2ce0d028a150c34142bba3a21ee476242b98eb62b5215ac01324090aa642780e9036613345418816853f14e40f1429d9aee1ea46c641218242075214dc2c716c90a263dc8896850f1f5c1658a3c84d300cc52b425b8c5e135212cd1612061095e84c81b51245095688187c084a734442d78d38801b00ec006411380aa044a128c48b0a7a18c40af4235846a33e2104c2090d15092e1b1835d039a1602124c12b1af5091e6c582111ae909163ab870d109d0906245853313e2021c0d2863103563a5c8d3423b8a6612340af423780aa26fa11ac5951a3908ce24591f313e108c6166917e845f00d484f422993863c02110c2db0535005e00b8bee843b005c7304161802e0582107c0170a3d081600b8e1e8243005c0904201802e0952092c0170249045600b811483ff005c21c406d802e01b207ac01701e9078e00b8a9683c3005c8c541db802e257a0e1c0170e29069600b91ac8313005c1284187802e08a20bdc0172115057e00b847481e7005c079402d802e00b20abc2b10f4d04ee22f8d4a826f14fc45b8e2482272b44878410f9432156a084c471092a1cdc41b855a81db0fe453682e681d7295479f40e98a664352073c2a71e99034e166826105462042059c1431df502be4fc81e503c2077457740ad8356468429c80ab81ae0104378816b184e075408b8e20814f466c1da882c810719b460b4081856e08e203ac01704a609640164051802e3bd460c8762809b0744384402b802e023423f847510f227c460d402988f63f82012c2bf05760ae40358c4707c6252415f806b05720aec62383e304ca11ec7bc4023889a483200fc089011a0b8a00bc0170d56008c462801f100e0144014804d015e04dc3268257004a2adc5618ab30c9240b41f5867706263c3a012c05100520134057813704ae193400f80170b5a32c48168025082a19b40744029802e1aac4628023100e11ac214802b0a42131c2608075020200a203ac0170d562314011801f100e0ad402886dd08da11ac35a86b913fa0c840ab83b10e49014600b86ab118a008c40380ab08d610a43cb8793005636a426384c1020200a435a86b913f900ae00b802b157e1aec53d402b802e1adc0154029802e2afc35e8a0a803f005c35580230dba231405580290a36007c3bd8cb502ad007e00f90248053007c81280170d5600a401186dd015601d43bd8ca102ad00ae35a8a6a803f008c46280ab08da118c040801f0f26014412b401f8102005c35580230dba00ac65a801f11fe055a040d0310856109c0158081009a04dc2f180a701060fac80840a78102008c055804d0f2610ac21381370bc6105401588c508b6106c1f5902a810300ac00b8023118a02ac2158427200e007c29086fb2056178c2e48ac90d6e29ba00fc427200e158c00b842909ce404c267801f152900ae01180170d5603aa012c01700461b7446286b50d762b4c53985210159007e35a8a84802f007c2788083009a008c46280ab004a1874379802900ea005c01580a7204a02cc02680ed09e210a427e84f30d661b643728080814f008c4628025003e013430e846b084e029c267900701da13f42c185890d6640041008f42814f02ac01180250de61b7400f88c50c3a13c40148075002e055c38586170bda01343b48a8d152a2a045428a890b0618ec2cd872b0b622104456401789e2020c00b84270642326c3748cab190a133c053407589e200a401186dd015611ac86a877b02ae01d465d402980461b740558429084e139c3018606804b007c278808300462314055846d08d610ac2148025084e0cac061802909ce181c27587570f2e0d3c2f181e30e0e3d2c36183ea8053007c2788023048a039c00b8429005213dc36284c7098206b408140838046231421388e28057013401186dd118a02ac0158017084e1874379823d02ae1dec0418f851ef63e0426780b3951a2a5431d8a84810702ac01186dd0de6055c3bd88c50c3a) (ReplayFast.packedGroup 6 0x17c66e68db51bd2377c33682b1059e01548ee923307fe101c3a38ded0bdf1d043cf43279ac20c9c6fc8dd11b7237ec238c2630ce20ac423880011af917062e08dde864f17043238ddf08fa48b402e84512462170c2f78de7064e3734338915f1b1917be6f38dcd1b6a23e46f4847184c60b3c33882b108e117066e68b2d1bcd13de8c18dba848f381c27b8e0881d7012484e8131006a098487d407980f21f4a017c02f1e8e02f46f1802f805e091c1ef80ea882b34147a68df71e4503ae6d185ef1c463d1420a80bb0c8e0e0407581ab015a178c76881cf0bea0b3c2e08d071ea638d40888f25171a2aa417145c18b823d22075c5e301d5124677b8ddb0d9642f40e244159e8a124422185f1082a02b476885f51e9217047a145f59e720d0c79f44159e6e3d0c29984151e9903ae2fa80eb06d2341c2e08d0881d73ce40758d028be3110c05d85f08beb39bc73985c11cf117c679b8e7106d234122f7c0bf1b45178e7a184471a09091e05e82470886030c8ff85d19bc20af666b84471bbd0a2616782d31b81097e66984471b6d091e05e8d61005e097c0618289057a031c0718de5048e0f7c6ef85c11bc1091e6e8824707be373a123cc130686216c12387d922cd07160e28578857b031c6e685d1057a377a2e8c5d3005d0af623f8533082a37a2144ccdb018e33542e8847f0512399466c42898a661054670425f81860a246b28d5d1996097c6b38a5507be358a12fc47f04be39946b1425f88fe14cc323804f112e1ee442891c5099a15e42bb81f91bb6097c6924289818e335c1448de107be178c84e83690fa635e441a82bc8bc7373c6ba8a551ba90a26063847f051237442f18e651bdd178e29984151bf50a2606382890ba7113c1c0428988fe14cc14483691af210546c142898092373c6ba81c10511174666e85c107be33622e0c8432121105633682cf00aa42441f3d2330fa61d1c41a92030aed0c1e6ef8a551bc909fe2ae8a27184900be0178f47005e02f46f1402f805e368c13f80bb1e9634142258f4484ff368c6e483071c4e342c1f380e304fd0f9e7138d0b00923d6c73d80bf112e38c47a043079b92368c18391a1017e388c1508f370bc23412183c0bf1c463cdc682859d1ce109fe05f8f411c6a17047c1420790f209fa017c0bd0ba2379c01780c303af174c6f0402f818e178c5f18d61059e19c406181a318c6319c66b85e1213a099c71a87d70fa637f46da881f128200bc050830700ee0ffc094820711ae0a840d182a5082a0f9c0158e2d03ad178e6e68d6124d6377a2e8c0c7018637846f385d10ba7112c66b45d18ba235a46eb8d811bf2337c1b4c04906d242722e8cd611aee37342ce8cd688e335f4181800908e2206a242c4850a66057a0e2cd250aed06ee23f853324c215dc0e287510375105e2038286863306cc0da82111db50b5620b82d50631173e3a58e970ab1051604581448b9714e42e54471900a11c22e6cb7900fe2bb22e5c19d0ab9063e0d6818e897312e438845c784ba0c1a2d8c2630b6117165cd91fb186d16669348d10862b00cc743807684730b142cc81a9067a085418a82388b831e9473d45bd8b8211bc39945bb8a7e057a2d8c20b054627ea2cec2670b3916b63ab88a901de11bc21a90d48b47168c098812f1cfd168e75d812b1ebd16760198dfc8b071d2421c44878bb6121c85391eb09d115ae8ad809e8acf0b4c891820b148515961508a65054906ee0d38ef680cb06ec032455f836a03e22abc087034a0944317883723510aae8d1800c85230aac148454d8cae11020ddc19d0a72216424284dd0376470c4f8917518350196043848509ba14cc12588bd247601940af8cf307fa1fdc0e6835f0bc9152e0da913522ad152601a80331d05151e75588b9206514ee36590bc84ff449413f8a928a470d7c36a411da4aa21dc16a811d03a9138e088905e89a7138c269812f1cdd05ae19784e90a8205aa28fc4771aad0596390816488eb1c4c09884748a3b11ec6d345118b7618e2284c41f11b50596391815e8077098c2d7803b02c9126e3ec887a820b442c24d81048323069c29c83a103220ddc31a8c1a89f70b2c1678fcc89ef111453e44f388de1cb46744497892e1d9a273ce4f1f49138e09884d39e7634ac0958e9a89a304ac0988ea2899f103464e44af833e14e425744c985620acc6da414581ae1fa40a2412182420842257c211184e0c7c2ab41218a72022c0228199184e048222fc6fb08be09dc2da862c810b09dc04244a986ae0d5403481da85df14c4177852e893f05d48ed44978f460fc43cd42ef89320bba24ac49f094205ba236c67708d911d60978e7c88e3098c2d78ab884ab099c12a924c88d70cbc235810a82af0b2c0ab446d8b5e3afa1b4c7e7112d0a4684a820b001a0da4148446b9112040a231c48f03c5100e013840288a716bc7c0420f897e12dc107438584ce152a0bfc38517be301a0bec17d02fe36120bece591c0605f46cc42e197920fb4170443f992e1d7c38e815e88730b3c0249232886730dc39c8c028857480443988a6881728d42054379943e0de4215878f0efa312a215d21d06f106460c888b288531b041f0417f9d8605fc734441581aa0c4a0fec465156905164e88144814f067c053402b8a6600aa0b4c1fd02d1019622980648807004c20a4395890a100a1c2c7870729))) (q (q (ReplayFast.packedGroup 6 0x401c7558431065e068c26684fd0a060b8c2ae8577003e2ff21f3c09905460ddc06190c7064f00c419391d486ef02641b282a281570654055431193ae155a0c9c06b09a506460c9819085c30c4417041fd88de07f2010c02108050d960638028867740ac5969006865f068c14941d789e2075a193c267089637f2034c11500d10c66513875f0e3a1562187c4771bb10b5623c82b788f64072155c12f14110a8e2788005052f11dc6f442939dee12dc01542738186431a138c0310eb1098e0d982110221097e7bd8a551f0108de23d8f4c846b11ec7b2420d88f63aaa03cc02f000a01e40ec81df017608340ce853904c602fc7be8595046a08dc84e82070fa204ac1384237817e3df42ca82351a3e08dc1ef8d3e846b067474d8d2b1f4e01241698234841b02ec106804123420a847be826d1c9e097c6fb8f0d0abe3f1212fccfb036a097a136c0bf1fb10836043820d035e02fc1368cef1d3637dc75c4271a12a30a4747426d84e209b4167864718aa315c67d81b5019e05d48c091db0fa2351484a853308fe3bdc614815f0aba347c31a8c1b0e8212640e242719a563bcc0678175072e38742528ef71fd509b60958206841b3b747428d13019e0e5c0ba8e1d094a16ac7c641df805e00140ec80bb041a067429c81df04c7468405686f1048f0ee46ed41df817e091c0ef80490262081c74c85950c8e06747d28be9046b03e404f81b305561f420efc0bf03b2054c123864703be165417182cf033a05746768235025a0a8c07c8b0515d206cc0ee816d07562c5a0efc19d0c8e33ac09685951a360b4c1718ae903be03e60ce80f90ace0a841c992670026466a123cd111eea3a0c1b48443088e47fc7bd41df83be2c6a106c0bb041a01048d080bf0542091c1318131040e09b40da80f909cd09b605f8ef084c702ec1068041048e46841508e4f04be06d467c425f81f23472123d1a1054202fc6888f75059e427418c87d7103e21c47c2866d06360e748c88f890e8e0ffc2f7420d817e08341238131040e3a640ec8ef10cca0802123c1d902a634a467682cf035e191c0968cf9043f07640da817515ca03b4574420d9a223b6c74181750401081e01a804904c243f2100c13122b20e5c282854a838f45f43e84079a4d201e20c7ce991a5205c47784079817e01e472380bb04fa38ac719867104c6056c8fc8bc281d704c40968ce280f302fc05d80791f0603ac6a38fed1bee411a075cfdf01d634da03cc0791efa3f64238901280f3063c0e3847100f234e20e3c18f02b609f46948fe104ca19a42d78bc2831f3dd468880798262311c84e844b00f105c62259158824b06e46649133038d040692081be800b378c017800504bd016e02d8dde803f1e4c0e240059ac2007c0ec8005019103c63a381b324c100166f0800508fa3994078800508fa007c0ec8647020204c40eb8161024a17dc0018de51b1a16248a9842b02ce05cc6f68393058214220b0c049061e41dc0b18de4824b022c29c8121052e11a2078c0050ba6007c0028c6308fa191c08081d7024a03c409880491b860b4c04f87d3128201dc12e818e824b007c002810103ae0124299847d0c8e0c3c83b905f013e06cc0b882c905a629c42bc84e509c2370c040c53313e20adc25881610e3e0fdc39e88bb2296083437780808203007c66b40f1808a14cc4f88213040e21e4138826d1fe203c410f8364800b076400f80c91bc2007c0028ddf019b174402dd1831bc90016123801f0ba22cf40ec864701b2016c6ef847f0a6607043dc8cd71dca37a46e1800505a645e41f387d10cd642546f6828d05260a841c9841f067a033206ccb3d061e07046ef405b84260adc046847f0a6627c41398045224a2a4c09284a90b6e040419d82d502c2021425b80d9083a235c100805a861f1ee466b91191aed091e00f81d91bc203241978377003e17c41c083270c8e370c16982470b122fd418787db17690dde197801f0be20e041bb846709250dde0ec8fab0592091c0dc858917320ddc0e74247848e37c2197c01f08c10c9e1938df2810b04540ac405b8776181200fcd61003e128491685d9007e02140df847d08ba03140ec864703fe0b3c1c0832f18f2217c350853505c618e40af808b20c6016a250cde1003e11740ff82cf1bd219b41c08de519921f5c3ea887110de294c6ef856d1bda061e4788d8c824b11fc299808d0426061c0af837d024a1d448a58ef7079a0f3c54943e780aa0f9c83c41ff818a373200fcd61003e3782079c2cf2122456c329405b927a06e427b401f818a00fc0ec86470b8211f40df922d00ba1144371802d03a6007c07982cf13a61414287850d139e233442289e0805b42d401681ff0942016a079c64703a6007c16789cc80b714cc85a869d040a17942d0834d06b2093c60d805b01e622d22e0c0c50b810c9e8c18e068147294c8ad80a2840f0adc103425f805e0c9c12f45f794ae1d6427bc1b51b29097e6b0825f08fa39942fc425f9bc217dc12f85d119ae04c401a8a571bc9097e12f84f71b6d17de2fb85d30bf3378466b85f903af075c6f345f99b6a00d4098815b03b21d640d981b51bd230c46f38d8d0cd208440a98b3e8bef0e042218de10beb2cf423f85331b6a17d48e88dde8beb1ee44db8cd68be317c466c844b1be517c6223844519bd0c9e01780c51ac20c9c2f8845d23fd) (ReplayFast.packedGroup 6 0x29c1dc8593163e2c2c59c90bf04463de21c7c1a5033a13c40a9848b0a663bdc6ed91c30e821b2c38090bd0a0215dc2a68460867709c402d833b154a34a47ee8cf11fad0cee00f82b900b609c49348d291fba3f7c7ba8131006a0cea1b4c58903722bea19dc44b14ad05ae240844f090e429c54d8495113605aa138c0bb003f016c00f8dcc80b702fc02d801f04d300146f54161835a05820ccc4810a7206641088469184e07541d2836304e103362c9839880b702fc062801f00b60af455281d680b7033415c801f0132016c6318cd7026209a46f285890372454c0b18a5702e61f540018035100236d40fa83ff095e36340b383930582236a134ccd70262319c27880990a662a946f381df1b1a06d41349209072a07340ac884f071e107c6f6432f8b2637b2134c53318ce06b41968ddb097e12dc3a08d711bda164c47241df8902022c0ef405b803e016c00f82b90902033427883810466318c66b8ddf08c217d409882a904120ccc6f682710b2636342a5817302c3376c06cce0d11d9033600f8de923ae007c27881530572033466b8d7722b23632066c0cd01b209a4197816119ad0cbe0cf89d10902022c29c815f0c5e13c477b8ddb0466306c66b86ef0e821cc409883b91bda164c85f4269889e335c1c0816081b3336406c8d79026209a46f840cd89e210b406c80cc85730ae47ed82b911d105562788154861f44d440b42b9817e0ae400f8de88573007c23b8c44851b2b64687846f10b6126c2be42098c620ae200fc47b003e3f820efc25104e1007e062847b003e06d40ef8d39200e04c401884470eb1077e00f81b502ba11ec0ef8d39205604c426641df889e0e041048d38803f11ec278801f051a077c69c8461026200c452b838120490a3600f82d508f60014278847d196a32dc8188f031a7240ac0458539026200c42258fa914ae18c4812827102a61d640cf882d03661c5c1d780ae84e314e40458e970cf9007e16a847b003e34e4803803118ba1a3c2238cf52049007e23d82d5011e02642278f031a720e0400f84b083bf12846aa84451a8106fe22e91d282ab04b40c98cea824b1314288411d89e2168c0968cf6803f11f41c08c68800b001404c84f1003e0fdc0174091846e368a00fc091000a047400f812181763412048c005003e11e46d140818176054a005c12d166100162788099000a023c005854503bd002e00f811d0016001405d84311a65017605d8cec805334cc0038d34800b002c08e84f1013200a402e8545000a431c1068181024a11ec812838108ba114419d405d89e2026419782b70009001e2538183025a2964000c001025a001a01cc8b505ce0d6c1a5815480170474005926d00161e9423b800b011e0474138802d817634ca005c30f023a020400f864709e202641978005007201141b4901d1a7232dc185800b20560cec338922d08a201740df8381005a418c4ac400b861646043e890950fda0b3c04c827708ba0e048128667054a3ee4146812100161ed47814039813200141b4901d1f0a0c2c01c82af230244f43e88fb90f8e208c92b809086d3026423d8004865f11dc915430f8052047404082d3817634a2100c47f0b7500a604084f10132080401480048403020423c830e823b007c100811d013213c401782a388ee3d32100c20105a60da415183e7065e1e949348ea4865f0cbc1f3c40305a70a8c08e808109e202641698fdb03bf49a40ef42d385a60a8a100c2a307ce10743d29269008620ac752817304023bf220ec3e7065f04c4151806b003e13c42a2858f065e1e940a984c310562cbc72f43e787ce100e0988207023a3e14138892a87cf02042238e571fad0b4e0408fe105a604c42c7832f10563bc2169c11d010209c46de42a380d6020400f829981320322138c4f1013215140ef411d80d6020400f8099011e0322040c0c50102431c1514081883a0a8c201801f0262020484982d308f61f4450490950886111c2258479023a023c04c838109620484104d0251e0605dc8a9412182420824234411da0020f7c80d40818546020423d8fb881030a8c13883e7083a0a8c2018131023a112c50482c91f5611bc2338031223a1ee442880fb05321d640d984a904e2084c047801f0c8e13c4108847b09ce401c930857909ca1384040411d84e20a8c08e83e788f6134a08ec4a904e20264658801f023909c6201813105460f9c23d8f0302ee06d48a98271178a40921f3c41d09520a8c10980310806023c00f83e709ce0e04221844f223a33d480344e781320484258d0251886454a20ec2a3083a12c423d8fb91b3a3e12269c40302620a8c781902b036a13362258270896312c4254841d0546100c1f38cb51e0605dc10091531d5640940d68292896312a400f809913a20472254c2d5054504760cf8877023a037c015411d823a1d3a250c447089640e2218c58f09e2130c0a98ced025a2cba215c18122ed107e2c986e71739107615180c5218d100e15183f7803e08da1f3c47b054702fc1514069811601a4194432f82f2152a151c09905450c9e1ef8de6803f02f4061801f065e37a469c9025018e3f84193909d0fa620d4609837787be401a197c47703b20264278847b005d007e05e8099054611e41f3809905460ddc16782eb08fe030c32390c7009242743e9883508f6407465a83810a66110c22783691412)) (q (ReplayFast.packedGroup 6 0x1240988f03036a3ee4165809b0fa6250408f8f8480ff49b401e4069807a00a40d48041012e0afc05d87a5003e01a403f8aa5014e02ac06890031f6a35b47c040d1836a04c4024858902c643843e98f7b1282047a055cedb1dfe08bc77c40a79a66021612a8d1c80ff026403481cf007a00a40d48041012e0afc27880bb0f4a007c175827d02b601fc0988c47010a06d4579920908260b7c5be82cb1f6e11b47b44085988e04c47808049089601dc07f8ee680ff02ec67c81b500fe34dc33b81e70b1207ac53f8d2280ff056c5a782531a6d01a601e80290352010404b82bf01761e94043808f01c6007c17584f10132057406b819902d202ac2a081050252482420986eb063e03441d88e9f111e130410c86ab0d9e0ca403480850c52011c1b38c3b00fe06343fa882706622dfc0ee8ba680ff44e45ae8453209d01662d78b82807b00f423c8297007b055401e901d0052007c04c81ad0332016c6f49007196a3c0c84c81770faa49cc4378fb90ada0a4c812403d92a21204014801f05d613c404c81ad0332016c02c81bf00fe14cc1968ddb021e092c25b873b04461d7401e8579066a1d441ab8acd0f5e3a5a01ec73b03c606b401e82eb19e6218c0e6835706be035409f8e9705be040c19e83cb04f60bb203fc589003e02640e780a708f606d40df8de723a619dc03f8b5103d22bf202cc4f1003e0bac014805b013206640d6848103a614cc1968ddb021e092c25b873b04461d740ed857900b20cd43a88acd015d076e24081e3033206b401e81cd03be035409f88a1067a040a02cc4b70a6600f42bc894d00b2076c74b41df8e7606b401e81cd06ae035409f8e9702060f2c4d641d389022854014801f013206640e781df03a606d40bb8de703cf19dc5cd41d3805202640cc801f039e074c5cd86771e01077e04c8029033206b4240801f03ce0acc15381df0a660cb46ed824b03c6246c39d8c5f1d2d079e00f82eb005202640cc81ad0902079c0ef853303c60a6a0f3c4f1003e00a402d81ad090238340f385331bb6088c5b2891b078a01b45ba8b6f05ee2dea0f3c029013206640d681df8132073c5a681b503a706e40534199890214e44e8819913e2077a0b4c19501ae0ef41d5810302d214620c4c26101fe30fa087c533021d05c657d8b9503ce2d320b5c533091611cc31885ce82030a9c924402980523aac49780291d5605ac0808481003e13c429981e31d1a02ec0a98ced0262097c0498aa502e105ae0808029003e3a9c05d8ced009204c40b191530fa605cc4a080431d06047e1308c3e820300a48f28eaa8077120414f4029823e163c09683c9094e060c0808029007613c42618f030176054c0c4411f805200ec80e4101805200ec92f4029805200ec096801f09e2130c08080bb02a6047c2c78183094e2bb404a8b3116120bf431f81f6823f04b46998033023e4004223868f22b21ee477e907703c243b47d9411f9a66047c2c98aa52042406c8e9867704ce2cc42d68b030a0e106c5a0411f96762a9433b901a805300ec014901d000e4092014c03b003e047c2788153025a02642618951005205ac0e7840915f2129c80c8efd02ea454a0b5c12d02d640640c184a70313066c576416b80660124096800702c61f4c4a0806f105609847bf411f817604064a8803b803e0404240803b03a6047c29981e31a723ee41c08443026a49a47c2411f825a13c404c8d39204a00cc52a915314ae401c0b9817508963c0c0b5902a8077120408084f102a6074c01d853303c604b400f825f023e2a948e9844302e23b9c8ac8d1c82e3026404381a503120bac15382cb055205c20c4c53309021964735926082e314cc2408ef7050e28642bc857719e61d74036842516362ba40f58b16823f04b408081d309e2054c01d825f090214cc0f1801f01263b9c7db81711a39024e240853313e2021c0d2815305d6026415382cb04e2047c14382a90cb20e04930809308c233cc09183f9086e0622154c09516090a1e77b853b1bb509c629980e90aee2a1c0368b1c84bf021c0d2862f090214cc4f881e309e2054c00f819d13ae0e3c93491a90b96306c55291d314321b2c39884430b7e0ee485f85931f7a34f409a8f888077007c09680990076073c20481af15ca05d467c8eff009200cc0b1820ba4d21f4c76d894124a100ee24084f10132067429c81e3007605ac1058fb51a3a29547d7420b854e0b2c12a820b200635b412f420b809206e4859820b04bf49a412f42559a5e35b42cc403b890214e40f1812d00763ed47db85890cee2cea01dc2a7059600ec69b9023009206e493490b304163e0a01dc2a70cee00ec12a859883a70554080c0bb0902074c00f81010a66078c6f48c431f72377493990068203074c0969025188616240dc8735061e1fec80388330201088e2998e6d24c1074e8eb80bb037e007c0e98ddd0aea120429981e305d60a9402a82a9150e11ec6e184171bd9074e02d857523062da201dc2a70075063e153828682ab007c1758298814f365423d8f1680b711448e9401f800a016c7f182b9003e016c138833b0446063c0538d291d323bc48eb9158814f13c4111815302aa2a94053418f8572016c00f82710676088c0e9838f031e3f7a111cc910481029e245853313e2074c0d2862f192213c40ce92691dee376c60d86cb1432127439885bf1fca) (ReplayFast.packedGroup 6 0x1d641ba81bd0596363401d8dc2823f12dc1bd8dda823b121c08dc6972151041622782250bb618a4841862481ff030c00040e7818e0002039c04904ce0b2c33b80e70606206440e907712822b0403940fd89021d5c14640f7846a36aa072c4810bb6113c21d865f23d615ca06dc2a31e8d00161818819103a41dc4a08ac123dd00060008f4d000a25f2053cd0d025e3a02049c2ad1e5d001600280011e9e029c27880db012603460d58041048202ec190409381b6029c278809901a201ac04980e5035e2a9405f8087034a18bc299848b050e376c77b810f0af215dc3658cf30eba195c93485bf10ea073491f862681cb13c405380db01a200048e984430a66122c0ce9269050e15242bc81b306e639c2049c0011ce213c4053808701b6034405f800100d63cdc1c7848b0a66078c0978f4d01263cc206dc0d100d6036c053800101323d247a580e5015a2a947688f430bc60d0a072c0d10002036c7a58f491ce229545528f4281b7029c000809901a2112c06d80e50356468405682a10092026479b826708123d3433b90cb14d200d41658f2315523cc2072c0db01a2112c00080e501db02642048e7103163cda072c03b1ce23cdc798803304ce049a06dc0bf014d03460538001024102ae045853902bd029e00082370002368a04ac65f086a484a040c0af15ca047c5a5403997ce090c8d7402997ce1d8c0fe835913b9007e1ab835303aa1eda005c0bf1fb5001e00289191bd50006014801f000a0344000800701561e940d480410176025c15f80810016163c01c817915de04c428f4039800a33fc0988038801700146a8813100150206014801f05d602640558001008206a404b82bf05c602ec3d2800701a2001427881292412104c1a386eb001600e40da817916922d1c17a8b50807333fc770807f1dd9002e6a88f9700fe3f32003c00101a213c406b81970156010404b800702060ec408286f0800f00040558041032e025c2ca85430116034401484f1000e262c10083b10c72223c74f4007803e0bac0558001032e1e9405d84f108261bac90480990082025c0b480290b2a0b8c0688005030a0c7c1d1800705963dc46938fcf04c206e45c04007972207745f9400181a200a40028001000e002c7618e690b1e06d40bc836d03e202ec08e400b800a007c01480d10002001c096808100160bac2788099098605b401c80951612029c58c80ed15f206d478240a781ee007a040c0d10002001c27880808017060c0ba8f12800f00a400280fd005200140be81b1003e0264096800b000e00e627884c302da2bb2003c4f105d605f40d880c907d200e417584f10986001c0b688dd0b9a2b3408d84430af61e5c27c400b813200a4002817d0362073c0538185169900060688029003e0014278808b0002002c2ca819b1056080409280bb023a054c06d8e951d1601fc67b40db800a05b4175809905c62bb458c818309f5002e014800501fe036c0688029003e001404c80e502aa04b427884c302da2bb41e18b0901ee2c641748aff05f6002a07bc2f11661039601480d101b6000400f812d0a7e022c175800509e20264261816d1646101c0728b1905c60a141d08b2101ee2ccc1fd893f15fe0be458482950409039617b8b3081b70344014800501fa001400f802901a20004278815301320bac01c80db098601f4072858f203d0396002816d03122fdc1798bb681b70c9446e80db026d001e27884c302da2db45b982f300fa2d6a000c0d10052007c00284f1000216540cd882b017604740a980071d8611dc764400785d60264171800501ca060c0038ae905963f3a072cd511f9a3e5c02480e4800300a40688005027e0554096800502da06340009138831b001482c847b1c1506265d58bf105ea30020c2c5890b1e41420b6c4a7203d05560c281831c0504fe00280fd9d8611e46c240d18052007c1758099015649a40d780bb01a201048d08e4f05c603f46ed8741078a0554203859317d22fca07ec0990156034407e8029003e010472781af017649a400281cf014e04fa0aac00502aa04c46ad413f85d60264171800517162d245c8858903d23e746a9807f1f9d03f68d081af08d2091c05640d1815606bc01484f101a201a623f853300d1034606884f1015606bc05d8153000a00a408e9269003e0bac04c81cf014e2b9409f8af702da14a457980fd15fa19e417a8ec9043e3c6a0b6c0050e8215841b484a51d8e3c641cb8d52827f07ac57d40fd9d9a05d478f40d189e200a406888f1015606bc00f82eb013204fc5668e2902da41841d5801301f904fe00f8005005202ac05d811d0b2a23c42788153027d05567d18d5b00fe3f5209fc2eb01320b8c0028b8b162e101c81a411f825207b40b840ff9b0a11ec76440d191e2067c29c847f092102ae0148005206211ec0148268814f06d40dc8f1880d3376c3a08287038900f62258f66805300f401481a90082025c15f87a5003e01a423b80a702623ee403f8f84814f00f4034847724d901fe024818880d300f401481a9008213c405d832100d2090480e8029007a13c402081a901760c840348241012e0afc3d2801f05d6026403f8d331dfa3db47bf8fb3036a195404d407f8352010404b82bf0176026406b8199131638941c981b31a660a3c7d94069807a00a40d48041012e0afc3d2801f013201a480e819900fe)))) (q (q (q (ReplayFast.packedGroup 6 0x102400380410352025c05d87a50e5e036c06b8d391fc23ee47c2901d1e0609841658179168e28145a440db8976485c45c8561150e0f145cd8b5103d62e5a056c007013202b406d800701761e9439781051a723f847dc8f8523ae04d2082c007013202b43d2872f01af11dc06b40fd85962ca4837809a81af026480c8f6d1f663dfc32a918e812b01cc04c84811c7101ce03980bf1bd2001c05f8951011712ec1964073817e368c2408de500e636d490b8ab10926379c66b8443067d01ce00380bf1bd22544160833d090212ec90b83e5117206b44688015234e104450d4059808212d4245819501ae14fc0bd809713ca05bc4f88ce9076212f474f401199ba33440828cce800f0004003801120263aac04a80fd011601646f48001202601cc3dc80c7242e3f84795902a8117000480980591bd232dc65a902518b63c0c045925c80b312040008059202503f61f29006812b00442408eab0002404c00380bd00b33d3402c902507020f942219007119201cc3dc4059806628e4589401180224794003801100b2000475180bf1d3222ac75482670cee01240808e8d0c660254497401188f60042039c48b02420e04237811e802300040088073017a3782039c011017a01ca03fc449057501ce00380590022031c4a88dcd091614cc90b81e31bce31046e1867707090046003803300b201240358001024a01cc7a281531bc23f64268807f201a060c07e901104ce19dc03787b920ee44bc77d81e123a63ec4221801081fb00047ec8f4501fa405c39484070cf22c9c57883c7168503f600091d3154a110c07e8ffe80ff001c2688001091614cc0f18fb100fe03b69348f7c80e70494003805901da22ac1f2807312fa00cc024812b02c2059c0b48fd71df2400413381b5219a41d4037416982561124464915901fa1efc7788efd1e0e20040c187ea82cf406c114900482c339d429f848b027e1124488413f9a922322039c8ab091614cc4f881e30622055409f8f4b1e6e3d0c798844900e505567808ef11dce3be413386770892004209fc397094a16aa092c001024a04de05f8de0824b02fc076c059000e368c4a8848b0a660f942498ddf088604843dc88c880b303b48f280bd01da3a9c0aa8ea900023a8c003806b013239c40dc80bf1d32099c4978c7518ee05ac0e792691d523a0c13e815b00b103b600080ed02c203b409280bd16d1049623d80ed017a04944a840a19bce02846e64125826e03b40038155017a00cc0248dcd1bce319c63182670cee022c0808d8d1b86033c0de86331c3a059c86581730726112426a8a8b024a377a09bc0c701db001c0198001027e11ec0038155090200cc024816901da3f747a490230256099c33b806f0f72474c1f284432006004409b416b8902049a076c00702d205b4076803302d6474a076c00702aa1204019817d23a6110c58980ed1e9505f6019806b0132007c05581270b9618bc37086dd190632cc20c8cc70be62c4a0b6c06b053105a60b480bf1bc905a6240816882d7110c589897c82d300cc2498443017e2c4c6d141558002055490b8ea282ab00040aa921702c302f44824155800e00cc0009217027f3d1480791d7162504962ee815b066d044e09581b902c644cc3f2408b8902022c18e91ab0156070c0924007822634e449381131a7224e408980011a6233b40038d2f09023144629812719f2095c05e8d04824f02ac8d48631024b18bc41b412189022f148e84113800212040898ab12025047e2219106823b030c6e4411388f60004483845b23a5043e055819f04b5041606781750225016e082844f07020472003c00700b6431a07fc00123b1001e0038001166a34c2003c00107ca241a002cd31000300040038005000302f400040e78cee055a04ac087034900461538124800b0014008925d01fe004469c80e71fc232d400280010242120427880990a66124c0f18443054a3ee416581351f0a02540878aa50666401c0dd9273055605cc755811f1ded043e0248fe120562a1c6c84095812a213c0fc810e812b120429981e3092608cc42780e90eae16b40fc84e1012a2834143835502d50486002812101ce049c09ec47b204904de6fa8fb4824f0b54240849308f6110c7f0900723920d0c42d8f030fb200ec8768fb88243475c00282d5000a000406180c7154a004469c90251fc240ac133803106ea432c16581bd1f7200ec781401188f600160008011024e37a407380110242377c6e6848109e200146f180fd041237b433c858d0e5230d43a286c10d961a5c6198c2b0a1613d459d920b185d00166f480e7002204846ef809914ea37346338c630902000429981e31b8600140618cd7026a07046da87b90666225c0b08d76800b039c6e684811bd20044090853303c6370c16580011bce030c0028cd682430004090812781860af2090c9511bca377c8e4885b0fb204840df8cd7060e480414e905e8243000427880c30dad00166e682671bd219dc6e182a5000900466f4894301ce37346f484810002030c66b8aa503ae379c13386770242004429981e31b860a94092c2cb000904866e68de71bd202866da815b04fa11b2008c0e71b9a00040618cd7154a075c6f382671bca04846bb8c6718c6120427880a11b1a48043e98941007a04a40d1804511ae04f419e85d7062613a4008820f00360daa090c12f0066) (ReplayFast.packedGroup 6 0x3f2c0a7813b1ec5053e095872f1d81035e05d8146814302841f280d724da051a06bc147000e048c03a80d71fce40ec103909d0fa242546148fbf02763d54095872f1d61035e09180d71fc104ee05e814681af04ec06b8075006a1fcc815413b8142051c03a80d7040e010c05e8eab02563d32091c0bf028d040600180371bc503ee07d8cc880eb01d47c240dd81ba136a070c0070006407a03ac003203a49a40a3403f8df6433c22c803f04ee0c8c22f813b040601d41af88f101c103ee3eb88710ce60b3c5294067800e048a00cc44d0031010e0d5814e8007040405f88e902d611dc021847f21d205e40aa909d0fa620d400180fb2055000e0b5800307ca40e2001c16b000e151465a80031e06019c803400382aa05e4024815707ba000c5e28cc082ab49b4080404388ee010c812409d8cd248ba021c4771fc2040405d8157037205e40038099059e46043ea886f0516027402182e30b2a060c23b81548307055c1b88c151a010556171872f1d95010e0bc8157037246043ea886f0516027440087d1212a040405d8587030607cc0b9804308ee05520c1c17902ae06e4167856303b2040404c818310560b140e78b8505fa2e4a0c1c17902ae06e48c084770faa21bc14587d1212a05560bc8157020235647d0837118523b2c3978fd2813b055c2c38179037246043ea886f0ade0b3c0b5800701320274171815517f60ffc3a382ff0c920f943d08ba517f21bec141415582ae07642b18099037205e41678587000e02741718b911ca646043ea8801020202ec0f981f517e605cc0948e2900860d7c13c8ba517f60bec0aa854f078a2ffa04ec17902ae06e48c087d510020b3c08085870ac6076404c872f057e16540e78b8908ee06140f9809d0306399a0c2c2fd173505f61fc918505cd05ee05f8fe282f3001c48a416fa1d240b20b6c0071d59059e1be81670aed05ae23b80a082d31a8429e81670bfe15da0b3c53d0e36057a0b0c6a30c720d020aeceb70256351a0abc101017a0a8a0aacb6117a607a4582410188ee051a033c53f08fe113426e8c59020215dc0e58066829b37ac2e48de6828f00dc6f4413f8fd6383a09bc0371bda160c66b4135806e3732046c6730b0901ee04684590df620a4064862500fa09bc03d821705dd04966e18c291b69048e01b8dea824303ec6ef410d806e368a082c037018e368a07fc44914c1026e01b809a81fb043407d40e780aa15ac32940678d3e019c0824097889a428201bc00108f6404c16a803701fe025c073847b1d56048423f8f4d21d20f941c0830b23aa401c22180fc824322bc7554067889a09ac033847f0dc6137441f857707fa1d84424814d12c503fe23d812101fd02b600380ac8243048423c901d156212ec0d6888a823f3bc474c88571fb5041e87783170405025e07f809708f63c0c23d811f020d048601b8eaa823f215c92e4097820e0b5407f809702ba039c3238099097622e40d680c70632073c11b81b502ee2d4c23d92352065025e23c82b7011e026406481a701fe041c0a78096820f00dc10640ed800e34ea00cc26b003203b2082c44d2142137423e86e30d3a040442484ab0dfa484201bc03701fd04068b1843c81b7162c436403787ca00dc06d8236806f00dc0734073978a04fa01bc073018a431c16a891f22c200dc00081010886232458987b90382408c22c900e820300048ec891f22c2015403991d5070204f4913847b134e40ca039c2d5000e2464039891f00aa11ec21590251e06489c478903280e703fc23f80db011e01ca07ec5c914c103b6850826b1496121206dc47901b611e407680c71fb503b61b2854501b7036c073c47b01ad036e06d8273009211ec84782cf0fa21f5c3e38871056e039c5148e5911e240cc1c0867314a64092073c2eb055e036c139808f196e0a947c2819107023c0c62d902481b7036c000847b2056116480940db888609cc1b2847b0b3a035e0039030815b000480a409588261baa02cc9410fbe3072003c0590002404c48280590002001c05f80bb1fb234c40248095202219dc1338101015902561ef80d708f6025406bc05901430004809409b8002378204ac09b012a0164000893300b2001c0008fff1fb20284056c72f1f6102860008d6d01d9026e00080591bc10256000813700b30f9400392170136016404a88af012d026e02c82d50136022c003409b80b20b5402c8007013206b445c848103323b64249840903fa110c2e18a61123d025692e847b00b3025402c80bd1bd1025604a8059018602f404d92170141026e0038059017a051c3a68942812f06840a3810709763b6440488b905ca14d42968531024611342774095818e0162039c0991c7101660038073015a025405d88ab00b23d3479b8d051e9619dc133872f0f4a3cc40ab8f2280b302640568073012a02ec4558007230e016404b8fe11e0634e480e902b07ca0e040da817904ce401c22190c90006432a04bc073015a025404c80bb1156001c8c38059008206a439787a5012e0f9415080d7013634747738f691f6e3ebc13381b5006a1124865409b81ae0b2c06d80e702aa05e40da81c70135039e6888d6d1a5d036e80d8c3b01ce3dfa06bcd291fbe3e947ba84571fad02b60398095000e010404c81a90e5e1e9405d8097054202b420480d71a0a3cdc79880fd1e45035e04c80ad039e)) (q (ReplayFast.packedGroup 6 0x2f403d8011000211fc29980750032002c336801f08721d1c2bb84d71bee01240d7926900a632147c4802b080e063c7b4401f80020044299847f13e201d400380bd0176002c04c8c51035e135403288790109006600885330002461c0058007013211fc05d80bd1d5a32ec69d80650066402403f816e8023004400280bb1a6900460028007204e49a4005800500ea37dc7c0400b803e002c0028fdc8017004405f800b000214cc23f8011017a02ec00c91871d323cdc0398d288033007c00c402182ce057a00fc0bf0021006664880110002002c0038099017a01947eb4011806e373400280371bca000406288ab0032002c0088075000e00dc66b8de7029a027407880fe803300dc0008007001600646ef401180ce001c0bd400b800600dc0058de28003000c000809b0022035c04d8001000600440178075000e40fc00f8d43213a37dc3e88f8b0fda1e944158eb306923c2200fc0bb0135004604d80ad01320042002c007000200b480a8021000a02640168011800600dc9348078800b00b40088021000a007c03a80070006000481f8df70f4a3e2a016c007000600b480f801f000a01d46fb802d0022008400187a51efd00b60088021017a001400f82eb01c6158c03a80070006000404c81ab234212ec42b82630542138c0e785610fa21c9c443802d0cda0b3c6fb80830bc219142cd803f05c62e3c1a286bb0b66218201fc011004202f4002801f10ae138c3e88887097606ac2b0872700ea4684150802d0cda19142d480830b8637dc02084ad05d62aa419b80a1190e0422016c011004202f4002801f10ae138c3e8909523420a840208007005a3e1c5948e4f1f7500b693480218136001400f82eb00d6004403a80670cda040445c8104803f004400f802100ce00b40028003006e378c42b80c71b1a368c0b187d510de24d445c8dec805b04d4010c01f000a00440718007000602f405f800b04c6417c3ea886f1e6e047c7f1893511723f9200fc09b000209b2002c01f000a02fc169401f800a00dc66b803703fd001600f809b0176001400fc037003e335c00380371bd60404008814b08b614ac06182630ac601d416791810fae21c416885c3245a008447a401f803e004402180030059007e05e801f0222000c0168011007e0b3c03a866d234202ec1508d37232611c412e82391a2100fe00380bb1a75007e008800310ae00b2008c01f00aa23c400880bb002202f404f8ed1007e33e4008801f00ba012401981630256082a01fc09f007e3bc204fc03f013e34a402e8011013e02f405182cf020e3412051c0ed013f01740678011003e00fc70e8175024602f4332807ba4d2105202ac03f00f6015400f8011013e49a4050cf891e4603ec7ba407b807e004403d821b00aa004403a80bb014237dc20a80fb1a790286008801f00aa01747f28f3701b606e477880f90b2a3e9204fc01100f702ec02a805d000e3d3c7f18d3b022640d202ac0bd0021007e008801f0006028201fc0bf002100be0038003006e000404c802f207d007e00880bf003e000c7ed401f81c2004402e80750006000407d8cc9059e1f5c3e9810710e2250416885c3003e0124019812b162637dc037844304ba099c01f80551a963c244158f8a80ab3e0c4158f10807f3c544158f98803f007c008805d00ea000c6968cc9059e1f44083909519fa20ac2ca8d15187a348200fc0bb002301740088101021a03dc04f8067007e015403d80910132158c00f809b000e00dc07d8c6f033e048203dc055006e373c01b8da11fca162c3a480750cd606e408085390136158c0038099102e1f5c3ea80c910e221bc22d86510ae210bc0cf827e80ab00dc02a8da11b16036c7f24055822201d401b82cf0cda01ec0838da51b5e0154051407b806e3b4407d8d9a807f01d402e8011021a03dc04f80670202158c01b81250e8200fc09a82cf00f6363c0738d9680f700dc6d182571bbd00fe04c809b000e1bec064807b092e00fc276412591e20402090d255074213540be86a4813f001c01b8deb006e04340088dcd0186027c0908075006e03cc66f81370105048601b8dde813f01d433682cf006e2cf404d8459013e48cc3eb8747103e21c409082d10df62a3c2e183ff0b8e18aa07bc10d002203dc03380371b9a00dc144807501862cf404f87d710e20b441ce8747024204946ef8137800e00dc0a6412581361084547412180ea19b409b40f7800e00dc6f5810d0136004403a8037051204d433681211b4a1be402a91dd01e648cc1ff80f70e8e1d245478dae824301d4008810d026a040401b82890132463c07d87d10fae425443882d10192026c0038037024a377c6f6803f029904361f2809a820f033c24f4105800e00dc6f581371b99004608080c7000e158c04d8105020e019c01b80c507ca2cf4008810d006e44ac3e988351bce00dc09040118ac6026c082805d006e03141f28cd911e20042083c3e5018a116406386fb21d2041c09d8c2d0a5e12cc90d410786b60d7c083413b82a223541a68202820b001c01b8deb020a00dc6f681b90ac601d4003866b0e92162c2e2405d806e35dc02e80bf1d31017602e813b02da49a403a8df71d0504ee0018ea48247001c05e8f4e8017000c00540d7817e3fa2050c0bd1e8d01d60a380750006048c00380a11fee415406b8d4f040e42743e890951852) (ReplayFast.packedGroup 6 0x2056cff3000102a6054800080c3018400040a7891e0002052c0091fc1028e001815e81370b5c000409785b60002049c0090849022600482c6810f00241404081801209e202bc057000101fe004827c80f702940004079891a000203bc489000101d6241800080c7018c000406587da0fc403280c0803700241a683590849006600d80191b4d01ce34f863118d501b65ee80008043000400184830a660082033c1b703f5019631780d680bf04bc7a2404d809a000202ec0030a2d016e1a7914680ab0ee470c404987320ea402487890f02302a024c3a9181a1e3c624403f82fe0f0201bc38b071a14b201ad007206219bc819402b9e9a40948038c5d1bd1007e04d8f48803704c40978d6e801f000c000800f0a7e01b4358400f83c2000400789b0803304c4124400f8002072424680a900be3cf427586970ea236b429f8581081e0e7c384801b13320eec1d983b711320eb40b980b1008e00740078019016a034c00480b717ba110c00f82750f56046c0158f4d02a601045868193014e19e45f08beb0f122f52015c15300821344015401f82a60104380839104ba007c01a803708ea01dc3df8801007e11e481e80cd20ad00fe700813f1bb100de23d856922321eec4348037054e371c04b8dca806f374c7f28dd1178216442538550806b3d3437c8e170125007e0a980410816007c28e8153008200ac095819301c205747598677065500ae5858af503ca2c1a00fcf5d08ea41344ce903c8033000c0008dad034a26c4317819f01e500460008003091a14cc4f8874111da1384010400b800202d4020400981720002003c06b05d60b1c0ad827d188e1a1c5d0400581620002001c089000300040028010800300d40018005000200fc015805d017a02b405d801f009201040688199154a0064204800b0b124382001c0f90006021c015805c8007030c00381d9000219dc23d805d000601d405680490332090400c8409039e16245cd4005800e11dc05b80030056000442b84bb00ba06ac8d091870176158444581cf000a43a405f803700f1001602e80bf000a017400080bb0012012490b8857230e073c25d81ab0ac200dc8d04053810202bc0b881e903d62bda01bc041000202fc3d283b902b601fc13e8c4717522e0c5ae8c21177100d606180028003030c0008002801b05d401b4001800e000401a80a28003001c00080bb014500060008011001a0064029803f008211ec02e8009009202fc934806500b608bc005400180a600fc2a2921700920004051405388f60174004804900a6015405d804080ab003400c805500ea01ec240812700e605243f78941006604ac8e983e508861fe4005405388f601742f6805503b2004409680bb0082054c05f9269000a01fc0ad827d188e2c02006c02b01ce0174299847f00ea014c0af862f04a227c400688370b55003607c80bb0082015409580bf000a001c05b8153001a002c552803f0cee099c581926904f9003600880bb0082015401980f90a6611fc0f18067000e013c34787bb24d206bc032800d0522033c03940fd82621a22014c46508de00a207dc6a30d2a131a07cc0b7003d039e00380e7009103de34988e081e305941d340ed8112120c0af40b7816e03b423d80f081d711fc299802102d2058407540f38a6611fc4f88ef70932306a078c0b7000d03b605e805c81d713ac111835b0ec1039e00480a281c301ac053812b02623af2053c0a71ec1035e2f380ee8087010c3c4877d17a100de0db80368083010406b8d3881b70224074824523a61d0428b84351c75035e058893881a7120c29f81c9149d03262418089087d031e03a80b118c611ec65a40c5889a2842061c477000d02b60048006814711ec02e40a188f6373204fc3fb00a1027609983a707ea02a204dcf4b1ea23d0c1f98f4e811f2f3c5e5876b1799021e05f800480a7021c044805c80872ecc3b78bb0801311dc000c003000249a40324001800202fc05d80410bda086c05d827d000a09942f6821b02b616bc1588ba10b620afc0334001817e000400180bb000a010401f866d0562002401ac0bd003d002613080d300ce00d402180550256002201ac3090606101c16485bd00a5002601a807500f6206c40e8805128201bc004804f044e002c2d48865035e1352000c0bf01760104002866d011e000406980668003017433682b1002202f439780bb057e007c0a98001161d02662ad83c70ab1025e39485910cf20cac5bd83c718690216044823a810712dc25f8e5a80030004075407f800247e203dc00118e501e60008e3c80eb000463840738002386a033c0011c5d01960008e2a80bb00046b0405580023842029c0011c9901260008e4a80830004672403f8002391a01bcd19029100be00d800f020500b632384070e92162c219402b800211ec724401f8002388a00cc0011c8900460008e408017000471f400780023922002c0011c65000e72180018002001c0088005000622ac80c4007803200440018d330022001c001901f0016000c008901a8017002c03a80830b860b3c0088001000a000c07e9019012e400200cc0bb02020046008800b05d600040028075000e00dc04c8deb1bca11fc00c81d9019211546ef80f321d2379a00cc037002200146f2847f0002002c03a80071bd6047466b80830b86025c6ef90e90299004600580190176))) (q (q (ReplayFast.packedGroup 6 0x3e008800f11e200640b48cc30032002c017813123b100be00484070032084403d81b308d20e4c06180f123b2164c01781f5017e1ff4096909508f63ee49298f84805f001405b816700150066108807b036623c40618009000a02dc0058da31bc237a46338dc31bca37b40968589080e36d40a9822f0249003e05b800b010e01d400880ab0a7203c4063855d0ab61a4407d80f71836003c39888f100321f3c1dc83af005e2c2c58a8ae7160e1df40f58f50805f02dc0b2800a8033004405b800b010e00146d18de1026214e4078882d0ab61d0c26380df0e6201541d78156802b134402f4011816e002c0088087000a196c00a80191b4637846bb8d8d001a3794034828701d20cbc5774015800a004405b865b001603c40188a290f9225043ef8015046e001400880b70cb6002c0788a290f96200404384d1027a00bc3f88a171d4500be77d858915dd005600280b70cb6002c04280691dee0a1c0ae84a50cae0e0403b8443002a00bc02f8c1d1ce100be268868f183a3a8200acea301663d12008c005002a378400580b71b4604c409380891c1a0cf407880091bd2319c6e18d8d0022379c09b803d0cee04043e08deb103e144c1848ded07fe1d0440691d301460f54081806a802300146338045067a036401780111bbd00be6f080b70016368c216804f088e03ac0338de4802b03c405b800b002a28a423d9258802b47640058031016e1f244a0801519061a3c0824015800a049c044833d001600c43e48941002a011c8f480cb0f8a41cc05b8063005e097409b82b50b6a167c7a58f01010a05dc8a29022805f1f244a08015000a049c044833d001600c4023802f00c61a7c03a809d23d203543e6881f01e2476400480451c1a031c038855301da035c09780a1023e03ac74884430199028600280b7001611ac03b816680e301d405b8ddb07aa0ffc308811d0601018e03a80c7020d011e00281270112011405b800b008e018c038822b02c101c600281270112011419e80c700ea08f410a810680c70d8c1a88150808f04a400281270112011470680c700ea02dc005822d01a602e40a8815500c6011c1a8834b00e2028407a8121016a20ea00ac005024e02248ec800b008a383419e80c700ea02dc07085d7002a042c09480d302c200f40a882b506a220ec8ea4011889e004423580c081b30ccc06380d9018e01d40838560824f03c4005811f02d6058c1ef816d14521f3440f816f2022002409b851316aa015c09d8127202d05be0058a290f9620043e48941012a002478080fd142e40bc093902282db03c400280091bd2379c33b8b6682c705ac08f80f1000a058c6f08b650b2616246f681271bc9058e005800902d6047c078803114521f243e589411002476434780fd1df2402c50b81272005004622780cd0bb22a9406380111bb504ee03a8063013a02fc06380b7067a383402283d107b223b423587410276058a0b5c11f01e2031c03a800b001205ac0428533024e0cb409f81070b3e16942d0862f143603ac066844f188e034402b8ba282d700140b591e31e0505ae004800500ea002c0bb8de11bca37a46e181b70b1243846ef806302a60ffc2038ded013a1d041eb41538262002400281f510061ffc40f894102a600f46f58aa51bcd047e05b80050121028e0638075097e33a405180ab0aa6047a0b4c0b7046d059e23d802a82cb11ec23a4117822e054208ccde71bbe26ac6f540f5823203d4808416381ce0b8430880a882c3034c2bf4061849a0202020c061008246ec749837f0101057e2ac80ed0ab61b0406483cf07c105762998d6a823732b40838ea682030b3433683031036207484a89411f2a08c2032c06507de040202fc05f1ce103d62248ffe81e3001407a40eb810a046c07586390e82049c07d914a813b03c404e41598c32093c1c6808082af2c2c58381eb15cd05561c3815082a719b416682a7060901ae035846082a301ac0ac408780d6054a040c06b010d01fe035808080af01ac03f404180ae0102016c7690059045605381148073029c01c410f814e043a06bc0a701ad053e063883880cb0d64032414d814e31aa0a5c17519cd01ce0538072812b04dc927407d80fa025208dc0790235039623780e4807b00f40044147899200220a2c137102504fe03c89f08277018c1b5413784ce002203bc06300ee1102086c01b01ce02ea07cc0f90756043209ac0051bc103de07b89bb098d04be2d08c1a825b01140a240a58b3e16e2004c0a5000a0022093c1ad0e82376a092c91f000a377a091c07521d104861eb83d5067a022208fc0a107a9047616480a88087010c1b740c98b3e331a001c00307050006064800081e3000c0b240a1800603c2004c009014102560048094813f000c04f40c5818a0002076c0ed0001036e06d8000813b02740004085810a0002075c00301d5046e0018168822b000c2084113801215940004111800610fa086d0ff000104262318000820f000c1074105899e0002081c3db0001040616e800081ff197400040f984420002028c00300a1008e011800081eb002415240f38fc6000200bc0170001039e0048acc81c3000c10e40d780063a5a069c003022903460048a86819b284400040c3902a0002060d20d000102fe2068000817b3cf400040bb85b2000205cc00301e902d600181c2816321fc00040af8dfe) (ReplayFast.packedGroup 6 0xe240868bc9003a02a200bc0170012004400783790dba008c010c021007e1e243be8c4c8047031c03a80130aaa395200bc0b7018e01d40098007001a1a6c35086a30a6a12cc06e8017078e067c1e683cf002a008c2518027017600dc1df80090022003c006800b02460fac6238bcf0efa2eba011c00f001a0de428d806c8033004c0038003001a006435186a70a6a12cc2ad81a7033e01d400a85eb09b2008a00cc013000e006403a80c7015602dc00a8003001a048c1f285e8804300fc607876f18190066370801308de168431b8017018e23b200bc14f0019004e004801300062464008800d000e000c00787690016005c8128123016e0f9401a802d1e95005e23d8013802203c400280070006003c0158de51bd6370c3a482cd0baa223405b88210636368a008c003001e003433c86730cf6048c82d4007801a048c0028003001e1da4006853300f2002c1f2802101da01b428a851b234e452c05a80c9078e0de453c876106b20d2c2118081105e47546f34003800a029c0078769000618cc04280108007003490b80b7001e1da4078806d07ca002400c800300e62c44017852100260b0c26f8007085200a40af4013801a031c078800f16221b7408792170ed20b94036852107ca01cc2ac846f029a2fb434a81330a4a0f4a001c019001a485c06380a7001e1da436f810f1402000c009805100ca0f8c0244013801a021429980170c5e053a001c6df0032002c0068009242e031c05b80a7016a1d0c00180850c5e33a406484d5106e0ce41e383cd0026009c11f8057000d000e3a180a7016a0064005800d07ca002490b80b7001e1da404f800300a221f40568359069602040038041014a0452003c0f1001e002c6238b9f000d006600683e5242e031c053800f0ed2002c04480190dbe00c41e783cb09aa18bc04280390b4e027c00180510bbe02b41a58081227d00c600683e500da485c053800f0ed2002c01880490a420b948a58559013e000c29b802903fa02b40ac913e8063003490b80a7001e1da41e180651bb6014200cc00b001a01b40789217016e003c3b4802f006220b421380d10cb6006409b80330786006c1868b5e8067003490b800f00160de4021838d02b201840774031805e00340369217018e02dc0078769079e0f141bc86dd0a4e261c087805b00a60242017c00d018e0214299813f002e057426b862f128900667a58de71e023aa43f89022801f047c0068123000a006410d802f0062003c01d89010012002c09b847b18c231946bb8de5030e04ac01981ef0292165c20084050fde25043ef806f02961afc025403b8062001465f400f806200140078cbe80630064002800b03b200346f49033205600c403683e5026e110c8038831028a1eec81887c7022628a40078c42805f00bc045800c805f00bc0028cbf0a66003409f83e5010a031c00584b909e611ec08c402f8a66003409f83e5018e00ec0054019801a031c00580190a66022c1f2813f005e00ee8198eab2056401c02e8258805f11ec00c8533001a04fc1f2800b000a022c0638ded01b6046200cc00b000a00bc0048c47003200ec01e8ded1b6a13fc6f288f10272363201ec005005e006423d803b800a37a4819902511e21fc4781402f8012051c6f482af1f0900660068547000a32fc00688b923c9003e45c800d803204d400c811f001600240078131035e06b40cf8d771b1a00cc0068de50a6600bc6f68741229612940a187e10f7e1a3c01e83271bbd00be0058033016e003c0d68087023e04c40b98593080e03f459287fd01321ef42528142805700146f44019823e002c23d9013026200c4004800f02e606b40cf8eab1e06003406790250a660e04221801920661d048a584a502860c543f081370f7e40ac3478376803302dc005800f035a021c08f813102e6164c20380fd164a1ffc04c84a500b1004600880b0802b0d7c1b0834d06b2026c026401180061f3c057400f801e031c00a8011052601a2008c005002237a400480151bd619b405b800b1b4637840988de50b1200640438b3a8033003c03a8011000a379400c8d8d0156319c06380830cf9006600280111bc202dc0058da30b1206dc00690e11aee377c1ef8005002237a400480151bd619b405b800b1b463784098800f1bce04dc00c8b3b042601140b086668033001400584ff02b6015c5e14015816e002c00280111b4637840988de9001e025c3198109007602146c68de5036e16248708ddf01ca02f46f3852300b603fc09b811700fe13fc0ad8b008023003c0b48015007600440bb8b2a8023003c00a80ff016e003c0088769002a00ec31980850032025c0048169080e002c1d1807d15d62ddc09886792025006607380f90c220074079401580221da400780c7002a0a4c1438020802b00443b48075022204f4004801102d2101c3b480b7001611ec809903102620234339874901ce05545a24011816e08dc00a800f002218cc042813c8023005400885330279004600a80110aba1d040349028802b002c05b8011002a021c00c802b15de16248ec402b830223c47574019800a02dc008865b003216240a04019801602dc00a808715dd00460078005018e02dc005829308f6404c812802b00da113c81580950f7e20040088f0302ee285a008c0c7001e0a4c0718075001614e443c867d020e046c6528c5d0209)) (q (ReplayFast.packedGroup 3 0x2542001c00524564074000c0070006003c3b48001002a02dc0638013001e1da4006801700120f141d7800b148e1352005c35106ba024a004c015001a048c0368017003202dc007876900360c340738005001200440098007001620b40478611004a007200cc00f0ed2132c1cd8560802f00340368123002a006406280b7001200440038003001e1da41bc80210a42149c4c3855b069e0d2c29c81d100a6007a00ac0b7018e01d40098007001e1da40d7819f002a005c07383c70786184400ec00d016e002400880c700ea001c007800b024601b4186801d076a2c4404781372046162c70b8da2803b004c00787690dba) (ReplayFast.packedGroup 0 0x18001000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30243 : (runProg 6 (evenMask 217) (s30243,get4 s30243 0) p30243).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1086 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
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
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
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
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 42] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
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
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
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
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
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
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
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
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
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
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 63] [58] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [58] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6267 := (m.poolC false [12, 43] [58] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6375 := (m.poolC false [17, 43] [58] 0 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6423 := (m.poolC false [20, 43] [58] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [24] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [58] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6635 := (m.poolC false [43, 46] [58] 0 0 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6647 := (m.poolC false [43, 54] [58] 0 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [58] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 43, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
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
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h34 h38 h72 h94 h98 h104 h112 h118 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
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
  have u40 := (R u104 Z2011 104)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s30243 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3472,(R (R Z7735 u34 34) u98 98),(R u1 Z3 1)⟩,⟨(R u72 Z814 72),(R Z4454 u120 120),(R u72 Z814 72),(R u72 Z814 72)⟩,⟨Z1614,(R Z5721 u120 120),Z1614,Z1614⟩,⟨Z2658,(R Z7024 u118 118),Z2658,Z2658⟩⟩,⟨⟨(R u72 Z186 72),Z3780,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1040,(R Z4624 u112 112),Z1040,Z1040⟩,⟨(R u104 (R u101 Z1987 101) 104),(R (R Z6310 u34 34) u98 98),(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨(R Z2885 u40 40),Z7201,(R Z2885 u40 40),(R Z2885 u40 40)⟩⟩,⟨⟨Z504,Z4126,Z504,Z504⟩,⟨(R Z1222 u8 8),Z4946,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2232,Z6778,Z2232,Z2232⟩,⟨Z3099,(R (R Z7358 u34 34) u98 98),Z3099,Z3099⟩⟩,⟨⟨Z682,Z4290,Z682,Z682⟩,⟨(R u91 Z1423 91),(R Z5201 u112 112),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2434,Z6913,Z2434,Z2434⟩,⟨Z3276,(R (R Z7526 u34 34) u98 98),Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3551,(R (R Z7758 u34 34) u98 98),(R u65 Z28 65)⟩,⟨Z898,Z4492,Z898,Z898⟩,⟨(R u94 Z1648 94),(R (R Z5770 u112 112) u120 120),(R u94 Z1648 94),(R u94 Z1648 94)⟩,⟨Z2689,Z7067,Z2689,Z2689⟩⟩,⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),Z3861,(R (R (R Z324 u5 5) u8 8) u39 39),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨Z1095,(R (R Z4658 u112 112) u120 120),Z1095,Z1095⟩,⟨(R u121 Z2106 121),(R (R Z6542 u34 34) u98 98),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2940 121),(R (R Z7248 u34 34) u98 98),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u91 Z555 91),Z4168,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4993,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2263,Z6812,Z2263,Z2263⟩,⟨(R u121 Z3149 121),Z7398,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u94 Z709 94),Z4326,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R u94 Z1481 94),Z5321,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u121 Z2525 121),Z6934,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨(R (R Z3315 u112 112) u120 120),(R Z7565 u118 118),(R (R Z3315 u112 112) u120 120),(R (R Z3315 u112 112) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3613,Z7823,(R u65 Z66 65)⟩,⟨Z935,Z4536,Z935,Z935⟩,⟨Z1817,Z5854,Z1817,Z1817⟩,⟨Z2771,(R (R Z7130 u34 34) u98 98),Z2771,Z2771⟩⟩,⟨⟨(R u72 Z396 72),Z4054,(R u72 Z396 72),(R u72 Z396 72)⟩,⟨(R u94 Z1132 94),Z4690,(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨(R Z2164 u98 98),(R (R Z6568 u34 34) u98 98),(R Z2164 u98 98),(R Z2164 u98 98)⟩,⟨(R u121 Z2973 121),(R Z7280 u118 118),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z595,Z4206,Z595,Z595⟩,⟨(R u94 Z1352 94),(R Z5051 u120 120),(R u94 Z1352 94),(R u94 Z1352 94)⟩,⟨(R u101 Z2320 101),(R Z6853 u118 118),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u94 Z3200 94),Z7430,(R u94 Z3200 94),(R u94 Z3200 94)⟩⟩,⟨⟨Z751,Z4364,Z751,Z751⟩,⟨(R u94 Z1539 94),Z5403,(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨(R (R Z2593 u98 98) u118 118),Z6959,(R (R Z2593 u98 98) u118 118),(R (R Z2593 u98 98) u118 118)⟩,⟨Z3357,Z7612,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3712,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1001,Z4586,Z1001,Z1001⟩,⟨(R Z1868 u98 98),(R (R Z6061 u34 34) u98 98),(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R Z2854 u120 120),Z7181,(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨Z455,Z4090,Z455,Z455⟩,⟨Z1196,Z4730,Z1196,Z1196⟩,⟨Z2207,(R Z6728 u118 118),Z2207,Z2207⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7318,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z630,Z4248,Z630,Z630⟩,⟨(R u91 Z1391 91),Z5088,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R (R Z2381 u102 102) u112 112),(R (R Z6891 u34 34) u98 98),(R (R Z2381 u102 102) u112 112),(R (R Z2381 u102 102) u112 112)⟩,⟨Z3259,Z7473,Z3259,Z3259⟩⟩,⟨⟨Z783,Z4410,Z783,Z783⟩,⟨(R u27 Z1560 27),(R (R Z5490 u112 112) u120 120),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2639,(R (R Z6994 u34 34) u98 98),Z2639,Z2639⟩,⟨Z3417,(R (R (R Z7649 u34 34) u98 98) u118 118),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3495,(R (R Z7739 u34 34) u98 98),(R u1 Z10 1)⟩,⟨Z830,Z4462,Z830,Z830⟩,⟨(R Z1627 u30 30),(R Z5737 u112 112),(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨Z2663,(R Z7028 u118 118),Z2663,Z2663⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3823,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1053,Z4632,Z1053,Z1053⟩,⟨(R u101 Z1997 101),Z6375,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u57 Z2917 57),Z7211,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z509,Z4134,Z509,Z509⟩,⟨(R Z1227 u8 8),Z4957,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2236,Z6788,Z2236,Z2236⟩,⟨Z3103,Z7377,Z3103,Z3103⟩⟩,⟨⟨(R Z694 u30 30),(R Z4300 u120 120),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u91 Z1427 91),(R Z5215 u112 112),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2442,Z6917,Z2442,Z2442⟩,⟨Z3280,(R (R Z7530 u34 34) u98 98),Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3568,(R (R Z7762 u34 34) u98 98),(R u65 Z32 65)⟩,⟨Z908,Z4506,Z908,Z908⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5793,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R Z2696 u120 120),Z7081,(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨Z352,Z3874,Z352,Z352⟩,⟨Z1101,(R Z4666 u112 112),Z1101,Z1101⟩,⟨(R Z2138 u34 34),(R (R Z6546 u34 34) u98 98),(R Z2138 u34 34),(R Z2138 u34 34)⟩,⟨(R u121 Z2945 121),(R (R Z7253 u34 34) u98 98),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z565,(R Z4176 u120 120),Z565,Z565⟩,⟨Z1307,Z5013,Z1307,Z1307⟩,⟨(R Z2270 u112 112),(R (R Z6819 u34 34) u98 98),(R Z2270 u112 112),(R Z2270 u112 112)⟩,⟨Z3172,Z7406,Z3172,Z3172⟩⟩,⟨⟨(R u94 Z714 94),Z4336,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R u94 Z1527 94),Z5357,(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨Z2541,Z6940,Z2541,Z2541⟩,⟨Z3321,Z7572,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3617,Z7829,(R u1 Z89 1)⟩,⟨(R u27 Z945 27),Z4544,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1828,(R Z5869 u120 120),Z1828,Z1828⟩,⟨Z2811,(R (R (R Z7134 u34 34) u98 98) u118 118),Z2811,Z2811⟩⟩,⟨⟨(R u72 Z400 72),Z4062,(R u72 Z400 72),(R u72 Z400 72)⟩,⟨Z1148,Z4704,Z1148,Z1148⟩,⟨(R Z2168 u98 98),Z6651,(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u121 Z2977 121),(R Z7290 u118 118),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z605,Z4222,Z605,Z605⟩,⟨(R u91 Z1378 91),Z5059,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2342,(R Z6866 u118 118),Z2342,Z2342⟩,⟨Z3219,(R (R Z7448 u34 34) u98 98),Z3219,Z3219⟩⟩,⟨⟨Z765,Z4378,Z765,Z765⟩,⟨(R u94 Z1543 94),Z5409,(R u94 Z1543 94),(R u94 Z1543 94)⟩,⟨Z2600,(R Z6968 u118 118),Z2600,Z2600⟩,⟨Z3375,Z7617,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z139,Z3743,Z139,Z139⟩,⟨Z1011,Z4598,Z1011,Z1011⟩,⟨(R u101 Z1897 101),Z6073,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2860,Z7186,Z2860,Z2860⟩⟩,⟨⟨Z472,Z4098,Z472,Z472⟩,⟨Z1200,Z4907,Z1200,Z1200⟩,⟨Z2219,Z6750,Z2219,Z2219⟩,⟨Z3073,Z7325,Z3073,Z3073⟩⟩,⟨⟨Z665,Z4256,Z665,Z665⟩,⟨(R u27 Z1395 27),Z5100,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2392,Z6897,Z2392,Z2392⟩,⟨Z3264,(R (R Z7491 u34 34) u98 98),Z3264,Z3264⟩⟩,⟨⟨Z790,Z4420,Z790,Z790⟩,⟨(R u27 Z1572 27),(R Z5503 u120 120),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2645,(R (R (R Z6998 u34 34) u98 98) u118 118),Z2645,Z2645⟩,⟨Z3437,Z7667,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3517,(R (R Z7750 u34 34) u98 98),(R u65 Z20 65)⟩,⟨(R u65 Z859 65),Z4470,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1631,Z5750,Z1631,Z1631⟩,⟨Z2667,(R (R Z7043 u34 34) u98 98),Z2667,Z2667⟩⟩,⟨⟨(R (R Z268 u5 5) u8 8),Z3829,(R (R Z268 u5 5) u8 8),(R (R Z268 u5 5) u8 8)⟩,⟨(R (R Z1067 u5 5) u53 53),Z4640,(R (R Z1067 u5 5) u53 53),(R (R Z1067 u5 5) u53 53)⟩,⟨(R u104 (R u72 Z2044 72) 104),(R (R Z6454 u34 34) u98 98),(R u104 (R u72 Z2044 72) 104),(R u104 (R u72 Z2044 72) 104)⟩,⟨(R u121 Z2930 121),Z7221,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u27 Z518 27),Z4146,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u72 Z1235 72),Z4963,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨Z2242,(R (R Z6796 u34 34) u98 98),Z2242,Z2242⟩,⟨(R u57 Z3118 57),Z7384,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u94 Z700 94),Z4308,(R u94 Z700 94),(R u94 Z700 94)⟩,⟨Z1446,(R Z5228 u112 112),Z1446,Z1446⟩,⟨Z2451,Z6925,Z2451,Z2451⟩,⟨Z3284,Z7550,Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3574,(R (R (R Z7766 u34 34) u98 98) u118 118),(R u1 Z36 1)⟩,⟨Z922,Z4518,Z922,Z922⟩,⟨(R (R Z1787 u33 33) u39 39),(R Z5820 u112 112),(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨(R u101 Z2740 101),Z7100,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u104 (R u72 Z383 72) 104),Z3880,(R u104 (R u72 Z383 72) 104),(R u104 (R u72 Z383 72) 104)⟩,⟨Z1108,Z4674,Z1108,Z1108⟩,⟨(R Z2143 u34 34),(R (R Z6554 u34 34) u98 98),(R Z2143 u34 34),(R Z2143 u34 34)⟩,⟨(R u57 Z2949 57),(R Z7262 u118 118),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z583,Z4184,Z583,Z583⟩,⟨(R Z1330 u30 30),(R Z5025 u120 120),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R Z2275 u112 112),(R (R Z6841 u34 34) u98 98),(R Z2275 u112 112),(R Z2275 u112 112)⟩,⟨(R Z3182 u30 30),(R (R Z7413 u34 34) u98 98),(R Z3182 u30 30),(R Z3182 u30 30)⟩⟩,⟨⟨Z719,Z4346,Z719,Z719⟩,⟨(R u94 Z1531 94),Z5371,(R u94 Z1531 94),(R u94 Z1531 94)⟩,⟨(R Z2562 u34 34),Z6946,(R Z2562 u34 34),(R Z2562 u34 34)⟩,⟨Z3333,(R (R Z7590 u34 34) u98 98),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3642,Z7835,(R u1 Z99 1)⟩,⟨(R u91 Z973 91),Z4552,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u104 Z1851 104),(R (R Z5990 u34 34) u98 98),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R (R Z2827 u39 39) u53 53),Z7153,(R (R Z2827 u39 39) u53 53),(R (R Z2827 u39 39) u53 53)⟩⟩,⟨⟨(R u1 Z417 1),Z4070,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1160,(R Z4714 u120 120),Z1160,Z1160⟩,⟨Z2181,Z6716,Z2181,Z2181⟩,⟨(R u121 Z2981 121),(R (R Z7297 u34 34) u98 98),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z612,Z4230,Z612,Z612⟩,⟨(R u91 Z1382 91),(R Z5069 u120 120),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2352 u45 45),Z6872,(R Z2352 u45 45),(R Z2352 u45 45)⟩,⟨Z3237,(R (R Z7452 u34 34) u98 98),Z3237,Z3237⟩⟩,⟨⟨Z773,Z4390,Z773,Z773⟩,⟨(R u94 Z1547 94),Z5417,(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨Z2613,Z6975,Z2613,Z2613⟩,⟨Z3384,(R Z7630 u118 118),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3756,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1026,(R Z4606 u120 120),Z1026,Z1026⟩,⟨(R u101 Z1902 101),(R (R Z6130 u34 34) u98 98),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2866,(R (R Z7192 u34 34) u98 98),Z2866,Z2866⟩⟩,⟨⟨Z481,(R Z4106 u120 120),Z481,Z481⟩,⟨Z1205,(R Z4917 u120 120),Z1205,Z1205⟩,⟨Z2223,Z6758,Z2223,Z2223⟩,⟨Z3077,(R (R Z7333 u34 34) u98 98),Z3077,Z3077⟩⟩,⟨⟨Z670,Z4264,Z670,Z670⟩,⟨(R u27 Z1399 27),(R Z5111 u120 120),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2407 u39 39),Z6903,(R Z2407 u39 39),(R Z2407 u39 39)⟩,⟨Z3268,Z7499,Z3268,Z3268⟩⟩,⟨⟨(R Z799 u8 8),Z4434,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u91 Z1586 91),Z5533,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2649,Z7004,Z2649,Z2649⟩,⟨Z3446,Z7671,Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3545,(R (R Z7754 u34 34) u98 98),(R u65 Z24 65)⟩,⟨Z878,Z4482,Z878,Z878⟩,⟨(R u94 Z1643 94),Z5758,(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨Z2682,Z7056,Z2682,Z2682⟩⟩,⟨⟨Z300,Z3854,Z300,Z300⟩,⟨Z1089,Z4648,Z1089,Z1089⟩,⟨(R u121 Z2093 121),(R (R Z6533 u34 34) u98 98),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2934 121),(R (R Z7228 u34 34) u98 98),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u91 Z546 91),Z4158,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R Z1249 u120 120),Z4970,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z2253,(R Z6803 u118 118),Z2253,Z2253⟩,⟨(R u121 Z3138 121),Z7390,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z704,Z4318,Z704,Z704⟩,⟨(R Z1469 u30 30),(R Z5270 u112 112),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2488,Z6930,Z2488,Z2488⟩,⟨Z3303,Z7556,Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3591,(R Z7791 u118 118),(R u1 Z41 1)⟩,⟨Z931,(R Z4526 u112 112),Z931,Z931⟩,⟨Z1811,(R Z5850 u112 112),Z1811,Z1811⟩,⟨(R Z2748 u118 118),Z7113,(R Z2748 u118 118),(R Z2748 u118 118)⟩⟩,⟨⟨(R u104 (R u72 Z389 72) 104),Z3885,(R u104 (R u72 Z389 72) 104),(R u104 (R u72 Z389 72) 104)⟩,⟨(R u94 Z1123 94),Z4682,(R u94 Z1123 94),(R u94 Z1123 94)⟩,⟨Z2155,(R (R Z6561 u34 34) u98 98),Z2155,Z2155⟩,⟨(R u57 Z2953 57),(R Z7275 u118 118),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z590,Z4194,Z590,Z590⟩,⟨(R u94 Z1345 94),(R Z5036 u112 112),(R u94 Z1345 94),(R u94 Z1345 94)⟩,⟨(R u101 Z2311 101),(R (R (R Z6845 u34 34) u98 98) u118 118),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u94 Z3188 94),Z7425,(R u94 Z3188 94),(R u94 Z3188 94)⟩⟩,⟨⟨Z733,(R Z4356 u120 120),Z733,Z733⟩,⟨(R u94 Z1535 94),(R Z5397 u112 112),(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨(R (R Z2588 u98 98) u118 118),Z6952,(R (R Z2588 u98 98) u118 118),(R (R Z2588 u98 98) u118 118)⟩,⟨Z3351,(R (R (R Z7594 u34 34) u98 98) u118 118),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3649,(R Z7846 u118 118),(R u65 Z116 65)⟩,⟨(R u91 Z982 91),Z4570,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u104 Z1861 104),Z6027,(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨Z2847,Z7173,Z2847,Z2847⟩⟩,⟨⟨(R u65 Z441 65),Z4080,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1188,Z4722,Z1188,Z1188⟩,⟨Z2198,Z6722,Z2198,Z2198⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7308,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z616,(R Z4238 u120 120),Z616,Z616⟩,⟨(R u91 Z1387 91),Z5077,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R (R Z2376 u102 102) u112 112),(R Z6882 u118 118),(R (R Z2376 u102 102) u112 112),(R (R Z2376 u102 102) u112 112)⟩,⟨Z3247,Z7469,Z3247,Z3247⟩⟩,⟨⟨Z777,Z4400,Z777,Z777⟩,⟨(R u94 Z1551 94),Z5478,(R u94 Z1551 94),(R u94 Z1551 94)⟩,⟨Z2623,(R Z6979 u118 118),Z2623,Z2623⟩,⟨Z3390,(R (R Z7645 u34 34) u98 98),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3763,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1036,Z4614,Z1036,Z1036⟩,⟨(R u38 (R u37 Z1914 37) 38),Z6246,(R u38 (R u37 Z1914 37) 38),(R u38 (R u37 Z1914 37) 38)⟩,⟨Z2874,Z7197,Z2874,Z2874⟩⟩,⟨⟨Z497,Z4114,Z497,Z497⟩,⟨Z1212,Z4928,Z1212,Z1212⟩,⟨Z2228,(R (R Z6769 u34 34) u98 98),Z2228,Z2228⟩,⟨Z3094,(R (R Z7353 u34 34) u98 98),Z3094,Z3094⟩⟩,⟨⟨Z675,Z4280,Z675,Z675⟩,⟨(R u27 Z1403 27),Z5148,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R Z2430 u112 112),Z6908,(R Z2430 u112 112),(R Z2430 u112 112)⟩,⟨Z3272,(R Z7509 u118 118),Z3272,Z3272⟩⟩,⟨⟨(R u72 Z805 72),(R Z4442 u112 112),(R u72 Z805 72),(R u72 Z805 72)⟩,⟨(R u91 Z1596 91),(R Z5567 u112 112),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2654,Z7018,Z2654,Z2654⟩,⟨Z3463,Z7676,Z3463,Z3463⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3473,(R (R Z7736 u34 34) u98 98),(R u1 Z5 1)⟩,⟨(R u72 Z817 72),(R Z4456 u120 120),(R u72 Z817 72),(R u72 Z817 72)⟩,⟨Z1616,(R (R Z5734 u112 112) u120 120),Z1616,Z1616⟩,⟨Z2660,Z7025,Z2660,Z2660⟩⟩,⟨⟨Z187,Z3787,Z187,Z187⟩,⟨Z1041,Z4626,Z1041,Z1041⟩,⟨(R u104 (R u101 Z1988 101) 104),(R (R Z6312 u34 34) u98 98),(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,⟨(R u57 Z2914 57),(R (R Z7205 u34 34) u98 98),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z506,Z4128,Z506,Z506⟩,⟨(R Z1224 u8 8),(R Z4948 u120 120),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2233,Z6781,Z2233,Z2233⟩,⟨Z3100,(R (R (R Z7359 u34 34) u98 98) u118 118),Z3100,Z3100⟩⟩,⟨⟨Z684,Z4292,Z684,Z684⟩,⟨(R u91 Z1424 91),Z5202,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2436,(R Z6914 u118 118),Z2436,Z2436⟩,⟨Z3277,(R (R Z7527 u34 34) u98 98),Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3563,(R (R Z7759 u34 34) u98 98),(R u65 Z29 65)⟩,⟨Z901,(R Z4498 u120 120),Z901,Z901⟩,⟨Z1650,(R Z5771 u112 112),Z1650,Z1650⟩,⟨Z2693,(R (R Z7072 u34 34) u98 98),Z2693,Z2693⟩⟩,⟨⟨(R (R Z326 u5 5) u39 39),Z3862,(R (R Z326 u5 5) u39 39),(R (R Z326 u5 5) u39 39)⟩,⟨Z1096,(R (R Z4660 u112 112) u120 120),Z1096,Z1096⟩,⟨Z2112,(R (R Z6543 u34 34) u98 98),Z2112,Z2112⟩,⟨(R u121 Z2942 121),(R (R Z7250 u34 34) u98 98),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4170,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5003,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2264,Z6813,Z2264,Z2264⟩,⟨(R u121 Z3150 121),(R (R Z7401 u34 34) u98 98),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z710,Z4328,Z710,Z710⟩,⟨(R u94 Z1482 94),(R Z5323 u120 120),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u121 Z2529 121),(R (R Z6936 u34 34) u98 98),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨(R (R Z3316 u112 112) u120 120),Z7566,(R (R Z3316 u112 112) u120 120),(R (R Z3316 u112 112) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3614,(R Z7824 u118 118),(R u65 Z67 65)⟩,⟨Z936,(R Z4538 u120 120),Z936,Z936⟩,⟨Z1818,(R Z5857 u120 120),Z1818,Z1818⟩,⟨(R u38 Z2772 38),(R (R Z7131 u34 34) u98 98),(R u38 Z2772 38),(R u38 Z2772 38)⟩⟩,⟨⟨(R u104 (R u72 Z397 72) 104),Z4056,(R u104 (R u72 Z397 72) 104),(R u104 (R u72 Z397 72) 104)⟩,⟨(R u94 Z1135 94),Z4692,(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨(R Z2165 u98 98),Z6635,(R Z2165 u98 98),(R Z2165 u98 98)⟩,⟨(R u121 Z2974 121),Z7281,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z602,Z4210,Z602,Z602⟩,⟨Z1357,(R Z5052 u120 120),Z1357,Z1357⟩,⟨(R u101 Z2322 101),Z6863,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u94 Z3203 94),(R (R Z7444 u34 34) u98 98),(R u94 Z3203 94),(R u94 Z3203 94)⟩⟩,⟨⟨Z753,Z4366,Z753,Z753⟩,⟨(R u94 Z1540 94),(R Z5404 u120 120),(R u94 Z1540 94),(R u94 Z1540 94)⟩,⟨Z2594,(R (R Z6961 u34 34) u98 98),Z2594,Z2594⟩,⟨Z3359,Z7613,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3713,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1002,Z4592,Z1002,Z1002⟩,⟨(R u101 Z1894 101),(R (R Z6062 u34 34) u98 98),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R Z2855 u120 120),Z7182,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨Z459,Z4092,Z459,Z459⟩,⟨Z1197,Z4732,Z1197,Z1197⟩,⟨Z2209,Z6731,Z2209,Z2209⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7319,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R (R Z640 u5 5) u45 45),Z4250,(R (R Z640 u5 5) u45 45),(R (R Z640 u5 5) u45 45)⟩,⟨(R u91 Z1392 91),Z5093,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2382,Z6892,Z2382,Z2382⟩,⟨Z3260,(R Z7476 u118 118),Z3260,Z3260⟩⟩,⟨⟨Z784,Z4412,Z784,Z784⟩,⟨(R u27 Z1565 27),(R Z5491 u112 112),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2641,(R (R Z6995 u34 34) u98 98),Z2641,Z2641⟩,⟨Z3432,(R (R Z7650 u34 34) u98 98),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3508,(R (R Z7740 u34 34) u98 98),(R u1 Z15 1)⟩,⟨(R u1 Z836 1),Z4464,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R Z1628 u30 30),(R Z5747 u120 120),(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨Z2664,Z7029,Z2664,Z2664⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3824,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R Z1063 u5 5),(R Z4634 u120 120),(R Z1063 u5 5),(R Z1063 u5 5)⟩,⟨(R u101 Z1998 101),(R (R Z6410 u34 34) u98 98),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u57 Z2918 57),Z7213,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z510,Z4136,Z510,Z510⟩,⟨(R u72 Z1230 72),(R Z4959 u112 112),(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨Z2239,Z6789,Z2239,Z2239⟩,⟨Z3105,Z7378,Z3105,Z3105⟩⟩,⟨⟨(R Z695 u30 30),Z4302,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u91 Z1428 91),Z5221,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2445,Z6920,Z2445,Z2445⟩,⟨Z3281,Z7546,Z3281,Z3281⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3569,(R (R (R Z7763 u34 34) u98 98) u118 118),(R u65 Z33 65)⟩,⟨Z910,Z4508,Z910,Z910⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z5798 u112 112) u120 120),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R Z2698 u120 120),(R (R Z7085 u34 34) u98 98),(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨(R u72 Z380 72),Z3875,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1102,(R Z4668 u112 112),Z1102,Z1102⟩,⟨(R Z2139 u34 34),(R (R Z6550 u34 34) u98 98),(R Z2139 u34 34),(R Z2139 u34 34)⟩,⟨Z2946,(R (R (R Z7254 u34 34) u98 98) u118 118),Z2946,Z2946⟩⟩,⟨⟨Z576,Z4178,Z576,Z576⟩,⟨Z1327,(R Z5014 u112 112),Z1327,Z1327⟩,⟨(R Z2271 u112 112),Z6822,(R Z2271 u112 112),(R Z2271 u112 112)⟩,⟨Z3179,Z7407,Z3179,Z3179⟩⟩,⟨⟨Z715,Z4338,Z715,Z715⟩,⟨(R u94 Z1528 94),Z5364,(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨Z2548,Z6942,Z2548,Z2548⟩,⟨Z3325,Z7574,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3618,(R Z7830 u118 118),(R u1 Z90 1)⟩,⟨(R u27 Z947 27),Z4546,(R u27 Z947 27),(R u27 Z947 27)⟩,⟨Z1838,(R Z5870 u120 120),Z1838,Z1838⟩,⟨Z2813,(R (R Z7135 u34 34) u98 98),Z2813,Z2813⟩⟩,⟨⟨Z406,Z4064,Z406,Z406⟩,⟨Z1151,Z4708,Z1151,Z1151⟩,⟨(R Z2169 u98 98),Z6713,(R Z2169 u98 98),(R Z2169 u98 98)⟩,⟨(R u121 Z2978 121),(R Z7291 u118 118),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z606,Z4224,Z606,Z606⟩,⟨(R u91 Z1379 91),Z5062,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2345,Z6868,Z2345,Z2345⟩,⟨Z3233,(R (R Z7449 u34 34) u98 98),Z3233,Z3233⟩⟩,⟨⟨Z766,Z4380,Z766,Z766⟩,⟨(R u94 Z1544 94),(R Z5412 u120 120),(R u94 Z1544 94),(R u94 Z1544 94)⟩,⟨Z2601,Z6970,Z2601,Z2601⟩,⟨Z3376,(R Z7620 u118 118),Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z141,Z3750,Z141,Z141⟩,⟨Z1014,Z4600,Z1014,Z1014⟩,⟨(R u101 Z1898 101),Z6075,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2861,Z7188,Z2861,Z2861⟩⟩,⟨⟨Z475,Z4100,Z475,Z475⟩,⟨Z1201,Z4910,Z1201,Z1201⟩,⟨Z2220,Z6752,Z2220,Z2220⟩,⟨Z3074,Z7326,Z3074,Z3074⟩⟩,⟨⟨Z666,Z4258,Z666,Z666⟩,⟨(R u27 Z1396 27),Z5104,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2401,Z6900,Z2401,Z2401⟩,⟨Z3265,Z7494,Z3265,Z3265⟩⟩,⟨⟨Z793,Z4426,Z793,Z793⟩,⟨(R u91 Z1580 91),(R Z5504 u120 120),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2646,(R (R Z6999 u34 34) u98 98),Z2646,Z2646⟩,⟨Z3441,Z7668,Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3519,(R (R (R Z7751 u34 34) u98 98) u118 118),(R u65 Z21 65)⟩,⟨(R u65 Z862 65),Z4472,(R u65 Z862 65),(R u65 Z862 65)⟩,⟨(R u94 Z1634 94),Z5751,(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨Z2676,Z7046,Z2676,Z2676⟩⟩,⟨⟨(R u72 Z284 72),Z3830,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R (R Z1068 u5 5) u53 53),Z4642,(R (R Z1068 u5 5) u53 53),(R (R Z1068 u5 5) u53 53)⟩,⟨(R (R (R u104 (R Z2058 u102 102) 104) u112 112) u120 120),(R (R Z6456 u34 34) u98 98),(R (R (R u104 (R Z2058 u102 102) 104) u112 112) u120 120),(R (R (R u104 (R Z2058 u102 102) 104) u112 112) u120 120)⟩,⟨(R u121 Z2931 121),Z7223,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u27 Z522 27),Z4148,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u72 Z1239 72),Z4964,(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨Z2243,Z6799,Z2243,Z2243⟩,⟨(R u121 Z3132 121),Z7386,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z701,Z4312,Z701,Z701⟩,⟨Z1447,(R Z5231 u120 120),Z1447,Z1447⟩,⟨Z2454,Z6926,Z2454,Z2454⟩,⟨Z3291,Z7551,Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3575,(R (R (R Z7767 u34 34) u98 98) u118 118),(R u1 Z37 1)⟩,⟨Z924,Z4520,Z924,Z924⟩,⟨(R (R Z1788 u33 33) u39 39),(R (R Z5847 u112 112) u120 120),(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨(R u101 Z2742 101),(R (R Z7108 u34 34) u98 98),(R u101 Z2742 101),(R u101 Z2742 101)⟩⟩,⟨⟨(R u72 Z385 72),Z3881,(R u72 Z385 72),(R u72 Z385 72)⟩,⟨Z1111,Z4676,Z1111,Z1111⟩,⟨Z2144,(R (R Z6556 u34 34) u98 98),Z2144,Z2144⟩,⟨(R u57 Z2950 57),Z7272,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z587,Z4186,Z587,Z587⟩,⟨Z1331,Z5028,Z1331,Z1331⟩,⟨(R u101 Z2304 101),(R (R Z6842 u34 34) u98 98),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R Z3183 u30 30),Z7416,(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨Z724,Z4348,Z724,Z724⟩,⟨(R u94 Z1532 94),Z5372,(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨(R Z2565 u34 34),Z6947,(R Z2565 u34 34),(R Z2565 u34 34)⟩,⟨Z3337,(R (R Z7591 u34 34) u98 98),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3644,Z7838,(R u1 Z100 1)⟩,⟨(R u91 Z977 91),Z4554,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1852,(R (R Z5992 u34 34) u98 98),Z1852,Z1852⟩,⟨(R (R Z2829 u39 39) u53 53),Z7157,(R (R Z2829 u39 39) u53 53),(R (R Z2829 u39 39) u53 53)⟩⟩,⟨⟨(R u1 Z424 1),Z4072,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1164,(R Z4716 u120 120),Z1164,Z1164⟩,⟨Z2188,Z6717,Z2188,Z2188⟩,⟨(R u121 Z2982 121),Z7300,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z613,Z4232,Z613,Z613⟩,⟨(R u91 Z1383 91),Z5072,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2361,Z6876,Z2361,Z2361⟩,⟨Z3239,Z7456,Z3239,Z3239⟩⟩,⟨⟨Z774,(R Z4394 u112 112),Z774,Z774⟩,⟨(R u94 Z1548 94),(R Z5424 u112 112),(R u94 Z1548 94),(R u94 Z1548 94)⟩,⟨Z2616,Z6976,Z2616,Z2616⟩,⟨Z3385,(R Z7631 u118 118),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3757,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1028,(R Z4608 u120 120),Z1028,Z1028⟩,⟨(R u101 Z1903 101),(R (R Z6132 u34 34) u98 98),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2868,Z7193,Z2868,Z2868⟩⟩,⟨⟨Z486,(R Z4108 u120 120),Z486,Z486⟩,⟨Z1206,Z4921,Z1206,Z1206⟩,⟨Z2224,Z6759,Z2224,Z2224⟩,⟨Z3089,Z7336,Z3089,Z3089⟩⟩,⟨⟨Z671,Z4268,Z671,Z671⟩,⟨(R u27 Z1400 27),Z5139,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2420,Z6904,Z2420,Z2420⟩,⟨Z3269,Z7500,Z3269,Z3269⟩⟩,⟨⟨(R Z801 u8 8),Z4436,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u91 Z1590 91),(R Z5535 u112 112),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2650,Z7005,Z2650,Z2650⟩,⟨Z3447,Z7673,Z3447,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3546,(R (R Z7755 u34 34) u98 98),(R u65 Z25 65)⟩,⟨Z883,(R Z4486 u112 112),Z883,Z883⟩,⟨(R u94 Z1644 94),(R Z5761 u112 112),(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨Z2683,(R (R Z7058 u34 34) u98 98),Z2683,Z2683⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3858,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨Z1091,(R Z4650 u112 112),Z1091,Z1091⟩,⟨(R u121 Z2096 121),(R (R Z6534 u34 34) u98 98),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2937 121),Z7231,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u91 Z548 91),(R Z4162 u112 112),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z4972 u112 112),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2257,Z6806,Z2257,Z2257⟩,⟨(R u121 Z3142 121),(R Z7395 u118 118),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u94 Z705 94),Z4320,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R Z1470 u30 30),(R (R Z5294 u112 112) u120 120),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u57 Z2490 57),Z6931,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨(R (R Z3311 u112 112) u120 120),Z7557,(R (R Z3311 u112 112) u120 120),(R (R Z3311 u112 112) u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3593,(R Z7794 u118 118),(R u1 Z43 1)⟩,⟨Z932,(R Z4528 u112 112),Z932,Z932⟩,⟨Z1812,(R Z5851 u112 112),Z1812,Z1812⟩,⟨Z2764,Z7114,Z2764,Z2764⟩⟩,⟨⟨(R u104 (R u72 Z392 72) 104),Z3886,(R u104 (R u72 Z392 72) 104),(R u104 (R u72 Z392 72) 104)⟩,⟨(R u94 Z1126 94),Z4684,(R u94 Z1126 94),(R u94 Z1126 94)⟩,⟨Z2156,(R (R Z6562 u34 34) u98 98),Z2156,Z2156⟩,⟨(R u57 Z2954 57),Z7276,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z591,Z4196,Z591,Z591⟩,⟨Z1347,(R (R Z5038 u112 112) u120 120),Z1347,Z1347⟩,⟨(R u101 Z2313 101),(R (R Z6846 u34 34) u98 98),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u94 Z3194 94),Z7427,(R u94 Z3194 94),(R u94 Z3194 94)⟩⟩,⟨⟨Z738,Z4358,Z738,Z738⟩,⟨(R u94 Z1536 94),(R (R Z5399 u112 112) u120 120),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R (R Z2590 u98 98) u118 118),Z6954,(R (R Z2590 u98 98) u118 118),(R (R Z2590 u98 98) u118 118)⟩,⟨Z3352,(R (R Z7595 u34 34) u98 98),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3651,(R Z7849 u118 118),(R u65 Z117 65)⟩,⟨Z985,(R Z4574 u120 120),Z985,Z985⟩,⟨(R u104 Z1862 104),Z6030,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z2850,Z7174,Z2850,Z2850⟩⟩,⟨⟨(R u65 Z443 65),Z4082,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1190,Z4724,Z1190,Z1190⟩,⟨Z2200,Z6724,Z2200,Z2200⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7310 u34 34) u98 98),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z617,(R Z4240 u120 120),Z617,Z617⟩,⟨(R u91 Z1388 91),Z5079,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R (R Z2377 u102 102) u112 112),Z6883,(R (R Z2377 u102 102) u112 112),(R (R Z2377 u102 102) u112 112)⟩,⟨Z3251,Z7470,Z3251,Z3251⟩⟩,⟨⟨Z778,Z4404,Z778,Z778⟩,⟨(R u27 Z1554 27),Z5479,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2626,Z6980,Z2626,Z2626⟩,⟨Z3412,(R (R Z7646 u34 34) u98 98),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u72 Z179 72),Z3764,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1037,Z4616,Z1037,Z1037⟩,⟨(R u38 (R u37 Z1915 37) 38),(R (R Z6254 u34 34) u98 98),(R u38 (R u37 Z1915 37) 38),(R u38 (R u37 Z1915 37) 38)⟩,⟨Z2877,Z7198,Z2877,Z2877⟩⟩,⟨⟨Z498,Z4116,Z498,Z498⟩,⟨Z1214,(R Z4930 u112 112),Z1214,Z1214⟩,⟨Z2229,Z6772,Z2229,Z2229⟩,⟨Z3095,(R (R Z7355 u34 34) u98 98),Z3095,Z3095⟩⟩,⟨⟨Z676,Z4284,Z676,Z676⟩,⟨(R u27 Z1404 27),(R (R Z5174 u112 112) u120 120),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2431 u112 112),Z6910,(R Z2431 u112 112),(R Z2431 u112 112)⟩,⟨Z3273,(R (R Z7522 u34 34) u98 98),Z3273,Z3273⟩⟩,⟨⟨(R u72 Z808 72),Z4446,(R u72 Z808 72),(R u72 Z808 72)⟩,⟨(R u91 Z1597 91),(R (R Z5568 u112 112) u120 120),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2655,(R Z7019 u118 118),Z2655,Z2655⟩,⟨Z3469,(R Z7682 u118 118),Z3469,Z3469⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3489,(R (R Z7737 u34 34) u98 98),(R u1 Z6 1)⟩,⟨(R u72 Z820 72),Z4458,(R u72 Z820 72),(R u72 Z820 72)⟩,⟨Z1623,(R Z5735 u112 112),Z1623,Z1623⟩,⟨Z2661,Z7026,Z2661,Z2661⟩⟩,⟨⟨Z191,Z3789,Z191,Z191⟩,⟨Z1042,Z4628,Z1042,Z1042⟩,⟨(R u101 Z1995 101),(R (R Z6362 u34 34) u98 98),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u57 Z2915 57),Z7208,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z507,Z4130,Z507,Z507⟩,⟨(R Z1225 u8 8),Z4952,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2234,(R (R Z6783 u34 34) u98 98),Z2234,Z2234⟩,⟨Z3101,(R (R Z7360 u34 34) u98 98),Z3101,Z3101⟩⟩,⟨⟨Z686,Z4296,Z686,Z686⟩,⟨(R u91 Z1425 91),Z5208,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2438,Z6915,Z2438,Z2438⟩,⟨Z3278,(R (R (R Z7528 u34 34) u98 98) u118 118),Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3564,(R (R (R Z7760 u34 34) u98 98) u118 118),(R u65 Z30 65)⟩,⟨Z904,(R Z4500 u120 120),Z904,Z904⟩,⟨Z1657,(R Z5773 u112 112),Z1657,Z1657⟩,⟨(R Z2694 u120 120),Z7075,(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨(R u72 Z331 72),Z3866,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1098,(R Z4662 u112 112),Z1098,Z1098⟩,⟨Z2117,(R (R Z6544 u34 34) u98 98),Z2117,Z2117⟩,⟨(R u121 Z2943 121),(R (R Z7251 u34 34) u98 98),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u91 Z558 91),Z4172,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5005 u112 112),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2265,(R Z6815 u118 118),Z2265,Z2265⟩,⟨Z3155,Z7402,Z3155,Z3155⟩⟩,⟨⟨(R u94 Z711 94),Z4330,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R u94 Z1483 94),(R Z5333 u112 112),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u121 Z2532 121),Z6937,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3319,(R (R Z7568 u34 34) u98 98),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3615,Z7825,(R u65 Z69 65)⟩,⟨(R u27 Z938 27),(R Z4540 u120 120),(R u27 Z938 27),(R u27 Z938 27)⟩,⟨Z1826,(R Z5863 u120 120),Z1826,Z1826⟩,⟨(R Z2775 u53 53),(R (R Z7132 u34 34) u98 98),(R Z2775 u53 53),(R Z2775 u53 53)⟩⟩,⟨⟨(R u104 (R u72 Z398 72) 104),Z4058,(R u104 (R u72 Z398 72) 104),(R u104 (R u72 Z398 72) 104)⟩,⟨(R u94 Z1138 94),(R Z4696 u120 120),(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨Z2166,Z6638,Z2166,Z2166⟩,⟨(R u121 Z2975 121),Z7283,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z603,Z4212,Z603,Z603⟩,⟨(R u27 Z1365 27),(R Z5053 u120 120),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2329,Z6864,Z2329,Z2329⟩,⟨(R Z3205 u118 118),(R (R Z7446 u34 34) u98 98),(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨Z757,Z4368,Z757,Z757⟩,⟨(R u94 Z1541 94),Z5405,(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨Z2595,Z6964,Z2595,Z2595⟩,⟨Z3372,(R Z7615 u118 118),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3716,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1005,(R Z4594 u112 112),Z1005,Z1005⟩,⟨(R u101 Z1895 101),(R (R Z6063 u34 34) u98 98),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R Z2856 u120 120),Z7184,(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨Z462,(R Z4094 u112 112),Z462,Z462⟩,⟨Z1198,Z4904,Z1198,Z1198⟩,⟨Z2214,(R (R Z6738 u34 34) u98 98),Z2214,Z2214⟩,⟨Z3052,Z7320,Z3052,Z3052⟩⟩,⟨⟨(R (R Z643 u5 5) u45 45),Z4252,(R (R Z643 u5 5) u45 45),(R (R Z643 u5 5) u45 45)⟩,⟨(R u91 Z1393 91),(R Z5095 u112 112),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2388,Z6894,Z2388,Z2388⟩,⟨Z3262,(R Z7483 u118 118),Z3262,Z3262⟩⟩,⟨⟨Z787,Z4414,Z787,Z787⟩,⟨(R u27 Z1566 27),(R Z5492 u112 112),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2642,(R (R Z6996 u34 34) u98 98),Z2642,Z2642⟩,⟨Z3433,(R (R Z7651 u34 34) u98 98),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3510,(R (R Z7748 u34 34) u98 98),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨(R u1 Z842 1),Z4466,(R u1 Z842 1),(R u1 Z842 1)⟩,⟨(R Z1629 u30 30),(R Z5748 u120 120),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨Z2665,(R Z7034 u118 118),Z2665,Z2665⟩⟩,⟨⟨(R u101 (R u65 Z239 65) 101),Z3825,(R u101 (R u65 Z239 65) 101),(R u101 (R u65 Z239 65) 101)⟩,⟨(R (R Z1065 u5 5) u53 53),(R Z4636 u120 120),(R (R Z1065 u5 5) u53 53),(R (R Z1065 u5 5) u53 53)⟩,⟨(R u101 Z1999 101),(R (R Z6412 u34 34) u98 98),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u57 Z2925 57),(R (R Z7217 u34 34) u98 98),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z511,Z4140,Z511,Z511⟩,⟨Z1232,Z4960,Z1232,Z1232⟩,⟨Z2240,Z6792,Z2240,Z2240⟩,⟨(R u57 Z3106 57),(R Z7380 u118 118),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R Z696 u30 30),Z4304,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u91 Z1429 91),Z5225,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2447,(R (R Z6922 u34 34) u98 98),Z2447,Z2447⟩,⟨Z3282,Z7547,Z3282,Z3282⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3570,(R (R Z7764 u34 34) u98 98),(R u65 Z34 65)⟩,⟨Z916,Z4510,Z916,Z916⟩,⟨Z1765,(R Z5799 u112 112),Z1765,Z1765⟩,⟨(R Z2699 u120 120),Z7088,(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨(R u72 Z381 72),Z3876,(R u72 Z381 72),(R u72 Z381 72)⟩,⟨Z1105,(R Z4670 u112 112),Z1105,Z1105⟩,⟨Z2140,(R (R Z6552 u34 34) u98 98),Z2140,Z2140⟩,⟨(R u57 Z2947 57),(R (R Z7255 u34 34) u98 98),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z578,Z4180,Z578,Z578⟩,⟨(R Z1328 u30 30),Z5018,(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨(R Z2272 u112 112),Z6823,(R Z2272 u112 112),(R Z2272 u112 112)⟩,⟨(R Z3180 u30 30),(R Z7408 u118 118),(R Z3180 u30 30),(R Z3180 u30 30)⟩⟩,⟨⟨(R u94 Z716 94),(R Z4342 u112 112),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u94 Z1529 94),(R Z5366 u112 112),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨Z2552,(R Z6943 u118 118),Z2552,Z2552⟩,⟨Z3326,(R Z7575 u118 118),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3619,(R Z7831 u118 118),(R u1 Z91 1)⟩,⟨(R u91 Z967 91),Z4548,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u104 Z1849 104),(R Z5871 u120 120),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨Z2815,(R (R Z7136 u34 34) u98 98),Z2815,Z2815⟩⟩,⟨⟨(R u1 Z408 1),Z4066,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1152,(R Z4710 u120 120),Z1152,Z1152⟩,⟨Z2170,Z6714,Z2170,Z2170⟩,⟨(R u121 Z2979 121),Z7292,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z607,(R Z4226 u112 112),Z607,Z607⟩,⟨(R u91 Z1380 91),(R Z5066 u112 112),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2348,Z6870,Z2348,Z2348⟩,⟨Z3234,(R (R (R Z7450 u34 34) u98 98) u118 118),Z3234,Z3234⟩⟩,⟨⟨Z771,Z4382,Z771,Z771⟩,⟨(R u94 Z1545 94),(R Z5413 u120 120),(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨Z2604,(R (R Z6972 u34 34) u98 98),Z2604,Z2604⟩,⟨Z3378,Z7621,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z161,Z3752,Z161,Z161⟩,⟨Z1016,Z4602,Z1016,Z1016⟩,⟨(R u101 Z1899 101),Z6082,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2863,Z7189,Z2863,Z2863⟩⟩,⟨⟨Z478,Z4102,Z478,Z478⟩,⟨Z1202,Z4912,Z1202,Z1202⟩,⟨Z2221,(R (R Z6754 u34 34) u98 98),Z2221,Z2221⟩,⟨Z3075,Z7330,Z3075,Z3075⟩⟩,⟨⟨Z668,Z4260,Z668,Z668⟩,⟨(R u27 Z1397 27),Z5106,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R (R Z2404 u39 39) u45 45),Z6901,(R (R Z2404 u39 39) u45 45),(R (R Z2404 u39 39) u45 45)⟩,⟨Z3266,Z7495,Z3266,Z3266⟩⟩,⟨⟨Z796,Z4428,Z796,Z796⟩,⟨(R u91 Z1584 91),(R Z5505 u120 120),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2647,(R (R Z7000 u34 34) u98 98),Z2647,Z2647⟩,⟨Z3443,Z7669,Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3521,(R (R Z7752 u34 34) u98 98),(R u65 Z22 65)⟩,⟨(R u65 Z866 65),Z4474,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u94 Z1635 94),Z5753,(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨Z2677,Z7049,Z2677,Z2677⟩⟩,⟨⟨(R u72 Z287 72),Z3833,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1072,Z4644,Z1072,Z1072⟩,⟨Z2064,Z6469,Z2064,Z2064⟩,⟨(R u121 Z2932 121),Z7225,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u91 Z541 91),Z4154,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u72 Z1241 72),Z4965,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨Z2251,Z6800,Z2251,Z2251⟩,⟨(R u121 Z3136 121),Z7387,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z702,Z4314,Z702,Z702⟩,⟨Z1461,(R Z5261 u112 112),Z1461,Z1461⟩,⟨(R Z2460 u40 40),Z6927,(R Z2460 u40 40),(R Z2460 u40 40)⟩,⟨Z3294,Z7553,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3577,(R (R Z7768 u34 34) u98 98),(R u1 Z38 1)⟩,⟨Z927,Z4522,Z927,Z927⟩,⟨Z1799,(R (R Z5848 u112 112) u120 120),Z1799,Z1799⟩,⟨(R u101 Z2745 101),Z7111,(R u101 Z2745 101),(R u101 Z2745 101)⟩⟩,⟨⟨(R u104 (R u72 Z386 72) 104),Z3882,(R u104 (R u72 Z386 72) 104),(R u104 (R u72 Z386 72) 104)⟩,⟨Z1114,(R Z4678 u120 120),Z1114,Z1114⟩,⟨Z2147,(R (R (R Z6558 u34 34) u98 98) u118 118),Z2147,Z2147⟩,⟨(R u57 Z2951 57),Z7273,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z588,Z4190,Z588,Z588⟩,⟨(R Z1332 u30 30),(R Z5029 u112 112),(R Z1332 u30 30),(R Z1332 u30 30)⟩,⟨(R u101 Z2307 101),(R (R Z6843 u34 34) u98 98),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R Z3184 u30 30),(R Z7420 u118 118),(R Z3184 u30 30),(R Z3184 u30 30)⟩⟩,⟨⟨Z726,Z4352,Z726,Z726⟩,⟨(R u94 Z1533 94),(R Z5375 u112 112),(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨Z2571,(R (R Z6949 u34 34) u98 98),Z2571,Z2571⟩,⟨Z3339,(R (R Z7592 u34 34) u98 98),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3645,(R Z7840 u118 118),(R u1 Z101 1)⟩,⟨(R u91 Z979 91),(R Z4562 u112 112),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1853,Z6002,Z1853,Z1853⟩,⟨(R (R Z2830 u39 39) u53 53),Z7162,(R (R Z2830 u39 39) u53 53),(R (R Z2830 u39 39) u53 53)⟩⟩,⟨⟨(R u65 Z434 65),Z4074,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1176,(R Z4718 u120 120),Z1176,Z1176⟩,⟨Z2193,Z6719,Z2193,Z2193⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7301,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z614,Z4234,Z614,Z614⟩,⟨(R u91 Z1384 91),Z5073,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2365,(R Z6878 u118 118),Z2365,Z2365⟩,⟨Z3240,(R Z7458 u118 118),Z3240,Z3240⟩⟩,⟨⟨Z775,(R Z4396 u112 112),Z775,Z775⟩,⟨(R u94 Z1549 94),(R Z5460 u120 120),(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨Z2620,Z6977,Z2620,Z2620⟩,⟨Z3386,Z7632,Z3386,Z3386⟩⟩⟩,⟨⟨⟨Z165,Z3758,Z165,Z165⟩,⟨Z1030,Z4610,Z1030,Z1030⟩,⟨(R (R u101 Z1904 101) u102 102),(R (R Z6194 u34 34) u98 98),(R (R u101 Z1904 101) u102 102),(R (R u101 Z1904 101) u102 102)⟩,⟨Z2870,Z7195,Z2870,Z2870⟩⟩,⟨⟨Z489,Z4110,Z489,Z489⟩,⟨Z1208,Z4922,Z1208,Z1208⟩,⟨Z2226,Z6760,Z2226,Z2226⟩,⟨Z3090,Z7337,Z3090,Z3090⟩⟩,⟨⟨Z672,Z4270,Z672,Z672⟩,⟨(R u27 Z1401 27),(R Z5141 u112 112),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2427,Z6905,Z2427,Z2427⟩,⟨Z3270,(R (R Z7502 u34 34) u98 98),Z3270,Z3270⟩⟩,⟨⟨(R Z802 u8 8),Z4438,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u91 Z1591 91),(R Z5544 u112 112),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2651,Z7016,Z2651,Z2651⟩,⟨Z3454,Z7674,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3547,(R (R (R Z7756 u34 34) u98 98) u118 118),(R u65 Z26 65)⟩,⟨Z894,(R Z4488 u112 112),Z894,Z894⟩,⟨(R u94 Z1646 94),Z5765,(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨Z2687,Z7061,Z2687,Z2687⟩⟩,⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),Z3859,(R (R (R Z322 u5 5) u8 8) u39 39),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨Z1093,(R Z4652 u112 112),Z1093,Z1093⟩,⟨(R u121 Z2100 121),(R (R Z6536 u34 34) u98 98),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2938 121),Z7232,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u91 Z550 91),(R Z4164 u112 112),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z4975 u120 120),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2258,(R (R Z6808 u34 34) u98 98),Z2258,Z2258⟩,⟨(R u121 Z3143 121),(R Z7396 u118 118),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z706,Z4322,Z706,Z706⟩,⟨(R u94 Z1475 94),(R Z5295 u112 112),(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨(R u121 Z2516 121),Z6932,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨(R Z3312 u120 120),Z7559,(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3595,(R Z7820 u118 118),(R u65 Z63 65)⟩,⟨Z933,Z4530,Z933,Z933⟩,⟨Z1813,(R Z5852 u112 112),Z1813,Z1813⟩,⟨Z2766,(R Z7115 u118 118),Z2766,Z2766⟩⟩,⟨⟨(R u104 (R u72 Z394 72) 104),Z4050,(R u104 (R u72 Z394 72) 104),(R u104 (R u72 Z394 72) 104)⟩,⟨Z1127,Z4686,Z1127,Z1127⟩,⟨Z2159,(R (R Z6564 u34 34) u98 98),Z2159,Z2159⟩,⟨(R u57 Z2955 57),Z7277,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z592,Z4198,Z592,Z592⟩,⟨(R u94 Z1350 94),(R Z5039 u112 112),(R u94 Z1350 94),(R u94 Z1350 94)⟩,⟨(R u101 Z2316 101),(R (R Z6847 u34 34) u98 98),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3196,Z7428,Z3196,Z3196⟩⟩,⟨⟨Z739,Z4360,Z739,Z739⟩,⟨(R u94 Z1537 94),(R Z5401 u112 112),(R u94 Z1537 94),(R u94 Z1537 94)⟩,⟨(R Z2591 u98 98),(R Z6956 u118 118),(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨Z3353,(R (R Z7596 u34 34) u98 98),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3707,(R Z7852 u118 118),(R u65 Z118 65)⟩,⟨Z989,Z4578,Z989,Z989⟩,⟨(R u104 Z1863 104),Z6038,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2852,Z7176,Z2852,Z2852⟩⟩,⟨⟨(R u65 Z447 65),Z4086,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1194,Z4726,Z1194,Z1194⟩,⟨Z2201,Z6726,Z2201,Z2201⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7313,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z618,Z4242,Z618,Z618⟩,⟨(R u91 Z1389 91),Z5082,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R (R Z2379 u102 102) u112 112),Z6884,(R (R Z2379 u102 102) u112 112),(R (R Z2379 u102 102) u112 112)⟩,⟨Z3257,(R Z7471 u118 118),Z3257,Z3257⟩⟩,⟨⟨Z780,(R Z4406 u120 120),Z780,Z780⟩,⟨(R u27 Z1558 27),(R Z5481 u112 112),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2632,Z6981,Z2632,Z2632⟩,⟨Z3413,(R (R Z7647 u34 34) u98 98),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u72 Z184 72),Z3776,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z1038,Z4618,Z1038,Z1038⟩,⟨(R u104 (R u101 Z1985 101) 104),(R (R Z6256 u34 34) u98 98),(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,⟨(R Z2883 u40 40),(R Z7199 u118 118),(R Z2883 u40 40),(R Z2883 u40 40)⟩⟩,⟨⟨Z500,Z4122,Z500,Z500⟩,⟨Z1216,(R Z4933 u120 120),Z1216,Z1216⟩,⟨Z2230,Z6773,Z2230,Z2230⟩,⟨Z3097,(R (R Z7356 u34 34) u98 98),Z3097,Z3097⟩⟩,⟨⟨Z678,(R Z4286 u112 112),Z678,Z678⟩,⟨(R u91 Z1421 91),Z5194,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2432 u112 112),Z6911,(R Z2432 u112 112),(R Z2432 u112 112)⟩,⟨Z3274,(R (R Z7524 u34 34) u98 98),Z3274,Z3274⟩⟩,⟨⟨Z809,Z4448,Z809,Z809⟩,⟨(R u91 Z1598 91),(R Z5569 u112 112),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2656,Z7020,Z2656,Z2656⟩,⟨Z3470,Z7683,Z3470,Z3470⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3491,(R (R (R Z7738 u34 34) u98 98) u118 118),(R u1 Z9 1)⟩,⟨(R Z826 u112 112),Z4460,(R Z826 u112 112),(R Z826 u112 112)⟩,⟨Z1626,(R Z5736 u112 112),Z1626,Z1626⟩,⟨Z2662,Z7027,Z2662,Z2662⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3811,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1044,Z4630,Z1044,Z1044⟩,⟨(R u101 Z1996 101),(R (R Z6364 u34 34) u98 98),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u57 Z2916 57),Z7209,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z508,Z4132,Z508,Z508⟩,⟨(R Z1226 u8 8),Z4955,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z2235,Z6784,Z2235,Z2235⟩,⟨Z3102,(R (R Z7361 u34 34) u98 98),Z3102,Z3102⟩⟩,⟨⟨Z689,(R Z4298 u120 120),Z689,Z689⟩,⟨(R u91 Z1426 91),Z5214,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2439,Z6916,Z2439,Z2439⟩,⟨Z3279,(R (R Z7529 u34 34) u98 98),Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3566,(R (R Z7761 u34 34) u98 98),(R u65 Z31 65)⟩,⟨Z906,Z4502,Z906,Z906⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5789 u112 112),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R Z2695 u120 120),Z7078,(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨(R u72 Z334 72),Z3868,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1099,(R Z4664 u112 112),Z1099,Z1099⟩,⟨Z2130,(R (R Z6545 u34 34) u98 98),Z2130,Z2130⟩,⟨(R u121 Z2944 121),(R (R Z7252 u34 34) u98 98),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z560,(R Z4174 u120 120),Z560,Z560⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5008 u120 120),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2269,Z6816,Z2269,Z2269⟩,⟨Z3158,Z7404,Z3158,Z3158⟩⟩,⟨⟨(R u94 Z713 94),Z4334,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨Z1499,Z5341,Z1499,Z1499⟩,⟨Z2537,Z6939,Z2537,Z2537⟩,⟨Z3320,Z7571,Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z88,Z3616,(R Z7827 u118 118),Z88⟩,⟨(R u27 Z941 27),Z4542,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1827,(R Z5865 u120 120),Z1827,Z1827⟩,⟨Z2806,(R (R Z7133 u34 34) u98 98),Z2806,Z2806⟩⟩,⟨⟨(R u104 (R u72 Z399 72) 104),Z4060,(R u104 (R u72 Z399 72) 104),(R u104 (R u72 Z399 72) 104)⟩,⟨(R Z1144 u118 118),Z4700,(R Z1144 u118 118),(R Z1144 u118 118)⟩,⟨(R Z2167 u98 98),Z6647,(R Z2167 u98 98),(R Z2167 u98 98)⟩,⟨(R u121 Z2976 121),Z7285,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z604,Z4218,Z604,Z604⟩,⟨(R u27 Z1377 27),Z5057,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2341,Z6865,Z2341,Z2341⟩,⟨Z3211,(R (R Z7447 u34 34) u98 98),Z3211,Z3211⟩⟩,⟨⟨Z760,Z4372,Z760,Z760⟩,⟨(R u94 Z1542 94),(R Z5408 u120 120),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨Z2597,Z6965,Z2597,Z2597⟩,⟨Z3373,Z7616,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3719,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1008,(R Z4596 u112 112),Z1008,Z1008⟩,⟨(R u101 Z1896 101),(R (R Z6064 u34 34) u98 98),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R Z2857 u120 120),(R Z7185 u118 118),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨Z471,(R Z4096 u112 112),Z471,Z471⟩,⟨Z1199,Z4906,Z1199,Z1199⟩,⟨Z2217,Z6748,Z2217,Z2217⟩,⟨Z3069,(R (R Z7322 u34 34) u98 98),Z3069,Z3069⟩⟩,⟨⟨(R (R Z644 u5 5) u45 45),Z4254,(R (R Z644 u5 5) u45 45),(R (R Z644 u5 5) u45 45)⟩,⟨Z1394,(R Z5098 u120 120),Z1394,Z1394⟩,⟨Z2389,Z6896,Z2389,Z2389⟩,⟨Z3263,Z7489,Z3263,Z3263⟩⟩,⟨⟨Z789,Z4416,Z789,Z789⟩,⟨(R u27 Z1571 27),(R Z5493 u112 112),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2644,(R (R Z6997 u34 34) u98 98),Z2644,Z2644⟩,⟨Z3434,(R Z7657 u118 118),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3512,(R (R Z7749 u34 34) u98 98),(R u65 Z19 65)⟩,⟨(R u1 Z849 1),Z4468,(R u1 Z849 1),(R u1 Z849 1)⟩,⟨(R Z1630 u30 30),(R Z5749 u120 120),(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨Z2666,(R Z7035 u118 118),Z2666,Z2666⟩⟩,⟨⟨Z247,Z3828,Z247,Z247⟩,⟨(R (R Z1066 u5 5) u53 53),Z4638,(R (R Z1066 u5 5) u53 53),(R (R Z1066 u5 5) u53 53)⟩,⟨(R u101 Z2000 101),Z6423,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u57 Z2929 57),Z7220,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z512,Z4142,Z512,Z512⟩,⟨(R u72 Z1233 72),(R Z4962 u120 120),(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨Z2241,Z6793,Z2241,Z2241⟩,⟨(R u57 Z3112 57),Z7382,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z698,Z4306,Z698,Z698⟩,⟨(R u91 Z1430 91),Z5226,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2448,Z6923,Z2448,Z2448⟩,⟨Z3283,(R Z7549 u118 118),Z3283,Z3283⟩⟩⟩,⟨⟨⟨Z35,Z3572,(R (R Z7765 u34 34) u98 98),Z35⟩,⟨Z920,Z4514,Z920,Z920⟩,⟨Z1773,(R (R Z5819 u112 112) u120 120),Z1773,Z1773⟩,⟨(R u101 Z2738 101),(R (R Z7097 u34 34) u98 98),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u72 Z382 72),Z3879,(R u72 Z382 72),(R u72 Z382 72)⟩,⟨Z1107,(R Z4672 u112 112),Z1107,Z1107⟩,⟨(R Z2141 u34 34),(R (R Z6553 u34 34) u98 98),(R Z2141 u34 34),(R Z2141 u34 34)⟩,⟨(R u57 Z2948 57),(R (R Z7256 u34 34) u98 98),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z580,Z4182,Z580,Z580⟩,⟨(R Z1329 u30 30),(R Z5022 u112 112),(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨(R Z2274 u112 112),(R (R Z6839 u34 34) u98 98),(R Z2274 u112 112),(R Z2274 u112 112)⟩,⟨(R Z3181 u30 30),Z7411,(R Z3181 u30 30),(R Z3181 u30 30)⟩⟩,⟨⟨(R u94 Z717 94),(R Z4344 u112 112),(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u94 Z1530 94),(R Z5369 u120 120),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨Z2554,Z6945,Z2554,Z2554⟩,⟨Z3331,(R (R Z7588 u34 34) u98 98),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3620,Z7833,(R u1 Z92 1)⟩,⟨(R u91 Z971 91),Z4550,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u104 Z1850 104),Z5963,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2824,Z7152,Z2824,Z2824⟩⟩,⟨⟨(R u1 Z411 1),Z4068,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1158,(R Z4712 u120 120),Z1158,Z1158⟩,⟨Z2175,Z6715,Z2175,Z2175⟩,⟨(R u121 Z2980 121),Z7293,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z609,(R Z4228 u112 112),Z609,Z609⟩,⟨(R u91 Z1381 91),Z5067,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u38 Z2349 38),(R Z6871 u118 118),(R u38 Z2349 38),(R u38 Z2349 38)⟩,⟨Z3236,(R (R Z7451 u34 34) u98 98),Z3236,Z3236⟩⟩,⟨⟨Z772,Z4386,Z772,Z772⟩,⟨(R u94 Z1546 94),(R Z5414 u120 120),(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨Z2606,Z6973,Z2606,Z2606⟩,⟨Z3382,Z7625,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3754,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1025,Z4604,Z1025,Z1025⟩,⟨(R u101 Z1901 101),Z6100,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2864,Z7190,Z2864,Z2864⟩⟩,⟨⟨Z480,Z4104,Z480,Z480⟩,⟨Z1203,(R Z4914 u112 112),Z1203,Z1203⟩,⟨Z2222,Z6757,Z2222,Z2222⟩,⟨Z3076,Z7331,Z3076,Z3076⟩⟩,⟨⟨Z669,Z4262,Z669,Z669⟩,⟨(R u27 Z1398 27),(R Z5108 u112 112),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R (R Z2406 u39 39) u45 45),Z6902,(R (R Z2406 u39 39) u45 45),(R (R Z2406 u39 39) u45 45)⟩,⟨Z3267,(R Z7498 u118 118),Z3267,Z3267⟩⟩,⟨⟨(R Z798 u8 8),Z4430,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u91 Z1585 91),Z5507,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2648,Z7002,Z2648,Z2648⟩,⟨Z3445,(R Z7670 u118 118),Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3524,(R (R Z7753 u34 34) u98 98),(R u65 Z23 65)⟩,⟨(R u65 Z875 65),Z4478,(R u65 Z875 65),(R u65 Z875 65)⟩,⟨Z1641,(R Z5754 u112 112),Z1641,Z1641⟩,⟨Z2681,Z7052,Z2681,Z2681⟩⟩,⟨⟨(R Z298 u102 102),Z3835,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1086,Z4646,Z1086,Z1086⟩,⟨(R u57 Z2067 57),Z6471,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2933 121),Z7226,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u91 Z544 91),Z4156,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u72 Z1244 72),Z4968,(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨Z2252,Z6802,Z2252,Z2252⟩,⟨(R u121 Z3137 121),(R Z7389 u118 118),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u94 Z703 94),Z4316,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨Z1467,(R Z5264 u120 120),Z1467,Z1467⟩,⟨(R Z2461 u40 40),Z6928,(R Z2461 u40 40),(R Z2461 u40 40)⟩,⟨Z3297,Z7555,Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3589,Z7777,(R u1 Z40 1)⟩,⟨Z930,Z4524,Z930,Z930⟩,⟨Z1800,(R (R Z5849 u112 112) u120 120),Z1800,Z1800⟩,⟨(R u101 Z2746 101),Z7112,(R u101 Z2746 101),(R u101 Z2746 101)⟩⟩,⟨⟨(R u104 (R u72 Z388 72) 104),Z3883,(R u104 (R u72 Z388 72) 104),(R u104 (R u72 Z388 72) 104)⟩,⟨Z1122,(R Z4680 u120 120),Z1122,Z1122⟩,⟨Z2150,(R (R (R Z6560 u34 34) u98 98) u118 118),Z2150,Z2150⟩,⟨(R u57 Z2952 57),Z7274,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z589,Z4192,Z589,Z589⟩,⟨(R u94 Z1344 94),Z5033,(R u94 Z1344 94),(R u94 Z1344 94)⟩,⟨(R u101 Z2310 101),(R (R Z6844 u34 34) u98 98),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3187,(R (R Z7424 u34 34) u98 98),Z3187,Z3187⟩⟩,⟨⟨Z728,(R Z4354 u120 120),Z728,Z728⟩,⟨(R u94 Z1534 94),(R Z5383 u112 112),(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨Z2582,Z6950,Z2582,Z2582⟩,⟨Z3341,(R (R Z7593 u34 34) u98 98),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3647,(R Z7841 u118 118),(R u65 Z115 65)⟩,⟨(R u91 Z980 91),Z4566,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1854,Z6004,Z1854,Z1854⟩,⟨Z2843,(R Z7171 u118 118),Z2843,Z2843⟩⟩,⟨⟨(R u65 Z437 65),Z4078,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1186,(R Z4720 u120 120),Z1186,Z1186⟩,⟨Z2197,(R (R Z6721 u34 34) u98 98),Z2197,Z2197⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7304 u118 118),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z615,Z4236,Z615,Z615⟩,⟨(R u91 Z1385 91),Z5074,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2374,(R Z6881 u118 118),Z2374,Z2374⟩,⟨Z3245,Z7468,Z3245,Z3245⟩⟩,⟨⟨Z776,Z4398,Z776,Z776⟩,⟨(R u94 Z1550 94),(R Z5474 u112 112),(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨Z2621,Z6978,Z2621,Z2621⟩,⟨Z3388,(R (R Z7643 u34 34) u98 98),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3762,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1031,Z4612,Z1031,Z1031⟩,⟨(R u38 (R u37 Z1913 37) 38),(R (R Z6196 u34 34) u98 98),(R u38 (R u37 Z1913 37) 38),(R u38 (R u37 Z1913 37) 38)⟩,⟨Z2872,Z7196,Z2872,Z2872⟩⟩,⟨⟨Z496,Z4112,Z496,Z496⟩,⟨Z1210,Z4926,Z1210,Z1210⟩,⟨Z2227,Z6762,Z2227,Z2227⟩,⟨Z3092,Z7338,Z3092,Z3092⟩⟩,⟨⟨Z673,Z4272,Z673,Z673⟩,⟨(R u27 Z1402 27),(R Z5144 u120 120),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R Z2429 u112 112),(R (R Z6907 u34 34) u98 98),(R Z2429 u112 112),(R Z2429 u112 112)⟩,⟨Z3271,Z7506,Z3271,Z3271⟩⟩,⟨⟨(R Z803 u8 8),Z4440,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u91 Z1592 91),(R Z5552 u112 112),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2652,Z7017,Z2652,Z2652⟩,⟨Z3456,(R Z7675 u118 118),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3550,(R (R Z7757 u34 34) u98 98),(R u65 Z27 65)⟩,⟨Z896,Z4490,Z896,Z896⟩,⟨(R u94 Z1647 94),(R Z5769 u112 112),(R u94 Z1647 94),(R u94 Z1647 94)⟩,⟨Z2688,Z7062,Z2688,Z2688⟩⟩,⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),Z3860,(R (R (R Z323 u5 5) u8 8) u39 39),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨Z1094,(R Z4656 u112 112),Z1094,Z1094⟩,⟨(R u121 Z2102 121),(R (R Z6541 u34 34) u98 98),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2939 121),Z7233,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u91 Z554 91),Z4166,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z4984 u112 112),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2259,Z6811,Z2259,Z2259⟩,⟨(R u121 Z3144 121),Z7397,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u94 Z707 94),Z4324,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u94 Z1476 94),Z5316,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R u121 Z2519 121),Z6933,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨(R (R Z3314 u112 112) u120 120),(R Z7564 u118 118),(R (R Z3314 u112 112) u120 120),(R (R Z3314 u112 112) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3596,Z7821,(R u65 Z64 65)⟩,⟨Z934,Z4532,Z934,Z934⟩,⟨Z1814,(R Z5853 u120 120),Z1814,Z1814⟩,⟨Z2768,(R (R Z7128 u34 34) u98 98),Z2768,Z2768⟩⟩,⟨⟨(R u104 (R u72 Z395 72) 104),Z4052,(R u104 (R u72 Z395 72) 104),(R u104 (R u72 Z395 72) 104)⟩,⟨(R u94 Z1129 94),Z4688,(R u94 Z1129 94),(R u94 Z1129 94)⟩,⟨Z2162,(R (R Z6566 u34 34) u98 98),Z2162,Z2162⟩,⟨(R u57 Z2956 57),Z7279,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z593,Z4202,Z593,Z593⟩,⟨(R u94 Z1351 94),(R Z5043 u120 120),(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨(R u101 Z2317 101),Z6849,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u94 Z3197 94),Z7429,(R u94 Z3197 94),(R u94 Z3197 94)⟩⟩,⟨⟨Z747,Z4362,Z747,Z747⟩,⟨(R u94 Z1538 94),(R Z5402 u112 112),(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨(R (R Z2592 u98 98) u118 118),Z6958,(R (R Z2592 u98 98) u118 118),(R (R Z2592 u98 98) u118 118)⟩,⟨Z3355,(R Z7602 u118 118),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3708,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z999,Z4582,Z999,Z999⟩,⟨Z1864,Z6050,Z1864,Z1864⟩,⟨(R Z2853 u120 120),(R (R Z7178 u34 34) u98 98),(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨(R u65 Z450 65),Z4088,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1195,Z4728,Z1195,Z1195⟩,⟨Z2203,Z6727,Z2203,Z2203⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7314,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z621,Z4246,Z621,Z621⟩,⟨(R u91 Z1390 91),(R Z5084 u120 120),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2380 u102 102),Z6889,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3258,Z7472,Z3258,Z3258⟩⟩,⟨⟨Z781,(R Z4408 u120 120),Z781,Z781⟩,⟨(R u27 Z1559 27),Z5487,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2633,(R (R Z6992 u34 34) u98 98),Z2633,Z2633⟩,⟨Z3415,(R (R Z7648 u34 34) u98 98),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u72 Z185 72),Z3778,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1039,(R Z4622 u112 112),Z1039,Z1039⟩,⟨(R u104 (R u101 Z1986 101) 104),Z6267,(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨(R Z2884 u40 40),Z7200,(R Z2884 u40 40),(R Z2884 u40 40)⟩⟩,⟨⟨Z501,Z4124,Z501,Z501⟩,⟨Z1219,Z4943,Z1219,Z1219⟩,⟨Z2231,Z6777,Z2231,Z2231⟩,⟨Z3098,(R (R Z7357 u34 34) u98 98),Z3098,Z3098⟩⟩,⟨⟨Z680,(R Z4288 u112 112),Z680,Z680⟩,⟨(R u91 Z1422 91),Z5195,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2433 u112 112),Z6912,(R Z2433 u112 112),(R Z2433 u112 112)⟩,⟨Z3275,(R (R Z7525 u34 34) u98 98),Z3275,Z3275⟩⟩,⟨⟨(R u72 Z811 72),Z4452,(R u72 Z811 72),(R u72 Z811 72)⟩,⟨Z1606,(R Z5570 u112 112),Z1606,Z1606⟩,⟨Z2657,Z7021,Z2657,Z2657⟩,⟨Z3471,(R (R Z7734 u34 34) u98 98),Z3471,Z3471⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30243 ok30243)
