import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s20817 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9150593969139103825978) (lf 57349) (lf 57349)) (node (lf 26940786647049) (lf 1071941381091704844) (lf 26940786647049) (lf 26940786647049)) (node (lf 1761367) (lf 103359462211626) (lf 1761367) (lf 1761367)) (lf 115457138711704186634747966)) (node (node (lf 86871083442310) (lf 108859637678092) (lf 86871083442310) (lf 86871083442310)) (node (lf 1071953480082833550) (lf 140746078945292) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 53332689952801) (lf 999907975236288582) (lf 53332689952801) (lf 53332689952801)) (lf 3244315)) (node (node (lf 88520954929289) (lf 639585914816921608) (lf 88520954929289) (lf 88520954929289)) (node (lf 12953526453) (lf 891794097328144404) (lf 12953526453) (lf 12953526453)) (lf 9150666052579048063144) (lf 3309935)) (node (node (lf 122606352326811) (lf 74772159741960) (lf 122606352326811) (lf 122606352326811)) (node (lf 106115691421857) (lf 792721502595579936) (lf 106115691421857) (lf 106115691421857)) (lf 2007251) (lf 8264952076524132401176))) (node (node (node (lf 89070240841860) (lf 9298276022413756923988) (lf 89070240841860) (lf 89070240841860)) (node (lf 128105521225897) (lf 846766893925957644) (lf 128105521225897) (lf 128105521225897)) (node (lf 991319) (lf 140746078945322) (lf 991319) (lf 991319)) (lf 70927023841401)) (node (node (lf 10134659219) (lf 98415821029390) (lf 10134659219) (lf 10134659219)) (node (lf 1080969475564830864) (lf 6493992582353198022670) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 140752589668512) (lf 140746079043664) (lf 140752589668512) (lf 140752589668512)) (lf 3506479)) (node (node (lf 102815008776339) (lf 5460875831733246869512) (lf 102815008776339) (lf 102815008776339)) (node (lf 138001528610971) (lf 6936696432321592819738) (lf 138001528610971) (lf 138001528610971)) (lf 62129856929839) (lf 3539325)) (node (node (lf 35736342749213) (lf 8781496930589865377800) (lf 35736342749213) (lf 35736342749213)) (node (lf 581699) (lf 1044923081728786464) (lf 581699) (lf 581699)) (lf 16980582645) (lf 9371657643955939688476))) (node (node (node (lf 4764852231) (lf 806222407751811080) (lf 4764852231) (lf 4764852231)) (node (lf 4093992973) (lf 7248101388) (lf 4093992973) (lf 4093992973)) (node (lf 6241869851) (lf 8191246178216592326704) (lf 6241869851) (lf 6241869851)) (lf 70926084087873)) (node (node (lf 117108525670547) (lf 98418102239274) (lf 117108525670547) (lf 117108525670547)) (node (lf 101716973625493) (lf 8191246159524894654478) (lf 101716973625493) (lf 101716973625493)) (node (lf 1099005867797004452) (lf 1044957166589247582) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3162443)) (node (node (lf 51131384569883) (lf 666607517815701512) (lf 51131384569883) (lf 51131384569883)) (node (lf 106115557187741) (lf 8191147086930162090010) (lf 106115557187741) (lf 106115557187741)) (lf 1974385) (lf 702645114417414168)) (node (node (lf 123708011454609) (lf 1152996279988355080) (lf 123708011454609) (lf 123708011454609)) (node (lf 7047012361) (lf 792723701618835492) (lf 7047012361) (lf 7047012361)) (lf 8658034793) (lf 9298275991627431346204))) (node (node (node (lf 6198790635083801870468) (lf 135798813720584) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 61026184060943) (lf 1044938474622779404) (lf 61026184060943) (lf 61026184060943)) (node (lf 105785658228184424395685918) (lf 1044931877821808688) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3260685)) (node (node (lf 14429659287) (lf 1044933531652653104) (lf 14429659287) (lf 14429659287)) (node (lf 1466535) (lf 738671709997269012) (lf 1466535) (lf 1466535)) (lf 7047274537) (lf 3293533)) (node (node (lf 103364831715476) (lf 6493974564656153624584) (lf 103364831715476) (lf 103364831715476)) (node (lf 12819325103) (lf 1071941381092376602) (lf 12819325103) (lf 12819325103)) (lf 70926083956785) (lf 1080969473349779520)) (node (node (lf 1026919682362613922) (lf 846758097832804364) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 5302181903) (lf 90167201988644) (lf 5302181903) (lf 5302181903)) (lf 2072701) (lf 9298167911833444024360)))) (node (node (node (node (lf 90119) (lf 9150593972437638709312) (lf 90119) (lf 90119)) (node (lf 97318121824421) (lf 792721498568917004) (lf 97318121824421) (lf 97318121824421)) (node (lf 122609976533143) (lf 1153024867290284074) (lf 122609976533143) (lf 122609976533143)) (lf 141304358985951)) (node (node (lf 88520417992841) (lf 16576643084) (lf 88520417992841) (lf 88520417992841)) (node (lf 1450033) (lf 130849266434060) (lf 1450033) (lf 1450033)) (node (lf 6510321697) (lf 1153030364848586822) (lf 6510321697) (lf 6510321697)) (lf 3440927)) (node (node (lf 101715631349897) (lf 738665108095467528) (lf 101715631349897) (lf 101715631349897)) (node (lf 12953526441) (lf 999880487445594132) (lf 12953526441) (lf 12953526441)) (lf 1117024664621449384) (lf 3539313)) (node (node (lf 122606352326799) (lf 74774038790152) (lf 122606352326799) (lf 122606352326799)) (node (lf 141300197744801) (lf 891800694397911072) (lf 141300197744801) (lf 141300197744801)) (lf 2023635) (lf 8265096191712208519192))) (node (node (node (lf 1409392645) (lf 9150666047623862812768) (lf 1409392645) (lf 1409392645)) (node (lf 8560081976655523119240) (lf 999889283538255884) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8120967253) (lf 130849266434090) (lf 8120967253) (lf 8120967253)) (lf 70927023808609)) (node (node (lf 14161240211) (lf 806234503587856410) (lf 14161240211) (lf 14161240211)) (node (lf 1482931) (lf 891790796242894862) (lf 1482931) (lf 1482931)) (node (lf 126459139874978) (lf 1153043558988234832) (lf 126459139874978) (lf 126459139874978)) (lf 3522869)) (node (node (lf 102265051635858) (lf 6493893499862860808200) (lf 102265051635858) (lf 102265051635858)) (node (lf 1548349) (lf 6493992588950267789338) (lf 1548349) (lf 1548349)) (lf 110620845065368920025317422) (lf 123154966773827)) (node (node (lf 10625756967207516225564) (lf 891787500258377736) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 15302557828) (lf 891802890870800420) (lf 15302557828) (lf 15302557828)) (lf 16980549861) (lf 6862999529118679597084))) (node (node (node (lf 13355786375) (lf 806234502379896840) (lf 13355786375) (lf 13355786375)) (node (lf 3288637453) (lf 891809487940616204) (lf 3288637453) (lf 3288637453)) (node (lf 12839492374438441861148) (lf 96763197915184) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 141303419248833)) (node (node (lf 117110136316053) (lf 16576544810) (lf 117110136316053) (lf 117110136316053)) (node (lf 9002857885867424759972) (lf 8781650056275731136526) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 128108608643271) (lf 1153049056546488424) (lf 128108608643271) (lf 128108608643271)) (lf 3178833)) (node (node (lf 51129505521677) (lf 8781316786604770230280) (lf 51129505521677) (lf 51129505521677)) (node (lf 9298023808194401697948) (lf 846761399589240858) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 62129856946225) (lf 783712106733486108)) (node (node (lf 8265006124671490523280) (lf 738668406630367244) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 860169) (lf 846766897147379748) (lf 860169) (lf 860169)) (lf 1153058410315284712) (lf 8265006123018195828766))) (node (node (node (lf 756688309946753158) (lf 135799618306060) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 61027123585039) (lf 108857020432396) (lf 61027123585039) (lf 61027123585039)) (node (lf 139653010940118) (lf 1153018270220910640) (lf 139653010940118) (lf 139653010940118)) (lf 3211535)) (node (node (lf 14429642887) (lf 135802303381564) (lf 14429642887) (lf 14429642887)) (node (lf 2023615) (lf 81370034814996) (lf 2023615) (lf 2023615)) (lf 8121098345) (lf 3277151)) (node (node (lf 18144022421519) (lf 720650714417987592) (lf 18144022421519) (lf 18144022421519)) (node (lf 17114325167) (lf 738678307067035680) (lf 17114325167) (lf 17114325167)) (lf 132507192074417) (lf 1080989264559079524)) (node (node (lf 1026919682362613892) (lf 1044916484389896204) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1513271053890756686) (lf 1153011673151143972) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 70926889361469) (lf 8265006131814288850990)))) (node (node (node (node (lf 286739) (lf 9298239982621621616704) (lf 286739) (lf 286739)) (node (lf 128104984289447) (lf 87967104499724) (lf 128104984289447) (lf 128104984289447)) (node (lf 1108007568553853078) (lf 1044943972181000234) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 141304358756543)) (node (node (lf 87970662170760) (lf 16576774156) (lf 87970662170760) (lf 87970662170760)) (node (lf 132503030849705) (lf 1071978764487606284) (lf 132503030849705) (lf 132503030849705)) (node (lf 8657838161) (lf 1044943972449714246) (lf 8657838161) (lf 8657838161)) (lf 3277089)) (node (node (lf 828750302635262088) (lf 891787497707765768) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 16711622809) (lf 1153002877057892372) (lf 16711622809) (lf 16711622809)) (lf 7449960491) (lf 3408249)) (node (node (lf 122606218076303) (lf 792708307382304776) (lf 122606218076303) (lf 122606218076303)) (node (lf 141300197728433) (lf 87968178634784) (lf 141300197728433) (lf 141300197728433)) (lf 1859795) (lf 8855446045267516456984))) (node (node (node (lf 1122437) (lf 9372063005305799114848) (lf 1122437) (lf 1122437)) (node (lf 90068884532267569981440010) (lf 1153011673150554124) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 991329) (lf 127550597431338) (lf 991329) (lf 991329)) (lf 70927023611969)) (node (node (lf 83417800140907063963435012) (lf 87966299349024) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1482805) (lf 78072573673486) (lf 1482805) (lf 1482805)) (node (lf 13134604257418583777316) (lf 130849266565200) (lf 13134604257418583777316) (lf 13134604257418583777316)) (lf 3522875)) (node (node (lf 18143888236557) (lf 8781289765007005958152) (lf 18143888236557) (lf 18143888236557)) (node (lf 4094124085) (lf 891797393312661530) (lf 4094124085) (lf 4094124085)) (lf 140203907735783) (lf 1008889885857701912)) (node (node (lf 123705863954585) (lf 74774039101448) (lf 123705863954585) (lf 123705863954585)) (node (lf 14362927238) (lf 1044925280483098660) (lf 14362927238) (lf 14362927238)) (lf 16443416757) (lf 9150449837458353291292))) (node (node (node (lf 13355901063) (lf 1112485874110955528) (lf 13355901063) (lf 13355901063)) (node (lf 7315267597) (lf 1044931877552914444) (lf 7315267597) (lf 7315267597)) (node (lf 69825498701911) (lf 1071953475720052784) (lf 69825498701911) (lf 69825498701911)) (lf 9482770504547611443392)) (node (node (lf 7822230218758660702340) (lf 130849266098218) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 466983) (lf 6936669407425293664276) (lf 466983) (lf 466983)) (lf 131407143526599) (lf 3293521)) (node (node (lf 51131384569877) (lf 6936669400828223897608) (lf 51131384569877) (lf 51131384569877)) (node (lf 4362592287) (lf 999883785980477466) (lf 4362592287) (lf 4362592287)) (lf 62129856716849) (lf 1080949682140479516)) (node (node (lf 15235063971) (lf 891790796242665484) (lf 15235063971) (lf 15235063971)) (node (lf 876635) (lf 891802893421166628) (lf 876635) (lf 876635)) (lf 1153058410315186360) (lf 8855301938875533361192))) (node (node (node (lf 221195) (lf 12012830732) (lf 221195) (lf 221195)) (node (lf 131403519221927) (lf 108858899480588) (lf 131403519221927) (lf 131403519221927)) (node (lf 1843297) (lf 103361341423676) (lf 1843297) (lf 1843297)) (lf 3195157)) (node (node (lf 18143619751945) (lf 12013240400) (lf 18143619751945) (lf 18143619751945)) (node (lf 1515577) (lf 792714903646765076) (lf 1515577) (lf 1515577)) (lf 136904835916005) (lf 3424613)) (node (node (lf 34636696870927) (lf 738665111048454152) (lf 34636696870927) (lf 34636696870927)) (node (lf 35738222010401) (lf 87967104581664) (lf 35738222010401) (lf 35738222010401)) (lf 132507124957360) (lf 5829873772398985314328)) (node (node (lf 11745435815) (lf 84665214124044) (lf 11745435815) (lf 11745435815)) (node (lf 14430134419) (lf 96762392346666) (lf 14430134419) (lf 14430134419)) (lf 141304224768189) (lf 7084387492795500675124)))) (node (node (node (node (lf 1335429) (lf 9372081002112122585152) (lf 1335429) (lf 1335429)) (node (lf 128104984289445) (lf 1071944679626637324) (lf 128104984289445) (lf 128104984289445)) (node (lf 5839167513) (lf 122052099571754) (lf 5839167513) (lf 5839167513)) (lf 9445881521099734106302)) (node (node (lf 96767761850504) (lf 140754065293324) (lf 96767761850504) (lf 96767761850504)) (node (lf 132504104607889) (lf 130849266565132) (lf 132504104607889) (lf 132504104607889)) (node (lf 141302345490593) (lf 122052099670096) (lf 141302345490593) (lf 141302345490593)) (lf 3195179)) (node (node (lf 85232590957988797898440714) (lf 1044909887320064008) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 94905178124558541550665770) (lf 1044916484659019796) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 8389533805) (lf 3219847)) (node (node (lf 8191210140627843104918) (lf 8781442887394336833544) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 141300197695649) (lf 87968178733088) (lf 141300197695649) (lf 141300197695649)) (lf 2007157) (lf 7822131141761518780444))) (node (node (node (lf 1105927) (lf 9372081028500401651824) (lf 1105927) (lf 1105927)) (node (lf 7315267627) (lf 5369053196) (lf 7315267627) (lf 7315267627)) (node (lf 12691900407449786155032) (lf 140746079174698) (lf 12691900407449786155032) (lf 12691900407449786155032)) (lf 70926889525313)) (node (node (lf 83418980840616371454885892) (lf 98417296883748) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 93091568025198314593337364) (lf 792711606990929934) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16443580645) (lf 1153043558988234844) (lf 16443580645) (lf 16443580645)) (lf 3440961)) (node (node (lf 33537051025429) (lf 666607514460258312) (lf 33537051025429) (lf 33537051025429)) (node (lf 68723839311925) (lf 84669643440154) (lf 68723839311925) (lf 68723839311925)) (lf 131957436235950) (lf 1080987063388209163)) (node (node (lf 123705863938193) (lf 8781650052977196253192) (lf 123705863938193) (lf 123705863938193)) (node (lf 7047094343) (lf 7305703376888051138596) (lf 7047094343) (lf 7047094343)) (lf 2040055) (lf 9371954881531346681884))) (node (node (node (lf 2751668233) (lf 98415418245128) (lf 2751668233) (lf 2751668233)) (node (lf 7315365901) (lf 891816085010481164) (lf 7315365901) (lf 7315365901)) (node (lf 69825364418591) (lf 1071953475720151088) (lf 69825364418591) (lf 69825364418591)) (lf 3227913)) (node (node (lf 5838725143) (lf 98418102501424) (lf 5838725143) (lf 5838725143)) (node (lf 1515687) (lf 8560009907512451268628) (lf 1515687) (lf 1515687)) (lf 9076843046387410583718) (lf 3178845)) (node (node (lf 103914386186389) (lf 8191047997842755108872) (lf 103914386186389) (lf 103914386186389)) (node (lf 8523341871) (lf 1153006175592775706) (lf 8523341871) (lf 8523341871)) (lf 70926084186193) (lf 1008893187614048286)) (node (node (lf 125905424130211) (lf 78072573444108) (lf 125905424130211) (lf 125905424130211)) (node (lf 7449747535) (lf 1044925280483409956) (lf 7449747535) (lf 7449747535)) (lf 17114833147) (lf 8265105207707556298792))) (node (node (node (lf 9961593097067773902854) (lf 103366105989132) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 131403384938639) (lf 122052099571724) (lf 131403384938639) (lf 131403384938639)) (node (lf 53332690051105) (lf 1044938474891575356) (lf 53332690051105) (lf 53332690051105)) (lf 3408153)) (node (node (lf 3825410057) (lf 130853897093200) (lf 3825410057) (lf 3825410057)) (node (lf 8120639541) (lf 8781442893991406600212) (lf 8120639541) (lf 8120639541)) (lf 136905372803301) (lf 3162479)) (node (node (lf 86441664369572064459407374) (lf 8781388844198808289288) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 70922862534705) (lf 792721500716531744) (lf 70922862534705) (lf 70922862534705)) (lf 111830139851395718072385586) (lf 8855148807692109463576)) (node (node (lf 15503515811) (lf 84667764260876) (lf 15503515811) (lf 15503515811)) (node (lf 6241820693) (lf 96764271394858) (lf 6241820693) (lf 6241820693)) (lf 139105000128700) (lf 8855446060660679245876))))) (node (node (node (node (node (lf 90117) (lf 9298167921729048674362) (lf 90117) (lf 90117)) (node (lf 57727649128485) (lf 1153006175592333324) (lf 57727649128485) (lf 57727649128485)) (node (lf 6376054855) (lf 103360267517994) (lf 6376054855) (lf 6376054855)) (lf 115457138711704186634616894)) (node (node (lf 95667176464518) (lf 12013142028) (lf 95667176464518) (lf 95667176464518)) (node (lf 1071961176731410574) (lf 122052099670028) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 70925010329633) (lf 1044943972181082182) (lf 70925010329633) (lf 70925010329633)) (lf 3277083)) (node (node (lf 88520954912905) (lf 666607512983797768) (lf 88520954912905) (lf 88520954912905)) (node (lf 12416622761) (lf 8781541973183208931348) (lf 12416622761) (lf 12416622761)) (lf 1080992019110461608) (lf 3375473)) (node (node (lf 88521357582479) (lf 74772965048328) (lf 88521357582479) (lf 88521357582479)) (node (lf 141300197744829) (lf 8781442900588476366880) (lf 141300197744829) (lf 141300197744829)) (lf 2007219) (lf 8265006119719660945432))) (node (node (node (lf 1089541) (lf 9150593984532266614870) (lf 1089541) (lf 1089541)) (node (lf 128104984289417) (lf 891802890870751244) (lf 128104984289417) (lf 128104984289417)) (node (lf 712729) (lf 122052099670058) (lf 712729) (lf 712729)) (lf 70927023841393)) (node (node (lf 10403094675) (lf 98416223453204) (lf 10403094675) (lf 10403094675)) (node (lf 434227) (lf 7305649321597894688782) (lf 434227) (lf 434227)) (node (lf 17181712544) (lf 1044957166320730192) (lf 17181712544) (lf 17181712544)) (lf 3375413)) (node (node (lf 837756402579759250) (lf 5682236760618164142088) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1126004373065261234) (lf 720660608948895770) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 69826572574767) (lf 3383707)) (node (node (lf 35736342749209) (lf 891787498379329544) (lf 35736342749209) (lf 35736342749209)) (node (lf 680003) (lf 1071944679627259936) (lf 680003) (lf 680003)) (lf 16712114405) (lf 8486258964412544385052))) (node (node (node (lf 9597689991) (lf 806225706286743560) (lf 9597689991) (lf 9597689991)) (node (lf 7315365931) (lf 130849266024460) (lf 7315365931) (lf 7315365931)) (node (lf 6376087579) (lf 8560181059691454447664) (lf 6376087579) (lf 6376087579)) (lf 141304359002361)) (node (node (lf 117108525703317) (lf 135802974158890) (lf 117108525703317) (lf 117108525703317)) (node (lf 134702591025317) (lf 891790798793261070) (lf 134702591025317) (lf 134702591025317)) (node (lf 1892455) (lf 1071978764487721054) (lf 1892455) (lf 1892455)) (lf 3195211)) (node (node (lf 18143888187405) (lf 8191020976244990836744) (lf 18143888187405) (lf 18143888187405)) (node (lf 139100905971869) (lf 8560081968405024210970) (lf 139100905971869) (lf 139100905971869)) (lf 62129856946281) (lf 1008889889079164952)) (node (node (lf 7084274890716363292816) (lf 9445804897225986129928) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 860241) (lf 7305757420083579682852) (lf 860241) (lf 860241)) (lf 113643749955258445950943288) (lf 9372062967922403770396))) (node (node (node (lf 684626317392527492) (lf 1071955126732570632) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 25841409253391) (lf 103361341259788) (lf 25841409253391) (lf 25841409253391)) (node (lf 140202833862871) (lf 8781695110963702595632) (lf 140202833862871) (lf 140202833862871)) (lf 3293453)) (node (node (lf 14429642899) (lf 98418102730800) (lf 14429642899) (lf 14429642899)) (node (lf 1466519) (lf 792714901499232276) (lf 1466519) (lf 1466519)) (lf 7584161893) (lf 3342685)) (node (node (lf 1302559) (lf 6936696422425988169736) (lf 1302559) (lf 1302559)) (node (lf 12819325087) (lf 1153006175593005082) (lf 12819325087) (lf 12819325087)) (lf 111225344864161882050265136) (lf 1080987065535823968)) (node (node (lf 1026913085091496068) (lf 891794094777597964) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 7449862223) (lf 999889284478255140) (lf 7449862223) (lf 7449862223)) (lf 68727732019293) (lf 8855464068462118993960)))) (node (node (node (node (lf 155655) (lf 9298167925027583557696) (lf 155655) (lf 155655)) (node (lf 92919941079177) (lf 846764694902669324) (lf 92919941079177) (lf 92919941079177)) (node (lf 1108007568553951430) (lf 108857020432426) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 141304358985919)) (node (node (lf 97316511015049) (lf 127555362160652) (lf 97316511015049) (lf 97316511015049)) (node (lf 62126769446959) (lf 140746079043596) (lf 62126769446959) (lf 62126769446959)) (node (lf 70925010313297) (lf 108858899660870) (lf 70925010313297) (lf 70925010313297)) (lf 3490079)) (node (node (lf 720660063086346376) (lf 74769609359368) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12953526425) (lf 1044916484390387732) (lf 12953526425) (lf 12953526425)) (lf 7449976939) (lf 3391859)) (node (node (lf 122608365609119) (lf 1071931485487185928) (lf 122608365609119) (lf 122608365609119)) (node (lf 106115557171377) (lf 87967104892960) (lf 106115557171377) (lf 106115557171377)) (lf 2056419) (lf 9150539907251877609496))) (node (node (node (lf 2483134469) (lf 9298240000213807661152) (lf 2483134469) (lf 2483134469)) (node (lf 8560118009301034107016) (lf 1044925280483049484) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 6510256153) (lf 1044957166320730154) (lf 6510256153) (lf 6510256153)) (lf 70927023808577)) (node (node (lf 7748434236364146507923) (lf 891811142845382682) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1532083) (lf 78070694625294) (lf 1532083) (lf 1532083)) (node (lf 1876069) (lf 127550597431376) (lf 1876069) (lf 1876069)) (lf 3359031)) (node (node (lf 102265185853586) (lf 8190993954647226564616) (lf 102265185853586) (lf 102265185853586)) (node (lf 35738222026805) (lf 738675006653104154) (lf 35738222026805) (lf 35738222026805)) (lf 110621361578709332567638062) (lf 131951059927051)) (node (node (lf 10625756967207516209176) (lf 74772965359624) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 1630279) (lf 90165322530852) (lf 1630279) (lf 1630279)) (lf 16980549845) (lf 7084360458003596869660))) (node (node (node (lf 10134610055) (lf 98415417835528) (lf 10134610055) (lf 10134610055)) (node (lf 7315267621) (lf 96762392346636) (lf 7315267621) (lf 7315267621)) (node (lf 12839492372788973043740) (lf 999895880608383024) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 9482770506747171700928)) (node (node (lf 6641530511650192507012) (lf 127555362160682) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9002857885867424759956) (lf 1044913186124136462) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 131407277777095) (lf 1153052355081388140) (lf 131407277777095) (lf 131407277777095)) (lf 3211601)) (node (node (lf 51131384602653) (lf 5903651732698609958920) (lf 51131384602653) (lf 51131384602653)) (node (lf 1135011022429913244) (lf 891797393983979546) (lf 1135011022429913244) (lf 1135011022429913244)) (lf 62129856913489) (lf 810733704497758236)) (node (node (lf 1335331) (lf 78068144259084) (lf 1335331) (lf 1335331)) (node (lf 745551) (lf 891802891542118436) (lf 745551) (lf 745551)) (lf 9445854497302812360888) (lf 8855446048566051340318))) (node (node (node (lf 756688309946753156) (lf 98416625664012) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 91277957943850287122169870) (lf 108857825738764) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 123160269340830) (lf 8191246184813662093372) (lf 123160269340830) (lf 123160269340830)) (lf 3260687)) (node (node (lf 7895918115861830975622) (lf 135802974240838) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1368215) (lf 1044916484390076436) (lf 1368215) (lf 1368215)) (lf 7584161833) (lf 3318163)) (node (node (lf 34636831121423) (lf 8781370829800298774536) (lf 34636831121423) (lf 34636831121423)) (node (lf 17114325151) (lf 792721498568998944) (lf 17114325151) (lf 17114325151)) (lf 141303419363505) (lf 1117024658647875696)) (node (node (lf 3154452519) (lf 1071938082556772364) (lf 3154452519) (lf 3154452519)) (node (lf 102157552558725185994768402) (lf 9445804912619148918820) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 68727329366109) (lf 8855446057362144362542)))) (node (node (node (node (lf 548883) (lf 9372026958916594040896) (lf 548883) (lf 548883)) (node (lf 128104447402121) (lf 999887084514967564) (lf 128104447402121) (lf 128104447402121)) (node (lf 6510272597) (lf 108858899480618) (lf 6510272597) (lf 6510272597)) (lf 140204578824415)) (node (node (lf 96766755192968) (lf 130849266098188) (lf 96766755192968) (lf 96766755192968)) (node (lf 106114751783057) (lf 127550597431308) (lf 106114751783057) (lf 106114751783057)) (node (lf 6510223393) (lf 8781695123058330501190) (lf 6510223393) (lf 6510223393)) (lf 3326241)) (node (node (lf 1269787) (lf 74772159496200) (lf 1269787) (lf 1269787)) (node (lf 9150449853405299277976) (lf 1044916484390486036) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 8255266859) (lf 3424633)) (node (node (lf 122606218043535) (lf 8191147077034557440008) (lf 122606218043535) (lf 122606218043535)) (node (lf 141300197728417) (lf 1153009474127659040) (lf 141300197728417) (lf 141300197728417)) (lf 1859763) (lf 9150593950447406153752))) (node (node (node (lf 11074183301) (lf 9150666049822886068324) (lf 11074183301) (lf 11074183301)) (node (lf 3288686629) (lf 96760244813836) (lf 3288686629) (lf 3288686629)) (node (lf 794649) (lf 1071984262045827114) (lf 794649) (lf 794649)) (lf 70926889590897)) (node (node (lf 83418980732527781374738436) (lf 87968916832288) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 33538661720085) (lf 7305703364793423233038) (lf 33538661720085) (lf 33538661720085)) (node (lf 15638241507) (lf 140746079174736) (lf 15638241507) (lf 15638241507)) (lf 3350935)) (node (node (lf 33537319477275) (lf 5682263782215928414216) (lf 33537319477275) (lf 33537319477275)) (node (lf 68723570860085) (lf 84667764391962) (lf 68723570860085) (lf 68723570860085)) (lf 132507192058031) (lf 1080947480969371672)) (node (node (lf 123705863954577) (lf 74774039199752) (lf 123705863954577) (lf 123705863954577)) (node (lf 15436669062) (lf 90167201579044) (lf 15436669062) (lf 15436669062)) (lf 991351) (lf 8265105201110486532124))) (node (node (node (lf 13356032135) (lf 846775145363636232) (lf 13356032135) (lf 13356032135)) (node (lf 4093943821) (lf 96764271394828) (lf 4093943821) (lf 4093943821)) (node (lf 53332690001951) (lf 999895880608481328) (lf 53332690001951) (lf 53332690001951)) (lf 9482761497348356702400)) (node (node (lf 7822230220957683957892) (lf 891811144321777712) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 93696104730989123072213014) (lf 7305604288900155785236) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 127008828350631) (lf 3342673)) (node (node (lf 51131384569869) (lf 7305604282303086018568) (lf 51131384569869) (lf 51131384569869)) (node (lf 8523358271) (lf 1044919782925271066) (lf 8523358271) (lf 8523358271)) (lf 70926084186217) (lf 1116978479159509020)) (node (node (lf 1017911383462019235) (lf 78070694395916) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 12175328519692063621130) (lf 8781541981979301953572) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 2056315) (lf 7896161319033439420456))) (node (node (node (lf 352267) (lf 16576233484) (lf 352267) (lf 352267)) (node (lf 105015240155279) (lf 1071965570347876364) (lf 105015240155279) (lf 105015240155279)) (node (lf 6510338141) (lf 103361341521980) (lf 6510338141) (lf 6510338141)) (lf 3227925)) (node (node (lf 2214797333) (lf 12013371472) (lf 2214797333) (lf 2214797333)) (node (lf 4362543157) (lf 8191147083631627206676) (lf 4362543157) (lf 4362543157)) (lf 128108608659625) (lf 3457381)) (node (node (lf 52228882915343) (lf 738665111853760520) (lf 52228882915343) (lf 52228882915343)) (node (lf 35738221944865) (lf 1044923081459843104) (lf 35738221944865) (lf 35738221944865)) (lf 140753663541424) (lf 8264843990133075312664)) (node (node (lf 11342766215) (lf 792718200033984524) (lf 11342766215) (lf 11342766215)) (node (lf 117661972979858) (lf 96763197653034) (lf 117661972979858) (lf 117661972979858)) (lf 141304224719037) (lf 8264979113515059462196)))) (node (node (node (node (lf 1204359) (lf 8265105231896812109908) (lf 1204359) (lf 1204359)) (node (lf 101716168319113) (lf 1153009474127265804) (lf 101716168319113) (lf 101716168319113)) (node (lf 794711) (lf 127550328799274) (lf 794711) (lf 794711)) (lf 9445881521099733975230)) (node (node (lf 1204243) (lf 135799215833102) (lf 1204243) (lf 1204243)) (node (lf 864788446912512144) (lf 140746079174668) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 17181712606) (lf 127550328897616) (lf 17181712606) (lf 17181712606)) (lf 3309867)) (node (node (lf 87421711769747) (lf 74774038544392) (lf 87421711769747) (lf 87421711769747)) (node (lf 94905178124558541550665754) (lf 1071938082557493268) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 13429788193594314408036) (lf 3391869)) (node (node (lf 8191210140627843104910) (lf 7305757404690416893960) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 141300197630113) (lf 1153009474127757344) (lf 141300197630113) (lf 141300197630113)) (lf 8121131061) (lf 7895918118056491204636))) (node (node (node (lf 1006706695) (lf 9372081032898448162936) (lf 1006706695) (lf 1006706695)) (node (lf 4093992997) (lf 6174359564) (lf 4093992997) (lf 4093992997)) (node (lf 6376104027) (lf 846773494217146416) (lf 6376104027) (lf 6376104027)) (lf 70926621089889)) (node (node (lf 83418980840616371656237060) (lf 806241101328810020) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 93091568007182266614972436) (lf 8781442890692871716878) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 134705812644005) (lf 127550597431388) (lf 134705812644005) (lf 134705812644005)) (lf 3506497)) (node (node (lf 51129237069845) (lf 6493920521460625080328) (lf 51129237069845) (lf 51129237069845)) (node (lf 4362575901) (lf 7305703371390492999706) (lf 4362575901) (lf 4362575901)) (lf 139654084812974) (lf 1080987063388209219)) (node (node (lf 106113677861009) (lf 1044909887589253128) (lf 106113677861009) (lf 106113677861009)) (node (lf 5436399625) (lf 792723699739787300) (lf 5436399625) (lf 5436399625)) (lf 2089207) (lf 9150620974244193681436))) (node (node (node (lf 9740061028098481635332) (lf 1044933528968298504) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1433647) (lf 103359462211596) (lf 1433647) (lf 1433647)) (node (lf 105785658228184424664186958) (lf 8560289146082511536176) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 3178765)) (node (node (lf 10268893331) (lf 96765009854512) (lf 10268893331) (lf 10268893331)) (node (lf 1515671) (lf 738671705568083988) (lf 1515671) (lf 1515671)) (lf 9076870067985174806694) (lf 3195229)) (node (node (lf 103914654638229) (lf 693629116653715464) (lf 103914654638229) (lf 103914654638229)) (node (lf 8523341855) (lf 84669643849754) (lf 8523341855) (lf 8523341855)) (lf 70926084186161) (lf 1080956279210246184)) (node (node (lf 125906229469349) (lf 1071934784021839884) (lf 125906229469349) (lf 125906229469349)) (node (lf 5436465167) (lf 90167201890340) (lf 5436465167) (lf 5436465167)) (lf 16980598971) (lf 9150548923247225389096))) (node (node (node (lf 9961593105863866925062) (lf 135802302988300) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 131404458745999) (lf 127550328799244) (lf 131404458745999) (lf 131404458745999)) (node (lf 6510338129) (lf 1071960072790048828) (lf 6510338129) (lf 6510338129)) (lf 3424537)) (node (node (lf 84626873552489231146975240) (lf 135805658841168) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 4362543129) (lf 846758099980615700) (lf 4362543129) (lf 4362543129)) (lf 132506789388457) (lf 3211631)) (node (node (lf 88521357615255) (lf 792708304429465608) (lf 88521357615255) (lf 88521357615255)) (node (lf 70922862469153) (lf 792721501521838112) (lf 70922862469153) (lf 70922862469153)) (lf 2023669) (lf 8855193843688383250456)) (node (node (lf 15503581351) (lf 84668569567244) (lf 15503581351) (lf 15503581351)) (node (lf 14295916693) (lf 1071953475719790634) (lf 14295916693) (lf 14295916693)) (lf 140754468896956) (lf 9298167918430513791028))))) (node (node (node (node (node (lf 155653) (lf 8265105220901695832128) (lf 155653) (lf 155653)) (node (lf 57727649128457) (lf 738678302235164684) (lf 57727649128457) (lf 57727649128457)) (node (lf 122609976631495) (lf 1044938474622779434) (lf 122609976631495) (lf 122609976631495)) (lf 115457138711701987074490430)) (node (node (lf 95668115996815) (lf 16576544780) (lf 95668115996815) (lf 95668115996815)) (node (lf 8781505959783715618958) (lf 127550328897548) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 6510321745) (lf 108858899562566) (lf 6510321745) (lf 6510321745)) (lf 3326235)) (node (node (lf 101715631349909) (lf 693629111150673928) (lf 101715631349909) (lf 101715631349909)) (node (lf 12416622745) (lf 9445624759837960749076) (lf 12416622745) (lf 12416622745)) (lf 1117020816129425576) (lf 3441009)) (node (node (lf 122606352326807) (lf 999873890375516168) (lf 122606352326807) (lf 122606352326807)) (node (lf 106115691323553) (lf 846764697050382368) (lf 106115691323553) (lf 106115691323553)) (lf 2056439) (lf 8855301930079440338968))) (node (node (node (lf 872488965) (lf 9298239994716249522262) (lf 872488965) (lf 872488965)) (node (lf 128105521160329) (lf 90165322481676) (lf 128105521160329) (lf 128105521160329)) (node (lf 8120885273) (lf 127550328897578) (lf 8120885273) (lf 8120885273)) (lf 70927023841345)) (node (node (lf 14161191059) (lf 135799618797588) (lf 14161191059) (lf 14161191059)) (node (lf 483379) (lf 738668411462385678) (lf 483379) (lf 483379)) (node (lf 15504023779) (lf 122053039210576) (lf 15504023779) (lf 15504023779)) (lf 3391797)) (node (node (lf 86871888846994) (lf 6051171642093026263048) (lf 86871888846994) (lf 86871888846994)) (node (lf 9224227824150620029082) (lf 720660610022637594) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 69826438324271) (lf 3441023)) (node (node (lf 10625612834976808796184) (lf 891787499184635912) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 811075) (lf 792723697592254500) (lf 811075) (lf 811075)) (lf 16712114389) (lf 8855193845887406506012))) (node (node (node (lf 10134560903) (lf 806229004821676040) (lf 10134560903) (lf 10134560903)) (node (lf 7315218445) (lf 140746078633996) (lf 7315218445) (lf 7315218445)) (node (lf 12839492374438441861204) (lf 891809490490933296) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 141304359002337)) (node (node (lf 99516071190661) (lf 12013142058) (lf 99516071190661) (lf 99516071190661)) (node (lf 103915996881045) (lf 78072573984782) (lf 103915996881045) (lf 103915996881045)) (node (lf 61029942616163) (lf 1153043558988349534) (lf 61029942616163) (lf 61029942616163)) (lf 3260747)) (node (node (lf 51129505521685) (lf 8559955857719852957704) (lf 51129505521685) (lf 51129505521685)) (node (lf 864795044787683484) (lf 792718204060696602) (lf 864795044787683484) (lf 864795044787683484)) (lf 70926084202605) (lf 1026904287588679704)) (node (node (lf 8265006124671624773784) (lf 693632409685573644) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 663561) (lf 8191201135623248773156) (lf 663561) (lf 663561)) (lf 141303956283625) (lf 8855193846986918133790))) (node (node (node (lf 756683911430455428) (lf 1112519958971924488) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 61026049810447) (lf 1071960072789655564) (lf 61026049810447) (lf 61026049810447)) (node (lf 123710025162911) (lf 9445777897618454413360) (lf 123710025162911) (lf 123710025162911)) (lf 3326221)) (node (node (lf 10671546503) (lf 135801498075184) (lf 10671546503) (lf 10671546503)) (node (lf 1564839) (lf 891794094777778196) (lf 1564839) (lf 1564839)) (lf 8121032805) (lf 3162463)) (node (node (lf 18144022454287) (lf 720650713344245768) (lf 18144022454287) (lf 18144022454287)) (node (lf 17114325179) (lf 738678302637850656) (lf 17114325179) (lf 17114325179)) (lf 111225898279995991730552880) (lf 1117015862554853472)) (node (node (lf 8412526037914533249156) (lf 81369229328396) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 6375989263) (lf 1044925280752042020) (lf 6375989263) (lf 6375989263)) (lf 70926889492573) (lf 9150611973642008690728)))) (node (node (node (node (lf 286727) (lf 9371954901322555981888) (lf 286727) (lf 286727)) (node (lf 128104447402149) (lf 891800691847462924) (lf 128104447402149) (lf 128104447402149)) (node (lf 1108007568553951382) (lf 108857825738794) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 141304358887647)) (node (node (lf 97317584773263) (lf 135805256138764) (lf 97317584773263) (lf 97317584773263)) (node (lf 7583834161) (lf 1044957166320730124) (lf 7583834161) (lf 7583834161)) (node (lf 53332555735073) (lf 999907976175927366) (lf 53332555735073) (lf 53332555735073)) (lf 3178785)) (node (node (lf 828750302635278484) (lf 792708304429219848) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 12416524441) (lf 81371108868116) (lf 12416524441) (lf 12416524441)) (lf 8255283307) (lf 3539315)) (node (node (lf 87421577519247) (lf 7305703361494888349704) (lf 87421577519247) (lf 87421577519247)) (node (lf 106115557171361) (lf 999887084515360800) (lf 106115557171361) (lf 106115557171361)) (lf 2056403) (lf 8265105198911463276568))) (node (node (node (lf 10000343173) (lf 9372026976508780085344) (lf 10000343173) (lf 10000343173)) (node (lf 3959808043) (lf 90167201529868) (lf 3959808043) (lf 3959808043)) (node (lf 696345) (lf 122053039210538) (lf 696345) (lf 696345)) (lf 70927023743073)) (node (node (lf 1220629) (lf 98416626335770) (lf 1220629) (lf 1220629)) (node (lf 1466531) (lf 78071499931662) (lf 1466531) (lf 1466531)) (node (lf 64328745951333) (lf 1071984262045827152) (lf 64328745951333) (lf 64328745951333)) (lf 3408183)) (node (node (lf 1286173) (lf 8559928836122088685576) (lf 1286173) (lf 1286173)) (node (lf 4362575931) (lf 738675008532152346) (lf 4362575931) (lf 4362575931)) (lf 110621361578709332299202606) (lf 131951059927107)) (node (node (lf 88521357631633) (lf 999873890375827464) (lf 88521357631633) (lf 88521357631633)) (node (lf 127008023044231) (lf 90166127837220) (lf 127008023044231) (lf 127008023044231)) (lf 16980549813) (lf 7084387479601361141788))) (node (node (node (lf 11208351879) (lf 135798813179912) (lf 11208351879) (lf 11208351879)) (node (lf 4094042125) (lf 96763197653004) (lf 4094042125) (lf 4094042125)) (node (lf 12839492374438441811996) (lf 1044931877553176624) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 9482770506747171569856)) (node (node (lf 7822122132367603810436) (lf 135805256138794) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 9002839869819446395028) (lf 1071934784022609934) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 131407277777063) (lf 3244369)) (node (node (lf 33537050976269) (lf 6051225685288554807304) (lf 33537050976269) (lf 33537050976269)) (node (lf 1135012671898681500) (lf 891797395863027738) (lf 1135012671898681500) (lf 1135012671898681500)) (lf 62129856913457) (lf 864776900026302492)) (node (node (lf 2885984291) (lf 792711602964119564) (lf 2885984291) (lf 2885984291)) (node (lf 876623) (lf 891802892347424804) (lf 876623) (lf 876623)) (lf 1153058410315284664) (lf 9150593953745941037086))) (node (node (node (lf 106507) (lf 98417028366348) (lf 106507) (lf 106507)) (node (lf 91277957943850287122137102) (lf 999907975236206604) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 139653010940062) (lf 891816087560699964) (lf 139653010940062) (lf 139653010940062)) (lf 3326223)) (node (node (lf 1253401) (lf 108863664521286) (lf 1253401) (lf 1253401)) (node (lf 2023575) (lf 81371108556820) (lf 2023575) (lf 2023575)) (lf 8121032745) (lf 3342687)) (node (node (lf 52229017165839) (lf 738665108498317320) (lf 52229017165839) (lf 52229017165839)) (node (lf 1581121) (lf 891800691847544864) (lf 1581121) (lf 1581121)) (lf 141303419314353) (lf 1135039057157390448)) (node (node (lf 6912598055) (lf 720660604922314764) (lf 6912598055) (lf 6912598055)) (node (lf 14430150867) (lf 846773490995822634) (lf 14430150867) (lf 14430150867)) (lf 68726792364093) (lf 9150593962542034059310)))) (node (node (node (node (lf 1106053) (lf 9298276011418640646208) (lf 1106053) (lf 1106053)) (node (lf 101716705222821) (lf 1044923081459761164) (lf 101716705222821) (lf 101716705222821)) (node (lf 712789) (lf 1071965570347876394) (lf 712789) (lf 712789)) (lf 140204578824383)) (node (node (lf 96767761850510) (lf 130853897093132) (lf 96767761850510) (lf 96767761850510)) (node (lf 132503030849681) (lf 1071984262045827084) (lf 132503030849681) (lf 132503030849681)) (node (lf 8657838113) (lf 1071965570348187718) (lf 8657838113) (lf 8657838113)) (lf 3375401)) (node (node (lf 85231410240267290920763402) (lf 74772964802568) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1531963) (lf 81371108966420) (lf 1531963) (lf 1531963)) (lf 68727060930667) (lf 3449251)) (node (node (lf 122608365592719) (lf 8560081958509419560968) (lf 122608365592719) (lf 122608365592719)) (node (lf 106115288670369) (lf 999887084515459104) (lf 106115288670369) (lf 106115288670369)) (lf 1728691) (lf 9298167903037351002136))) (node (node (node (lf 1220741) (lf 9298276037806919712880) (lf 1220741) (lf 1220741)) (node (lf 4094042155) (lf 103358119886860) (lf 4094042155) (lf 4094042155)) (node (lf 8120967193) (lf 1153049056546455594) (lf 8120967193) (lf 8120967193)) (lf 70926889590849)) (node (node (lf 83418980840616371656237074) (lf 1044933530578911264) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 93089501971846011145191444) (lf 792711605111881742) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 128108474425509) (lf 1153052355081388112) (lf 128108474425509) (lf 128108474425509)) (lf 3375425)) (node (node (lf 51129505521691) (lf 5903624711100845686792) (lf 51129505521691) (lf 51129505521691)) (node (lf 4094124061) (lf 84668569698330) (lf 4094124061) (lf 4094124061)) (lf 140203773452463) (lf 1008892084880957468)) (node (node (lf 88521223381137) (lf 8560289124092278980616) (lf 88521223381137) (lf 88521223381137)) (node (lf 126458200121478) (lf 1071946878649974820) (lf 126458200121478) (lf 126458200121478)) (lf 1040503) (lf 9371909845535072895004))) (node (node (node (lf 7305658333200028598407) (lf 891811141637423112) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7315365925) (lf 1071953475719790604) (lf 7315365925) (lf 7315365925)) (node (lf 69825498701855) (lf 1044931877553274928) (lf 69825498701855) (lf 69825498701855)) (lf 3318163)) (node (node (lf 7822230220957885309060) (lf 1112497971423395888) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1515699) (lf 693635711844433940) (lf 1515699) (lf 1515699)) (lf 131407143297191) (lf 3162451)) (node (node (lf 88521223397525) (lf 693629114774667272) (lf 88521223397525) (lf 88521223397525)) (node (lf 4228341807) (lf 84669643751450) (lf 4228341807) (lf 4228341807)) (lf 62129722695761) (lf 1134992877669023772)) (node (node (lf 1351717) (lf 78071499702284) (lf 1351717) (lf 1351717)) (node (lf 5436465223) (lf 90166128148516) (lf 5436465223) (lf 5436465223)) (lf 8389615723) (lf 8265096200508301541416))) (node (node (node (lf 1206980094170578948) (lf 98418102239244) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 131404458762415) (lf 1153030364848504844) (lf 131404458762415) (lf 131404458762415)) (node (lf 53332690051153) (lf 8560289152679581302844) (lf 53332690051153) (lf 53332690051153)) (lf 3277077)) (node (node (lf 1677893641) (lf 7986839632) (lf 1677893641) (lf 1677893641)) (node (lf 3825639465) (lf 8560081965106489327636) (lf 3825639465) (lf 3825639465)) (lf 132506789404841) (lf 3195245)) (node (node (lf 86440483642843358226989070) (lf 8191093033839028895752) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 70922862567457) (lf 87968178323488) (lf 70922862567457) (lf 70922862567457)) (lf 140753663492272) (lf 8855139800492854706200)) (node (node (lf 15503532199) (lf 846761396367736844) (lf 15503532199) (lf 15503532199)) (node (lf 1744981) (lf 999895880608120874) (lf 1744981) (lf 1744981)) (lf 140754468946164) (lf 8265006135112823734324)))) (node (node (node (node (lf 1335431) (lf 9150548947436481200212) (lf 1335431) (lf 1335431)) (node (lf 128104447385737) (lf 90162772344844) (lf 128104447385737) (lf 128104447385737)) (node (lf 8120967255) (lf 7248412714) (lf 8120967255) (lf 8120967255)) (lf 9408965512754617893054)) (node (node (lf 1543675923) (lf 891811142040076302) (lf 1543675923) (lf 1543675923)) (node (lf 1080969475564880040) (lf 7305577264003856629774) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 15101313184) (lf 7248511056) (lf 15101313184) (lf 15101313184)) (lf 3359023)) (node (node (lf 102815008792731) (lf 1071931485486940168) (lf 102815008792731) (lf 102815008792731)) (node (lf 105016045559963) (lf 6051252716781923729434) (lf 105016045559963) (lf 105016045559963)) (lf 1957999) (lf 3416479)) (node (node (lf 8191210140627843072142) (lf 8191201120230085984264) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 9445602264933595480224) (lf 999887085454999584) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 8389566565) (lf 8264852999531353325596))) (node (node (node (lf 1543626759) (lf 98415417589768) (lf 1543626759) (lf 1543626759)) (node (lf 2885984269) (lf 122052099260428) (lf 2885984269) (lf 2885984269)) (node (lf 6241869907) (lf 891809488611885104) (lf 6241869907) (lf 6241869907)) (lf 70926621089857)) (node (node (lf 99516071190675) (lf 891811143516471332) (lf 99516071190675) (lf 99516071190675)) (node (lf 103916265447589) (lf 7305757407988951777294) (lf 103916265447589) (lf 103916265447589)) (node (lf 15638241445) (lf 130849266565212) (lf 15638241445) (lf 15638241445)) (lf 3522881)) (node (node (lf 33537051025421) (lf 7305577260705321746440) (lf 33537051025421) (lf 33537051025421)) (node (lf 4094074909) (lf 792718202181648410) (lf 4094074909) (lf 4094074909)) (lf 1144046262788341934) (lf 1135030259721961539)) (node (node (lf 123705863905425) (lf 8781695088973470040072) (lf 123705863905425) (lf 123705863905425)) (node (lf 860231) (lf 792723700545093668) (lf 860231) (lf 860231)) (lf 2023655) (lf 9150666010240467468316))) (node (node (node (lf 92919001325703) (lf 1112516660436992008) (lf 92919001325703) (lf 92919001325703)) (node (lf 26941189349391) (lf 103360267517964) (lf 26941189349391) (lf 26941189349391)) (node (lf 105784551419033653416149022) (lf 999895881548021808) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3195149)) (node (node (lf 10671562903) (lf 135801497845808) (lf 10671562903) (lf 10671562903)) (node (lf 2023609) (lf 7305649324896429572116) (lf 2023609) (lf 2023609)) (lf 1908841) (lf 3244381)) (node (node (lf 103364831715482) (lf 8781343808202534502408) (lf 103364831715482) (lf 103364831715482)) (node (lf 12953575583) (lf 1153006175592874010) (lf 12953575583) (lf 12953575583)) (lf 62129722499121) (lf 1080959577745129518)) (node (node (lf 125905424130181) (lf 693635708220506124) (lf 125905424130181) (lf 125905424130181)) (node (lf 6375989319) (lf 1071946878650286116) (lf 6375989319) (lf 6375989319)) (lf 17114816699) (lf 8855446054063609479208))) (node (node (node (lf 9961593105864873598986) (lf 108856349188108) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 855780697969049742) (lf 7248412684) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 6510338081) (lf 1153024867290677308) (lf 6510338081) (lf 6510338081)) (lf 3162395)) (node (node (lf 88520954929301) (lf 12013371484) (lf 88520954929301) (lf 88520954929301)) (node (lf 8120705081) (lf 846758101054357524) (lf 8120705081) (lf 8120705081)) (lf 136904835899561) (lf 3260783)) (node (node (lf 88521357615247) (lf 846751500763217928) (lf 88521357615247) (lf 88521357615247)) (node (lf 96718788228421268288241712) (lf 8191147090228696973344) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 2056437) (lf 8264925054926368129048)) (node (node (lf 15503515783) (lf 1044919782924828684) (lf 15503515783) (lf 15503515783)) (node (lf 16443416725) (lf 1153018270220419114) (lf 16443416725) (lf 16443416725)) (lf 2089087) (lf 9298239976024551850036))))) (node (node (node (node (node (lf 548869) (lf 8855446067257749012544) (lf 548869) (lf 548869)) (node (lf 89464347826477860678582308) (lf 87963749056524) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 118211661586583) (lf 103361341259818) (lf 118211661586583) (lf 118211661586583)) (lf 141304358985967)) (node (node (lf 95668115988614) (lf 12013240332) (lf 95668115988614) (lf 95668115988614)) (node (lf 1071961176664227982) (lf 7248510988) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8657838173) (lf 1071965570347958342) (lf 8657838173) (lf 8657838173)) (lf 3359007)) (node (node (lf 101715094446217) (lf 720650709317550088) (lf 101715094446217) (lf 101715094446217)) (node (lf 16711622837) (lf 81370035126292) (lf 16711622837) (lf 16711622837)) (lf 1117024664621465768) (lf 3482023)) (node (node (lf 105014166282383) (lf 1044909887320309768) (lf 105014166282383) (lf 105014166282383)) (node (lf 141300197744817) (lf 846764698124124192) (lf 141300197744817) (lf 141300197744817)) (lf 2023651) (lf 7896161310237346398232))) (node (node (node (lf 1409359877) (lf 9298194964217533874272) (lf 1409359877) (lf 1409359877)) (node (lf 8560118009301034123428) (lf 90166127788044) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 794709) (lf 7248511018) (lf 794709) (lf 794709)) (lf 70927023808625)) (node (node (lf 10403111059) (lf 98416223682580) (lf 10403111059) (lf 10403111059)) (node (lf 417811) (lf 792711602964348942) (lf 417811) (lf 417811)) (node (lf 15504007331) (lf 1071978764487606352) (lf 15504007331) (lf 15504007331)) (lf 3424565)) (node (node (lf 102265185861787) (lf 639585916695986184) (lf 102265185861787) (lf 102265185861787)) (node (lf 1126004372998078618) (lf 738675004102967322) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 110621361578709332567834702) (lf 3506559)) (node (node (lf 10625756950164884652056) (lf 8191246156226359771144) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 1876181) (lf 846766893926006820) (lf 1876181) (lf 1876181)) (lf 16712114357) (lf 9150341751067296202780))) (node (node (node (lf 11208302727) (lf 806232303356608520) (lf 11208302727) (lf 11208302727)) (node (lf 4094042149) (lf 846773490995822604) (lf 4094042149) (lf 4094042149)) (node (lf 12839366271999406669852) (lf 8781541988576371720240) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 141303956119745)) (node (node (lf 117108257235077) (lf 7986610218) (lf 117108257235077) (lf 117108257235077)) (node (lf 134702859460773) (lf 999877189850349582) (lf 134702859460773) (lf 134702859460773)) (node (lf 131407277777123) (lf 1071984262045859944) (lf 131407277777123) (lf 131407277777123)) (lf 3342667)) (node (node (lf 33537319477261) (lf 666607518889443336) (lf 33537319477261) (lf 33537319477261)) (node (lf 1135012671898730676) (lf 846761398515499034) (lf 1135012671898730676) (lf 1135012671898730676)) (lf 62129856946257) (lf 1080947483117223960)) (node (node (lf 8265006124671624773776) (lf 720654007852449804) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 7047094281) (lf 8560136017098110894116) (lf 7047094281) (lf 7047094281)) (lf 141303956185273) (lf 8264925058224903012382))) (node (node (node (lf 756688309476966532) (lf 98415820259340) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 61026049777679) (lf 1153024867290284044) (lf 61026049777679) (lf 61026049777679)) (node (lf 140202699579551) (lf 1071953475720282160) (lf 140202699579551) (lf 140202699579551)) (lf 3162383)) (node (node (lf 14429708439) (lf 103366106382396) (lf 14429708439) (lf 14429708439)) (node (lf 1564823) (lf 81369229508628) (lf 1564823) (lf 1564823)) (lf 7047258153) (lf 3211615)) (node (node (lf 52229017165851) (lf 8191075019440519381000) (lf 52229017165851) (lf 52229017165851)) (node (lf 12819226783) (lf 738678305993293856) (lf 12819226783) (lf 12819226783)) (lf 141303419363561) (lf 1135030261064368224)) (node (node (lf 1026919682161262724) (lf 81370034634764) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 7449731087) (lf 1071946878650515492) (lf 7449731087) (lf 7449731087)) (lf 70926889492541) (lf 9150666016837537234984)))) (node (node (node (node (lf 548871) (lf 9150666030031676768320) (lf 548871) (lf 548871)) (node (lf 97318121824393) (lf 87966299193356) (lf 97318121824393) (lf 97318121824393)) (node (lf 1108003719927611542) (lf 999907975236206634) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 141304358887615)) (node (node (lf 97317584773257) (lf 12013371404) (lf 97317584773257) (lf 97317584773257)) (node (lf 97318524493969) (lf 122053039210508) (lf 97318524493969) (lf 97318524493969)) (node (lf 70925010313249) (lf 9445732873716808532038) (lf 70925010313249) (lf 70925010313249)) (lf 3211553)) (node (node (lf 828750302635278472) (lf 846751500762972168) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 16711622825) (lf 1071938082557263892) (lf 16711622825) (lf 16711622825)) (lf 7315742763) (lf 3252619)) (node (node (lf 105014032031887) (lf 792708306576998408) (lf 105014032031887) (lf 105014032031887)) (node (lf 106115557105825) (lf 1044923081460154400) (lf 106115557105825) (lf 106115557105825)) (lf 2056371) (lf 9150548914451132366872))) (node (node (node (lf 11074084997) (lf 9298276029010826690656) (lf 11074084997) (lf 11074084997)) (node (lf 7181131819) (lf 1071946878649925644) (lf 7181131819) (lf 7181131819)) (node (lf 8120868889) (lf 1071978764487606314) (lf 8120868889) (lf 8120868889)) (lf 70927023743041)) (node (node (lf 29139004497941) (lf 806234503990509600) (lf 29139004497941) (lf 29139004497941)) (node (lf 1466515) (lf 1044913185855193102) (lf 1466515) (lf 1466515)) (node (lf 13134568226422340206628) (lf 1153049056546455632) (lf 13134568226422340206628) (lf 13134568226422340206628)) (lf 3424567)) (node (node (lf 18143888236565) (lf 639585921125171208) (lf 18143888236565) (lf 18143888236565)) (node (lf 68723839311931) (lf 792718200034115610) (lf 68723839311931) (lf 68723839311931)) (lf 110621361574202983892762670) (lf 1008889885857349643)) (node (node (lf 88521357598865) (lf 1044909887320621064) (lf 88521357598865) (lf 88521357598865)) (node (lf 15436792007) (lf 999889283538305060) (lf 15436792007) (lf 15436792007)) (lf 16443547829) (lf 8265006121918684200988))) (node (node (node (lf 13355835527) (lf 806241099449761800) (lf 13355835527) (lf 13355835527)) (node (lf 7315365937) (lf 999895880608120844) (lf 7315365937) (lf 7315365937)) (node (lf 1826911) (lf 96764271657008) (lf 1826911) (lf 1826911)) (lf 9482770506746634698944)) (node (node (lf 7822230220957885309074) (lf 12013371434) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 9002857884217955877012) (lf 1152999578523238414) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 128108608413863) (lf 3260753)) (node (node (lf 51129237020685) (lf 693629112224530440) (lf 51129237020685) (lf 51129237020685)) (node (lf 4362592303) (lf 84668570009626) (lf 4362592303) (lf 4362592303)) (lf 70926084202577) (lf 1008892088102420508)) (node (node (lf 11208532131) (lf 846754799297871884) (lf 11208532131) (lf 11208532131)) (node (lf 745539) (lf 8560181053094384680996) (lf 745539) (lf 745539)) (lf 1121531563521933496) (lf 9298239963929923944478))) (node (node (node (lf 122891) (lf 98417296834572) (lf 122891) (lf 122891)) (node (lf 97318524477583) (lf 1044943972181000204) (lf 97318524477583) (lf 97318524477583)) (node (lf 139652943757470) (lf 8781541995173441486908) (lf 139652943757470) (lf 139652943757470)) (lf 3178773)) (node (node (lf 1677910025) (lf 135802974470214) (lf 1677910025) (lf 1677910025)) (node (lf 9076653869361316282518) (lf 7305703368091958116372) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 132506789404901) (lf 3514795)) (node (node (lf 17044242358287) (lf 6493992579054663139336) (lf 17044242358287) (lf 17044242358287)) (node (lf 35738356162593) (lf 87966299275296) (lf 35738356162593) (lf 35738356162593)) (lf 140753663541480) (lf 1144046256412147824)) (node (node (lf 11342766243) (lf 738675003700232204) (lf 11342766243) (lf 11342766243)) (node (lf 14295916691) (lf 891809487940616234) (lf 14295916691) (lf 14295916691)) (lf 114852675792889672658419772) (lf 9298167915131978907694)))) (node (node (node (node (lf 1204357) (lf 9372062987713613070400) (lf 1204357) (lf 1204357)) (node (lf 97318121808009) (lf 87968178241548) (lf 97318121808009) (lf 97318121808009)) (node (lf 8120885333) (lf 6174670890) (lf 8120885333) (lf 8120885333)) (lf 140203773386943)) (node (node (lf 792721505079378056) (lf 130849870561292) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 132503030800529) (lf 1153049056546455564) (lf 132503030800529) (lf 132503030800529)) (node (lf 70925010214945) (lf 1153030364848816198) (lf 70925010214945) (lf 70925010214945)) (lf 3408169)) (node (node (lf 85232590831888008332066826) (lf 999873890375270408) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 33539064422427) (lf 999880488385232916) (lf 33539064422427) (lf 33539064422427)) (lf 8389501035) (lf 3187075)) (node (node (lf 8191075032088930599054) (lf 792708308456046600) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 141300197695665) (lf 1044923081460252704) (lf 141300197695665) (lf 141300197695665)) (lf 9224480056518695862450) (lf 9298239960631389061144))) (node (node (node (lf 1351813) (lf 9372063014101892137072) (lf 1351813) (lf 1351813)) (node (lf 3288686605) (lf 108856349114380) (lf 3288686605) (lf 3288686605)) (node (lf 991257) (lf 130849266565162) (lf 991257) (lf 991257)) (lf 70926889525345)) (node (node (lf 83418980840614172431630340) (lf 98417028988960) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 93091568025198314593337380) (lf 8560081961807954444302) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 15369789605) (lf 122053039210588) (lf 15369789605) (lf 15369789605)) (lf 3408193)) (node (node (lf 15944730714125) (lf 6051198663690790535176) (lf 15944730714125) (lf 15944730714125)) (node (lf 4362575925) (lf 1044919782924959770) (lf 4362575925) (lf 4362575925)) (lf 139654084813030) (lf 1080969471201927232)) (node (node (lf 123705863938201) (lf 999873891315466248) (lf 123705863938201) (lf 123705863938201)) (node (lf 663623) (lf 6936768495413189017636) (lf 663623) (lf 663623)) (lf 974951) (lf 8855446047466539712540))) (node (node (node (lf 1122313) (lf 98415418146824) (lf 1122313) (lf 1122313)) (node (lf 7315169293) (lf 1153018270220419084) (lf 7315169293) (lf 7315169293)) (node (lf 69825364451359) (lf 96764271755312) (lf 69825364451359) (lf 69825364451359)) (lf 3547567)) (node (node (lf 2080579607) (lf 96762392371248) (lf 2080579607) (lf 2080579607)) (node (lf 1564857) (lf 693635712649740308) (lf 1564857) (lf 1564857)) (lf 9076870068535266394278) (lf 3227993)) (node (node (lf 103914654638235) (lf 693629115579973640) (lf 103914654638235) (lf 103914654638235)) (node (lf 4228243487) (lf 1071941381092147226) (lf 4228243487) (lf 4228243487)) (lf 62129722695729) (lf 1144000076923781148)) (node (node (lf 99517145063587) (lf 1044913185854963724) (lf 99517145063587) (lf 99517145063587)) (node (lf 6376005711) (lf 999889283538616356) (lf 6376005711) (lf 6376005711)) (lf 8389615675) (lf 9150539916047970631720))) (node (node (node (lf 1171471) (lf 135801497583628) (lf 1171471) (lf 1171471)) (node (lf 131403519221903) (lf 6174670860) (lf 131403519221903) (lf 131403519221903)) (node (lf 70925010329693) (lf 999902478617788476) (lf 70925010329693) (lf 70925010329693)) (lf 3326229)) (node (node (lf 2214797321) (lf 16576774224) (lf 2214797321) (lf 2214797321)) (node (lf 3825639449) (lf 792714905525813268) (lf 3825639449) (lf 3825639449)) (lf 136904835915945) (lf 3309933)) (node (node (lf 86441664369572614550798358) (lf 738665112927502344) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 35737953509409) (lf 1071944679626719264) (lf 35737953509409) (lf 35737953509409)) (lf 958563) (lf 8264852997332330070040)) (node (node (lf 11745419427) (lf 891797393312530444) (lf 11745419427) (lf 11745419427)) (node (lf 7852499029) (lf 1044931877552914474) (lf 7852499029) (lf 7852499029)) (lf 140754468946108) (lf 9298023803242437673012)))) (node (node (node (node (lf 1335443) (lf 9150593983432754987092) (lf 1335443) (lf 1335443)) (node (lf 101716705222793) (lf 792723697592205324) (lf 101716705222793) (lf 101716705222793)) (node (lf 6510272537) (lf 130849266335786) (lf 6510272537) (lf 6510272537)) (lf 2105473)) (node (node (lf 1812111379) (lf 1112497969141694478) (lf 1812111379) (lf 1812111379)) (node (lf 8855301943827497287824) (lf 720654012952870926) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 140752589668512) (lf 130849266434128) (lf 140752589668512) (lf 140752589668512)) (lf 3440943)) (node (node (lf 102814874558611) (lf 1152996279987568648) (lf 102814874558611) (lf 102814874558611)) (node (lf 138001394393243) (lf 720660605593452570) (lf 138001394393243) (lf 138001394393243)) (lf 69826572574827) (lf 3473789)) (node (node (lf 1318945) (lf 846751503984590856) (lf 1318945) (lf 1318945)) (node (lf 9445602263833815416992) (lf 9445732852826087604256) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 8389566517) (lf 9150296715071022415900))) (node (node (node (lf 2617368583) (lf 135798812934152) (lf 2617368583) (lf 2617368583)) (node (lf 7315218469) (lf 127550328487948) (lf 7315218469) (lf 7315218469)) (node (lf 8255152219) (lf 891809489417191472) (lf 8255152219) (lf 8255152219)) (lf 70926620958785)) (node (node (lf 117108257235091) (lf 98417297424420) (lf 117108257235091) (lf 117108257235091)) (node (lf 103916265447573) (lf 846754802519474190) (lf 103916265447573) (lf 103916265447573)) (node (lf 16443547813) (lf 140746079174748) (lf 16443547813) (lf 16443547813)) (lf 3547567)) (node (node (lf 51129237069837) (lf 666607517010395144) (lf 51129237069837) (lf 51129237069837)) (node (lf 8389107741) (lf 792718202986954778) (lf 8389107741) (lf 8389107741)) (lf 139654017630382) (lf 1117024657037197379)) (node (node (lf 123708011454617) (lf 1071931485487726600) (lf 123708011454617) (lf 123708011454617)) (node (lf 581641) (lf 8191147092427720228900) (lf 581641) (lf 581641)) (lf 2023639) (lf 9298239962830412316700))) (node (node (node (lf 92919001325701) (lf 98415418376200) (lf 92919001325701) (lf 92919001325701)) (node (lf 61026184060971) (lf 999902477677985804) (lf 61026184060971) (lf 61026184060971)) (node (lf 105785658228184424664121374) (lf 8781650074967428808752) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3244301)) (node (node (lf 10268893319) (lf 135801497944112) (lf 10268893319) (lf 10268893319)) (node (lf 1564851) (lf 738671708118220820) (lf 1564851) (lf 1564851)) (lf 8121032807) (lf 3277149)) (node (node (lf 103364630364308) (lf 720650709988802568) (lf 103364630364308) (lf 103364630364308)) (node (lf 17114341567) (lf 1044919783193903130) (lf 17114341567) (lf 17114341567)) (lf 62129454063665) (lf 1080962876280012852)) (node (node (lf 810740302977712260) (lf 792714901499052044) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 7449731143) (lf 1153011673150914596) (lf 7449731143) (lf 7449731143)) (lf 139654890217658) (lf 9150593959243499175976))) (node (node (node (lf 783713206245908614) (lf 108863664209932) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 1071961176731410598) (lf 130849266335756) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 70925010329681) (lf 108857825820742) (lf 70925010329681) (lf 70925010329681)) (lf 3195163)) (node (node (lf 84122774184073) (lf 130849266565171) (lf 84122774184073) (lf 84122774184073)) (node (lf 8120639513) (lf 891794095449096212) (lf 8120639513) (lf 8120639513)) (lf 136905372803241) (lf 3285391)) (node (node (lf 105014166282395) (lf 891787497708011528) (lf 105014166282395) (lf 105014166282395)) (node (lf 96718788228421268288241696) (lf 8560081971703559094304) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 2007267) (lf 8855220865286147522584)) (node (node (lf 8486285992611741450374) (lf 84669643309068) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 134154714497172) (lf 891816085010481194) (lf 134154714497172) (lf 134154714497172)) (lf 70927023726687) (lf 8265006138411358617658))))))
set_option maxRecDepth 524288 in
private def p20817 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c6e05180cc8e3317741b283228e2f0984670471582e61bc4387c00b00f11c360278ce4843f130c1d9420f841e087c1774707809e020237cc04319e51bce1278d6a8de301c468745c384662fb221ac4350f0d08c603982308b6716cc2e146038b6a180a302c5b50c0918062da8600822b01c408a411980e2046208bc071022d01f6037807c856b0a8c15a42b785460ada15dc2a3057501e6037807880eb01b403a46bf85563522358c6bf0d610b4e38a82d28d671c5437846858d661a1233bc6b30ced19b6359866c8d831c6436046e58e0e1bca36bc71d0e351a76391869c8d0f1c8c34346d58e1e1b5a1f5c71707d51abe38b86ae8d8b1c5c37c46c38e2e1b922bcc70d0af10fae36a83ea87a71b141e946c18d860f4a357c6c107a50b4e35782d299c30f840378ce099eb0fc468d45cb861e172a214c5b90851334e2dc8cf48f1716e43c54cd18b7a33da193c2ab064d18762dd861c8c3316ec30c45cf8b72173a2e4c5b90b9102ae15780aa85970aa416544d98b7a1362667c5bd19a5136e2de84da905b16f466844d78b7a135a0e9c2ad03a51bfe2df8cce881716fc205440d8b7e1032208c5bf082113f627e882c8dd31bfc3744d89811e361e0248d85805e33a26c1c4c90b2d36060bd82ee9aff040c016806284df09bc0ff470184de0bba375c6eb0e0112ce25984b90b2d35f62ff852a9af709dc29c4d79872a35d60228d749aef0e1413a829e9aeb011c1774c018a1614aa5d3c245180101ae12b8245174d01a6034801500d5349e2f684488d5b03dc24481aa8d5700b469341e985a615e435586ac83c307a400c81e09ae7013413c80829ae316a42fc4d6f831a0bba6b6c47108d9089611282ee9a9b193c6a686508cff1c6433f4b85805e08740f44b219642282c4fa813514b92c86590813102922d1a590cb85027e2c826b5c2511645197638c865c9ad3094411b8c06964708e451a49fb80360202192c2ab06c60c92099cb23028e04cc0a589fa96472c8c0a9814113d92c8e508813d1645359e24784489ac70fb42cb4d439a860f546b18a5b04a231c26b2c4bd03c9358e6a183d50ddf093c6b1468b8dde1a2a6b1c24d14f935860b3847d1abf03dc0d34d5d888e356e36d86ca9ab306441cb46718e3219c26abc6610d2206aa6aac0f3016519ce387867286470aac191467d8cfa1c5c34646938d661a4a6a9c015003a078a058c0f1004e027c0584d518c2e11b26a7c60d0a7535362d085f89a9709645344d498bb60c8a6a3c4770891199635986649a8b159c303853a8d231bfc34846db8e321b6a699c4991a65103e2df840e9a87350c636823917fd350e1278235182535060a584489a7f010c04480809a7b16fc2dd846e9a7716fc2dd84689a73132c2b485389a6f086c03346838dfe1a0a69ac56b0a7534ce306846c9a6300c403345f38be217cc2cb43998ace132c29b438987120e641774d2f855e0ab40104d2d890a124c5ca4d2b8212018a694c1dd0765349e112810700cd34960368029028601d2691c06500c60c340864d218306061c17746f78dd61bda68fc03707513476186810e9a37038c206461b8b76186a68cc0a30041345e1fd85969a2b282409f8b7a8d8f1b1c1e94d138cca1acc36945cd8b72173232cc70f0cb11bd638c86f49a2313441d94b3f82922cfa18dc2a5063533fe67f837c9a1f110c0b981169a1b118c1d84d0b8dca1c5c36446a78e2a1a9a684c36704f9252e09f894a8573066c15c45cb8b7213f42e547d386d214e2344c17705a61f4c34446a982a227ea32bc6570d510ae615182b89a0f281c51d813513e1341635c87138e2a1c4a167c2a9059d066e3528710832f065c173819a9a07069c57dc65d0e321a3a568cad1027e2bea35ec6570d7919ee38a867a9a0316e42d383070b9519e6352867899ff1adc352c71d0d4903ae07582ee99fb0aac2dd85dd0b2d0b2615482c8859b0aa41664cfb97da2fe412b8a3297db08f411f8a528baf09645f643198bae0a9418c4ba59782287c141c24517490a0614082e5050507fe0e781fe8ceb1bfc33a45fb82fe05ec09482ab0646161417745f78bf615f42fb4cf98b7e03841f6840c905b16e42d1878a8b17162c26047d98b721f623edc5ab0bf110762dc841c873f16f40fc84a709ad04462be858d07fd042e08882db02150e761cf82d707391f6618785a50b9d1f5e406882d0c7a20c23eac80f106a189441b4397814604921c3c397070e0bba34fc26d05a61a7c3e9c7150d5d17462dc830f0ba108ae070810e845308a416c822a8f170c3c2e7441399f21e2c3c784130f2510a618885d0883b0c442e74417882e1f6c3ef84130fad105e20e87d9082e1f5220ec41d08521f4a67cc7870f1a105c3c44787883a10a43c34cf783f6129426b4cf58b461722679c0810106019403180e706ce0c340ee46df8cc21a6e37f86de8cab195434d4cf18206032a34cc7190d3133be130807a83eb07d434c4ced83de089a03dc06f00f533ae11180648e170c3411346ab8e3a1c2a351c2d30d461c8c3554ce9842e0192673c01d19cb132c1d94ce381e2069a670c04100f5337e10e806499bb196c333c7170ccd336e08082ee99b31c5c33e41f58e3219a20eec5bd03ea0bba0ecc1d903ba008266bc049076533562dd853519a707ec26d4cd183ea135a667c0e108193336110821105dd) (ReplayFast.packedGroup 6 0x1e234fc34f0d3d3a3618b8141023105ee053817b02493a2e16281de9ab305646ac4e898416073c0ef4e87814203fc0684e85842e023c1504e839cb6394a296c6d10d921bac361845f08b6058c2008087076a096c261852c9d0311d473fc3d707d139f601883a89a23013c6884e7b87b2151c1f442c783c607840e882c70b2d39e62208135022d39de0a584790876349a70ec43b0d86199c23c8de702da00e470e4e758bc2146a739c0e7081933462778cd08e4f112439386e29c3316ac1ff4de983121c1a028c0511bd133860c8812a97f3007c00c80d0976f013c1d8483385ce0b5c0874823802a37da40ec01f03c9206e6fb80608fe305cc5f647e78b5617d2063c3b3081d02fe06380bf00410cd619d833d066a1fc2389c2590e251f963f28c3104b230123f2c245048231e23c7c241049a175c5fc42478fca1e3c12347e58fca175c523824314651f962118a528e2709041298bb28baf09142eb40df81921c4a06dc0df01b600823f1c3db00f51e3e12884228e2b336433383e50e291e361e18c428e2716c4166443184b2095c5db4423884630ec1298bc0884709341248bc8848f1c4c53182471459106e20d84230f1a10c43c74423886e10cc411441b8836108421187928e430f6c03e4203840a080c4bb471384a2092c1278a208caf166c70c44e78cae1c8221ac7130e0910ae02883b2883f00cc0654419877a0f0c1e489a28827104c21a842b083e106440f442b903a10ac4114435885e10d4212881a89cb228467088ec89c7139427384eb09c61f92273c4e50fce139c41944e589d213b427287e29ce335d40334e6f87f239a2736c50b07b21aba6dcc55d07d134d601d8db90cb52f963068d34945728ac5f2446182c610042304e6b8e1e045a734c14f1ca61b7c2234e6780920ec2732c43b07ae1b0270fc0731c3d395632e86671caa01d2072c0e501ba018a731c18108d539865e786f980621be272fccdb1b9d36ee2208dba974f0fe45d34e5d8d0a1b8a72dcd1307d139660838e57857e032a6e7c08f1b9d395600080789ca700a40a78074945728ac1228bb09ca3356c1f44e4f8a6607ec26b41f7804234bc0fb82ee9c9b0c44087460186b21802725c015003a079a724c27b030e0212723c04919c913f627e87d907511e2e328864f0b421e2a322c5d90c8a17d21bfc04f01050d4e1a9837e9c8b15f42c08463081a0b9c30d4e4386a20dfa720c5d90c35351e21d8d469c7f000403a4e139c260e5a14fc569053d345e1fe8d169c7b009471dc14900e938e6220844687a70f4c34d84449c6f05540c083969c6b16e42804e3399ba371a718c39b054138be33686d29c5b11043604e2b83121e1a69bc1071a6d38a626782ee9c4f006c0334e259bae1172711c50f0d5d388602083e100f11f3621b87cc9c3f143c3604e1d88ba10041d846f980920ecc37c83b099df0f9c6774e1b8bca123c2264e1985f216ca70bc26519c109fe175827e9c2b17741b286189c270d8c09446d78dae17ba708c3ed07fd383e0b684791bdd383634d83d29c170fcc6f3866d0dc538260b28bec8cd719ac03e4e07814638160108e0383f2129c0e94225842608926d5ccd91b5538061f186ae8e030204380808285970c141654dff8cee1b8a6d9c0870327064c0ca82ee8e030d9c3804ce9805e010c0458ce88d630fc420743f388f236ca052c0a5080a0fca18dc31b0af31ac42bc4dfd82ce110c08b4dfb809601341774d6f831e35ba33ec44102ca045c33e81a69bf3128c3b346838882059434181169bef00740f24df58c1a128a6aac3f91aa937ce21681a69be305b423e8def9bce37b60d3866b8d2219aa6f5c02f00c6019c10b80949bd3014c1774de787ca05b403c4de580820f840b281311bc701e466e80748ceb19d433046818ce61a026e9c5a71ba50c2618482269bc30f940b9807c83af028c06581d70041377e06585b101990c962ed83249bbb062469f4ddb811235cc6908d3e9bb3027c09b86f0816f007c04d81df056202da6ebc6c10dcd37461f28dd09bab074426484a89ba70c1c2e640d5803e078a067c0d5002e033a1cac3f5174d0a7e046878704ee35cc0c381831a4233341ca829e9b6f04dc6db4dd182e601e26dfc0311b7d373e10780609b9b336c0344dcb8ca6194430ec5d90c39372625284d69b8f0f9c13287229b8b020402582ee9b870fb42064dc1888204626d9c43b088d336e0848cda974f10ec6d947278cca01d2301c68b0e4e180a52dcba714b50e6630683989b7f01240314dad8db236b26dec60d08d136ee04f813b022d36e633380788d071a0c33580789b6f027c08b4db589960eba6d9c473088d36c602480209b5f33e41d84dad816610cc2234dab8db2111a6d4cd7500c1131e0e884c69b4f339400a83a89b4b05541cb4da3811e088c08180689b43023c111829e9b3f010c6874c71809e096c0434ba7974e31c238dc1550e35367625b84bf0b2d366e2d184f1094a13026ccc60d0c9d365e080820e9b2b0fe42234d93841e01a26c8c031009201926c6ccd90882363408b42d385a61c926c7ccd9088204646c6c0130d5d362e04f81189af300bc10b80609a930e146bc4d1b804a01d2687c0891afd33de0468277010533ce265853897db00ec03c40fd81fa041417744c7896a131c2544787811a09dc0424723807601ea38ec04f010d)) (q (ReplayFast.packedGroup 6 0x3e0e15482ad03bd3dce1c88f729f0309d4177497d84b225f27bfc14902862502137c04f041213541374f7d8ada3de27bdcafb00e907fe02681fe9ef30e4414e4f5d848a09647ae4f77873615b46d04beb97d6151c5ef4f7582a604f45a74f73843215b41504bb584ae09145da4f71871e0a6a7b7c4cb1b6a10ac29b8385081a163430d497d848a25f27b6c08f1b093dae2c685f490b7217442d82ee9ed3014420483b498fb023c63e4f678a16151428d4f658b7614f27b1c43b0889007e162801e9ec309145734f5f847e302a00fc01f1b2d3d76689897c9eb716e42dd86509eb3091460d4f578ada132c7ab842b1df633326b3c6510a0e17f46b34f578ada3d5a35fc6bf0e32193a6d4ccdb1b513d5e2658ce50a0e10ac02985c705de3bee13a860f0a79359e261852e8b6f17946b345b58b6a16dc2934e87858a3bea05bc017016d0336066840c8817102c2c083ed1e2e3a1c0ad82c89eab0f8c77e4f538262069a604c47918113d46021808919bd0186021808900c2376a7a7c23715d93d361c9815703893d2e6b7871c8a9315242ab8cac9e930dec0d54f4783a2008256fcae7047e2b7a7a2c1311bf93d0e11b8c1c97eb09145fa4f2f87b23cba5fdc24517f53d06122897a9e7f09245e84f3d846e304a141c25705053cee27a857095c709145714f3987ae330a79bc24517dd3cd62b0855f1991337e0178cde9e67092411b8bb2852f0f8c14b4f3181ea04ec0594f2f8a1614a2066c3ed01993cb620081631b8137361128dcc9c4701cc7114f2b8bda05042244061805e04240304f299b8608aa793c3ed0dfe032a00fc01f083d3c9628583df0d5d08ae67a80d3019a0c141154e0180e63802790c0711e41259e23a89669e4711942504dd780e2110c6eb8efc9e431104736427f85ce09fa78fc2a9055a079278ec48d18a53c6e0028e789e3319fc73c4f17805a03fc05080cc9e2b086c10582ee9e270c541184f1182b204a2785c6d10dd63c2a631c5550a8e318a632c5550ab23192787c5510abe331a786c4811a5938a63558e2907653c2e5208ef98a223be2638c16318e127ee0c889fb02553c2667a80209e0711047814f07847228da782c2c5068d3c0e09a84469e0309ec0ca80869dff01c42208ea31cda1b226b6cea31b1a1b2237dc50b0d961bec73d852b0bfa35b20ffc4cd03fd3bf60b3844308b90e0e1c185f30c953bee0518159083d389621d84791c490a5e03882969df3097c2944ef7891e0dd40d44ef5808600bc69740d5802e0352779c21505820782778c1611b8a0572777c441027e1122776c2c502b60e3c1a64701811a013c38381830e012e7e2de85bf009e0ed20c3cc11047a2f3a03fc08d04e6061c03f4959888210ec4ac4b9788ea122c5cf4ad9972e053c56c4eeb8b7a0ed2774c14907e50a5e22186ae8523078472582970522020a700c43b0a223802773c2151db93b96220843b16a12d9e15782ab02512c765b3813f163932e624084971971018610d80609dc7028c0ac8033058a034a73fc4811cfd3b863658e809cb7396c03a4edf8312021276ec2bd03c13716051812a9a4334846e24edb809e0eca76cc5bf01ce0bba08ec347023a0d3271ac5bd1c693b5e1c3829c9dab1b143644d7d87c635f2769c0dd0219344e16281e08a4b344c75143cd879a14926c9c08f1b251a0e09a868283af00cc0eb467d826a19f26c7c0711b1d36360388d8c83370be40cd4e8d88823a32753c4991d4d1e3e194878e8863094421845d784a2175a72cc02d1cb101ae12c806a87d70e8c1f54e87805a3a1a744c02f1d113b460c08d3281bf0c1406f4cf58b7e33d22e5c5a30b953aee0ac8eba9d9f023c1c782a09d9b03740ce4ecb9d220082034c21d00d1370621d845c8fa7058c09545238a46117a292c43b08ea14842928e811a16117a38dc02d014635fc0818155011e019c065830303ae089a153c02d02061c6a152c2a7054a37021c2c7d30a6d071e0bf8385038d3a2e25284f31059395e07e8e569b2f00cc74548ff89160fa2468c4bd1a3d224e44988ff048a2342091c157063a05fc0914d939b26018c6cb80649b27011c0228cdb1b253b260c0815702493b1e21d8e689d8b1b8c3328e529af3002c3478671016531f60818d788b9b0c442e64a6794ce31f2761c08b008633ae0188cea82f705ec1774ec189263a6205ec0bd00413afe01d8de6981310ec2244a6794ce091460443dd874210ec1ee86ae9bd302346f44ebd87ca3872747c16d07ca11e421d8e8e9d6f10ec7004def82da37ba0cdceb70336195a75dc0a302453ae6070810c964304dc09d8a86826704cc59042cb8b62032416544ff89fe174275bc59b056d16b62d682c89d6b08f45ba4eb3847e285a5b2c24516c93ac612b8245175517262d085c89d5f15545284a31948a2a6c11f8a309b9f04443f34d35830a062c6e745a787b634d468d41db860616bc0ed82cc860f169c18385ce9d5b06b46994eab801e01ea754c5a508390a160fd82849d4f18440c5846c9d1f3a3c22e4ea58cda1bb23f8c3e50fe13a8e24683e89d4305146714e9f809e1c1c1d881630802117274ec04f01ce0ec274dc65d0cfe01d40028dfc9d3303cc0d34d37805e34da74bc1d3004114b602786d10a5a1bac1e885269d2b356c2244e9384ee0dfa0b4c03d02d201e2748c01d073e0eca747c6ed0cda) (q (ReplayFast.packedGroup 6 0x37f45eb41e7858a365c74581e6834b1b0c0d28401048a30647aa8b328c23013c28e80a31d9516be0788035009e2edc1d98cf5099e132401084bb0a4b36cc0e944bb84b2296a14ac6530c9e171c30882ee825f0a5438340f19f86022c078812f0b5e24f43988910843f149471e412f81e2151c04585af0976042c3c4890301e604bc249821e825f022c09786bb032224123c4c08b0e623ef23c2c0071e411cc6692865d0d963ea225dc5af01e2142c045810b0e62240c249891701e6245424e814509751de61e189188e63142c045806d1f521b2c364865d1a4a250c4a08f7f1d6e1cbe00380748e27245421d8e7b08bb013c1d984c3176e10042a383d90da21b2437586c31e5e31c422e4295852a1c72362c3c315091aee383871d052a0a4c3bc81a10f09087e027821f0a5d16be1e280f08a5f151c73d86d10da61a4c37581a718e23cba22bc48d09022a0a078c0f108ae2c2c04583c9127d115e0788fc30a3a022c22b8913134600a40a1804f1a4a095c32f89710ce600dc07989ab07f202cc04d8eca88af03c422b819489772e9c398872f1f4d115e07882cf87923d620d2c47d1f9506561e48a7a81e33f0c04584dd01e224fc48989a30052050c6928bb70cbe198420086730daa1a6c4d580f307f2122405d8439089a17b42f28fb9033503c67e180f115fe279445288a3009e00945db83b3099e0654204840501ee1c4c58380750912198434881a702c61c74147827315be0bbc25e84bb07fe347a0cacfc315fe013c1d984c3176e10040128b0907c61c4c583807508f210ec297865b0cc22c44361869b0ada116c73b8c090bfa296c2f08391093a193a078c1a501e2051453b40f1834a03c40458fc314d2013c5db8457076613242678883110a29dc35d8409080a042c1fc86c50ada0e1c0ca871d051e09cc17782cf0b8e0c4c30485090b5e165a0cac3870ada06542338ccd059d1b1653b8a81094617943c48e190f291aee53b808b08ae142c53c83e3087628e4039810b093a1cc47068ba68d5b069c6e086c30d1914be21d83e30a1615142ff85b70a4e1b1436c4457891229da0d2c02701e23f0c14480770286349432f86610ce61a4434d81a508ae113c63f848907f21ab40d38447089a02ec059835108820ce42f282f3013a05e41be868b0d75115e7e18d250cc21a6c0a18c81174e31fa0d2c1a5079614bc73784568a5f122422bc245182d069602783b3099e130c5db8b9f1a4a1984348865f0ce6198c375814301e2142c045852f0a4e14a412d871d02c6039c0d381a50c62042c22b88f10ada359e2448ca088af03c422b4b4f994211e4654452f809e0ecc26484cf09862edc5cf81431a4a197c33986610d22198c37580f10a16022c2a085450216115c204840511e206ac0d3836d02c6021c147825b04e614bc2fe8b4f059e231612288c4859f0bbc2e385090c960c4c25e84b90be60b3a5a7c245184123c601380f108e2122421388f1194202cc5a7838703223e0c043828f0b8e096c6b3445788ae091460c4fcb8912326222bc04f0766130c69286610d22196c33186eb028601b4285849d08fa069c39881630d5e021c22b825b0a5d3f2616b8dca89770b0c25d81e09f0735bc1778273010d1b7e36f844c9ebb12f410c8f5c9de7090c4854db3843212f468941f79f06086444540d580663bcc0f18d5301aa073c0fb8db2969f027c5a74fc3876e3f0c0458fc7877e244a7e2c191010d3f0e1db808b077e260412289b09f83064423546cf8d9e3a8a7dfc48d1d053ef612289389f77151c2a589ba9ceb12ac73a428f810e0a3c0404fb98116095c4894fb7892e153c1f44fb5888204d42db4f678bca3d9a7d9c23f147d3ec600882309f4f3adc36c4ce982a20dc62f6844c811733a404542d386e20b4a761c6650dd9398611e8c1e97b33e9c330408b8086022c0c3c0311a5d022e0458ec3030e2f6473083c30df229a2730c6f914dd2f667618187179f0edc5e746858d0a1bb25e7c3bd14f5061e761808b030e2f3c5ec83c31cc12f6637c8bca979f061c76183ab17b20ee45e74bd9830e3b0c1de8bd8830f08f40c38fb10786022c37c8c0a9f630ef40c3cec301163ec437c81869f633b0c11e83b718353ebe1db8a6e979f0edc5e74fad877a29a27d5c0e108213ea62498e7a83ef09cc0fb4fa78d362e9a7d2c23f147121ce439887105dd3e8e0178f829f1f28dc11d8a58980b123423a8a12978f0f641eb8a90968f04dc5a34bb182923e3a58ec14916392b5e6028bb104822f1a568cad1027a054c56b4fa1919e08f445f4f9f826205245a74f9d81ba06627cdc12b024a055c1914b6996d2095c7ccc245175132e62468cb89f2f123c64c471382860524583406b80d61c4a4abc15b058a0d124a5c94b029204c44ab4f959f2a04f40a98b5a9f2b2d2409f8c729f1739e406a47138e263e2a73cc21504120bba387c1650e1e39e20a3cf95028e054c5cc4f95970e05246394341868204aa602c23d04a630127c9c2eb05b20432143c2d9050d3e461208988913f04fc38a428785ae0a1a2fdc5fb024907260ad838f0391227644e889f0b2d2b261ec8ac89f1f04c45ad4f8d814605540654f8b979208f46034eb5973204fc5924b69982608f45e849659d6a2da24a5c94b12c93e061388f809f1305641cb4f878b7a16e42834f8584b63df2150c3910541) (ReplayFast.packedGroup 6 0x18f431d862710190d9e52e89e1027627d2041c08306ce02022c1c58315b228522c1c583150a050c5894583828a05244f4452f805e37dc03344e5827e01d2247c48f1e9112ee1f880e30155115e01b82190a89045e33f811686e300b467842ad8f0a0dc445382ad11c6115c01182a9055e040c065815b111e0934473437186e20ab447184bb00ee115c47e83c510be223c729865b0cce0a5c27244bb84ba233a156c2ad08ae0a5c3c242ad86e201dc22b82e1055a0b8c157802100aa150c7d0888e86e3228422b82ad055e0084027821f06e2217a22bc0310f090eee23a8ec686e30eec47640238046085617082df05aa0b8c10a8251047221ca10ac88f046e233a02fc6a70e49017602f805d0041008e10a84570a5e008c2c985950b06163c1b88713076e22721b8c73100470f6c1b8802302ca04c42d385b7097601d400080050d0621622dbc5430b6e22fc308c245117116de12b8fa089e71b2c72a86c88977008c0b283710262196c1ed866700f200e433086910b4e0ab415780211d8200d44214023876e008c25d802306e20f6c5b3812d09e6196c32e86670d96184435d88550b6e00e442c83db05c20b7c16a82e3091a3a8c73d855510c6339442d45b785560abc2db46bb85560abc3e985a68c23217c2d381630d7513ce0968d251a36210c42f815904b2214a011c37109e6196c3088b67025a01d4011802b052e150c45e4611915a095c2a188a889e7199c1ed82ab055e184403c816309e61c4e02481868d770aac157812b115913ce09588aa86e313cc389888f110e1aec333837107b61b2475185551116123473d88951c8e1cd235dc3db0d7513ce1ed8165110e04d4220872f09e51e2636d83db00de123409a84411d461b0428a84488f0b0f1442f47378d9239ea39ac3b710fd1cc61e288408e5f199c66c870e8e27058c15582af025621aa35dcbed00f220f4308c039030d16de3e980788a5f0854436852f0b6e0f0c45a45b78062088c45b854504ae22ba2a2c2ad055235922a1c2171f4514be1e2884688af085404582ad055e115c0278021006e0f1441e8849047a212a22bc3c508ad14962b484cb0762119c29e44f3891a1a3436c81a7085a111a25dc3c51089117601a802088af022c1db885486e30f1441e4297855a0abc6d8421f8086061a10ac215078a213a10ac18700920edc4694209848a23020d2ccd91d1903c60278bb7076633d42678e9680b33f0c07881a500b2082410f808b04290a4e1218a36843f151c1ec808b078a26940a482591d46266c36586c91ab219744a9878500e9082602c81a51f86022c1048215878a2442104c5470a16022c0368209134e39fc365865d134a05243978e648413151c1ec821f025f09146064059834a022c02c812f042a1de2097c12f00b2069407883c51f521b2c364865d04ae00d4027851d01163a4401080a3129601d40038259048a082479089828413013c01a8d2f011625341048950825f0164078851d006a03560278bb71d223c2202cc04f034a03c404583b309860a5c02c80d509260f1448a8905026a151c1ec850b04563bfc297816303461c1c38e812f05261cda115c1351ad9016607881a5052e022c22b80590e26245a02cc04f0766130c5db80350a8e022c73d86d10dd63cbc12d871d01ce127420683fb075208ac27784f3025a1f7402c852e852f022c14b80d5078a3ea44a586cb0d92197412b80751eba001c4b982cf9e42253214bc08b052e3ea412b8f5d12ea25cc240843b08b90a5e02783b309862edc01a854701163c3473d86cb0da219743758d1b1e5e04b412d822b0e3a0fec7394215878a0692004c009001e39b20d2cfc30116069410a8419190508567e181a501e2352c52d8db31ebe2f2a0d2c0f10a3a022c0d2891310ae12ec10a82cf04120a5a167c08b1b660a5e12b8970842b12ec036850b0a3a022c4d683e3006a08544d785431356052421d8479093a0dc44aa8297059e1b6420a844686e311e402780a302b200843db8735073e04bc1da81630802389210ac0350116013c5db83b31356100426484cf059e25540518524841308247488d968413013c5cf8209042a15120d2c1a506e206522d7c68d034d0dc61b881a501e236cc7d28a248a4b1494010437186e2296a14bccd9052e004c6fe4371834a090c51c42cf88f2059c6eb8efd00263c64373429581460c7c78841e782960dc2019c03303cd069607881a5052a0b3a2a2c193051d146628c8eee852b009402780351a5e2e7c2858bb70766102426780d51f3e01d433186f70a8a0a54251846508c615b41c3871d051e09cc17785c70a1239d43254295804a03547cf80750cc21a6c02783b30992133c5db8405081200d469784bb1b660a542b684ef0b5e0ea41fa85b7194238e45ac4295804a3e7c03a86610d362e7c14a86110b6f095c5958bd5088216da308c25717bd16be24a8d668a8b013c1d984c9099e2edc2028409006a34bc5cf851d0a8215142d784a308ca118c1c3871d051e09cc17785c70a12192c25e85f300d516be2a0804f076613242678bb7080a102401a8d2f173e12ec6d9829517d608fc6104295872217cc14a40d5809e0ecc26484cf176e102401a8d2f173e028c0c88021051e074c25e80d4834b03c40128035009e14742d786111f3e01d412b865b19b212ec0d283b5073e008404d81e71656)))) (q (q (ReplayFast.packedGroup 6 0x82445d802f0b260b8414b84da8773234c46c8543077223822a1c20909da22ea22bc84f078a236210ac3370f5a2062104c87504ae238a0fbc2df03ee085410488e285bf0b8416f82d505c621cc15681f7047221d20fbc1f7055a115c308886e88af0ab411f825710e107de22b8543055a00dc0fb82451195150e3d282ad0a8620f4122884a8f4b0f1c15688c5110514ce2998eda86e311e46e042a985520abc1b847138786222a2a2c8d911c21c4c1dc88d289db08742a244eb89220cf2274c4e90f4e13ac3de44e989da13a43d2445596fa11545bd480d901a341c33a813513de08fc4ff480d963a052409f823d163d186e1af861a8fab2f747308a7e8fa709443ce47bb8b120ffa040c02f01011ee609d89f28eab1f5412587548f6b2ec475a47b39e9e2bda26fc02909bd1e8e4b2825716c91e8658a8b2116b51e761228bf28f371f4c543824b144d1d5611c8a1c8d53059427946759d662812270c80d0fa9020610581ce809b013404044df829e394c33a80ba818b113c7d580c488b31ea46b5814688a31d543ab86210ea507ce22881f2846b051c52982351481115623c847516f1114e23d8d2c86cf1ea40a9814113e50d761ae8198839f073c0f1413982720d9c568814f168d0d9e09c836688a3137c27687a283e71e9c27087ba827307cc09c89dd0282279a09cc1390d5107ce0a68ad0818b03140f987b308b21ee20f9c45508a61ed2062c79d0f3611443d040bd818a02f20f7c1f303dd1fee01383f91e611bc622086f108ea36aa38ac1650e2a16ba291c16d08760f6c24686690d961b9c03e85231d45145628a8c088f53188c5234789890e179477747118bca351a36bc16d1be235e43d4465787ca210a2d9ccdd1bcd166e71e81491aad162e1ed81650d0601e400986690cce1b243c441ef83de00822bec59b0cae1b5c38844358afa162a195c7fb0656202a1d6c4350b6503a667a8021075a03a420848ad830a062c78a433d867a295a455c17d1a7d22a61f281491085229e75e865b1c791fde4198f9c8e6f39b439b46859b761a146e047678bee1d9a19fc27b010d0cf6634824517f90cee19d833f067a1fda21ac4350ac92296154830305dd18761b4861c8573166c15c865691470df468286568fab33ec5d247ab866e1f543d588129143051c0358a21047e28d2175c2d905d6043a424cde71c5e39fa3c7c031040b012403342018402081451546238f1e212219bc5fd0c45083617d833683ff08340ff45498aba152244ec251050522562ae8f0e910f1574631487f8aba319242ac48d172d1c065cf87008df3028c7094545806e1512358c21f0df11196073846481c7038c35842ad855a23ca429c0511a5114b61f1852c858f3c7c1634147828e296a2d3c4851b29051e53183c5133e21fc02485a7028e214c03a802b17922284165c031097a08741d481e1059634c2429c5a7078a267c0a38c73170e123443f80490cc2197434886cb10a630ec0458abf07b63a8c1e1854118f2088c69880ed03560db414e887f078a267c024865d0d96214c61d85a7170e022c55f83c318f2088c69886610d22123407681a7076203840b1865b0cce0f6c66c870f1692197c33988e911ce096c3f180010016355457e8dc506c238a2429c3c5133e21fc42983d9114631ea429c5a7170e0f144cf887f1d460f0c2a8885290873874747865b1c7d20c60be808d0e0d169e4438a6310fe01240188c73108620c423a843b07ae39bc57e8d7f0206343c0478067157e30ec42a8c7b0aa209841f486c90846199c4238d371bc2169c5a4484398e621fc44e83c5133e37740248abf07660f6c242889515fa35fc71b810314c6023c5a48f9500ce30ec22088431147391c450c3c318f1210e63d8e8b0aa2210c1d4489590fe0f144cf804918e612146ee8abf07b6298c74183c318f2391c63d8551112922760188886912b30ec447c08f19d5221e1e2899e90ff0edc636485390a631ea436c3e500de199c357800f1bcd21ae2a38f2e90c70124714485f8cb6216e3618e9e90b30e847924857827e0f9c0b28d8d0cb638ec00080050d0521561db83c318da214e7238c789093175c60382371875210e1f483f51ab921060218ddb011234aa418ca5b108220c44218c6b14be211c63b82571789211e024821d097a34c4422cdaf1cf91aee36586bb0d91210e1db8a5a90830f0c63a48319062296a41dc59109810dee1bd8a668aff16442bf83fe8a6714cc66848398856370a418c3c5133911962328dc2902b094479f480d84a23cca0e1c10302b6070a218c25117dd108e21884228033007400c80648fa709241288be08f5b1eac3ea86278f561f4a311c6230faa1eac3d646238c4e18bc31188148fa718e441d47ab8c7a18ac3d547ad8c4e188440847ab8c6a20e22cac2e30b2a10323d4c47d1d311e160a28e0e8e6b394c0a78bd88e6310ec737472f9dd2052470586e30002199471d453f8286340c69241a5834a1b6229cc53f0a7218342ba47259de2049a0fac1f504611aee33f86670e1d1a9e02483b31d160192320c19108d918ee24c8d988c5b15441ec83e88b6f010c04345a782aa028c0eb8ced0041102e205841089f3169470843378346390a19ac2d909ad0cc627c8cd2865b0cd419887a9065a1eaa198c33706621eb22c7c58f0b4e202431788308b4f18b432088168b1f) (ReplayFast.packedGroup 6 0xb2a467c2951a2e3b8a465c1031d0d12b62f584ad0a35231623a8f6283c71104795401d911e00740f1481d82ae0c7c0934017802e2072289c43f0a25230648e808b13b5228e451897691571e2c7184117822e3882110c5470a9e2a6a075ccdb01d5084672c8d74832708441108192853f15a414f48198ad207dc11180311f0e206214fc2770c4e0a7a420c3c5121916267328ee08107010c04480828b0f12340a48e5a8107020c022421f8cba38ea055c031008622ac69f8089043e21046cf81831ae6018c03285870b1202ac0e9805c8d133a0c570409d813a1a2245fc6170a7522f621d84751d2a3a02451c08b1549220e70f897a908715542a58c66907b170c738482383963c4a21ec5ed108610f21b9c373067a0dd43d4446b8aba11aa3f3c23314811f0e0768d308d830fec14a84b2887b17b46a0431b887a0c6a289c5130d810dee00b8e2686e70dcc1bd47c180e238b23d8c3b70b9728342e58b888597354c16541e3844600c425e81e28f4f09145b846fb92d21ab6122895e80d316f42dc8504803300c425e821d19be01a473e80191046032418286c68d07183424e434186820492326c855173519162ae87a68c5f095c12a8a0a8c4f16f47b24625980a284230ecdf508dd064e0c980868c3315742a88ba28bbb054c69345cb848a2db22cbc1e303c207442d8859688bb028c22e45c58a6a1872166c5b106060b322ddc3c3136916a613287208b4b05cc1f2813f1bc5168e76d84c901e1164e24e87628a933a0c1e58e688177212c4f240b58176001405a41fd80820f8434180051bc907e60fc81fd004114e629c8131167d14e668a87a48a3f193432944c18672130219dc1490675134e20184d289cf05b428f44d380823a3a260c59f056e139c2f7419782b2065a145c28b0aed12d62588c4d0a9232aa258c895110e3182235c54714a9097e235826104be2aaa235cab504ca2fc21f8c5c50b2d0b8e17183f0836315840d844698ad6164a08fc351023d0f7e1d083de87df18bc1f74279896a37520ffc27903fd11662a386fa886b11e435643f185b63da21f7c5410c4d0da60a28d5486cb0f647db4059833e01621b0c14b1ded0d260de84a2856f0bcc15b433b82da378a190c6671c2d0ba617988a2855f12342584247841e3b5a0d1c0d7034603ea0eec6c90cce06fc39041db949a08e451d41bf84ca28ea0dbc9f913ca04ec53b41b18ab2153c63340e583ee083a063ca2b04ae0954530406b82060404018801b01ca06dc0de81b1037e126403281dd03b60ea41f781110afe1f9c1ff85b10b4a02ac0938365063a0d8423780c705d220b44418d8500d5076e018801b00ca076c2e58247015612ec2c0859108de19141b28349055e0ba6111821d09c10abe2608d85065a1162123c2e9055e049c054832106ca0c746ce84b30bee01ae123806b146222842e0833b0f861f0431287b0848f28ac56b8a61047628fa0f8c3b71885039600d8103006203940c58d5108da11ac1af836506d2038c25d88b90766049c0da80650d4e0ea42bf882d107a368410e824681cb34ec157801b020604240188cdb1b2603940f881b5035e06ec23580e309760fc41d98053099e049c26985710bba33f430c843507523aa42d58652886b168c2d4865283e334ec157801b02060404084803100ca01144298f1501c6398c05585810b220fbc26083a881cb34ec157810908da11a40d780e501c50776157801b0202042401881bd00ca07740f8846f19ae038a0f8c101055e0424018801b037a01940ee8499020616ec2318cdb1b26011478a81f10a7222f430c8435075122f6235846f0932044430c48bb888204ec2d348b982ae060409348b79cba36da45ac4410e4d22be762844a8fb30e7c6e481e481a30c1c3ec80d0911709d45f248839c8a15d429d45b38b6634922d1c5a30966173a3dcc1370f72293243ac5db0bf121ce5bd848516f1212e7b08b0c8d772dbc1228b9085ab0b5c16c82d505ba0b6c72f45c381c203742374577869e0df2043cdfb010d07ee2de81fb05dd0396024806501ca214a28fc43b07b601bc24685231cca148428f807d1d4a117a258c3db0d760fa2218c245086112be2578577096113863aa84e11482170c516475589c21d523d0c7a112b518d6414882b0c6a201a3d0c245129d1936298864c826f053c09b80ad10961e82438c6670a161abc0078cee90df0914597484f8b7e16f41d7484b848a2cd217cc1b709450ae617c82b890870f4428d483d89ea20b240cc5690446023c6bb80448ff711d474146b181121ac233ac7a30cea281a3f8cd5d1b71110e3f881730886027c08bc1170cd11eb61e18ba08f4f157c5d044d5846e09445ba405380a613541d947a5964a27b41228b1e8d8f036c08646a381da137a33ec3910c95190e0538f8a8c230a8c1a886a3056d17363218e408343068472142b78b3e0ce415b41ef8b4a17320bac03103de34c208fc1a301ae05d2063c3ed018d03061f780c1023e02aa109c3d90a9e23fa022c213008e01146e6421380c601941098cda8b270e6c31d43df80e614441ef86c68a8b027c33e45438a160f9c36344ed8432078226dc17d0f0d0aae15582af19c1136621d84750e4d115e01283b989ca197c170c673052f027c3fd420988ae082466b83b88413082445d859305c20a5c27684d8852f0a5c2658544852f)) (q (ReplayFast.packedGroup 6 0xca40ea82c50ebe0bcc15a86a50d6e06841a9845e8cf7254c7418947078e2c62205ccc9078e270206bc855079e09fc40b83d701ae02642c9855f0c8a2a4c65d89bb0876217c71e40d7902e0f3c06b820d8abe03ee1e289ba81af0ca442a8817079e23cc056803502b6035c162840a81af067c11482010fba1d6c0de81b303821dec3e287d101ae0bec10686b90cf603ea479c81704fe0f5c42a83cf11e6238a344c68917c1254e48d83c9152523ce11b8203878a246a100c201040626ea471ca41184e3a0c5764855902e11ec13f48378786168a3ddc57b0f75000e00180070b11168e11c8c1081f70f1407d43cf902e09fc1e782510b461ec42ae8e7f0d960edc24083d714d610ec51b8e1f093a1cea2d1c3cf102e15741f1883710aa00c42d181f890ab20dc1288855102d22ee1248bcc879f09fc40b8837079e1e6e128879a90e30edc45d479b876e3c1a1e7c2510aba0f5c358887108f6092c4e481f900de391c6dc8a2f0d92142c308879b079e1622470c6a70c4122fe3c884371051221e11c8a4490e3094442ac8470786210e11c8a3e81a70b1406983b09077241c085890301e61d1a312c4810c4920e65db8f2d0e3920de40b825104720f1448545c58ca61714328482f87da399a40bc2cd10273d0c53e440b976e034e67a8f2701a50c7620882db081507e602480310762335c67a81f9063a0fb40bf8e7c863b1bfc4c1417f8b0220ea093c17f063a049a20cc41911e6320a407cfad14f5200e14b8dff174d164e04c85928307213c25e8d1f0b2a060c5db480188ee1d8a031c0430112018a39fc6f10f1e1ccc67c8e668e6700c41d48d9b19ad1bc602484f70765182e39984370e7d0b3612882391471037e06f82cd00cd0e76305865084ff0e74378827f0786316a378c39d04fe1bc43dcc3c319811d7611b8c2c8de30e7413f86f081ab00c406a46f187860944546462199f239f213fc27f073a317452787b9076e31044238257177d033667a80cc8b2b132c41c8db484ff0e74310875d073a188412886f08307165425e8d1f07da103416d82e7030609fc0434621873a188454787ff876e3234423824917c5188631088470496094451446218c420e723fac3b718811f5e130886a88a7127422987628f730f144c947ab949e2fd462e475d878a26da378c3c5122d0f8e24e845307c518fe42385a28c430edc1288a6c8bff078c213c427089514b674880e888ff19b42a144618206238a1cecca51896094453c4215842a07043104373873a0dcc40343d1809e17fc1eb847f0d920f4429686c304b6130c38e846107690f8e04a8762846728dc1198a2287a3013c2a7847f07c617fc36886c90a5a1bac36184c31afa0ed41e889dc8c6312ec702428185021d72314c9df149a1ee4378458f8b1e0fbc314863f0c6220da314c3ef0b1e204c314880e824f055c09340a18142238a00fc15b0206007a13dc27b117d1e7e5cf8f4a8f33221c421451380e6144a3b8c1310e291ace66986b281573d4405541a385f6068a030cef500c119362b58efa87ab0f544b9445987b21162308c06f10e105d61798610808f011c0ba454380de150a24bc497027e04dc569415d82ba0cb220fca4911c230fa00bc017083d125e53589e3027627da1ddcc3d14920eec61f44778c9a125c23b8f9717191dbe024832f00a6336c033431384360af41c6810906251c1611688008d6734042e881e08c9b19345a78b9288ef120c23b8b8a892f125c42a847f17291a0e200865688ab11542408f1c8c431dac3b786210ed918de32986830c9505360a68a5a8c6b1c1435984ae8c67014c4ff45bf82fe27fa19fc635067e20bc31e880a867f18e431b863310110cce0c7833e865f16fc775432b865e0cac401432f865e0ce419987fe865f1fcc19787f482831dc452d413d94ce04f40a08a8a827b054c09e8b5c829b053453b815113c905360a9814d160d1dc67ba895314ed18ae7618e3c885f183424c865087df163c3eb88290c56201a0a0c14114050cde3b88799085e1e7a10ac337042a1eac1f78633102d27fe76c80510761193665c864c93df0cf42e08c5492cf12344b349ed82b6395a47ec5e911f9279e1e48912832b065448949e1809e33da4eec40108b526361e2898c867700ec19d49db87ae1a1623a8684935f29ec2e08a808e17391c38549ab805638ec33086910d3612246f98f0285670acc1fc89a781e6137a4d2c68f0d1a19fc3338e6a9347391c4cfc3c313ad26760168d18933738ec75e865a886b00b4703442d9c8e1b1220ac72f02da10542168434931f263c5118bc304822ea24c7cf8f047a094c5ff49838f1e089c16d840c92f711d421d8d5d1d011bc64e68a4f13e6277c04f86f0877731041dd8aee8e1736fc6c880530e15046608c86ca834b027c0d2497387ae0f6c56048bb878629ba0d2c1a51175255618f834692a705044fc4943876e250a4a0c3b71281254671b8b3c929b062c6a84943877e26024a0c3bf131d24f61db8fc691ff139471d87a491fb121c77748f3877e26ba040c18d031e02046b78f151db923c612c82451805210e4218c6091db24e4474ce5311cf09144c1422f814607dc01b82c5119e3d1c25b8e4a823319fc32e813f08821f04272822f000a046246cc21711b1238e162815b083d0b2e25e82ca91c3054c3d448d9811e3dc2469c4bd043a) (q (ReplayFast.packedGroup 6 0x2ad471b8b3d0882045a164cc4911ba082416482d3893207c4029894d19b50b267688b3d0882292c24c8ddd156a30f413f83930c76178408b8af107f222ba08bc3e10082040c0ad81c502c6045c0028de284ff19b462742559d9206040358f4c83e3391c306804909321e3c1d880530f1610241c441d7859a29f2033c10302b6019c3ba85d1086e1ef20d4c6f109f9065e22085fe82ab09447a140f18a9a12d2075c3c303e102661ed8ac880c7035c0318c4f14a603ac5c083b7188a09fc24083d718ae10ec0788997013238f419d865b10b62ae2078c06301ae294c0758b8118ae052462783b7188a09fc24083d70e6a2bdc0aa8bb7080203c45a28efd1d361b9a0aaca531702052462783d7082a2ae2078c3b7188a03c40a8c3c318c103c6024845d1db6129c016884701e103ae03180d7189e0cf413f8c5701aa294c07583c5132d03ae23a843b1cde2bdc3588ab901d62d1409f889f0cb60f0c03a8c610056211c5e040eb809200d408180671afe05540518f8d1bbe075c18182c903f2391c39f80ea81ab313c1db8c44807f0f9423c843b1cee00fc36c850b10d900fe0b6843b1cee052c36c86e30cce1b0c43686931bce05a403e845f0a1a06a401f860106b20b4a031c0d704fe1b9403180d51082282424083b7149211ac0188a4d07c6127421d8bb71db61ce423f83c301d229546738a5081ab018c13f86e501ae035404c825502a2065c22985470aaa0f144cc870d1329065e22985470aaa0f144c88929132a26640a486831b6905461e2896081ab09fc06b81510dca018c0cb82a7006218fc06a851d0c161c5e2aa824517ed182e036849d0c160334322c3c30c89182e23d8b7b08760f0c5bf8e47170610862a3847e854f0edc79b4197806211ec04a81970a323644229849d09fa151c2aa87650c8a2adc5bf84211151065e1db847b0f622acc0b68c3f093a10ec73781490eb22bbc0cb874e819b052424083d71cb622f428b800280c71b9406b80631082182c03186e504fe054406b80cc830722dc5d340cd854e03341e283c3132a060c12b896e819b11d421d81f7012603341e28e6f127503361e2803502b621441e189950e2e151c4cc84cb00a603341c280fc8e2f10ec1eb8e810e5a220c365460b80c61b9406b825480c709fc372815101ae0cf4031871708d61ac452689cd087611d4037872b108e1464723873f14aa1cdc23f81bd0c151cae1e18a508e3f1cec39b8a5488d71554235471784fe035c19e81510dca018c19bc3b71491018e19b8063009235fc28c87170cf514666df80490062391c47083b080c700c40fb83950206018c023433783ee0cdc1ca87d30e2e211c723873f0a32151c39a8af88a3311d421d806d07ae14647408e83037a1b2457c860b1cd91c5e2c985550e6a2bd22c9c47507ae3a0c571451980da0f5c21d84751d0611fc57c4395876e30fc1dd83f915dd0cde04483930206056c02380d3108e391c39f8593036603ac19b825717790cde1eb84750a3204fc19b8aa1157600ac2a38e5a866f04fc44f81730db20e5419b451984ae2ca2075c10302b60e4c2c981b31f11034e024803101a607e2023c3b7187e23545598475008e2cec44f86c90db21464740404782b6040c46580a3063a048c72c80471aea360407546ed852e1a063408db68dcb035c35cca4b0d6f09145f843c784ae2eea0a8c0d702a209fa12ac3b7131905463d481510cda0f5c22a85d71412293421d8e770db2199c3618255013224341db8ebf14923a7c4e6425594121ea4526814b0f5217b445e82551d5d054633681510bae210412ac7a9076e29244238255143d0a9e1e2899082a319b41eb87a90bae2934528843b0bda11d42aa83e9117a1b2c1b381510db6277c22283f5054e0f1c486467b87863152336c5d71495191662a8e4718b111ae5288e4708d518ae2f688bc88ff1cec39b442b9e2a1dba1d7c3b7146d0e5e37c8ecd1d0d081610e8204833b0e5c37c8f17033903361d7842b01990f3e23f871681af205c1e780d7076e3cf4538461991a20fd410e84bd076e322c5388475087639a458081031aa634c22f7c3b70b3b0f0c64840fb878603ea22dc47509022e6206bc0d708b6211c1e7859d0bab1f9c516459d908e3cca2c9c6511b960dac0e244af878632ea22dc817079e08a4205c3c315250d4e11b8c26845308dc1e18c30841b08dc61b420380920ec467a8461034308dc47140d7902e0f3c10181a10132035c40b83cf10aa09fc2c9822907ae10ec10683531b6a33942658401007233cc29b825b0bfa116c37386ed0cba19b43f18a9f1c7a24ba1a9c55107ae186456689bf0677009419d420d887615441eb870d1d3e186431589be8343205c0d080d7079e080c40b83cf0aa20f144df85951b4e12f412489768343205c1e781a1028e093410141a1902e09fc1eb83cf10aa0fa436586db01ae0ca40d08093040609241068229878a26ca106c20d078a25da106c72d0e56162426e8037097a1da41d484af07ea1b94462871f0baa16742f741a18406092411b81831765035e1e780d7034108061268a868343051c126823481af215440b83cf04fe035c049822903420f8c2af8645152626ec4538aca834308341eb83e904021b2436181a0845326cc1e38cba8343102c1c98761033e0f5c21d867b02b606843a84201845208043ad41a1815a) (ReplayFast.packedGroup 6 0x7064568d32837b0914553409987ae02620ddc24d1ad106e6024832f005e10aa00bc103002d06ce1ed8e810876184436441a384a2322a05cc3b71175028637986230469019e03380a1189e02e430f84e103520542050c0b90142019c30f81a30352102c05c80670142187c0d181a90451068e79985d4827b0f0c56540a19026019e3aa80310172187c05081a90376156403381af027a17944f7876a827b02e430f875500ce06ec2ac876d0bee04f40248d911afe06ca09ec0b90c3e00c43aa81a900ce06bc05081bb0ab20edc3b585c11885019e05080b90c3e06ec3aa81a900ce179433d406783760edc05080b90c3e13ac2ac8755035200c409e80eb00921cac30f84eb0ab20f0c62a81e900ce04fc57a88cb1685019e30f81b900ce170457a413d8172187c2fb882b027a06f420f80490f1e06140d141bb81421ae20dcc13d0b9220a40dc87bc81431d5401880b90c3e156c16681a9014217842f281bb035e0704024849103461d8a0e0c3b7040106ee2f285e10c3e06a42ad83b70402012424881bb015f10a405741bb834622fc0dd833e8347187c24d8d0d042902be0c2878e814302e430f87550de6028405780491b2235fc0d981ee815f02e430f80310eaa06a405081af059a156c1db876b0b82168a050c6f3065202e430f875503520b340ea8057034602bc2e484910142040c0de81bb1b9e0fbc73e85d9097e17d2050c0490f1e082c0d982c50142056c06782a90b560cbc2fa828d0bb60d120d9c0491b9e39f425f81d9076217d467a84bb0bb622e2057c55b092202ba0d1c2cd076e02e430f8755035220da057c61f105604f424d81b3038206f43e788110f2e0de40f88dd30ffa02bc15a8679034507c641a821508c6109441241ef8ab61db20d7c4291ba61744669881a8353087425e88d10a12374c0f7852e830f130c66b4185806206a200bc2c5002d04f63df81b9105502e605c8063027a0cf4104818511ca0edc622804919ae0ec4753840902e205420c2c13d0172018c19e8209076e061443b8a490092335c1d88ea7081205c43954185867a0a9c1048049065e0ec42048cd71d4e05c412283c317ed04f609e80b900c6061c15683b7030a29c44488a9b0092335c1d884091d4e05c42054185808a061411b8c38830b01241d8840919ae0cbc6ee82d31d4e0a140b88e91030a08dc5584185912a1264018833b0786331a022c3b70062377464b8b0111de2b0c24c802907b607c42a8855f192a32443068ed11d4e11b409b804502c606140d78de3044a00e469841f1876e07a46454187817204f4031825103e2221c66b8ddd09323a9c12a82850592275466b8ddd050a01240c38049076210241978cd70aba00c40b88e9105ee0cee13087eb004210cc035877e85ef0f0c54a42c99d4e01241d88409065e335c6ee82c910ce05c44cf42c98aba0954753849900920ec4204832f19ae12143f583c3030e09840b88a9484ab01241978ce50e260b4a0f8c3b71bba274453a83db03e229cc5358499076e37744e8806f090a1084220824f13ee095452c41f1876e278c76889f714d60edc24283f9092e11043f841e987f212142a44171899e089466d878e827b02e4031813d067a08240b888df076e30fc02483b108123a9c431867a82e302e4031813d067a1264104810303d2056c1c981c51eb606140c583b702e23114431815082e3040c24c839302b607140c581851eb608240b883b71e6e29220f4c13d04120cf40318103017207a452988e5076e3114024878f076210247538f15084507a609e806301720cf471b84990412040c6ee83b70bae21dc4e689f3149207c40378441090a11ac38f413d8172018c09e81e9059232fc1288a8a85930edc71b82c915362d8c64b813f00920bdc2a8855f1996339466442f78092040c016824900ce08145f442c984a2221a146c38d07020bba0f4c15b0552040c24c83931eb607140c2818b076e07a4146817119150a361db81030932056c1c981c5031606147ad82a902e208061288a6a83d3040c24c815b072607140c581851eb60aa471b81e902e20edc5388b4d027e12143db828d0f5d07a6081849902b60e4c0e2818b030a3d6c154879b02e301243c788630762119c3c5413d80c638dc08180b902e2299c1db85f7027a08040f48dbf049e325a100c24f197d07a60f4824d153507a62ae85ed0f7e06e4242882a82e305c40f48201028d07a60b88251049e29720b8c0b9076e018c24c8103005a07a417b8a710f1e05c416442f7849a051a0f4c0b9076e018c24c8e371bba09440f48a5910f2273c4fa887b05a601bc2208a65090a10820f4c55d093238dc081802d03d21e3c164c485035222fa0f4c55d076e27dc6a184851ca2078a0b8c5510abe2a647238a9282df27dc1288b4c822f13241f840b980c6205c52580b91892053c09f895115e102e60318817067a292c1648ddd156a3144627849911ae236c624811700920cec1c983e315e20fe412a83b1167a100404f844100520f9c285806d1ca6196c32f86610cce363435783eb0ce61a6c0b8816f074a003c05c80b3089601ec17b859f0bc6099c0f443e391ba0824081815b038a1e3c12b88ad17750cee2eb8c4e822f31246ee8ab518a20f9c285806d093230f41d085d70726045c578802907f2095459e8441013e1abc3378dac84ab126412a41179bba))))) (q (q (q (ReplayFast.packedGroup 6 0x1e4491892b125a249c09f854b0a22000c72d407992b2121403683d9042a152c10983e90002001c36486af0cce144403c898502e6253a10ac3d9137626d42858547090a000c109c3e90d96197427287a081d70f0c075420b84121b22075c85d130e08bc11e8a2a81572404037891b0156241422084851cf61cdc364800f0cce1f8c132890a815707dc0ec89011236151c1ec80ab0ef203ac04889071d461b2c36d8903120e051441d83f90ada073670d891e81d7246c2a3820b122e03ac485823f121102ae41f8159014608bc484890b039a02aa105c3d91d021b2448582098cce09947558e00840725a47df894683f321844a38e530cba1b2c10989c103d2152c4dd81090e6a26da0ecc1d912fa07120fac3d902da266c27981ef800e139c74041d9921e3bcc48d41d780da151c1ec8737000e396a0e2c91b1f22051a0e0c3cd0e4106e66858128835b013c5cf822f035a117207ec2d905b6013c5cf8bb701fa06d601a8cf5081a00842c883fb03a60b045fc41b3806a3ca20d6ce031db506966ff8f02834739ec6ad81e6814b0fec0524109830204220b8caeb166e2334117416f9c46290a0aaca61045e27a209dc5e50ab222f207dc70d01f5033e08282bf02b607240678465176d04a61eb84751b81045e13c84bd043201a44688db309da354c08883b10b62358a084c4990ada398c753846d0812101466686090966142408b850281a704240694125845e2ffa069c84f01a5048e23a873b0b1104262b48db50996213c20484050a6e0e143098ccd0966140a080ca3f019628da075c1811d9234f4071c81d0152367406ac1270c863b22069c5691eae3dba065c569099612f410c85028157099428881250252058c18a81f50b510226285844107b239ec39b86cb0d920e941d186db1b1e112418c85eb0bc615e2041c43b10d9019e09d844280cb363c32d4061872e3e22023c575093e2002022ccd7009210d200bc0610202005c02283371495011600b8061020201940eb8017808a005c0b84045802e0184080816e802f011c03081010212019c0fb81550106087425e8017011215cc30f80448113377410e84bd0156005c2a08567011102ae1db81a281130edc04481e9153902261db83db04a2325c24881ee810705541db806102022052023c06102020694023833700cb0ebc1db823914e1011e0d28109008e018410e84bd002e23441fa810101d60694030806504a21ffa032c1a5008e018408082510c31005e0ad8016808f01840808089008e0cdc023806101120404041806700ca15041db80e2808f011c03081010112082c1ca404780c20404084806700ca022410580d503ee011a044c0610202020c03380650246292c53e8a6914ee29e44e98a7f074210ec1e74065806207dc044804300c9020e0308101035a020c19b8083035a018408080d2810701840558101035a0f5408480670ace126c018808304120352041c5410196020a0d6c1230369032e081815b063a106c27f8dd306f6032a071ca6d14d6274453881b314e5034e1db82328173092c51140838172038c1db848b08ea323a030c0670212069403080830aea21c40fb8571037206b2041c0d300c20694084806703ee070435881f90ae2020c0e28a4d13be0fe431441c58786210c54940d38212056c08180670aea0e4c0fb80d3093207140e080490f1e0cbc45681ad0ae1034e084815b01a607060d2887100c3019c030857081d70edc1dd40e3876e070445d4061834a019c2ba810903ee150410a806101c6012435883b1037233d423081d915720f6c07541d98cf6164c0f48af282df0a9c06a40eb98ae2bdc3fd8c5c81c701840754047808e1fd2030c1a5042a019c2ba810903ee150403081b904a21ee41eb847b0405020e02483b119ea118401881d9010501860d283b7042a038c03082371185038e07181a500ce15d430f81f702de0116128804482df019c0d280e3076e15041ea8251191632343fd8b0081c7019c0848575042a06941db810302b60b1406783f508c2038c465854102de086c24c8dbc84370edc1288c8b191a04fc4bd42158212019c2ba81ad042a03ae07581a4835b012419781ac842b0694105c3b7102907061db82491d062b720d2c1a5036b075c52541ad99ae1344298804907620e4c01881f703f21264202846d0be62534319851f061e1dba0d2c15502e31adc627412382aa0f1c627408382461dba032cd9f00ca13ec1d487bb0105057e1db8a6a821305c408481019c8e0402084c0670ae2019c2ba817101421ea40fb8cd70a62082c0d6815f0372042431189f3149a277c0d28a32821301241d88cf500a607643c78d91021206d42fd41ad99ae14c402980490f5207dc2a0871b035a07043118a4d14a6293c1b3862a8417028413f4209876e29240f8c257177105c6050827f014203541db85d714910406018806703ee15c42b981f10f1e040466b85bd09de05c41d48e671d4e33e2100c3c314c1076610d8049076233d41978053006216fc0ec83a9105e044420682e71f35057e66b8049065e0ec40298e47006207e424c8ed1081211b40af8ea707121dbc4528185065a0c9428f41c18092040c698832f038106b602481031a6206140298e470e3635fc66b81f90612089c24c846d0a3e0c0c0d68325065907c627a8cd6837301241d884091d4e06e20f7ce831601) (ReplayFast.packedGroup 6 0x30600183f51c32037c0d188a107220d1c060834c820b151c00180490762102466b8023010205cc1978031012a04146df8d910d4e348c73d81071e76214c73e86c90e5a030c79086f90ea214e44f9408182e6000c024832f01163b6c261822b01f60894119845507d2018c08c808118be31640668b828103000c045845507d21b2c12b806d00c6187c24f86d10dd61bd4011850b07a20964294847f18a62efc3d4825b08823d9c38e8b4109560202115c003011605cc11583d904f108ae001808b02e60a14115879d149908ae2a3850b00063b6c261808b0092041473d86d10d921bac294825b0b6e3f140b1822b0a723634437422b941208ac4f942858006022c0b9827997f629520b9c0030512157413c8173012a011e28c8571008e187c031423380063b6c5db80490ae23cec27786211a6105ce13c817304a22f1a0b9c27904a205ca114c24516ed05ce76d84c30aba08cc5448a3b02e608a473d42339db6130c2ae8c051b721b4436486eb0d860a142858ef90a5208cc51e42858472290a125c485049509e613c83d904ff08e41288a4284f3000c66b84c30aba012411c82511476281c5218ea30a161b4437587d70a52272c12d85b71f8a058c11589f08497124c5084003800609e4128824a84f30f14001824b0472242a12ac4f90a09092e00183c5123608dc4c4423585121382119c25b1071035e14485410ac2035a114ced51df1068e24681a2822b19a433f86991f620452113c60d0ace14da112c3d907ae317a109c08d1dbd082e13b804f0a4a1c72101c13900c5000e1e2800303f326cc473891483b305946f68e08839b0edc53841c587b23ce20e0c6090c9d06d6566854f159d06ce566854b159506c65f3854b145506b671a8d830a0505ce3128a828007000c1e2814b921a3d044cb413b8a82153c031413986ca153c1e841299b3a0b1a08cca5507a2293a084c5410ab2018a082c48d10e503ee2a081b100c5000e1e2800301f500fe0a5813b007d01e6333807881f70edc03fc911135209144bf4003878a01fc001870d0ef208d407d40eb8cba19fc78d8e3a8157380c0d983b480ff0f1408281f7000603f4055807f090a04244a58119088203aa08cc7a500b2256a075c3d903ae256c4c480eb04260fa400381188213246c02c8906820b07dc1e2800300fe02ac0d681050322042407ec0fd1239042638e825b0212016422c8907126a1974474410987b2246c4c4820301d73eec08b80ea820b000c0fb81ad020a24740e089b8820b01fc0d68967020a26dc4a387311235041602c86ad120d02ae055810881fb262c12289be815701fc0e28059015501fe0468de910621c1c0b1807f176e100407e89491372276c4ae40fd9bd220c4046870702c61c04082807f06fe0b6c5db840107b203f412d82d9081a164476d84c309ae21ac08b86fd0dd204a448b8985047a25d207ec9b712b61a144a3407f809e01fc3808de901f9041608281099316268412189be820b20c4046870702c637a44ac83d9020a04e40e2850b090a04244be890e821317b422486d91b1a090c4a7410585b20b6c6f4804f020a06d45db40ab92c6090c4af400383ee000c0ec8225039a07e410580ab02120914493410982e609140844173848a0f6c4af82330d963a8a055c92f01560f6c0b9820283f3073404881d9126226fc4b581f90aaa15644de89c31ee608a2041c515010507e61ed88651f7e161c15789490056089a0e6c09103b2247441f8901123607e448383db1d460abc36589050db6242c11f8909045e241c481814510760fe42b581cc844b07dc001822503f2092c105c0d304161554122898682e721841178172849707e40ec89bf0aaa26f408b822984ae25e2112c1f70006089411480d3041608d612283c3130d08ce32e825711da09144b6884d045d082e069820a8453076449889bf07b608a44dc848503d20fa44a486cb1c6e1b6c109895d000e3bbc28b87c084530f6c43284751d023a0c3648949113e095c113c95d045e25e2112c1f7000624740698778842b09647c8420b878626ea0fcc91d01a6246c2aa891883831cd44a440ab925e25a4157895a80f305b40e08082800707dc05581d9000601e40fc8117090a082c10a854712d2256c4bb816510ae00ac29088ff19ba1c820fcc1d9000601e47dd81f9091a1bea0fcc94b07b2396c1f48001000e1b2433381f912463c8449741f98fc60994084c94f055e257a03cc485044a045c0fc83d902123a0c03c893683f336cc08481f8844b12147dd83d907d23a0c365865d03f2251c12288ec83f33e240b181f90437213c11741f987b20fa43648667042a01e42d4896c80f300ac2c3823d12bd000e00181d903f2121403c8117041604262a3817280f3213c28e8e37117206040848e1508da11c403c41f9800607640fc8fbb043612141ec821307d23a0c00386c912663c844a3421b9f7612141ec83e904161b2c77686db0bc23bbc3d0420b87b2084c1f4800700561b24167897683f338dc242807987b201e4741854703f101e67de8946800707642428079090a076400185bb07b2086c105854b1d062482105c3d90436152c74183e9041624e210dc7351289000e242800300f3045c03c8215925e095c492407987b205cc1228e7b00f226120b9c98901d708f44bb40798d9208244b682571311000e24283d901d6)) (q (ReplayFast.packedGroup 6 0x2e7422d80bf1742152c1f486c904122dd205fc003108e2592054c0bd0006022c0448099010200fc05480bf158e06cc75185870d92001c7008ab0817f052424680030116026402480bf1bd603b4064854b198201e40b685ae81933a8c2c386c90002199c03c87e304ca30b205fc0c90a9606c4660802b043e148a054c0bd02921234001808b01120264040803f0092015c42382231a6203b40548ac7114600ac71d858709b219842a081b50bc21a4434d81ab07e60db41fa8733093a194a054c003011201241118d31018603b4423848d017a022c04c8081007e008c19780bf01fe127439f8cd7099e03242a780a9020a33143b88b62820b13bc1c385c5053902a6001808b0132211c06480490d560cbc1118d3101fe335c26782ef0152030a064cea30b0e1b24015807917c502a62788541000600c40828e03070e00841ce80a9096502fe040803f0006022c0448099017a211c05f854f0a8201241118d31093a1cfc28384cf01921bfc73340c98292008c0018049065e0ec40fa8407198a0e1c7e4810c817f12342c3802b0d1102f6040803f1532020401f8a170112020401f800301162a3c4ec80790d923a04273800f1d1e10047334089810200fc0448cbd0112020401f8ba30102000c04580bd0006022c040803f01122b341ed8a990292123402483b1080a1004011832f01922f9c0158e3b0786196c32f8661198e02fc3338cd90daa1a4434d822309661c3c69885d316c203b402281ab16360acc1fc84df0872113431e857c81130224001808b010202f2044c08901be020401f811997c208f461340df810200fc54340898006022c04080bd010200fc044896501120f6400180490762102466b808b010200fc064854b017e3a2c69880df1d2228ac6e4802b05b238ec086865b133a199c66c81b30e1e2d7a06fc0030092335c1ec80890192152c05f8e8b1a620ec4202808100460cbc25c84b309e2000c66b84cf0a8201241d884090116020401f8023065e037c082c54f187208f45f440bf81921504001808b010200fc0248031017e06cc0d88e910056008471d809b0cb6197c3338cd90ce61c3c1b48b5f1a322c6205fce7d00920ec466b82230a1234c427c8e03017d0326001808b010200fc7df85870056000c5708045154a0abc59640898102000c125808b007e02242a58a930006012466b8081007e03247458d310a820ec420284090116008c19784b9099e12cc278822101bf0e1c30480df0c9604342f88875008a051c2d6815c8193152c2a0800319ae380c02483b10116008c73e82211526088c06f8d31017e3ae2044c3d90006335c26183e90da21bac52089d90a2209942944081800601241978031002e223c0fb808f1b2635fc6c882e519ae3724416857f1cf900fe0408089007e0424041c095008f011c001403f807e020c54482451851020e01f800301120204024832f019237ac07680830f4e151c08284811cfe1b2c12288f10cba2ab4692877115d208bc59a4105848a308a041c54701050326064803f04ae0412064c547007e0322041ca83142227540b681dd1cfd00fe04080890132020c01f81190452026401f80030232211c1228c2f024230ca08cc003108e015c6028a911182286454a843b023100fe5da803e82431554066403f8006026402b8c051522230450c843b007e2a5408cc55507d22124364800f02dd020e04480830006211c0904083811204643d18547019a095c1228bae807f123444980990046000c024832f00ae088c6988a911182225c07680c302da00fc5328173034e1a3c34686910db6020c3674173825a051409a89eb14021b040ce41198112020408c81210a8e000c02482231a62284c4e38a05018610ec74084ab0d961b2437a8667001218bc7b387e31f0a286a08cc081011202642a38ea30da21bac36586f50db60464090c003023701240188cd70a5a0ec208cc48d0a8e000c02482231a62030c2558f67087a28c44508f7d04b6061c43540c380922112044c08102e602240618c59017a0482061c1210232022400180490762102466b808102e600c46f5811b012a2e0c6c886a71a46337c0a48f3b1cfa030c3cc8750824304640448bb48233022408c808902e6295408dc08101790466521823f145d037e66b84cf00920ec4204832f05ae0a1c123408981be022404081730f3a095c05e8105848a2eb206fc0890a8e03261ec850b0006335c26180810496275473d86d10dd606fc2944089819202240828081017a1e8a064c547011204141ec80030092335c0408149091a3efc2c381d70056091422080bd1c062c9c4ce8ada8113041404080bd0cea02040828089017b000c02483b10812335c0118031042e37ac06084a5097a3a4426b81df05b202f408640c180920ec4202832f006239f42cb81e101920442044c3d90a16151c0018cd70986092c73d86d10dd6149c2fe852906b21b4c34986cb0dea01241d88405010200c47018089133a03040108a3109463d9c23684ab02c6046c0908e7d06c2386406f834b1141022628583d90a8e39ec36886eb0b6a1b2c33f86db0d92203408c8071054a078c6c7822d011104664e2826513e103060018cd71c06130c285854707b2092c73d86d10dd614a412d86cb0dea1b6c0828049076210142048031133a00840608e7d09563a2c252843d1a6222843638f7d0669) (q (ReplayFast.packedGroup 6 0x7dc0188b7302921234007865702e22cdc61580ad1f7e1014086855902520af41858c350be22552060c007048a018c05f8009000e0edc1e180050006304440c8db311a200e43d88ae507ea0ac44d340098786001c00180050012391c1228c24813314d432880990c6d00260048006817f001c1e18003000a02f47238257145502f600383b716d1008602480530762335c26880208173030406140a982ca3d4a040c217011600c404788d9010209d413881af062636a4122889a81130f0c3f240638786001403180031c8e1f940034021809200c40478f6d1b7e074c0104063876e001c0318259000d02062b58e30800f07dc00280070102034c0e64081800e102a034c5f30c6d001e001806903ee022c00280071032034c11185690f62057c7c38081098e36cc25e81a900723df42818ee71aa60e4466a8f811bd60edc2e180dd13c6127453681450c9e0d0c0624081800a001c0fb80d3076e288c11f8a36801f0f6c0018441026a162c0b289a50101001e001806903ee0014003824b0106085c36283c3111a3ebc02483b10f1e335c07084d1011215040078f79072209d429a81fb062219f432880998be6101424e40898006085c04580691f5e1e3c0768049076210044eb83db142a22341948289055e0fa44fe86cb0d9a1b4c11781550db619c436a86930b060fe476081ab0872386c05a816b05d1020e1e18fb31455007e188878e800f000c03481f7000a00c40478083042e236400386b3003e09d413883131b5215ec2c288890f7621a444688990bea0fe42f285c11041020e001808f00d207dc002803110e2012402983b11b7e0cbc6bf8cd719b6049c318407980360842034c003000a01e4001806911a60804002806910e20eac1e18243020101a6002800300d201e60e6806b9c8e102a034c00503ee01a406983b7131d01a61e180c68043008403580e8808f15ac1cd860d093222aa007c5550ab22a5a003c56b054100161db8005000e003c001808b007f10c401ecc13046e311201cc4bd1709003e00380050006022c5248f0714e1001e0028007001b0edc5358c8b00130edc0974007800a00343d88003002e0edc0038c9514e60edc001825717a6007410b8c930aaa07a412c8b03003e31ba003c3b7000a00343d88003002e001c5618a71076e121447783d90006023c0fb800917a2007410b8c910a960fa474186c91602199c63e80391a9201ec12d829a80130edc11e8c12800f0edc0018005001a1ec400b800713a212141db8259157a151c1ec80031d062a7412b8aa3042e007a003c485000a00343d88003002e023c73d86d10d921bac0238007007e00241db806904b20a4a004c003042e199c03785470a160f6446c8ecf04b615bc60087e30e42187c007803d00120d6c2c48177087e180a003ce7b0d92199c365865d0a8e0edc2208f210012001c39687291ba213942b7849914d901a652c8063848a2ffa01fc3b7007e3e6451140479cf61b2433386cb0dea151c1ec8003011e07dc44782230072368c03d825b1eee011c7b384ab053601a46a44047876e29d47418b04801b011c00283b7001a311c64a8239182900361db8047091a00140068c45158618b436586c90cba199c67780011c7629c2006c3b7008e00140068ab304a22742006c19f008e02541db800500c601e42188547001901e60cf80190005018e1db806304ae20545dc4063876e02e45244047808e00141db8c9514e600141db82451829011e0028047076e018c6468ac314e201e40a4865b0d9207bc03a40638a8e018c1db8ac1019a2742031c48d1cf61b241db807914da09146074047808e152c2a3854f0a82001400183b714e2325c6488063182502060d380390f85018e111823d17a212f4468850311a636cc7bc857f199d011e0028063076e011c04083d9091a0fa43648667076e0abc0068e830b0e000403d82651826230c5988ae504b20492006c2af07b212341f486c90cce1b4437586cb0d321bd41db888110fa29c451b8a6f0a16090c13285a9095a21ac3f1816b098a003400780090462144c18d4063876e011c0318081958627441228aa880c712f41ec848d07d21b2433383b70006018c7418587000213b4469807b058a09945724063800612f446883f504460f6424683e90d92199c36886eb0d961b6c1db8a71146e142c0f382650b5214a42958a5902c6130c2fe8db304aa11ba023c3b716d2288c01fc03f047a08fc538403f9826095c51b4005800a020404480a9007e32f465b8b99008e08cc1014047810202a40448005007e32f409d8082800b001404c8081011200fc05e4005891a02640408089015200fc0e280fb0b0e3a0c0238ea3000a00ac04a86cb04661b6c33f80630c3e127c1b980bf1dd23d1409c83f516c22f9c7718b1a817f1d7462e40a98112020401f80a9150e0d4c62b40a98102022401f8099015202f65c0823716e902a6040803f01120264054820d18cd02a6040803f0112000c011809907b2335c0548e91017a3efc270862300661eca05ec54b096102a6001803109c212f410e80c10409026604080030496335c2618089007e2a6452983d90aa23c2c3164089815202640018089010200fc08d8003108e0462054c0df01330224040803f017a02645d18003011605240248acd19861a0c1d84099815202f4001808b01120264040803f153e) (ReplayFast.packedGroup 6 0x7160018c9a8387000c65041bf800632620dec00314f106ee0018ca88373000c5c641b5800626b20d9c00315cd06c60018b08835f000c58741a380062c1a0d0c003127d067600189e48337000c588419580062bc20c5c003194d061e0018c9e830b000c65a417780062de20b9c00316a505c60018b9282df000c5c54167800623220afc00315a905760018b3282ab000c5aa415180062d5a0a3c003165504f60018b508277000c5a5413980062cf2097c003189904a60018ca2824b000c5c74123800632ba090c0031301046e0018bf08233000c60b41098006302a082c003183104060018c1a81f7000c61040e980062dba06fc003155503760018c1e81af000c46340cd8006321a064c0031901031e0018afe818b000c5e540c1800629a205fc00318fd02f60018c3c8133000c475408980063222041c00312e102060018baa80f3000c512407380062f72035c003149501a60018a7a80c7000c44240438006274a01fc003158900b60018a768047000c20c400f8006005c4f3400d8006203a004c0030329001e1fc8ce8800b07dc016800e8007000c002806300d200fc72387b9011200140018007002e0024034806b010601cc021803f07621004688832f001a020406b8063004601e40b381bb046e233c59c408980d201ac0068073091a020406b806301120f5c0d0408980d201ac006808101ae018c0f48b1680d301a40418003007e01240038017004600141d88409065e014c0048f0105de34dc723806b001a018c1e181e9163101a60028063000e01ac040803f0006020c00b802300920ec4204832f00123c0478a878f049a051c02982ef0616391c00f8cd709a210142a080691e69002601f8003000a391c03180090279020e1e1808100d6000c01f80051c8e09245154081800600fc0028e47000e018c0a84073800a00fc0018e47000e018c00b87ac807f001c03583b7007d01ae1db800500c6000c0358a70801b018c002800301020032031c06304a201ca03cc1b91d0101ce00380790212018c0398083019a2fd2041c003002e09145b5407980c60944041800300f200147238007002e008c02483b108120cbc02980891e020bbc03180991a6e1c5c031800703d22b8a04cc007113a018a041c06304a201ce001800700f2001428e8644803f00c427e801e80c702642ae8003000a001c00b80790112335c2688e47049602fc0318083093a0f0c5468a3f07ae39fc039850f0d92048c36180bc8107018c05f8003000e005c03c8089000a008c125808303aa02642ae80490762100419780531c8e3c042048f1505de1e3c69b80ed078627a42c183f901823a8c12786cb0d9a1b6c33886d51c3602d40cd843881830fe41e585a7049e1b7437186730daa1a4c05a8439091e066a05fc00300f210b40024083800601e40028e47010502f672788388133000c002809900f1022604482510012000c00289a300f102260038009037a273203cc00701120edc218403d832218747e04009800600f4024832f000e005c0118077001200141d88deb01c202546c88f15018202f466b84d11c8e01e40c280bf0a82035c79a84050c2e09341c18146817f000c01e8031000e005c0248077000a008c0048095076237ac0708d23017e124c06080bd19ae1344197807907b60fa41268147119e08dc3da86a916710306001803d000a391c03c840a817f01e40018007002e0014060803c817b000c01e8005000e391c03c8150807b001c03c83b7007a29c203cc0bd04a2000c003801700ee02f404a80c51b7e36441868049000a0ec4070810d030a008c197805305de335c26880091c8e02fc46780c700f21504084887f080a185c1c14079817a01e400382af10dd031e00380050a3a191400140c5817a09440018007002e01dc04a83b7018a00643c640c5817a0edc00381f0817f001c2eb40bd800a02240018cd709a201dc0048049065e0ec403c8007002e008c01880bd012a37ac0708d23119e076c05f855d04720abc4f840bf800611ac15789f2817b022405e824f164502f600280030133001c723872a81130edc0038f07149101e60018007002e018c12284d516d5018e0018007002e282411c8a06801300140018007002e02543854007800a001c001808b00120edc5618e470279003e047838f0386056c081818b00f234d2003c0630012001c00181f701160014018800f017a012472383b1065e335c20080bf042e361c6f580ed018a05242468657011202e425f841d01320d241e18cc1080a04a4309846d02c614fc0d38b190d1e08bc0758b5e8113001c00180bd000a391c044407b84c601ea062c0050012003c00180bd0183391c3d640bf800602f40028e47000e00241e18a2b047a30c205ec00f000e0edc0318009000607dc00280310f6223bc05e8217017e15a40d484bd11a2142428183f50b8e1cbc646860d1a9e222c41e81fa817f00242f7406380c6002400180050103391c2574063876e0024645400f8006001401083b70006001440c859d0013001c00181f701160014031800f017e085c00480810182034c6d984bd11a200e46a983f505620edc6f586a3153903060018007001e0f0c0458245155d020640c8080801f001c122800e813313442b5839101323de2007c0030182012400283b1017e085c3c780e1080200841978e4700c600241ed83c3000e)))) (q (q (ReplayFast.packedGroup 6 0x58c7c48252812300e4142821d097a344c469403981d200e40ea80cb0342042c03b8091001e137405c826303b615a425e87470e8a18d410240b985be003c01d80b903ae06540a18d250b6612f433080bd0f56347c34d83f50732045c0e940b98342042c03b809104b209347b980b8819700e406580e981d2054e16f82008197003c06581d703b6052c01d80f703a612240a48e3d1bde02f433087ab11a21a6c1cc83f5022f386c19e40cb81963d7410040cb801e36cc126825904c6032c078c3bf03e1020e12280dc807300e4041406580ca052a041c08301d30f240bd403983ee00e414181da807300e40698b69077e020a01cc00f051900be1df80be8033077c074822880030fe40a280f30f0a000407986d6801f00bc01c851d00ee003c04a8261003203c2019c2b30421006601780330072045c03b800f012a006427040f18ae20a0428e80f0823304d40a48224822f0804080c251045500e6017806b005e054a019c02f01aa00bc007803309aa05da019c02f05d200bc1f380771c7a196c333825f0e4500be019802f00720802019c03303b204046e382450cd2197471e81cc82030f2401981d9046e04040fb8119091238f41df866111a2042434d81ef07ea045c0f3824c84cb03dc244859a8173128c3a184950912070a017c02f046d00e60198245046e0484017c033001e09a4017821700ee12f468f83f5017200e44698d53056236cc6f586a303b902e625e8d1f07ea085c03b82450072234c6a982b11b6637ac35181b2805f076413484890066003c01780b9058e080a05cc1f7042e0f9c28e878f03de093c07682650546055412080b9049a08bc7c98dc919ad0b1e15f802f84d2085c017803303b21474285824510ae040412c824d063206cc07983f909be0ac41de8e890fb2335c08442a382ca19ac0544269839e00ca11bc03304d208dc0fa8269850a00ca133c1f5046f08f40f740838402095c04141d9801e077c01980e9848a03a2008c0111e2604aa0cfc3c902e5065e1e4821082230efc06340b587920492019c033049101f61178e8705da0b74087405580aa3462019c3e7006601dc01680b501ee122403e82cd00ae003c0488063044a044411782a90499044624480f700ae042c0ce8743028a128c3a081611ee60b6205ac00f045101f609a81d880670b4c01980b51b66234c115403385a602d4115800f07ce147411482210a220994006804919ae0e7c22e803300f902d6169802d0456085c017800f0452018c0ce83f901e605140cb84bd11a208840888037058e00e41f682b11cce02d406083210cdd00de11080370491065e034800f042e07dc28e83bd018201243c78f93017237241d94115822a01e206dc1b1052e04f2007c19f001d01860ac806081430a24050405b85ce0b8a02ac0db00a9003e007805b01af035c0a9c1db0237091408d40d7846e09440f7409d8792080a032c3c9025d016e00782d300ca0f9c0e782f70076009402d80bb1b6609340a980751bc6196c33081630cce1a6c6e381ef032e36940ae405b804a00ec1f383f9029e03d439a8e531bc6137c32d865f0546199c32c86731b8e1c8c02d82970166035c133826905ea027217bc01d0402007416f41cf823209140e64065839e003c16982f7061a0c2c1f3850b06220c3c16f802504b209341c78957062a0194122831982ce08bc0ae430f85be0f2418743118a160f9c1888e3705be009412c824d071e255c18a8065062f09140ae4065827e0194272431185be02ec1e48e531c660402187c2110e6a04a2186c2f706060c2e101830987920802181c245023107e60e283c903f10bde0478d8703e2091408441cf801e0b4c0e7801d05ee0efc10042f7803a0efc16fc2450241073e00783bd02f7080c013c2450201003e169800f004e0356124806780d608e41104027849208840138db3006f090c1264027805a088400e822b043212f416f8063006e06741fc80f5004e03540de806700260894096814d1dce073c093817a81ab0074115819d005a12f416f80630552093408b80d5018208941d08441052e19dc2a142a984860882007c2d30552003a009cba70db21b740098e00855301a45e780c11b120aa2071c0e31d91004e339801301650ba60e982e584a2073216cc3c900d1065e2f6819685a70b34169823d04ae07ba169c28503e90b3e12c824c859b01e408a8248801f003c034425384a60932164c3bd017d0b064a18108857f0ef40f842b3877a031a0d0c0f701e60682157c101077a0422099c3bf0181045611f822080fb09340cf82250266059418b811500f90aa61e4822a854f0efc0fc40bd928202f2001c0030ddd05060018140829b000c0a642a580063b92150c003135d02ee00180ba84bf000c12f429b80061aea149c003109506de00181b6851b000c3ea428780060eb2142c0031d6109e600188f484c7000c6584255800632b2127c00311ed09360018a5a8497000c53f4249800629f2123c00311f108ce00188b0845b000c459422b8006244a114c003141d089600189f88443000c51c421f80062a02108c0031615083600188fa8413000c2b242058006158a101c0031955080600189b083eb000c5ed41f1800632120f7c003183907a60018ca483c7000c65941df80062e420eec0031619076e0018c4e83af000c62841d3800631220e6c0031939) (ReplayFast.packedGroup 6 0xa4017805700ba198434d83bf0276110409f8789011211a42f0800c80bb009412b807509ca05046d9814680af002c1df80c708ae04ea017c00b005d00a600081811a7a0b3c000802905090106004800b02650026000881905be08aa002c00500120b641e48251025d00c62c08f6a8013001416c80250012010401881c5024605cc023c13f0bca121c45a40418012000c0008e370062071409182111ca61794243814f07f21b7a018c3c9000900a60c081f701c50026001800100120b3a006c4271ddd0026234856b073610bc2d085cf05ae0c1c76880470be20c9c7568344800b0004002801702020102002c009000a008c0018031000200a400682ce8067090c07d400d8002023c0fb8245050a1acc0b3821711b20c4c13882751b5100160048003000201bc11580c1005a0e841f0800d044a00a410f85e5090e088422080630a1e090c1e9824d07f200140ce4029811e011a006c221011e00c403181f70486093476481270036029c16a80e51f023dc2004c001001200341288040801b0004004802105bd00261158021002d000e001800901e200340048249055a034c2ca81db11a23cca006c00300120272001c0090002080400b8819000600a2004c05d001a0024019825100ae02f202ec00d0012015612880010083005c0a54033801a0024019859511a22272019c009001a000400b825100c9003603380098012010400081f7001a034c40c803301920efc0da4033800220640fb80d3006609641268db3050900ce16f873502210036019800d0252000400180e8806700cc02b802300820024019803b004a16940cf8041001200cc12c824d0e6a065c10d828480670104239843b07ca00240008055004600c4047805d0936017c03080330206072412685f70bda177439e86d91c460aba030c14f174e1b6466c8dd90121017e24d8001011e07dc1228259049a055c0e381671b250176000856b0736091412b8e850101015600082df0007023c0014009800207dc00480d31032012649e80c0808300040fb804101a6206415380be808307e40e28001011e000c164400d82520ef406440098012000440c808f0006003200cc5e50aa6146a000c0010031000e0248d871b7e0ec4061817f0dfd0006007800304c609fc00040279a1214f2001c00300ba0004035848900aa010401340558002018402e806b09120a2403b8097001e056402f8e8700aa20cc17581ef049209f412e81490e91017e11a800080ab05645b3829506520a2404b8035015a07541628ee31d0e0fec175805f0292018c6ce88cf03a212a4268805480bf1d3c02f849c80070934001800080bb0174000828900ee02540358489008209240aa80b903fa03b46df81f080bf113c3a5874f0946187c306875701421d341bb836f056a017c30240a18c3e192432387510ea6155c15c405d80020284000806102b22d9c0518249049e017479940a3800201840ac8b6701460a243aa40a380ba0944031406b85ca00b202ec0a3006a233c1628e87096e074402e81e4804f09240aa80270401018603081dd000209440ce4061808200040e6824907f2051424480f31cde137c7298267087e19840ea86910d36123c0d584c108990106000823904a2088200fc47d091206fa003c3bf02110006000800700d50006003802d000e092400380a9091201dc000801f093a06f40b683e5008201a41de80c100920ec420083710dce1b6c0578e7707f6093473e817f00c237ac112811901da1c52057ccf50062103437f80e70f1e03443e687768083003c125800b09a6030200fc001000e018c007824b091207dc07582170442010400f856b0542128c5e780c10092335c029878f015e34dc26885311c9e03fc23687ed05de0d8c382401f801e092c03180410912038400f800c81c301a410f82a1094617942a988290b9220aa020c2170081007e02483b10812335c5f2888b03f6083c083878e8003001c031800f049612240fb819d01e605141fc8001037a03ac10b811500d20ef406080490f1e0ec4070810d080a151400f8305044a045c2b582a1094607841d3881e822f01a403184e909c6058425f8d9d07fe184c18f85df0be20be4150881e822b085c018856911a212f40d485090c1a13e42e3888b08de3b4c738400180020672075c007022902a600380a9000e08ac0758007026503ae003800b001103a61e481b48153003c125407b877e0332013c13101ee00947bd80a8801707dc0694007804e001c0ee827904ce07540f7800b039900a615f82028017050c01480f309120fe47298e6f09be196c32f86610796199c33986910d3605a41b481a703561134005807b02e9001e181828503aa009c1498149091203cc69283f909be1984348869b0356069c0038e1b089a0bcc15b816b19fd02460488172808b09541de80cc80730d0414e402b97ca0222013c0390056009c0ed8045042e03a40aa81cd091207f405c81f101da1e3a074c1ef049e08bc065c2410499011602281cd02aa059409889ab03e901161018045057d009e0158039050a046c01383030196091408481fd02b9032e24482170f1e03b418b80b982ca03ac34780a8804f0c0c10b8149004e0b3c11781590b7a16e40f94091877a04ea015c039001e024413181db044600ac020cdb3059500ae72381f1039a07f40aa814900820f840fa802b1bc6)) (q (ReplayFast.packedGroup 6 0x14ea02dc56b0ca619443038d7109c501566a284cb0b8e14046b88652806b0024000856b04ee189c14481f703aa008400d8053003e012c28e849d0c3e022c208803509ba351410c81ff070e35343078719007a0bc42e386530fb617e420984170b320b0c08580ad00aa1fac14387ec80ab07ac10386950d2e1a74352802705760d543f94035801200a6045802280430024045801d00b60f24004800104ee015400d828903ee15ac313804b0e3a10441c8832900a6007c28e849d0c3e044c01a88050fd2201c06c835704121c0c343869d0052008420180c1048a07c201ac00901160a241a8805d0fd6082438187090d0e1af401a837d00be1df202ec00906a2022c144805700ba009c350869d0d161ad401a85770f22017e178810e80bb00241a8808b05120b440f5837d0fba1ad468e8687006a1e4202dc00900aa0e44194801b00a6007c000856b04ee147424e861f05121f2c3e487c7069e00e402bc2090e061c2434e86bd004e0b4414540558012022c00e805302c60154004818f03ee00042b582770c4e012c6668f7c80ab0f24009c1c500d2004c092401f803e05bc23981b880a70024028c17d0f0e001a025c00905b60b9c0c68086808f3a840ee403d801235bc04340158322021413b801480730024045804680370024028804f0116008c00480510096013c01f8007007a103c2c68277003615a413d8009032204ac69e82ab032600e4191405180123f1413b8000809b04c403a8afb1ac101262d085ce80270524009404787920072022c1910c821c64392403f807e0022021c04310120bfc3c1404385f60bf43c9403f807e0002020c5a10be900fe715800a802f06dc09b8041034500564fd8e150c8100461948015002d000600080108077000434f40358002047a014c00102f1009e000826c80430004135400980020022009ce3d0cc21a44009401d82a608aa00bc24d03de09641104011800e0026021803f048a037a003c007039e00b2003c00b000e003c004801d00420efc066805903e1003e114824900b2092a004c04f0016022c00b80270912052401a81a1004a38f4331865f0cc219543398691034e058c38e828f04b6002400780590105003e13181dd04ce07bc1fc8369016e14440084009801209140074027804e002a00bc04f004e12240a480351c7a099407b86630cc20db432a8691034e058c38e828f04b6005c014805903de117428881cb0462090418a8ebb0499005e01a8e3d0cc21a6c3318655002e0934022826302a20374777850f047e178401d8072808b01640aa81ef1dde14442f0803b047a07d201dcd9710463c1201ac08b0402016407e4027800e0a6a010c08b1f8601fa00ecfc30b95004e2448d5e800f022c013801d002620c4003804880270e3c04681f70116004c10981891bd201341398021033a092c115822501820884220803b052d00860a9804105260084014c08304c500860368021008a09140aa402182ba07bc0848441052e216433740138116004c0ce822b044a06dc40181bc8027022c0a9804100da0a940098111004207a406480db0cde21640c54021974e0efc36e82e10275004e0128041054a02343838163005200d401083f901ea004c1228262804309140ee401d803a20c4045804900420932022c3f908820a5c33786730cee336436e83df1b16112c04c8315047a17846908347057a0312020c14f027e057a01dc67707bd00d615281b101b61a0409e402983661bb40ae401d804e0534126808b003a06741158225013e0a5c3378cd91d1a088200ec01d0043022c12082c0803b02340458de90e0e058c10a8021054a009400e802902be05741fc80f5002500a612081830365009e01381f7011600a4024808b000f001c0a9402f848a0412003c0f1048a001a014c08d0e02033c3834027849a009c1548248804f005c12640218482037200ec2410209005e120825903dd0056120823b00f1003e2448121036605741fc81a5052d002e06b80d4801300940aa83b903b9000e1ee802c8003000c00782630496000412881d68003003c001824b001203f4131800b035e061c167800f0006092c0128247041a00041c78015031638dc0a884e50cc21a6c3c4818509320f2412a856d002e01ec2b68035014a12cc1d483fd1a2e3a9c0d684c900b6333200bc5f103810056012803b0006003c10685a502a208bc142400b801e000c125800901fa0094131800101ea061c0a7873507f2394c0c5865f0ce60a5c059815101363b241674009801e000c125800900e6095c13140098006003c00080171b12007402240058bce17b40e140038006000403b8005049200240e68015002e024c100802500420554272865f0ce60a5c0ee80f109ca198434d813f08820ab41278ce50996014c11381e3090e23f43938447049a17841fa815b0016369c30b838506621142010ce371da207740f183bf029e0fe4729848703e21984672869b0036113476485e9049900560028009055a000440c80d3001b03c41004009800a00041018009002e0c22004c005040600041e4820100420afa002c009001a0014000801704a202f2002c00d00060014004800100ee015401284cb00a6005401387d304a204e4023833c804f159c30680271a650056672801b1d92175a006c00900cd002e00a801b13da0142004c0050006000400580090082) (q (ReplayFast.packedGroup 5 0x24008808d089e12740048011011a003c13b871d089e005400482770e3a00140cc835d05ae0dac326864f0ca2132c02440159d3a0022008c0091d260002002c00900a20024010801f000a11c40228476800b0084126801f004e00cc00f80110042093400a8027004600142fb8375005201a42a984a310160a64415402980420b3a013c0210492032c0f740158042007c2fb824d002a009c0f181cd0bd237e200ac009003e11c400a8476804f007c251801f0042093400287668047096411440218012009c01080110116008c00e402780420b34004802900420884124850f003e087c00880690aa6009c13b804f1f8a1c740b181f7173e022c00e822f04de06743cf838b057a3b9c08e84ab0bc200c434786f50a3500c6114821f037a120c750802c805300240138021001d009e00480210022022c00e8831004701a41e080c08043002400084db001200840088028804300240008277003e022c00e804f0e3a3f140b18023004200240fb8277173e012c0278fc5011601f4055845c8043002400f849f0116042c010829a804711dc012812d02b201d433086910d36008c0e6804703bd008e23b802319c605c40dc871102dd008e0cd81b10e22068a010c01f0042078c12280fa8043002404581a1092a1dcc0a180ba802300240fb8011053e000200dcfc30011004600d8009000e002401082770ad214ec00481f704ee15a4313804b003e186c1af8023199a0e2c180824d002212f40f04023801207dc6bd8615099a00f2010c009003e11dc24f84dd051207dc04580010a3a09dc2b48627009600846e980310046393401340238012007c00082770ad20084018808b093e11dc14481f70c4e012c6e980230a3a007407b80ef046608b40b7817103be17943f7880b007607ac0f687e109ee209a013c7910efa1e0c3c080270f2900c602085d90a75009e1a783390c72015a011c01d05e203e4087878305e61e02010c00903ee00042b482770c4e012c00f8477093e1374045801d004605c407b802700420bc40878042804f002400f81e303ee15a413b86270096137404588290f22042c0878305015a1fe401982b880470cfc2c780311c82176420688330bea16ac20940218012000413b851d003e11dc24f808b003a0a240e181710376078c104843b01ee1c0c34e8021050e17ac1fb84450dc6199471e821e8043002404582890f2620243f68d1d069e1f7c0f58026803f008400f80110499004e004801d00460f2438e81630025007e0048021049a006c029801f03ee00042b582770c4e012c24e808b003a00d4027871d04de0ccc0b18d6f070e39e435f80550026016c183832b0b9a) (ReplayFast.packedGroup 4 0xb001a000401f8007005e000a000c009003600142e580010e1a00e409240058002001400d800f017e002400680c904ee000c003808b003a009409880750cc21a6c7da802a801f002404582770e1a004a002c009000e0164045801d00360034002813d02a204ec105819e801b000c00382450012003404582c0801b002400680010012022c386800f003a02d4004808b003a000c012804c801f00140018317000d00364f08000800f000400480070e1a00e410140078012022c0064003859a00dc004801103ee003c046800301820dfc38085331dcd000e00480070022092400782210a1e0014112803f037a01c4045801d005a000c00b83c10db201a4388856d043d001e004800f071e02340028eed12ae176c1938e49000d003e00480110492003c110850f0ad201a42b5821f04520014112808b003a00b409a8fb50dc21b7437b8673003212ac14882b1058a02c40ce40118012022c00e813300120044046800f04ee1c741148249000a022c00e80f7002a087c24a801f0fee12843c885531a7201a200fc009002202341148015043e1254045801d01ee003c13b871d009e092410580690542154c00f8f230761007e41484290f2100560048011011a022c00e800f002a06f410582d8802b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20817 : (runProg 6 (evenMask 217) (s20817,get4 s20817 0) p20817).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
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
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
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
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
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
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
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
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4093 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 34] [58] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6419 := (m.poolC false [20, 39] [58] 0 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 51] [58] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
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
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h22 h36 h38 h44 h85 h98 h102 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u86 := (R u22 Z1095 22)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u103 := (R u102 (R u101 Z1889 101) 102)
  have u97 := (R u102 (R u101 Z1890 101) 102)
  have u109 := (R u102 (R u101 Z1891 101) 102)
  have u117 := (R u102 (R u101 Z1892 101) 102)
  have u69 := (R u102 (R u101 Z1893 101) 102)
  have u104 := (R u102 (R u101 (R u98 Z1932 98) 101) 102)
  have u110 := (R u102 (R u101 (R u98 Z1936 98) 101) 102)
  have u118 := (R u102 (R u101 (R u98 Z1937 98) 101) 102)
  have u70 := (R u102 (R u101 (R u98 Z1938 98) 101) 102)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s20817 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5690,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1001,(R Z6930 u70 70),Z1001,Z1001⟩,⟨Z2170,(R (R Z7580 u85 85) u104 104),Z2170,Z2170⟩,Z3233⟩,⟨⟨(R (R Z348 u69 69) u103 103),(R Z6067 u70 70),(R (R Z348 u69 69) u103 103),(R (R Z348 u69 69) u103 103)⟩,⟨(R Z1197 u85 85),(R (R Z7015 u70 70) u104 104),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2444,(R Z7771 u104 104),Z2444,Z2444⟩,Z3445⟩,⟨⟨Z596,(R Z6713 u70 70),Z596,Z596⟩,⟨(R u91 Z1421 91),(R Z7262 u118 118),(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2695,Z3824⟩,⟨⟨Z754,(R (R Z6810 u85 85) u104 104),Z754,Z754⟩,⟨Z1635,(R Z7431 u118 118),Z1635,Z1635⟩,(R u121 Z2933 121),Z4984⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z5814,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z1033,(R Z6948 u70 70),Z1033,Z1033⟩,⟨(R u44 (R u36 Z2231 36) 44),(R (R Z7611 u85 85) u104 104),(R u44 (R u36 Z2231 36) 44),(R u44 (R u36 Z2231 36) 44)⟩,Z3265⟩,⟨⟨(R u65 Z434 65),(R Z6158 u118 118),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1253 u86 86),Z7083,(R Z1253 u86 86),(R Z1253 u86 86)⟩,⟨(R (R Z2486 u104 104) u108 108),(R (R Z7807 u104 104) u110 110),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,Z3542⟩,⟨⟨Z656,Z6731,Z656,Z656⟩,⟨Z1489,Z7296,Z1489,Z1489⟩,Z2810,Z3879⟩,⟨⟨Z780,Z6837,Z780,Z780⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z7483 u118 118),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R u121 Z2973 121),Z5072⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5958,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u22 Z1103 22),(R (R (R Z6968 u70 70) u85 85) u118 118),(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨(R u37 Z2285 37),Z7655,(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3284⟩,⟨⟨Z492,(R Z6402 u85 85),Z492,Z492⟩,⟨Z1347,Z7140,Z1347,Z1347⟩,⟨(R Z2589 u118 118),(R Z7843 u118 118),(R Z2589 u118 118),(R Z2589 u118 118)⟩,Z3661⟩,⟨⟨Z681,(R Z6758 u110 110),Z681,Z681⟩,⟨Z1529,Z7338,Z1529,Z1529⟩,Z2859,(R Z4733 u8 8)⟩,⟨⟨Z823,(R Z6882 u118 118),Z823,Z823⟩,⟨(R u36 Z1828 36),(R Z7509 u118 118),(R u36 Z1828 36),(R u36 Z1828 36)⟩,(R u44 Z3069 44),Z5190⟩⟩,⟨⟨⟨Z188,(R Z6020 u118 118),Z188,Z188⟩,⟨Z1158,(R Z6988 u70 70),Z1158,Z1158⟩,⟨Z2407,(R Z7682 u118 118),Z2407,Z2407⟩,Z3376⟩,⟨⟨(R u91 Z548 91),Z6478,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1384 91),(R Z7212 u118 118),(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R u36 Z2657 36),Z3747⟩,⟨⟨(R (R Z723 u70 70) u110 110),Z6781,(R (R Z723 u70 70) u110 110),(R (R Z723 u70 70) u110 110)⟩,⟨(R u91 Z1590 91),(R Z7395 u118 118),(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2879,(R Z4855 u8 8)⟩,⟨⟨(R Z931 u86 86),(R Z6906 u70 70),(R Z931 u86 86),(R Z931 u86 86)⟩,⟨(R u37 Z1971 37),(R (R Z7554 u110 110) u118 118),(R u37 Z1971 37),(R u37 Z1971 37)⟩,Z3158,Z5401⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z5735,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1016,(R Z6934 u70 70),Z1016,Z1016⟩,⟨Z2214,(R Z7587 u85 85),Z2214,Z2214⟩,Z3240⟩,⟨⟨Z384,(R (R Z6080 u70 70) u110 110),Z384,Z384⟩,⟨Z1201,(R (R Z7025 u70 70) u110 110),Z1201,Z1201⟩,⟨(R u44 Z2448 44),(R Z7775 u104 104),(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3463⟩,⟨⟨Z608,(R Z6717 u70 70),Z608,Z608⟩,⟨(R u91 Z1425 91),(R Z7267 u104 104),(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R Z2699 u100 100),Z3832⟩,⟨⟨Z759,(R (R Z6815 u85 85) u118 118),Z759,Z759⟩,⟨Z1642,(R Z7458 u118 118),Z1642,Z1642⟩,(R u121 Z2937 121),Z5022⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5847,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1038,(R Z6954 u70 70),Z1038,Z1038⟩,⟨(R u44 Z2235 44),(R (R Z7621 u85 85) u110 110),(R u44 Z2235 44),(R u44 Z2235 44)⟩,Z3270⟩,⟨⟨(R u65 Z450 65),Z6238,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z7098 u85 85),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R (R Z2537 u97 97) u117 117),(R Z7811 u104 104),(R (R Z2537 u97 97) u117 117),(R (R Z2537 u97 97) u117 117)⟩,Z3570⟩,⟨⟨(R (R Z669 u69 69) u109 109),Z6736,(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,⟨Z1500,Z7308,Z1500,Z1500⟩,Z2829,(R Z4023 u8 8)⟩,⟨⟨(R Z801 u8 8),(R Z6853 u118 118),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R (R u98 (R Z1762 u97 97) 98) u100 100),(R Z7492 u85 85),(R (R u98 (R Z1762 u97 97) 98) u100 100),(R (R u98 (R Z1762 u97 97) 98) u100 100)⟩,(R u121 Z2977 121),Z5115⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5974,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u22 Z1107 22),(R Z6973 u70 70),(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨(R Z2353 u38 38),(R (R Z7661 u104 104) u110 110),(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3310⟩,⟨⟨Z501,(R (R Z6420 u85 85) u104 104),Z501,Z501⟩,⟨Z1355,Z7165,Z1355,Z1355⟩,⟨Z2623,(R Z7850 u118 118),Z2623,Z2623⟩,Z3689⟩,⟨⟨Z686,Z6762,Z686,Z686⟩,⟨Z1549,(R Z7350 u118 118),Z1549,Z1549⟩,Z2863,(R Z4754 u8 8)⟩,⟨⟨Z829,(R Z6887 u70 70),Z829,Z829⟩,⟨(R u44 (R u36 Z1838 36) 44),(R Z7519 u118 118),(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,(R Z3099 u108 108),Z5261⟩⟩,⟨⟨⟨(R Z192 u100 100),(R Z6036 u70 70),(R Z192 u100 100),(R Z192 u100 100)⟩,⟨Z1168,(R (R Z7001 u70 70) u104 104),Z1168,Z1168⟩,⟨(R (R Z2429 u103 103) u109 109),(R Z7686 u118 118),(R (R Z2429 u103 103) u109 109),(R (R Z2429 u103 103) u109 109)⟩,Z3384⟩,⟨⟨(R u91 Z558 91),(R Z6524 u118 118),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1389 91),(R (R Z7221 u85 85) u110 110),(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R u36 Z2664 36),Z3754⟩,⟨⟨Z729,(R Z6790 u118 118),Z729,Z729⟩,⟨(R u91 Z1597 91),(R Z7408 u118 118),(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2892,(R Z4890 u8 8)⟩,⟨⟨(R Z935 u86 86),(R Z6913 u70 70),(R Z935 u86 86),(R Z935 u86 86)⟩,⟨(R (R Z2035 u8 8) u38 38),(R Z7565 u118 118),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,Z3174,Z5535⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5748,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1022,(R (R Z6940 u70 70) u110 110),Z1022,Z1022⟩,⟨(R Z2221 u108 108),(R Z7601 u85 85),(R Z2221 u108 108),(R Z2221 u108 108)⟩,Z3247⟩,⟨⟨(R (R Z401 u70 70) u104 104),(R (R Z6092 u70 70) u118 118),(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨Z1234,(R Z7029 u70 70),Z1234,Z1234⟩,⟨(R u44 Z2452 44),(R Z7791 u118 118),(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3472⟩,⟨⟨(R Z617 u108 108),(R Z6722 u70 70),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u91 Z1430 91),(R Z7271 u104 104),(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R u37 Z2716 37),Z3859⟩,⟨⟨Z765,(R Z6823 u110 110),Z765,Z765⟩,⟨Z1647,(R (R Z7465 u104 104) u118 118),Z1647,Z1647⟩,(R u121 Z2942 121),Z5038⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z5851,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1068,(R Z6958 u70 70),Z1068,Z1068⟩,⟨(R u44 (R u36 Z2240 36) 44),(R (R Z7627 u85 85) u118 118),(R u44 (R u36 Z2240 36) 44),(R u44 (R u36 Z2240 36) 44)⟩,Z3274⟩,⟨⟨Z480,(R Z6317 u104 104),Z480,Z480⟩,⟨Z1307,(R (R Z7104 u85 85) u118 118),Z1307,Z1307⟩,⟨(R Z2567 u34 34),(R (R Z7815 u104 104) u118 118),(R Z2567 u34 34),(R Z2567 u34 34)⟩,Z3596⟩,⟨⟨Z673,Z6746,Z673,Z673⟩,⟨(R u22 Z1505 22),(R Z7323 u85 85),(R u22 Z1505 22),(R u22 Z1505 22)⟩,Z2837,Z4095⟩,⟨⟨Z810,(R (R Z6860 u104 104) u118 118),Z810,Z810⟩,⟨(R (R (R Z1813 u97 97) u100 100) u103 103),(R Z7497 u85 85),(R (R (R Z1813 u97 97) u100 100) u103 103),(R (R (R Z1813 u97 97) u100 100) u103 103)⟩,(R u121 Z2982 121),Z5145⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5984,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u22 Z1111 22),(R Z6978 u70 70),(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z2388,(R Z7665 u104 104),Z2388,Z2388⟩,Z3315⟩,⟨⟨Z509,(R Z6441 u85 85),Z509,Z509⟩,⟨(R u27 Z1364 27),Z7177,(R u27 Z1364 27),(R u27 Z1364 27)⟩,Z2632,Z3694⟩,⟨⟨Z690,Z6768,Z690,Z690⟩,⟨(R u27 Z1559 27),(R Z7372 u104 104),(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z2869,(R Z4764 u8 8)⟩,⟨⟨(R u65 Z866 65),(R Z6892 u70 70),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u37 Z1885 37),(R Z7536 u118 118),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R Z3103 u108 108),Z5369⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R (R Z6050 u70 70) u85 85),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1181,(R (R Z7006 u70 70) u118 118),Z1181,Z1181⟩,⟨Z2435,(R (R Z7709 u104 104) u118 118),Z2435,Z2435⟩,Z3413⟩,⟨⟨Z576,(R (R Z6606 u104 104) u110 110),Z576,Z576⟩,⟨Z1394,(R Z7230 u104 104),Z1394,Z1394⟩,Z2675,Z3778⟩,⟨⟨Z738,(R Z6798 u104 104),Z738,Z738⟩,⟨Z1618,(R (R Z7417 u85 85) u110 110),Z1618,Z1618⟩,(R (R Z2908 u104 104) u118 118),Z4904⟩,⟨⟨(R u91 Z967 91),(R (R Z6919 u70 70) u85 85),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u121 Z2106 121),(R (R Z7570 u85 85) u104 104),(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z3188,Z5587⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5752,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1028,(R Z6944 u70 70),Z1028,Z1028⟩,⟨(R u44 Z2227 44),(R (R Z7607 u85 85) u104 104),(R u44 Z2227 44),(R u44 Z2227 44)⟩,Z3259⟩,⟨⟨(R (R Z405 u70 70) u104 104),(R Z6100 u70 70),(R (R Z405 u70 70) u104 104),(R (R Z405 u70 70) u104 104)⟩,⟨Z1247,(R (R Z7034 u70 70) u118 118),Z1247,Z1247⟩,⟨Z2471,(R (R Z7803 u104 104) u110 110),Z2471,Z2471⟩,Z3519⟩,⟨⟨Z643,(R Z6727 u70 70),Z643,Z643⟩,⟨Z1469,(R Z7287 u118 118),Z1469,Z1469⟩,(R u22 Z2768 22),Z3868⟩,⟨⟨Z773,Z6827,Z773,Z773⟩,⟨Z1651,(R (R Z7476 u110 110) u118 118),Z1651,Z1651⟩,Z2946,Z5064⟩⟩,⟨⟨⟨Z88,Z5871,Z88,Z88⟩,⟨(R u22 Z1099 22),(R (R (R Z6963 u70 70) u85 85) u104 104),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨(R u44 Z2246 44),(R (R Z7631 u85 85) u118 118),(R u44 Z2246 44),(R u44 Z2246 44)⟩,Z3279⟩,⟨⟨Z484,(R Z6350 u85 85),Z484,Z484⟩,⟨Z1330,(R Z7115 u118 118),Z1330,Z1330⟩,⟨(R u98 Z2581 98),(R Z7836 u110 110),(R u98 Z2581 98),(R u98 Z2581 98)⟩,Z3616⟩,⟨⟨Z677,(R Z6751 u85 85),Z677,Z677⟩,⟨Z1513,(R (R Z7329 u85 85) u118 118),Z1513,Z1513⟩,(R (R Z2855 u103 103) u117 117),Z4657⟩,⟨⟨Z818,Z6876,Z818,Z818⟩,⟨(R u36 Z1824 36),Z7503,(R u36 Z1824 36),(R u36 Z1824 36)⟩,(R u121 (R u91 Z3029 91) 121),Z5177⟩⟩,⟨⟨⟨(R u36 Z161 36),(R Z6006 u110 110),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R u22 Z1115 22),(R Z6983 u70 70),(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨Z2401,(R Z7676 u110 110),Z2401,Z2401⟩,Z3353⟩,⟨⟨(R u27 Z531 27),(R Z6462 u104 104),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1380 91),Z7198,(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2644,Z3742⟩,⟨⟨Z703,Z6774,Z703,Z703⟩,⟨(R u27 Z1571 27),(R Z7376 u104 104),(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2873,(R Z4777 u8 8)⟩,⟨⟨Z913,(R (R Z6898 u70 70) u118 118),Z913,Z913⟩,⟨(R u37 Z1961 37),(R Z7542 u104 104),(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u121 Z3132 121),Z5390⟩⟩,⟨⟨⟨(R Z322 u8 8),(R Z6058 u70 70),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1193,(R (R Z7011 u70 70) u104 104),Z1193,Z1193⟩,⟨Z2439,(R Z7727 u118 118),Z2439,Z2439⟩,Z3433⟩,⟨⟨(R u44 Z585 44),(R Z6622 u104 104),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u27 Z1398 27),Z7236,(R u27 Z1398 27),(R u27 Z1398 27)⟩,Z2684,Z3818⟩,⟨⟨Z750,Z6804,Z750,Z750⟩,⟨Z1624,(R Z7426 u104 104),Z1624,Z1624⟩,(R u57 Z2929 57),Z4933⟩,⟨⟨(R u91 Z977 91),(R (R Z6924 u70 70) u104 104),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u44 Z2130 44),(R (R Z7575 u85 85) u118 118),(R u44 Z2130 44),(R u44 Z2130 44)⟩,(R (R Z3209 u110 110) u118 118),Z5634⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z5691,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1002,(R Z6931 u70 70),Z1002,Z1002⟩,⟨(R u44 Z2175 44),(R (R Z7582 u85 85) u110 110),(R u44 Z2175 44),(R u44 Z2175 44)⟩,Z3234⟩,⟨⟨(R (R Z349 u69 69) u103 103),(R (R Z6070 u70 70) u104 104),(R (R Z349 u69 69) u103 103),(R (R Z349 u69 69) u103 103)⟩,⟨(R Z1198 u85 85),(R (R Z7022 u70 70) u110 110),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2445,(R Z7772 u104 104),Z2445,Z2445⟩,Z3446⟩,⟨⟨Z602,(R Z6714 u70 70),Z602,Z602⟩,⟨(R u91 Z1422 91),Z7263,(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R Z2696 u100 100),Z3826⟩,⟨⟨Z755,(R (R Z6812 u85 85) u110 110),Z755,Z755⟩,⟨Z1636,Z7432,Z1636,Z1636⟩,(R u121 Z2934 121),Z5005⟩⟩,⟨⟨⟨Z35,Z5820,Z35,Z35⟩,⟨Z1034,(R Z6950 u70 70),Z1034,Z1034⟩,⟨(R u44 (R u36 Z2232 36) 44),(R (R Z7618 u85 85) u110 110),(R u44 (R u36 Z2232 36) 44),(R u44 (R u36 Z2232 36) 44)⟩,Z3266⟩,⟨⟨(R u65 Z437 65),(R Z6202 u104 104),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z7086,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R (R (R Z2487 u104 104) u108 108) u110 110),(R Z7808 u104 104),(R (R (R Z2487 u104 104) u108 108) u110 110),(R (R (R Z2487 u104 104) u108 108) u110 110)⟩,Z3563⟩,⟨⟨(R Z665 u69 69),Z6732,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R Z1495 u85 85),(R Z7301 u110 110),(R Z1495 u85 85),(R Z1495 u85 85)⟩,Z2815,Z3881⟩,⟨⟨Z783,(R Z6848 u104 104),Z783,Z783⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z7486 u118 118),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,(R u121 Z2974 121),Z5083⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5962,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u22 Z1104 22),(R (R Z6969 u70 70) u85 85),(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨(R u37 Z2291 37),Z7656,(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3291⟩,⟨⟨Z498,(R Z6416 u85 85),Z498,Z498⟩,⟨Z1348,(R Z7142 u118 118),Z1348,Z1348⟩,⟨Z2594,(R Z7846 u118 118),Z2594,Z2594⟩,Z3663⟩,⟨⟨Z682,Z6759,Z682,Z682⟩,⟨Z1545,Z7339,Z1545,Z1545⟩,Z2860,(R Z4744 u8 8)⟩,⟨⟨Z824,Z6883,Z824,Z824⟩,⟨(R u44 (R u36 Z1835 36) 44),Z7513,(R u44 (R u36 Z1835 36) 44),(R u44 (R u36 Z1835 36) 44)⟩,Z3074,Z5191⟩⟩,⟨⟨⟨(R Z189 u100 100),Z6022,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1160,(R (R Z6989 u70 70) u118 118),Z1160,Z1160⟩,⟨Z2414,Z7683,Z2414,Z2414⟩,Z3378⟩,⟨⟨(R u91 Z554 91),(R Z6482 u118 118),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1385 91),(R Z7215 u85 85),(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R u36 Z2659 36),Z3749⟩,⟨⟨Z724,Z6782,Z724,Z724⟩,⟨(R u91 Z1591 91),(R Z7396 u118 118),(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2882,(R Z4885 u8 8)⟩,⟨⟨(R Z932 u86 86),(R Z6908 u70 70),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R u37 Z1972 37),(R Z7558 u118 118),(R u37 Z1972 37),(R u37 Z1972 37)⟩,Z3166,Z5404⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z5736,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1018,(R Z6935 u70 70),Z1018,Z1018⟩,⟨(R Z2217 u108 108),(R (R Z7597 u85 85) u104 104),(R Z2217 u108 108),(R Z2217 u108 108)⟩,Z3241⟩,⟨⟨Z385,(R Z6086 u70 70),Z385,Z385⟩,⟨Z1210,(R (R Z7026 u70 70) u110 110),Z1210,Z1210⟩,⟨Z2449,(R (R Z7784 u110 110) u118 118),Z2449,Z2449⟩,Z3465⟩,⟨⟨(R Z613 u108 108),(R (R Z6718 u70 70) u85 85),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u91 Z1426 91),(R Z7268 u104 104),(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R u37 Z2703 37),Z3835⟩,⟨⟨Z760,(R Z6816 u85 85),Z760,Z760⟩,⟨Z1643,(R (R Z7462 u104 104) u110 110),Z1643,Z1643⟩,(R u121 Z2939 121),Z5026⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5848,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1041,(R Z6955 u70 70),Z1041,Z1041⟩,⟨(R u44 Z2236 44),(R Z7623 u85 85),(R u44 Z2236 44),(R u44 Z2236 44)⟩,Z3271⟩,⟨⟨Z455,Z6258,Z455,Z455⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z7099 u85 85) u104 104),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2541,(R (R Z7812 u104 104) u118 118),Z2541,Z2541⟩,Z3572⟩,⟨⟨(R (R Z670 u69 69) u109 109),Z6743,(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,⟨Z1501,(R Z7312 u104 104),Z1501,Z1501⟩,Z2830,(R Z4033 u8 8)⟩,⟨⟨(R Z803 u8 8),(R (R Z6857 u104 104) u110 110),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1765,(R (R Z7493 u85 85) u104 104),Z1765,Z1765⟩,(R u121 Z2978 121),Z5116⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5978 u85 85),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u22 Z1108 22),(R (R Z6974 u70 70) u104 104),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨(R Z2354 u38 38),(R Z7662 u104 104),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3312⟩,⟨⟨Z506,(R Z6434 u85 85),Z506,Z506⟩,⟨Z1356,(R Z7167 u118 118),Z1356,Z1356⟩,⟨Z2626,(R Z7852 u118 118),Z2626,Z2626⟩,Z3690⟩,⟨⟨Z687,Z6764,Z687,Z687⟩,⟨(R Z1551 u86 86),(R Z7362 u104 104),(R Z1551 u86 86),(R Z1551 u86 86)⟩,Z2865,(R Z4755 u8 8)⟩,⟨⟨Z830,(R (R Z6888 u70 70) u85 85),Z830,Z830⟩,⟨(R u37 Z1879 37),(R Z7531 u104 104),(R u37 Z1879 37),(R u37 Z1879 37)⟩,Z3100,Z5294⟩⟩,⟨⟨⟨(R Z193 u100 100),(R Z6038 u70 70),(R Z193 u100 100),(R Z193 u100 100)⟩,⟨Z1172,(R (R Z7003 u70 70) u110 110),Z1172,Z1172⟩,⟨(R (R Z2430 u103 103) u109 109),Z7700,(R (R Z2430 u103 103) u109 109),(R (R Z2430 u103 103) u109 109)⟩,Z3386⟩,⟨⟨Z560,(R Z6572 u104 104),Z560,Z560⟩,⟨(R u91 Z1390 91),(R Z7223 u85 85),(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R u36 Z2666 36),Z3756⟩,⟨⟨Z732,Z6791,Z732,Z732⟩,⟨(R u91 Z1598 91),(R Z7411 u85 85),(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2894,(R Z4898 u8 8)⟩,⟨⟨(R u27 Z941 27),(R Z6915 u70 70),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z2086,Z7566,Z2086,Z2086⟩,Z3175,Z5568⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5749,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1025,(R Z6941 u70 70),Z1025,Z1025⟩,⟨(R u44 Z2224 44),(R (R Z7602 u85 85) u118 118),(R u44 Z2224 44),(R u44 Z2224 44)⟩,Z3251⟩,⟨⟨(R (R Z402 u70 70) u104 104),(R Z6093 u70 70),(R (R Z402 u70 70) u104 104),(R (R Z402 u70 70) u104 104)⟩,⟨Z1235,(R (R Z7031 u70 70) u118 118),Z1235,Z1235⟩,⟨(R u44 Z2453 44),Z7792,(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3475⟩,⟨⟨Z618,(R (R Z6723 u70 70) u104 104),Z618,Z618⟩,⟨Z1446,(R Z7279 u110 110),Z1446,Z1446⟩,(R u37 Z2720 37),Z3860⟩,⟨⟨Z768,Z6824,Z768,Z768⟩,⟨Z1648,(R Z7467 u104 104),Z1648,Z1648⟩,(R u121 Z2943 121),Z5039⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5857,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u22 Z1096 22),(R (R Z6959 u70 70) u85 85),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R u44 (R u36 Z2241 36) 44),(R Z7628 u85 85),(R u44 (R u36 Z2241 36) 44),(R u44 (R u36 Z2241 36) 44)⟩,Z3275⟩,⟨⟨Z481,(R Z6319 u104 104),Z481,Z481⟩,⟨Z1324,Z7109,Z1324,Z1324⟩,⟨(R u98 Z2570 98),(R (R Z7816 u104 104) u118 118),(R u98 Z2570 98),(R u98 Z2570 98)⟩,Z3613⟩,⟨⟨Z674,Z6748,Z674,Z674⟩,⟨Z1507,(R (R Z7324 u85 85) u104 104),Z1507,Z1507⟩,Z2839,Z4107⟩,⟨⟨Z812,(R (R Z6871 u110 110) u118 118),Z812,Z812⟩,⟨(R (R (R Z1814 u97 97) u100 100) u103 103),(R (R Z7498 u85 85) u118 118),(R (R (R Z1814 u97 97) u100 100) u103 103),(R (R (R Z1814 u97 97) u100 100) u103 103)⟩,(R u57 (R u27 Z3003 27) 57),Z5165⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5986,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u22 Z1112 22),(R (R Z6979 u70 70) u118 118),(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨Z2389,(R Z7673 u110 110),Z2389,Z2389⟩,Z3316⟩,⟨⟨Z510,Z6458,Z510,Z510⟩,⟨(R u27 Z1377 27),Z7179,(R u27 Z1377 27),(R u27 Z1377 27)⟩,Z2636,Z3696⟩,⟨⟨Z691,Z6770,Z691,Z691⟩,⟨(R u27 Z1560 27),(R Z7373 u104 104),(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2870,(R Z4765 u8 8)⟩,⟨⟨(R Z878 u85 85),(R (R Z6893 u70 70) u104 104),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R (R u37 Z1888 37) u38 38),Z7537,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,Z3105,Z5382⟩⟩,⟨⟨⟨(R u37 (R u1 Z213 1) 37),(R (R Z6052 u70 70) u85 85),(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,⟨Z1182,(R Z7007 u70 70),Z1182,Z1182⟩,⟨(R u44 Z2436 44),(R (R Z7720 u110 110) u118 118),(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3415⟩,⟨⟨(R u44 Z578 44),(R (R Z6618 u104 104) u118 118),(R u44 Z578 44),(R u44 Z578 44)⟩,⟨(R u27 Z1395 27),Z7233,(R u27 Z1395 27),(R u27 Z1395 27)⟩,Z2677,Z3780⟩,⟨⟨Z739,(R Z6800 u110 110),Z739,Z739⟩,⟨Z1620,(R Z7419 u85 85),Z1620,Z1620⟩,(R (R Z2909 u104 104) u118 118),Z4914⟩,⟨⟨(R u91 Z970 91),(R Z6920 u70 70),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R (R Z2112 u97 97) u109 109),(R (R Z7572 u85 85) u110 110),(R (R Z2112 u97 97) u109 109),(R (R Z2112 u97 97) u109 109)⟩,Z3197,Z5591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5789,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1029,(R Z6945 u70 70),Z1029,Z1029⟩,⟨(R u44 (R u36 Z2228 36) 44),(R (R Z7608 u85 85) u104 104),(R u44 (R u36 Z2228 36) 44),(R u44 (R u36 Z2228 36) 44)⟩,Z3260⟩,⟨⟨Z406,(R Z6120 u85 85),Z406,Z406⟩,⟨(R Z1248 u86 86),(R (R Z7035 u70 70) u118 118),(R Z1248 u86 86),(R Z1248 u86 86)⟩,⟨(R (R (R Z2482 u104 104) u108 108) u110 110),(R (R Z7804 u104 104) u110 110),(R (R (R Z2482 u104 104) u108 108) u110 110),(R (R (R Z2482 u104 104) u108 108) u110 110)⟩,Z3524⟩,⟨⟨Z645,(R (R Z6728 u70 70) u118 118),Z645,Z645⟩,⟨Z1470,(R Z7290 u118 118),Z1470,Z1470⟩,(R Z2774 u38 38),Z3874⟩,⟨⟨Z774,Z6830,Z774,Z774⟩,⟨Z1652,(R Z7478 u110 110),Z1652,Z1652⟩,(R u57 Z2950 57),Z5065⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5872,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u22 Z1100 22),(R (R (R Z6965 u70 70) u85 85) u110 110),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨(R u37 Z2278 37),(R Z7640 u118 118),(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3281⟩,⟨⟨Z485,Z6354,Z485,Z485⟩,⟨Z1331,Z7116,Z1331,Z1331⟩,⟨Z2582,(R (R Z7837 u110 110) u118 118),Z2582,Z2582⟩,Z3618⟩,⟨⟨Z678,Z6752,Z678,Z678⟩,⟨(R u22 Z1514 22),Z7334,(R u22 Z1514 22),(R u22 Z1514 22)⟩,(R (R Z2856 u103 103) u117 117),Z4659⟩,⟨⟨Z820,(R Z6878 u118 118),Z820,Z820⟩,⟨(R u36 Z1825 36),(R Z7504 u104 104),(R u36 Z1825 36),(R u36 Z1825 36)⟩,(R u121 (R u91 Z3038 91) 121),Z5184⟩⟩,⟨⟨⟨(R Z162 u8 8),Z6014,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1148,(R (R Z6984 u70 70) u104 104),Z1148,Z1148⟩,⟨Z2403,Z7678,Z2403,Z2403⟩,Z3372⟩,⟨⟨(R u91 Z541 91),(R Z6463 u104 104),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1381 91),(R Z7202 u85 85),(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2646,Z3743⟩,⟨⟨Z709,(R Z6776 u118 118),Z709,Z709⟩,⟨(R u27 Z1572 27),(R (R Z7385 u110 110) u118 118),(R u27 Z1572 27),(R u27 Z1572 27)⟩,Z2874,(R Z4795 u8 8)⟩,⟨⟨Z924,(R Z6899 u70 70),Z924,Z924⟩,⟨(R u37 Z1962 37),(R (R Z7543 u104 104) u118 118),(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u121 Z3138 121),Z5394⟩⟩,⟨⟨⟨(R Z323 u8 8),(R Z6060 u70 70),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1194,(R (R Z7012 u70 70) u104 104),Z1194,Z1194⟩,⟨(R u44 Z2440 44),(R Z7730 u118 118),(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3434⟩,⟨⟨Z586,(R Z6624 u104 104),Z586,Z586⟩,⟨(R u27 Z1400 27),(R Z7242 u110 110),(R u27 Z1400 27),(R u27 Z1400 27)⟩,Z2686,Z3820⟩,⟨⟨Z751,(R Z6806 u85 85),Z751,Z751⟩,⟨Z1626,(R Z7428 u110 110),Z1626,Z1626⟩,(R u121 Z2930 121),Z4948⟩,⟨⟨(R u91 Z980 91),(R (R Z6926 u70 70) u110 110),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u98 Z2152 98),(R Z7576 u85 85),(R u98 Z2152 98),(R u98 Z2152 98)⟩,(R (R Z3210 u110 110) u118 118),Z5636⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5725,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1008,(R Z6932 u70 70),Z1008,Z1008⟩,⟨Z2207,(R Z7584 u85 85),Z2207,Z2207⟩,Z3236⟩,⟨⟨(R (R Z350 u69 69) u103 103),(R (R Z6072 u70 70) u104 104),(R (R Z350 u69 69) u103 103),(R (R Z350 u69 69) u103 103)⟩,⟨Z1199,(R (R Z7023 u70 70) u110 110),Z1199,Z1199⟩,⟨(R u44 Z2446 44),(R (R Z7773 u104 104) u118 118),(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3449⟩,⟨⟨Z603,(R Z6715 u70 70),Z603,Z603⟩,⟨(R u91 Z1423 91),Z7264,(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R Z2697 u100 100),Z3828⟩,⟨⟨Z757,(R Z6813 u85 85),Z757,Z757⟩,⟨Z1640,(R Z7438 u110 110),Z1640,Z1640⟩,(R u121 Z2935 121),Z5008⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5833,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1035,(R (R Z6951 u70 70) u104 104),Z1035,Z1035⟩,⟨(R u44 Z2233 44),(R (R Z7619 u85 85) u110 110),(R u44 Z2233 44),(R u44 Z2233 44)⟩,Z3268⟩,⟨⟨(R u65 Z441 65),(R Z6204 u104 104),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z7092 u118 118),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u121 Z2516 121),(R (R Z7809 u104 104) u118 118),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3564⟩,⟨⟨(R (R Z666 u69 69) u109 109),Z6734,(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,⟨Z1496,(R Z7304 u118 118),Z1496,Z1496⟩,Z2821,Z3883⟩,⟨⟨(R Z798 u8 8),(R Z6850 u110 110),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z7489 u85 85),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,(R u121 Z2975 121),Z5084⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5966,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u22 Z1105 22),(R (R Z6970 u70 70) u85 85),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨(R Z2350 u38 38),(R Z7657 u118 118),(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3293⟩,⟨⟨Z499,(R (R Z6418 u85 85) u104 104),Z499,Z499⟩,⟨Z1350,(R (R Z7149 u104 104) u118 118),Z1350,Z1350⟩,⟨Z2595,(R Z7847 u118 118),Z2595,Z2595⟩,Z3666⟩,⟨⟨Z684,Z6760,Z684,Z684⟩,⟨(R Z1547 u86 86),(R Z7340 u118 118),(R Z1547 u86 86),(R Z1547 u86 86)⟩,Z2861,(R Z4745 u8 8)⟩,⟨⟨Z826,(R Z6885 u70 70),Z826,Z826⟩,⟨(R u44 (R u36 Z1836 36) 44),Z7517,(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,Z3089,Z5204⟩⟩,⟨⟨⟨(R Z190 u100 100),Z6024,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1164,(R Z6990 u70 70),Z1164,Z1164⟩,⟨Z2415,Z7684,Z2415,Z2415⟩,Z3380⟩,⟨⟨(R u91 Z555 91),(R Z6484 u118 118),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1387 91),(R Z7218 u85 85),(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R u36 Z2661 36),Z3750⟩,⟨⟨Z726,(R Z6787 u110 110),Z726,Z726⟩,⟨(R u91 Z1592 91),(R Z7398 u85 85),(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2884,(R Z4886 u8 8)⟩,⟨⟨Z933,(R (R Z6909 u70 70) u104 104),Z933,Z933⟩,⟨(R u37 Z1973 37),(R Z7561 u118 118),(R u37 Z1973 37),(R u37 Z1973 37)⟩,Z3172,Z5405⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z5737,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1019,(R Z6937 u70 70),Z1019,Z1019⟩,⟨(R Z2219 u108 108),(R (R Z7599 u85 85) u110 110),(R Z2219 u108 108),(R Z2219 u108 108)⟩,Z3245⟩,⟨⟨Z387,(R Z6088 u70 70),Z387,Z387⟩,⟨(R u22 Z1216 22),(R Z7027 u70 70),(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨Z2450,(R Z7788 u118 118),Z2450,Z2450⟩,Z3469⟩,⟨⟨(R Z614 u108 108),(R Z6719 u70 70),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u91 Z1428 91),(R (R Z7269 u104 104) u118 118),(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R u37 Z2708 37),Z3841⟩,⟨⟨Z761,Z6820,Z761,Z761⟩,⟨Z1644,(R Z7463 u104 104),Z1644,Z1644⟩,(R u121 Z2940 121),Z5029⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5849,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u22 Z1044 22),(R (R Z6956 u70 70) u118 118),(R u22 Z1044 22),(R u22 Z1044 22)⟩,⟨(R u44 (R u36 Z2238 36) 44),(R (R Z7624 u85 85) u118 118),(R u44 (R u36 Z2238 36) 44),(R u44 (R u36 Z2238 36) 44)⟩,Z3272⟩,⟨⟨Z459,(R Z6282 u118 118),Z459,Z459⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z7101 u85 85) u110 110),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2552,(R Z7813 u104 104),Z2552,Z2552⟩,Z3574⟩,⟨⟨Z671,Z6744,Z671,Z671⟩,⟨(R u22 Z1502 22),(R Z7317 u118 118),(R u22 Z1502 22),(R u22 Z1502 22)⟩,Z2831,(R Z4035 u8 8)⟩,⟨⟨Z805,(R Z6858 u104 104),Z805,Z805⟩,⟨Z1811,(R (R Z7495 u85 85) u110 110),Z1811,Z1811⟩,(R u121 Z2979 121),Z5127⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5980 u85 85),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u22 Z1109 22),(R (R Z6976 u70 70) u110 110),(R u22 Z1109 22),(R u22 Z1109 22)⟩,⟨(R Z2355 u38 38),(R Z7663 u104 104),(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3313⟩,⟨⟨Z507,(R Z6436 u85 85),Z507,Z507⟩,⟨Z1357,(R Z7170 u118 118),Z1357,Z1357⟩,Z2627,Z3691⟩,⟨⟨Z688,Z6765,Z688,Z688⟩,⟨(R Z1552 u86 86),(R Z7367 u118 118),(R Z1552 u86 86),(R Z1552 u86 86)⟩,Z2866,(R Z4757 u8 8)⟩,⟨⟨(R u1 Z836 1),(R Z6889 u70 70),(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R u37 Z1880 37),(R Z7533 u110 110),(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R Z3101 u108 108),Z5295⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R Z6042 u70 70),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1173,(R Z7004 u70 70),Z1173,Z1173⟩,⟨(R (R Z2432 u103 103) u109 109),(R Z7702 u118 118),(R (R Z2432 u103 103) u109 109),(R (R Z2432 u103 103) u109 109)⟩,Z3390⟩,⟨⟨Z565,(R Z6590 u118 118),Z565,Z565⟩,⟨(R u91 Z1392 91),(R (R Z7224 u85 85) u118 118),(R u91 Z1392 91),(R u91 Z1392 91)⟩,(R u36 Z2667 36),Z3757⟩,⟨⟨Z733,(R Z6793 u85 85),Z733,Z733⟩,⟨Z1606,(R Z7414 u85 85),Z1606,Z1606⟩,Z2903,(R Z4899 u8 8)⟩,⟨⟨(R u27 Z954 27),(R Z6917 u70 70),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u121 Z2093 121),(R Z7567 u85 85),(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z3178,Z5569⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5750,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1026,(R Z6942 u70 70),Z1026,Z1026⟩,⟨(R u44 (R u36 Z2225 36) 44),(R Z7603 u85 85),(R u44 (R u36 Z2225 36) 44),(R u44 (R u36 Z2225 36) 44)⟩,Z3252⟩,⟨⟨(R (R Z403 u70 70) u104 104),(R Z6094 u70 70),(R (R Z403 u70 70) u104 104),(R (R Z403 u70 70) u104 104)⟩,⟨Z1237,(R Z7032 u70 70),Z1237,Z1237⟩,⟨(R u44 Z2454 44),(R Z7794 u118 118),(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3508⟩,⟨⟨Z639,(R (R Z6725 u70 70) u110 110),Z639,Z639⟩,⟨Z1447,(R (R Z7280 u110 110) u118 118),Z1447,Z1447⟩,Z2755,Z3861⟩,⟨⟨Z770,Z6825,Z770,Z770⟩,⟨Z1649,(R Z7474 u110 110),Z1649,Z1649⟩,(R u121 Z2944 121),Z5040⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z5869,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R u22 Z1097 22),(R (R Z6960 u70 70) u85 85),(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨(R u44 Z2242 44),(R Z7629 u85 85),(R u44 Z2242 44),(R u44 Z2242 44)⟩,Z3277⟩,⟨⟨Z482,Z6334,Z482,Z482⟩,⟨Z1328,(R Z7110 u104 104),Z1328,Z1328⟩,⟨Z2571,(R Z7817 u104 104),Z2571,Z2571⟩,Z3614⟩,⟨⟨Z675,Z6749,Z675,Z675⟩,⟨(R u22 Z1508 22),(R (R Z7326 u85 85) u110 110),(R u22 Z1508 22),(R u22 Z1508 22)⟩,Z2850,Z4163⟩,⟨⟨Z814,Z6874,Z814,Z814⟩,⟨(R (R Z1817 u97 97) u103 103),(R Z7499 u85 85),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,(R u57 (R u27 Z3012 27) 57),Z5171⟩⟩,⟨⟨⟨Z139,Z5994,Z139,Z139⟩,⟨(R u22 Z1113 22),(R Z6980 u70 70),(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨Z2392,(R Z7674 u110 110),Z2392,Z2392⟩,Z3326⟩,⟨⟨Z511,Z6460,Z511,Z511⟩,⟨(R u91 Z1378 91),(R Z7180 u104 104),(R u91 Z1378 91),(R u91 Z1378 91)⟩,Z2639,Z3697⟩,⟨⟨Z698,(R Z6771 u104 104),Z698,Z698⟩,⟨(R u27 Z1564 27),(R (R Z7374 u104 104) u118 118),(R u27 Z1564 27),(R u27 Z1564 27)⟩,Z2871,(R Z4766 u8 8)⟩,⟨⟨Z883,(R (R Z6895 u70 70) u110 110),Z883,Z883⟩,⟨(R u37 Z1959 37),(R (R Z7540 u104 104) u110 110),(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u57 Z3110 57),Z5383⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),(R Z6054 u70 70),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1183,(R Z7008 u70 70),Z1183,Z1183⟩,⟨Z2437,Z7723,Z2437,Z2437⟩,Z3417⟩,⟨⟨(R u44 Z580 44),(R (R Z6619 u104 104) u118 118),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u27 Z1396 27),Z7234,(R u27 Z1396 27),(R u27 Z1396 27)⟩,Z2680,Z3811⟩,⟨⟨Z745,Z6801,Z745,Z745⟩,⟨Z1622,(R (R Z7420 u85 85) u118 118),Z1622,Z1622⟩,(R (R Z2911 u104 104) u118 118),Z4917⟩,⟨⟨(R u91 Z971 91),(R Z6921 u70 70),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z2117,(R Z7573 u85 85),Z2117,Z2117⟩,(R (R Z3205 u110 110) u118 118),Z5601⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5793,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1031,(R (R Z6946 u70 70) u85 85),Z1031,Z1031⟩,⟨(R u44 Z2229 44),(R (R (R Z7609 u85 85) u104 104) u118 118),(R u44 Z2229 44),(R u44 Z2229 44)⟩,Z3263⟩,⟨⟨(R u1 Z408 1),Z6134,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1249 u86 86),Z7044,(R Z1249 u86 86),(R Z1249 u86 86)⟩,⟨(R (R (R Z2483 u104 104) u108 108) u110 110),(R (R (R Z7805 u104 104) u110 110) u118 118),(R (R (R Z2483 u104 104) u108 108) u110 110),(R (R (R Z2483 u104 104) u108 108) u110 110)⟩,Z3536⟩,⟨⟨Z647,(R Z6729 u70 70),Z647,Z647⟩,⟨Z1476,Z7293,Z1476,Z1476⟩,Z2806,Z3875⟩,⟨⟨Z775,Z6834,Z775,Z775⟩,⟨Z1656,(R Z7480 u118 118),Z1656,Z1656⟩,(R u57 Z2951 57),Z5066⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z5954 u70 70),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u22 Z1101 22),(R (R Z6966 u70 70) u85 85),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨(R u37 Z2281 37),(R Z7652 u104 104),(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3282⟩,⟨⟨Z488,Z6366,Z488,Z488⟩,⟨Z1344,Z7119,Z1344,Z1344⟩,⟨(R u98 Z2583 98),(R (R Z7840 u110 110) u118 118),(R u98 Z2583 98),(R u98 Z2583 98)⟩,Z3619⟩,⟨⟨Z679,Z6755,Z679,Z679⟩,⟨(R u22 Z1517 22),(R Z7335 u104 104),(R u22 Z1517 22),(R u22 Z1517 22)⟩,(R Z2857 u103 103),Z4667⟩,⟨⟨Z821,Z6879,Z821,Z821⟩,⟨(R u44 (R u36 Z1826 36) 44),(R Z7506 u110 110),(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,(R u121 (R u91 Z3040 91) 121),Z5187⟩⟩,⟨⟨⟨Z175,Z6016,Z175,Z175⟩,⟨Z1151,(R (R Z6986 u70 70) u110 110),Z1151,Z1151⟩,⟨Z2404,(R Z7679 u118 118),Z2404,Z2404⟩,Z3373⟩,⟨⟨(R u91 Z544 91),(R Z6464 u104 104),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1382 91),Z7206,(R u91 Z1382 91),(R u91 Z1382 91)⟩,Z2647,Z3745⟩,⟨⟨(R (R Z721 u70 70) u110 110),Z6777,(R (R Z721 u70 70) u110 110),(R (R Z721 u70 70) u110 110)⟩,⟨(R u91 Z1585 91),(R Z7387 u110 110),(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2875,(R Z4822 u8 8)⟩,⟨⟨Z925,(R Z6901 u70 70),Z925,Z925⟩,⟨(R u37 Z1969 37),(R Z7544 u104 104),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u121 Z3144 121),Z5399⟩⟩,⟨⟨⟨(R Z324 u8 8),(R Z6065 u70 70),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R Z1195 u85 85),(R (R (R Z7013 u70 70) u104 104) u118 118),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u44 Z2442 44),(R Z7731 u118 118),(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3441⟩,⟨⟨Z592,(R (R Z6662 u110 110) u118 118),Z592,Z592⟩,⟨(R u27 Z1401 27),(R Z7245 u118 118),(R u27 Z1401 27),(R u27 Z1401 27)⟩,Z2688,Z3822⟩,⟨⟨Z752,(R Z6807 u85 85),Z752,Z752⟩,⟨Z1628,Z7429,Z1628,Z1628⟩,(R u121 Z2931 121),Z4972⟩,⟨⟨(R u91 Z982 91),(R Z6928 u70 70),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u98 Z2163 98),(R Z7577 u85 85),(R u98 Z2163 98),(R u98 Z2163 98)⟩,Z3211,Z5648⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5734,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1011,(R (R Z6933 u70 70) u85 85),Z1011,Z1011⟩,⟨Z2211,(R (R Z7585 u85 85) u118 118),Z2211,Z2211⟩,Z3239⟩,⟨⟨(R (R Z352 u69 69) u103 103),(R (R Z6078 u70 70) u110 110),(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨(R Z1200 u85 85),(R (R (R Z7024 u70 70) u110 110) u118 118),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u44 Z2447 44),(R Z7774 u104 104),(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3460⟩,⟨⟨Z605,(R Z6716 u70 70),Z605,Z605⟩,⟨(R u91 Z1424 91),(R (R Z7266 u104 104) u110 110),(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R Z2698 u100 100),Z3830⟩,⟨⟨Z758,(R Z6814 u85 85),Z758,Z758⟩,⟨Z1641,(R Z7441 u118 118),Z1641,Z1641⟩,(R u121 Z2936 121),Z5021⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5845,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1037,(R (R Z6953 u70 70) u110 110),Z1037,Z1037⟩,⟨(R u44 (R u36 Z2234 36) 44),(R (R (R Z7620 u85 85) u110 110) u118 118),(R u44 (R u36 Z2234 36) 44),(R u44 (R u36 Z2234 36) 44)⟩,Z3269⟩,⟨⟨(R u65 Z443 65),(R Z6222 u118 118),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z7095 u85 85),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u121 Z2529 121),(R Z7810 u104 104),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3566⟩,⟨⟨(R (R Z668 u69 69) u109 109),(R Z6735 u85 85),(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,⟨(R Z1499 u85 85),(R Z7307 u85 85),(R Z1499 u85 85),(R Z1499 u85 85)⟩,Z2827,Z3885⟩,⟨⟨(R Z799 u8 8),Z6851,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u102 (R u98 Z1755 98) 102),(R Z7490 u85 85),(R u102 (R u98 Z1755 98) 102),(R u102 (R u98 Z1755 98) 102)⟩,(R u121 Z2976 121),Z5085⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5970,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u22 Z1106 22),(R Z6971 u70 70),(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨(R Z2351 u38 38),Z7658,(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3309⟩,⟨⟨Z500,(R (R Z6419 u85 85) u104 104),Z500,Z500⟩,⟨Z1351,(R Z7164 u118 118),Z1351,Z1351⟩,⟨Z2621,(R Z7849 u118 118),Z2621,Z2621⟩,Z3670⟩,⟨⟨Z685,(R Z6761 u118 118),Z685,Z685⟩,⟨(R Z1548 u86 86),(R Z7347 u110 110),(R Z1548 u86 86),(R Z1548 u86 86)⟩,Z2862,(R Z4747 u8 8)⟩,⟨⟨Z827,(R Z6886 u70 70),Z827,Z827⟩,⟨(R u36 Z1837 36),Z7518,(R u36 Z1837 36),(R u36 Z1837 36)⟩,Z3096,Z5228⟩⟩,⟨⟨⟨(R Z191 u100 100),(R Z6030 u70 70),(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z1167,(R Z6991 u70 70),Z1167,Z1167⟩,⟨Z2427,(R Z7685 u118 118),Z2427,Z2427⟩,Z3382⟩,⟨⟨(R u91 Z557 91),(R Z6522 u118 118),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1388 91),(R (R Z7219 u85 85) u104 104),(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u36 Z2663 36),Z3752⟩,⟨⟨Z728,Z6788,Z728,Z728⟩,⟨(R u91 Z1596 91),(R Z7405 u110 110),(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2890,(R Z4887 u8 8)⟩,⟨⟨(R Z934 u86 86),(R (R Z6911 u70 70) u110 110),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R u37 Z1974 37),(R Z7564 u118 118),(R u37 Z1974 37),(R u37 Z1974 37)⟩,Z3173,Z5412⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z5747,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1021,(R (R Z6938 u70 70) u104 104),Z1021,Z1021⟩,⟨(R Z2220 u108 108),(R Z7600 u85 85),(R Z2220 u108 108),(R Z2220 u108 108)⟩,Z3246⟩,⟨⟨Z396,(R (R Z6090 u70 70) u118 118),Z396,Z396⟩,⟨Z1233,(R (R Z7028 u70 70) u118 118),Z1233,Z1233⟩,⟨Z2451,Z7790,Z2451,Z2451⟩,Z3470⟩,⟨⟨(R Z616 u108 108),(R Z6720 u70 70),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u91 Z1429 91),(R Z7270 u104 104),(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R u37 Z2710 37),Z3854⟩,⟨⟨Z764,(R Z6821 u104 104),Z764,Z764⟩,⟨Z1646,(R Z7464 u104 104),Z1646,Z1646⟩,(R u121 Z2941 121),Z5033⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5850,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u22 Z1051 22),(R Z6957 u70 70),(R u22 Z1051 22),(R u22 Z1051 22)⟩,⟨(R u44 Z2239 44),(R Z7625 u85 85),(R u44 Z2239 44),(R u44 Z2239 44)⟩,Z3273⟩,⟨⟨Z471,Z6294,Z471,Z471⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z7103 u85 85),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2564 u34 34),(R Z7814 u104 104),(R Z2564 u34 34),(R Z2564 u34 34)⟩,Z3575⟩,⟨⟨Z672,(R Z6745 u118 118),Z672,Z672⟩,⟨Z1504,(R Z7320 u85 85),Z1504,Z1504⟩,Z2832,Z4093⟩,⟨⟨Z808,(R Z6859 u104 104),Z808,Z808⟩,⟨(R (R (R Z1812 u97 97) u100 100) u103 103),(R Z7496 u85 85),(R (R (R Z1812 u97 97) u100 100) u103 103),(R (R (R Z1812 u97 97) u100 100) u103 103)⟩,(R u121 Z2981 121),Z5141⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5982,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u22 Z1110 22),(R Z6977 u70 70),(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨Z2382,(R (R Z7664 u104 104) u118 118),Z2382,Z2382⟩,Z3314⟩,⟨⟨Z508,(R (R Z6438 u85 85) u118 118),Z508,Z508⟩,⟨Z1358,(R Z7171 u118 118),Z1358,Z1358⟩,Z2630,Z3692⟩,⟨⟨Z689,(R Z6766 u85 85),Z689,Z689⟩,⟨(R u27 Z1558 27),(R (R Z7371 u104 104) u110 110),(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2867,(R Z4761 u8 8)⟩,⟨⟨(R u65 Z859 65),(R Z6890 u70 70),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u37 Z1882 37),Z7535,(R u37 Z1882 37),(R u37 Z1882 37)⟩,(R Z3102 u108 108),Z5308⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R Z6046 u70 70),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1180,(R Z7005 u70 70),Z1180,Z1180⟩,⟨(R (R Z2434 u103 103) u109 109),Z7703,(R (R Z2434 u103 103) u109 109),(R (R Z2434 u103 103) u109 109)⟩,Z3412⟩,⟨⟨(R u44 Z574 44),(R Z6592 u118 118),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u91 Z1393 91),Z7229,(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2674,Z3763⟩,⟨⟨Z735,Z6794,Z735,Z735⟩,⟨Z1614,(R (R Z7415 u85 85) u104 104),Z1614,Z1614⟩,(R (R Z2906 u104 104) u118 118),(R Z4900 u8 8)⟩,⟨⟨(R u91 Z964 91),(R Z6918 u70 70),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u121 Z2100 121),(R Z7569 u85 85),(R u121 Z2100 121),(R u121 Z2100 121)⟩,Z3180,Z5570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5751,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1027,(R (R Z6943 u70 70) u118 118),Z1027,Z1027⟩,⟨(R u44 Z2226 44),(R (R (R Z7606 u85 85) u104 104) u110 110),(R u44 Z2226 44),(R u44 Z2226 44)⟩,Z3257⟩,⟨⟨(R Z404 u104 104),(R Z6095 u70 70),(R Z404 u104 104),(R Z404 u104 104)⟩,⟨Z1246,(R Z7033 u70 70),Z1246,Z1246⟩,⟨Z2455,(R Z7795 u118 118),Z2455,Z2455⟩,Z3509⟩,⟨⟨Z640,(R Z6726 u70 70),Z640,Z640⟩,⟨Z1455,(R Z7284 u118 118),Z1455,Z1455⟩,(R u22 Z2762 22),Z3866⟩,⟨⟨Z772,(R Z6826 u118 118),Z772,Z772⟩,⟨Z1650,(R Z7475 u110 110),Z1650,Z1650⟩,(R u121 Z2945 121),Z5052⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z5870,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u22 Z1098 22),(R (R Z6962 u70 70) u85 85),(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨(R u44 (R u36 Z2243 36) 44),(R (R Z7630 u85 85) u118 118),(R u44 (R u36 Z2243 36) 44),(R u44 (R u36 Z2243 36) 44)⟩,Z3278⟩,⟨⟨Z483,(R Z6338 u118 118),Z483,Z483⟩,⟨Z1329,Z7114,Z1329,Z1329⟩,⟨(R u98 Z2577 98),(R (R Z7834 u110 110) u118 118),(R u98 Z2577 98),(R u98 Z2577 98)⟩,Z3615⟩,⟨⟨Z676,Z6750,Z676,Z676⟩,⟨(R u22 Z1511 22),(R Z7328 u85 85),(R u22 Z1511 22),(R u22 Z1511 22)⟩,(R (R Z2853 u103 103) u117 117),Z4539⟩,⟨⟨Z816,(R Z6875 u118 118),Z816,Z816⟩,⟨(R u44 (R u36 Z1823 36) 44),Z7501,(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,(R u57 (R u27 Z3014 27) 57),Z5174⟩⟩,⟨⟨⟨Z141,(R Z5998 u104 104),Z141,Z141⟩,⟨(R u22 Z1114 22),(R Z6981 u70 70),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z2398,(R (R Z7675 u110 110) u118 118),Z2398,Z2398⟩,Z3339⟩,⟨⟨(R u27 Z518 27),(R Z6461 u104 104),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1379 91),(R Z7182 u110 110),(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2642,Z3727⟩,⟨⟨Z700,(R Z6773 u110 110),Z700,Z700⟩,⟨(R u27 Z1570 27),(R Z7375 u104 104),(R u27 Z1570 27),(R u27 Z1570 27)⟩,Z2872,(R Z4767 u8 8)⟩,⟨⟨Z911,(R Z6897 u70 70),Z911,Z911⟩,⟨(R u37 Z1960 37),(R Z7541 u104 104),(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u57 Z3112 57),Z5387⟩⟩,⟨⟨⟨Z300,(R Z6056 u70 70),Z300,Z300⟩,⟨Z1184,(R (R (R Z7010 u70 70) u104 104) u110 110),Z1184,Z1184⟩,⟨Z2438,(R Z7724 u118 118),Z2438,Z2438⟩,Z3420⟩,⟨⟨(R u44 Z583 44),(R (R Z6620 u104 104) u118 118),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u27 Z1397 27),(R Z7235 u118 118),(R u27 Z1397 27),(R u27 Z1397 27)⟩,Z2682,Z3816⟩,⟨⟨Z747,(R Z6803 u118 118),Z747,Z747⟩,⟨Z1623,(R Z7421 u85 85),Z1623,Z1623⟩,(R u57 Z2916 57),Z4930⟩,⟨⟨(R u91 Z973 91),(R Z6923 u70 70),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u44 Z2129 44),(R Z7574 u85 85),(R u44 Z2129 44),(R u44 Z2129 44)⟩,(R (R Z3208 u110 110) u118 118),Z5606⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5799,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1032,(R Z6947 u70 70),Z1032,Z1032⟩,⟨(R u44 Z2230 44),(R (R Z7610 u85 85) u104 104),(R u44 Z2230 44),(R u44 Z2230 44)⟩,Z3264⟩,⟨⟨(R u1 Z411 1),Z6136,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1252,(R Z7079 u118 118),Z1252,Z1252⟩,⟨(R (R Z2485 u104 104) u110 110),(R (R Z7806 u104 104) u110 110),(R (R Z2485 u104 104) u110 110),(R (R Z2485 u104 104) u110 110)⟩,Z3539⟩,⟨⟨Z650,(R Z6730 u70 70),Z650,Z650⟩,⟨Z1483,(R Z7294 u85 85),Z1483,Z1483⟩,Z2808,Z3877⟩,⟨⟨Z777,(R Z6836 u118 118),Z777,Z777⟩,⟨Z1658,Z7482,Z1658,Z1658⟩,(R u57 Z2953 57),Z5070⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5956 u70 70),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u22 Z1102 22),(R (R Z6967 u70 70) u85 85),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨(R u37 Z2284 37),(R Z7654 u110 110),(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3283⟩,⟨⟨Z489,(R Z6390 u118 118),Z489,Z489⟩,⟨Z1345,(R Z7125 u118 118),Z1345,Z1345⟩,⟨(R u98 Z2587 98),(R (R Z7841 u110 110) u118 118),(R u98 Z2587 98),(R u98 Z2587 98)⟩,Z3620⟩,⟨⟨Z680,(R Z6756 u104 104),Z680,Z680⟩,⟨(R u22 Z1520 22),(R Z7337 u110 110),(R u22 Z1520 22),(R u22 Z1520 22)⟩,(R (R Z2858 u103 103) u117 117),Z4711⟩,⟨⟨Z822,(R Z6881 u118 118),Z822,Z822⟩,⟨(R u44 (R u36 Z1827 36) 44),Z7507,(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,(R u121 (R u91 Z3041 91) 121),Z5188⟩⟩,⟨⟨⟨Z181,(R Z6018 u118 118),Z181,Z181⟩,⟨Z1152,(R Z6987 u70 70),Z1152,Z1152⟩,⟨Z2406,Z7680,Z2406,Z2406⟩,Z3375⟩,⟨⟨(R u91 Z546 91),(R Z6472 u110 110),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1383 91),(R Z7207 u104 104),(R u91 Z1383 91),(R u91 Z1383 91)⟩,(R u36 Z2655 36),Z3746⟩,⟨⟨(R (R Z722 u70 70) u110 110),(R Z6780 u85 85),(R (R Z722 u70 70) u110 110),(R (R Z722 u70 70) u110 110)⟩,⟨(R u91 Z1586 91),(R Z7392 u118 118),(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2878,(R Z4834 u8 8)⟩,⟨⟨(R Z930 u86 86),(R Z6905 u70 70),(R Z930 u86 86),(R Z930 u86 86)⟩,⟨(R u37 Z1970 37),(R Z7545 u104 104),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R (R Z3155 u109 109) u117 117),Z5400⟩⟩,⟨⟨⟨(R Z347 u69 69),(R Z6066 u70 70),(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R Z1196 u85 85),(R (R Z7014 u70 70) u104 104),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2443,(R (R Z7770 u104 104) u110 110),Z2443,Z2443⟩,Z3443⟩,⟨⟨Z593,(R Z6701 u118 118),Z593,Z593⟩,⟨(R u27 Z1404 27),(R Z7257 u104 104),(R u27 Z1404 27),(R u27 Z1404 27)⟩,Z2691,Z3823⟩,⟨⟨Z753,(R Z6809 u85 85),Z753,Z753⟩,⟨Z1629,Z7430,Z1629,Z1629⟩,(R u121 Z2932 121),Z4975⟩,⟨⟨Z985,(R (R Z6929 u70 70) u118 118),Z985,Z985⟩,⟨(R (R Z2166 u108 108) u110 110),(R Z7579 u85 85),(R (R Z2166 u108 108) u110 110),(R (R Z2166 u108 108) u110 110)⟩,Z3219,Z5656⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20817 ok20817)
