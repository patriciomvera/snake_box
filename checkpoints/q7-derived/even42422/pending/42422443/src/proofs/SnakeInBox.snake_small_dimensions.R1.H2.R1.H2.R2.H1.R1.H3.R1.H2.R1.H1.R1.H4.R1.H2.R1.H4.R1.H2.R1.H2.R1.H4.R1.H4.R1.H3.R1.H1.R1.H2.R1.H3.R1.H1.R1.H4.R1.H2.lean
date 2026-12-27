import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1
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
private def s21842 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 806232303356608520) (lf 57349) (lf 57349)) (node (lf 828759099802173604) (lf 8707709956493916209164) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 16443416725) (lf 8781650074967428808752) (lf 16443416725) (lf 16443416725)) (lf 3244321)) (node (node (lf 94568470126730) (lf 990890335050367008) (lf 94568470126730) (lf 94568470126730)) (node (lf 26941189349391) (lf 5903651739295679725588) (lf 26941189349391) (lf 26941189349391)) (lf 1053968771944571042) (lf 10604339230)) (node (node (lf 32437673631771) (lf 8117197971152999383048) (lf 32437673631771) (lf 32437673631771)) (node (lf 9076653869361316282518) (lf 8117360110635189665818) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 2056437) (lf 105563317338136)) (node (node (lf 999903581619609754) (lf 8781641045777941495816) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 4362592315) (lf 8117333094534983532580) (lf 4362592315) (lf 4362592315)) (lf 9445872513900345131228) (lf 864774696171208728))) (node (node (node (lf 1335443) (lf 1112477078286237708) (lf 1335443) (lf 1335443)) (node (lf 8633913991695749628042) (lf 9445804899425009385484) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12691900403601361141784) (lf 9445795918614033694780) (lf 12691900403601361141784) (lf 12691900403601361141784)) (lf 3424567)) (node (node (lf 29139004497941) (lf 93466475036714) (lf 29139004497941) (lf 29139004497941)) (node (lf 1450033) (lf 8781370836397368541204) (lf 1450033) (lf 1450033)) (lf 8121016393) (lf 711654512359882780)) (node (node (lf 33537051025429) (lf 1071931485486956552) (lf 33537051025429) (lf 33537051025429)) (node (lf 16711622809) (lf 8707854079378573721626) (lf 16711622809) (lf 16711622809)) (lf 8389566517) (lf 94569274638376)) (node (node (lf 106113677893785) (lf 5903624713299868942348) (lf 106113677893785) (lf 106113677893785)) (node (lf 35738356162593) (lf 990882084149723172) (lf 35738356162593) (lf 35738356162593)) (lf 70927023841401) (lf 774711499716657192))) (node (node (node (lf 11074183301) (lf 1071955127001006092) (lf 11074183301) (lf 11074183301)) (node (lf 59927477755949) (lf 1071944679626637326) (lf 59927477755949) (lf 59927477755949)) (node (lf 16980353237) (lf 9445804952201567518828) (lf 16980353237) (lf 16980353237)) (lf 3211615)) (node (node (lf 6641530511650192507012) (lf 1153018270221000752) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 483379) (lf 846758099712180244) (lf 483379) (lf 483379)) (lf 16846250155) (lf 1116979578335592478)) (node (node (lf 86322065875085) (lf 6493974564656153624584) (lf 86322065875085) (lf 86322065875085)) (node (lf 1548349) (lf 765699903489130528) (lf 1548349) (lf 1548349)) (lf 2023639) (lf 11677532206)) (node (node (lf 88253503491431971867082756) (lf 6051252709085342334988) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 9445602263833815416992) (lf 9445525692740786323498) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 17249018049) (lf 9150611973642008690728))) (node (node (node (lf 9740205152083657170950) (lf 1112518860265586708) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 103915728511141) (lf 999902477677985806) (lf 103915728511141) (lf 103915728511141)) (lf 1827037) (lf 3424633)) (node (node (lf 7895918115861830975622) (lf 140746079010867) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9002839869819446395028) (lf 6051252716781923729434) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 16040943847) (lf 1116994971498381370)) (node (node (lf 8117414157133615939732) (lf 8117360100739585015816) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 103916399665325) (lf 9445579730438756728864) (lf 103916399665325) (lf 103916399665325)) (lf 16846250171) (lf 139654620758136)) (node (node (lf 3154452519) (lf 6494019602851450667020) (lf 3154452519) (lf 3154452519)) (node (lf 893021) (lf 9445804915917683802154) (lf 893021) (lf 893021)) (lf 3162383) (lf 1035923578652524590)))) (node (node (node (node (lf 286727) (lf 806241099449761800) (lf 286727) (lf 286727)) (node (lf 828759099802157192) (lf 999876089399148556) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 14430134423) (lf 990895278289256508) (lf 14430134423) (lf 14430134423)) (lf 3309861)) (node (node (lf 148437156880390) (lf 1112519960582537248) (lf 148437156880390) (lf 148437156880390)) (node (lf 34637770743823) (lf 8117261028144852451348) (lf 34637770743823) (lf 34637770743823)) (lf 15369789605) (lf 12080734260)) (node (node (lf 102815008792731) (lf 9445363544462503018504) (lf 102815008792731) (lf 102815008792731)) (node (lf 8120705081) (lf 9445525683944693301274) (lf 8120705081) (lf 8120705081)) (lf 2056439) (lf 138548666662936)) (node (node (lf 18144022470681) (lf 9445795890026731372552) (lf 18144022470681) (lf 18144022470681)) (node (lf 8523341883) (lf 792723700276658212) (lf 8523341883) (lf 8523341883)) (lf 9335178535360133824700) (lf 9371972893730832941080))) (node (node (node (lf 1409359877) (lf 792710503654096908) (lf 1409359877) (lf 1409359877)) (node (lf 26941055131661) (lf 990873288056143886) (lf 26941055131661) (lf 26941055131661)) (node (lf 14832853147) (lf 1071977664975962200) (lf 14832853147) (lf 14832853147)) (lf 3326269)) (node (node (lf 83418980840616371454885892) (lf 1112492473865175088) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1369121227842879528) (lf 8707601874500905631764) (lf 1369121227842879528) (lf 1369121227842879528)) (lf 8120999977) (lf 864776899690758172)) (node (node (lf 51131384569883) (lf 666607517547266056) (lf 51131384569883) (lf 51131384569883)) (node (lf 105016045559979) (lf 8781650062872800903194) (lf 105016045559979) (lf 105016045559979)) (lf 16712114357) (lf 11274879016)) (node (node (lf 864779649745649816) (lf 8191020978444014092300) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 70922862469153) (lf 1153011673150980132) (lf 70922862469153) (lf 70922862469153)) (lf 1729453183866994752) (lf 783718698971414568))) (node (node (node (lf 1006706695) (lf 98418102239246) (lf 1006706695) (lf 1006706695)) (node (lf 59926403915789) (lf 990882084149297166) (lf 59926403915789) (lf 59926403915789)) (lf 1135028616763703452) (lf 3309929)) (node (node (lf 1237015) (lf 1062952878165819452) (lf 1237015) (lf 1237015)) (node (lf 1466515) (lf 8781496937186935144468) (lf 1466515) (lf 1466515)) (lf 15906726117) (lf 783718703467708456)) (node (node (lf 121506572230797) (lf 8781370829800298774536) (lf 121506572230797) (lf 121506572230797)) (node (lf 68723570860085) (lf 6936768493214165762080) (lf 68723570860085) (lf 68723570860085)) (lf 1153058410315284664) (lf 105565599039546)) (node (node (lf 88255274414894044227608580) (lf 720652912099065868) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 15302557828) (lf 8781496949281563050026) (lf 15302557828) (lf 15302557828)) (lf 3318163) (lf 8486285994806401679404))) (node (node (node (lf 92368171745412) (lf 990890334647713818) (lf 92368171745412) (lf 92368171745412)) (node (lf 130304812916909) (lf 122052099637262) (lf 130304812916909) (lf 130304812916909)) (lf 1826977) (lf 3391869)) (node (node (lf 48929945329673) (lf 1153057309057876060) (lf 48929945329673) (lf 48929945329673)) (node (lf 1564857) (lf 720660608680460314) (lf 1564857) (lf 1564857)) (lf 131407411994799) (lf 1144019867797536832)) (node (node (lf 18144022454287) (lf 9445525674049088651272) (lf 18144022454287) (lf 18144022454287)) (node (lf 106115557138589) (lf 1071944679627096096) (lf 106115557138589) (lf 106115557138589)) (lf 70926889492541) (lf 7084252369413516525592)) (node (node (lf 15503532199) (lf 8707628891700623392780) (lf 15503532199) (lf 15503532199)) (node (lf 14698586323) (lf 8707709976285125509168) (lf 14698586323) (lf 14698586323)) (lf 3293455) (lf 9150620984139798331438)))) (node (node (node (node (lf 1138821) (lf 135798813556744) (lf 1138821) (lf 1138821)) (node (lf 1342104577880981547) (lf 8191345237617185357836) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 66526426882121) (lf 1153024867290513468) (lf 66526426882121) (lf 66526426882121)) (lf 3309867)) (node (node (lf 10134659219) (lf 98417297260580) (lf 10134659219) (lf 10134659219)) (node (lf 131403384971431) (lf 6051252713483388846100) (lf 131403384971431) (lf 131403384971431)) (lf 1099008066820260004) (lf 14228217940)) (node (node (lf 8043618171440365453450) (lf 738665108095483912) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12416622761) (lf 8707709964190497603610) (lf 12416622761) (lf 12416622761)) (lf 2056403) (lf 136349911810076)) (node (node (lf 10625612834976808796184) (lf 738667307118739468) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 17114341567) (lf 8781442902787499622436) (lf 17114341567) (lf 17114341567)) (lf 115457138711701987074490430) (lf 9150341751067296202780))) (node (node (node (lf 2483200005) (lf 846775145632071692) (lf 2483200005) (lf 2483200005)) (node (lf 59926403964965) (lf 84668301131790) (lf 59926403964965) (lf 59926403964965)) (node (lf 14698569883) (lf 1071986461069115480) (lf 14698569883) (lf 14698569883)) (lf 3440961)) (node (node (lf 117108525670547) (lf 990888683031461936) (lf 117108525670547) (lf 117108525670547)) (node (lf 11879702701) (lf 8781415872393642328084) (lf 11879702701) (lf 11879702701)) (lf 16040960235) (lf 1144000076588236828)) (node (node (lf 33537319477261) (lf 5903651732698609958920) (lf 33537319477261) (lf 33537319477261)) (node (lf 138001394393243) (lf 6493992592248802672672) (lf 138001394393243) (lf 138001394393243)) (lf 16443547861) (lf 138549740404776)) (node (node (lf 15235063971) (lf 6051225687487578062860) (lf 15235063971) (lf 15235063971)) (node (lf 96718788228421268019740704) (lf 8707863092075386617892) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 2105599) (lf 9297942731852075089960))) (node (node (node (lf 1237127) (lf 7986675726) (lf 1237127) (lf 1237127)) (node (lf 97318390292621) (lf 96762929217550) (lf 97318390292621) (lf 97318390292621)) (lf 192420910907422) (lf 3342701)) (node (node (lf 10671562903) (lf 1153057306910392380) (lf 10671562903) (lf 10671562903)) (node (lf 103916265447589) (lf 1062930883168370708) (lf 103916265447589) (lf 103916265447589)) (lf 15906676909) (lf 864785695783780396)) (node (node (lf 121506840682637) (lf 8707601867903835865096) (lf 121506840682637) (lf 121506840682637)) (node (lf 68723839311917) (lf 8707655924293503942688) (lf 68723839311917) (lf 68723839311917)) (lf 8523849851) (lf 138551351017536)) (node (node (lf 125905692598437) (lf 8781370831999322030092) (lf 125905692598437) (lf 125905692598437)) (node (lf 1884294) (lf 1062942977796276266) (lf 1884294) (lf 1884294)) (lf 3260681) (lf 7084360466799689891884))) (node (node (node (lf 1155211) (lf 806234503990509600) (lf 1155211) (lf 1155211)) (node (lf 130303739076749) (lf 999920069864292366) (lf 130303739076749) (lf 130303739076749)) (lf 17248788641) (lf 3383707)) (node (node (lf 101715631349909) (lf 630578715562180616) (lf 101715631349909) (lf 101715631349909)) (node (lf 1466535) (lf 9445453626350655242266) (lf 1466535) (lf 1466535)) (lf 2105583) (lf 1144052853146370172)) (node (node (lf 17044242358287) (lf 8707709954294892953608) (lf 17044242358287) (lf 17044242358287)) (node (lf 103915996946589) (lf 9445723845626832846880) (lf 103915996946589) (lf 103915996946589)) (lf 114852675792889672658288700) (lf 711652308840333336)) (node (node (lf 1384489) (lf 8117360102938608271372) (lf 1384489) (lf 1384489)) (node (lf 981902380739747986) (lf 1062946276331159600) (lf 981902380739747986) (lf 981902380739747986)) (lf 3227925) (lf 1035953265466703944)))) (node (node (node (node (lf 1204359) (lf 98415686041612) (lf 1204359) (lf 1204359)) (node (lf 6862972516324592599178) (lf 8707863078881247084556) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 66526426767385) (lf 9445723861019995635772) (lf 66526426767385) (lf 66526426767385)) (lf 3309873)) (node (node (lf 14161240211) (lf 1153019921904435236) (lf 14161240211) (lf 14161240211)) (node (lf 1071953480082866342) (lf 720657310145576980) (lf 1071953480082866342) (lf 1071953480082866342)) (lf 1108016365720846502) (lf 16912572540)) (node (node (lf 18143888236557) (lf 74772696383496) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953526425) (lf 1062934181703254042) (lf 12953526425) (lf 12953526425)) (lf 1728691) (lf 95668115193886)) (node (node (lf 1297071879269613592) (lf 1062926485121253388) (lf 1297071879269613592) (lf 1297071879269613592)) (node (lf 12819226783) (lf 8191201135623248773156) (lf 12819226783) (lf 12819226783)) (lf 9445881521099733975230) (lf 6346436652957855711262))) (node (node (node (lf 1122437) (lf 1112510063635562508) (lf 1122437) (lf 1122437)) (node (lf 33538393350181) (lf 792721498568917006) (lf 33538393350181) (lf 33538393350181)) (node (lf 68725718556701) (lf 8781713149551467921500) (lf 68725718556701) (lf 68725718556701)) (lf 3277145)) (node (node (lf 117108525703317) (lf 1112518862144634928) (lf 117108525703317) (lf 117108525703317)) (node (lf 11879686313) (lf 8191147083631627206676) (lf 11879686313) (lf 11879686313)) (lf 16040943843) (lf 837756401438113822)) (node (node (lf 51129237020685) (lf 8707556831907562078216) (lf 51129237020685) (lf 51129237020685)) (node (lf 9224227824150620029098) (lf 8707601881097975398432) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 1040503) (lf 11543314476)) (node (node (lf 1351717) (lf 8117261023746805940236) (lf 1351717) (lf 1351717)) (node (lf 7121298999747529801888) (lf 6936768498711723900970) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 2105597) (lf 1035920280117641256))) (node (node (node (lf 9740061028098481635332) (lf 135805524606990) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 130303739125925) (lf 1071953475719790606) (lf 130303739125925) (lf 130303739125925)) (lf 17114587351) (lf 3285391)) (node (node (lf 14429642899) (lf 129754385449048) (lf 14429642899) (lf 14429642899)) (node (lf 134702859460757) (lf 8781641052375011262484) (lf 134702859460757) (lf 134702859460757)) (lf 1957999) (lf 1144008872681259052)) (node (node (lf 121508719730837) (lf 8117333079141820743688) (lf 121508719730837) (lf 121508719730837)) (node (lf 106115557187765) (lf 8117414157129253093408) (lf 106115557187765) (lf 106115557187765)) (lf 16980599019) (lf 17046683720)) (node (node (lf 8412490009117514285188) (lf 738667310608580620) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1925339) (lf 9445723851124390985770) (lf 1925339) (lf 1925339)) (lf 3195149) (lf 9298023798844391161900))) (node (node (node (lf 1206988891270258692) (lf 1112485875721568288) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 8707655931444491223180) (lf 1071978764487606286) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 15772459235) (lf 3178881)) (node (node (lf 828750302635278484) (lf 6051162634893771505672) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 2023615) (lf 765696604954247194) (lf 2023615) (lf 2023615)) (lf 1941681) (lf 94568200896536)) (node (node (lf 122606218076311) (lf 999873890375893000) (lf 122606218076311) (lf 122606218076311)) (node (lf 9298023808194401697964) (lf 9445795903220870905888) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 139104664527069) (lf 9150359763266782461976)) (node (node (lf 3288670217) (lf 9445525676248111906828) (lf 3288670217) (lf 3288670217)) (node (lf 14295916693) (lf 8707854091473201627184) (lf 14295916693) (lf 14295916693)) (lf 3277083) (lf 9150621013826612281444))))) (node (node (node (node (node (lf 155653) (lf 1112477078017802248) (lf 155653) (lf 155653)) (node (lf 792726454291169416) (lf 8781496932788888633356) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1098999269653364884) (lf 9445732861622180626480) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3277089)) (node (node (lf 774704907278172292) (lf 1062947929088426016) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 61026184060971) (lf 6272586620770541846548) (lf 61026184060971) (lf 61026184060971)) (lf 1876069) (lf 11275427880)) (node (node (lf 10404224882845128286226) (lf 8190984947447971807240) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 4362543157) (lf 8191147086930162090010) (lf 4362543157) (lf 4362543157)) (lf 2007267) (lf 10201137176)) (node (node (lf 999903581619609750) (lf 9445723832432693313544) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 4362592303) (lf 8707628904894762926116) (lf 4362592303) (lf 4362592303)) (lf 9445872513900345131196) (lf 9150449835259330035736))) (node (node (node (lf 729663413244969092) (lf 806234502648332300) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 1417261) (lf 693635708220506126) (lf 1417261) (lf 1417261)) (node (lf 14967087323) (lf 9445804925813288452156) (lf 14967087323) (lf 14967087323)) (lf 3391803)) (node (node (lf 83417800140907063963435012) (lf 1062947929759514666) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 35737416622121) (lf 6493992585651732906004) (lf 35737416622121) (lf 35737416622121)) (lf 8121016361) (lf 774704907143184412)) (node (node (lf 51129237069845) (lf 1152996279987585032) (lf 51129237069845) (lf 51129237069845)) (node (lf 33539064422427) (lf 8781641055673546145818) (lf 33539064422427) (lf 33539064422427)) (lf 16980582645) (lf 95668786282536)) (node (node (lf 10805813401) (lf 6493920523659648335884) (lf 10805813401) (lf 10805813401)) (node (lf 35738221944865) (lf 999889283538681892) (lf 35738221944865) (lf 35738221944865)) (lf 70927023841345) (lf 6641611585233067819048))) (node (node (node (lf 1220741) (lf 1112519959240359948) (lf 1220741) (lf 1220741)) (node (lf 59926672416781) (lf 792723697592205326) (lf 59926672416781) (lf 59926672416781)) (lf 14832803997) (lf 3277151)) (node (node (lf 7822122132367603810436) (lf 1153057306105086000) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1482931) (lf 8117414150532183326740) (lf 1482931) (lf 1482931)) (lf 9224444023324234498218) (lf 1134993976845107230)) (node (node (lf 103914386186389) (lf 720650713075810312) (lf 103914386186389) (lf 103914386186389)) (node (lf 35738222026805) (lf 8117333092335960277024) (lf 35738222026805) (lf 35738222026805)) (lf 8658034777) (lf 102266661453876)) (node (node (lf 88255274414894044227608610) (lf 6272613637970259607564) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1867988) (lf 846770194340085802) (lf 1867988) (lf 1867988)) (lf 2105537) (lf 9150620980841263448104))) (node (node (node (lf 9740205152083657170948) (lf 806241100657721370) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 97318390243469) (lf 1062952873400696846) (lf 97318390243469) (lf 97318390243469)) (lf 17248805085) (lf 3449251)) (node (node (lf 1253401) (lf 1062970470351863900) (lf 1253401) (lf 1253401)) (node (lf 9002857884217955877012) (lf 6272613645666841002010) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 16040911023) (lf 1135009370007896122)) (node (node (lf 8117414157133615939724) (lf 8191147077034557440008) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 103916399665309) (lf 990879885126467616) (lf 103916399665309) (lf 103916399665309)) (lf 16846119099) (lf 139654889193596)) (node (node (lf 11342766243) (lf 6936741460621285212172) (lf 11342766243) (lf 11342766243)) (node (lf 761869) (lf 846773492874969136) (lf 761869) (lf 761869)) (lf 3211535) (lf 1116988373153153070)))) (node (node (node (node (lf 286739) (lf 1112485874110955528) (lf 286739) (lf 286739)) (node (lf 1400875) (lf 1062926485121859596) (lf 1400875) (lf 1400875)) (node (lf 1108007568553951382) (lf 999902477678215228) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3162411)) (node (node (lf 148437157003279) (lf 806237802793877540) (lf 148437157003279) (lf 148437157003279)) (node (lf 61026049810447) (lf 8191048004439824875540) (lf 61026049810447) (lf 61026049810447)) (lf 16443613413) (lf 12483387450)) (node (node (lf 6862900449933387776138) (lf 666607512983814152) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 3825541145) (lf 846761398247063578) (lf 3825541145) (lf 3825541145)) (lf 2023635) (lf 139648178307096)) (node (node (lf 35736342749213) (lf 9445804897225986129928) (lf 35736342749213) (lf 35736342749213)) (node (lf 12953575611) (lf 8117360116132747804708) (lf 12953575611) (lf 12953575611)) (lf 9445872510601273245884) (lf 9372062965723380514840))) (node (node (node (lf 2483101701) (lf 806241099718197260) (lf 2483101701) (lf 2483101701)) (node (lf 59926672416811) (lf 1062930883167813646) (lf 59926672416811) (lf 59926672416811)) (node (lf 14967070931) (lf 1153042459476590680) (lf 14967070931) (lf 14967070931)) (lf 3350935)) (node (node (lf 83418980840616371656237060) (lf 135801497911344) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1369129474381430828) (lf 8781388850795878055956) (lf 1369129474381430828) (lf 1369129474381430828)) (lf 6778593321) (lf 85771235688476)) (node (node (lf 18143888187405) (lf 8117233999950018412552) (lf 18143888187405) (lf 18143888187405)) (node (lf 105016045559963) (lf 8781713113267584204826) (lf 105016045559963) (lf 105016045559963)) (lf 16980549861) (lf 125355600674856)) (node (node (lf 2885984291) (lf 8707529812508821061644) (lf 2885984291) (lf 2885984291)) (node (lf 96716463925156082222497824) (lf 8707854084876131860516) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 1729453183866961984) (lf 8412499016312405999656))) (node (node (node (lf 10134560903) (lf 103366105989134) (lf 10134560903) (lf 10134560903)) (node (lf 59927477723149) (lf 93464394285070) (lf 59927477723149) (lf 59927477723149)) (lf 1826911) (lf 3178861)) (node (node (lf 2080579607) (lf 1112518862949941308) (lf 2080579607) (lf 2080579607)) (node (lf 1482805) (lf 9445579723841686962196) (lf 1482805) (lf 1482805)) (lf 15906726061) (lf 92368305455144)) (node (node (lf 121508719730843) (lf 6272631650169745866760) (lf 121508719730843) (lf 121508719730843)) (node (lf 68723570860077) (lf 792721501253402656) (lf 68723570860077) (lf 68723570860077)) (lf 1153058410315284664) (lf 138550948364346)) (node (node (lf 125905424130211) (lf 8117288045344570212364) (lf 125905424130211) (lf 125905424130211)) (node (lf 15503908999) (lf 9445579735936314867754) (lf 15503908999) (lf 15503908999)) (lf 3178761) (lf 9150368781461153497132))) (node (node (node (lf 756688309476966532) (lf 1112510064575086618) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 130304007577741) (lf 129749620555790) (lf 130304007577741) (lf 130304007577741)) (lf 17248805025) (lf 3416479)) (node (node (lf 48930482233353) (lf 1071986465699643500) (lf 48930482233353) (lf 48930482233353)) (node (lf 1515687) (lf 8117288053041151606810) (lf 1515687) (lf 1515687)) (lf 17248936173) (lf 136348770959432)) (node (node (lf 52229017165851) (lf 846751502642413576) (lf 52229017165851) (lf 52229017165851)) (node (lf 139101174472885) (lf 1153009474127724576) (lf 139101174472885) (lf 139101174472885)) (lf 70926889361469) (lf 702645109585575960)) (node (node (lf 15503515811) (lf 8781415867995595816972) (lf 15503515811) (lf 15503515811)) (node (lf 14295916691) (lf 9445579739234849751088) (lf 14295916691) (lf 14295916691)) (lf 3326223) (lf 9371981913024715604014)))) (node (node (node (node (lf 1204357) (lf 1062947927477813256) (lf 1204357) (lf 1204357)) (node (lf 1342104577746755618) (lf 8707854071681992327180) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 66526426865737) (lf 8191345264005464424508) (lf 66526426865737) (lf 66526426865737)) (lf 3178801)) (node (node (lf 10403094675) (lf 135800692604964) (lf 10403094675) (lf 10403094675)) (node (lf 131404458746027) (lf 6272613642368306118676) (lf 131404458746027) (lf 131404458746027)) (lf 1892455) (lf 14362435670)) (node (node (lf 8043618172539877081226) (lf 765686706262360072) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12416622745) (lf 8781496940485470027802) (lf 12416622745) (lf 12416622745)) (lf 2056371) (lf 138548935098396)) (node (node (lf 1297054836638056472) (lf 792710503452491788) (lf 1297054836638056472) (lf 1297054836638056472)) (node (lf 12819325103) (lf 9445525689442251440164) (lf 12819325103) (lf 12819325103)) (lf 140204578824415) (lf 1026906483658915868))) (node (node (node (lf 9463472261) (lf 98415686647820) (lf 9463472261) (lf 9463472261)) (node (lf 33538124898317) (lf 990876586591076366) (lf 33538124898317) (lf 33538124898317)) (node (lf 16846119067) (lf 1153051255569743960) (lf 16846119067) (lf 16846119067)) (lf 3522881)) (node (node (lf 117110136283283) (lf 1112510066051481648) (lf 117110136283283) (lf 117110136283283)) (node (lf 106114751783081) (lf 6936768486617095995412) (lf 106114751783081) (lf 106114751783081)) (lf 15906726115) (lf 774706006654812190)) (node (node (lf 51129505521677) (lf 693629115311538184) (lf 51129505521677) (lf 51129505521677)) (node (lf 105015911211163) (lf 6936714450018637217824) (lf 105015911211163) (lf 105015911211163)) (lf 16443547829) (lf 139649252048936)) (node (node (lf 11476983971) (lf 6493947545257412608012) (lf 11476983971) (lf 11476983971)) (node (lf 96718788228420168508112928) (lf 8781650068370359042084) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (lf 17249067201) (lf 9297969753449839362088))) (node (node (node (lf 1368199) (lf 120958292295694) (lf 1368199) (lf 1368199)) (node (lf 130304007577771) (lf 990888681219162126) (lf 130304007577771) (lf 130304007577771)) (lf 192422991355934) (lf 3162479)) (node (node (lf 10268893319) (lf 120958292295768) (lf 10268893319) (lf 10268893319)) (node (lf 103916265447573) (lf 1071938082557329428) (lf 103916265447573) (lf 103916265447573)) (lf 16980484269) (lf 94567328710700)) (node (node (lf 121508719763613) (lf 8781388844198808289288) (lf 121508719763613) (lf 121508719763613)) (node (lf 68723839311901) (lf 8781442900588476366880) (lf 68723839311901) (lf 68723839311901)) (lf 8389615675) (lf 139650862661696)) (node (node (lf 125906229469349) (lf 9445453618654073847820) (lf 125906229469349) (lf 125906229469349)) (node (lf 15436791942) (lf 1071950177185234986) (lf 15436791942) (lf 15436791942)) (lf 3293449) (lf 9297969755648862617644))) (node (node (node (lf 1269899) (lf 1112479278651703328) (lf 1269899) (lf 1269899)) (node (lf 130304812884109) (lf 1062970465587003406) (lf 130304812884109) (lf 130304812884109)) (lf 2105505) (lf 3408255)) (node (node (lf 101715094446217) (lf 5460866824533992112136) (lf 101715094446217) (lf 101715094446217)) (node (lf 1466519) (lf 6493992588950267789338) (lf 1466519) (lf 1466519)) (lf 1958065) (lf 85772107743256)) (node (node (lf 34636696870927) (lf 8781496930589865377800) (lf 34636696870927) (lf 34636696870927)) (node (lf 139100905971885) (lf 8707863089876363362336) (lf 139100905971885) (lf 139100905971885)) (lf 114852675792886373586534460) (lf 9297870665461944008728)) (node (node (lf 26940786647049) (lf 8191147079233580695564) (lf 26940786647049) (lf 26940786647049)) (node (lf 1744981) (lf 1071953475720118320) (lf 1744981) (lf 1744981)) (lf 3277077) (lf 1117018059967332424)))) (node (node (node (node (lf 1335431) (lf 135799081385996) (lf 1335431) (lf 1335431)) (node (lf 8633859947400709554314) (lf 8781650055176219508748) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12691760790363645214744) (lf 8707863105269526151228) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3391797)) (node (node (lf 7748434236364146507923) (lf 806241101731463210) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1071961176731410602) (lf 8117288049742616723476) (lf 1071961176731410602) (lf 1071961176731410602)) (lf 8121016421) (lf 17046790270)) (node (node (lf 33537319477275) (lf 990866690986328072) (lf 33537319477275) (lf 33537319477275)) (node (lf 16711688377) (lf 1071941381092212762) (lf 16711688377) (lf 16711688377)) (lf 9224480056518695862450) (lf 105563719991326)) (node (node (lf 10805829789) (lf 1071933684510212108) (lf 10805829789) (lf 10805829789)) (node (lf 17114325167) (lf 8707709969688055742500) (lf 17114325167) (lf 17114325167)) (lf 9445881518900173848766) (lf 756691603649003550))) (node (node (node (lf 10000375941) (lf 999897532962947084) (lf 10000375941) (lf 10000375941)) (node (lf 26941055082509) (lf 87966836064270) (lf 26941055082509) (lf 26941055082509)) (node (lf 1567320846287667228) (lf 9445795936206219739228) (lf 1567320846287667228) (lf 1567320846287667228)) (lf 3342681)) (node (node (lf 117108257235077) (lf 1071955129416925232) (lf 117108257235077) (lf 117108257235077)) (node (lf 12953460909) (lf 8707655917696434176020) (lf 12953460909) (lf 12953460909)) (lf 16846282987) (lf 864777999202385950)) (node (node (lf 51131384569877) (lf 8781343808202534502408) (lf 51131384569877) (lf 51131384569877)) (node (lf 9224227824150620029082) (lf 8781388857392947822624) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 2040055) (lf 138550008840236)) (node (node (lf 29140078370853) (lf 8191048000041778364428) (lf 29140078370853) (lf 29140078370853)) (node (lf 9445602264933595545776) (lf 792726998811541546) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 17249050817) (lf 1116985074618269736))) (node (node (node (lf 9740205143286557491204) (lf 130853897093134) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 103915460059277) (lf 1153018270220419086) (lf 103915460059277) (lf 103915460059277)) (lf 14967038111) (lf 3309935)) (node (node (lf 10671546503) (lf 135805524607064) (lf 10671546503) (lf 10671546503)) (node (lf 6936804533563976614036) (lf 8707863083279293595668) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 201218077802542) (lf 95666840338478)) (node (node (lf 121508719730829) (lf 8707628889501600137224) (lf 121508719730829) (lf 121508719730829)) (node (lf 106115557187757) (lf 8191201133424225517600) (lf 106115557187757) (lf 106115557187757)) (lf 16980599003) (lf 138552693194836)) (node (node (lf 8412526037914533249156) (lf 8117306059743079727116) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1794187) (lf 8707863095373921501226) (lf 1794187) (lf 1794187)) (lf 3244301) (lf 954857684640268332))) (node (node (node (lf 774704907278172292) (lf 87966836219936) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 8707709976289488486540) (lf 1071986461069115406) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 15369789603) (lf 3309953)) (node (node (lf 828750302635278472) (lf 6272523563778688778248) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1368215) (lf 8781415875692177211418) (lf 1368215) (lf 1368215)) (lf 2105521) (lf 95667712540696)) (node (node (lf 122608365592731) (lf 1062924286098604040) (lf 122608365592731) (lf 122608365592731)) (node (lf 9298023808194401697948) (lf 9445804910420125663264) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 139104664527037) (lf 9297933715856727310360)) (node (node (lf 92919941079177) (lf 846753701665669132) (lf 92919941079177) (lf 92919941079177)) (node (lf 16443482325) (lf 8781641067768174051376) (lf 16443482325) (lf 16443482325)) (lf 3293467) (lf 806221308240166920))))) (node (node (node (node (node (lf 286725) (lf 806234502379896840) (lf 286725) (lf 286725)) (node (lf 828755251310133384) (lf 9445579719443640451084) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1761367) (lf 8781713125362212110384) (lf 1761367) (lf 1761367)) (lf 3195173)) (node (node (lf 1215997190170861574) (lf 1112518861070893088) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 61026184060943) (lf 6493947549655459119124) (lf 61026184060943) (lf 61026184060943)) (lf 7315693605) (lf 11543863340)) (node (node (lf 1270031589472165906) (lf 8707493781512778776584) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 3825639449) (lf 8707655920994969059354) (lf 3825639449) (lf 3825639449)) (lf 2007251) (lf 116558433779736)) (node (node (lf 999903581552459926) (lf 8707863076682223829000) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4362592287) (lf 8781415881189735350308) (lf 4362592287) (lf 4362592287)) (lf 9445872513900345000124) (lf 1116976278525247512))) (node (node (node (lf 1089541) (lf 806237801183264780) (lf 1089541) (lf 1089541)) (node (lf 26941055131685) (lf 720657306387382286) (lf 26941055131685) (lf 26941055131685)) (node (lf 14832853203) (lf 999920069864292440) (lf 14832853203) (lf 14832853203)) (lf 3522875)) (node (node (lf 83418980732527781374738436) (lf 1071955129014272042) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 35737416605737) (lf 738671708655091732) (lf 35737416605737) (lf 35737416605737)) (lf 6912811049) (lf 783712106397941788)) (node (node (lf 33537051025421) (lf 6051198663690790535176) (lf 33537051025421) (lf 33537051025421)) (node (lf 94905178124558541550665770) (lf 9445723842328297963546) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 16712114405) (lf 98967321215016)) (node (node (lf 12953329821) (lf 666609716570521612) (lf 12953329821) (lf 12953329821)) (node (lf 70922862567473) (lf 1062939679261392932) (lf 70922862567473) (lf 70922862567473)) (lf 70927023808577) (lf 6862972514117985091624))) (node (node (node (lf 1351813) (lf 1153019920293822476) (lf 1351813) (lf 1351813)) (node (lf 33538124849165) (lf 846766893925957646) (lf 33538124849165) (lf 33538124849165)) (lf 16980353181) (lf 3318163)) (node (node (lf 7822230218758660702340) (lf 999902483382517820) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1532083) (lf 8191201126827155750932) (lf 1532083) (lf 1532083)) (lf 1941613) (lf 1144001176099864606)) (node (node (lf 121506572230805) (lf 8117288043145546956808) (lf 121506572230805) (lf 121506572230805)) (node (lf 35738222026797) (lf 8707628902695739670560) (lf 35738222026797) (lf 35738222026797)) (lf 113643749955258445950812216) (lf 105565196386356)) (node (node (lf 88255274378863047984037892) (lf 6493974566855176880140) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1736836) (lf 8191201138921783656490) (lf 1736836) (lf 1736836)) (lf 3219847) (lf 7084333445201925619756))) (node (node (node (lf 756688309476966532) (lf 84668301336602) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 130304007577765) (lf 1153024867290284046) (lf 130304007577765) (lf 130304007577765)) (lf 14967087265) (lf 3187075)) (node (node (lf 18143619751945) (lf 1071977669606621276) (lf 18143619751945) (lf 18143619751945)) (node (lf 93696104730989123072213014) (lf 6493974574551758274586) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 17114718383) (lf 1116998270033264704)) (node (node (lf 8117414157133615890572) (lf 8707655911099364409352) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 139100906021045) (lf 999887084515426336) (lf 139100906021045) (lf 139100906021045)) (lf 70926889558109) (lf 6420169582758764707864)) (node (node (lf 11745435815) (lf 765688908372852748) (lf 11745435815) (lf 11745435815)) (node (lf 892941) (lf 8117414165925346115632) (lf 892941) (lf 892941)) (lf 3244303) (lf 8486529190285791756334)))) (node (node (node (node (lf 1161947396767268868) (lf 846775145363636232) (lf 1161947396767268868) (lf 1161947396767268868)) (node (lf 32438747504683) (lf 1071933684510818316) (lf 32438747504683) (lf 32438747504683)) (node (lf 66526426882133) (lf 1062952873400926268) (lf 66526426882133) (lf 66526426882133)) (lf 3195179)) (node (node (lf 1215997190170861574) (lf 806241101328810020) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 105015240155307) (lf 8707556838504631844884) (lf 105015240155307) (lf 105015240155307)) (lf 15906676901) (lf 12886040640)) (node (node (lf 8043492070650799079562) (lf 693629111150690312) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 8120639513) (lf 8117414153830718210074) (lf 8120639513) (lf 8120639513)) (lf 2023603) (lf 86871887822876)) (node (node (lf 35736342749209) (lf 693631310173945868) (lf 35736342749209) (lf 35736342749209)) (node (lf 12953575599) (lf 8191147092427720228900) (lf 12953575599) (lf 12953575599)) (lf 70927023726687) (lf 756690504137375772))) (node (node (node (lf 1409392645) (lf 792710508217499660) (lf 1409392645) (lf 1409392645)) (node (lf 33538124898341) (lf 720660604922314766) (lf 33538124898341) (lf 33538124898341)) (node (lf 16846151899) (lf 1062971565098647640) (lf 16846151899) (lf 16846151899)) (lf 3375425)) (node (node (lf 86321931657363) (lf 990888681219186736) (lf 86321931657363) (lf 86321931657363)) (node (lf 1369129474381430824) (lf 6494019607249497178132) (lf 1369129474381430824) (lf 1369129474381430824)) (lf 8120770601) (lf 1116978478823964700)) (node (node (lf 33537319477269) (lf 8707529810309797806088) (lf 33537319477269) (lf 33537319477269)) (node (lf 103916399583387) (lf 9445795899922336022554) (lf 103916399583387) (lf 103916399583387)) (lf 16980549845) (lf 126455112319016)) (node (node (lf 11208532131) (lf 8781316788803793485836) (lf 11208532131) (lf 11208532131)) (node (lf 96718788228421268288241712) (lf 8781641061171104284708) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 17249067261) (lf 8486285992607378423848))) (node (node (node (lf 11208302727) (lf 135802302988302) (lf 11208302727) (lf 11208302727)) (node (lf 97318390292645) (lf 990885382684229646) (lf 97318390292645) (lf 97318390292645)) (lf 69825364418591) (lf 3195245)) (node (node (lf 5838675991) (lf 1071960077420576828) (lf 5838675991) (lf 5838675991)) (node (lf 33538661720085) (lf 990873288056700948) (lf 33538661720085) (lf 33538661720085)) (lf 130307900350637) (lf 783720902490964012)) (node (node (lf 88521223348365) (lf 738665111585325064) (lf 88521223348365) (lf 88521223348365)) (node (lf 68723570860061) (lf 8117360113933724549152) (lf 68723570860061) (lf 68723570860061)) (lf 136905708437688) (lf 12885491776)) (node (node (lf 125905692565667) (lf 8191075021639542636556) (lf 125905692565667) (lf 125905692565667)) (node (lf 1884374) (lf 990885382684606506) (lf 1884374) (lf 1884374)) (lf 3211529) (lf 9371729710346070769708))) (node (node (node (lf 92369178402950) (lf 1071955127940530202) (lf 92369178402950) (lf 92369178402950)) (node (lf 103915460010125) (lf 130849266401294) (lf 103915460010125) (lf 103915460010125)) (lf 2105565) (lf 3539325)) (node (node (lf 88520954929301) (lf 1112519965682810988) (lf 88520954929301) (lf 88520954929301)) (node (lf 1515671) (lf 8707583863400931000346) (lf 1515671) (lf 1515671)) (lf 1958125) (lf 1135043454868357240)) (node (node (lf 34636831121423) (lf 8117414143935113560072) (lf 34636831121423) (lf 34636831121423)) (node (lf 106115557073053) (lf 8707854082677108604960) (lf 106115557073053) (lf 106115557073053)) (lf 68726792364093) (lf 6346391613663047041048)) (node (node (lf 15503581351) (lf 6936768482219049484300) (lf 15503581351) (lf 15503581351)) (node (lf 14698602707) (lf 990888681219489840) (lf 14698602707) (lf 14698602707)) (lf 3178773) (lf 9298276001523035996206)))) (node (node (node (node (lf 1335429) (lf 1071955126732570632) (lf 1335429) (lf 1335429)) (node (lf 129204361732267) (lf 8781641047976964751372) (lf 129204361732267) (lf 129204361732267)) (node (lf 48933972287513) (lf 8707854098070271393852) (lf 48933972287513) (lf 48933972287513)) (lf 3211569)) (node (node (lf 14161191059) (lf 1062947929356861476) (lf 14161191059) (lf 14161191059)) (node (lf 855780697969082534) (lf 6493974571253223391252) (lf 855780697969082534) (lf 855780697969082534)) (lf 16040911075) (lf 15301959780)) (node (node (lf 1286173) (lf 792708304429236232) (lf 1286173) (lf 1286173)) (node (lf 16711622837) (lf 990876586591584282) (lf 16711622837) (lf 16711622837)) (lf 1859795) (lf 139648446742556)) (node (node (lf 1297071879269629980) (lf 76971719639052) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 12819325087) (lf 846766895805202468) (lf 12819325087) (lf 12819325087)) (lf 9445881521099734106334) (lf 1116978477548503068))) (node (node (node (lf 10000343173) (lf 135799081992204) (lf 10000343173) (lf 10000343173)) (node (lf 59927477723179) (lf 1062934181702746126) (lf 59927477723179) (lf 59927477723179)) (node (lf 9224371956933029675162) (lf 1153052355081388120) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3547567)) (node (node (lf 86321931657349) (lf 1112511165563125808) (lf 86321931657349) (lf 86321931657349)) (node (lf 11879702697) (lf 792714904183635988) (lf 11879702697) (lf 11879702697)) (lf 16846266603) (lf 783713205909569566)) (node (node (lf 51131384602653) (lf 8117261021547782684680) (lf 51131384602653) (lf 51131384602653)) (node (lf 138001260044443) (lf 738678305724858400) (lf 138001260044443) (lf 138001260044443)) (lf 16443416757) (lf 95669054717996)) (node (node (lf 15235113123) (lf 6936669403027247153164) (lf 15235113123) (lf 15235113123)) (node (lf 106115557105825) (lf 9445795905419894161444) (lf 106115557105825) (lf 106115557105825)) (lf 17249050873) (lf 9298023796645367906344))) (node (node (node (lf 1122313) (lf 135804450734094) (lf 1122313) (lf 1122313)) (node (lf 103915460059301) (lf 999895880608120846) (lf 103915460059301) (lf 103915460059301)) (lf 14967070935) (lf 3211631)) (node (node (lf 14429659287) (lf 135804450734168) (lf 14429659287) (lf 14429659287)) (node (lf 103915996881045) (lf 1153002877057957908) (lf 103915996881045) (lf 103915996881045)) (lf 139104127590573) (lf 1116987274916986924)) (node (node (lf 103914386137229) (lf 6494019600652427411464) (lf 103914386137229) (lf 103914386137229)) (node (lf 95509714830349899919622172) (lf 9445525687243228184608) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 8523833403) (lf 16643981384)) (node (node (lf 125905424130181) (lf 6272631652368769122316) (lf 125905424130181) (lf 125905424130181)) (node (lf 15436791942) (lf 8707854088174666743850) (lf 15436791942) (lf 15436791942)) (lf 3326217) (lf 7084387488397454164012))) (node (node (node (lf 1400971) (lf 806237802525442080) (lf 1400971) (lf 1400971)) (node (lf 6936768500368374268044) (lf 1071977664975962126) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 140752388325536) (lf 3441023)) (node (node (lf 101715631349897) (lf 5682227753418909384712) (lf 101715631349897) (lf 101715631349897)) (node (lf 1564839) (lf 738675007189975066) (lf 1564839) (lf 1564839)) (lf 2105581) (lf 86871619387416)) (node (node (lf 52228882915343) (lf 9445579717244617195528) (lf 52228882915343) (lf 52228882915343)) (node (lf 139100905971869) (lf 8781650066171335786528) (lf 139100905971869) (lf 139100905971869)) (lf 139105067049149) (lf 756688305114120216)) (node (node (lf 3288670245) (lf 8707655913298387664908) (lf 3288670245) (lf 3288670245)) (node (lf 51133264076821) (lf 1153018270220746800) (lf 51133264076821) (lf 51133264076821)) (lf 3162395) (lf 1117019159478976584)))) (node (node (node (node (lf 1204363) (lf 806229005090111500) (lf 1204363) (lf 1204363)) (node (lf 8633913991695816810634) (lf 8781713105571002810380) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 103972048106303450790821912) (lf 9445732868219250393148) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 3424565)) (node (node (lf 1220629) (lf 846775147645337642) (lf 1220629) (lf 1220629)) (node (lf 1071961176731410598) (lf 8191075026037589147668) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 6913040457) (lf 711652313336627224)) (node (node (lf 51129505521691) (lf 999873890375286792) (lf 51129505521691) (lf 51129505521691)) (node (lf 12416524441) (lf 1153006175592841242) (lf 12416524441) (lf 12416524441)) (lf 8389599349) (lf 10603790366)) (node (node (lf 10805829785) (lf 1152998479010840588) (lf 10805829785) (lf 10805829785)) (node (lf 17114325151) (lf 8781496945983028166692) (lf 17114325151) (lf 17114325151)) (lf 9408965512754617893054) (lf 6420241643651337650206))) (node (node (node (lf 11074117765) (lf 1062947927746248716) (lf 11074117765) (lf 11074117765)) (node (lf 59926672416805) (lf 990879885126008846) (lf 59926672416805) (lf 59926672416805)) (node (lf 14832853205) (lf 9445804943405474496604) (lf 14832853205) (lf 14832853205)) (lf 3195229)) (node (node (lf 117110136316053) (lf 1153018270220443696) (lf 117110136316053) (lf 117110136316053)) (node (lf 12953460905) (lf 8781442893991406600212) (lf 12953460905) (lf 12953460905)) (lf 16040943787) (lf 86870747316254)) (node (node (lf 51131384569869) (lf 6051252706886319079432) (lf 51131384569869) (lf 51131384569869)) (node (lf 9224218816401005428890) (lf 6494019613846566944800) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 2089207) (lf 98967723868206)) (node (node (lf 55528357437477) (lf 8707556834106585333772) (lf 55528357437477) (lf 55528357437477)) (node (lf 9445602264933595480224) (lf 8117360119431282688042) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 2105593) (lf 1144006672785145896))) (node (node (node (lf 9740205152082650513412) (lf 1112485874916261908) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 130304812884139) (lf 103359999082510) (lf 130304812884139) (lf 130304812884139)) (lf 17114587295) (lf 3252619)) (node (node (lf 14429708439) (lf 130853897093208) (lf 14429708439) (lf 14429708439)) (node (lf 9002857885867424759972) (lf 8781650059574266019860) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 201219084509230) (lf 1116988374428614702)) (node (node (lf 6936696433977169445004) (lf 6936768480020026228744) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 106115557187741) (lf 8707709967489032486944) (lf 106115557187741) (lf 106115557187741)) (lf 16980598971) (lf 138553766936676)) (node (node (lf 8412526040113556504708) (lf 8707601870102859120652) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1925259) (lf 8781650071668893925418) (lf 1925259) (lf 1925259)) (lf 3260685) (lf 1116987273641525292))) (node (node (node (lf 85771370446980) (lf 98417028825120) (lf 85771370446980) (lf 85771370446980)) (node (lf 8707709974640019669132) (lf 1153051255569743886) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 15772475619) (lf 10201686040)) (node (node (lf 828750302635262088) (lf 6493884492663606050824) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 2023591) (lf 6936768489915630878746) (lf 2023591) (lf 2023591)) (lf 140753462198448) (lf 98966247473176)) (node (node (lf 855771900802187414) (lf 1071931485487562760) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 9298023808194401632412) (lf 6494019616045590200356) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 139104664395965) (lf 9371720692151699734552)) (node (node (lf 97318121808009) (lf 8117414146134136815628) (lf 97318121808009) (lf 97318121808009)) (node (lf 14832803989) (lf 9445723854422925869104) (lf 14832803989) (lf 14832803989)) (lf 3178785) (lf 98415417606152))))) (node (node (node (node (node (lf 155655) (lf 806237800914829320) (lf 155655) (lf 155655)) (node (lf 828759099802173576) (lf 990868890010189836) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 14967038163) (lf 9445795912016963928112) (lf 14967038163) (lf 14967038163)) (lf 3227941)) (node (node (lf 148436083138566) (lf 1071955128343183392) (lf 148436083138566) (lf 148436083138566)) (node (lf 25841409253391) (lf 693635712381304852) (lf 25841409253391) (lf 25841409253391)) (lf 15906676963) (lf 11678081070)) (node (node (lf 1270046982769180699) (lf 8781280757807751200776) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 4362543129) (lf 8781442897289941483546) (lf 4362543129) (lf 4362543129)) (lf 2007219) (lf 136349643374616)) (node (node (lf 1318945) (lf 8781713103371979554824) (lf 1318945) (lf 1318945)) (node (lf 8523358271) (lf 6936768495413189017636) (lf 8523358271) (lf 8523358271)) (lf 9445872513899808129212) (lf 1143997876692123672))) (node (node (node (lf 872488965) (lf 1112482575844458508) (lf 872488965) (lf 872488965)) (node (lf 33538393350187) (lf 81369766199310) (lf 33538393350187) (lf 33538393350187)) (node (lf 16846135515) (lf 1062970465587003480) (lf 16846135515) (lf 16846135515)) (lf 3178813)) (node (node (lf 83418980840616371656237074) (lf 846775148047990832) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 11215908654132681343016) (lf 8117306064141126238228) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 8121000009) (lf 837755301926486044)) (node (node (lf 51129237069837) (lf 6493920521460625080328) (lf 51129237069837) (lf 51129237069837)) (node (lf 94905178124558541550665754) (lf 8707863086577828479002) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 16712114389) (lf 105564391079976)) (node (node (lf 12953329817) (lf 8117234002149041668108) (lf 12953329817) (lf 12953329817)) (node (lf 70922862567457) (lf 1071946878650351652) (lf 70922862567457) (lf 70922862567457)) (lf 70926889590849) (lf 7084333443002902364200))) (node (node (node (lf 1105927) (lf 98417699536910) (lf 1105927) (lf 1105927)) (node (lf 59927477723173) (lf 90165859352590) (lf 59927477723173) (lf 59927477723173)) (lf 139103053717661) (lf 3342687)) (node (node (lf 7822230220957683957892) (lf 1112511166368432188) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1466531) (lf 8707709960891962720276) (lf 1466531) (lf 1466531)) (lf 1639378441399468076) (lf 774711504212951080)) (node (node (lf 103914386186381) (lf 8707583853505326350344) (lf 103914386186381) (lf 103914386186381)) (node (lf 68723839311931) (lf 8781415878990712094752) (lf 68723839311931) (lf 68723839311931)) (lf 140754200477940) (lf 138550545711156)) (node (node (lf 88255274414894044026257412) (lf 6936696424625011425292) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1867908) (lf 8707709972986590625834) (lf 1867908) (lf 1867908)) (lf 3227907) (lf 783720897994670124))) (node (node (node (lf 83572078723204) (lf 84670382014490) (lf 83572078723204) (lf 83572078723204)) (node (lf 103915728511117) (lf 120952453791758) (lf 103915728511117) (lf 103915728511117)) (lf 2105567) (lf 3219847)) (node (node (lf 48930482233365) (lf 1112519964609069148) (lf 48930482233365) (lf 48930482233365)) (node (lf 1515699) (lf 6936696432321592819738) (lf 1515699) (lf 1515699)) (lf 140203773485287) (lf 1135012668542779456)) (node (node (lf 1302559) (lf 8781442887394336833544) (lf 1302559) (lf 1302559)) (node (lf 106115557138605) (lf 1062937480238137376) (lf 106115557138605) (lf 106115557138605)) (lf 70926889492573) (lf 6641530511643681980440)) (node (node (lf 11342766215) (lf 8117333081340843999244) (lf 11342766215) (lf 11342766215)) (node (lf 14430150867) (lf 8191201142220318539824) (lf 14430150867) (lf 14430150867)) (lf 3260687) (lf 9150611976940543574062)))) (node (node (node (node (lf 1106053) (lf 98415418212360) (lf 1106053) (lf 1106053)) (node (lf 1342097980676988962) (lf 1152998479011446796) (lf 1342097980676988962) (lf 1342097980676988962)) (node (lf 48934106603545) (lf 1071960072789884988) (lf 48934106603545) (lf 48934106603545)) (lf 3244331)) (node (node (lf 1812111379) (lf 846775147242684452) (lf 1812111379) (lf 1812111379)) (node (lf 131403519221931) (lf 8781343814799604269076) (lf 131403519221931) (lf 131403519221931)) (lf 16443547813) (lf 1138760)) (node (node (lf 8043618172539944263818) (lf 720650709317566472) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12953526453) (lf 8191201130125690634266) (lf 12953526453) (lf 12953526453)) (lf 2056419) (lf 105563585773596)) (node (node (lf 35736342732825) (lf 720652908340822028) (lf 35736342732825) (lf 35736342732825)) (node (lf 12953575583) (lf 8707655926492527198244) (lf 12953575583) (lf 12953575583)) (lf 115457138711704186634747966) (lf 8412471988117571960860))) (node (node (node (lf 2483134469) (lf 1112485874379390988) (lf 2483134469) (lf 2483134469)) (node (lf 24741897609229) (lf 792718200033984526) (lf 24741897609229) (lf 24741897609229)) (node (lf 14967070875) (lf 1071978764487606360) (lf 14967070875) (lf 14967070875)) (lf 3408193)) (node (node (lf 117108257235091) (lf 990890336124108848) (lf 117108257235091) (lf 117108257235091)) (node (lf 1369129474381414440) (lf 765693306419363860) (lf 1369129474381414440) (lf 1369129474381414440)) (lf 1621361843262521384) (lf 1134992877333479452)) (node (node (lf 51129505521685) (lf 8781316786604770230280) (lf 51129505521685) (lf 51129505521685)) (node (lf 138001394393259) (lf 6272631663363885400096) (lf 138001394393259) (lf 138001394393259)) (lf 16980549813) (lf 136350717116456)) (node (node (lf 11476967587) (lf 5903651734897633214476) (lf 11476967587) (lf 11476967587)) (node (lf 96718788228421268288241696) (lf 9445723847825856102436) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 17249067261) (lf 9150368779262130241576))) (node (node (node (lf 1122439) (lf 5905997838) (lf 1122439) (lf 1122439)) (node (lf 103915728511147) (lf 846773490995822606) (lf 103915728511147) (lf 103915728511147)) (lf 192422991355990) (lf 3244397)) (node (node (lf 10268893331) (lf 1153024870713393212) (lf 10268893331) (lf 10268893331)) (node (lf 93091568025198314593337364) (lf 999880487445659668) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 16980484325) (lf 837764098019508268)) (node (node (lf 103914654638221) (lf 8117306057544056471560) (lf 103914654638221) (lf 103914654638221)) (node (lf 68723839311925) (lf 8191147090228696973344) (lf 68723839311925) (lf 68723839311925)) (lf 140754200477880) (lf 136352327729216)) (node (node (lf 99517413531813) (lf 8707583855704349605900) (lf 99517413531813) (lf 99517413531813)) (node (lf 1753222) (lf 999892582073565226) (lf 1753222) (lf 1753222)) (lf 3227913) (lf 6862999537914772619308))) (node (node (node (lf 92369178402948) (lf 1112519960179884058) (lf 92369178402948) (lf 92369178402948)) (node (lf 130304812884133) (lf 140746079010830) (lf 130304812884133) (lf 130304812884133)) (lf 1810593) (lf 3359103)) (node (node (lf 88520954912905) (lf 1153051258992459884) (lf 88520954912905) (lf 88520954912905)) (node (lf 1564851) (lf 8781370839695903424538) (lf 1564851) (lf 1564851)) (lf 16040960177) (lf 1144050654123114616)) (node (node (lf 52229017165839) (lf 8191201120230085984264) (lf 52229017165839) (lf 52229017165839)) (node (lf 139101174472861) (lf 8781641058972081029152) (lf 139101174472861) (lf 139101174472861)) (lf 114852675792889672658419772) (lf 7084261376612771282968)) (node (node (lf 15503515783) (lf 792710506137124876) (lf 15503515783) (lf 15503515783)) (node (lf 14430134419) (lf 999895880608448560) (lf 14430134419) (lf 14430134419)) (lf 3195157) (lf 9298023806540972556346)))) (node (node (node (node (lf 1138823) (lf 1153019920025387016) (lf 1138823) (lf 1138823)) (node (lf 129205167038635) (lf 9445723834631716569100) (lf 129205167038635) (lf 129205167038635)) (node (lf 66526426865689) (lf 8781641074365243818044) (lf 66526426865689) (lf 66526426865689)) (lf 3244337)) (node (node (lf 10403111059) (lf 1071955128611618852) (lf 10403111059) (lf 10403111059)) (node (lf 8781505959783715651750) (lf 6936696429023057936404) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 16040911015) (lf 16644137080)) (node (node (lf 18143888236565) (lf 846751500762988552) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953526441) (lf 999883785980543002) (lf 12953526441) (lf 12953526441)) (lf 1859763) (lf 92369580261406)) (node (node (lf 1297071879269629976) (lf 990868890009583628) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 17114325179) (lf 8117414159328276348964) (lf 17114325179) (lf 17114325179)) (lf 9445881521099734106302) (lf 9150611967044938924060))) (node (node (node (lf 11074084997) (lf 990890333708189708) (lf 11074084997) (lf 11074084997)) (node (lf 59926403964941) (lf 738678302235164686) (lf 59926403964941) (lf 59926403964941)) (node (lf 1810525) (lf 8781650099156684619868) (lf 1810525) (lf 1810525)) (lf 3227993)) (node (node (lf 99516339658901) (lf 1062947930162167856) (lf 99516339658901) (lf 99516339658901)) (node (lf 12953460911) (lf 8117360107336654782484) (lf 12953460911) (lf 12953460911)) (lf 15906726059) (lf 810734803673841694)) (node (node (lf 33537050976269) (lf 8191047997842755108872) (lf 33537050976269) (lf 33537050976269)) (node (lf 7010609527555859234970) (lf 8117306070738196004896) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 991351) (lf 105564659515436)) (node (node (lf 8338730055520019054755) (lf 693631314334793740) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 141300197728417) (lf 9445804912619148918820) (lf 141300197728417) (lf 141300197728417)) (lf 17249050873) (lf 1026913080728682536))) (node (node (node (lf 40134926082057) (lf 129754385448974) (lf 40134926082057) (lf 40134926082057)) (node (lf 95119232770189) (lf 1062946276330831886) (lf 95119232770189) (lf 95119232770189)) (lf 17114587355) (lf 3260783)) (node (node (lf 10671546515) (lf 122052099637299) (lf 10671546515) (lf 10671546515)) (node (lf 134702859460773) (lf 8707854076080038838292) (lf 134702859460773) (lf 134702859460773)) (lf 1135037413930598572) (lf 1135001673426501676)) (node (node (lf 121506572181645) (lf 765686709349597192) (lf 121506572181645) (lf 121506572181645)) (node (lf 95509714830349899516968988) (lf 846764696781946912) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 17114833147) (lf 16912449608)) (node (node (lf 6641602578041397330052) (lf 6493992581253686394892) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5973286921) (lf 8781641064469639168042) (lf 5973286921) (lf 5973286921)) (lf 3178765) (lf 9297996777246626889772))) (node (node (node (lf 1155085) (lf 1112482577186635808) (lf 1155085) (lf 1155085)) (node (lf 8707709976289488486564) (lf 1153042459476590606) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 15504023779) (lf 3539327)) (node (node (lf 720660063086346376) (lf 5903588682303826657288) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1564823) (lf 8781388854094412939290) (lf 1564823) (lf 1564823)) (lf 17248919729) (lf 92369177608216)) (node (node (lf 122608365609119) (lf 990866690986934280) (lf 122608365609119) (lf 122608365609119)) (node (lf 7084401006900703232156) (lf 8781713116566119088160) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 141304224653501) (lf 774702703623634968)) (node (node (lf 2751766537) (lf 8781442889593360089100) (lf 2751766537) (lf 2751766537)) (node (lf 14832804051) (lf 8191345257408394657840) (lf 14832804051) (lf 14832804051)) (lf 3195163) (lf 1144050653250650184)))) (node (node (node (node (lf 1335435) (lf 806232303625043980) (lf 1335435) (lf 1335435)) (node (lf 8633913990596238000266) (lf 9445795892225754628108) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 12691900403601495359512) (lf 8781713131959281877052) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 3359031)) (node (node (lf 29138736029715) (lf 93464394358826) (lf 29138736029715) (lf 29138736029715)) (node (lf 1071961176664260774) (lf 8707583860102396117012) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 6913040425) (lf 774702708119928856)) (node (node (lf 15944730714125) (lf 1062924286097997832) (lf 15944730714125) (lf 15944730714125)) (node (lf 16711622825) (lf 8191345245313766752282) (lf 16711622825) (lf 16711622825)) (lf 8121131093) (lf 116558836432926)) (node (node (lf 12953329823) (lf 5682263784414951669772) (lf 12953329823) (lf 12953329823)) (node (lf 1581121) (lf 9445579732637779984420) (lf 1581121) (lf 1581121)) (lf 2105473) (lf 6420241649148895789096))) (node (node (node (lf 1155205) (lf 1112518859728715788) (lf 1155205) (lf 1155205)) (node (lf 33538393350157) (lf 1062937480237678606) (lf 33538393350157) (lf 33538393350157)) (node (lf 14832853149) (lf 8781713150650979549278) (lf 14832853149) (lf 14832853149)) (lf 3162463)) (node (node (lf 117110136348821) (lf 1153019922709741616) (lf 117110136348821) (lf 117110136348821)) (node (lf 434227) (lf 9445525680646158417940) (lf 434227) (lf 434227)) (lf 15772442795) (lf 954849991749959710)) (node (node (lf 88521223397517) (lf 6272613635771236352008) (lf 88521223397517) (lf 88521223397517)) (node (lf 9224227823600260169882) (lf 6936741471616401489952) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 2023655) (lf 105564793733166)) (node (node (lf 55528894341157) (lf 8781343810401557757964) (lf 55528894341157) (lf 55528894341157)) (node (lf 9445602264933327044768) (lf 8707655929791062081578) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 17249018049) (lf 8486529186987256873000))) (node (node (node (lf 79791760605869319544422404) (lf 1062947928283119636) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 130303739125901) (lf 990895278289027086) (lf 130303739125901) (lf 130303739125901)) (lf 1144036915530088606) (lf 3408249)) (node (node (lf 14429642887) (lf 135805658841176) (lf 14429642887) (lf 14429642887)) (node (lf 9002857885867424759956) (lf 8781713109969049321492) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1648386740300070958) (lf 864793392365174842)) (node (node (lf 8117288054694580748428) (lf 792708307113869320) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 139101174472891) (lf 8781496943784004911136) (lf 139101174472891) (lf 139101174472891)) (lf 17114816699) (lf 138555109113976)) (node (node (lf 1368103) (lf 8781388846397831544844) (lf 1368103) (lf 1368103)) (node (lf 15705260170) (lf 9445795908718429044778) (lf 15705260170) (lf 15705260170)) (lf 3293453) (lf 1026916379263565870))) (node (node (node (lf 94567463469188) (lf 135800424169504) (lf 94567463469188) (lf 94567463469188)) (node (lf 1433647) (lf 1153052355081388046) (lf 1433647) (lf 1433647)) (lf 15504007331) (lf 10470121500)) (node (node (lf 1269787) (lf 630578720528236552) (lf 1269787) (lf 1269787)) (node (lf 2023575) (lf 792718202718519322) (lf 2023575) (lf 2023575)) (lf 2023669) (lf 102264782405656)) (node (node (lf 999887088878043286) (lf 8707854069482969071624) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 9298023808193998979228) (lf 765702102512386084) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 139104127525053) (lf 7084333434206809341976)) (node (node (lf 101716168319113) (lf 8191201122429109239820) (lf 101716168319113) (lf 101716168319113)) (node (lf 134705007206549) (lf 8707863098672456384560) (lf 134705007206549) (lf 134705007206549)) (lf 3211553) (lf 806225706286743560))))))
set_option maxRecDepth 524288 in
private def p21842 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a5c2918698870f1b1436185a50d8214ec291818c860719840c6859f018a061c039807108ce11b422d832706061b0c1c386a10b6e057c0b186c1013a02e405b83410d7e1adc1d6851f0c360afa0ddc5b10376061c656818d0d1906ee0c38cad0a7a0314340869908b606ec22c85230d2e1a4c208868e8a470c84291418b80ea2eec528828b17e50316062818b0d1906ee0398a5102d22bfa062c62d08b616440668187077a06ec1df82f9072219d445e84610d3619fc2d080c50d2e149c2a548bd917a116a33ac62d08b619d445ec461064d1b9634b85a10d3519d60dd8591030e0efc1c882f701f20be433a4689891a135a33ac0cd0cea1ac42d08c7b0d5919d6008867181720f120ddc591030e19bc1de862d08b60c5c187801f002201d423083270d061a1c344867f06da0d7434281d70d1606ec1068b7c8c5b18b4340466f80ea0e3465746618d76119c22d45918c5a119c22d8680864f01cc0388591136604cc58042c185820c9a316c18700e605fc23381870c4232b40c580cd081a1ba42d086e50a9f14ec2a7462180e6104e17682e902f910360398cc48317062c06685a3081a061c207ccad0d35103620786808317103c206818700e601c42cf846702fe0e1c2d886c503160c0c1d6834106a6058c350430380e6119c0bf830306120c1c35b86c10d3a14a4639418b8a7201cc0c3846702fe167c1cf80710c62198c33085bd0d8206340c586bd061214742a2815f082602e435f438787020e1c35c82cf0d89164608c811d13e1103e22d8467019a168c2d38167081e0632206c4610819103e34d86970a7a31d2206c40d08b611b4207445b80e6116c581816914a9116e039816b02de28ba207c0cd0b46169c36286c10a7a31d40c6440d830e01cc1d8c46102fd0c1629d8c7685cb05d4082428985ee0efa0b9c1a5077905c665e89f8819b296c4608075178222f4039807102e21a040b9868705120a1c14583b10cfe066c656817f0d36112c22d85910d2619bc33a86710cc618b4310840d02be103c33e80cd05ca0c34182869719461a22207c07301a202dc0be8689072a0e3c3458c430d1910360b8868100e60ec433f819b02fe116c34988c308861a445fa840d081e1a5c63a867c876301cc584807113f204640938b5503bf11bc5fe417382e21a040398b0900e227e403a8399052a0bec0be81850336119465f867e82e301cc5848a5b02ea300c0b48b5502e205cc4608075178201c44fc88bd08ca2ff4093867f0346069433e868d060e0ec4318862d0cc619c4310866f05ca077c143868705320a5426c839b0b221a6a662c38f077e0bb40be4cc387c627e2660c087000e041265fc12717f932f61f18bfc996b0f946034ca780ea329a0c6c681031a19f236cccb50db1062e33f818b0d0132ee0398071139a26bc0ba898e997301d40398365192132de34686970b4a1a6a65ac6d10b4a1b52655c9ad02322a3a159c1e505660a522a4c53b0a912a2e29d8522950314ac267858094470e3c1df42cf872e32aa15fc2bf059d062e0c5868c935301cc0388a81144626a408c8a8a944701cc0b7816b14452a7622281a5153932ce05086b6993f0b0c1b5830f0a5e0b7a54ec07300e2327a540c073144a2a740ba8a8099631a642d3868c995f0efc1758294995b01cc22e817e995701d403982c50abe0cfa654c6310cc61982171c2c305c5329e2728298994b01d403982c519490606161830f05bd05fe0bf82f7030132961c58336994714ec29483150a91186e317866b0c3516662af8598994304cc5404c9f86de058a170c53305c103160398071003a00441b480c502bd3276093811915350b7616182dc85c30b0c1704c9b80ae19f24aac075122a25541458966992f01d40388c9719331bbc5df824913c11bbe117823113e91bb637686ef0b461b925dcc24b17710c961608324992f01d40388557971e275c11b8b7c8537155c2cb429985320bd414d4c95896e324e03a81af043517ce32c85f28b1710a408642db85860b6a2c3c58b0a02161a648c2c50aba0cf2647c54101aa0f9c20545898a561624646c50f0921322e16283368c3f14b42c4438387060ec4172861f0c5931ce29d8c72878314fc0f5847f093103f62808511080503de07e82ed01ed0ef61e082e90779322618e80fb05f60812643c151007e01f2642c31d040d320e01e8c6a829b053463f4c81817231fe038803b00f9192607d8177060117262e4864880ff01c4138803d00fd31f601d815700f931ee18d854e98f300fc1e3431f8a760c7a2cac071007e01fa18fc31f0a9d082610482f70b35082629e840b0a221652101c20305d6082263bc5270a8d31d6190854e98e70c842a64c7183da11dc24c4c6f8a4a151a636c5d90cce1852635c07100fd1836332860a8b8b1714306820e98d3098c03f4c6787d2146a632c02b03ee0172308c5c90c211826322860898c7199c3064c618092022262fc2850111317604486078c0e183262dc42f07bd316600f801504a201fa62bc283041d148e291854a98ab0c741004c538c0a199c2e6461f8ce2187a628c1fd00d1313e0728192816b0e742ab80b4989b19942f04c4b8cca17d2624c5f70c0f199c2f145af8cba181a05ac53d08ba16bc2cc40ad815a02d401141d58396075401141a18632068407c4c4783d21262622c0d50815310e18183430759) (ReplayFast.packedGroup 6 0x26d408e89fc8dc31b8408c813316191b865ac812715cd1b7e0fc80608bb3199c2ec46db83a2080a366c045078d152e03a854a8d8703ac02d46bf8d7e04c408d813513711afe35f813d025226ba35fc9cb024a2baa19dc2c506751ade2b4856d14ed1ad62b4856d16e117d62fa80a50cca17b234ac3a305551a4e038869286ab0e941aa469384ae06bc10f467587ce146a326c5050b05166632686670b3119be32c85d08cdb034415f466381d60182330c0eb032517be2e685cf8cce17ba031c65d0b9e0186031800100c118f615786178b9e197430b463387f60fdc305463187ee18622f8c65d0be118b625f83de8c43130425f851a8c3b064430dc5f50cca17f230cc3df0c1712ec25c851a8bf30e8c0ca408380e200f412b80828bc3157419c45c381de019a2ddc257190516e60d7825703ad16de32c86028b33185415545738c161994309454d8cce18f22a5c4bd07bd0ece03980930b150df625e822086f70bc428b849886a7009c02e434d8cb217e219fc03900d50cde02783d0864f09540d781d886430b241638022863b191430c42ff80860ff41e242fd896e0f7a15fc06900ce0c7407c42b380720f1a13cc0d90815062629e83970b3105de049802281e301cc03a82c5066d03260c48011003a0454193834d05fa0324169837b01820b3c07883210c42061406682b30d010326064817704f20afc2de86c0857f05dc159834c84f305dc064834d03120afc13c82b30d750afe0bb80c9069a0acc361427982ee167c1938341018a0c241d986330c6a19b431886630c3a032417e809d069a147415f8279059e0acc35b86c505aa0d842a886b30ade131464b42b3818a01c41598a3906a605d42318b4e856711ac23882b3024e294c0ba8bf6856701c44c9817513e509e60bb859f01920bf41a68327068204540c480c500e201d41be837b05aa09e426285730ade10dc093855306a6264c35c817508d627ca0bbc0c9069a06240668177082204040c282cf0dbe1b8c2d386e0830b1bb40c286e70b421ba20bbc2fd064e0454008801d0a76152c16c8527018d032603a832705fa062408a8071018a0d3417f835302ee0cfc16a80c9072a0df413c82f505f20b6426882010a9a0acc34b41858b4a169c37840c9864e0bf40c4811500e203141a682ff06a605dc19f82d9019206121ffc3f90a35032603a832705fa062408a8071018a0d3417f835302ee0cfc16a80c906fa13d413c40c98312045419382fd00e203141a682ff06a605dc19f82d90192061606680ed8a92116a064c189022a0c9c17e8071018a0d3417f835302ee0cfc03a807306c2061407682fb052a032416a859f0b6e20b4414899313c20ffc27a8c968b6f031403a812714a622c45de88ad171608bc1ffc6d10d3e1b341838287850e0e0a19fc073002200741bd80c1072a03b40c2417780e203141a682ff06a60bf41938115031201cc03a817707fe141c28082d9067e0dea1ffc3ff0b6314ec2a64591810e148e02d840d8bc219942e543ff80e203141a682ff06a60ffc23580cc87ff062422d4353938a049c5a642ff88c20f6c08a844905fa0ffc0c4807302fe11c406682ff030a0be41ce835285ff03340c482ff0a96116a17ec34d022a062406283db00e210344e2882f1326268c09189f10892119423889f3019a05d417e845a8a3f0bb4174818485fb01cc293854b05da0ba418a818506420bf222dccb10d2d104635d86c30b4e1b02206c34d018a049c08f8ab708de2a521a9c54b196d0d36039807113660d341f18b00869b01cc062846f15c90c9e0628073064e2b94237834c864f03140388327138a04945a4432787b60454038840d08920c9c0c48011003a119423880cd06a6293c4548be7156605d41ff8cb10d021a5c0ce854b062a03021a9c18900e601c403a81251056264c4f089f3064605d420883530d860cdc371441180e601d435d86df066f0e5419b440d881a04a409389ec881b27c40928be4869b01cc038834c87171b3c08086b2864f047c09089ec85fb32cc34e420d864e1ad20ddc65d0b9d062e29d8c7a831306240dd869908d208340d2846f034e067c039818b14a62c045fb81750d01062e008801700ce03342b382fd071613b4343868f12aa0f5c0c5438b80e62c14093867e85fb033403a8299071a0a5427682fd17e231ec2a18696841b1a640dd80cd031201cc038801100ea00744d9899313c20694234846f034e067c4f989f102ea15ac2b386a113da27d409189a301820d641b386b90d66083427682990d690d3657e89b3027a2c020ddc189076e06ec34c42b38d0612a434a41bb994a1a2c03981a5033e19fc340834d02022bf20c4c5c3018a01d459e807315ca033420683bd0cde06241df838b0d021a1c3458101041a19fc1b686848313062418d86e50d3106261678391195a1a040628075167a01cc5728071138a007c008868b064604045a4867f06da0da4342820d045e1a1c59882b303ad03160628699031206ec0c385bb081a1a02193c6b3041a1ae20c4c1bb018a061c008801d08b6104433f8189064e1a6433e846308820c641de83bf06d60bdc06380f8882306ec0628a9d0d310e1e333864c86071b6c36e84ad0d9106ee06286990606061c31081bb070e16e406643878b3e2a2c65b430383760c0c34680cd018a0f6c1c3845b08be1a6c2d28541031a)) (q (ReplayFast.packedGroup 6 0x35ec6bc4d81826e04ac5ae4d7f807e0f226bec1af03b935ee1d383a516a135e65ae83a917d11d9e16687669aef0bdc17480fa9aeb00e41e44d7382ea199a6b0c1370fb3091403c47d7888214b42c040bb82b601ea057c0bb015e008a3eaca9d008a0f223e9c0491ac201723e8c233047e2ee45df47cf8f9e1f643e983430fad1f3e3e787d506921f423e7c347069e1f3a5dcc2371771033e06980cf0045321e1f287fa8a470124291808885270b0c1648c8685230a4414983008cbb312c626865c9ae3176403c434d805a0d325c3c0d900450d36667811f069a177403c4551849609245c3438387062fa41228b8e870708fc11d8b9a8547154427285710ca619ca0f0c2a303c20e0a30bc617054d35be024805c802b0f6403d8015043d35b602883d09ad7338c6b4cc4905c93496414806a811b08ac14082ab0c2a184c6318c4d011a34fa654c2851a4932460198d2e8feb163422947f3807e0f12079c4b7043d030607982d301811fc60728117011e02942f68c4d1a451ee619681108ab707b424c45598ab2156c1ef47b7801e006c0ee45ad897a22c22aec555058113962a8858e853716b41cd84e50535127e297855d06763244174839311820b721d7c3af0f761ee424d87b6875f0ebc25484a30fe10ebe3fa849f0fe50e161c283098b4e0c2429b8ca9075d167600783d084a309442ca439d873a1672699c03d0a8919ae699866a9acf043408884490bc30e542f04cf1805233c21ffc40107fd35962178d63828219aa6b0cc7d0b95357e25a84b307f635761fb851a9ab706ac0e24d598552022c6abcc4d0c25355623b83d09aa70c741574d51850231343068c5f001234fa6a7c42f0305199611586649a2f345c1ef4d4d878a0f3c6a5c3f70815352619c856107bd351e21684c107bd34e62fb8c631a7204126a2c42d0856349a6a1c42d07bd347e0758d1e88a3114420283ce9a830a140454d3f8456083a69ec4bd19ed34ee140820e9a73002c1074d37829201f269ac5e30bee0412689c08f1a2534ce1ca811098bb0a2c62e8b709a63194c2b74d2f84d631aa301c603032534b61ef8d2b886610c46934d2984a231aa693c4870916146a692c1690116136c32d85e8999b17dc666466d8cda019a691c1690ccd3486681808a9a3f0124683452b8a56124268ec31305bd346e0a28d198126044268bc1110ac20ce21f8c095080e0fc268ac42307bd344e0b581049a23337c1ef4d0f82d2041430dc61b032531ee0b48c7b020934363058cf69a170a2c66c8d098c0e022a683c16f19f234160c98d038b6e179a680c0f719ff0f5c3814cfd81ee1bca67dc169010d33e60b7808699ef01cc62d4cf5891a19a2679c0eb00b7012402d4cf181ca016a677c2810111027e019807c801b06ac11281c1013e0032676c271007a01ea675c4b107bd33a62f985dc99cf00e40334ce5862e0802671c1750115338606085350185337e25a84b30a35337606080c30a6a0b72299c53305c5336e047811f05c933661178b7099af01cc21483de96e306ac5b84791894e1e4219ac433066a044266acbc1081a0162669c48d0d99094e25b825304353346218851a999f047c63b4ccd8c821142641c0391905332e12f859499930c4416f4cc784d61652662c0450abf12341e44397872e157c2ce4cbf88ee126265ec28b18c132ce1f3840a995f06bc10f4c9d87260cea64bc4d70a5a161264ac4230c69321e01d80c69907013c03340db8602035c06d802298fb31340434c7b869a179c0434c77811e041263ac1ab041d1b9e12886e698e30f14637c531092102a601881c9015231a624183f30791311e0278022988b120c0e24665850231743324c43807e01f25e0c04918bd2dc6145820e967b0ebc311862e8cef06b401146258c4a19da598c04307912c3624a8480953b1224247851a905b002c0e246ef807219ee02780688cd7024c086466980860ff41e446678092021a332c281042119760ba82e5000e021a046c0090119196603a804f1059192606886488c6b01d417e462d844a1bba29ec11f1939082629e82088a8b01c463445378a6e15122c7c5390b1d178616285e08c5701d431646258c6a1892314c62b0c5117ae31585ea8c0b199c30246538cd619a2311c66b0c451916322867a8c73196431c400d8cba003231bc65d0c6d18fe33286528b8f199431f400d8b8e003252ac07302fd28be09f807c84f30fbc13c429b8a7a0a6a2c5c0730b1514ee29d8c74938f14ec63749b58a7e31c2087c073021d042e039810a822301cc088411380e6044a10fc075043d086603a8218867b0b1419e459d8a7a16722cbc53d0b2d0ce61628338843b01d410e422180ea088210dc07504350436039810c810301c4040407b80e201ea2a3c53b0a8d166e29e859a81370b2404d42df85860b7a4aac53f188d126629f8498836f0b1c0db407d80e201f2286c5411889102e2a0840a86f714341bd48c184b2325245ec07118f9195e32b86438cb2190a458c24d192522b602283fb091e0f22371c4270dc520b601b81af0045196e322865a89bb163426e482980960134180437d80ea0df2378c02901d2016a2eac62b0ba901be0388c8680db01b4007806e8ddb14ac2c146e9808a0f12373c075097a0a3c10d46e581d60662371c4250a3519be30885fa8bef199c2fb46038cde180a370c6e1138e) (q (ReplayFast.packedGroup 6 0x2c6457f8af5161613dc16b82d1163a152433f869706ea0da465840e380e6219c432807515f228c406480b70cfe1a141b88b0b01c605cc3468181088a1a620c0c67d060e01cc03a83470d160b3c0788c8b07261a6c0c686810d0e168c0658281050d05ce07180c90cfe1a141b88181033a17742db8172833b01cc0088079005e0f9457a855f1631060629a80bf030105ce1cf867f06e201cc51881a515d206540b78b1708c60aec0b940e380e60572064c0b700e6004403a801d022a03240ce81a915f22c5409c813d150e2c2c67080e305a619f4342837306ce0d8434c81a70d1a1a2c2a483070702154c2cf8b3d058106a60648075024e2f3414f812518120b545d0822f05a6004405b801d022a338403981a9033a1a141b98367034e11cc2a441a9833a2ba40938b62833b04640998b14819306741fe80c8834f1a3434c86850d2e14741b0830907021a2a0bec359194903260ce8535016e01cc0be81a70352327c0c08367076a2d9406441a980e6069c08a81a908821194238851f0a92083408f845b1639083622d8ad4833b045405b83db00e6004400e80c3089214bc64f819d034f069c08c811f1531069e543812b15d1067608a83db0892007400880c300e606a42328471016a147c2a4819d023e32dc58e419d996e2b520bec07300ea2abc08f8af881c708bc1198af505aa2c2a05bc0e3016e01cc03881a702fa26dc0ce817f15d2118458a81330cfd06760ce81a682fb069c038817d041a06744e4420d9ba605f40d38127033a01cc0bf846116c505f60d3807301a2061c0be80e3016e0e640bf8461041a046433f420d80e201d44f28995140e04743528281051627bc2798a0c834f038c05b80bd07b601c403a820d070a069c4f2899502d21a8408d811d13f6281c16a844913b215fc1b98a0b04621aca0d3c385034e083407180b70626294408c8dd70d4229a4230846714ce29bc14d86af0ad6297416c82d50a92291c356822f0b4e1a4214dc0e3016e32e4353832314ba0b541b9829b148d0e160d3820d01c602dc05e83db00e201d44e48b41070a04940938b5716c60b542308449166a29a41b9822f0d650e1603a81a7168201c44e4820d01c602dc18986a114d211842338b6316d610e4357856b0aca2d5c16c82d50a922cd4356822f070a1a4635183670d5110e603a8b4100e2272407180b719721a9c1918b5705aa0dcc59a829b845e1a8a106c07300e226dc0d38ae901c602dc1068b0b026219fa106c07300e226dc0ae807500e62be403889b701c60b5457a822f034e2ba451880b7017a0f6c2308449162e0dcc0b786b2834f038c05b80bd00e601c403a846f034e26dc57c8b150cfe1a4409e843916161a6416a8af5045e31b20d3c0e300e237442378a071ba604a44fd82d9132a01d44f2831308e611a40d38a0f0a9228240ba86bb08221b0465c83730b4a083414d86c49ba7038c05b867e9ba311bc07180b700ea19fc6e88125024e30245e682d5045e2e826e8c67f0d0a1a040928127020230241b0868a99d30f8c5f642cb87c62f320aec3e31629038e03982cb150e038c0ae8dd108de2c5409c867e8597038c0ae8dd108de19fc14fc11f024e2b32071c15d1ba20c4c07c80d11ba6038c6eb8a99023e19fa071c2cb01c637440ae831301f20bdc17d80d11ba60a7c1f284f914d50a7e5288075052a0a7a528c0751682375c525429f853e289c528802d011e047c11480a319d201e214fcdd715322d2c08f829e9baf04640b486a09ba701cc5438ae9025619fa14fc2810d490576189807300e2057414f8a31034603e4574815f01a2118458b816f0d012d96114868482bb01cc038815c853f0c4c03a8b65034603e417b82fb053d2d961b883631ba20c4c16581a3022a038c039807100ea03e40af80d108c229a41068aaf179e292c016808f0cba17b40514a6996ca28ec0b58a6896cb05d40b48b649ba30c4c039807100ea26944f28995136e37446e980f913920bdc17d80d1022e05a4350836306e2083414fc29509e60a7a6e9c07100e626dc4d28dd3024637562378a069ba7068c33f4dd180e201cc4db807513ca269418982df13f614041918121067a1a9c0aec1a302b931b61b986848caf0aac636807889bf0bdc205444f89be195c2274dcf8bd6191a6e6c08b1aae0aaa2d4c3a50ad616a26e5c03705a207fc0eb4dc984721a526e3c15b1b59371608a807c9b8706ac62b47b988521ee22bec57d0a353706214814b1b8136f60748dbc9b830cb40874dbf828231fa6dec3d700c136ee5e082851b6d36e61408cef1b6f355c1544dad807a36b26dacd030ccd36ce14082a89b6300f41368c6a9b5f00f403e4dad84da01ea627c12f189d36ae0f2820698ef045c63b4da982aa01ea2e2c1ab0552171430a4da78026044229dc7550a761c0a6d2c53b0f0d368e00d83c107a117be02f85ef014536862a187549b3f086401081109b3b00cc635464399f216340b785e70c86114a6cdc113004208622fdc5fb0c22084a6ccc149013d34860b48d210329365e16a81d69b2b095464941ad83f606b40eb4d8984de12dc6c44d9382de1f4a6c8c32d0439363e12c8cae9b1b09cc0404d8b823a04122e3c03304b631aa228c5c7189a33e40b7804708a136260d7832d043d361e0d782189b0b019c6c1c3cf01aa0afa6bdc3d70f4114b629684029af3) (ReplayFast.packedGroup 6 0x14c40d342d3854206a427e41a7834e0b3e1fb843d0c310a7e0d48c2107ca2812147c5d100bd09a624183c2835306a46698b9f04d2234446784f909da2fac6d1828f047608945028bcb00e212dc10f83df053e086a147c1a909f22fac2768c231b460a3c6698b9f03e60154101826911a2233c363879f053212dc10f829f07bd0b0624984da853f0e4c2b1833b0862349c64b83c2851f09fc1418bcb04eb12dc10d41a984d230642688c79035109a627c8cd3173e2fac0f9828f07fa09a45658c1101d201542688203078e31e41eb800f04ea1dd41e78c95191d09a65cf8acb182203a402a84f917d6080c0fc83d70f421dd411d80f704d22812147c3c3051e2344467848b090e337c37183c5053700441ef428f8a2a0fdc2128cc5173e07dc1e283c30c6a003c008803f17960f4467583df140a2554266822f1af63042143c03907890176106805c84d305440404265807601ea106c5cb189a33ba0f0c3e3183106a61f18a04834f0f8460c419f87121554192818f8c4a163a0c2c0530ced035606a80f883030a3c2d6417d823e048c50941298d7e1b8205ec535017a3472092c22f1689040611889ce81db08dc59740c98736166a00fc01f0022328c18f81da803b01c450680731636032408c8b69022a00740938c29024a303c07683b507ca30c42bf826906fd03b603a8bd314da2fcc14c82810d0d038e1f28c30819712340ee40c9819229b45b48073163605a43408a5508c230a403883e314190326064867f03361a02064ca6d00e62c6c0ba8469185d02de1f18c28816b0f845034065823a348202bc60d0421007600e834100e201cc02b89b7132a01d40c089e4803b007408a80ed00ae01c44fd837101920da403286d70da20e0405a81a901c502d6076801d00e2015c4fd837106d201cc4db8995030e05a4359817f195a067c05a401d803a19fa05ac467141d00760be80ed00ae02dc0388185003a27ec05a837313921a7c0c786d0803b05f4038807300ae26dc05b8011003a048409489a50196281a05accb901da01c40398057136e27ec1b986cf02021acc05a819f08e6283a0cfc59f19461b620c2c17d00e201cc02b89b7016e004400e836b193e27ec06181290882281a0bec07100e6015c4db899500ea27940d3859f1946061408d8129064627245038465141205d422d817d033e1ae20c2c1a70b3e328c076807100e6015c4db899513f607844e48169041a06146568410841b0d9c34241e180e2015c4fd80ed00e626dc0f0817d06ce067c1c541e1834e167c651845a834f03b4038807300ae26dc507820d0b7a07844fd8265030e069a132c07100e6015c4db8995016e272408e8169140e118c52a86bb031e1a72106c07100ae01cc4db8a0f03c227ec07680b702fa17041b383b70dae1a7c36a86cf13920c3428e8553023a14dc2b886530cbd078608d8129139211c450341cf9a122dc2076c1cf03c219fc1b4807100ae01d44f2820d141608ac4f7823113b209940f082d105ae03b427d8a0e84cb07841ba867f039f01c402b81cf134a01cc4db8117024637544e4420d83c2015c038807513ca13e44f7822513b20b4416b85b100e201d402b89e5132a13e44f7828103c2073c4d28073136e083464f83750aee15fc5078a0702461aa435686a50b4a329c358420d80ae01c403a89e509f227bc11289d904460f7434441e180e2015c4ca807513ca01cc4db818113f5073e038805700ea27940f089ef039e13e450541cf846a08c40e741e1844a089c0e7c9d905aa27ea0d4c51d061106961f18ba0833b05bc58b417387ca30ca078c3e312ed038e36a8529062a16c2065c441018503261ba83730d4501961b883630d9d015e07180b700ea015c4278a4b10a2019452e823306461a14345819d01961a0a032c07500ae292c064867f016e19f41a083710d0a08dc114822f02e6291a02bc0c90cfe02dc1ee807501e2015c1a0837106ea0da41b186850d321a34345855307020c94311862f00ca090c11d82a517a22dfc34181d309ad019633e8307075a0eac2d18187081e063202bc0f1016e19f4008801700ea2f0c0d281a9033a0194341895700ae1a3a0d4c17d0d16007c00880750d0a091411f824b06962dfc5dd8bd10d32133c15e81d8834b03c403a8bc30d1a06943428351068a1a6465c868a834b02dc34680f100ea2f0c44f88a1033a1a0c065868b068e1a6426983e517a106760388075039e0ae413a40f1816e032433f819d0d0a0dc40d281cf01c60604008801700ca25ac01380790bae3134630828117c609941f28c0c819719f4185807300ea0b3c6528cb901e2322c1c9869b0d1a1a640c686810d0e168c06581e0830302dc191868b059e329465c80f10d361a3434c818d0d0214e40c085a302ea21ec470846b11ad0696064867f033a1a141b880e300e601d40d283230d16322c19e82e90a020b720d2c07500e2032433f819d0d0a0dc413e8275172a00bc03c85df0c2233642778c0e833b032433f8237045208bc119819d172a2e945c4837506d213dc34c868d1752169c6518696833b08cc1148237019219fc05b867d02e62f8c1198237016e19f4064867f045205cc27c8c0c82e70b441ba836906c60b5c34c868d0d16154c183838101da0eb431786530ade14742d8869681db167c07640e3819201cc03a8af901c608dc114822f0466)))) (q (q (ReplayFast.packedGroup 6 0x33ba532c12f1a0d13a60b7859083db13a40f68752866310cc1984a518566013c6aa85d682b30564185426b829209ac04044d59afe020426a844885570a1415548a1896a013c14388a114970f9c1e74a4784e602ea502c04f07a20d840344975801e014c65f83c691db12dc25f849091d7054403e48e180e21fcc319c6331a29235e01981e091a3161c1de87508baf0acc6378286867b0cf42b185d6919f009c03c4365828e36b20acc15901260d9428f454f8a8e153c28182eb093122962d087509143349c159445788ae0f7a330c48d008a07621d6c04902d20eb4001859081b305ac330409b87de036404d489f858e0b14126821880bb07cc02e427185e20b9c103827080bb012402e487b83ee07d44044271858e0b0c01e827103ad219e0a78d8c90cb0a2c44d486189623452427c27f05020a14427485f844a1ae242dc22301e6216a32fc4b70cbd15ce62b82830ae60aa242dc85b111a08bc44d485b847608a4445485186fa1ae2427c2c7058a228c1be88ea88cb20640b48464908f20f411488a2905b20b41418285108d20ee6ab82a6905b216c14088a484df208c022826f0195209e12e80f3858e0b14079481d8472089444e47f184ae1f4617882ef058e0b1410c821f097a0a723a4c2c505861d163a2874906921d42149c3fd052519060388640864301c401f83208c530b14164862883fb098c0fe47b98356071e01881c68e73099c0b0464180661e821cdc739073511960b382c50592206440e816f022610bc41d410b85de0bcc16282c90216353c23240cb858e0b0c06541fd83fa19023d0c2c70592311a189c14906250a4e0ab82928f3f052c189477582aa31fa3b1c27300f51d8604783ac862710a423240c781860c4c06346038c0601822b7c5fd03250cc604983310add1b5e36b85fe8ea711f424c4697849e1a5a35fc03b0d7d1ce61f987f288a705ac22981a886af04b416682470ad20d5a370c0930add1546133814701010d5e1ab8551098d1a5e214814b0d2d1b5e2fb8c768d9f333466746c780720c8201acc43006a019c05c87f28d8b11e426185010921071e16681c68d7f099c6d4466f8462356a081c66f02051aee430885f06011ae641388250601190601b868888a717dc32084528d2b04cc34a40d181a23372359c8eb11da0c02358c11902562a32357c8a3045e22522bec12b026604c456142e185c20de22bac5750af91ab60a5854486330c6407c46a9809233c2353cd81153e04c456346a5897a3452351c35d02251a8631f84dc8d37013c1e7469985f60bac07c42bb8e720aec3a64697865a367a18fc04f063d1a5608c8b208d232db40938aec86cb0d940634125824a2ce2347c57f09ad1a2e0ba87f48d130b0c16381d68d0b052c3dc467f83ee356a2f0ca8b0a92149c224453d864a147c2f0853c8cef03ac2c843578ad20e9c1ab465f858a0b1c11043d3809e0f4a2c8c0490b21194e2938c728ca31084089453d828a14f22fac5f50815015e19180568c9f0cb428f41b18362008a317c3a9032d18a621481128c4b0d1c155421b8982086a311c23b04522e0a30ec119023e2a7a308c0e9024602922fac3e7018517760aa8dac8b3705ac30e81a887230e442cd45d787be158419e45c3892e0f522e0c03b04b636a2240c1b1090116b61d185ac8b7b055c22445ad8506089c155458f82823462168c1af04aa0b440ee4577812e008a2b8c2c3058e076a0ffc15b04ed07ee0ff81fb060115be0a181108acb090434a4345835e09541a2455f8042075a207c255081d157608d85f88aa318a432842af855e131a2a2c0d1012e162a29cc1af0a7114f621484488a730cb412a82188a5f03940d48117011e17d2157c52f055d005612d832d028e00546d3807a8a6f192c3278c4b0b5e20b46c5452f870e1852294c1490852043a1dac42f07690ee61c783b88a3f10a468d44f7874e0652277c53d09de04ac09c8aea89df14f46508a88893f0b0c16381dc827b127c09e8139152d127e5ac8137153511c62388b9d04662e12238c245045e2f22235c53f07a9119616482c50221116e0d784108873024c0a1804105aa031a210c43319a1104610f8c9d04350e060ee838109ad103e02082d51af90ede2a18420876b024c08943b381a203e21d6c11d18f50eae08e8d0e839f0a2c0e7401f938e007a1cdc0290fe10e361a087d08717090c2a8438584862ee2060c035018106b601b81ac87030d9424f4375871215721b9c4b71b1d09e62a0827886e31d843a985a70ec50c56027831486d70e3414e43678afe0c2a1b1c0751a8d0d8623b8954868b01046cb4325828a0eca185c429029611220f0c27318d5069e1858a05034e11840f041a7861628140f082ff15960c2c5028345183a069c532816f0649069e60e846f061628140d3897505fe2b2c0168c1100720f141f98b6101ce2994683819306a3001c2ff85cf01490d16095832588de2d8218fc0350b850c5601b8c50861b039c0c9430b834e25d4019830b16c201f40d18c828617061c0d38975061300cc04f8307078a02e464143078066013c6c242dd84be01ea16cc5af0c1d0b4e0248cf8853f18ac28d41a9822e344a0d3c1a9053e00fc0d38beb1a522f2c2a28b9f0b2a13cc61182b103ee2994145872283530a7c0d38beb057216520d3c2d3053e00fc03881a91842234446783c518f2) (q (ReplayFast.packedGroup 6 0x175a367c141085e358c2c7817b06ca020c6a4466b8b0a19aa1c3c387098d175e2eb89f88c37010c15983c50a6235141fc8d108baf161460183e308c22ff22c2c171157e16144fc83e305fe2ff22c2c171157e053422582ff08e915fe1fe866902ae122c24386e309a9077e0218d27078d05c60b881df17f9066e0ba86ce82e3330c0cd817108a3013c46341df88de05c20cdc1710336077a0d1ccdb189235ca0cdc96917ea03a421b8171013a0f8c4fc803f0fe631e4635807d145e03f4298846909a2053c0d1819b1612161452d8c03180e069c0ba856d0ee505c62288039117e0334461817105660f142988461059e01a2228c969013a175c5aa89f902561144072857f18062fd468f8a5a8aff11840b28cfc88a31b645fe84610bae27e465a8c030db22ff45aa85d713f204ac2bf84ed00d225a4072845106162c240d4816b0c3511465aa85d713f225a407286d917fa04ac04e83f308a203dc584814b0de501a601c82b300d20f120b8c5d702e11b662eb8cc28bdf01fc2c945d7807e0f142eb896916aa00fc1f985ef1a6e2c24228866b88c2300a2f7c59517fa31e426885928baf310c2ca82b30fe61344603844304e517261188b7088b712dc22d427387c22ff2088c3eb07d20442132c27304c9164e1f08c068aaf0754036452f8a5e02cc2b38c088a5f15a42b58c2687a732642ab40fb85d60bec07d4069809e00e46418069191e0d841e9438d87c202ca1c2c38d0709134e01c84d288a300a429743f1844a370a1c1c0930cd5032e02280ca862310ac1f842df80e6345a147c0290bdd076619b84950bad02f62e485d28167303405e897107ae02f44b8828f05be2d740ec80b3158e03dc0148a6300b601242e58c4d19f2006423381a7077a35e43c040b38166006405e8971051e2fa416f8b5d03b207e4531806108a2172a059c0bd12e20a3c5f481d901662e6c18880638bca07e403140b3981a02cc01f83c507f202f44b8828f17d231e429883f303b2232c46481f300c2174431c841b080a0f3c1e6804714c611dc106851b06c62f1a188c0b3007e0f141fc80bd12e20a3c5f48c790a6201c446588c9153a10b430c8c1f1782298a16fc0b3007e0f141f981d9017a25c403e814d022a04fc2348ac716220064014808f014a17b46268d7314c5076605980bd12e2303407580e915862d72059ca01017a25c4013828f17d202cc0fc8c0d07ae076403085cd0bb20f8c60a807905fe11bc35341d9940225bc05e8971181a03a417f8ac6816702f41478223070a0e0c03a8045035e164c1e481d903ba0c4429a820705be079c05980228b27298c14783830912123c5f480bd12e207e460683d7070a06bc0228223004e232c4648d6f0092172c6268c5f183e152c25e86d9078902f614788cb119200e415983c50a62164c1118d9d14020e141c18489035e02f460f854b097a1b661f4821f0ac6146a2c9c2b30072164c5008d9d161e29422c9c077051e2fa446588c914c602f460f8a8d16ba00e41e282b30a62013c19b83cf08ee125c1f385d70a36182c58b8bc704f60a043ce842d08ce164c1ef81a7077a271c36c479d8032102c0b782f701ba0a543ce4b178cb20d8c13c40bd80720f1415985311196232414784d9009e0cdc1e7847706c232fc1f385d7067e146c64780bd06c609ec0d64b0f83a219ea565c28118e92b16230801895870534563428f851e2d7460684f309f6069c2a1853b12e22a6e01c8a05056514ee07583d70a750a3e1478a01151b11bc4b7428f981a0534621859500de2b1c09f8c151622298c147826312e10a3e0478d33173600c41fa80e90c2201242f983d703ee0a3a131c26314a1291614382b313ff14c4201496f87c63052426c4670031212e522884d10962a721c2c385178e08a45f448d184ee165204ac0951539231e04f80390346019a462c5150921071611e81c4803300640d388c709ea306a269c2b309e2281200cc8c513fe165446289ff0032304c269856718361d6e2688c7889a723144ff88d112de1d6c269859492df25bc46289ff00fe2e640fa859f05422d6c1de83a90ea21c9c2698d9d040523462cf896f054200642c388d10eb7167c46289ff0032304c0a68ac518160fd42a1875b060a1d7a468cb5b07522342530c3a9034d25be5f380191826231c60d8cc707c627fa463c01907c2304a281c5150a06100a462c01907c6304a36bc9c7060a2cc233bc0430789006600c846f16b5006617f80188c9b009c33b401980322c3c5308169158a302c0738117032605a436b8ac4872b110c3f943398a861c1a117c03f1a6d0066039842907be231c4628019079e0f34007805308fa2a6c25d84988033006400780511a960f1200cc27900e610a41ef8019029227fc117811307a22a342b084b10c6a0ce417a8752845f11bc5ad8019029227fc46288c7028a2b14214839512de302c073811502ce03746a680451732064c2ff85d9119e08bc1248bc50c6a306a1cac07308520f7c01c804f153635341e78561012e03740894019918e2314039842907be11b400c85611536004c007858b079e0e5468b863501ba32cc205864d08912a6e1e383c50a6211e46ae40198852043c08880130032035c6a64a97879a35b46594a8d87ca306a311c2430c450e2e12a8cae87070e2c1c14a8b85e614642054a899b6e0222537c2811076) (ReplayFast.packedGroup 6 0x2a22077c5bf0b6a1ed202ec4ed03b603bc28b850705e20b9c16382c5041e19b427984f1116e081c2a481f90776124402e837d09c619ca02ec8950a0e145c24888a3005622dc0fc82f105de0a5442b884f00ba1eac25387ae877723bc45b82f105de0b9c16382c3007a16e40eb88a304da0a5442b8281077602cc1d287a6841f13cc0ed80ef09e20b9c17882070a2e141c10784651b621244446887b090a1caa232c0cd0a26141c17782e7058a0b0c1dd8583114e15a42f68748841f0b9c283854905e2081c28982ef058611946d883bb0b06083c0fc872f0e4a1c9c398834f0b4e069a232c5170a0e188c248872f0e56129c39442c9892231e2107c8170bc220320edc0ef09da367428b85070a320acc3f98395092207440368585080503be27984ed0cfe1a4427884ed09e60bc4173820f01de076c10083e505e20bbc17382f30592211440c881f08ca0ea404686590d71076e27984ed09e21a44077820f05e20bbc17382c705e60b1416185bd006e075c0ed848307ca211440c881f08ca0ea404686b906fa095413f8599106116f627686910713141c28b8491056503be107838903e203bc1f281f510450e2610783e508de211417385070a92144c1788581106e159c398873b040207441c4420f907a083c42b40ef806e141c28c83c508de01b40778402841f083c0f886ee841f0bc417382ef05e60f8c47182ff0d7600b442782a91512356430a8009008e059c2ec8c630d8e18a403c820f00ea11bc2de469189da1a4434a866d10ae07e4427804915111a5617882ef05ce0b1c17982c507ca1fec40c804903f22a2413f828110a115c602285708d2313cc276867f916e0f9441546738e5e1cb424d872a872b0e5404f466d89da204a335c14f1885188e0fc81f51009184601e85708b3315a41d28599098d17b63a383430e9517861d2874882e3122c0b8421d91da08722e1c42f0dc116f62de8119023e2a4a2decae302562a0a2a9ca3705162cea285c50b08050f4e1e9823d0aa515be34a869082fb2b5c0be8b208aa708ac4ea454587ca2eaa080c10113810a8e2d082a289cb188c1e944ab91fa07dc4eb43dd87ba04fa254c7130e2a168438841e383c612a4255879089531e5c256878e875f02cc4fa822713d10e263ae875f094e1d5a0f1c1e30f250b96121822b13c507a602985c283c71e342548794833f0ebc0cf849d0956129c3e1419f833e128425287c0833f1efc25687f8827f079c0f140f58aa60e24272819f0ce608ac69840d980520fd430840a581b22d2407a895d03d200642a2806f188605345f28115027e2acc57e8029011e2f8c07483f5014a17b462582e5149d151606c8b490cd611bc5f2453b8a861eea0f4c0d908d22d2207ac0d9169211a437780f5006e013c03383cf191e0f1207ac0f503d20cda07ac04f01b22d2410080f519cd13560278a4514960a1a06cc0d917c50afe0b4865d0add036626a89ed01b22f9417f8ab30256293c15f853b050e257468f8ac4857f13544f68a4f01b22f9417f8ab30256039c0c386f301ee00e4027866d057e1c342a2816915f914ee06c844317c9135606c8be509a70e5462140d9886e03140c380d900322f8c26980b309aa25740758467034e161c2b3870901ee16142f044d581b2006402783cf066e0314269846708aa0f7c27084fc89a722a445384670a76257402783cf08aa22841ef40d981b225742258437030e134c23a40d9949e05bc16985e70b6e0f8c62789ed156636fc63f8afd022a03645f144bb88ce13f20f7c3cd079e11dc0f7851b197e10cc231c4bb07bd0d46211807102ae19a41fe84d50b7a118c2ac86ec861b05bc6838351061919ee07b87028cd70f8c4f6453b834e11a45a48be30a8614ea2fdc3e5016517861f289ec8baf05bc6a041e383c6008a23dc47b004506660cc85ff0a9a10ea0f2c1e50539086e02281af1162093410d84bf153a1f5428d853503b906765348ae9033a28c218dc31b0bc1164e25b821c839300ac02c41c3839200140e144118ac610422b5c273171607e44a7427383ea07dc4b04263807634a445e827304c615ac2b4856d0b26175c2fd84fb17b117ee6358223064606ac109860f0b5e13ec15c867b090a11fc4c145d79a6613ec5d7459384c609cc2b5856d0ad222f46df84fb164915ae01d8d2f117a36fc13982630b262c842b584fb1659164e01d8d2f1a5222f403e811504e6098c0a68c6b0b2617ec11185d702d229cc2b584fb14f9175e33581ab0646175a335cd33175615ac27d8bb48bf72f542b584fb17bd17be593816f1469164e2c98b6d0ad613ec5bc45d78bf6041a2c9c4fb0d69098e01d88bd0d7e34bc0a680b304c60f845ac458599021fca131c03b1a5e1afc059827318d622f413184fb034e14bc2b385430a7625b228ac501191906de23d81b6886b1454287843488ff00ac33f4273807622f435f8d2f04e613ec2c343cb84f20f2c01141eb83d611fc0db42738b0a09cc3af458589f61b5a139c03b18d60ae439884ad0ead09960aa826482e3351468840cd819a25a42c983d717e903360b88abf0b0a300c45f80cd118609cc30d8c0684e71614601846104e5164e2c28c0302e22afc45f80cd118619ac5fe85d712d2186c2c945d78bde2e4c0b88abf0bae36fc5848c43022a2fd40a68b5501d607dc52d81690c0517be3358bfd0bde))) (q (ReplayFast.packedGroup 6 0xfb41ea4271845208cc11d848d165d08ce11f82290476088c119827107c62d0a138c223047608a411f823304e20a5e1f18b3684e3088c11d823f045208cc1388d89057909c61f18b58846708cc25b84d70d1e15e459980450cd206bc3308cc903b908ce43a8b2f167e21dc14b420f85762bb41198ae5041e090c4d78223007e090457380bb04e10aee1198ae505762b8c1078223057a2b8411d8595135d0b0e1f483de857b12dc1b981af091a01141c042bb84662b94107822515c208ac6698aec842307e46dd420f857626bc1088a2d09da2bbc107823315ca0a1415d89af03ea00bc6dd8a89055224c400486150566181462242bb807e0f1463c8a2d061224c415d804904662b940fc84f103b62bba15dc93115d20f5c1198ae503f22bc418285430f761b6c3ee42b980a6125c1e842b7881a022215ac0491ade103462f42b1819e03e214bccc51abe1a3a138c3e115d509be2ca87391885092e1fd82ce846708cc4d782630fe6165462182670886058211bcc590dcd08ce27c821187ca2bb2107ccd315c1049602183c9062205c2076c125049203b206dc39901b504fe01c813f067d081617d820681bf037c5c341fd82b636320ebc03b05b906fe04783aa837b36d40c9419f98fa17f2065c58d08a5017602e8223037e067c0de80cb10b506fe0de819f00ba088c0df88b7046e08120dfc1bd00ee067c02e822304861f4442341bd833e017411182f105de0b9c17981bd037e07f40eb87d10d71075e02e819f04460bc41738d9d040e075c3e8888a83fb083c0cf805d04460bc4173822b105607f4446420f833e017411182f105ce225441e81fd83ae367410341bf837a0174108820f044e07f40df8830841f017411180f3033e222c10788248423067c02e822310562234107cd9d04e107f60de826f037f0b9c28384f50a920bbc276819f00ba088c07982f1052e36741038271112e226431182830f5e150c44841bd80ba088c10780f3037a067c02e881d114e08b444d41bd80ba088c10780f3037e219c0de41bf833e017417882ef05ce0bcc42f882a837b0b9c10784f505de13b40cf805d044603cc178829706f606e410082c505860efc1bc84cf08ca0b0c0fe81bd037e1e8a107c19f00ba088c10788b7044a1f44451420f833e01741118231047a08163e8889a833f017411185170a0e0b9c16382c509e613e427d837b0a920ac410281b90922083c41e8231033e2092107c05d09f2081428385170372124417384fb0a9213cc1bd8223058e0b1412486af033f086415a819e840b0ac428384fb0a2613e402e8223058e0b141618205112a20f40eb82b5057a0864451823301660de41bb84450b01081627d84f90a26141c107858100ba088c1078205058e0b14161824b04320adc108424b841e0ac402e82230572075c15e824a8573208c11b888a8497081402e8223058a0b0c108c44506ed083e158805d04460b1c16282c30422075c15a82bd04320de41258237041d092e412824b1139075e16382c3008a075a108c2b100ba088c16382c50586208c108823706f2222c15b821885630174126c2230b29084610882490496223a108c823048e20c2107c23510610816289850709f213ec2c1405d868601720fec2e70a0e15243d587e709461f92077ccd90c0e32f202ec2c901de13e427d8205008a0844107848305760b9c283854905de144c02e859706f607f407782f1058e0bcc1628819108a093434482b5057a086435c828b0f8a1f342d287ca849b07f442282ef0a2601742cb80ef0a0e0bc417382f305620ae4130824d0b061ae4418828b0ad20d243f684a30f610aee1f2821181de0b9c28384fb0a920bbc289805d0b2e13e410888ef05760f5c46c42bb85761d542d28758840b0bc407782e7040a13e42838517092213ec2a4805d06f6067a164c0ef0a2e141c6998c7909f21242108c4f91025083e02285710572127a0fec0ef00ba0bc417782e705e613e43598211071207f4107421180ba03bc27d82e70a0e152417782f305e213e4359837b0a2e0b240cf821109210b2602e80ef09f213ec28982f105ce0b1416182bd0572081437487d706f21f3c46642119a66083a077c0ef10920d0c404804900ba0c8445b83e510560b24232889b0112178c6318c7504220f8444688af1b8e0c4c453832310c50b260778321116e0f9441587f105910d0e02e83428693136c3f587e90caa16841c3434386f60cda190c05d05e20bbc14e850705ce13d432f837b068503be24e8337093a0bc4177805d053a141c17380ef0642215c27a865f0687152423283ba864303bc1be82f105de017414e82e705e60c840fc804903b61acc32f84650e450c86077849d05e20bbc02e829d0a0e0b9c40a8813050a13d42a483ba81df0174077849b190e07e402481db041d03be24e805d098a13f41be82f105de0a742898519058a0b0c27181b90c221fc401e848308ca1a24190826d008e16143fe884b03f21eb43d487a30f4a12841a4834301de1eba2c2c585102a201c4068d510cca192c3098625098d16160fc8a8889c71314164c5070a2e0b2224ec05d06f5126e1f2881888cb20b445d886510910eee1dd84650f8e1f8c268849b0fbd119624e84a10f9613443f343bb8fc21f243f484d1094e1f921bec05d06f60b9c1788337040d0a5616687b2841f0f9442041db850a) (q (ReplayFast.packedGroup 6 0x21e16a80868abb046c2b4855c8aff0f346b682790be915f608b8d6a8aaf24b44bd80e7128d15060748a9e8a1713fc28541c583ea12140e244f781ca111216bc1f905ae233a04ac075008a0252259c0390fe6140c25944178a0a231215bc2b30b2a1bbc15b81d1082d12fe20686f088e304b43b343b385a20eca19ac33507fd0bc630582f08137013c647809b0aad108e01c804f19060bfc6c1439381fa0d2a1c0c1f90701049e1c984711405048e09181271359048e08f8a15024626fa1e9c16f05a6340c27b439787c62dba064c3970192164a1b9cdcf0d15049e56c8127151d0796460837303c9038612080e08133109404c439386820e4a1bfc42307a50d2e2a0837e84270f64109413d8afa04f20f7c073097d04fe03981ee81eb0d2c07a404d809a04fa10ecd870439086e03986ce83f7227c10d41cb809e11ac01b806b079e072c06f81fa8abf004c2af40238136008a1b8c42f08bd07fe1b881ff114a1d3a235c54108d50d1e3a285ed068e0d3c3a1410d88420432149c2930afd079e02481e68b5f03940248a648b4f0e8c03242d785ae176a2bccaf31ae6290a224c11d02d211222b4c5ff0bfa17dc6268cc0889319742fe855c887305a463b41bf81ce06fa176c24508710ae615c8c8f00da0804176840a887308ec052442b844a36ca20bcc830dde0ae462a440f8a861e121dcc2e30a6a122c6ba4355877a1c6a194c2e30a6a15e4224400d8056003216ac16f08550a4600f86ea801b07cc677820d0bca003402c419587520652130c7770fba105c3ed417780e605da12ac5cf0c0a00c20d8c0731a5906b662981c8826701cc049805d008a098416a8091036212243db40e18ad20d5206dc13302562b62067c137023e3704059409186620ffc21c404185aa010403a81af097a09541c583b91b2a06b4194829101b620a404880cf01be038204ac1af0466103c04a80228b4b12d46a145a3896e09746c845a18a861baa2cdc4290a950c3e1878164893f0b3409b8002838307e424f413b805213a2054c66b11a100c6018813b04720b340e08239059a02a20f0c1e102c114fe29f8b048a93152457945998ada069a2c2c3bd074e1d322c1c13507461b922c0c0e5134915de25b825d0d1d15c60728a26874f149406683a701490c3e127832d1b350b6e18782da8a932a8c6b28b8c8a7f024c15e8bfe8a4f12f41b18c6707bd071e00581c68707024c16fc38305bd0a0e1418d3e8a47148c61b452587462982291c16702d235945914513885e1a8c15e422d845a2dc2208c3e1128d02660a480991acd084e208821e8207040c10944e58be2000a271c121040d133e1168c5c898308b43dc44bf8126010c0114221896e0882259cc71056512865f68263140d110625983de886701cc219861886ff14c433a41ff8b4616943af40ab888611041bf40a7988607fc2ca40038156000c05340d185a203440c1449f83ea254a24ec2b307120a1a24dc3cf12ea0f3224bcc6f078d12461f28b8e890307e40fb8b8c852f01d414c4247848e0a5a232cb6701ca2b42231c11b151d11760a387628827104c1d9445387ca2212223c24103b90e4e23889df045a27aa102c2ed04090dce14c839306e50bf603882fc85cb090417242bb85762f8a006c5af0019111608b859a885b04d427b442b82ea083a0c4c45d0311107e01385228383002c0e043ef83f20ad21eec3e513110f6e0a7807c87ab10b4231428985da0a221e9c03908560acc4ff83c48793108c1fd83f7053d0f0668185f8877733dc20543b9835e09546e5404b80e6012c2bb43ab8a4e14941e143898a0631ba1c3c4470c3d0e060248db886fb0f844bd437988260ee21bbc2671b390a7e1b1829e86930bd40c14343868613944f4862d13b90d0e27283d2861316343fb417d850e0fdc1fd82b3009e00e41ed8427064e1e846aa851a8273271c18283c8823f04e4184811f013a05f449a886b10d20acc01c83c501fa140c29882710a350cbe11d82810b890c9e2a0853f07990c861eb82c88627150c20f417d82fa0c26095811f08de083a0bec11f0272027403b830902fa2c545808a33009207e46de85cb189a317c2768b22861304e403b809d09f205f61f2817c85e3125424042e78dc618c216bc1bb1b790b4617682e90305056602183fd02b10b3e12d80ba859307cc01582b4858f0e3c0c140d9811e036215ec42f02190aee15d896b056613cc15b42bb94ba0aec2798c0e8577012415d89fb007e34cc6358d29172a088c62e8bc2857713e42fd426987e609a215bc03914090a5e11e80a483af08f40f98dba820305040eb40ed81da04044e1424d9ad235ca103cd7302ea023c69a41e7856e35ba0eec053049a273a029c2970566090c029822304522d1411f80b304762ce414b82a103ce12f40ee41e7992601141688dab064d07764418885008a12fc11981af05a20c9c0ee820712aa0b5c1ee81e70a360fbc1ea42978452090c0298b45047e02cc11d8b39046601d44418885008a2a741e283e707d20fac1e6854b07be06143a9427187ce1a6a048c345012207ea119c4c1065e0e2a029c22304e208cc11f823b091a014a083c5f7020d03ce21583de80a703cc4398b33090e122c029854b0dc60a5a029c4b705420aec4da83d11b46014c10f832905390aee43980f3096e01d413a859300360f041978d2707be) (ReplayFast.packedGroup 6 0x37040438b728cb300bc081804907ae31941f285cd01661a9c2ec87d8814700bc0514553886e009426c846f152224f41eb80e9083e09fc2a98b2f1b46094c1f28b388caf0f944a845a187ca2a7a153c46f0b4108e61d18239054d06a65d18af503522a9232ac08900bd128e015804903e63352238c0eb0b6910760968d1e86f3039c23842f987460a1469041778682061c0b4871906f21cfa056cd390bc5022626c862c80bf017c6698025015a02244f88a1300be265c26c85ab106e1364022849b078a101c6d186cd0a62100c24480b913ce08ac1088901066e013c2498177195226e2044c05f09b216ac056805f132e20dc503802509b2011418a83cb12020124075849b078a101436683f3091202e44f3828b011217a42f2865b037618dc26d80610946107202fc0ad132e281c012805f13e2195432c8a110bae17a432282f90cad19664cb89f1050a276c0fa81eb13ce12dc67b89b902d235042f4831d055a0ea432bc4f5142d19564ed80091425017e27c80ad132e017c012465187a22a5c00783c480bf284c4ed8a0714a20f2c480804901d600ac02f854309f6285a056c0ad0c9711842d6c4d90b571b34022849b078a12241f3858188160bec24c8d6c891b05bc2d642f98752150c2c685aa815b009417c848d015a26544788991132607cc101857387ae1ca2056c48d015a23fc4f789d900922f040f98572815b1234325858111fa0a1447c81eb11f6325431a84f5120610a405689088c971234312c4d9088d123627c848c8b5b05a44dd40078236001a246c48d132a23c42c0c0eb07ae061c17f867a891b118424688ff13b2282402481f705a615ce2f281bb05fe16040e4448d88c2061c24680eb05fe340209dc3d70275123648288f9090a061c26c82ff093603dc47980e709f6240c26c89090412150c2c6878b138e1e2205ec02b017900260fa823d001200040ed444788da13f2004c1f5050a08f400442f985f200921b9c4d915350be60c385a0845b04b416682f90459018e1eb8bc101d6018a057c28505162782056c37311e9009626c8573004a272c5b18881015a0f5c4a280af00d102b651e80ad128a16b41318b4d04220b2459b85dd16b231e424684468b5b220415ac4d90c3d02b603884d9013e00cc027830700cf019c6d180ac804b15cc0128649056a0f2a28dcbed07ae25821e5ca0707ae2402012c5730c92009415ac14d0467136431240259072265c41b89010b5a0f2c4f8821103f20b2415a89db004a0f143668cd308020fe42448a130a3608ac12089e7046627f21e5c4d9079516b64d3844f0b5a27c2324c4d90c4515ce23785728c6322f4183457389a615ca316c071007e126c1e28da307ee037c230840a824303a4090457389b227242b983d701aa23da2b9c98f0b4223dc2b989c5089e0bfc4d045a189b2035619b82ff05660d8423b80d500d915ce17f8572897f012425f8bc0838b18841ef400983b60aa400481c50c290f2e0a68a07063e24041eb849b008613ec1e284691b46285c36b8a970b420f2a312c05d0c3d188e23480688c3f31e424d803f078a0e4e28183928b5b281c26c849b08d213ec50880690412285c2c689010a860f5c0748da50fed15ce27d89d31392268426c849b09f2118425789cd041223dc07b858d07ae03a43c344af862a294205ec54300bf07dc242805f017a12ba1a2ca4d0b5a297a0f2c1e5068914fe1f18b6289bf2c140a0853e838b18140e2444d8a860c4c22685aa84e3005460741cb866e125402783cf00e231e43f9834b04e20f5464784df0395130603885e081ab1a6c06a82eb09320cda235c22d05b213020f5c1f50ae507361f28a1481730d8c1a540af809e0f3c203833708d601c463c87f308ee14c41b0851b08060cfc1b180b9015e02040e681ea8987010c33842c381fa100c26182c2854b088c1528081022a1b92308c4cb0e6915ce0d582250ae5183e11d82291295113e0fc844e8c0f181c07580e91541181e56980e516d1113e01482b4874b371c25e854b035e095c66b8212847f124c2274107874a08fa003c32302d2041c2f1800719f517fe47b810387ca251a003c009000e040a2fcc3e112ed17d61f1897e8bdf22b425e81af0a96109c21286e3153a2c322f6c169039d17861ea831105e117161cd8b228b6b05a46828d228ae303ac2b8412183ee04822a3c02b00522aaa1d5c1690bdd0a361d5854681af3704342828d01ae060a147c2d50ccd04860478121059a0a3a2d1c5950eea09da178c7d5153a100417883fe8af716d42c980e91529156614584dc8a830f8c232c3e1120911061f2892c870f0e1c4e741b188ca03ac2a040c7891606c2061c0c3018e03ec32441258b4a049422083fe89cb0fe420542df885e0b7a1ccc0fd09850c461fc83108363337c0d8438781d6282a17cc4e50c1d0b862ac83870b1235fa0dac3f9080234320d9c23118b90086413825d096e168c196821f004206cc0da829d06d60be417483990ca215ec17084d6878304d41e042af83ea121415743c182de0f042eb41c3890a070a1d7c3e517f1028e166813701450e1635b8a5e85cb0a0414289ea83d30b941c283ae830b07a413c818486e70dcc671423f847e00b409b86568b7f150c50545bd85020a145eb4023879e368c01145b9850e0acc027848b1496100a2dac0eb0b272d2c4af80e51569))))) (q (q (q (ReplayFast.packedGroup 6 0x334c1f6410381ae136402e83b5055203ac043802701ae136408183d707c6107c274859104fe05a44358b1f056a07ea081c0d7008a10f206bc3870206021c10f82a901d604f406b802707ae13a423084f917b5040e04382a9043e03ac081813d851611e2081c0d7010e0e1c27c83e317a9028e051801881af0aa410f8087070e04f417f80d709f21ac423081ec81af04f4119810308c2035a081c233043e0e1c09e82ff0552021c27c8461020507b668f8471164d035e06b869682071a9c0598d1f15b6040c5d8413d843e0f2409e8233010e01dc0af84ef07ba03dc24f82a8827b04f4127805d09b20cb46d1842103da167209ec3c9010e08cc09e82a9043e03ac1ee80f700ee106a24fc0eb07ae1daa23cc3d7083d0f2626c804300ba01d424d83c5064e368c1e380df07ce14c431083c8887b017426c842180ea126c1e283271b460f1c06f83e70a6213fa0e2c075064e10840e2430f857a10bc18743dd80aa0c5410fc4f9043d0a6e19383c3078e357c21e829a843f087c26c804309360f141e383f918de11dc23c83d11ada005c1e4c40b08aa0f7a10fc0870466294407b83c909f60f742a1828d0e0d07b610f81ed04310e4e1e28393078d106e0b286f287930f940d842a9810e01dc0178cd30792021c11982a88793021c03b864b005d0ed602285ab078a0c9c1e4438787ca021e27c8086856b101c24d422d99a600ba043c087045a012402e803f1a6634a42ca8267070e02cc1da843704c60ad21dac6551756133c5ea438787c2098c02e865505690c461eb86a885c706bc1098174826714cc17185351afd021e116823300be10dc20d8087070e273c41f883d09ca26f4039849f026602cc09a8d1f037a28640b3842f06220ed41ef85610a0b2a74366450180be10dc24fc4d9091d106e116805f005e03ac272849f09b20f5c20d44ff8c420eea20dc0eb00860f1424d83c707e60fe42028c6f083611dc23c863b1ada17541dd8cf3005626c2272c11d0b69127e119822d00aa03dc017846b81d633fa232c84d034d08b6116846b04c60dcc232446b845a098c02f422d89b208b42358491886e123e19085aa88d734cc02f422d845a0dcc02e8465086e0ad2232c4f908c908b6012805f0caa116c495894f007e09442ca80e712b2099c4b6846b18d208b222dcc91096508fe0fc8722846708fc0c38077004a053421b8232889f0f84012425980ea12dc1b18c5b04b108fe0c3823e85c301c417040219b120082157c23d055d06c60d88556886701542bd44018a2210020e5c6410395096612c845a83d30a840f443ef8a0e0fba1fdc9a900e6047c65d8071022e26ec0b7898c827f0c9c09f42e787f60b9a200c50908650fbe27f85050a0210043ea43ed883e0a2c1f28bd4847f08fc0174321808a126c1e286cd080e123c201423f88d216b20bac31106c61f5431583fe810f0f8402f402f82ea00bc043832107c60aa41f68945047e13e45a6432182ea00bc02f89c104e60fbc4e2832107da23da1f7c4d907da23dc01581f707ae368c0f3827f0516094c4e143ed89b201a2154c3e304eb0f945b6427387c2273a0bac175005e021c1b983e3128a08fc1f28b4d09f22db2104cd4507bd05d6017808700be27040ba89c5050a07d4104832111ed082640f882109b20acc52884871a8a16e419b81250ab60d84364417587c213e44e7402f810e05d42348209005e192413a83e304e50a9e06f84e484e708ec1398211055109d61f182a6847f009c110c3d707dd00be043817508d2082402e83e309b222cc5c5802f0c9209a42b589610a3603bc0f38bbd04fe01d425b8da30936088413a83df0ac609741f680a503be040c55b4209889e192411f8321040608fc26c84ab13e60f5c23980cd0b1a126c10487bc847f136448188fd050a11cc484858d09361944202823e889f275c32488f90883080c0fc857285830f844fa42a992c20a1415442a79716253c153802707dd09a62b5854504d20ebc11d8dba82eb05d404382c08613122c2008b30838f071c1e242c187c6192427c84d909f611a4328854f05820f5c13442c18eaa0f942a18c3a854f0f5c4a7426987ca25fa0bac17509f2010c1e28469038f0f1c63784770ca105d627c808700be127426c849b09f611a410486510a9e05d41eb846482eb0f8450c8a1f0b7e0c22043c2ff010d054e0b3832505a9040e07480a3848a040c2ef85db0c1217c424f8269038e028a067c3e516a1021e04382a7086e009406781530582009c1eb83ef154603bc0fb8aad0fa601d425b8c9507be2ae4214817515090b064928927050a07d4154c23b15120b0415441538882009c1eb83ef07ca2aea067c2a7010e080c21b8025019e054c02483d701d2113c378841f0b960a2c626849103ee11bc07b86f689232df464a8635171a10a42bc4153886e00941538087019e080c0a9846f128207d402981eb0e4224fc2688635087a0f0a160c0470c260f4431f82c082a711bc49e40cf805a080c2a9804907ae03a422786f1083e16442e6828b02ce176424881f707ca040c5a88bbf014a033c0a9878c8aa700b432b83e512ca0a140fa823b03d63564154895b02ce18540678d70810f13e40434103805e3582043c087086e009423785a0810f0a9c2a98437004a11bc32c802f0206012407783d718ca03a41f285910b962d140b38c4d08c2) (q (ReplayFast.packedGroup 6 0x7ee278847483e30f8c61b41ef81ce10cc49341e1800a036c68f898081472b740518bb283bb140c1cc41db8c0e039c497417587de19dc200832707f20bc20acc4b907fd033e02183fd02b2033c29e4087809e0f3c14383e70c3100be0ac854b0a79001e24482e6800b001c0028087004a01dc116400584660014003802f010e009403b81750bfd00be0038087004a01dc0178cd3000e021c012823305fe09d2057c25f1b39021e04381db015e10dc26c8060815f076c05784d900cd02be0ed8087046600140038803100202ba033c09f007601c40278066810f001c00282330822076c04382b683b7001c0178cd30466001c0dec3e304e500ce01981e1013d05de1d1817680030fd409780e714ca00040d94061807e31e430f83c5091614642014007800e01820c6c51718dd01b614382b30a6201c425985030b760b0a030c05d00c21364316861e80c30184036805f086e16e40c6806d00be10dc1198087000a136407b88f301ce123c10188f903ea1bda0c6c06d00be10dc0308087000a16e447e406d80c208cc043818d000a136424d8327080e06f4142806d038b03542dc406d99a6126c03684550c6a0f7c14c860f0c2106f6233805d018a03340b882b3078603dc493830501ce0ce20c6c4d900d206320d9c0e70619063626c8233010e018407b849b064e2a2c27a865108ea0a6c2458487099232fc37183df05d60bd452a818d077e1a32030c061046605d626c8145828a2942030c08702ea018402f84d908c2123c1344175810e1364030805f0b5a111c134414581aa123a092c699053a03ee17b82e901f1037e13281410126040416f40b180e2169401d8c79078a126c243805d0695002624d83271516018a003c0090162001a068c28707f20acc19b804f00d20c9c1bd89b506c20cfc0b88653060502c6142808709b201b4048c043078a126c6d18327078e0fe406f805d02e232ca036c2970d0d00260488007050a001400485dd011202fc036897f01660e8c1e081351a42261410d893880db02fc04485dd050a001426c83e112da0e8c1208dcd02ce05a42d58d65126900260488077000e001406b80b1001225fc04f81150282055459082f90165002604880070012367404f8223098600d4036804703e2076a004c007012202c403b80d7000a00244a740b1850a0f840588d9d013e088c0aa84c3006a02cc0368047074607c441d8c5e816300141f0803b050a1364409895103d6256c21085c11272169c0594091800e1364048805f07ca02c417f8337009e368c24981ef19522c82058c00505fe25fa048c0b107de0184159828709120fe406883e107c620f441f8091066e26f42498ca881a30a1404384d901a20a6413d81e90e69034614283e101660e8c03283e3107a07144de40b194a201860028540800f001c0308087056e021c02e800509b2202c0314061800e0184043800501620adc4b040b180ee1952030c0070162018405fcd9d05660a1c0e88c8100d902c621b8087018a018404f82b3050e05040aa8c81017e02c4052806d009a14542c4820119ca0ba419d834680c3001404383e112c9001e00380d101f6021c062805d09b20bfc459806081f7021c00282ff12c103460038087018a017400284d907c620bc47e80618c3601a2003c087000e018402f40cf8c9e0c9428f8093028a0ccc23080d080c30bfc1d74007810e0f8c1604005819e0014012843704661364030800707ae12fc164848f1521001e00380fb00c200141eb82c900fe08cc26c887310e2018a07dc061019e0014012823304220f840ee4061800e033c0028025086e021c119806100ba136430f887900ba02be26c8063807e01c463c83c50936368c1fc80df02e2102a030c233010e00145a880cf089d001e002808709b200bc2d58cd3097500160318005015e01fc043805d000a02bc03883d7019e015426c80d7000e2e2c459856b00561f4c6c9816917ee187c092842f1601001e02e84d90c3e03ac1d68049010e027413280a5026a347c0de81670a9231942e885b70dca13d41d3400587ae02bc00280630112021c26c806117f2123c044808709b2177405280fb177a08d400385ab04362c0207dc5dd010e22cc02e8257010606bc08a81411a3e084c0ba8bf680c3022426c848f01d60eb404385dd01f60292002c0af07ae03ac06780d703660a145e084a3097e178c2f485e50bce318c18e81bb0b6e33cc030800503f62aa41f08aa683f707ec5d582830aca2e042e08b9683f7160c1528c5707c22e0c0f6c5c1016506ce01f808709b201740d981ed0c3d06ce02e804900aa13645fc8b8b0ad600ac0d987d3177a05a42108b0083db03ac04383ad03da1dd405241ed81d6021c07dc1351a3e06f40b383e109bd02be03181ed07ae03ac067805f075a0154043823309b2017441789b30a021c0c6bb80fb053a024c02287410d9a0f1426180af09120cd20f6c063019e021c1eb8055040612ac3944103801e0e4a06bc4370ca9033e06780d7004e03ac1eb84e9010e040c66980550406118424087288207021c31240d781ae033e03b802f19a6009c04382330442033a06bc027010e03ac1eb83e309d2107c2c88285051605a45fb8bbd160210bc31a83ae810f035c325810301ae0f740438cd307ca17d2081c1030c96035a09ec4070a09040e08182a901d6021c06b83d707c6) (ReplayFast.packedGroup 6 0x4a4387417d8376050e1eb86de827f19dc63c818d0109040e00c82ff03f502ae12b81af0106152c0a08212812705a42ae404180821dd400c408580e20bfc09f4065809202aa020c08507c60104042801900ca119c36b8093120a031650f80ad87ae3682049c3e10109022e1eb83ac80cb10dc0fd4041810a0f8c0408019010a022c0ec832700820f844de89e9050201941d484f1143d022e039814302160802020c4bd07160b140204085810a022c04980810032010c0fd83c708ce271c04a83e512fe2c842b780eb03f205a41eb8602812b0f2c6d08a168127022c00c8143021619dc19381b503f5022e17f8018810b020400c808505fe076402783270126284c4718b210ade02540b48bd5050208a4056808a8127076400c804f064e020404282ff07ca024a060c1d10d3e1b5420c86d2812726e441b8169012a279c04683a909e2285a042c28707f20acc29882ff0542024c0a1810b018216c41988143012613c454084750b860af46868a23010a23a2055c1f3041a072204cc27b03d21cda042c18903fd0066042801908c200fc0388c79078a14c420183e703de03ca00cc0190442021200cc0850032021c07b803f00e20c9c1e2846b0ffe092a043c39503f5021600c8087135602140d94087803202141f280c4810b118400c8085135606cc00c80850102011c07b81b119fe24b2042c1fb0032021407b83270396017466b817f010e05a434086f50e3a092c20a871e810f0f944cf40858102011e236828707ee0acc298803905422944193869b009e05f4545840b191e01ac2a580870512074c0e880ab03d2149436840198102039c00c809904f202141fa830701ee1c14233807118f214c420183e907ce03cc1e683cf04d2139c023845f02ce067c141408584f201c4042809900320c1c4bf839b02062c8213cc08501320064073829b025e135413c429b942604ac14d827981ee19f413c429b91c6097e15982870a0603f41a5869a810b026400c808104be0c1c01f807101ce31e419383c508ce14c428184030a320fa41f380f30a4e0f341e7826909ce011c22f816705060f8404242838326065c08a8dad0a4902162fe8601189a06ec04282810622256212fc0990032039c26a80f70cfa097c09782798de6057c081cc5b00ba13841e6810307a1097e26a80e701ee1c0c1f283ca844300fc0388c79078a14c420183e907ce0f7c0f7c4e1079902660fd801988c2026400c80f701ce07bc214817f07561bd20f7c09901ee039c33e81ee8033026407b822108c20204117817f01ce0a84621815b0dea097c0b4893700320f5c0fc83a3048218f4354422188c2026404080f701ce08840bf86f502d205bc2468937025609ce12182d68443039c33e842903df0f7c0e5c4e10ca1026623081cb01ce0a1c159869b14a20264647809b02fe0eac34e41cb872a11840738081066e1a6c0278327092a2a2c15982870072294464782e700d6026452a869d03a21234121869e83330e8c2b6819883670f8c56b40c587c2269a05ec3a90ace066204cc07308520f7c2708336810302f40d9862d017a11840d980bd117a072c0d98221017a0204062817f01ee07bc04c825f82de11b41d383bd0edd03160ad8c428133258c581839b157102060e58221036602f40ac84290a960524062805d014a020413b88ad01322174405841d1169026621483df0972152c17380990c15088605e83950367072c05e81b3044223f412f846113e5097e02482d30bca06ec1eb8cf105fe268a110c0bd039606cc00289f7105e031402e82b3050e0b9c24481d88397072c26980bc839713cc05e81b308c204ee17f8005143626b407380690276241a017c3fd085200ba0acc79f00e610a41ef84b9064e0b9c18583c5078615d40228416818715444b640bd8366001411080c317f627c40ac82210366030c4f8803f000a2fec4b080eb017a2fdc16985e50c6e0f141f9851b04e502f6061822112c203ac02481b313e22fe40028bfb116601740e584c108ce2e2c05e80cc8397030c110896101d603dc28d870282b3072c52840c38442097c15b80c2806b013c01a40c384be0884062805d000a0f84602896501d609e406184e5160a05d409f40c392ca03ac0028c05117200fc062805d07aa0f5c1d68b050126316c0a08d6502b2030a13cc3e112ca03ac0028c0515760fd41eb86a90ba218e4139c3b709e2033209fc03f18f20c9c1e284170a6231bc30c843508ee050409f850d0afd02f61eb80bc84d300fc63c83890789097e11081b30581080610081d8844306cc110825f000a099c2798a1484bf08840d9800507c2097c133c2631a66116a110c22104ce0014621811504d2347c279824f187d09a6279898684cf08840d9800504bf13cc50e4221836613cc11042518ada159c2324221800a088412783e11429093e0388d3304c600fc03e8c6b04a2099c0b0823598b607743628d7e844300141f08a15130230dc01f8dc51a3d06ce11083e507c62fe40028c051172031402e8235050e0bfc1f9863315762ffc016812b036508d611083e507c62fe44b280eb004e0f5c274846117fd04f634d813d14a108862578220846705a4326422184420f9417f81b109e600144c383d7004e13a4116c461187d08861f284f3000a087e1f18c3884030a1c1fc82b300721a6c02783270bc2143413c81d500d5))) (q (ReplayFast.packedGroup 6 0x34020800109362a2c193849b0726003c1e8808107b210c469583bb07860bec28184988103126c1c9800f07a201cc1ef875305f6102c1f384c907850106000804119ea033a036c2f305de060c31440418002003400c8cd319ae12d419384290c6a00140ed80f70276126c5458d5f078a0d9c1e1800f0146049c69384cd07a205bc204876d06921d4a00dc8e511ce186a00cc00100e6006415984c918b50066034800d89da000600280810032003400d80bb0082000406d806d012602641f08b2b130e022e075808a8133112c1d1800513022c8c29180eb0205024e1d1809307c203d2036c0190036019c000c0410176006c006801901020a840028161013e076c07b806d0746034c000811b0ed101b60028c17162606fc5644041803601c400680410076050403d806d085e316c1c182170b1d01b6036808101ce0e8c05d8019000a03d41f08987017a30fa04bc0990b0501060738081003202ec0368001000a076c1d1800d01ee0a8408d870080030e8c002809701ea010400040f5800a260405e8c3680db02ec00d8019013e05040364001800230fa073c0bb001a006406dc005071a305a069c12d08c502ee00c862d0037006400280bb0036087c05d83e50037006400d40bb88c2034c00c800d017617ec098800507ca30fc68f898681a7020405d800d0032001450e8907140603ac1d1824103f218f40a140bd81d605bc1698d03032d006e002801a812700140598093165502ee00c80050176006c1f2821e8177006406a404b854211b42928354801b00343ba804a809b26045d6806517ad006e00d80d28097006405d800501a60f8c002801b87c22872006c0bb00320014006801b00962b645478169023a15a40c9830703b5012e05d800d0036006400280e7009a012c05e81bf19fe24ea05ec5c51301012e038804a809b02ec006801b00e2006407b804b8b8e0acc14385310a060b0a00dc019000a03e400c80050246057c073801b0de6048c0af8cfd08260acc143853101fa0dfc20183e708be119c07d859680370064002812302be05fc0be870c801b02ec00c8073001a006c00a83650469006e00c8005026a042400680bb0032020400280e701b603d400d8cfd06da1be402583f508ce0f8c50e80bd1441012e61c82431429006e03982a105660a1c0258c5b0a62142c0ee835d06da100c3e883eb0a2601341c7817906d60c0410c831700360cfa07ac005003202ec06d80e702120034040810b0e020ea4086846701e9043661c8a1504e62602085c42f00e60a84159828718b614c40ee8403065a0fac026811302f60a7429c849c8213003400c80810542049407b807301760acc1438c5b0a6207742018539082d03d61f18a2081a7073461c404b80e60acc1438c5b0a620774201832d0221003605d8019010200140258015028e0d9404f81db01ee003404bcad907c22b7a006c2a105320014006812f00021d941408bdc801b26045eb8bad00920032025c005003202ec040810b01ce012c084836f06d20d741b680970e121bf437f86f908ea16cc290859f01ea1c2a04bc04b02120db41ae80190176020403982a101ee0684092809701a60acc14380390a62087423d82c28213020400c80bb021a012c08580e7000a0d0438083a9074204e407e81090dea05bc0f88a1a821303fc084839d0dfe1c2c2aa818f06e904e60738005050e1c141fa8c3703c22852086c01900d203da025c005003202ec08580db01ce012c67e40db81b604bc50a410b800a03e656c83e31359012e08580bb00960acc14385310a16140c20183eb0219012e085807305a20ecc1598287007214c4285840307d60444026832d0656060c6928829009607540db40bb81f202ec0ad8c7e8177118405d80f902b6027c07b80050032076c087c17f02fa1bd205dc46108da03e40ad80810542043c14482c70a52162c1ad80130175043e0408005003203e46e3815b013e076c00a846d02960ea407b803f0272043a0a5cbb7131601945f0410f8542005414c846d000a1e0c3bf82810a862f8207cc2ff0032001409a810f01f20e7c00c800501ce052c59584450459052e0028019021e039c07c839f08c20642087c0f90032020415080050852052c236828906360c64230810f01ce04d64d683e515bd043e144814b085210dc1a08391058e3704087858b06560d6c1af8359077e0c5c2af83430ef21db43bd877d0a3a05b415140f98032020400280f915be039c09a8b2b02d2035407b83b10de904d656f8a1d025611b409a83a9188103e600c800501f2058c230801907ca001408b80e7137e0afc50d4191822e05f40c885fd07ca26fc32e8a1a82fb05a40b78b28822f04ac08b89be81f30064040800502c603e41d4846d07ca28820b1c3e5135903e600c808101ce04d409582a10e021ab409280f90e7e0b946e0846105a104d60a5870e808304d407383f50331006604082a10082063400c411b88ce0ef2081c11b032202660be86008033020402080190206119c29283d70e9900660818041003202041508099031a13c4292819f06a213c422585870ea21b5c0b185430e9d067e04f84c30dae161438084190e9d063627883bc8313115c22c84e70799058e4c48251130504a603883370d36115427083de8133040c02080810542119c29283bd013234f4230812881330a8404c412982c6) (q (ReplayFast.packedGroup 6 0x400f84c509e627bc52880de80af120c63c401f87c2007c046804500020f6c517807d1a6602546358473162a04545e68bed1812088c02b8c2a811b00046ea401f803e0114000846708c230ac5038b6311aa234c5e680711a662fb41d4808d02ce05a458a84c1072606241b840df800223fc00080db13c9012e0bf804a803f01142798001078e0f1424480df003e0ff45038bcd010e08ac1c08976803f000402284f3078a0f1c24480df003e01c404380e109a6036c5e640e192ee203c408824a803f000402284f3078a0f1c24480df106a20cc4f289c91412281c173822b050205bc236844314aa007c0208d59095a1b0206fc05d13de2fb4455807105cd036e115838081a7051c04f40cf881a0722063c1f903ea253200cc6310031031600080c187c6309a05ec3e1179902ee0008c270166112458c40b19aa617a2056c1f914dd02ae5f88b67014b30b40488c32812b05446d7409181ca05bc1698d030c5d01b61f28ad0809b0f84505403988a20c1a013c3e512f500165a08b6300ea1a92000c04d0002009c0368091000a334c27a828d00720f5c02a820307c615ac29d8c3c804f013404a80050122259c0368cd30406070427a898b051a150c39740018002009c0a68005012201b40558055108621041eb804d13ee07e4021867719a60f1c1fc82031a4e1b2c2d2809a809b13e40364027804e02ac024805500da02440008005009a331c01f807f0cd6332c51783d70406151c14c80a503f208fc6b782810b9a2ac45c282551791029655e8b91014a0484583404d804e001404880ab086e01b427c89f700aa123c22040278122000400280ad015601b40008027198e01bc03f804c815702440008005015605343118906815702ac21b80050122025440a861f120d02b60a682ff142902ae002800101222a6c2378980809b01540368091000a2b645fd8a1501d2332c026406d800211a40368091014700fc04b409b808619dc24d8da3054d025e2d581c6812b0004311809189da0004036814d00de0882045c305138e35fa02bc32300ae189c07040578502015a036c08b00da0004239828d018a0004239828d00720f8c0568c3a811701b4000808b000201e423785f4811701e4482406d87ca01b203cc46f001101b61f080268013017400440278002009c01c8473051a025201cc46f0001009e2378837001300e418f83930d3500060028001004e2224443806d00f227440318005004e0004036807913a200240304079800200240028027072d01ce11e81ab0cde0b6469d406d800200140138b7700120f845b7402789da0c9c004802700e231e43f9853100da09a420b8c6f027e145c23b861908aa0f32036c02700e20c9c004805d09e208842f0847480b7168c2594027801200040de8026805f1774055402784ea272a00cc12903f500262698008801b028c621400988c20014000800913a200645a9805316ea00344a4802700920f5c0fc835303ce1f4c2e6828102ce0b540a985d9168e37045508079026e2d7a00cc00100120014006894907ae274401382ff0936181c27d840500b62dec2e886390625003606a800988c213b4006800900e60f5c017806d003101ce00083e509da251a017c001041e0bfc1f2861d153e081c5b940198012000401780f719ae12c425c859b00e60564236832705ce0f0c1e289c7008a09f40768260801b000400488f707ae1184000800d001205fc4e682d511ee0bfc07b89a101d21dc2006c4610396335a004c00d0032118414383f70012334c040400988da0a1c18284f305fe0a1c1598001041e00e4528804f0d361014647809b001201ac02980c08033003400084ed050e118466b84b900e601b422982e6801b0004410881f05660a1c298846d07ee0c144e9860b0a86335c2308001103e20840bf89cd05aa1b04125400980022a540cd8b4e80030004048800d003202c4004401b81d6025a00cc019001a006c05d80d3000a26fc483808b1429006e048800d00ce02ec00080910612003400c80050566334c14383f9017a01a40638169019e0f8c2338cd300362eb45fd8c3d00ea08ec1d485bd1b99033e23386d7000a210c42089f71442186c2a18075052e0b9436e40c790da21bc4df8b0715ee351414f81f5065e2bea05ec4f9000102ee17f8091800200340488061001a18b4048c0910032057c2308019001a02ec00281db01ee043a05dc0190122031c0af40919886001400680910032033c05e80bb01a70f8c0028b2313020f5c11940918032003400280cf017a0242067c117195502f605e80c7801a035205ec00d000a076c67e40bb800a26fc4d681bf1429028e2588071087e0f7a04cc4b100e20f7c21f809e81030a1c27982b90d35010635583fb0d790066000800d0032010406f80808083000400c800d00820182049c22714dd000e1fa812f0b9a17442a685cf0b6e10ec001834f0dc902462dc80008083000400c803f08ba00340028429029209ac0208ced06520b7407b81db0126151c1eb84610121024e497897306f2254a048c049000a13a43618c01041a2f72020cd99003300640398001001a024200cc00d003201042178093013200140ed80f7000a0f8c67f89808133000431a800503b6241c4f580050642277c03284f913ed024e2308041801a00040208081808619dc193849b078e0fe454580c68083) (ReplayFast.packedGroup 6 0x7400084f30026020200ec01300b601b4000807d003a13b4569401d800213b446f88dd003a186c617409580020252050c00116ce007c5b4406d802600040368ab505fe33a2036c05b00da01f204ec1e504b101b6009800119a601b45678aa506fe07ac31a8aae80db0a1426c80d080b7004c000806d156a0bfc02d409b8002007c05e409595a6007c568406d87c601b40098001012a0bfc03c8b62812b2b342378a9880db01b401bc03700260004040cad305fe02da036c06d00fb004c00083e307ca2b4417f8c2680db004c000806d07c607d46698aa505fe2e82036c5d70bd20c74142816f00023564156823b0752334c035c4f51751013e000804f01e2000400982ff1251013e027806b05fe029c027806b05fe334c027806b09b201f4077802700ea026a035c013000201b40008013159e01ac27c8ab480d7004c0008bc107ca0a142f48ad10cb61374029c4f515a9013e01b8001003a004c04d8ad2806f007c009800109da2b4417f80c4804f0004165402381be2e92009c013006e014c01380e5009200042d58023185e2e9c16981f7019d008e02780371b46004c029802701ca0124095800101b60a14011827f1a0e2f3c1298bee809f00dc009802700a6000402780db050a02840278037004e012402980010c860f940b984fb17e1013e01b8094802711840094023806e014c14580da802700dc029802701ca027401180a901ee00042478013005b02c410186f68027004c01b809d091e014c09580a900ee000427d805d09360a341c9800f00220f4427c8173005a0f0c28181dd12aa316c0af81e2805b145423b8cbf0d8a14ac17a8c5b0b2e057c2544013806e014c01380e50256008c054809d00ee00b402e8012805b33f40af816508ce008427e4013806e02742478053004e0394024802d0002004c2e583e300b207dc5d04013841600dc04e849b0726004c0138c4d006e014c0248cfb013a02a403b80010cce31840b3827f07c60382013c0230002009c01b8001004625f4407832700a6334c4a6804f12f205bc68589570c6a01ac2148427084a24cc693834d0aee13e4176406b804601ca027c0010046118407840378152008c01b801f000213b40604037803e0004236846109e613b4055897a8047027434d8023006e294414385b907ce11840404037806e02a406a4037813a02a42dc8144804700dc18a869b0152027403b800119a6008c00f8b6711b22fc41c98461008d008e01180e700020072011c3371b4600dc02780a9013a008c23e875312aa0bac158806a804700dc027809d0046316c03440e799a61364054809d0289014e054800100a62cd41f28cd316cd014e054809d000206e40298943038a2942029c0e707ca02a4029800116ce13e45a540ed80022d8a073c0a900022da2029c0530421038e000853e81c32c541878bcc81b70394024802d18c2107c2f485e50cb606ec02c84a509b502a61f2846f00020f8c61384f9000211bc1f180a901b6309c2768c2908d230945f68bc10bd2196c27a8c2b000230a45f68285013a041c2ac8c0900422f3206dc46f015200041f18b15034611a461240bd89da2fc2058c1f903ee2e22054c0a9016202d62768a9a8163000423780f0815300041f2846f0181029e00083e5018102861f28c2c812b0004071408d800225ea03ec001034901ce00080f08057000461282d316c5007e1f2800580e6007c25e8075098a000404680951a2a028401f82370056080c063800507b601f427882e1017900161f0808d0056007c0508095097a01d462d8d1500e6082c0008ba112ee001458a839b159a170460484f1074602c4157402b803e028411b803f012a12f403a8d15011a01cc26280011712257c10181f7005605341ed807d09e22ad409982bb05c202c414a402b80e6007c050823700022e24046895f097a01d404a81f7090a00ac62d8aff1a2a2fb45a5839b02d22ad42e082bb048e15b429b84c68143000404a801f00ea12f468a80b4812b0234039801f098a00040508095007e08dc05380a907b601f423982e10406031c05ec731016313142978599185502a600080a907c23092054c0a7003e08dc039800101ce02c40bf819d051e178c2fb8203018e02a42e0825b0f3208f40d48b348163029c073801f00e6000400a80c701530f840008ba116c6302411e82d3074602c2053c01f046e00041f08bec812b0254050c08d00e613cc05380a1007e080c475800100e6007c063859b02fe067438b40a1814e007c2cd808d00e600044ec8a09136e23fc11e8d73009207cc2f185e50c0a06ec0e482ff134a023c12680a10385029e00f808d09e6166c00089ef17de257c57f803f059e0aec00084e305fe2ad2046c073098a0762039c3e5003e01cc2a58181008a12f43f886930ac60c9c1e283e90a0901ce04a801f074a007c0008835106617ba00fc3e5003d016e0008ce880af0fe41e2401f898a007c02b808d09e602a202bc01f0002023402b80bd0002015c5a084c5014e00041ca895704c608bc557839b15f1015e26280db01c2016c07080e701da0f84015800117da07cc02b807281db000406f40e7800217e2070c4c504c609a206fc3e11741036e06f80db04560e54000894d1596183406386130855037e279839500022e244af804901be0bfc2c940df846212140fb81ad08fd025600080b4811b)))) (q (q (ReplayFast.packedGroup 6 0x30c2003c03d00e231e400383c48043004c0008a0b000a004c000805f09da2832005c013000227640058001174a01c400280011742218400c400b802600044ec800100162e94000803f004223ac5238ba311262e2400c8b35172a0a4c04c84b107462a942758cd7129a13dc0488b1c804300140008ba0803300140098001174219545d3400b8002331c5d24009890a0d5a002c00b00020024010800511ba237c0318028800b13b400980050012008400c800111b2021400980050002002446c802104c600ec01b8bf111b6006423383c70fe630cc20b85311a1a2c6408e8169004d008600c8009086e09a42768061001600240008ad312fa00840118cc717e5008e000800b006e16bc617804901ca00645d3800900e207cc03281c917a6172c25b8c4d18b633ec58d4021806e0184005800112fa012456980e500322e9c004802117e607cc03281c917a617342e585cf0c0a313467d8b1b007e00c413840218002002c01b806112fa2b4c2d78c2f030e002421b824e803b000404d8bf2801710dc004801d01fe00dc0c38023006e00740b4811d001200041f08569001600845f8895f00921d8455a8265057610b427a80cc8043007401b8169023a15a400c8001032a008403580370066000400c801d02d235042f4831d050a002c0638238806700040048037003a04740b48569032a35042f185f718ee008401984f5034d00ce13280528043007401b81691a82178c2fb8c7718c6002c1f08019001200045d28ad112f60fc402c81ed17a1002e00e803702d20f8400c8009000200841428d410bc617a42fb831d18ee002c5d28ad10eea3724059400b806e00740b480211a82178c63180091b3a088c08e85f7020a002c62b828501fe136400088d7015e2f0c14c8176804300246ce8223006e00741f08169003200045c48bf1039e02bc5dd401d8042000400e8aff001236fc00e8021006e061c000806112be164c019406180720022019c0370002008400e8ab515fe00cc26c8187001201542d780f717de10bc17e829917760a2c37d401d803a00ce0108019006e061c004800100660f845d28bf104c6154456882bb059a01840d880f702661bf2030c009086e099a019c021006e061c004843700022bfc011c26304dd0086000802100460f8458c40238042008c00c8009000200cc02c8061002a2dfc0eb8bd080c3000405981d7172901665e085e9063a0a1401b801900020f845d2804f83e608e2019c02100460004027837d001200540108285006e006403880011b3a36fc01983a307820f846168ba515a2316c16682150e7a0b6c39f4033871a008601182850542136400c8009000200cc02c806100420a644ab80d31b7e2f0c55782cd07721cf2010c2a109b200dc00480710002040401084b7015e25ac62d83c112f1018649980af15f101660118033050a00dc15084d9001200045e084a303e617a4072831d047201645858265150d01660008059155e0084560405984ca04045e14033803200dc004807100022bd45bf8101096e02bc5528c5b129a16bc5d140238032002400080331782178c63183f115ea00fc011845d172a089c10840239782178c63183f1003210dc000802280670004019837d04160a8400c80091b3a09dc3ba80388067136400c8009000201640198dbf007101660f5894c806700dc0c38009086e019c019402987c230c200cc029001200dc0c380130002016403f806109b2001404a8b19073600640464061886e123c02cc00900fe0f8401b80091a6602fc2ee8029086e000446c8bf111b602cc4bd80bb074607e40248c2d01262f4412b82e28053002401e8d33006e00041b283e10052050405f808319da01ec4bd8bd117e202cc1118049074602b2014c3e100120d94699800100b212442768bd100522fc202cc5bb001100a621b848f050200dc0c38009000213642768019012a02cc4bd81b100520e8c113804903f2185c02c404f80020f845e8403787c2002421b8001006e013c0508c3100b70534110404f806e000402784ed16d1013e0048437029a0884030403789b2002421b8001006e013c0a68060809f21fc43e80630c3d01360338038806f13640048437000223645b3814d0c3d007666380098026000402684ed0026000401b84f913de00244f28013000207ac66989d8801300040098009141220d427c89ef106600dc21b8075096e0d8c079801d11fe0844111820909ae015c29683c2803b12dc03a80010026002450488351066082415940098002004c66989d909f227bc00e8037086e013c4f282250422002447f404f8026000427c89ef19a627640fa8037009e0074225825d09ea0324507858d00b601e447f405b80aa080c399404f809e004c00084f5141d013e01b80130002163402d8285009e27ea02dc4f9002600044f7401d8026000427a8a0f003a05bc01b84f9002600043fa86470bd6175c4f7404f8b521a8433c40378026000450640278ad2065200ec01300022722009c07d09f2004c039805b006e00041f1806d17d9004e009805b004d004e02d807d003a013c0008075096e316c0ae807300b601f400e804f006e136400980010102348c08c85e30bb20f8c4678acd17da08ec04e8ba081030074027805b08d2038a039c05b003a01ca02dc01d00b501b6114821080b7118402740578086015c0ef401d86e6) (q (ReplayFast.packedGroup 6 0x28a001c047002a009400280190166026c001809304c6027400d801c800700540028019002a0094023809b016610dc002803f003a000c026809c800703940018142803300940238155029e051c0498063003a0094023809b01ca10dc06c85f3007a17440a1809c802b005400580470056006400a802789a6002a00ac095002a13e402740158076009c00a8048804f009c0298005012a03ac1eb81430ba6174432285b70c7213d402583a9089a18ba013c3e308c200e200ac46f002900661f08038802b0f8c01c4005800a005403580a6802b0054669807c802b005427680a4802b13e400a807f00de06e404c8203047607d439081eb04ba009a00ac4f5012e09140dc84f90132080c0fa8071030e1c84002800b09da017c03d84ed0996134400a86690032335c046401588d2005403d4097800a002a038c07100f500162698005008e025a054ccd3064e126c10184670e5201742038683051a05c439784a70e55025e1f080a6812b0f94015407387ca0072019c00b00530f940504019803202940148032802b334c10184f5002a026403e80190a8607d41d4872f03161c9a014c0cb0051017e1f1805e80e301c4237800480e30f8c037c04700dd01b61f0801c80d70f940054067808e01961f1800a80bf001c4c0405980e2002a023c75b0b2900f6131855104dd00961f080018112001c03b802500c203ac02c8009008e007c01e800d09b2050c2e9831d093631e41e28489091e16ac2ee80b90001011e02c81b90112001c004806107ae011a02cc08900ee00940c3803f098a1364026c24f012d011e26c82a1008e0134101807d03f21ca2023c1f500460f84044800680470a8402a82030e51002e005809500b2334c011400b886e017c2308023001601bc18a846f015201ac2378cd3008d002e033846d00da008c00580650a860f5c02283c50522092a011c02308da02ec237802280bf017c0394023816201bc01181f700ce0f5c05b84f9040613d405a40bb80ce02c403780a901d60f5c01181f7051a01b405a854319121e1205bc059012902d6033828d0a7601b202cc3e100b102c605a8a50800300041a240af80020e12056c0010ae102ae0008858815300044c740a78002247a052c001124102860008a72813f0004519409d8002295a04dc001147d02660008914812b00044cb4093800228aa048c0011451023e0008a24811b000448640838002297a040c001149901fe000891680fb0004488407b8002243a03cc001147101d60008a3a80e700044cd406f800223c2036c001133901ae000899280cf00044ca40658002206a031c001146901860008a6680b7000453b405980022662029c00114f1013e0008a588097000453f40498002290201dc00114d900e60008a74806f000451e403380022472018c00114e100ae0008a7a8053000448540278002244a011c001132100860008a36803f0004524401d800229aa00cc0011245005600089188027000442a400d8002214a005c001103100260008a52800f0dcc002c91b00030024003801f098a00140008021003a005461281870016093c5f6400b80420004002801d002a001c00f8c290016302400689771782075c2f18ba10bee17741b28acd08722c52006c005000200740058c09002a001c00f8c29004236742e380d3044609b45e68b150bda0062005c01d002a001c00f8005000230a41428009184a00841208565001a184c0b38169189a2c546308d65007225da004c00905fe0024010814d0046002c2258007003e00140008c2916c600ac14281d70bd22e8418e85dd0aca3022005c0210002002400980050942001c00f826300162fca011c009000a004c0008023094200840ab8263013e257a011c009000e007c00280010042053417f897718522d8c6ce809f02de088c0aa800d18110026004801d89a60082004c009002b001c00f8005002600040128c288013005427d8021003a002402480e51a0e04546214009803a008400a80231a66001c00f8005175a30f44c083770012305a011c03900420054699801d000e00144c1894f0196121449a835701850056003801f000a00046148021003a001c00f800500022fb42eb82850bd2008c18e8b150aca302400a836503ae006200ac02700420074003800512c2175c14285e30046318c49a8365002a253c2e48958804f00e4010400d87460032011c08f0af90086003801f000a004c000805f14190076002801d000e131400280130caa025200ec001159900361428dcc800f009c0c38007004600840028013000207f445e800d08da118432a8c0f15a630bc61a812d02de0f4c4be8c911b32012c00e4027800e00140098655000e0084000800d00de2da2006c007004600340104007804e008c0108007000a004c00089771b3a324405788d709da088c5f68bcd181230a41f880250c1a0e8c30982aa804f008c2768029004e008c0108007000a0004018828509462f0407285e9063a013c5668265181100c60108023198e00140008bec805300140008c28804f00140008027005230a402d8020805300140764027800a004c012402380020014613802100261954618803f11d62d9c1ca897b11b623640118bf105fe11b447080a515a1008e00280130002309c27986551861002e00280130ca9001e005802100fe0084002800111b2236c61380070112) (ReplayFast.packedGroup 4 0x394233805b0116103a00dc00f0022000c00b801d0031005e008800f001a097a008c0030022005c00c401180ce0f84143805d0006003c05580fd0279000e008800f00060244010848f003603a4000800b003e0f5c1f281f7093602846de84050ba218e418984f500b5008600780210442002a010c00f0006007627680288007000c00bc3e30016003c110400380d2000a000c04700720004050401587c600a2008c00f00c20f8c005804700d9003e00a84ed0022003c3668489008a0f1400a832700ba0b9a008c00f008a0f141fb8461002a005c1e7850d1966037423784430082108c2798005040a326c341400f88c2005400787f30039003e00783d1004212540088496801f003c02883c7196631bc24a83cc80430c9c1e783d115161254173401d801600540ec800508c20f0c1e28417001e0f3c286846f003a072c66b8025011e008404d807900ea047c12482d6804b0014056802a803b13cc00ac01501ae1184034846f01ee009400280ad0b5600ac27c807300d20072015c0050e060f5c016402588c201a4002846f011e03dc03a80e900d201d400eccff0009005623080690029006e00380388033000c00a80190016011c000808901410066001846100ee00cc27c800308c2001400481f907ca02a4050400380ca310c0018469008e))) (q (ReplayFast.packedGroup 3 0x400d8011001229440024009801e009c001800b04c60024000801b0022007c0fa801707ae008a00dc0030016003c0138001001a006c0ba80848037003c001800b04c6009c004814d006e00040438005002e03ac018800d00b2010c04f817f02d602140c28cff07ae07e4642879a802f003c001806100e622f40054011801e11a401b80090142000c02c800b0bba086c0178083013e0634040833d074613c419180af0b0e1fba007c3e100da000c1f1800b029a098c04e809b001e00141eb81f90cc617442db85830eea02ca007c00307c600d40054003801e004400b800500c20f5c001846901ee006c00580370122) (q (ReplayFast.packedGroup 1 0xe2001c001008e002c00283e309b200040018013001a001c02b849b00aa144428780190b01001617f80028003000c17f80150006003c0058263004e) (ReplayFast.packedGroup 0 0x5000213b4001800100ce))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21842 : (runProg 6 (evenMask 217) (s21842,get4 s21842 0) p21842).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 43] [24] 0 0 (by decide))
  have Z6143 := (m.poolC false [6, 43] [58] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6265 := (m.poolC false [12, 43] [24] 0 0 (by decide))
  have Z6267 := (m.poolC false [12, 43] [58] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [24] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6421 := (m.poolC false [20, 43] [24] 0 0 (by decide))
  have Z6423 := (m.poolC false [20, 43] [58] 0 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6633 := (m.poolC false [43, 46] [24] 0 0 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [24] 0 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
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
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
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
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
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
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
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
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h38 h52 h71 h72 h98 h99 h104 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u104 (R u99 (R u98 Z1845 98) 99) 104)
  have u37 := Z1871
  have u101 := Z1872
  have u39 := (R u38 (R u37 Z1873 37) 38)
  have u33 := (R u38 (R u37 Z1874 37) 38)
  have u45 := (R u38 (R u37 Z1875 37) 38)
  have u53 := (R u38 (R u37 Z1876 37) 38)
  have u5 := (R u38 (R u37 Z1877 37) 38)
  have u102 := (R u38 Z1905 38)
  have u103 := (R u104 (R u101 (R u99 Z1985 99) 101) 104)
  have u112 := (R u104 (R (R (R (R Z2059 u72 72) u100 100) u102 102) u103 103) 104)
  have u120 := (R u104 (R (R (R (R Z2060 u72 72) u100 100) u102 102) u103 103) 104)
  have u48 := (R u112 Z2435 112)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s21842 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5970,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1037 u116 116),Z6989,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u98 Z2163 98),Z7680,(R u98 Z2163 98),(R u98 Z2163 98)⟩,Z3471⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z6326,(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨Z1151,Z7173,Z1151,Z1151⟩,(R Z2537 u97 97),(R (R Z3982 u8 8) u72 72)⟩,⟨⟨Z621,Z6725,Z621,Z621⟩,⟨(R u91 Z1393 91),Z7337,(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R u121 Z2931 121),(R (R Z4740 u8 8) u72 72)⟩,⟨⟨(R Z774 u71 71),Z6872,(R Z774 u71 71),(R Z774 u71 71)⟩,⟨(R u27 Z1554 27),Z7495,(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z3205,(R Z5002 u100 100)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z6044,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1094,Z7036,Z1094,Z1094⟩,⟨(R Z2249 u48 48),Z7731,(R Z2249 u48 48),(R Z2249 u48 48)⟩,Z3575⟩,⟨⟨Z471,(R Z6423 u108 108),Z471,Z471⟩,⟨Z1201,Z7200,Z1201,Z1201⟩,(R u52 Z2655 52),Z4122⟩,⟨⟨Z677,(R Z6746 u71 71),Z677,Z677⟩,⟨(R u91 Z1430 91),Z7385,(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R u57 Z2953 57),(R (R Z4784 u8 8) u72 72)⟩,⟨⟨Z815,Z6902,Z815,Z815⟩,⟨Z1614,(R Z7546 u108 108),Z1614,Z1614⟩,Z3265,(R Z5317 u100 100)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6094,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1110,(R Z7080 u71 71),Z1110,Z1110⟩,⟨(R u112 Z2367 112),Z7852,(R u112 Z2367 112),(R u112 Z2367 112)⟩,Z3752⟩,⟨⟨Z506,Z6491,Z506,Z506⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z7241 u108 108),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,(R u101 Z2746 101),Z4242⟩,⟨⟨Z702,Z6781,Z702,Z702⟩,⟨Z1500,(R Z7416 u108 108),Z1500,Z1500⟩,(R u121 (R u91 Z3041 91) 121),(R (R (R Z4816 u8 8) u72 72) u100 100)⟩,⟨⟨Z904,Z6932,Z904,Z904⟩,⟨Z1658,Z7577,Z1658,Z1658⟩,(R u112 Z3309 112),Z5405⟩⟩,⟨⟨⟨(R Z166 u8 8),Z6224,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1132,(R Z7123 u71 71),Z1132,Z1132⟩,(R u112 (R u104 Z2463 104) 112),Z3860⟩,⟨⟨Z560,(R Z6649 u108 108),Z560,Z560⟩,⟨Z1357,Z7293,Z1357,Z1357⟩,(R u120 Z2833 120),Z4502⟩,⟨⟨Z720,Z6823,Z720,Z720⟩,⟨Z1531,Z7443,Z1531,Z1531⟩,(R u121 Z3149 121),(R (R Z4902 u8 8) u72 72)⟩,⟨⟨(R u27 Z941 27),Z6959,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u38 (R u37 Z1913 37) 38),Z7632,(R u38 (R u37 Z1913 37) 38),(R u38 (R u37 Z1913 37) 38)⟩,Z3382,(R Z5546 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z5982,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z1041 u116 116),(R Z7017 u108 108),(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u99 Z2211 99),(R Z7712 u108 108),(R u99 Z2211 99),(R u99 Z2211 99)⟩,Z3495⟩,⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),Z6344,(R (R (R Z323 u5 5) u8 8) u39 39),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨Z1162,Z7182,Z1162,Z1162⟩,(R u98 Z2577 98),(R (R Z3998 u8 8) u72 72)⟩,⟨⟨Z647,Z6730,Z647,Z647⟩,⟨(R u27 Z1401 27),Z7342,(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R u121 Z2935 121),(R (R Z4749 u8 8) u72 72)⟩,⟨⟨Z778,Z6882,Z778,Z778⟩,⟨(R u27 Z1566 27),(R Z7505 u108 108),(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z3209,Z5046⟩⟩,⟨⟨⟨(R u1 Z37 1),Z6053,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1098,(R Z7047 u71 71),Z1098,Z1098⟩,⟨(R u101 Z2311 101),(R Z7821 u108 108),(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3604⟩,⟨⟨Z484,Z6452,Z484,Z484⟩,⟨(R (R Z1224 u8 8) u56 56),Z7212,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,(R u52 Z2662 52),Z4146⟩,⟨⟨Z681,(R Z6757 u108 108),Z681,Z681⟩,⟨Z1475,Z7390,Z1475,Z1475⟩,(R u121 Z2976 121),(R (R (R Z4789 u8 8) u72 72) u100 100)⟩,⟨⟨(R Z824 u72 72),Z6912,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1626,(R Z7551 u108 108),Z1626,Z1626⟩,(R (R Z3288 u48 48) u56 56),(R Z5330 u100 100)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z6122 u71 71),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1114,(R Z7089 u71 71),Z1114,Z1114⟩,(R Z2380 u102 102),Z3799⟩,⟨⟨Z512,Z6522,Z512,Z512⟩,⟨(R u121 (R u91 Z1296 91) 121),Z7246,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,(R u120 Z2780 120),Z4258⟩,⟨⟨Z706,Z6791,Z706,Z706⟩,⟨Z1507,Z7423,Z1507,Z1507⟩,(R Z3100 u116 116),(R (R Z4838 u8 8) u72 72)⟩,⟨⟨Z909,(R Z6939 u108 108),Z909,Z909⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),Z7586,(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,Z3326,Z5426⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),Z6270,(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,⟨Z1136,(R (R Z7153 u71 71) u108 108),Z1136,Z1136⟩,(R u112 (R u104 Z2470 104) 112),Z3874⟩,⟨⟨Z580,Z6672,Z580,Z580⟩,⟨(R u91 Z1379 91),(R Z7300 u108 108),(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2845,Z4550⟩,⟨⟨Z726,Z6828,Z726,Z726⟩,⟨Z1538,(R Z7472 u108 108),Z1538,Z1538⟩,Z3173,Z4910⟩,⟨⟨(R u91 Z971 91),Z6968,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u121 Z2096 121),Z7640,(R u121 Z2096 121),(R u121 Z2096 121)⟩,Z3388,Z5578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z6004 u108 108),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1066 u5 5) u53 53),Z7022,(R (R Z1066 u5 5) u53 53),(R (R Z1066 u5 5) u53 53)⟩,⟨Z2231,(R Z7717 u108 108),Z2231,Z2231⟩,Z3524⟩,⟨⟨(R u65 Z434 65),(R Z6374 u108 108),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1187,Z7188,Z1187,Z1187⟩,(R Z2589 u116 116),(R (R Z4014 u8 8) u72 72)⟩,⟨⟨Z669,(R Z6734 u71 71),Z669,Z669⟩,⟨(R u91 Z1422 91),Z7350,(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R u121 Z2940 121),(R (R Z4765 u8 8) u72 72)⟩,⟨⟨(R Z798 u8 8),(R Z6887 u71 71),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u91 Z1586 91),Z7510,(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z3236,Z5085⟩⟩,⟨⟨⟨(R u1 Z43 1),Z6058,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1102,(R (R Z7061 u71 71) u108 108),Z1102,Z1102⟩,⟨(R u101 Z2320 101),(R Z7830 u108 108),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3616⟩,⟨⟨Z492,Z6471,Z492,Z492⟩,⟨(R u120 Z1231 120),Z7225,(R u120 Z1231 120),(R u120 Z1231 120)⟩,(R u101 Z2729 101),Z4186⟩,⟨⟨Z685,Z6764,Z685,Z685⟩,⟨Z1483,Z7399,Z1483,Z1483⟩,(R u121 Z2980 121),(R (R Z4797 u8 8) u72 72)⟩,⟨⟨(R u65 Z866 65),Z6918,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1631,Z7558,Z1631,Z1631⟩,(R u120 (R u112 Z3298 112) 120),Z5338⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),(R (R Z6143 u71 71) u108 108),(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨Z1124,(R (R Z7111 u71 71) u108 108),Z1124,Z1124⟩,(R (R (R Z2404 u39 39) u45 45) u48 48),Z3817⟩,⟨⟨(R u91 Z544 91),Z6532,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1344,(R Z7275 u108 108),Z1344,Z1344⟩,(R u120 Z2792 120),Z4326⟩,⟨⟨Z712,Z6803,Z712,Z712⟩,⟨Z1515,Z7431,Z1515,Z1515⟩,(R u57 Z3106 57),(R (R Z4857 u8 8) u72 72)⟩,⟨⟨Z922,Z6944,Z922,Z922⟩,⟨(R (R (R u99 (R Z1814 u97 97) 99) u100 100) u103 103),(R Z7615 u108 108),(R (R (R u99 (R Z1814 u97 97) 99) u100 100) u103 103),(R (R (R u99 (R Z1814 u97 97) 99) u100 100) u103 103)⟩,Z3355,Z5432⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z6294,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1140,(R Z7158 u71 71),Z1140,Z1140⟩,(R u112 Z2477 112),Z3881⟩,⟨⟨Z603,(R Z6713 u71 71),Z603,Z603⟩,⟨(R u91 Z1384 91),Z7306,(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R u120 (R u104 Z2893 104) 120),Z4730⟩,⟨⟨Z735,Z6836,Z735,Z735⟩,⟨Z1543,Z7478,Z1543,Z1543⟩,Z3181,(R Z4927 u100 100)⟩,⟨⟨Z989,Z6976,Z989,Z989⟩,⟨(R Z2112 u97 97),(R Z7670 u108 108),(R Z2112 u97 97),(R Z2112 u97 97)⟩,Z3415,(R Z5774 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z6030 u71 71),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1089,Z7028,Z1089,Z1089⟩,⟨Z2243,Z7722,Z2243,Z2243⟩,Z3550⟩,⟨⟨(R u65 Z450 65),Z6398,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1197 u71 71),(R Z7195 u108 108),(R Z1197 u71 71),(R Z1197 u71 71)⟩,(R Z2642 u116 116),(R (R Z4042 u8 8) u72 72)⟩,⟨⟨Z673,(R (R Z6741 u71 71) u108 108),Z673,Z673⟩,⟨(R u91 Z1426 91),(R Z7380 u108 108),(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R u121 Z2944 121),(R (R Z4770 u8 8) u72 72)⟩,⟨⟨(R (R Z803 u8 8) u48 48),(R Z6898 u71 71),(R (R Z803 u8 8) u48 48),(R (R Z803 u8 8) u48 48)⟩,⟨(R u91 Z1596 91),Z7517,(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z3260,Z5193⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z6080,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1106,(R Z7070 u71 71),Z1106,Z1106⟩,⟨Z2348,Z7840,Z2348,Z2348⟩,Z3729⟩,⟨⟨Z498,Z6484,Z498,Z498⟩,⟨(R u120 Z1240 120),Z7233,(R u120 Z1240 120),(R u120 Z1240 120)⟩,(R u101 Z2738 101),Z4206⟩,⟨⟨Z689,Z6776,Z689,Z689⟩,⟨Z1495,Z7408,Z1495,Z1495⟩,(R u57 (R u27 Z3012 27) 57),(R (R (R Z4803 u8 8) u72 72) u100 100)⟩,⟨⟨Z883,Z6926,Z883,Z883⟩,⟨Z1653,Z7567,Z1653,Z1653⟩,(R u120 (R u112 Z3304 112) 120),(R Z5377 u100 100)⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z6160 u71 71),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1128,(R Z7116 u71 71),Z1128,Z1128⟩,(R u112 Z2414 112),Z3823⟩,⟨⟨(R u91 Z554 91),(R Z6642 u108 108),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1352,Z7281,Z1352,Z1352⟩,Z2806,Z4366⟩,⟨⟨Z716,Z6812,Z716,Z716⟩,⟨Z1527,Z7438,Z1527,Z1527⟩,(R u121 Z3136 121),(R (R (R Z4867 u8 8) u72 72) u100 100)⟩,⟨⟨Z932,(R Z6952 u108 108),Z932,Z932⟩,⟨(R u101 Z1901 101),Z7622,(R u101 Z1901 101),(R u101 Z1901 101)⟩,Z3373,Z5462⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u8 8),Z6304,(R (R Z268 u5 5) u8 8),(R (R Z268 u5 5) u8 8)⟩,⟨Z1144,(R Z7165 u71 71),Z1144,Z1144⟩,(R u121 Z2519 121),Z3887⟩,⟨⟨(R Z614 u108 108),Z6717,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u91 Z1389 91),(R Z7325 u108 108),(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R u120 (R u104 Z2901 104) 120),(R (R Z4736 u8 8) u72 72)⟩,⟨⟨Z763,(R Z6864 u108 108),Z763,Z763⟩,⟨Z1548,Z7487,Z1548,Z1548⟩,Z3201,Z4963⟩,⟨⟨(R u52 Z1008 52),Z6981,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R u98 Z2152 98),Z7675,(R u98 Z2152 98),(R u98 Z2152 98)⟩,Z3446,Z5854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5972,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1038 u116 116),Z6990,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R Z2166 u108 108),Z7681,(R Z2166 u108 108),(R Z2166 u108 108)⟩,Z3472⟩,⟨⟨(R Z298 u102 102),Z6338,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1152,Z7175,Z1152,Z1152⟩,Z2541,(R (R Z3986 u8 8) u72 72)⟩,⟨⟨(R Z639 u5 5),Z6726,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u27 Z1395 27),Z7338,(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R u121 Z2932 121),(R (R (R Z4741 u8 8) u72 72) u100 100)⟩,⟨⟨(R Z775 u71 71),Z6873,(R Z775 u71 71),(R Z775 u71 71)⟩,⟨(R u27 Z1558 27),Z7498,(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z3206,Z5009⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z6046,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z1095,(R Z7037 u71 71),Z1095,Z1095⟩,⟨(R u101 Z2304 101),Z7732,(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3591⟩,⟨⟨Z480,Z6438,Z480,Z480⟩,⟨Z1206,Z7203,Z1206,Z1206⟩,(R u52 Z2656 52),Z4130⟩,⟨⟨Z678,(R Z6747 u71 71),Z678,Z678⟩,⟨Z1455,Z7386,Z1455,Z1455⟩,(R u121 Z2973 121),(R (R Z4785 u8 8) u72 72)⟩,⟨⟨(R u112 Z816 112),Z6905,(R u112 Z816 112),(R u112 Z816 112)⟩,⟨Z1620,(R Z7547 u108 108),Z1620,Z1620⟩,Z3268,Z5327⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z6096,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z1111,(R Z7083 u71 71),Z1111,Z1111⟩,(R u112 Z2368 112),Z3754⟩,⟨⟨Z507,Z6492,Z507,Z507⟩,⟨(R u121 (R u91 Z1284 91) 121),Z7242,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,Z2748,Z4246⟩,⟨⟨Z703,(R Z6786 u108 108),Z703,Z703⟩,⟨Z1501,Z7417,Z1501,Z1501⟩,(R u52 Z3069 52),(R (R Z4826 u8 8) u72 72)⟩,⟨⟨Z905,Z6933,Z905,Z905⟩,⟨(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102),(R Z7581 u108 108),(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102),(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102)⟩,(R u120 (R u112 Z3310 112) 120),Z5409⟩⟩,⟨⟨⟨(R Z167 u8 8),Z6246,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1133,(R Z7125 u71 71),Z1133,Z1133⟩,(R u112 Z2464 112),Z3861⟩,⟨⟨Z565,Z6662,Z565,Z565⟩,⟨Z1358,Z7294,Z1358,Z1358⟩,(R u120 Z2839 120),Z4506⟩,⟨⟨Z721,Z6824,Z721,Z721⟩,⟨Z1532,(R Z7468 u108 108),Z1532,Z1532⟩,(R u121 Z3150 121),(R (R Z4903 u8 8) u72 72)⟩,⟨⟨(R u91 Z964 91),Z6960,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u38 (R u37 Z1914 37) 38),(R Z7636 u108 108),(R u38 (R u37 Z1914 37) 38),(R u38 (R u37 Z1914 37) 38)⟩,Z3384,(R Z5548 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5984,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1042,(R Z7019 u108 108),Z1042,Z1042⟩,⟨(R Z2219 u108 108),(R Z7713 u108 108),(R Z2219 u108 108),(R Z2219 u108 108)⟩,Z3517⟩,⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),Z6350,(R (R (R Z324 u5 5) u8 8) u39 39),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨Z1164,Z7183,Z1164,Z1164⟩,(R u98 Z2584 98),(R (R Z4002 u8 8) u72 72)⟩,⟨⟨Z665,(R Z6731 u71 71),Z665,Z665⟩,⟨(R u27 Z1402 27),(R Z7346 u108 108),(R u27 Z1402 27),(R u27 Z1402 27)⟩,(R u121 Z2937 121),(R (R Z4750 u8 8) u72 72)⟩,⟨⟨Z780,Z6883,Z780,Z780⟩,⟨(R u91 Z1580 91),Z7506,(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z3210,Z5055⟩⟩,⟨⟨⟨(R u1 Z38 1),Z6054,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1099,(R Z7050 u71 71),Z1099,Z1099⟩,⟨(R u101 Z2313 101),(R Z7822 u108 108),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3613⟩,⟨⟨Z485,(R Z6468 u108 108),Z485,Z485⟩,⟨(R (R Z1225 u8 8) u56 56),Z7213,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,(R u52 Z2663 52),(R Z4150 u100 100)⟩,⟨⟨Z682,Z6758,Z682,Z682⟩,⟨Z1476,Z7395,Z1476,Z1476⟩,(R u121 Z2977 121),(R (R Z4793 u8 8) u72 72)⟩,⟨⟨(R u1 Z836 1),Z6914,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨Z1627,Z7554,Z1627,Z1627⟩,(R (R Z3289 u48 48) u56 56),Z5334⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z6126 u71 71),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1115,(R (R Z7100 u71 71) u108 108),Z1115,Z1115⟩,Z2382,Z3810⟩,⟨⟨(R u27 Z518 27),Z6524,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1307,Z7247,Z1307,Z1307⟩,(R u120 Z2783 120),(R Z4274 u100 100)⟩,⟨⟨Z707,Z6793,Z707,Z707⟩,⟨Z1509,(R Z7427 u108 108),Z1509,Z1509⟩,(R Z3101 u108 108),(R (R Z4847 u8 8) u72 72)⟩,⟨⟨Z913,Z6940,Z913,Z913⟩,⟨(R u99 Z1811 99),Z7587,(R u99 Z1811 99),(R u99 Z1811 99)⟩,Z3351,Z5428⟩⟩,⟨⟨⟨(R Z191 u100 100),Z6272,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z1137,(R (R Z7155 u71 71) u108 108),Z1137,Z1137⟩,(R u112 Z2471 112),Z3875⟩,⟨⟨Z583,Z6702,Z583,Z583⟩,⟨(R u91 Z1380 91),Z7301,(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R u120 Z2887 120),(R Z4578 u100 100)⟩,⟨⟨Z728,(R Z6832 u108 108),Z728,Z728⟩,⟨Z1539,(R Z7473 u108 108),Z1539,Z1539⟩,Z3174,(R Z4911 u100 100)⟩,⟨⟨(R u91 Z977 91),Z6969,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u121 Z2100 121),Z7642,(R u121 Z2100 121),(R u121 Z2100 121)⟩,Z3390,Z5580⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6018,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1067 u5 5) u53 53),Z7024,(R (R Z1067 u5 5) u53 53),(R (R Z1067 u5 5) u53 53)⟩,⟨Z2237,Z7718,Z2237,Z2237⟩,Z3545⟩,⟨⟨(R u65 Z437 65),(R Z6376 u108 108),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1189,Z7189,Z1189,Z1189⟩,Z2594,(R (R Z4018 u8 8) u72 72)⟩,⟨⟨Z670,(R Z6735 u71 71),Z670,Z670⟩,⟨(R u91 Z1423 91),Z7351,(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u121 Z2941 121),(R (R Z4766 u8 8) u72 72)⟩,⟨⟨(R (R Z799 u8 8) u48 48),(R Z6889 u71 71),(R (R Z799 u8 8) u48 48),(R (R Z799 u8 8) u48 48)⟩,⟨(R u91 Z1590 91),Z7511,(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z3251,(R Z5151 u100 100)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z6074 u108 108),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1103,(R Z7062 u71 71),Z1103,Z1103⟩,⟨(R u101 Z2322 101),(R Z7831 u108 108),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3619⟩,⟨⟨Z495,Z6472,Z495,Z495⟩,⟨Z1232,Z7227,Z1232,Z1232⟩,(R u101 Z2732 101),Z4194⟩,⟨⟨Z686,(R Z6772 u108 108),Z686,Z686⟩,⟨Z1487,Z7400,Z1487,Z1487⟩,(R u121 Z2981 121),(R (R Z4798 u8 8) u72 72)⟩,⟨⟨(R u65 Z868 65),Z6920,(R u65 Z868 65),(R u65 Z868 65)⟩,⟨Z1632,Z7559,Z1632,Z1632⟩,(R u112 Z3300 112),Z5350⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),(R Z6146 u71 71),(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨Z1125,(R Z7112 u71 71),Z1125,Z1125⟩,(R (R (R Z2406 u39 39) u45 45) u48 48),Z3818⟩,⟨⟨(R u91 Z546 91),(R Z6630 u108 108),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1345,(R Z7276 u108 108),Z1345,Z1345⟩,(R u120 Z2794 120),(R Z4330 u100 100)⟩,⟨⟨Z713,Z6804,Z713,Z713⟩,⟨Z1516,Z7432,Z1516,Z1516⟩,(R u57 Z3112 57),(R (R Z4858 u8 8) u72 72)⟩,⟨⟨Z924,Z6945,Z924,Z924⟩,⟨(R (R u99 (R Z1815 u97 97) 99) u100 100),(R Z7616 u108 108),(R (R u99 (R Z1815 u97 97) 99) u100 100),(R (R u99 (R Z1815 u97 97) 99) u100 100)⟩,Z3357,Z5441⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z6296,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1141,(R Z7160 u71 71),Z1141,Z1141⟩,(R u112 (R u104 Z2481 104) 112),Z3882⟩,⟨⟨Z605,Z6714,Z605,Z605⟩,⟨(R u91 Z1385 91),Z7308,(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R u120 (R u104 Z2895 104) 120),(R (R Z4733 u8 8) u72 72)⟩,⟨⟨Z738,Z6837,Z738,Z738⟩,⟨Z1544,Z7480,Z1544,Z1544⟩,Z3184,Z4935⟩,⟨⟨Z1001,Z6977,Z1001,Z1001⟩,⟨Z2117,(R Z7671 u108 108),Z2117,Z2117⟩,Z3417,(R Z5776 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z6032 u71 71),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1091,Z7029,Z1091,Z1091⟩,⟨(R Z2245 u48 48),Z7724,(R Z2245 u48 48),(R Z2245 u48 48)⟩,Z3564⟩,⟨⟨Z455,Z6402,Z455,Z455⟩,⟨(R Z1198 u71 71),Z7196,(R Z1198 u71 71),(R Z1198 u71 71)⟩,(R u52 Z2649 52),(R (R Z4046 u8 8) u72 72)⟩,⟨⟨Z674,(R Z6742 u71 71),Z674,Z674⟩,⟨(R u91 Z1427 91),(R Z7381 u108 108),(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R u121 Z2945 121),(R (R Z4773 u8 8) u72 72)⟩,⟨⟨(R u112 Z807 112),(R Z6899 u71 71),(R u112 Z807 112),(R u112 Z807 112)⟩,⟨(R u91 Z1597 91),Z7519,(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z3262,(R Z5198 u100 100)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6082,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1107,(R (R Z7075 u71 71) u108 108),Z1107,Z1107⟩,⟨(R (R Z2352 u45 45) u48 48),Z7841,(R (R Z2352 u45 45) u48 48),(R (R Z2352 u45 45) u48 48)⟩,Z3732⟩,⟨⟨Z500,Z6486,Z500,Z500⟩,⟨(R u120 Z1242 120),Z7235,(R u120 Z1242 120),(R u120 Z1242 120)⟩,(R u101 Z2740 101),Z4210⟩,⟨⟨Z690,Z6777,Z690,Z690⟩,⟨Z1496,Z7409,Z1496,Z1496⟩,(R u121 (R u91 Z3029 91) 121),(R (R Z4811 u8 8) u72 72)⟩,⟨⟨Z894,Z6927,Z894,Z894⟩,⟨Z1654,(R Z7571 u108 108),Z1654,Z1654⟩,(R u112 Z3306 112),(R Z5379 u100 100)⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z6162 u71 71),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1129,(R Z7117 u71 71),Z1129,Z1129⟩,(R u112 Z2415 112),Z3824⟩,⟨⟨(R u91 Z555 91),(R Z6644 u108 108),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1354,Z7284,Z1354,Z1354⟩,(R (R (R Z2829 u39 39) u53 53) u56 56),(R Z4382 u100 100)⟩,⟨⟨Z717,Z6815,Z717,Z717⟩,⟨Z1528,Z7439,Z1528,Z1528⟩,(R u121 Z3137 121),(R (R Z4874 u8 8) u72 72)⟩,⟨⟨Z933,Z6953,Z933,Z933⟩,⟨(R u101 Z1902 101),Z7624,(R u101 Z1902 101),(R u101 Z1902 101)⟩,Z3375,(R Z5464 u100 100)⟩⟩,⟨⟨⟨(R Z294 u72 72),(R Z6321 u108 108),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1145,(R Z7170 u71 71),Z1145,Z1145⟩,(R u121 Z2523 121),Z3891⟩,⟨⟨(R Z616 u108 108),Z6718,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u91 Z1390 91),Z7330,(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R u120 (R u104 Z2905 104) 120),(R (R Z4737 u8 8) u72 72)⟩,⟨⟨Z766,(R Z6866 u108 108),Z766,Z766⟩,⟨Z1549,Z7488,Z1549,Z1549⟩,Z3202,Z4964⟩,⟨⟨Z1018,(R Z6985 u108 108),Z1018,Z1018⟩,⟨(R u98 Z2160 98),Z7676,(R u98 Z2160 98),(R u98 Z2160 98)⟩,Z3447,Z5954⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5974,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1039 u116 116),Z6991,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨Z2170,Z7685,Z2170,Z2170⟩,Z3489⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z6340,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨Z1158,Z7176,Z1158,Z1158⟩,(R u52 Z2554 52),(R (R Z3990 u8 8) u72 72)⟩,⟨⟨(R (R Z640 u5 5) u45 45),Z6728,(R (R Z640 u5 5) u45 45),(R (R Z640 u5 5) u45 45)⟩,⟨(R u27 Z1397 27),Z7340,(R u27 Z1397 27),(R u27 Z1397 27)⟩,(R u121 Z2933 121),(R (R Z4742 u8 8) u72 72)⟩,⟨⟨(R Z776 u71 71),Z6875,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨(R u27 Z1559 27),Z7499,(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z3207,(R Z5018 u100 100)⟩⟩,⟨⟨⟨Z35,Z6050,Z35,Z35⟩,⟨Z1096,(R Z7038 u71 71),Z1096,Z1096⟩,⟨(R u101 Z2307 101),(R Z7818 u108 108),(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3596⟩,⟨⟨Z481,Z6442,Z481,Z481⟩,⟨Z1212,(R Z7208 u108 108),Z1212,Z1212⟩,(R u52 Z2657 52),Z4134⟩,⟨⟨Z679,Z6750,Z679,Z679⟩,⟨Z1469,Z7387,Z1469,Z1469⟩,(R u121 Z2974 121),(R (R Z4786 u8 8) u72 72)⟩,⟨⟨(R u112 Z819 112),(R Z6910 u108 108),(R u112 Z819 112),(R u112 Z819 112)⟩,⟨Z1621,(R Z7549 u108 108),Z1621,Z1621⟩,Z3271,Z5328⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z6098,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1112,(R Z7084 u71 71),Z1112,Z1112⟩,(R u112 Z2371 112),Z3756⟩,⟨⟨Z509,Z6514,Z509,Z509⟩,⟨(R u121 (R u91 Z1293 91) 121),Z7243,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,Z2753,Z4250⟩,⟨⟨Z704,Z6787,Z704,Z704⟩,⟨Z1502,Z7420,Z1502,Z1502⟩,Z3075,(R (R Z4827 u8 8) u72 72)⟩,⟨⟨Z906,Z6934,Z906,Z906⟩,⟨(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102),Z7583,(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102),(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102)⟩,Z3320,Z5420⟩⟩,⟨⟨⟨(R Z188 u72 72),(R Z6265 u108 108),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1134,(R Z7127 u71 71),Z1134,Z1134⟩,(R u112 Z2465 112),Z3866⟩,⟨⟨Z576,Z6666,Z576,Z576⟩,⟨(R u27 Z1377 27),Z7295,(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R u120 Z2841 120),Z4542⟩,⟨⟨Z723,Z6826,Z723,Z723⟩,⟨Z1533,(R Z7469 u108 108),Z1533,Z1533⟩,Z3170,Z4907⟩,⟨⟨(R u91 Z967 91),(R Z6964 u108 108),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u38 (R u37 Z1915 37) 38),Z7637,(R u38 (R u37 Z1915 37) 38),(R u38 (R u37 Z1915 37) 38)⟩,Z3385,Z5572⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z5986,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨Z1044,(R Z7020 u108 108),Z1044,Z1044⟩,⟨Z2226,(R Z7715 u108 108),Z2226,Z2226⟩,Z3519⟩,⟨⟨(R (R Z326 u5 5) u39 39),Z6354,(R (R Z326 u5 5) u39 39),(R (R Z326 u5 5) u39 39)⟩,⟨Z1176,Z7185,Z1176,Z1176⟩,(R u98 Z2586 98),(R (R Z4006 u8 8) u72 72)⟩,⟨⟨Z666,(R Z6732 u71 71),Z666,Z666⟩,⟨(R u27 Z1404 27),Z7347,(R u27 Z1404 27),(R u27 Z1404 27)⟩,(R u121 Z2938 121),(R (R Z4751 u8 8) u72 72)⟩,⟨⟨Z783,(R Z6885 u71 71),Z783,Z783⟩,⟨(R u91 Z1584 91),Z7507,(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z3219,(R Z5078 u100 100)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z6055,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1100,(R Z7053 u71 71),Z1100,Z1100⟩,⟨(R u101 Z2316 101),(R Z7824 u108 108),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3614⟩,⟨⟨Z486,Z6469,Z486,Z486⟩,⟨(R (R Z1226 u8 8) u56 56),Z7215,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,(R u52 Z2667 52),Z4178⟩,⟨⟨Z683,Z6761,Z683,Z683⟩,⟨Z1481,Z7396,Z1481,Z1481⟩,(R u121 Z2978 121),(R (R Z4794 u8 8) u72 72)⟩,⟨⟨(R u65 Z859 65),Z6915,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1628,Z7555,Z1628,Z1628⟩,(R u120 Z3292 120),Z5335⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z6128 u71 71),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1122,(R Z7101 u71 71),Z1122,Z1122⟩,Z2401,Z3811⟩,⟨⟨(R u27 Z522 27),Z6526,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1324,(R Z7272 u108 108),Z1324,Z1324⟩,Z2786,Z4314⟩,⟨⟨Z708,(R Z6799 u108 108),Z708,Z708⟩,⟨Z1510,Z7428,Z1510,Z1510⟩,(R (R Z3102 u108 108) u116 116),(R (R (R Z4849 u8 8) u72 72) u100 100)⟩,⟨⟨Z916,Z6941,Z916,Z916⟩,⟨(R (R (R u99 (R Z1812 u97 97) 99) u100 100) u103 103),(R Z7612 u108 108),(R (R (R u99 (R Z1812 u97 97) 99) u100 100) u103 103),(R (R (R u99 (R Z1812 u97 97) 99) u100 100) u103 103)⟩,Z3352,Z5430⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u100 100),Z6286,(R (R Z192 u72 72) u100 100),(R (R Z192 u72 72) u100 100)⟩,⟨Z1138,(R (R Z7156 u71 71) u108 108),Z1138,Z1138⟩,(R u112 (R u104 Z2475 104) 112),Z3879⟩,⟨⟨Z592,Z6704,Z592,Z592⟩,⟨(R u91 Z1381 91),Z7304,(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R u120 (R u104 Z2888 104) 120),Z4722⟩,⟨⟨Z732,Z6833,Z732,Z732⟩,⟨Z1540,Z7476,Z1540,Z1540⟩,Z3178,Z4922⟩,⟨⟨(R u91 Z980 91),Z6971,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u121 Z2102 121),(R Z7667 u108 108),(R u121 Z2102 121),(R u121 Z2102 121)⟩,Z3412,Z5584⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6022,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1072,Z7025,Z1072,Z1072⟩,⟨Z2238,Z7720,Z2238,Z2238⟩,Z3546⟩,⟨⟨(R u65 Z441 65),Z6390,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1195 u71 71),Z7190,(R Z1195 u71 71),(R Z1195 u71 71)⟩,(R u99 Z2632 99),(R (R Z4026 u8 8) u72 72)⟩,⟨⟨Z671,(R Z6736 u71 71),Z671,Z671⟩,⟨(R u91 Z1424 91),(R Z7377 u108 108),(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R u121 Z2942 121),(R (R Z4767 u8 8) u72 72)⟩,⟨⟨(R (R Z801 u8 8) u48 48),(R (R Z6894 u71 71) u108 108),(R (R Z801 u8 8) u48 48),(R (R Z801 u8 8) u48 48)⟩,⟨(R u91 Z1591 91),(R Z7515 u108 108),(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z3258,(R Z5154 u100 100)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z6076 u108 108),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1104,(R Z7065 u71 71),Z1104,Z1104⟩,⟨Z2325,(R Z7832 u108 108),Z2325,Z2325⟩,Z3620⟩,⟨⟨Z496,Z6476,Z496,Z496⟩,⟨(R u120 Z1234 120),(R Z7231 u108 108),(R u120 Z1234 120),(R u120 Z1234 120)⟩,(R u101 Z2734 101),Z4198⟩,⟨⟨Z687,Z6773,Z687,Z687⟩,⟨Z1493,(R Z7404 u108 108),Z1493,Z1493⟩,(R u121 Z2982 121),(R (R Z4799 u8 8) u72 72)⟩,⟨⟨(R u65 Z875 65),Z6921,(R u65 Z875 65),(R u65 Z875 65)⟩,⟨Z1646,Z7565,Z1646,Z1646⟩,(R u120 Z3301 120),Z5371⟩⟩,⟨⟨⟨Z141,(R Z6148 u71 71),Z141,Z141⟩,⟨Z1126,(R Z7113 u71 71),Z1126,Z1126⟩,(R u112 Z2409 112),Z3820⟩,⟨⟨(R u91 Z548 91),(R Z6632 u108 108),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1350,(R Z7277 u108 108),Z1350,Z1350⟩,Z2797,Z4358⟩,⟨⟨Z714,Z6806,Z714,Z714⟩,⟨Z1524,Z7433,Z1524,Z1524⟩,(R u57 Z3118 57),(R (R (R Z4865 u8 8) u72 72) u100 100)⟩,⟨⟨Z925,Z6946,Z925,Z925⟩,⟨(R (R u99 (R Z1817 u97 97) 99) u103 103),Z7620,(R (R u99 (R Z1817 u97 97) 99) u103 103),(R (R u99 (R Z1817 u97 97) 99) u103 103)⟩,Z3359,Z5443⟩⟩,⟨⟨⟨(R u101 (R u65 Z239 65) 101),Z6298,(R u101 (R u65 Z239 65) 101),(R u101 (R u65 Z239 65) 101)⟩,⟨Z1142,(R Z7161 u71 71),Z1142,Z1142⟩,(R u112 (R Z2484 u108 108) 112),Z3883⟩,⟨⟨Z608,Z6715,Z608,Z608⟩,⟨(R u91 Z1387 91),(R Z7313 u108 108),(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R u120 (R u104 Z2899 104) 120),(R (R Z4734 u8 8) u72 72)⟩,⟨⟨Z739,Z6838,Z739,Z739⟩,⟨Z1545,Z7481,Z1545,Z1545⟩,Z3194,(R Z4942 u100 100)⟩,⟨⟨(R u52 Z1002 52),Z6979,(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨Z2130,(R Z7672 u108 108),Z2130,Z2130⟩,Z3441,(R Z5780 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z6038,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1092,Z7034,Z1092,Z1092⟩,⟨Z2247,Z7726,Z2247,Z2247⟩,Z3566⟩,⟨⟨Z459,Z6406,Z459,Z459⟩,⟨(R Z1199 u71 71),Z7197,(R Z1199 u71 71),(R Z1199 u71 71)⟩,(R u52 Z2650 52),Z4054⟩,⟨⟨Z675,(R Z6743 u71 71),Z675,Z675⟩,⟨(R u91 Z1428 91),(R Z7382 u108 108),(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R u57 Z2947 57),(R (R (R Z4774 u8 8) u72 72) u100 100)⟩,⟨⟨(R u112 Z810 112),(R Z6900 u71 71),(R u112 Z810 112),(R u112 Z810 112)⟩,⟨(R u91 Z1598 91),Z7520,(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z3263,Z5208⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6090,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1108,(R Z7076 u71 71),Z1108,Z1108⟩,⟨(R u112 Z2356 112),Z7842,(R u112 Z2356 112),(R u112 Z2356 112)⟩,Z3743⟩,⟨⟨Z501,Z6489,Z501,Z501⟩,⟨(R u120 Z1245 120),Z7236,(R u120 Z1245 120),(R u120 Z1245 120)⟩,(R u101 Z2742 101),(R Z4214 u100 100)⟩,⟨⟨Z691,Z6779,Z691,Z691⟩,⟨Z1498,Z7411,Z1498,Z1498⟩,(R u121 (R u91 Z3038 91) 121),(R (R Z4813 u8 8) u72 72)⟩,⟨⟨Z896,Z6929,Z896,Z896⟩,⟨Z1656,Z7572,Z1656,Z1656⟩,(R u120 (R u112 Z3307 112) 120),(R Z5381 u100 100)⟩⟩,⟨⟨⟨(R Z164 u8 8),Z6188,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1130,(R (R Z7121 u71 71) u108 108),Z1130,Z1130⟩,(R u112 Z2418 112),Z3854⟩,⟨⟨(R u91 Z557 91),(R Z6646 u108 108),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1355,Z7285,Z1355,Z1355⟩,(R (R (R Z2830 u39 39) u53 53) u56 56),Z4410⟩,⟨⟨Z718,Z6818,Z718,Z718⟩,⟨Z1529,Z7441,Z1529,Z1529⟩,(R u121 Z3138 121),(R (R Z4892 u8 8) u72 72)⟩,⟨⟨Z934,Z6956,Z934,Z934⟩,⟨(R u101 Z1903 101),Z7625,(R u101 Z1903 101),(R u101 Z1903 101)⟩,Z3376,(R Z5470 u100 100)⟩⟩,⟨⟨⟨(R (R Z295 u72 72) u102 102),(R Z6322 u108 108),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1146,(R Z7171 u71 71),Z1146,Z1146⟩,(R u121 Z2525 121),(R (R Z3974 u8 8) u72 72)⟩,⟨⟨(R Z617 u108 108),Z6719,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u91 Z1391 91),Z7332,(R u91 Z1391 91),(R u91 Z1391 91)⟩,(R u120 (R Z2907 u116 116) 120),(R (R Z4738 u8 8) u72 72)⟩,⟨⟨(R Z771 u71 71),(R Z6867 u108 108),(R Z771 u71 71),(R Z771 u71 71)⟩,⟨Z1550,Z7489,Z1550,Z1550⟩,Z3203,Z4965⟩,⟨⟨Z1027,Z6986,Z1027,Z1027⟩,⟨(R u98 Z2161 98),Z7677,(R u98 Z2161 98),(R u98 Z2161 98)⟩,Z3469,(R Z5958 u71 71)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z5978,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1040 u116 116),(R Z7016 u108 108),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u99 Z2207 99),Z7686,(R u99 Z2207 99),(R u99 Z2207 99)⟩,Z3491⟩,⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),Z6342,(R (R (R Z322 u5 5) u8 8) u39 39),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨Z1160,(R Z7181 u108 108),Z1160,Z1160⟩,(R u98 Z2573 98),(R (R Z3994 u8 8) u72 72)⟩,⟨⟨(R (R Z642 u5 5) u45 45),Z6729,(R (R Z642 u5 5) u45 45),(R (R Z642 u5 5) u45 45)⟩,⟨(R u27 Z1400 27),Z7341,(R u27 Z1400 27),(R u27 Z1400 27)⟩,(R u121 Z2934 121),(R (R Z4748 u8 8) u72 72)⟩,⟨⟨Z777,Z6881,Z777,Z777⟩,⟨(R u27 Z1560 27),Z7501,(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z3208,(R Z5020 u100 100)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z6052,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1097,(R (R Z7046 u71 71) u108 108),Z1097,Z1097⟩,⟨(R u101 Z2310 101),(R Z7820 u108 108),(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3598⟩,⟨⟨Z482,Z6450,Z482,Z482⟩,⟨(R Z1222 u8 8),Z7209,(R Z1222 u8 8),(R Z1222 u8 8)⟩,(R u52 Z2661 52),Z4142⟩,⟨⟨Z680,Z6752,Z680,Z680⟩,⟨Z1470,Z7389,Z1470,Z1470⟩,(R u121 Z2975 121),(R (R Z4788 u8 8) u72 72)⟩,⟨⟨(R u112 Z822 112),Z6911,(R u112 Z822 112),(R u112 Z822 112)⟩,⟨Z1622,(R Z7550 u108 108),Z1622,Z1622⟩,Z3277,Z5329⟩⟩,⟨⟨⟨Z88,(R Z6118 u71 71),Z88,Z88⟩,⟨Z1113,(R (R Z7088 u71 71) u108 108),Z1113,Z1113⟩,Z2374,Z3757⟩,⟨⟨Z510,Z6516,Z510,Z510⟩,⟨(R u121 (R u91 Z1295 91) 121),Z7245,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,(R (R Z2775 u53 53) u56 56),Z4254⟩,⟨⟨Z705,Z6790,Z705,Z705⟩,⟨Z1504,Z7421,Z1504,Z1504⟩,(R (R Z3099 u108 108) u116 116),(R (R Z4836 u8 8) u72 72)⟩,⟨⟨Z908,Z6935,Z908,Z908⟩,⟨(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102),Z7585,(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102),(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102)⟩,Z3321,(R Z5421 u100 100)⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u100 100),(R Z6267 u108 108),(R (R Z189 u72 72) u100 100),(R (R Z189 u72 72) u100 100)⟩,⟨Z1135,(R (R Z7152 u71 71) u108 108),Z1135,Z1135⟩,(R u112 (R u104 Z2469 104) 112),Z3868⟩,⟨⟨Z578,Z6668,Z578,Z578⟩,⟨(R u91 Z1378 91),Z7296,(R u91 Z1378 91),(R u91 Z1378 91)⟩,Z2843,Z4546⟩,⟨⟨Z724,Z6827,Z724,Z724⟩,⟨Z1537,(R Z7471 u108 108),Z1537,Z1537⟩,Z3172,Z4908⟩,⟨⟨(R u91 Z970 91),Z6965,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u121 Z2093 121),Z7638,(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z3386,Z5574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z6002 u108 108),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1065 u5 5) u53 53),(R Z7021 u108 108),(R (R Z1065 u5 5) u53 53),(R (R Z1065 u5 5) u53 53)⟩,⟨Z2227,(R Z7716 u108 108),Z2227,Z2227⟩,Z3521⟩,⟨⟨(R u1 Z411 1),Z6358,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1178,Z7186,Z1178,Z1178⟩,(R u98 Z2587 98),(R (R (R Z4010 u8 8) u72 72) u100 100)⟩,⟨⟨Z668,(R Z6733 u71 71),Z668,Z668⟩,⟨(R u91 Z1421 91),Z7348,(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R u121 Z2939 121),(R (R Z4757 u8 8) u72 72)⟩,⟨⟨Z789,(R Z6886 u71 71),Z789,Z789⟩,⟨(R u91 Z1585 91),Z7509,(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z3233,Z5082⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6056,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1101,(R Z7056 u71 71),Z1101,Z1101⟩,⟨(R u101 Z2317 101),(R Z7825 u108 108),(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3615⟩,⟨⟨Z489,Z6470,Z489,Z489⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z7220 u108 108),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,(R (R u52 Z2673 52) u56 56),Z4182⟩,⟨⟨Z684,Z6762,Z684,Z684⟩,⟨Z1482,Z7398,Z1482,Z1482⟩,(R u121 Z2979 121),(R (R Z4796 u8 8) u72 72)⟩,⟨⟨(R u65 Z862 65),Z6917,(R u65 Z862 65),(R u65 Z862 65)⟩,⟨Z1629,Z7556,Z1629,Z1629⟩,(R u112 Z3293 112),Z5337⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),(R (R Z6141 u71 71) u108 108),(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨Z1123,(R Z7107 u71 71),Z1123,Z1123⟩,(R (R (R Z2403 u39 39) u45 45) u48 48),Z3813⟩,⟨⟨(R u91 Z541 91),Z6530,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1330,(R Z7273 u108 108),Z1330,Z1330⟩,(R u120 Z2790 120),Z4322⟩,⟨⟨Z711,Z6800,Z711,Z711⟩,⟨Z1513,Z7429,Z1513,Z1513⟩,(R (R Z3103 u108 108) u116 116),(R (R Z4856 u8 8) u72 72)⟩,⟨⟨Z920,Z6943,Z920,Z920⟩,⟨(R (R (R u99 (R Z1813 u97 97) 99) u100 100) u103 103),(R Z7613 u108 108),(R (R (R u99 (R Z1813 u97 97) 99) u100 100) u103 103),(R (R (R u99 (R Z1813 u97 97) 99) u100 100) u103 103)⟩,Z3353,Z5431⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u100 100),Z6288,(R (R Z193 u72 72) u100 100),(R (R Z193 u72 72) u100 100)⟩,⟨Z1139,(R (R Z7157 u71 71) u108 108),Z1139,Z1139⟩,(R u112 (R u104 Z2476 104) 112),Z3880⟩,⟨⟨Z602,Z6706,Z602,Z602⟩,⟨(R u91 Z1383 91),Z7305,(R u91 Z1383 91),(R u91 Z1383 91)⟩,(R u120 Z2889 120),Z4726⟩,⟨⟨Z733,Z6834,Z733,Z733⟩,⟨Z1542,Z7477,Z1542,Z1542⟩,Z3180,Z4926⟩,⟨⟨(R u91 Z982 91),(R Z6975 u108 108),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u121 Z2106 121),(R Z7668 u108 108),(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z3413,Z5661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z6026,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1077,Z7026,Z1077,Z1077⟩,⟨Z2239,Z7721,Z2239,Z2239⟩,Z3547⟩,⟨⟨(R u65 Z443 65),Z6394,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1196,Z7191,Z1196,Z1196⟩,(R u99 Z2639 99),(R (R Z4038 u8 8) u72 72)⟩,⟨⟨Z672,(R Z6737 u71 71),Z672,Z672⟩,⟨(R u91 Z1425 91),(R Z7378 u108 108),(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R u121 Z2943 121),(R (R Z4768 u8 8) u72 72)⟩,⟨⟨(R (R Z802 u8 8) u48 48),(R Z6895 u71 71),(R (R Z802 u8 8) u48 48),(R (R Z802 u8 8) u48 48)⟩,⟨(R u91 Z1592 91),Z7516,(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z3259,Z5180⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6078,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1105,(R Z7068 u71 71),Z1105,Z1105⟩,⟨Z2329,Z7835,Z2329,Z2329⟩,Z3727⟩,⟨⟨Z497,Z6482,Z497,Z497⟩,⟨(R u120 Z1236 120),Z7232,(R u120 Z1236 120),(R u120 Z1236 120)⟩,(R u101 Z2736 101),Z4202⟩,⟨⟨Z688,Z6774,Z688,Z688⟩,⟨Z1494,Z7405,Z1494,Z1494⟩,(R u57 (R u27 Z3003 27) 57),(R (R Z4802 u8 8) u72 72)⟩,⟨⟨Z878,(R Z6925 u108 108),Z878,Z878⟩,⟨Z1648,Z7566,Z1648,Z1648⟩,(R u112 Z3302 112),(R Z5376 u100 100)⟩⟩,⟨⟨⟨Z161,(R Z6158 u71 71),Z161,Z161⟩,⟨Z1127,(R Z7115 u71 71),Z1127,Z1127⟩,(R u112 Z2411 112),Z3822⟩,⟨⟨(R u91 Z550 91),(R Z6633 u108 108),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1351,Z7280,Z1351,Z1351⟩,(R Z2804 u102 102),Z4362⟩,⟨⟨Z715,(R Z6811 u108 108),Z715,Z715⟩,⟨Z1526,(R Z7437 u108 108),Z1526,Z1526⟩,(R u121 Z3132 121),(R (R (R Z4866 u8 8) u72 72) u100 100)⟩,⟨⟨Z930,Z6947,Z930,Z930⟩,⟨(R u52 Z1838 52),Z7621,(R u52 Z1838 52),(R u52 Z1838 52)⟩,Z3372,Z5452⟩⟩,⟨⟨⟨Z247,Z6300,Z247,Z247⟩,⟨Z1143,(R Z7162 u71 71),Z1143,Z1143⟩,(R u121 Z2516 121),Z3886⟩,⟨⟨(R Z613 u108 108),Z6716,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u91 Z1388 91),Z7318,(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u120 Z2900 120),(R (R Z4735 u8 8) u72 72)⟩,⟨⟨Z760,(R Z6863 u108 108),Z760,Z760⟩,⟨Z1547,Z7486,Z1547,Z1547⟩,Z3199,(R Z4956 u100 100)⟩,⟨⟨(R u52 Z1005 52),Z6980,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R u98 Z2148 98),Z7673,(R u98 Z2148 98),(R u98 Z2148 98)⟩,Z3443,(R Z5787 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z6042,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1093,Z7035,Z1093,Z1093⟩,⟨(R Z2248 u48 48),Z7730,(R Z2248 u48 48),(R Z2248 u48 48)⟩,Z3572⟩,⟨⟨Z462,(R Z6421 u108 108),Z462,Z462⟩,⟨(R Z1200 u71 71),Z7199,(R Z1200 u71 71),(R Z1200 u71 71)⟩,(R u52 Z2651 52),Z4062⟩,⟨⟨Z676,(R Z6745 u71 71),Z676,Z676⟩,⟨(R u91 Z1429 91),Z7383,(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R u57 Z2949 57),(R (R Z4775 u8 8) u72 72)⟩,⟨⟨(R u112 Z813 112),Z6901,(R u112 Z813 112),(R u112 Z813 112)⟩,⟨Z1606,Z7521,Z1606,Z1606⟩,Z3264,Z5313⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z6092,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1109,(R Z7079 u71 71),Z1109,Z1109⟩,⟨(R u112 Z2359 112),Z7846,(R u112 Z2359 112),(R u112 Z2359 112)⟩,Z3750⟩,⟨⟨Z504,Z6490,Z504,Z504⟩,⟨(R u57 (R u27 Z1258 27) 57),Z7237,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,(R u101 Z2745 101),Z4218⟩,⟨⟨Z699,Z6780,Z699,Z699⟩,⟨Z1499,Z7412,Z1499,Z1499⟩,(R u121 (R u91 Z3040 91) 121),(R (R Z4815 u8 8) u72 72)⟩,⟨⟨Z901,Z6930,Z901,Z901⟩,⟨Z1657,Z7575,Z1657,Z1657⟩,(R u120 Z3308 120),Z5403⟩⟩,⟨⟨⟨Z165,Z6222,Z165,Z165⟩,⟨Z1131,(R Z7122 u71 71),Z1131,Z1131⟩,(R Z2434 u103 103),Z3859⟩,⟨⟨(R u91 Z558 91),(R Z6648 u108 108),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1356,Z7290,Z1356,Z1356⟩,(R (R Z2831 u39 39) u56 56),Z4470⟩,⟨⟨Z719,(R Z6822 u108 108),Z719,Z719⟩,⟨Z1530,Z7442,Z1530,Z1530⟩,(R u121 Z3144 121),(R (R Z4901 u8 8) u72 72)⟩,⟨⟨Z936,Z6957,Z936,Z936⟩,⟨(R (R (R u101 (R Z1904 u97 97) 101) u102 102) u103 103),Z7631,(R (R (R u101 (R Z1904 u97 97) 101) u102 102) u103 103),(R (R (R u101 (R Z1904 u97 97) 101) u102 102) u103 103)⟩,Z3378,(R Z5545 u100 100)⟩⟩,⟨⟨⟨(R (R Z296 u72 72) u102 102),(R Z6324 u108 108),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1148,(R Z7172 u71 71),Z1148,Z1148⟩,(R u121 Z2529 121),(R (R Z3978 u8 8) u72 72)⟩,⟨⟨Z618,(R Z6724 u108 108),Z618,Z618⟩,⟨(R u91 Z1392 91),(R Z7336 u108 108),(R u91 Z1392 91),(R u91 Z1392 91)⟩,(R u121 Z2930 121),(R (R Z4739 u8 8) u72 72)⟩,⟨⟨(R Z772 u71 71),Z6871,(R Z772 u71 71),(R Z772 u71 71)⟩,⟨Z1552,(R Z7494 u108 108),Z1552,Z1552⟩,Z3204,Z4968⟩,⟨⟨Z1029,Z6987,Z1029,Z1029⟩,⟨Z2162,Z7679,Z2162,Z2162⟩,Z3470,Z5962⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21842 ok21842)
