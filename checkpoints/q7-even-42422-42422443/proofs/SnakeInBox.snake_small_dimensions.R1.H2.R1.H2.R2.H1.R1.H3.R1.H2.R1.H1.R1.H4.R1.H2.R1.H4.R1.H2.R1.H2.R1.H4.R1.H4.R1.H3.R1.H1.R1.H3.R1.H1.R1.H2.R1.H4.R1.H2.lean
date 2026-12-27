import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1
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
private def s18878 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 990888681219186736) (lf 155655) (lf 155655)) (node (lf 3825639449) (lf 8117288053041151606810) (lf 3825639449) (lf 3825639449)) (lf 62129454227497) (lf 3211601)) (node (node (lf 120407194837147) (lf 122052099080204) (lf 120407194837147) (lf 120407194837147)) (node (lf 1153027619828400288) (lf 108857020432420) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 62129856946225) (lf 7379562406379015110684)) (node (node (lf 1008911880453079196) (lf 122052099571724) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 16040714383) (lf 120959567364166) (lf 16040714383) (lf 16040714383)) (lf 141303956185273) (lf 9298239976024551850036)) (node (node (lf 4228243471) (lf 1044913185855406094) (lf 4228243471) (lf 4228243471)) (lf 69825498701855) (lf 3424519) (lf 98415820308494))) (node (node (node (lf 9961593105864873598982) (lf 120952453726259) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 138001528610971) (lf 108861986488346) (lf 138001528610971) (lf 138001528610971)) (lf 9150666052578913616040) (lf 3195245)) (node (node (lf 18143888187405) (lf 87963346403340) (lf 18143888187405) (lf 18143888187405)) (node (lf 1646665) (lf 1071977664975962148) (lf 1646665) (lf 1646665)) (lf 141303419363565) (lf 9371954882630858309662)) (node (node (lf 126455515512999) (lf 1071978764487606284) (lf 126455515512999) (lf 126455515512999)) (node (lf 16376307922) (lf 1044957166320730192) (lf 16376307922) (lf 16376307922)) (lf 8658067549) (lf 8486457146985404858440)) (node (node (lf 3288719401) (lf 130851414065166) (lf 3288719401) (lf 3288719401)) (lf 70925010313297) (lf 3408153) (lf 98418102239252))) (node (node (node (lf 5436219425) (lf 1044956066809086003) (lf 5436219425) (lf 5436219425)) (node (lf 8389042221) (lf 990879885126041632) (lf 8389042221) (lf 8389042221)) (lf 110016382146554406048989228) (lf 3252619)) (node (node (lf 52229017165851) (lf 122052099211276) (lf 52229017165851) (lf 52229017165851)) (node (lf 1925327) (lf 1044931877553176624) (lf 1925327) (lf 1925327)) (lf 2007267) (lf 8855247897879028072492)) (node (node (lf 1342130966160048162) (lf 6493947546356924235790) (lf 1342130966160048162) (lf 1342130966160048162)) (lf 8255135771) (lf 9445881521099734106334) (lf 9372063014101892137072)) (node (node (lf 434227) (lf 10737680404) (lf 434227) (lf 434227)) (lf 59930430971941) (lf 3162411) (lf 990876586591281178))) (node (node (node (lf 1253401) (lf 78070694395916) (lf 1253401) (lf 1253401)) (node (lf 17114325151) (lf 1071944679627030560) (lf 17114325151) (lf 17114325151)) (lf 1957999) (lf 7084324429206577840156)) (node (node (lf 8191210140627843104918) (lf 557068) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1695823) (lf 122052099571780) (lf 1695823) (lf 1695823)) (lf 16980582645) (lf 9372026947921477763116)) (node (node (lf 26941055082509) (lf 9529753614) (lf 26941055082509) (lf 26941055082509)) (lf 105181121531399715324264476) (lf 70926620958785) (lf 135800021008396)) (node (node (lf 417831) (lf 120952453627924) (lf 417831) (lf 417831)) (lf 131407277777063) (lf 3547567) (lf 12013043748)))) (node (node (node (node (lf 4764852231) (lf 108863664209988) (lf 4764852231) (lf 4764852231)) (node (lf 12953526453) (lf 990876586591158298) (lf 12953526453) (lf 12953526453)) (lf 66528037642313) (lf 3359063)) (node (node (lf 981886983952629915) (lf 720660604922314764) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 55531042054213) (lf 122052099571748) (lf 55531042054213) (lf 55531042054213)) (lf 70926084202577) (lf 8412616103305648078876)) (node (node (lf 811043) (lf 140746078945292) (lf 811043) (lf 811043)) (node (lf 7584096337) (lf 130855172161606) (lf 7584096337) (lf 7584096337)) (lf 17114833147) (lf 9298167921729048674362)) (node (node (lf 97318524477583) (lf 8781541969884674048014) (lf 97318524477583) (lf 97318524477583)) (lf 123710025162911) (lf 3260685) (lf 78068748419086))) (node (node (node (lf 13825851535) (lf 135804584968272) (lf 13825851535) (lf 13825851535)) (node (lf 137451504287898) (lf 1044919782925271066) (lf 137451504287898) (lf 137451504287898)) (lf 8255299691) (lf 3162479)) (node (node (lf 51129505521677) (lf 87966299193356) (lf 51129505521677) (lf 51129505521677)) (node (lf 57729796874309) (lf 891809487940780080) (lf 57729796874309) (lf 57729796874309)) (lf 141303419363505) (lf 8412616109902717845544)) (node (node (lf 57728185999397) (lf 1153049056546455564) (lf 57728185999397) (lf 57728185999397)) (node (lf 122609976631495) (lf 1071984262045827152) (lf 122609976631495) (lf 122609976631495)) (lf 139105067180253) (lf 8486529204579442917448)) (node (node (lf 7583834161) (lf 9445777878926756741134) (lf 7583834161) (lf 7583834161)) (lf 141302345474209) (lf 3244315) (lf 16576544788))) (node (node (node (lf 46732801155093) (lf 1112516666208354398) (lf 46732801155093) (lf 46732801155093)) (node (lf 11658900736126495326236) (lf 96767761055776) (lf 11658900736126495326236) (lf 11658900736126495326236)) (lf 139104396091627) (lf 3219847)) (node (node (lf 88521357615247) (lf 140746078584844) (lf 88521357615247) (lf 88521357615247)) (node (lf 5436448837) (lf 122057602613296) (lf 5436448837) (lf 5436448837)) (lf 2023651) (lf 8855274919476792344620)) (node (node (lf 1417261) (lf 720654008121032718) (lf 1417261) (lf 1417261)) (lf 16846135515) (lf 9408965512754617893054) (lf 2023475)) (node (node (lf 1482931) (lf 96760244764692) (lf 1482931) (lf 1482931)) (lf 130307766132963) (lf 3309867) (lf 1071955127940530202))) (node (node (node (lf 12416458905) (lf 1044913185854963724) (lf 12416458905) (lf 12416458905)) (node (lf 8657575969) (lf 129753110380576) (lf 8657575969) (lf 8657575969)) (lf 110620845065368920025317422) (lf 8855211860285916020764)) (node (node (lf 4362346527) (lf 130849266237452) (lf 4362346527) (lf 4362346527)) (node (lf 5436465167) (lf 140746078945348) (lf 5436465167) (lf 5436465167)) (lf 16980549813) (lf 9298239972726016966702)) (node (node (lf 59926672416781) (lf 7305703364793423233038) (lf 59926672416781) (lf 59926672416781)) (lf 139103322218653) (lf 141303956119745) (lf 12013142028)) (node (node (lf 1564857) (lf 120952453726228) (lf 1564857) (lf 1564857)) (lf 9076870068535266394278) (lf 3260741) (lf 1466404)))) (node (node (node (node (lf 1646745) (lf 120958292295748) (lf 1646745) (lf 1646745)) (node (lf 12953526425) (lf 96767358402586) (lf 12953526425) (lf 12953526425)) (lf 108807456308923179341512744) (lf 3277149)) (node (node (lf 18143888236565) (lf 891797393312530444) (lf 18143888236565) (lf 18143888236565)) (node (lf 1630279) (lf 140746078945316) (lf 1630279) (lf 1630279)) (lf 62129722695761) (lf 8855392004271011168284)) (node (node (lf 10773348927599370608674) (lf 15838576652) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 6107603027) (lf 14764703824) (lf 6107603027) (lf 6107603027)) (lf 17114816747) (lf 9150593972437638709312)) (node (node (lf 131403519221903) (lf 1044913185855504398) (lf 131403519221903) (lf 131403519221903)) (lf 9371954918371161129118) (lf 3211535) (lf 78073312182286))) (node (node (node (lf 3288457229) (lf 14764703795) (lf 3288457229) (lf 3288457229)) (node (lf 3959857197) (lf 122056126218266) (lf 3959857197) (lf 3959857197)) (lf 16040960235) (lf 3285391)) (node (node (lf 6241361941) (lf 1044923081459761164) (lf 6241361941) (lf 6241361941)) (node (lf 745549) (lf 1044931877553078320) (lf 745549) (lf 745549)) (lf 141303419314353) (lf 8855464068462118993960)) (node (node (lf 15637749927) (lf 78067741655054) (lf 15637749927) (lf 15637749927)) (node (lf 1108003719927611542) (lf 129757136912476) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 1153060609606975724) (lf 9150666034429723279432)) (node (node (lf 106114751783081) (lf 84666958954516) (lf 106114751783081) (lf 106114751783081)) (lf 140752589668512) (lf 3178789) (lf 135805256138772))) (node (node (node (lf 10182981059645553180693) (lf 1153049056546455603) (lf 10182981059645553180693) (lf 10182981059645553180693)) (node (lf 12953575599) (lf 87966299488288) (lf 12953575599) (lf 12953575599)) (lf 139104127590573) (lf 8264843990133075312664)) (node (node (lf 122606352326807) (lf 11811553292) (lf 122606352326807) (lf 122606352326807)) (node (lf 6241755205) (lf 140749300564016) (lf 6241755205) (lf 6241755205)) (lf 2056403) (lf 8486403088396713525292)) (node (node (lf 7315267629) (lf 87970459942926) (lf 7315267629) (lf 7315267629)) (lf 53332555817045) (lf 70927023808609) (lf 78068748238860)) (node (node (lf 64324987297813) (lf 891809487940616212) (lf 64324987297813) (lf 64324987297813)) (lf 134156258156770) (lf 3408183) (lf 98417028661280))) (node (node (node (lf 50029859659795) (lf 84664140333068) (lf 50029859659795) (lf 50029859659795)) (node (lf 141300197744817) (lf 96761587040292) (lf 141300197744817) (lf 141300197744817)) (lf 132507192058031) (lf 7379481341585722294300)) (node (node (lf 123705863954589) (lf 990900775847247884) (lf 123705863954589) (lf 123705863954589)) (node (lf 7449862223) (lf 15972810820) (lf 7449862223) (lf 7449862223)) (lf 974935) (lf 9297996781644673400884)) (node (node (lf 7315234829) (lf 8191147080333092323342) (lf 7315234829) (lf 7315234829)) (lf 8265136760400524181660) (lf 9482770504547611443392) (lf 2023436)) (node (node (lf 1564851) (lf 130849266335764) (lf 1564851) (lf 1564851)) (lf 62129454243941) (lf 3227975) (lf 130849266098212)))) (node (node (node (node (lf 1171471) (lf 1044943972181000243) (lf 1171471) (lf 1171471)) (node (lf 9150449853405299277976) (lf 84667764604954) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 9150666052579048063144) (lf 3514795)) (node (node (lf 51129237069845) (lf 999883785980035084) (lf 51129237069845) (lf 51129237069845)) (node (lf 117661570236615) (lf 15838576676) (lf 117661570236615) (lf 117661570236615)) (lf 70926084153425) (lf 9372026939125384740892)) (node (node (lf 6912548903) (lf 1044956066809085964) (lf 6912548903) (lf 6912548903)) (node (lf 1744981) (lf 15972810832) (lf 1744981) (lf 1744981)) (lf 16846119099) (lf 9298239982621621616704)) (node (node (lf 1071961176731410574) (lf 120955809267726) (lf 1071961176731410574) (lf 1071961176731410574)) (lf 53332690051105) (lf 3227925) (lf 87964353036308))) (node (node (node (lf 5436219407) (lf 16577790056) (lf 5436219407) (lf 5436219407)) (node (lf 8389091373) (lf 8781650062872800903194) (lf 8389091373) (lf 8389091373)) (lf 1941613) (lf 3359091)) (node (node (lf 120957017759898) (lf 108856349065228) (lf 120957017759898) (lf 120957017759898)) (node (lf 1695949) (lf 8560181059691454447664) (lf 1695949) (lf 1695949)) (lf 679987) (lf 9371729710346070769708)) (node (node (lf 15637881001) (lf 9529622542) (lf 15637881001) (lf 15637881001)) (node (lf 6376087635) (lf 130857722298476) (lf 6376087635) (lf 6376087635)) (lf 141304358985951) (lf 9298240000213807661152)) (node (node (lf 1080961229026328744) (lf 1044919782924828692) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 15772475619) (lf 3375401) (lf 806241100657721370))) (node (node (node (lf 10671562903) (lf 78067741605900) (lf 10671562903) (lf 10671562903)) (node (lf 12819325087) (lf 10738073632) (lf 12819325087) (lf 12819325087)) (lf 8855504637150434525356) (lf 6346436651858344083484)) (node (node (lf 87421577519247) (lf 1062946276330831884) (lf 87421577519247) (lf 87421577519247)) (node (lf 6241755149) (lf 108857020432452) (lf 6241755149) (lf 6241755149)) (lf 1728691) (lf 8855392013067104190508)) (node (node (lf 368653) (lf 8781370833098833657870) (lf 368653) (lf 368653)) (lf 105181121531399715726983244) (lf 70927023611969) (lf 12012650508)) (node (node (lf 134152768102578) (lf 999895880608120852) (lf 134152768102578) (lf 134152768102578)) (lf 61029808365639) (lf 3309885) (lf 1044923081459916832))) (node (node (node (lf 10404369013426501156891) (lf 108856348934156) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 869299194036617376) (lf 999895880608120868) (lf 869299194036617376) (lf 869299194036617376)) (lf 1974385) (lf 8855247889082935050268)) (node (node (lf 123705863938201) (lf 1071965570347876364) (lf 123705863938201) (lf 123705863938201)) (node (lf 16040714439) (lf 990900775847329862) (lf 16040714439) (lf 16040714439)) (lf 2023639) (lf 8265096207105371308084)) (node (node (lf 3288719375) (lf 891790796243107854) (lf 3288719375) (lf 3288719375)) (lf 9298167940976408625308) (lf 3260675) (lf 135805256138764)) (node (node (lf 1564823) (lf 15972810772) (lf 1564823) (lf 1564823)) (lf 62129454243881) (lf 3260747) (lf 98418102403120))))) (node (node (node (node (node (lf 286727) (lf 999895880608145456) (lf 286727) (lf 286727)) (node (lf 4362543145) (lf 792718200034066458) (lf 4362543145) (lf 4362543145)) (lf 66527500738633) (lf 3244369)) (node (node (lf 120409073901723) (lf 127550328307724) (lf 120409073901723) (lf 120409073901723)) (node (lf 565315) (lf 1044943972181000228) (lf 565315) (lf 565315)) (lf 70926084202601) (lf 8855301932278463594524)) (node (node (lf 1008911880453079192) (lf 127550328799244) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 7583965263) (lf 122059079008326) (lf 7583965263) (lf 7583965263)) (lf 1153058410315284664) (lf 9372026952319524274228)) (node (node (lf 7449600047) (lf 1062927584633323534) (lf 7449600047) (lf 7449600047)) (lf 105785658228184424664186958) (lf 3178765) (lf 78073311690766))) (node (node (node (lf 113811198828687) (lf 120958292295760) (lf 113811198828687) (lf 113811198828687)) (node (lf 104466155454618) (lf 10335420442) (lf 104466155454618) (lf 104466155454618)) (lf 1925227) (lf 3244397)) (node (node (lf 2214830101) (lf 792721498568917004) (lf 2214830101) (lf 2214830101)) (node (lf 44535120453701) (lf 1071984262045827108) (lf 44535120453701) (lf 44535120453701)) (lf 132507192107185) (lf 9298239963929923944478)) (node (node (lf 1384489) (lf 1153043558988234764) (lf 1384489) (lf 1384489)) (node (lf 16376365269) (lf 1062971565098647632) (lf 16376365269) (lf 16376365269)) (lf 8389501021) (lf 8855392028460266979400)) (node (node (lf 4362477615) (lf 140747018862606) (lf 4362477615) (lf 4362477615)) (lf 141302345490653) (lf 3473689) (lf 12013043732))) (node (node (node (lf 1543675923) (lf 1071977664975962163) (lf 1543675923) (lf 1543675923)) (node (lf 8389042205) (lf 1071944679626670112) (lf 8389042205) (lf 8389042205)) (lf 110016824881924623630434348) (lf 3449251)) (node (node (lf 52229017165839) (lf 127550328438796) (lf 52229017165839) (lf 52229017165839)) (node (lf 1925339) (lf 1062946276331094064) (lf 1925339) (lf 1925339)) (lf 2007251) (lf 9297969755648862617644)) (node (node (lf 1342130966965370924) (lf 693632412504244238) (lf 1342130966965370924) (lf 1342130966965370924)) (lf 104576584825608357357961242) (lf 9445881521099734106302) (lf 135800021213210)) (node (node (lf 483379) (lf 990879885126008852) (lf 483379) (lf 483379)) (lf 57731139018789) (lf 3195179) (lf 1044933530176258074))) (node (node (node (lf 10330428900450345598996) (lf 9529573388) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1581121) (lf 120957017227296) (lf 1581121) (lf 1581121)) (lf 69826572574823) (lf 7822194192156302082076)) (node (node (lf 8191210140627843072142) (lf 120952453627916) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 5436465223) (lf 127550328799300) (lf 5436465223) (lf 5436465223)) (lf 16712114405) (lf 8855274920576303972398)) (node (node (lf 59926672416805) (lf 1044913185855143950) (lf 59926672416805) (lf 59926672416805)) (lf 139103322218715) (lf 70926084087873) (lf 98417028366348)) (node (node (lf 417815) (lf 108857020432404) (lf 417815) (lf 417815)) (lf 128108608413863) (lf 3178821) (lf 5369126948)))) (node (node (node (node (lf 4764917767) (lf 12013142084) (lf 4764917767) (lf 4764917767)) (node (lf 12416622761) (lf 792718201376342042) (lf 12416622761) (lf 12416622761)) (lf 66528037642281) (lf 3440987)) (node (node (lf 119859250954395) (lf 84664811470860) (lf 119859250954395) (lf 119859250954395)) (node (lf 11953868503918762827842) (lf 127550328799268) (lf 11953868503918762827842) (lf 11953868503918762827842)) (lf 70926084202545) (lf 8855337961075482624028)) (node (node (lf 55528357437477) (lf 14764703756) (lf 55528357437477) (lf 55528357437477)) (node (lf 101553901350691461298487368) (lf 140750776959046) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (lf 16980599019) (lf 8855464078357723643962)) (node (node (lf 131403519221927) (lf 9530114062) (lf 131403519221927) (lf 131403519221927)) (lf 122610245099679) (lf 3293453) (lf 792711603165724686))) (node (node (node (lf 113261375897743) (lf 127550328799283) (lf 113261375897743) (lf 113261375897743)) (node (lf 4362559541) (lf 1062934181703188506) (lf 4362559541) (lf 4362559541)) (lf 909419) (lf 3211631)) (node (node (lf 6241394717) (lf 10737680396) (lf 6241394717) (lf 6241394717)) (node (lf 15638012103) (lf 96762392510512) (lf 15638012103) (lf 15638012103)) (lf 141303419347177) (lf 8486403086197690269736)) (node (node (lf 10920940896786848227366) (lf 1153051255569743884) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 122609976533143) (lf 1153049056546455632) (lf 122609976533143) (lf 122609976533143)) (lf 141304224719069) (lf 8855464086054305038408)) (node (node (lf 97318524526761) (lf 720660604922314772) (lf 97318524526761) (lf 97318524526761)) (lf 140752589668572) (lf 3277083) (lf 1466388))) (node (node (node (lf 46732801187861) (lf 1071984262045827123) (lf 46732801187861) (lf 46732801187861)) (node (lf 11658900736126092673052) (lf 8191147090228696973344) (lf 11658900736126092673052) (lf 11658900736126092673052)) (lf 130307900350637) (lf 3416479)) (node (node (lf 105014166282395) (lf 96761587040268) (lf 105014166282395) (lf 105014166282395)) (node (lf 6241787981) (lf 127555160834096) (lf 6241787981) (lf 6241787981)) (lf 2023635) (lf 9297996777246626889772)) (node (node (lf 3288703013) (lf 6493974567954688507918) (lf 3288703013) (lf 3288703013)) (lf 14832853147) (lf 2105473) (lf 135804450734131)) (node (node (lf 1532083) (lf 5369004052) (lf 1532083) (lf 1532083)) (lf 134706081112293) (lf 3326251) (lf 1112519960179884058))) (node (node (node (lf 101165808427158) (lf 1062927584632881164) (lf 101165808427158) (lf 101165808427158)) (node (lf 70922862469153) (lf 130852622024736) (lf 70922862469153) (lf 70922862469153)) (lf 110621361578709332567638062) (lf 9297933718055750565916)) (node (node (lf 6510092321) (lf 140746078846988) (lf 6510092321) (lf 6510092321)) (node (lf 6375989319) (lf 14764703812) (lf 6375989319) (lf 6375989319)) (lf 16443547829) (lf 9372026949020989390894)) (node (node (lf 3020201997) (lf 792711605111881742) (lf 3020201997) (lf 3020201997)) (lf 139103053717661) (lf 9482770506747171700960) (lf 7986610188)) (node (node (lf 1515687) (lf 122052099571732) (lf 1515687) (lf 1515687)) (lf 9076870068535266164902) (lf 3293509) (lf 122052099334180)))) (node (node (node (node (lf 1646761) (lf 122057803939908) (lf 1646761) (lf 1646761)) (node (lf 16711688377) (lf 8191147086930162090010) (lf 16711688377) (lf 16711688377)) (lf 128108608659657) (lf 3162463)) (node (node (lf 2214830107) (lf 84667764260876) (lf 2214830107) (lf 2214830107)) (node (lf 98531217821735768226848834) (lf 14764703780) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 62129722695729) (lf 8855446047466539712540)) (node (node (lf 10773348927599370633253) (lf 15972810764) (lf 10773348927599370633253) (lf 10773348927599370633253)) (node (lf 5839151123) (lf 14898937936) (lf 5839151123) (lf 5839151123)) (lf 17114816731) (lf 9298167925027583557696)) (node (node (lf 131404458745999) (lf 1062927584633421838) (lf 131404458745999) (lf 131404458745999)) (lf 1843297) (lf 3326223) (lf 9529876494))) (node (node (node (lf 5435940877) (lf 14765416540) (lf 5435940877) (lf 5435940877)) (node (lf 3959857181) (lf 129752707727386) (lf 3959857181) (lf 3959857181)) (lf 15906726115) (lf 3309935)) (node (node (lf 6241361933) (lf 1071944679626637324) (lf 6241361933) (lf 6241361933)) (node (lf 876621) (lf 891809488611885104) (lf 876621) (lf 876621)) (lf 1153054011731804336) (lf 9150611973642008690728)) (node (node (lf 12416589993) (lf 792711602964168718) (lf 12416589993) (lf 12416589993)) (node (lf 1794139) (lf 129757271130206) (lf 1794139) (lf 1794139)) (lf 1153060609606910172) (lf 8855446078252865290324)) (node (node (lf 132503030849705) (lf 84667764260884) (lf 132503030849705) (lf 132503030849705)) (lf 140752589652128) (lf 3227941) (lf 98416625745946))) (node (node (node (lf 2080579607) (lf 78066667864076) (lf 2080579607) (lf 2080579607)) (node (lf 12953575583) (lf 10737975328) (lf 12953575583) (lf 12953575583)) (lf 130307497500845) (lf 8855139800492854706200)) (node (node (lf 105014166282383) (lf 990888681219162124) (lf 105014166282383) (lf 105014166282383)) (node (lf 7315497029) (lf 8191345257408394657840) (lf 7315497029) (lf 7315497029)) (lf 2056371) (lf 8855337969871575646252)) (node (node (lf 368677) (lf 8117288046444081840142) (lf 368677) (lf 368677)) (lf 51133398294557) (lf 70927023808577) (lf 98415820259340)) (node (node (lf 93091568007182266614972436) (lf 96762392346644) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 134156258181349) (lf 3178813) (lf 87966299349024))) (node (node (node (lf 50031738707987) (lf 2416082956) (lf 50031738707987) (lf 50031738707987)) (node (lf 106115288670369) (lf 96762392346660) (lf 106115288670369) (lf 106115288670369)) (lf 9372026984762366017742) (lf 6862999529118679597084)) (node (node (lf 106113677910169) (lf 999907975236206604) (lf 106113677910169) (lf 106113677910169)) (node (lf 6375989263) (lf 17180917828) (lf 6375989263) (lf 6375989263)) (lf 2040055) (lf 8265006135112823734324)) (node (node (lf 1441965) (lf 8560081961807954444302) (lf 1441965) (lf 1441965)) (lf 9298167940976811344028) (lf 9482761497348356702400) (lf 122057803939852)) (node (node (lf 1466535) (lf 140746078945300) (lf 1466535) (lf 1466535)) (lf 66527500755045) (lf 3293511) (lf 130853897093156)))) (node (node (node (node (lf 3154239495) (lf 655411) (lf 3154239495) (lf 3154239495)) (node (lf 1531963) (lf 10335322138) (lf 1531963) (lf 1531963)) (lf 8855486620552901755048) (lf 3309923)) (node (node (lf 1946378253) (lf 1044919782924828684) (lf 1946378253) (lf 1946378253)) (node (lf 126457663258823) (lf 15972810788) (lf 126457663258823) (lf 126457663258823)) (lf 62129454063665) (lf 9298275991627431346204)) (node (node (lf 11745435815) (lf 1071977664975962124) (lf 11745435815) (lf 11745435815)) (node (lf 51132995510293) (lf 17180917840) (lf 51132995510293) (lf 51132995510293)) (lf 2072701) (lf 9372026958916594040896)) (node (node (lf 1071961176664227982) (lf 122055320911886) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 70925010329681) (lf 3277077) (lf 12012781588))) (node (node (node (lf 3288604685) (lf 15839158380) (lf 3288604685) (lf 3288604685)) (node (lf 4362510365) (lf 9445804907121590779930) (lf 4362510365) (lf 4362510365)) (lf 68726792478821) (lf 3391859)) (node (node (lf 14765236378) (lf 5369004044) (lf 14765236378) (lf 14765236378)) (node (lf 1794253) (lf 11811815472) (lf 1794253) (lf 1794253)) (lf 111830139851395718072385586) (lf 6862999537914772619308)) (node (node (lf 7181131821) (lf 990869989521260558) (lf 7181131821) (lf 7181131821)) (node (lf 8255168603) (lf 8781650099156684619868) (lf 8255168603) (lf 8255168603)) (lf 141304358887647) (lf 9372026976508780085344)) (node (node (lf 1080969475564880040) (lf 1071941381091704852) (lf 1080969475564880040) (lf 1080969475564880040)) (lf 1876069) (lf 3424553) (lf 98416626008090))) (node (node (node (lf 14429659287) (lf 792711602964119564) (lf 14429659287) (lf 14429659287)) (node (lf 17114325179) (lf 990879885126402080) (lf 17114325179) (lf 17114325179)) (lf 9298240007368015970476) (lf 7379454319987958022172)) (node (node (lf 105014032031887) (lf 1071953475719790604) (lf 105014032031887) (lf 105014032031887)) (node (lf 7315496973) (lf 999907975236206660) (lf 7315496973) (lf 7315496973)) (lf 9224480056518695862450) (lf 9298113870836938735660)) (node (node (lf 892973) (lf 792711602964299790) (lf 892973) (lf 892973)) (lf 105180088500219139439820828) (lf 70926889590897) (lf 7986118668)) (node (node (lf 16376045746) (lf 1044931877552914452) (lf 16376045746) (lf 16376045746)) (lf 131407277777123) (lf 3326269) (lf 1071944679626792992))) (node (node (node (lf 10404369013426366930962) (lf 5368872972) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 1153027620231119024) (lf 108856349327396) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 62129856946281) (lf 9297969746852769595420)) (node (node (lf 123708011454621) (lf 1153030364848504844) (lf 123708011454621) (lf 123708011454621)) (node (lf 13893165199) (lf 999907975236288582) (lf 13893165199) (lf 13893165199)) (lf 2039929) (lf 8855392017465150701620)) (node (node (lf 7449485359) (lf 78070694838286) (lf 7449485359) (lf 7449485359)) (lf 69825498701915) (lf 3293443) (lf 130853897093132)) (node (node (lf 1368215) (lf 1044956066809085972) (lf 1368215) (lf 1368215)) (lf 66527500754985) (lf 3293515) (lf 891809487940640816))))) (node (node (node (node (node (lf 286739) (lf 999897535378866224) (lf 286739) (lf 286739)) (node (lf 3825541145) (lf 84666959036442) (lf 3825541145) (lf 3825541145)) (lf 66527500738601) (lf 3293521)) (node (node (lf 102265185861787) (lf 130849265844236) (lf 102265185861787) (lf 102265185861787)) (node (lf 581699) (lf 655396) (lf 581699) (lf 581699)) (lf 62129856913489) (lf 7822320292945868685340)) (node (node (lf 1008911880453062808) (lf 129749620490252) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 62128917192777) (lf 127556637229126) (lf 62128917192777) (lf 62128917192777)) (lf 1121531563521933496) (lf 8265006138411358617658)) (node (node (lf 7449468943) (lf 891790796914212878) (lf 7449468943) (lf 7449468943)) (lf 105785658228184424664121374) (lf 3195149) (lf 135799215652878))) (node (node (node (lf 11678236815) (lf 122052099571763) (lf 11678236815) (lf 11678236815)) (node (lf 137451705688242) (lf 990876586591518746) (lf 137451705688242) (lf 137451705688242)) (lf 7449976939) (lf 3309933)) (node (node (lf 51129505521685) (lf 87965493886988) (lf 51129505521685) (lf 51129505521685)) (node (lf 57729259987013) (lf 1153049056546455588) (lf 57729259987013) (lf 57729259987013)) (lf 141303419363561) (lf 9372026940224896368670)) (node (node (lf 57727112241189) (lf 1062977062656868364) (lf 57727112241189) (lf 57727112241189)) (node (lf 1761367) (lf 1071978764487606352) (lf 1761367) (lf 1761367)) (lf 141304224768237) (lf 9371900862525073948744)) (node (node (lf 4362477609) (lf 8707908115977032499214) (lf 4362477609) (lf 4362477609)) (lf 123710025212065) (lf 3162395) (lf 5369126932))) (node (node (node (lf 1812111379) (lf 1044957166320730163) (lf 1812111379) (lf 1812111379)) (node (lf 8388976669) (lf 792721499911225376) (lf 8388976669) (lf 8388976669)) (lf 110016824868412175078228012) (lf 3473785)) (node (node (lf 52228882915343) (lf 129749620129804) (lf 52228882915343) (lf 52228882915343)) (node (lf 128657491869900) (lf 1071953475720052784) (lf 128657491869900) (lf 128657491869900)) (lf 2007219) (lf 7084387488397454164012)) (node (node (lf 1342130966965354530) (lf 693632413309550606) (lf 1342130966965354530) (lf 1342130966965354530)) (lf 14967087323) (lf 9445881521099733975230) (lf 135800423866400)) (node (node (lf 417827) (lf 1062937480237678612) (lf 417827) (lf 417827)) (lf 59930162274341) (lf 3244331) (lf 1112516661644951578))) (node (node (node (lf 1261038684137005078) (lf 990869989521211404) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 4362477601) (lf 122056528871456) (lf 4362477601) (lf 4362477601)) (lf 69826572574767) (lf 7895981168451274506268)) (node (node (lf 8191210140077751713934) (lf 122052099473420) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 6376005711) (lf 129749620490308) (lf 6376005711) (lf 6376005711)) (lf 16712114389) (lf 8855301942174068244526)) (node (node (lf 3288702989) (lf 1062927584633061390) (lf 3288702989) (lf 3288702989)) (lf 139103053766813) (lf 141304358969537) (lf 12013043724)) (node (node (lf 93696104730989123072213014) (lf 13288128532) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 131407143526599) (lf 3195205) (lf 12013142052)))) (node (node (node (node (lf 9666409167489918418951) (lf 16576544836) (lf 9666409167489918418951) (lf 9666409167489918418951)) (node (lf 12416622745) (lf 7305703371390492999706) (lf 12416622745) (lf 12416622745)) (lf 62129453998121) (lf 3490139)) (node (node (lf 119859250970779) (lf 792718200033984524) (lf 119859250970779) (lf 119859250970779)) (node (lf 11953940561512800755778) (lf 129749620490276) (lf 11953940561512800755778) (lf 11953940561512800755778)) (lf 62129856716849) (lf 9150485866255372320796)) (node (node (lf 10773132750418941878306) (lf 14898937868) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 1728595) (lf 8781650087062056714310) (lf 1728595) (lf 1728595)) (lf 16980599003) (lf 9298239979323086733370)) (node (node (lf 105015240155279) (lf 990869989521752078) (lf 105015240155279) (lf 105015240155279)) (lf 9371954918371161194702) (lf 3326221) (lf 98415820701710))) (node (node (node (lf 113261375897743) (lf 130849266335795) (lf 113261375897743) (lf 113261375897743)) (node (lf 4362559517) (lf 1153006175592775706) (lf 4362559517) (lf 4362559517)) (lf 876643) (lf 3244399)) (node (node (lf 1946329101) (lf 990879885126008844) (lf 1946329101) (lf 1946329101)) (node (lf 15570903238) (lf 11811717168) (lf 15570903238) (lf 15570903238)) (lf 132507057856689) (lf 8855337967672552390696)) (node (node (lf 11879653543) (lf 1153052355081388044) (lf 11879653543) (lf 11879653543)) (node (lf 1108007568553951430) (lf 1071986461069115472) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 141304224653533) (lf 9150611991234194735176)) (node (node (lf 106114751783085) (lf 84664811470868) (lf 106114751783085) (lf 106114751783085)) (lf 123709958095008) (lf 3293467) (lf 2023444))) (node (node (node (lf 10182836931263069331474) (lf 1071984266676387944) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 4362592303) (lf 8560081971703559094304) (lf 4362592303) (lf 4362592303)) (lf 139104127639725) (lf 3383707)) (node (node (lf 122606352326811) (lf 891809487940616204) (lf 122606352326811) (lf 122606352326811)) (node (lf 7315529805) (lf 129754184122416) (lf 7315529805) (lf 7315529805)) (lf 2023603) (lf 9298023798844391161900)) (node (node (lf 401453) (lf 720654010268516366) (lf 401453) (lf 401453)) (lf 14967070875) (lf 70927023841401) (lf 135804584968243)) (node (node (lf 3557072917) (lf 294932) (lf 3557072917) (lf 3557072917)) (lf 129757943210210) (lf 3359023) (lf 87964353069088))) (node (node (node (lf 1269787) (lf 1071934784021839884) (lf 1269787) (lf 1269787)) (node (lf 96718788228421268019740704) (lf 140748226822176) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 110621361578709332299202606) (lf 9371720694350722990108)) (node (node (lf 88521357631641) (lf 108857020432396) (lf 88521357631641) (lf 88521357631641)) (node (lf 7449731143) (lf 15570108484) (lf 7449731143) (lf 7449731143)) (lf 16443416757) (lf 8264979113515059462196)) (node (node (lf 7315234853) (lf 96766553096206) (lf 7315234853) (lf 7315234853)) (lf 139103053652125) (lf 9482770506747171700928) (lf 16576544780)) (node (node (lf 1515671) (lf 127550328799252) (lf 1515671) (lf 1515671)) (lf 9076870067985174806694) (lf 3342661) (lf 122057803939876)))) (node (node (node (node (lf 13423149208) (lf 108857020432435) (lf 13423149208) (lf 13423149208)) (node (lf 16711622825) (lf 8560081968405024210970) (lf 16711622825) (lf 16711622825)) (lf 136904835899593) (lf 3277151)) (node (node (lf 15944730714125) (lf 10334978060) (lf 15944730714125) (lf 15944730714125)) (node (lf 98530627489893313900199942) (lf 14898937892) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 70926084186193) (lf 9150666010240467468316)) (node (node (lf 1368103) (lf 17180917772) (lf 1368103) (lf 1368103)) (node (lf 14430150867) (lf 15570108496) (lf 14430150867) (lf 14430150867)) (lf 17114816699) (lf 9371954901322555981888)) (node (node (lf 1071961176731410598) (lf 1071934784022380558) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 53332690051153) (lf 3391763) (lf 12013649934))) (node (node (node (lf 3288604687) (lf 16577691740) (lf 3288604687) (lf 3288604687)) (node (lf 8389091381) (lf 130852219371546) (lf 8389091381) (lf 8389091381)) (lf 16846266603) (lf 3342703)) (node (node (lf 121506840682651) (lf 96760244764684) (lf 121506840682651) (lf 121506840682651)) (node (lf 876635) (lf 108863462883376) (lf 876635) (lf 876635)) (lf 1153054011597586608) (lf 9150666016837537234984)) (node (node (lf 128105521225897) (lf 78069889138702) (lf 128105521225897) (lf 128105521225897)) (node (lf 6376104027) (lf 130856782774366) (lf 6376104027) (lf 6376104027)) (lf 1153060609204256988) (lf 9298167936022699835476)) (node (node (lf 132504104607919) (lf 10334978068) (lf 132504104607919) (lf 132504104607919)) (lf 106993846205060452603936802) (lf 3309861) (lf 135800021090330))) (node (node (node (lf 5838675991) (lf 693632409685573644) (lf 5838675991) (lf 5838675991)) (node (lf 17114341567) (lf 891800692518862880) (lf 17114341567) (lf 17114341567)) (lf 9298240007368016167116) (lf 6346391615862070296604)) (node (node (lf 122606352326799) (lf 999895880608120844) (lf 122606352326799) (lf 122606352326799)) (node (lf 5167947789) (lf 8560289146082511536176) (lf 5167947789) (lf 5167947789)) (lf 1859795) (lf 9150485875051465343020)) (node (node (lf 3020201997) (lf 8191075022739054264334) (lf 3020201997) (lf 3020201997)) (lf 68725718605853) (lf 70927023743073) (lf 78073311641612)) (node (node (lf 12349513906) (lf 11811553300) (lf 12349513906) (lf 12349513906)) (lf 1892455) (lf 3244349) (lf 12013797408))) (node (node (node (lf 10404224882845128286226) (lf 96760244633612) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 141300197695665) (lf 11811553316) (lf 141300197695665) (lf 141300197695665)) (lf 8855513644349823500462) (lf 7379508363183486566428)) (node (node (lf 123705863954585) (lf 1044943972181000204) (lf 123705863954585) (lf 123705863954585)) (node (lf 7449731087) (lf 1071977664975962180) (lf 7449731087) (lf 7449731087)) (lf 2089207) (lf 8855301945472603127860)) (node (node (lf 1933485) (lf 8707655914397899292686) (lf 1933485) (lf 1933485)) (lf 9298167940976811278492) (lf 3162371) (lf 135804584968204)) (node (node (lf 1466519) (lf 14764703764) (lf 1466519) (lf 1466519)) (lf 57731273498665) (lf 3162443) (lf 135805658841124)))) (node (node (node (node (lf 3154370575) (lf 1466448) (lf 3154370575) (lf 3154370575)) (node (lf 516155) (lf 999883785980379162) (lf 516155) (lf 516155)) (lf 9150634525732254580904) (lf 3309929)) (node (node (lf 51129237069837) (lf 1071941381091704844) (lf 51129237069837) (lf 51129237069837)) (node (lf 126458200129735) (lf 17180917796) (lf 126458200129735) (lf 126458200129735)) (lf 70926083956785) (lf 9372080982320913285148)) (node (node (lf 15503532199) (lf 1153042459476590604) (lf 15503532199) (lf 15503532199)) (node (lf 12544308438262509879316) (lf 999920069864292432) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 70926889492573) (lf 9372062987713613070400)) (node (node (lf 1450033) (lf 127552879132686) (lf 1450033) (lf 1450033)) (lf 53332689952801) (lf 3293461) (lf 16576184340))) (node (node (node (lf 5436088333) (lf 15972810803) (lf 5436088333) (lf 5436088333)) (node (lf 8389140533) (lf 87966299226144) (lf 8389140533) (lf 8389140533)) (lf 110016824881924623630630988) (lf 3506547)) (node (node (lf 14765260957) (lf 294924) (lf 14765260957) (lf 14765260957)) (node (lf 1925325) (lf 990888681219424304) (lf 1925325) (lf 1925325)) (lf 2023669) (lf 7084360466799689891884)) (node (node (lf 7181033507) (lf 1044913185855012878) (lf 7181033507) (lf 7181033507)) (node (lf 6376087579) (lf 8781695135152958406748) (lf 6376087579) (lf 6376087579)) (lf 141304358887615) (lf 9372063005305799114848)) (node (node (lf 1080969475564863656) (lf 87963346403348) (lf 1080969475564863656) (lf 1080969475564863656)) (lf 55531981545509) (lf 3457321) (lf 98416626106394))) (node (node (node (lf 14429708439) (lf 78069889089548) (lf 14429708439) (lf 14429708439)) (node (lf 12819226783) (lf 999887084515360800) (lf 12819226783) (lf 12819226783)) (lf 9298226494919463764140) (lf 6641602571436743295004)) (node (node (lf 122606218076303) (lf 108856349327372) (lf 122606218076303) (lf 122606218076303)) (node (lf 15906611405) (lf 655428) (lf 15906611405) (lf 15906611405)) (lf 8121131109) (lf 9371954890327439704108)) (node (node (lf 7315234829) (lf 78069889269774) (lf 7315234829) (lf 7315234829)) (lf 105181121531399715726917660) (lf 70926621089889) (lf 16576053260)) (node (node (lf 466995) (lf 5369266196) (lf 466995) (lf 466995)) (lf 128108608643271) (lf 3350935) (lf 1153009474127421472))) (node (node (node (lf 10404369013426501148690) (lf 163852) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 1153027620231119008) (lf 5369266212) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 70926084202605) (lf 9371756723147742019612)) (node (node (lf 864779649745649816) (lf 655372) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 16040845519) (lf 1044943972181082182) (lf 16040845519) (lf 16040845519)) (lf 13872496543863466164280) (lf 8855446060660679245876)) (node (node (lf 61026184060943) (lf 9530015758) (lf 61026184060943) (lf 61026184060943)) (lf 53332690034719) (lf 3318163) (lf 135805658841100)) (node (node (lf 9076653869361316282518) (lf 1153052355081388052) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 66528037642341) (lf 3342667) (lf 96762392371248))))) (node (node (node (node (node (lf 1161964990027153414) (lf 1071955129416925232) (lf 1161964990027153414) (lf 1161964990027153414)) (node (lf 8120639529) (lf 84667764342810) (lf 8120639529) (lf 8120639529)) (lf 57731139051561) (lf 3490133)) (node (node (lf 119857371906203) (lf 140746078453772) (lf 119857371906203) (lf 119857371906203)) (node (lf 811075) (lf 120952453726244) (lf 811075) (lf 811075)) (lf 62129856913457) (lf 8265042150715703230492)) (node (node (lf 303139) (lf 130849266335756) (lf 303139) (lf 303139)) (node (lf 7583965257) (lf 129755660517446) (lf 7583965257) (lf 7583965257)) (lf 8523833435) (lf 8855301948771138011194)) (node (node (lf 91277957943850287122137102) (lf 108861181181966) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 105785658228184424395685918) (lf 3244301) (lf 806232303759261710))) (node (node (node (lf 13825720463) (lf 122057803939920) (lf 13825720463) (lf 13825720463)) (node (lf 1126004372998078618) (lf 999883785980477466) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 893035) (lf 3342701)) (node (node (lf 2214830093) (lf 891800691847462924) (lf 2214830093) (lf 2214830093)) (node (lf 57729796874311) (lf 1153052355081388068) (lf 57729796874311) (lf 57729796874311)) (lf 132507192074417) (lf 6862963506918730334248)) (node (node (lf 57727649128485) (lf 1071984262045827084) (lf 57727649128485) (lf 57727649128485)) (node (lf 12618104422856248672278) (lf 1062977062656868432) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 141304224768221) (lf 8412724213885960978504)) (node (node (lf 7583703081) (lf 8781695092272004923406) (lf 7583703081) (lf 7583703081)) (lf 141302345490593) (lf 3195163) (lf 12013142036))) (node (node (node (lf 82814444134824463330082835) (lf 1044957171353976926) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11658630516849915559964) (lf 792721500716531744) (lf 11658630516849915559964) (lf 11658630516849915559964)) (lf 110016824881924623227781164) (lf 3187075)) (node (node (lf 88521357615255) (lf 130849265975308) (lf 88521357615255) (lf 88521357615255)) (node (lf 1679437) (lf 120958090969136) (lf 1679437) (lf 1679437)) (lf 2056439) (lf 7379535393577343860780)) (node (node (lf 1342130966965370914) (lf 84671925010446) (lf 1342130966965370914) (lf 1342130966965370914)) (lf 14832853203) (lf 9445881518900173848766) (lf 16576544819)) (node (node (lf 417811) (lf 1071944679626637332) (lf 417811) (lf 417811)) (lf 64328208785445) (lf 3260715) (lf 1071941381091909658))) (node (node (node (lf 10805780631) (lf 999877188910170124) (lf 10805780631) (lf 10805780631)) (node (lf 8657575985) (lf 127554087092256) (lf 8657575985) (lf 8657575985)) (lf 110621361578709332567834702) (lf 8264916049926136627228)) (node (node (lf 1318945) (lf 127550328700940) (lf 1318945) (lf 1318945)) (node (lf 7449747535) (lf 130849266335812) (lf 7449747535) (lf 7449747535)) (lf 16712114357) (lf 8855392014166615818286)) (node (node (lf 7315267629) (lf 792711604306575374) (lf 7315267629) (lf 7315267629)) (lf 139103322218709) (lf 141304224751809) (lf 5369126924)) (node (node (lf 1515699) (lf 655380) (lf 1515699) (lf 1515699)) (lf 9076870068535266394310) (lf 3227973) (lf 16576544804)))) (node (node (node (node (lf 1384601) (lf 2023492) (lf 1384601) (lf 1384601)) (node (lf 16711622837) (lf 792718202181648410) (lf 16711622837) (lf 16711622837)) (lf 66527500509225) (lf 3178845)) (node (node (lf 1286173) (lf 84666958954508) (lf 1286173) (lf 1286173)) (node (lf 11953940565911115702338) (lf 130849266335780) (lf 11953940565911115702338) (lf 11953940565911115702338)) (lf 70926084186217) (lf 8265096193911231774748)) (node (node (lf 10773348923201055662114) (lf 15570108428) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 5839167571) (lf 8707908146763358076998) (lf 5839167571) (lf 5839167571)) (lf 16980598971) (lf 8855446067257749012544)) (node (node (lf 131404458762415) (lf 999877188910710798) (lf 131404458762415) (lf 131404458762415)) (lf 8265145767599913156766) (lf 3162383) (lf 78070694699022))) (node (node (node (lf 2214715405) (lf 140746078945331) (lf 2214715405) (lf 2214715405)) (node (lf 8389140539) (lf 120956614574106) (lf 8389140539) (lf 8389140539)) (lf 1007723) (lf 3260783)) (node (node (lf 51129237020685) (lf 999887084514967564) (lf 51129237020685) (lf 51129237020685)) (node (lf 630851) (lf 999895880608284720) (lf 630851) (lf 630851)) (lf 141303419347121) (lf 9150485872852442087464)) (node (node (lf 128104984289447) (lf 693632409685622798) (lf 128104984289447) (lf 128104984289447)) (node (lf 1108007568553951382) (lf 127558113624156) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 139104664527069) (lf 9150620998433449492552)) (node (node (lf 132503030849709) (lf 792718200033984532) (lf 132503030849709) (lf 132503030849709)) (lf 1153045214564941984) (lf 3326235) (lf 127555362160660))) (node (node (node (lf 10182981059645553156114) (lf 1112519965414375528) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 12953575611) (lf 8781442900588476366880) (lf 12953575611) (lf 12953575611)) (lf 132507057823917) (lf 1144046255204073539)) (node (node (lf 88521357582479) (lf 96762392346636) (lf 88521357582479) (lf 88521357582479)) (node (lf 5436448781) (lf 130853695766576) (lf 5436448781) (lf 5436448781)) (lf 2056419) (lf 8412616112101741101100)) (node (node (lf 3288702989) (lf 720654011073822734) (lf 3288702989) (lf 3288702989)) (lf 1810525) (lf 70927023808625) (lf 135805658841139)) (node (node (lf 7852171301) (lf 96761587040276) (lf 7852171301) (lf 7852171301)) (lf 134155989721314) (lf 3391797) (lf 792721498770374688))) (node (node (node (lf 50031738724379) (lf 1152999578522468364) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115691323553) (lf 8781641058972081029152) (lf 106115691323553) (lf 106115691323553)) (lf 110621361574202983892762670) (lf 6641611578635998052380)) (node (node (lf 106113677910173) (lf 13288128524) (lf 106113677910173) (lf 106113677910173)) (node (lf 5302181903) (lf 15838576708) (lf 5302181903) (lf 5302181903)) (lf 991351) (lf 8855274923874838855732)) (node (node (lf 59926403915789) (lf 8117360104038119899150) (lf 59926403915789) (lf 59926403915789)) (lf 9298167940976811344076) (lf 9482770506746634698944) (lf 1466380)) (node (node (lf 2023609) (lf 129749620490260) (lf 2023609) (lf 2023609)) (lf 1908841) (lf 3162439) (lf 135804584968228)))) (node (node (node (node (lf 1207006484530167821) (lf 13289021510) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 16711622809) (lf 891797393312874522) (lf 16711622809) (lf 16711622809)) (lf 136904835899561) (lf 3318163)) (node (node (lf 1946378261) (lf 990876586591076364) (lf 1946378261) (lf 1946378261)) (node (lf 98531217785703672605851654) (lf 15570108452) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 62129722499121) (lf 9298239962830412316700)) (node (node (lf 3154452519) (lf 999920069864292364) (lf 3154452519) (lf 3154452519)) (node (lf 14698602707) (lf 15838576720) (lf 14698602707) (lf 14698602707)) (lf 16846250171) (lf 9150666030031676768320)) (node (node (lf 1071953480082833550) (lf 1152999578523009038) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 70925010329693) (lf 3178773) (lf 84665818103828))) (node (node (node (lf 5436088335) (lf 15570722920) (lf 5436088335) (lf 5436088335)) (node (lf 3959791645) (lf 8781641055673546145818) (lf 3959791645) (lf 3959791645)) (lf 1126030764565946594) (lf 3482023)) (node (node (lf 10738704538) (lf 4563697676) (lf 10738704538) (lf 10738704538)) (node (lf 12175328519692063703106) (lf 8191246178216592326704) (lf 12175328519692063703106) (lf 12175328519692063703106)) (lf 1007667) (lf 9372026945722454507560)) (node (node (lf 15637815465) (lf 78070694445070) (lf 15637815465) (lf 15637815465)) (node (lf 6241869851) (lf 129757942218856) (lf 6241869851) (lf 6241869851)) (lf 70927023726687) (lf 9150666047623862812768)) (node (node (lf 864788446912544936) (lf 990876586591076372) (lf 864788446912544936) (lf 864788446912544936)) (lf 15504023779) (lf 3326245) (lf 792718200235491354))) (node (node (node (lf 5838659603) (lf 720654007852449804) (lf 5838659603) (lf 5838659603)) (node (lf 12819325103) (lf 108862389141536) (lf 12819325103) (lf 12819325103)) (lf 9298240007368016167084) (lf 8855148809891132719132)) (node (node (lf 122608365609119) (lf 1044931877552914444) (lf 122608365609119) (lf 122608365609119)) (node (lf 7315628109) (lf 8781650074967428808752) (lf 7315628109) (lf 7315628109)) (lf 1859763) (lf 9298059827641410191404)) (node (node (lf 7315234853) (lf 8560009904213916385294) (lf 7315234853) (lf 7315234853)) (lf 53332555767837) (lf 70927023743041) (lf 3422715916)) (node (node (lf 134152768102578) (lf 990888681219162132) (lf 134152768102578) (lf 134152768102578)) (lf 61029942616135) (lf 3277117) (lf 990879885126164512))) (node (node (node (lf 10404368998033204142098) (lf 4563566604) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 141300197630113) (lf 990888681219162148) (lf 141300197630113) (lf 141300197630113)) (lf 9372026984762097385646) (lf 8264952078723155656732)) (node (node (lf 123708011454623) (lf 1062958370958917644) (lf 123708011454623) (lf 123708011454623)) (node (lf 14966972615) (lf 13288210502) (lf 14966972615) (lf 14966972615)) (lf 2023655) (lf 8412616116499787612212)) (node (node (lf 1433647) (lf 8781442890692871716878) (lf 1433647) (lf 1433647)) (lf 9298154428528259072156) (lf 3227907) (lf 127555362160652)) (node (node (lf 1564839) (lf 15838576660) (lf 1564839) (lf 1564839)) (lf 66528037642343) (lf 3195211) (lf 140746078707748)))) (node (node (node (node (lf 5301985295) (lf 2023504) (lf 5301985295) (lf 5301985295)) (node (lf 483355) (lf 891797393983979546) (lf 483355) (lf 483355)) (lf 9150666052579047833768) (lf 3178861)) (node (node (lf 6241361947) (lf 1153006175592333324) (lf 6241361947) (lf 6241361947)) (node (lf 126458200178887) (lf 999920069864292388) (lf 126458200178887) (lf 126458200178887)) (lf 132507192107241) (lf 8855446048566051340318)) (node (node (lf 15503581351) (lf 1044957166320730124) (lf 15503581351) (lf 15503581351)) (node (lf 14765695186) (lf 1071977664975962192) (lf 14765695186) (lf 14765695186)) (lf 8658067565) (lf 8412670170690432434248)) (node (node (lf 35737416622121) (lf 129751902421006) (lf 35737416622121) (lf 35737416622121)) (lf 70925010329633) (lf 3375385) (lf 96760446189588))) (node (node (node (lf 5436219405) (lf 999920069864292403) (lf 5436219405) (lf 5436219405)) (node (lf 3557138461) (lf 10737713184) (lf 3557138461) (lf 3557138461)) (lf 110016824881924623630630956) (lf 3539315)) (node (node (lf 1302559) (lf 120952453365772) (lf 1302559) (lf 1302559)) (node (lf 1794255) (lf 999895880608383024) (lf 1794255) (lf 1794255)) (lf 2056437) (lf 7379508371979579588652)) (node (node (lf 1342104577880981538) (lf 1152999578522517518) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 6107586587) (lf 9445804944504986124382) (lf 6107586587) (lf 6107586587)) (lf 140203773386943) (lf 9150666049822886068324)) (node (node (lf 1466419) (lf 87966299193364) (lf 1466419) (lf 1466419)) (lf 59930430971973) (lf 3522857) (lf 16577151002))) (node (node (node (lf 117658348617879) (lf 891790796242665484) (lf 117658348617879) (lf 117658348617879)) (node (lf 17114325167) (lf 1044923081460154400) (lf 17114325167) (lf 17114325167)) (lf 9298240007367613317292) (lf 6862963500321660567580)) (node (node (lf 122606218043535) (lf 5369266188) (lf 122606218043535) (lf 122606218043535)) (node (lf 15839494349) (lf 120952453726276) (lf 15839494349) (lf 15839494349)) (lf 7852433461) (lf 9298185928430976794668)) (node (node (lf 3288703013) (lf 78070694576142) (lf 3288703013) (lf 3288703013)) (lf 105181121517887267174711324) (lf 70926621089857) (lf 98416625664012)) (node (node (lf 516147) (lf 557076) (lf 516147) (lf 516147)) (lf 131407277777095) (lf 3440961) (lf 98418102239268))) (node (node (node (lf 102815008792731) (lf 120952453234700) (lf 102815008792731) (lf 102815008792731)) (node (lf 1153027620231053472) (lf 557092) (lf 1153027620231053472) (lf 1153027620231053472)) (lf 62129856946257) (lf 9297996768450533867548)) (node (node (lf 1008894837821505688) (lf 120952453726220) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 14966972559) (lf 1071965570347958342) (lf 14966972559) (lf 14966972559)) (lf 141303956283625) (lf 9298167918430513791028)) (node (node (lf 7449468967) (lf 990869989521653774) (lf 7449468967) (lf 7449468967)) (lf 69825498701911) (lf 3383707) (lf 78068748288014)) (node (node (lf 3825639465) (lf 87971265249306) (lf 3825639465) (lf 3825639465)) (lf 62129454227529) (lf 3178833) (lf 12013928496))))))
set_option maxRecDepth 524288 in
private def p18878 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2fce1d483748c330c0430c4bf1914e0a325f7c045012a2ae25f6c1550c8710ac083864297d70eec1464be9885616525f3c3e909aa0cba5f2c2ed177d04be06980cf171604bc13981ba97c70b7422a8be18a5e2eb41624bdf84ae181a5eec09515612f6e2e4859c97a30b445e84bd985f600a2316c2a517a517c6234862b0c5a170c2f88b5b00060a5a5ebc2dd17ab14b422a4bd387860a325e8c31b05152f2e5e58454979f096c28a8548979b0ae416084589797146c1af4bc9862a0cba5e3c431094611625e2c5ab056d2f0e19b807a97830cd41ad4b4f80d22d3a5dfc3c3054a0a341eb85e30bde0a5a5becb7d17650e3629d838c9767011404c8076844f14641134b978196022c112860709a212fc1908376971f00842c88140887710ec1af4b7d8b4a18f25b8c10702812dae2bc861e95ff2bfc0a04b0d88822dcc31e4aff8b9617f2326c2c308e5192e0ba81bc8c9309dc0814647826e06ea321c1850281190613b84a9037518fe057801689e30d34278463d86360a3a314c3370c37011403d45f3852e11a431985f28c3306440144617867a26aa309c3e102410f7e1ef829a8c1b04b409981fc8c170bec013453f85aa2daa208c283082113c617e853e87230bf41c8428b85060a2a147c283051d0a36141828c861f13c41874293850a0a4a14bc285052d074e0e081d2852b0a1414a460783962e5a2f0caff05c62c322eec2fd171d16fe2f085be801b190c00645db8bba176a2e5c5dd0b9516de2ee85b68b5f17742d745938bba164a2cac6490b290d0e30c83428bf7186430340478c96011a2e6c64d0b990ed630b83b48bb3185c2ec45778c8215da2f8c6410be115e632385788aeb191c2ba45f98c8e18a22fbc6470c2512ee31f84ba8beb18f425d43b58c360ed21a1c60d068517463058342856f17e415b45958bee0ada2c0c5fb056d15e62fa82b683cb17440f240478b2a011a006c5810019001e2bc80068af715ec00345778aee001a2bac575000d2dbe1698bb2968713cc5be421589e608525a0c4f716dd047627b811c8a8313d42a04229839608a22a4c4f50a91150e27a85428a0b13cc282454789ea151a318c4f716850f9e27b83e687d313dc1f443eb89ee0faa266c4f916810cb627c832c865f13e419741f3899a07ca20bc41716e118be23583850c5e185631886149357025402289ab002d2ef617c82c4975b0d245d64bbb85720afc1b84bb9831207f2319c6170c652ede29b846a976b09bc0c781ba97670a345d8cb7308812ebe09b80148c77079425d863b0ba12eb61a384da95ff2bfc17582ed16492eae09c81fc975317242d643ed8842107c1db83ec974f13fc2b945858c9216125a2c1cb1689184630886310bd12e6629184428b832e642e04227839609641134a019402029c04980ab112d280650080b3013e2222500c8ad01362802112c1cb04490cc627c8330974b040407f821104f52e8e280856c974301ec0028144973f00ec4834b9d8076253a310c6210c92180208dc11b03292e6e02785998c8216622d2c5a51733191c2f14b83868a2e0a57fcb0d15fe0bc457d4b0d85ce0b945864b8d91da00c44c2453f874e2e321c8c53f07212e5e2878224972b0e5c1ae4b9396da187a2ebc6310bad16362ee858c97230d141c84b8f868a14ec1d1839083e707cc26b83e88823104414645ab8c6216aa5c6c53b07212d2e5a584429717033c06981fc97130b6c00b8b4b0881189630b8624970f2c4c4cd80331219151627a85448447072c1114b8585aa0f0c5af4b83874a0dd22fec5fd056d2e062f2860084470964111450389e6140a5bfc6490c412d662798b5896fb085c5ac4b7b90b600f44b54ab9867a031403b4ab1808a01da2f2c6490bc926ae03b8933969a160a453c58d0bba17b2322c93313a600cc43a46398066294231bcac115720a8c55845cf82aa2a322d1c0b1112d13f627a85090a8113be45388a5054622a20ebc1c9041213a40eb4207840e13bc27e41198232168a0edc1c903b516f60e585ce89fb04ac27e85bd0c6e19122efc09b1355173e12782228aff15fc31c84ba8b43168432585ce8b77177c32185ba8c13134c0fe45a3840a04ac03285bd0c6e168a0fbc18b03f907660e481d8833319343044197832e07dc0cc4b798bd2166e318859a96ef0d2c04345358396089426381fc83ab07240ea45338a6a12fc2994b7589f2016c18a832e96e313cc271821487a7072c11143cd89e62dc2140c3cd09820f4a13fc28103d209fa30ec7150e76157c39e457d84ea09c40fe44118bd610442be861c96e7188c2f3c6410bcd0c8e0fb827a863f0c7c2618322823b04741f54215842a14125b8c2170a092dbe08f83b707d12db632385c096d70a0c2c185e305160c6400b808f06ed2da616983bf08812d9e2c48b658c6218425b1c28305a60f1414645c98afa17225b0c43105892d7e141828d02222d762f585b58c2e16d22e1c6490b8516462c885c296b710ac0bd814096b313842814b57824e0f0c087463b8c9618ea2f7c6470bdd2d56240844096a7109c2204b518b82191c2c1458f8c8e163a5a7c06703f92d3632385a48b4f169c2c8c6490b212d2e31286170b152d262c385b38c8216ca193c3c108810c3e187832688ef0bf423b4b4789ee04740fe4b4584b614541134b43823e0fb25a0c05b065d04be09a812f03f9) (ReplayFast.packedGroup 6 0x2e122ebc1c3038204dc0de8263107a1b040ac8c570b8e175c12380ad0f491b0609b81b90312063441e81bd038a070401e8c1d004e1d1436082770a5a1f3415e815918ae0eec2e285b302211b0609b81b9031a06240de81bf0e92070413e87dd041212240ac86c0983b070c0e082b90582116c30381d702b21aea3a2c1bf183a016461c80f30e8a15f260ec137037e0054150884b0e9309cc3a48b8a90971f5c5bc8798907b186441e47db905a00f43ed47f1838a070416a882d10961fc4154815516bd2c3616b8b0c97ef0cf45fb46c5812a1b125aac2dd183911b619b846c876b0b4c5aa4287850e0ed261cc25318710de6177837887cb0be41f2472d85aa1cb2608c2d3182100ae180802a8c7f0b6431f44f1819a13c25d8c2d317620a3262fc2c108b531760e181c518b710ac0a24c578856315a62cc58b085618ba62bc1c3038a05640a24c55869602d41ba4c5381ea0e3a624c15515fd2de60578bd116f231225e1c09d178531460e281c1078605ac0884bc3838e070c5e14c4f8066206a626c0cb04de0402625c58b0b6a11641dd87f1038a07040884b9b9736161a624c1c703820c6c0274c47838a07040864b5582c62d52622c2c905ce12143168c4397020c2a606c0a51819065612e81949883034c098441187ae104261fc2a316c530f62d985c4844f0cd41ae40c181220302041c083044d304e609828c98770cd46014b6f85062dba61cc0f30d79305610f842b182913a627481d88acf159c1098b58925724ac0ab88c8986f097c2a34c3596da2d340a1813f056a001403d4b4996920442273c09b015a26d2107c4e7041d30ce129827c841f083c2824c31841e139c0ec4c2f8bae16225c2c155170930b61d08914984b16240ac801698470b6c00b4c1b91fa00bc4c54c17931600c455d4bb3820e2d7a5d3c42716952d7627283cc8b4f031455c85a708112cce0fd8194961f041c5ad498384ce260a355c42b0d55119e10681d4805b18140168633056a119a583c63308d52b0e23486358b9618d21dbc3b707cd26962e48bec932704cc0968b8b0049260e290824892eb16b4317c5c9028911b610f809f00f5031e06380868417082c0ea4385804e00a405f81770c5d00b617d86050bfe18cc2fb8385070602fc192802d053e05dc1ea846c85770aec611496585ce0b245e88b81184924ce16a828a84a309440ca49258bd6189421e48d980ba0cba06ac0d50c15230e1a283a31835018e10080628e7f2c9c1518b0e8e630e6c59946bd842209f212cc25904490a56177829486630cc44ae8963077e2592198c33107860f144d2433193060f044c0423b8662305c197422d847608b432e822b0cc108b611d822d04661af2396c2d305922412366c2d5059e202a362c04500f624cc00b423b8cbe1aec11d86c48d972c1c57782a3162d1b0e2958ba6888f111c361815902a62312361c15b088f111c36686c304561b2a223c4470d8a08d435e4447845e08f435d443f887e0acc223472b855225f235ac03910b11ace45380168d63237c01c885c8d5f16cc2d446ad96ba044a354c5b508e7162c00b440f87922eb21f2c3e5053d103620688d910d600e4482440d881a2b0c0198974881b00fc205c0311325093646183c51249080e10189030592239a101c2d5059e2b8a0cfc24d033e045c101440980120bbc0104407806225ea1ffcae1018a25ea1fec3ff07f9101627b84f508e5100e15382a515b90ffe2018405081a0ffc359440588061ad4203873e8807102420784030d610ff61fe840b0e561014398440b8802102c39643fd8d5a1abc1fe86a8972f18042f28bd086f3002414b437386e60aec1bc4b4b85b62d2c00b438f816a2dda14ac00905290d361a680cd071d18a6314804f046a0d7a397c33717651ca6308835e8b77160c00b450d851618441ad445f972e021a22bc2c9051510ee213814484db10ec1474203840609b215ec457057a117a238c471023e0fa2285c34d011109b609585bb04d9064e285850d058900ae0c980d300551aae0bd814287bf0aac1ef44cb8ae215bc270821487f712f4265832080c7012403143f387f61abc35583f30d510fee397840507f61ca2397c72f07ea1cb22a2c43108b514262848544972b0cd45ca4c2b868a0bf41624c29872a0c2a23bc53b08ed309e1308548984b0e84244830a98470b0c22c4c2187460d621c6c22501190d6617e838c856f0adc5b28358983f13cc20c4c0785fe301a60ec52d07520dd416184548b6f09dc0de41e58b6e189a023c04703c9306e296836e821f041c0874c1987862d5c5ae828c982f0bdc14d44eb89d6076260acbc500f5304e5ae810e97d30bb45f440df9772037c0134b6b884e05445b5844098230f141474c0f884e0502606c2d106362f443088bc0981718b45ae8b5696df0efc5b745438b820a3228ac2d30515030602280c084b7145412d85429813098c0dd4c0781ba009a003c5ab000d2d561e28b5497570c642f3828a96ab10945aa413182622eaa602c33d18070bc42bc4bb9804e2ee40144bf197e2005a5dcc25d17712f061cc8bc08bf705dc0144341858a022c28b82248183030419e8076867f10ac0a0431d867e0d0418e85fb0be90f7e17c83de980317242bd4bbd88622ef25ffc59b0b112ff61f1829c97f7055400b4bf98a5a2d625fbc0c513552fd606a82ff004d)) (q (ReplayFast.packedGroup 6 0xd6a59ec177105516b619e8b6a81ff025c02280ff020a02fc13180770b5a16a42ec85990496013c28d8b3386320dca40cc17b0856041c57f474d8786052c3a641639032058c15082a905461dc43b7890f11de034e17d829b0c160f8c06980cf02622d3c00a4ab18b2a18aa0b1c16311a1125e1728c2882c7244424b82c902c60c0401481770fba22f20b1c4971226058c45e4a6f89a21522310c30b0c4210fa3bac7750ee62e2a425c2d3051a2dcc22245db8496176c2f6446d969a11b212ac2550a8d17d623f842510950d0e1a185f490970f144254a63843e316a51bc52314c5087610e813e9387140420c48518bd617245b84443884a110a249c3890761054624981509033206447e484b82da2ec20b1c42502c507e60fc8b32908b17ac312843e88cb0e6c232484398862d8a420c33d182920fe29d83a30ae120f61e2882082c70f140b18bb090630b8c1728ab6905f1664026482d82ee209240cc81911a120ae5b185eb0b922096213815716e105461df842702a22ec2410c4251761206e172839d0615206602088aa902b0bec3e3416782ce2e62401c15116a520060488ab08ffb05ec23547fb800a013a3eec163084e1f723fbc1cd04951f763fb87dc876b05ec0a883b48fef2e4c5b847f18c4a11123f5c33d178a0302052c0a506362f023f1c34b01110ed619f8b9307691f761e2816308810656305819517b11f6e3ed8903054a23b23edc2a9054623d23ecc0a7015a26fa1aec2d5013a0d743ebcb67002d1f4e0aa87e486bb0cdc04e835c8f9f2a1c19f8b1e8f9b182c0678bb88f8f13dc27c829e8f83032404447b7813602cc51b47a5816602b44e1479f802e229c145479985aa026c10f8c59002d1e5e0c6879381a600922d2c747002913365e885a50e5d03565ec818d0312035417d874705560a6c14c801509ee133426c8b4e8f1f2a841e18b3c826b09cc09a81bc8f1720cc18d87aa8f132f44453863e8eff0f0c3a6c10718251d1e5ec818d0c160bec30c81370266004c14d829903e601745a34743948229bc19fc107067d19be16e845505860dba2e6c2b918bd078617384850615077e0aa8a8483bb055454541c782aa272a0e2c2e503870cf42bc4187866a10ac60140df85fe037a0a3c02701b22ee2006cc4f038e1e3c01f8c4f038e00343c4814903c2077c0e181c505aa077400b858b0b6a17240a3813f18ba16e42e6818683bb02b43bf41c78e9a206c0ee800d0292071c0e181c505aa19bc3a180170b16160c2e48b4d028a04fc62e82b502ee01ec012802901920c043e34743815a026c3a787968cdf00f4006814905aa19bc30c87db18ba17242c58017015a1e622e8c3bb08a907763a681dd0e8e077400681490e86174416a80b3002e162c2c185c9169a2f0c30c8c570f8d174616a85d1002e162c30c85c918ae210a3a1c2d510621d0c3a5c0b3002d1d0e06481c3038a162c2e4802502ee04fa0eec00d02920b5433781dd0166005c2c585c90c3231743ed41dd904200f43eb414783ba07840a3812b188d003662787430f1e00346278743007e1e2a3a1c74d0e851d2600b8c2f048d1d0e00687430e96071c0e182d517ea200c3a787b701360cf43a4807a8e9f02d40648b768e971d2c3a6c03f10351d2e3a1800d0e8f20043fe80b305aa1d1c3db8bc30e9316ac61247478192182c3fd82a316f21e7a3a1c743007e00ec3e946a985aa05843548b568e870034337c7cf007a1ff22e8c09b0f81160615c82c108b914a61278606899f12fc26783ce8973182c0f1829e896f2e2c01344658a6e18720f1c4f900ba07f20e0c4f7183d06fe33e867908ca19ba0a3c2d502d61aa4628400d989e1e4c30c81bf095a0034416882b18ae17142d98c510fc500360df84af095a11e462782d5107a0b9c00682fb05fe1d2430281470552070418587eb07361fda0a3c84510a220641cd82a30615003641e82e7007a12e40f181c7096e07840e181c505aa0a0c0138029017e05dc21581470b8a171c2e485c30bce15dc2d586050b0218ac234846b0e862fd4294834f0e8e0aa41eb830b001a0dec2e8809b00e91d1e422853710a11d0e0e181c50856051c2e1862b0b92162c14181c70b8a15dc25c81e3096e078416a87430fba1f641a785d702b20f5c00b800d013617423a2c5f90bfd175e1788bb68a5314a4154828b06160d441bd883e8a53210419a8844837f18642eb81bf05720b0417d82ff08b2116c1dd87470a5214b42a0874b0e8a20b23a5c2d50e9a18643f8474788b20eec16a8747105a20ac40a874b054a0a323a3c45907760b543a3874d8e960a3415482a310311d2e2f587498b92315a3a3c2d5108605640598c4b002d1d164158825105e056424185370dc11d0e30c874b007a1d120dfc1bf0e861d343a387488e9b1d0c01481770c32070c0e282d5105a1f4c215814702b2029c239474b85aa20b441087d302b2315c05484738b9211ca3a1c02902ee009c12e85d70c32071c0df82d5050600f43a582dd0f4a2fd406487490e9e1d343a182e7067a026c60a47a5807a070c0e282d505061f6c3ec842b02b2315c17382a9090a2bfc5b686c90666181c29f474b804e18640e381bf05aa0a0c3a28bf501921d243a7874b0e9a1d0c17380b3066a30523a4c027019e00a412e860d177209cc0de47458fb20aa442546c185f60ab20e0c1c50382) (ReplayFast.packedGroup 6 0x11a65b185e70c060b5420e8b18887f000c5fa85e105aa09b423e83c5152a10fc20e8844887f14dc13683c508fa109400182d50506180430285ff0b0a2dfc2f285950c66301400b83fd0a2a0ccc235808f0a360c640bb8029004a0ae40648377141110f64168a8e883b0e6c18542b7878a0efc552428f85aa18fc453863c83ef0f141df8aa282870cb402f406f8f921f2c0fe401f85e20ada001c06f003e000c3f38b1b0286123c58a414382ba0b5458680170b1618945a9400380de000c21f82a1175e019c03484a7026e2ed440f881d03fa07dc309406f887e0aa420e843f000600cc1ef8c1c80070a3c58c828305aa007c0ae828f087a000c212815d003e0b544c5806f088211f458d406f98c6187a001c42512be2a4417a847d030a110430f86270b1e2db42fc85790b1a303c0a185d7002e000c10d806f1512023c0108a07017e142a21ec469051f10f40ae82d5127a0f1463086230c4e16cc2f3858d051e005c01981070222012c49c493d806625822b8c5e90b360142234c42502ba007c1e28a9108fa11a44e5444388f611f4595441d806626721e8c3d1083910f601989a086bf2d941af42b78a3a109416a8283072e0cd461d82b70c3e0a2421e443f803e0b540ae8443077e0a342f585ed0c4a163400b8571006610fa2b8c3bf05aa2ccc056893e88870574221801f0a5626a449e89910ae2109c234443d884a11f421e443f815a10fc4f949fb816627ea21fc48f0a3e10fa5aec28d0bd618941368b291667123c5a94b05878a0efc54b4af7928a025449b45db817e01d22b8c491092a26a2221c15d0bb6110c00f85708bb7176c2218033108b147c16a88210bda163400b80ad139627c423e84e08bb7110c09b85da90432d8c54245db894e00cc21c851f0c96098c54289e716c602b40e685da8d1f09244d9464188fa10942344249813609222b8c033163513861e2884516c511a628f80ad1695092600b858b0bb216ec10f817718120922221c15d088511161e28b6a8887007c4d1898b1272147c24a80ad174d0ff623e844285f302b4059893a84db11f4410416f82ea06e200fcc65003e09b40b78a9705522a12136c01f18ca15c429582a9077e0be4254847905aa2c642128b6913ce2a143118469171209b42f38b11011e0a3c2228b3285f314ac15483bf04ee0a844b18a85103a207c13682f900ce01a41fe84cb0c1a14f41308b190202109423d864087fb0efc542826d103e207421c828104ee06f40dd83fd02ee07dc1e68b1918de1384212847b0c821a3a136c9e705aa0a0c1d383a916262c4463682f30c7e02bc18d826c85f30054099812d04ee0b5408286490996023c17c80171632162c212847b0c4a2da21aac96305462c12136c26d06a9269e1e28a9685f3098417c853b0532017419784d903c5258e58a82a515ed19060478b888ae3319400f899d0552262a198c4f309ea15c200fcc65003e11e4198815d00661f9c5b5452b80662c5200fcc650662057416a828300661f9c146852b074e0ea458885eb0b92109c1aa801f05e62094544452b85aa1f9c14685ed0b1a005c047827716ba0414080852b16221e244f3452b85aa1f9c14685ed0b1a005c04784390d1e14ac1e680ad0ae21e9c3d482610c1a192a198c15d05aa10e46328331051a17b42c680170c8202b449b464185aa10e46328331051a17ac2e485b518b2315c4b18641134d111628d84451896189a5aecb5d02091d2e3a5828c8d1f1a3c1b941f7976a07da5aec05902011a3e5ae8572860b1a44182868e98df0f140a482d505062c6421282f518da17ac1aa85c90f9d31b66088c6b96220c6c4f34c6784ee319a634cb1f0f1227c2633c4b1167a191a632c277096204dc21c864a98c72db45f643558bd6178c2f686250af216342228355002d19062138b71021e05dc091864098c3109423f844098bf16ec5114c1d93162e661518986961b02b44f3474b8bda16343a5482d878a2d8c2f585b50b921e7e41681bb0246043a2ddc21f013630d42dd45fb808a2102234c0af06362c3431f826d856a16245b285870bce0b4c136428786de0dd418c808f0f3d0426084828682c72e645668b9902c60b5455d8a75078a05bc60e82a105520a8c5658ab505f60f7c14d8acf07aa11fc17384250882187c2fc85fb08d130760b783c518b22d8c56785eb0602172460e4c5d807a292262cc47f1041315e2138b6e98532d8c2f6858d014e005a5cccb99162e30a45fa8b9902c60b540b48b1313ce315c1808027017e032430b8a2298af2a141da8b1898a3025460285ba989f27b451486171641312e2c68c47815a005a617c5ed0b1a1f6400b4c299732058c1ccc03b14b1089e1cc8226984b087c61a4b37966e0f0c54c41d7820a194c0eb80490cf10c7619b831c983f1d3c5074c1d905a00a23f1c0b50fc5305605a834b0f81300e057851d16952f1617581c29787041c60c47e7878a0efc54547e5904a272a214c7e50fce04c219dc429067615e25b9c2e716e5082610481fc97830f0c6094bb78bce2f4a5b7c49116dd2e6601f816296fb0cdc5be4b8585f60a6c0cacbd9023e06525bcc301105f03240134391874a0d141c8416382c623f2355c21f0d5503fe0228097039a01dc07f85a900c220ba5b9c42508d120f623f883c968f0e54308cbd10c222d1a5b5c42717612d1e19b831b0132))) (q (q (ReplayFast.packedGroup 6 0x92c1b58137175e0354256841f037a06e413b80f30312009c1f68b430b990dae1508514861b0554540425987de0aa441c424b84960354365424b854207cc39f40798166029c4a9407580ea01e40028145856a05120ffc9f70f122cc208bc00917c9032e08b80cb0a55045e4ce80cb8196269c08b41c796da2dc2065c1170196071c0ff878900662c420ffc03303bd071e01989e681971f2c08b8137095a0b5416e80cb02b200cc0568017150a162c2c385c90bce0a341dd8bed163210c422a851b13e62112065c7cb05ba045c09b84ad05aa071c01989cb03fe092c00b858b0b0e17242f38bed051a27c41dd843108aa146c34780b50195092e16e808f013626cc1a580cb079611441bb832109a2022c12c8b7681970d2c16e80ca83ff272c3d387a9038e04dc25682d5026a06e40ff83bb07920f2c1468bad0bd617b42e4858d002e023c04d89b3018e062c32189f083ff0b742568135057a06e40de852d04de1aca0e3c033038d045e08b81fe8467073433a41ff85aa24e40ff85ed0b1a05642ca41ff97a2266208bc7cb05aa092c1dd828d0bda16342f585c90b6a045c0e7c159188d045e1e583c907760b7409b84ad001a0b540ce87810f061e140ac8931175a005c047810f020e044411981ff039e051409f842d085e05dc08b81b9025611442dc83770afe0c34190424b905a12b416e8159026e0b5449c836b13f20e4c1d4898b12c22e1c4d180ad039a0b9400b858b0b0a1764300830b091226842188bb508aa142428d852f06d2092c0ed85570cf927e60ac82d5131625845c380ad039a005c2c385e705160c64337851b0a5e14b412481db1346251c1cd80b50ced0dae16e84ad05aa0d141d282870a3627e4124836b0196251a4fcc2d5068a0e9414383710a3602d4124894693e70d2c05a80ca90a307ac42849a9806600bc52f49a7806625660178a58927f12b415e8459178e06f40dc84330ace18c420c485183d2066a422c2d50492288a416c98b007a2542410c2d50faf02cc3eb85211729032e043808b01961f9e1128607086a11523e5c7cb088600cc58b47e5849e06ea3e5c443133d0d8629083608d672f1c15e819b16b2047c20c4627895a2f32221c44300060b540ae86270c321f2c35980a7002e161c2f387e705191f2e01e815d18ae110c0018a668c4f057422182d50c4e1f2c05380170b0e179c14683bf005e26423e5c03d0c4f0574221800305aa189c52f83bf0f3f30bc146462782ba110c00186268b2b0be400b45278066254223ec5270add110e221815d05aa11f401e80a7002e161c2f3882088fb000c52c8619000611f41e28c5914d511f60018a3e888711f40ae82d51852110c23ec47d02ba000c16a859488d312c45478469152116562ca8c2f16c5165623e8003147911f601e85948317062c23e459582ba04dc00184390b2a00cc4a48175094e2cf40dc46b394be11ec530435393660d4c4f5441f89ee13cc20f46278066315c4ab45958066252441e895888fb063c0fe4443805e00f44af443f8f4a1aca1dcc3b9058910f65ac850309ca0dda1fec789148108264f28641161507de0e4820882df179c5f5401f82ee0cfa001c003003e05bc5ec81f7000605bc01280c9003e0a8430c82d505062ebc0ae859507fa03cc323847d08f2109461d861f0b06110400b863f078a02744d6416f800605bc00f82b7854207cc0fbc62712c505be001819102ee007c16a828317ea03542c785e102ba165419a847d084a30ec2fe85830b9618fc3f282a313c9007e001816f0c32057400f82770f961e7c21e8427105a2dbc551401f82ba000c0fb8025019202fc0b7861917ea007c16a82b708860a3459f8a3b0bc60cf45a68bdd13f907de001817702de186400f884504ee1f2c0fb843d82ba05bc00186190f3e10f20fbc00302ba18640b7817705aa1e7c0fb828d0bd6172462b843e8f97000c30c816f08f205743cf87ca908b0b5415b828d0bd6172449f815d08f621120b7c85102de05c613b84b10c8d05be09b8851087205bc00f817108f2269a428c003003e26a40ae8177026e186421c885104ee192a428c9a7084e27cc4288b6293e72a9c23f8a909353007c23c84b102ba269e2138bb1078a2a7249fc825154d01be06480cf0b7601ba422c845154911ee21283bf08f62ec23cfc425003e0b542218277160a0a345d885eb08f211ec2da85c90f3e2a5a221c425056e31642218bb0914f16ec3de484b842e0fb2422cb63106f170419f443f904a2a8a00fc01f000610fc41b82a11073258c0f9c7970c320bec40a8bd90b4a0a6c0c481f3169d20de0ae843f003e000c30c82d50fce2d7221fc01f0006189c21f815d0006186424a801f0f9707dc5b5462785420aa428ac355107220dc17d85a500d21f3221fc01f084a05741368b6f134d0d4e19e8afe803f0d4c21f800307fa007c23ec00301aa186431343fd81aa2fd42c74353887e000c5fa861901aa17840ae878913f2147416a8283084a11f41fe8b4b0c3e188c2bc85e706a614523e4c3c5109510fe0018619087e05742cac00317ea03542c785950c4f2c642fcc2a31611165616a8283084a165458889e718a21d3c511459585aa0a0c1518b0113ca1d3c6288a208b1f2c4c1518b02891f191c079802488d3147c1fe443f800618640ae800317ea03542f0843f15362cd423484951631) (ReplayFast.packedGroup 6 0x2f3459b4115819e04520ecc74f0192009c08182bf07560e3404684bf0a1e2f3c10a856c814318640918bf500b60b541418025019202840ec830d1325076606482d505061dfc3ce87f50f6a077c3f740a1804a03245fa86190496081c4c9404b80fe02040f9879700b60b541418619002a012c0c483eb01421e5c033806903120dd45fa8619022a009c15f838d04960db208acbf50c320324011824b040e2ee2025c08117ea01fc0f9801500d21e5c02d86190052009415c82bf019203d4076811500960484050c1dd169e131426b83cd0141012e1db83e709aa13040ec832106e20d5c3c4804b06fe1e3a1abc357078627321abc7270d121c7c1ab89f486ff0b54141878900960f0c54f81df1411012e37b868900961c7a08ac2d50506092c08a836d969e081e42487c5109e077c3d84115833a045409083b707ce135426083cd0642081c1b889fb0f122cba186c77f0f361fcc3f681df0f65092e3e187af109a077c42341dd897a132427980a0810305640ee808100fe00f402d861914ce28fc0bb82d517a617ac2f685c90b1a005c056820d867e271a0eec61905aa016c03f808102ee077416a87d90413005c2c38bb71509067e5308a3d032720dc5e940a1879e0fca042c025002a06e40db84af187102060ac8085007a01fc02d808102460b54533877f147d0206040802517b201fc02d8619002a0164182806b03d6084410b83eb036e113c1f98a66810b01fc02d808502462a1416a877f16290216040802517b201fc02d8619002a0164182806b03d6084410b83eb036e113c1f98b14810301fc02d844314d2092c16a80a1002e161c2f3803d151a2f4c593407f80b6110c16a8619026e005403f8bf50f2e035403480670bc2067c0c483750a9202042568225083e0fb45a784d9098a135c19085030c6209dc20d81bd07761144146856f0bce0e4c1d480f501f2180c0c9878b010a1a1418587250e42118c3db4081810220ec5a7419f80fe2fd409b801501ce0fbc02d84430c32009406480f301ea03b40db8647029212b44fb82d50506083451980950cb61a1c3408731033e19c2103c65b0d1a1a2426e820680ff04dc00a805b08860b5430c830d02ee062403f84ad083e0dac17d83ed06fe05241b683ad007a1f644e5820913e10eb616a80a1002e162c2e4803d07590dfe0de85670b990db61b689c086d704dc256841f002a1864013805906d601ac14c884a86db1e24256841f031205dc16a82b905820bec1f68217188e162c2c385c90bce1d0c1468bf90ba101fe534836d007a01fa1b6c36d007a27ba1b6c2d50142005c2c585c916720cfc54c430d826e0054012830500b212b4035821101bd096600b803d01421e9a125c9ef007a2712106cb2d164628ac0efc42b18a1016e12582d50c32016c154820d02ee2a140ef8a5916320cfc4f380a108e5083602d82a907de2f644b1405b84960b5430c805b06aa2f640bb81dd007a299a0eec9ed14be2a2c59481dd0142082600b8b51067d03ae10b83b101d5064e3e9830c810313cc27b84bd09920f4203fc15d0b9d016e1508137002a092c12c805b05f6182c5ec829902ea056412e805900d6084410681bd096201fc05e82df0a66108406e838b1402082203fc24b00b6182c15082fb0532186409b801504b22f640ac817500b201ac10881bd0962083412e836d016e01fc0408193088d0db6249805900d60834108837f01ba0db21bfc32f16ea130c268853106e50dd62638608841308241b6c3d30459064e1b68193058a14c426084368413197404586610c0e08f4335405b84b20a8409b80150496016c0128305096230e406fc175036d016e12c86cb0542092c16a861902ee06240c6815d02ea016c06f84b104121f6400b858b0c4a1724412846884130a8c10485f881d72d0c28184e506dd037e09b80150c32107c1f681bd042e159c35e806b0ad213fc02c802705720afc1b78375064202dc268838c80b70a8412c81750d9605740c68137002a092c05e82df00b612c40da853307660dfc0f6820d01be008c2108c071402199c335866101d628da210c17501c20d04041844681bf02f40ba80de86ff092c02d84b104b214cc0da82a1017a05d40c68137002a0754035805901bf009c15f808707a6111a02dc2a1049602f412c81750d9605740c68189026e005430c841f07da06f410b86bd00d615a42b281f500b2016c06f80270b1e0afc0438a010cca199c1bf866c84b30a8409b80150496096417d860b05320dae02c84ad00d6084410b81bd0842112c22982c5062e0e2c197425984b204dc15084ad083e00541258619060a06241b583ed0292085c0358bf900b21734013436b84960b5430c817706d610be3ec80170b1617241d6cb19067e2a121b5c2a3007a295a12cc15904b10c36411828f0f4d096625682a1026e00541258259060b00940dd8059042201aa12cc2a1049602f409b84ad083e005416a861902ee06241f6821700d607d402c80df004e0eb415f80871402317c18f82a3060a2c0418d89e484970a8412c80030542092c1b58baf095a123c150800304960dac09b84ad083e2ebc03480d5061a1e5c5fa82d50c3205dc0c483ed169e072c26284d309ae140c2a4863104ee106c0de84510ade03d407c8085114e10b61518816861b0a8421683ef05520a940f9830c885b052400182a10c32)) (q (ReplayFast.packedGroup 6 0x2d7c0e688848103024c455407f859223f202ec889014621c202dcbd307861ab2007c05b0886003c02e815903fd01760ac805d0e9e003c02d84430c322ce402d8443001e0b54519809b043e1e642dd8017000a05dc2c18025169a176a037c4990839004615c807f1799003e0ac805d001e0204156860b17b205dc0648bf505aa0a0c30c801100de272c4f889eb020e10ac178835280df004430c805d00b6040a008c05d001e020415680110c162f640bb80c900b60b5430c806f03ba0b542dd89ad032626e2037c05b0f12182c5ec818902ee03243a382fb0f2e0b5430c84e7036a005c16e858b0b0e16142e485e70c020a3414583bb063201bc13981df05ce03c423c81af06160e4c08281e7058605be1b2845c81e30b9c16a80f1037901be17d88150f9a05bc037408182b2017402d86190102279c081c78916222a1458c874f020e1e645114081801e004404040f3804a03cc0dd408180ba003c16a808102ee040c02f85bb1369017e0c48137095a0aac3cb8bf50192009c15c82bf0582051c1c6860709a212fc22d8455065a076c0d6841500be08641ba41dd8b7626ea0ebc277075204120a1c09b016626da081c0810c3201745fa800f05561784256879700b6050c139813503ba009c07e8103057e075c05a838d028e0eac2928bcf174507760bb805b0f1212b416a86190192008c27380170b16161c2c285c90bce1804146828b07760c640da81df01e30774078820706ca19ba0eec10516aa0e4c0ee830a83bf16ec51a41dd89120cfc54e41b58b7628ba0a1c189095a1e5c5fa805b036a009c15f81d7071a13440a1837483af0b0415c84ad05aa139c00b85870bce0a341dd862700ff11540d680fd00fe040a0dac18902ee04dc3cb805b05aa186406780c9004601bc27380170b16161c2e485e7051a0eec0e08bb902df0cfc3f44081826e017400784ad0f2e016c16a8029004a06ec15c82c1017e033c064827301ee03bc0ea808102de07f4090841308aa146c0da82d5049226d20dac2d509ce005c2c385e70516075c1848651009219da0b7c4d9098a0c845dd87ab0f1220ca040c3fb03822eec1dd88350f5a2df43df405d8102056430c816f02ee017401e82d5085d01760ac800f00ba1d1c0ef419f89d613a415e405d80ba0bfc01380dd02de06240bb800f00b60b5430c819f03ba02dc0f982dd068a0a2c18c837107120ab414f83b907d1067e0b7817700b618640ee800f0556017417f802701ba05bc02d8619068a0b740bb82d5016e07cc146828b07760c6449f8377022b113416240838b822f4a02ec61900b6003c0b7818d022a1b04013817703ba0ab4533819f00ba06d425783b103ce020c1a580e1016e07b40ea822c83cf0b7416a82c508920a1a02ec61900b605dc533802703ba0b740c6818903ce0d2c15d80e11682017414f41e7804e016c16a8619058a10cc1f4829f00ba03841a0808f002e161c2f38bd3147d067e00782ad004e0b7430c82d500b605bc0bb819f031a06240d781ad03ce0b0c1a5834901c215240f681f509722d0422a83630a5a08520f3c2dd05aa0b141038433089a0e4c1f4829f00ba2f241bb808f002e161c2c285e70c022f4c0f08a42833f067c52f4147857e008c0464115895a003c155816f031a05dc02d82d50c32077408a82dd004e051c49f81bd07760f241e5828d0bc617b42c68017011e0b740fd8c3303da07bc0f380e1175a0d020fdc2dd0a5a116c21181fa828f05bc0d68115004e186402d817703ba003c52c84ad031a051c2a383b1040e0b0c1a5834701c202dc0f6820d042b2fe45368a6b08ca2992106c2dd08aa0dcc1e58320840f0b7416a82c5089a0a1a0a3c1ad004e186402d817703ba0b7425682ab0a5a051c161834908aa309c20a856c828f186402d817703ba14b416e84ad05aa0b1429f84230866112c31881c1083214040fd80170b0e179c145831906ee02dc3ea814683f72db40568b711379045630c805b02de05dc0c6800f004607ec0bb811503bb0b543d281dd002e162c2c385c90bce1d0c5e8820c83f70b5431383bb03e60a3208ac2bf057212b40bb82d5035a04541d8828717be023405b8bbb06320a2c0f9c5eb0bda17242c68017015a08344de411585820afc15c81150a5a11541bb83cb082a0c84537856c82df05640b7408180b602020b7cbd9001e05bc0efc137055905be5ec800f02de0ab20eec3fd137906de0e68bb282df016c014808105820ae416a84ad0376098c0b7803d0fb2005c2c585870bb2179c14683bb150a115428d87f713cd05be007802500520ae415f82c105fe12b40dd81b90142094c170805b05aa186452c816f03da09d407083b1036e1154303808b011e005c5358a6514da16142448601083906de15f82b905aa0eec228828d050e10fa0b7c25305820afc15c82d504fa045408e816f08aa0eec14685ed0b1a005c05685de82df146c12489fe823b036429a808a822b0b0415c82d5011e02f400b852d0b0e05bc22a40a184a607ec0f5812101c209f420984550c0e14b405e808a8103110c040844314d1020601e8b1680ff0da405d400f82b2003a025c02501e606da007c07f010207cc02d86190096047405081b303561b4c368800f07ee0fc436a84170d9d003e05081b1035606cc099805b08860b54141800f022a009c07e808f002e161c2f3828d0776) (q (ReplayFast.packedGroup 6 0x440918133025a1d1c09b87db00ba012c44289070efa1dec4908927113a01141648993169e2e2c5e9833d0362178c08380fd169a07145e0808f027601ea025c01f00220174007807f0095017609b80c9010a009a025c011026e1d1c007801f17ea1f6c06d85e30506012c2158023912a07144864011803e004401380c9017e00a40c4879717ea003c30c802300ba01ac44289070efa1dec4908927113a011426682c901462d3c19e8bd31236178c2f38b4d0c0601dc037808f03ae24b2035c02300ba00440148177001e01fc035405d856e007a011c00f0c32244c007807f0c32007c5fa80d50bc212b400880290312009c3cb800f050601741508baf083e01a4011405d8c32007c5fa80d50bc212b40088027019200a40c481770f2e003c141805d004604d40a4842b020e2bfc486833d1129008e06480cf096e008c3ba80a10eb1021616082bf05721e5c0648025011a0e34267850f0b0206bc22a404b8fb60a0c47689031202224c2158bc50bc62f4a011c7610ebe07f2008c00f0c32244c17d801f00220ab400a800f0fb60b845fa82830c32008c0c48025009602fc06480f501da052406e80db010a178c2158895017a0714440402385f6007c00882ad002a019c034800f057e1e5c1ba807f004603241c64023801e0bec00887db004600940bb806b82a601aa011c00f05f600443ed80db0bc6007c156801500d20b845fa82830c32008c3ba804b0292021421581c51129004600f8bf5001e12b40088189004a191c07981b9017e032407b80ef175e052415080d881bb0ac4164808110f603fc44940d9912a21f405ec4cd121a242c19e80fe802312b417d801f0f2e003c00882a1175e107c5a7842d0ed10046256800f0c320174008891280bb1d743b681c102a6041c164805c8023007c15f800f017a01fc00840bd8f2e032402f806900ce0dd41c6405f8192009402f8bae8023007c1708bf5001e0a0c00887590ee61d7c050c045012e2102008c4ad003e1e5c5a78011004604ba008c4ad003e0b04012801102ee0eec14685eb0b92054c19f40898786104200fc08302a6007a02cc543067d007e00f82a1001e0164014818906d623f4043c2a9121d016600780590102007c15082830c320b8415f82fb05fe13bc2c7808b01b2037408180890856041c0bb802315fe1fac19a8897017a021a02cc2dd003e0a8430c805905fe0d14014818906d60b14045843307d20a6a02cc01f054218640508029004e06241b5808b0b4a0a6414d805917cd028616e801f0542003c30c82bf05820bec0458137095a107c044801502ee06241f680eb0a5a11541dd80d901ba0284081c5f9120d037645d82a31171036643d82a310f10286083833f0b8a16cc049c1cd0221022e4b182a906a9022609b84ad060a0052035c83701b501760e683bb16bd007e007805d0c32007c0148177117a06b443e8bd11215007e007805d01020bfc00f806a81030b2416888fe80d7228443988bf181a230200fc619001e23f4489805d0102036c2f585c9003e003c02e82ff05f623f40408619020e244c170806b0116040a040c619001e0bfc48982c1057e0ae41708137095a0204050802502ee036444a80bd0112181c22a83bb01250366141810708562bfc19b833d122d028609b84ad0102186400782ff12260b0415f82b905c2008c18281bb002a02f4050808b112a047413a891510fa2594485408b820e24342158283067a17f42e58a6280bb0174164800f11f90176007805d1179020e00788bc80bb01741a5800f0c32020c014802702ee037406c808b0209036e5e9890e811718640078029122605dc19f80930b8a0eec2f3800f05160c643b782dd005206241b582ab026e24fc25681c10c3204545dc845506de10cc1d886311385021608382830ece21ec483876b11da2404481842b177e2f4c1e1877f07ae049400585eb0bc62d7c09481090b920cec2bc81d1067e0ce40c1863a81070bec041810700ba01ac0c682dd028e181c11284cf0fce06bc2c0406b801e009406d80d900d6048c5e087770ef21832035c2ad001e1864042801500d6085c18281eb089e0fac1f9890e81070174256813701020b740078619010605dc04983bb0fce051a041c02501b204dc25681bb0582020417f834b05ba003c30c8305002a028447e88ab122621f41a582dd121a0e74041828d07761dc43b787e708aa07dc2be81cd01160da448a84890df9020e2f386031036122448a87710ede15f202ec00f00ba22f401380bf005205dc007808305620acc1648893115221ec40080b797522dc2041c619001e00a40bb8027010602dc082c105121d06b62f585c9067e244a05bc345005204dc0c4800f0c320dac15584ad02ee0b7405b8093077624fc0d6811508a906b616e8423089a2dc41bb8bab0b89020e0c68177001e18640708059035a020a051c2e705ca2482048c4991259020e30c800f02ee020c47e809101260b9c1e189268107226c04180a2835b0a0c09b80150556178444a8107122610ac57f833d121902461418091020b0f0c0494091923e220c4588927008a024442041039122226c444889d1132224c1ce8c4481e3119c00a4093851a17040494081831a009412981ba80bb003c17f88fd05921864170828300ba0202051c33f1139020643e8913112a17ec486405d81020172049c107067e) (ReplayFast.packedGroup 6 0xade046881c85630aa45b7427d87821882039c073087509d601b885a84e709cc45f814b11a509ce0a7815514ed026604c888c84db2934560803d11ad098e01e894c84bb1f6c4734259915a23fc01b886484a700f401f8033129509364a8896d0082262a113c22711fd092e0ac85ba846f08dc2ad854d0d3108c612389a904610926007886903122602123c957135222c2122c86d006e22ca120c1b311cd08e627984f50ad508de34b869b0a9e1a72119c02f0c71050e0a1823310e2027c43f4233812e168a0a1c0ad028508c601b8902845b093c112422791a600e44324217842e0866358803f080d085e4658aab0066259a0c8c335072a064210ac2810d9d064605782cf05460c6c28640ff820e087c0c88247034203fc2ea420d8a2215020c3c28305a2061a103c30116c104fe2048591027d080637f822b0e2507fe374801d0d4507ee26581ba83cb0f4c12b87e48097012c0f2880283e707cc1188241047e19fa0f9c1f30ce6091437841f3847208dc33d41b185ba06c20f7c2cd18c1079e168861083bf0b2c24b41dd850a2fa20ecc2d116f9075e0a58b0e8093137c02440ed859e03b20e9c0d707210746168863c838b0bc41c2402d85e200b20e0c3d5064a14ec1ac82fd0c9906fe09382d10e9906e65568ac7063627520dbc8dd001221720d9c1b3049906d60d98aef078222da0d9c3bf07862312052c2d1014906c62968bf2835f133c22a4167884a0b5c2408166835b03341c741ab85ba230a0c8c21f186a174c123418d829620620c4c00f01950126100804903a5060e0b2816b14e1057604d80ad125d051e0a3815d0e22155c39e415d8aaa158c38e41478abe15742a7871482772aec4688133806625b2097c02904ba009a07ec5af0b962e82046c76f00661e54097876f007e0b2414180fd001e2fd404688050f7204cc0828807085631443d04133801e1dbc01f80fd011a04bc1648301005205dc0ac85bb0f7104be09787f9007e1d92097c00f0eca00cc3c6412d8bde0de2090c1270e99047621882dd1855045610f86ba82230e042354109801e058a046c1cb011904160a781550fbd03f607e8041007e1d8a081c23d045e1bba07ec10301fa00dc01987628207003c3ff40ff8b66043207bcb5f0bd6172407b40fd8f0e00f43a940f7846a10ea049c107012503ce16e8bbc81df06441808431094611d2002c2d502b2005c3cc8583000a11b2076c2d905aa2b7a06ec4b106560ca41ee83e30afa0e8c36184db0a7211f206cc2d301d903561e5840e817b054c5b8408185aa020205bc5e317d502861e181b680ff041c03f40958ae20a2a03fc045043e15dc2e2807e80bf061c3078226801f017c007880e80ef0cf430b8bdd056602da02fc05f0c32003c578405f801e017c3f0807710122f640bb876502aa0cfc2e4858b0f4618fc40886cd04b2005c3e880950e9e1eea03bc00f0fc21e8c3b2800f10161b3403b881317ea00f43e84077850a072c00780770f7600f43e8808d8192009c15f808c80ef10ac0aa8c5080d7026c5fd405f80be003c4ef405f81b2035403580bd00be0b3c03b405f81aa01dc0358bf5001e017c5ec8025017e032456d8a1700f7055430b405f82ee01ac5fa805f001e028430582ad15b610ac0aa80dd00f502860bb8bf5001e02fc06481550142185c50d40bd801e237c21580bd17b22b6205ecbf5020e055405680bd05b20ac4007817716e2171c2d58ad915be182c3a780bf17ba286205ec0170b1617240a0817717b2009457d80bf019202f206ac0d501b103b616d82cd11bd035602f806b05220ab406a8403001e2384077802501da277a077c3d705221e5c30c8189169e0fac00a81ab02aa1b42076c06b0f2e033c306801501da119c056823281bb1e5c5fa8619019200940c48b4f01ba0052075c42b020e312206ec1b10366076206ac05f01a903660078a7e81ab003c57640bd8c2e287a041c42b15860cfa02fc00f11c2017c0ae80828143287419f809508e501ee50d809518a2005c142858b0b9201ea041c06b00be10e4041800f13be19045794083826e09dc258864a80ff041c62d405f801e01ac5778bf5026e003c256808300be01fc4478877116e2394042c33d012e087c083842b02a6021203fc137095a020c02f8bf5001e056403f8a7d13ba2b8450c8107085602b419e821f010b25d430d40838f2e2d3c0c480f280ff003c3cb807f02ee06245a7805f13be0b3c0ac80ad002e162c2e485bb067e281203fc4ad026e06ec13981d5059e12b43cb8bf5026e003c30c8029004a03cc0dc81bb02e20ae41608b8b01922ebc0a480ef0a8e048420984550a3601fc12489b080ff02b40df81cd14fd01ae007806b11c101de00788e080d701ac03b407b867e29ea03bc00f15b901ae007803d14a5017605681cd1692005a025c157021d007e00f8a8b054a2a0200fc2a305522a0a007c00f010500461648b46801f004430c800f12250046008872d0096007c02e800f0bea240c0ab847a803f007c007805d18ce0f140ab883d04da242202ec011001e244200fc011001e012c00f805d0097003c47e8011001e0a8c47782fb17b205dc025405d801e23f4008800f0c32028c455890d12220e7423f884280970a8415188ef12220a6c23f882507aa18d45b9401f85fe00a40bb882b12210046041801f0f2e2fd400782830c32))))) (q (q (q (ReplayFast.packedGroup 6 0x20412540e1829a19a40d481a70cc2196409c8278819f02ec067830101de07d40f88027023a0382067c0430622033c02083b6819f2e7415d409984e6275c4698099002d02ee067808d093e10c419880bb0286079c10b81830602009c2028173067e04c20f3c331028602ec067808d0086127c21882a3044e0c04013840502e60cfc098831f04e6056443e81e71129089e1bf803f044e214c195885486ff25044b7832b0c890cc60678043081e0466431803f12d904564f48a250c2e2c72067c0430232050c067837f12f5033e0a180bb093e10c4180802b004e10140b980cf022a04c40ac833082630c7c33486590cc6069c0dc4115826210a43de81150f4d0dfe040886112be251449b898d17f60734022831b173504660218119086625ea08cc043057610dc16e849f08620b540b9815908b20eec08c8bf085771da407788608233010c1488c1d103a207c15d404386fe00cc470844906fe00dc0198039117a0edc16482a300120bbc1f78285089a21f4083890b17a2178c2f78575052e010c5e885eb0b6a0c6c0838153039a02c408681190129113616e8407816a101a224c37f0892112e01988e087f7041c10f815307ee01141fd444986fe00cc24f84490176050c18f887d112a00cc48581e78636079c184869088930dfc019843105ba11246158895117a01140048019050a041c2bb85a9170e025c55c4449806621f2223c039027510fe01888ba846708cc46f437f86fe256447e437f95ba10fc1bf88fc883f0ff4449437f856e006424f83ef01960a840c5c137175e2ed420f806700d22d3c0c58612806b00d41bf4443806205ac539444190f600c44e9443f957600c447e443987de0a4421c443b969e2eba1fec285117621ec4308045043e041c0a983fc887321844bd8c1d01950dde16e81db09da14bc1bb41c7824e0c0401481770296043c0e38120886f02b404d89b288670b6c07743f190ea21dc0df887287c3052c4394345829a216a198c14d119d078e0078249054626020e9c2a311c103460e9827706620d142ee883f01a214040c581e307c20fc21f5c2dd09420faa217c291085d0b2e16482cb11c510be153825c885b10ac3fe442190ba2fd4472441d801e266220dc00f1341106626585b6882f30b44854415808a025c0274413839a02b4028441192e204744bb440f811a03ba204c0bf004d101e1a5845e864f109c0ab832682df10c40b7820687930f5c1e443cf87ae0f3a1fec00907ee0fee2bd82b50c5d0fe625885b687ef025c0228107043e15dc2d4861a847314b411c834087e72bd407b8aa087e312a423b40ef860210c424f80ef080a0aea1f6c00f12c10fae2188bd484cb09941348ad087d318d42eb43e792ba003c53843dd85522f4a1e7c009079d0f6e213882517260c9a1dbc8ab076e00cc007895087a305dc12543cf830a10ac17643c9829a05ec21585f08447087c11143b9815a0ee21dfc5eb0b92082e0a9864281e3082c07842bb893e0b7410380d502e60aea1dcc3c302d62fc2096cbd31782178c1fc812c876f00fc52443b384a6228c01c8856864f0b342488326875b04341bc8043023103f607e835286d704341fa837882f305e41b541e78546079a1adc31b06b508a628c822881ff073407f436d812e03fa1a1c335072a0db20e4c0fd039103be21884ad060203bc20283db0685024e0a98092868b0d14610434388620c0416e834317c50e8e007897c85cf16643fd42c385860b9a039c2d3084e041c5b185eb0bc617242bc80730ae90e7601c88628723288c4f3898b16262fbc47e40638722018c01f803114a2058c4a740638722291c0318a44872300bc01e803b12d60424555438d806625a21c5c2a311dd0e2610f8a0e870b31ac56e438182c6232a01ac035006222a21bfc8cf005e291a123c18502f625aa118c231048e264401e886886f722ac1bac03710c50dce56f803312fd0d260a686aa86530aa41a441c9850a072218bc317065101fe0a9807e86e30bc4420405d82d601721b6c2d10a19001604d800486770bc419d436b85a61f72191c1590f31014e02980ad012e223a029c9b1013621da024c053009107ae0f583228307060c1b4c8cb02be22da0d2c03312f1068e01c895081ff087c08380ff034a068c0868c350b610d9601889968657025c168832a850f0b5414343638e5a0364577425991fe22b412c8041001e234a1b0c0ad17f50d661a580f286af0e841b0435585ca1072037c2e500dd0d4e14182c90bf90bb617685f2813302b404c88d286a32b2c007899c83fb2b34007899e823f13dc08f81fc8693109c0ab8b6e868f0a940df434381aa081a1a0c1b1095603545aa433f819e310219bc62b0bad0226093808881c707b40f480e2865b109c0ab8440860b052c182432b808a0cdc18d8bd10bc617a45a6859b16ca18a2111c6550446197a087c3c3021d0ca61c588d886232dec4a541c78566071c2d8430d87ae0c160bd808285cf0eec5eb406585460b24173848d050605ec0eb842b0106063402c85c50b92170c1ec83c70bce18143158457061611ac188835106f6141c1a1406382c6094a024c0490b42018a02ac05500c90bfe18a823a85c3083427e845a83970ba4173886c839310ac17685fc822b072c0e48153039a045207bc15b020e0f1421382d316c603dc3e442db811a202a16bc5b10219) (ReplayFast.packedGroup 6 0x9c05f80bd0182001c021801d05ba046408e8207066602a402a803b01c222ec48188df10f62004093814b0d5e043a02ac05514e502a64548a4714a227fc16a80ce803b0a4409180a9007622ec481825911be00740df40a994e62b044678abd1556055405481f0824728f452f8a5b148e0d1c52840c1817202f400383b7007a0104021826d116a232c164862d0bc62d340918119023a223446a80c110e9048e00383b7007a02f402088cb116a010c13682c90c5a178c5a682a701720c0401380bf04b20fc4606872f11aa301c01540bd801e02e605c8007008608c405e81530246253c43080a703e225ea091c0070172010c05e8153046608c415283c311fa0b543cf40bd817a22ea01ac035049902f64af802f147902e600383b7016f00f41ba409f831e14f413881fa80ef087c03b407b970201ba03bc14d013e260c61285d280db05540f3405794322b8403b89dc80ab2aac4678a0f157e274c16a807a80570b2450a83b91119001e0038301005205dc5bc805500860a44015806d016e10dc0a28217044e02e402b8a7c816f237c48188bb003a071a036caab119e283c02bc2d5049500ae02a80070602009c05f802b16f20f4c0218173060200a40bb8057007e10bc02d806d116e222c16484cd012e087c0a688bf0cbe30d416e80b702dd0256164812080db00fc217815f020e01b402980970592302c44d406d82be00fc08380b9111e226c1648c1880b721dc441887307c20b245e1405780ae0b3c02d80ad012a0d84036858b056a172405e40958496280a036c2cf02d626ac5058a150546079a02dc9cf139226bc4ed81590546026c0f34057916a235c465842f027a21d202ac00f000d013605981e6803b1f6c46f400b839a0d8402e82e70b0d001e003804300b6007403681e3054e015c4b082cf054e0b8c0738155012a048c0568361039a041c2c585830b0e161402e85b50bde1664300810d025210041fa829705260004005804f009a0154226859f12fe06640ef830e82470b3c04a8155015a079a04ac155126a0f0c3a5844d127501b6430897b1322257c49b8159015a07c200ec043003a078c153804700af2164429813d10b9011e167815d12c205540f38017126a250c2c581070b92050a00ec86115ee25ec4c881f512bd001e02d80070086007402b803300da011c0588095117a00cc091844d11c5048e1e182c907ba17ac2da8092812b113448c405780ae02c4056844d11fd015e43d80b3089a27a200ec04305220074019842f00da128c0ce804700ae025445b80fd117e02d41a581b111921264156868a81fb0b2418d8bd10bd22d941ab88c909e20d0c4604095833a010c00e805700da00cc023842f02a6073447083c305922eca02bc04300da00cc023842f0012039c1428a970406239c0e68153020e015c48c831b17a202542f585e30b6a17bc1d6857480af010c21782910245011e2178009050a21cc44188770eae1d6c0a9810707860b24609862d024a04a42f585e30b9217bc2ba82950626015c0238181043900765428153042e0a4400e8403039a03f446f810707862d7c1638407010103f610b8291003a100c0e6810701fa03b4091c0b506960ddc156867481fb073400b805d0b16160c2da85ef06d500764818ae301160622003c04300b6128c0038053003a00cc16482a30246226c43880fd1115048e04b887311060f0c0a9821f020e2f045af812d0246090c0f2870d0d921144385401d886e107a003c05b04120a140218009006610bc00e8223000e223c445813d859203f61e181cd02a62eca003c043006610bc00e8045000e052413c88b705920cac45f82dd178e0eec14685e3023a2d3455c88c0800f01140218033085e09e445b832b043e22fc003811d1181001e00482ef050a0cf42d38ab901fa04f4003427980120a141fd4223952e0fec44d401d806621c4439888310ee0f0c0a9821f05920a342f585e30b922d34612801d00e908260048043050a085c111822707fa056410442279126281c50c80ff87860b5407f420980120a141fe8227054a0b54104427387862a12113c3fb14f9088e54b83fb1451085e4f689cb13ba21ec0fac15903e30a940f3c3c303530b545f84145952e27b405c8a2880b71184021805b0352218c230804300b605140d4c21705460b24019803f12e6256c31685ed0bce163430183c3059205ac0358bfb0e962504047896f069610440d8806f15a1051601c88d080b7010c10b88fd05aa05144c8896b12be24dc09382a500b5051616a8031088611045398ac1015a0f0c1528bf08273049c02dc15f039a016a07fc10700b902ee0af81cd06d902e60a580fe808702ec02180b9027205141db4183801e218a0a2c00f007a218a09cc0b9056e003c021813912f9050e10f81450d8904e624f818b0542003c1f780cb10c502ee05c800f008610e205cc0b901762de4603811902720edc020803d1196234c43a88d50546303209cc0b9017604646038b790272291c5398aab119e2af44e98abf02aa18fc5b380a4827302e405d8b79073223f208cc2dd0696081a05dc043023202ea098c03f10c503864ff803b1125033e01d814f14ba185c4df40bb8086262a05cc0bb0086127c06780b9140209341808029004e04bc0b98177017e03841db8041007a223445a8153044503860b98a01017203845078aab119e)) (q (ReplayFast.packedGroup 6 0x27b405a834b039a02b41bb867c828f0bc429b814682bf001c58c414d81422a1207ccadd014305340508b8707de032c150839b02be122449e8033026e03c449c81cd015a1bf407c867882bf001c019841a82bb0734381414d81420534019899a829b0b3c0ce893d00f600cc1a84129841a150427e81ae823b047409488df05062404003890711fe0cd443088bb010204b2094c11d16260474094812b1621051e241842b030a2fb40a1c63508d504ae0ac8820825304740408adf028629f208ecb87023a02042a580070736244c2448537025204ac45f807b12320eac39d814584aa30dc323412b800e04744898537073612242a5852107561ce427e873a8253001c2a5819d010204744898537091204a4471885d066a1484095854704c213f461b81fe8257193c096411d970e00cc0ce81450256107203dc2a900f60472095c12b07d90516040812906e6050e0b587d6827b0cd4096c2f5020e10ac0c2815315fd04ae0b5882082530f9c01988b6824b00fc1ce40498ca6195c34880490cf101f60a3807d024a15842ac8740824b01f40a3871b0aa21c5a076c1591241026634a85510d31020607680810132237a087c10f0d29048e48380311329008601082c482430b441ad41158296045208ec2c907b904660ab83da80cb052c0324115890e0c32087c4fb046d0416102812a81f303e400a40f384ce03ca081c3651211025e44a809710f903f656f839715c1027604e80f38e0e1bd411a871881df010c47e40cf819e080438440cf819e08f411a8704819f1bb411786f2806b00d4052c3b304a6010413a409d82061c04115870c81330b3c165407d828e187439b85530e1d008628c82248037087c0b983d30d4d000603e8001004100461928382800f0274003803b0022026400d409d802223f204ac00f1555001e04e80070036047408c8011001e0c040138095017e1da436681050f7a209c30b87a6813b0044542800707be004400d8099014a02040678161013a297c52d83c3051e26fa04ec3df06022de401380bf162a2fd40b0811502c20f0c14789b3013a041c35440cf8602240c45488ff07862de40138893017e076443d40a58036004446f8a5106022de40148a1901da0f4204cc00f1575001e008800711da026400880071502006c16e82070666046450f800f156605841808027017e2b6416a89ab13c5026600880070036003c55988ed15f2026401d8a5481330b641808b7900520f4450f4095902a0f7c007830101290046008801b005600fc45e4095804e033c014402b801e29d2008c095007e03bc04a801b0022029440a83df011a003c18080270052033c565800f01720b3c5e9802b0bda163407e8098819f03cc18b80ce8133003c04c40fd859e02745fd402b801e00ac4d740ef812a029400d803f059e003c180802907a2282a04ac011003623841ef80e3010e025448740e3801e2342067c2dd08620f9414f8be108e205cc2a24011800e006c00880fd076d0046052801b001e001c06780e30592004401f8301004e02fc5fa800f156e283430b89d08023001c00d80a501c60b245fa808d001e23cc4668891021e03bc478887907160042087c8f50fb60482071c00f11ba00fc55440a58036301c09180e30036046408780a500820f7c5bc800f04d9029616483dd0bd22d94020800f014a00f446940a5807a0aa400788d5014a0fc2087c0e3021e006a091c0e30036003c020803d1195043e00380fd8082003c01e88cc81c7006c5bc83b680d7263401788fe803701ac60d801a817b08cc4bd401b803601ac52c407985520482035c0bd07be006c03c835901c603f4087803d059225244ab89ff07ba17b42c6806a80f301e401e810f81c6218a03cc0bd01fa0b2407183df0036252442b895707ba17b42c6807917f503f6071801b04c62172071c03701c503964608bd3123d038e00d8033115503860718c32819f05540a588cc8183054c0ac88b8817b006c00380bd130a23b40178a54817b0edc05e803d10bd02f601b83b681730aa456540a98062257a02acad1157a208455f404780622642021c0311315006e023804300aa0d6408e801b11fa0b5421b8159002e027e2c18b4d072101be5908a29018a313a00dca7d12f6237c50c89dd15c205641ff8617067a015c157801b07ed015602183df008e23f456e8b1502b209cc588804d851e279a023c06f00aa010c026835907be2674395804680df218c02ac4470086013408e83df0066112c487804307be021c026835900aa22f416483c307ba17ac2f385b50c06027c0378b8680ab128c1f583a90a5a09dc02a857303da138c282409f8126221a02ac4a307d60ea42968277013e15cc07284e3079a1922026c04300aa02a401983df133a2664154804d02aa2582026c789009a24c2054c055014300cc4be405591c2010c1ef805502a622f202ac2cb01420b2c02a8a97117e222c43982a90655028602a8a97117e21cc15480b101f90156487887d05520282021c007003a001c25182b700860fbc0c582a10152128c0c582a100a9010e0038043150223b457e8ad905aa0f0c083805d13c5010e00380b9000e010a05cc8dd11ea22e416482a90786041c0a98b5f039a21e2054c8ed03122b6202ac3ef11de06240d240438066261a00ec01d171a2aca00ec01d10be00e4466401d807e0e32003c0b90602) (q (ReplayFast.packedGroup 6 0x1d60b1896c80df01740b1813a804b02d41a580c9105e1f0401282b917be315202ec06f00ba0482037c05d15b901ae46f80d90e9e00b450c405d80d601740b1813080d700e402e405f82c600d202ec16301dd014601c899e8097065c3734049824e012a005c0ad001500be018898c802305cc15e400d80220034002802f14ba240401d8abe805f0044006802f007a010446a402f800a004400688af007e292a008c00d00920044480802f001e263a008c00d0092004401e8049800a00344578a5d0066003c4aa4011806e003c433400d801a017c16e8099073e0044002854b000e012429b827f04ca0174467802f00a101762a5848b0e36151c5e7820d01e501462a5826504fe25ac03780070e2a151c61b82610049012600380aa801b003c00380110132017c03a8005017a14dc13482dd0a9600341f78483025201dc061886112be03fc49b400d8a960ec400380bd05e214dc1cf80490292003443089031176030c083842b041606145c785c70b86002430a862b11da0e1c23782ab064a0f5414e400d85e20a0c0ce82d5001a029c01780cb002e1e444af858b0b06161c083842b0b6a172419d8599028215e40bf8339126e01740e683c7077a0a240868051097616fc0824049800e02f429b826905ba0e7c2a582e100921c54050806b10c10286017816b12bd01d600880050141017e04c839f002200142a58007075e017c03a827f018e2c7c2458abc818f09a41cf854b0a421c4c27e87150a6e02ae5cf8ac480d7030c07086a080bf031c04c80110102017c007806a80bf03a414180ab0a42017a074c007163e04ac48340c781320044002854b075e001c050839f0a962aac573848b04d614dc07a40bd920e00bc00789948143003c05e4099800a004452c406f8a960ec2024c2e10db900460028011093a06741cd854b04fe099c1d8870e80230014024801114920e6c2a583b100e900460078049002200142a58007048a14dc04c83b10736152c0374099800e091442b80f9114101de35280e10e3501d613f82650e1d01be39d80f50a8e0984074869e8093001400880070912012400788da809312241224011800a00440078c5c8023001401e8526800b152c00380e700de0044002807510522b8459280eb157e122c03b80b50696032460a80c7120227ac10d825b05aa099c0b280ad0d061d240f5824f04f607dc10981cd04220264087804906ce1a4a03bc901144e001c5928abf05aa059404d80170b1617241a4407580de00143a78011121a0044037803f059e003c509802d8136056410f824b002e05dc2c58583004a17245a680bf00e900160088b1300de0014008800700ee00b448b89210142259444040a181920a8c30588f2805b01bc008800500ee00b400780a0805b00fc064802d0c16003c55b82a312ca2762050c03f15a501de472803f01410016008807715c2289c4808b1d000e00145924077802201bc00380ed0216245c076892102f601dc518410b800e01bc00880ed001e2352076c03f014203b4085800f15a5042e002800f142503b659d8a3907421484076835c8143003c557402d800e003c56b40118142004424585370a96001c133802c81e713f40f480f309d61152016c19d02f6042c61b802c812b29f402ac17b028500b638d81eb033a05ec12886ea8057122c178842b02f60252014c02915b2122c215817b03ba0cda014c2fb091614dc02a4011802203ac46780eb002201bc0508029155600ac16a802c812b2ac42eb405588560712016cab30e9e05642158a0f07120cf404d81c880570b5417d82dd05060bc421581590056160c2bc81c30666283c1628c15086a089412b8bd880570b5400b809b183d00a6008806f0052003c4674029802200a4037854b001e056402a4029802202540374011828e0b2401580a1091214dc0378007002200fc1c583550c0a18cc178842c80230674244839b05e20bec014817700220c2c1508b8480230bec244839b05e214dc30285ff005a18cc2fb83d50bae0a7c15a8010828f00ac090c03f11c100ae050806f0a96001c01580eb0242122429b817302a61b820a2c2a3156900ae015806e8243151c61b8792814302840af411d815e18fc5b3812081430284003803f1225028605080eb801e01ba050c007159d01be03780a101d6263c55f80311201042e37582550dc903ae050806f021614dc17880eb0916047412381438856050c0eb411d887e257a075c10b0a6e0284037854b119e29cc07582dd02aa001c0b98197048e0b8435c40eb80de028453988cf15560b54141810b05e22af419a824701d5042e050806f000e048c56240f9885606141f4820a8143049405040f58e76095438740a180de04ea03ec04506e101be037807d11f9027e1798107085606140a9812d06fa2e3a03ec06f00fa238404f890d000e152c48984890a6e04dc0a286b70142218c24482c906aa18042e185e5051a042c32140a1854203c40ae887c813f238448682c900f6243a03ec8bd00df001c08e82dd0a96028407c82d500de0fbc06582a1028e05145d78069013e152c05a834b071e10f461c80f500f9027e21b809f17f505365ff8412828f0b54544895f139605645fb844d140d01be0508b13014203e40a682d500de26441e1810700ba24da037c54b023a028400380f9029a057c29b82dd02520b540a3816b00de) (ReplayFast.packedGroup 6 0x190c18285c507aa16cc5ab8903055612ac14d82f70049007e00582b717ea058c5ec804d05f6182c00382dd03f200b40ca83a90a5a0a7c1978317062a0dba00ec03f002e004400582b7029e010c0b1804d05f6182c00382dd005a06541d4852d01520a7c18b8286802f0074470803f0016007410c8bf5002e11e456c8ae105d6007c00384ab15ce2ba429b8094803f00740148218803b005c0058479003a007c5fa8163000e12ac2f0802505920e2c48a8913085605ec48685d70e8a0d52012c8bb1202241c0178908803f00740058479003e009400381cb05920a0c01c834510be1d4442c875510da0a8c0eb830502f601940c685c507b2016405d85e7078e0c7422b4025804a217c45c817911ed00961518039081a03dc42c401f91fa007600b801d007e058c003800b095611e40a78a85020e2fd42f080250056007c589402b85aa311c4f840258b1617245ad8b18803f05ec0a185371635007601f8042802f0044005802d075211e400b801d11be22dc46e88e7050a0b8c08a8219007223a40128421000e223c1b18aef036a16b200ec017043200fc5fa8ad915c600a453e8ae105d604540038ae6802f0044005802d075211e400b87db003a2fd40b1800705ba14b42f088fd18aa00ac00f805a805722e446383c9152d007e16481390176226a00ec01f003a00e4003886910d60ca442c401f8fb6218445d88ed120603dc00f8905000e241a00bc01102e6002c01683a908f2005c0b182dd0a5a31540a782ad011603c436b82870d7e08a411a86c6802f00fc16a8031000e102c00b8b050092011a014c011021201ac577401d859200e400e885910d20174436401598a6005200fc17d00ba00241eb82b305d90046008802911c10046008801f007e242a00fc01f02c6001c5fa808100220adc01480a300960134054802a8097007c5fa8163000e004401480a30102002c23c804b0956015402789231102031c479405591f2248444282a3172e077a025c01f17ea058c00380110052028c04087db0057012c4864029807e004200fc1250021005e54b8a8d003e0542008c081002e004456f88df00aa2fd407e8ae1066a00ac003802915cd00ae00589dd08f22b940b4802a80ab004410c402b811e029a008c00b002e152c0168081050603bc0b18bf5000e004447f8901120e0cd4015401197ea001c15b804d08f217840a78011163a163c3c489ea8023004458f8a87005f14dc02a4011829e0e5c19a811d002227c2016c4b5000e12ca00bcadd0016027400b816309562c6a00bc8fd013a002c044802f0016027401680170819027607788fd029e02a40b18007070a31a449985eb0b9205ec0eb809d0f9d02a60b18007015502763c489ca811312ac0814031815200c44ca8985132201761528088805b12941b2400b805a0174005809d000900b602e80070016152c0028bf5005a035424e803f00720324436826710aa065c0bd821f01a5035602e800b000a2fd44c5800b0a960174002802d0192001c5fa81230916099c018817d1126087c0cb80d38dc616f437240c9874a02d406687e302022e94110822c818f0a8c4b2402d805a00e401f800b00ba00145fa8862805b0174005800517ea0c7c1c2898b000e048c245802c818710bc47740bd873625b45fa8ac881730b3417182a3188630fa059c5eb0c4a0cb2057c2d3124a0742053c0af0a3a18fc6018589056a0d7a050c5ef06f2070414a407d85522672005c07d001602765fa813a80fb002c03e8bf50249025e2b78573168a083c04e408f93ce0c6c56e407d957601f447e4017816605a46118017163101f6005803117ea262a00bc58b0c4a059c206401193d627744e582f105060b440c6400b8016234400b800b00ba001c008809711c22434164808d12260a0c43e80a1011e02d403e889481431dc41a08914812f002c470800b121a0204005805d000e0044051808d002e0e74026804f8716012e485891310fa0e545e8848d188500b60be804a802f002c468800b11c20044005805d000e005c48682c905ba0a0c48a8913075214b462a887d112a011404b8370802f2434043890f1216126c0ef8b9710f9004647e800b80ba002c00b802d00222b44556808d009a026402783a90472023c0ac80a6809f2b24046804d158e2ad40c889d4809b0aac40a80d2805b005c005805d009a004456882cf07520b742968c55005a2842026c00b00ba001c01f8aad004f2b240dc80a108ae179c30182cf15962b1c567839503c1005e09d8011807e002e55d8b1300ba305c0268017000e009c16d8ae915ce20341a083a90a5a023c05a8a1913ba011419e816505e2203416d82dd14fa00440e683bb079603540ed836f0632002c02782b30b3a165c2da8633169a044c5ee81a70342044437e402780ba2c6c1d482dd0a5a315416a802d1445005e5898add182e0174040800716222c6419a80b91446279c0b283350506185c62880bf0846009c15c8016817320bc4f382b90582059400bc31b015e005c147858907762d945e5404d9626305c0268add00ba057c178800705060b543a780ab017228b419e818d152102e61d4843702ca029a055c2a1170a022a026cadd16222c54542816107860132053c52d05ba0a1c16181a880eb00dc03a40a181722ab204cc145155901be31b82a705522aa202ec05d00de2ab203bc4f70539)))) (q (q (ReplayFast.packedGroup 6 0x2ebc002806700d22454296827702e20ea42b7825f0a92066c08f84d104762ff200bc011000e008447488c71242249c164807b002e24b2000c8c10002222a010c8e105920ba4043890d002e245429b83550c0a10ac0c28b06802f004416e800b0a5a12bc13b83a918aa025a004c0090102010c17488e107160c2c30085e500720a2a004c011000e244c0058011000e005c256800511c20b2445e8283121a23bc48a8009013e008200bc8e10022001c011401385d2005c00988ab05ee0aac14d83e307aa1f1c008808d001604dc256843b04de06ec0de8177029222f4041802e802722ac01388e1005e021c45e801100160204174831f00720a2c2f585e70b92180c1858417095e1c8c00985b70292190a013c011000e244c00882dd0052009c04382c9117a00ae01a8883030a00aa01ac90f0786011a013c2e90022001c47488b711ce21dc447805302a606140418107039a011c61283f505ad005e1db801711c20e2c013802f007200d40a484570bd6172432188bc806b002c18f8011095a04dc1fc81bd026a1b6420b819f0e661bec07d823f0d21009e017802711dd00be00880071225009e004801105ba238416482830052009c4398871020e054c105812d030a087c09f85c500e215da013c009050622f403f8894802f0044003801700470b2445e88ef121e045c48940178022030c00388e911ba0f3c47340118022005c08480510022008c01981fc80470044488401b85ee0a6c06e8298802f2bbc008c011007a004400d80230212005c4a840238006002a00dc01b007e004200fc00b00c5006e008803d002e006c522800f1299006e00b83a30015005e019801191c2042400f88e10212218c01b88ab002e242c47088bd002221f200bc0270036238445e816d002e244c1ef838b01ed005e1e28771056e0a0c1668425107a07bc1c5861f004600561558baf00ce04dc05a8015002e31341f1843a802305b418d80b10021006e00d802f02c600c40208074806300b400581a2805f006c46580410016294a016c00b1491007e0058034803700b400f88e1005e006c1ef803102ea013c0d982810a66148c0ad86de80632464213815b0561006e018802f05fa238400f82df008a04dc2538bb50036129c09b817500aa06f409a84170a66148c01c831f03aa1cd436d80fb03e5011615688e1071600bc00f82cd02ea013c02680c103660852017c8e1003e242c0178307122622f4291887d084a0f140574031803e242a017c9130bea22f200fc01f005e017c45280a500820e02017c01f005b003c1bd401f8016007c17b87c7056e0e9401382ab026e0a6c1f1843b04de035c5c8825f01bd009e01888e0803f039c1a782b7076e2fd400f847908fe124424a83070606009c01688e310ca23c445f891d16c60e9c022402d85fa125423f847917ea002c1d288bd005e00b4068828511d621bc5b180090bc617bc14a8325069a24ac039889e805f002c027804a804f002c4748927118e319c496401f876e0adc013801f152600bc5fa800b11c6246443288f1094e074c05c8c3f082e0e4c022c0a10bc500be00f832907820c9c31185b30126278200fc00b074a007c45e802f094e03440c582a111c205b4270851f122900be166824111ce0974017401f87de0a0445e832907de22f41e088dd10ee0a9c00f4027876e009c549816d15d6011441e83f2808b0a8c5804027917a21f45fa8157004e2374022838b1079009e0ab81ad17ea0a140e98445036e21744748027111d013e0ba804e80ab12a42db404d85c6242c616804c809f12a413b853b074e1062026c8bd02da242c48788bd0a46124413e404b8922125449440498a5a0ea41b74045931200cc47c4027808a009a023c20b187a024a021c90b072a243201cc87d0636242a000c21f067a0b94215818506a6164c2d780008063243c19488bc805f02cc5b1402d874a23e406888fa8057054c0c94029816a0e94066850b170614a40804027820e055c6008642804314b4010402589f201da010c277075215bc2b98bcf1862033a00ec479003a1214048401d801a24a200dc2250a2e0082008c52305a20f1460880110bd60ad43f8401185a21ca4608400b80222ab400888d1001600740128007005e0adc026802d17ea02a417d882f0022006c013802b005100be00d8011005e2344008800b004a12ac568801d17ea20c4164801908f2026405e830b0c0216140e789d4805f00444688025000e006c00e8bf500222754037800b005a009c015c2dd0a5a0ea40568bf5005e0b240158a74805f2b540368a78805702b462a816b00da0a1c50a82bf0812185a014c9db139226bc04d806c804b0074084801115590076008801d11a1007e0e682ad01e21bda00ec01b002204ca00dc0111575000619e80c50001005e14d829d05fe2eea008c2b7002e004400e836911be22dc10c8bd9009a0bec0bb88e7105e04bc0938119111e006c5778007023500760088017003a2fd45ec82fb0c1605dc41780bf007e056402b8a7c803b0864008c0170022002c00f801d004a1ad4005801f004a11e4014802b0556072c017886d085605ec1da81d7060a21ac2e183d5095618ac14d886f0bae0bdc433402f8016007c01c802480571ad4164803900f221a2014c00707be1ad401c8869065221aa012c47911762184083814b02f22414003890705ea) (ReplayFast.packedGroup 4 0x258400a8107002d008600683ef076e002c06580011731007600e80190082038a00ec0130031006e00880070835004e0078012801b00340ce80410027002c1db400d801a00f4468800f016e00360168013001900660008862802f0c8c4a340138002003c03e82490592004c1f68bd30bda16341b08938802700040c1400d801e0026000897c800b0044003800b149d000601b8033000a22ac00880070012000448988e1117a0a0c040890d027a242a000c01108f200240068001122a004416e800b000e09dc0b883a90a5a1b0c2b7825f0a92134428983210091000600882dd0012001c00e83a90a5a315443e891300261214000891f010a226a009c011000e23a424288e680130044003891311c2002400c8489117a004c48a800b002222f400383a702e221440ea831f00720c2401086f880270204043802a8013004400389130012002c046848900260a841c580870ee2006c48a4013917a00441648013077e0a2a009c31903562452004c01105ba001c45b88e9091221dc47581cd035600a418c888f04162f6c20a4005802622ac00280090022002c4708017055612b45d788bd063e00e423386fb0043073443e401785d20014470802f00860204043830b0c0217fc2f280e501b6061c45f4005801200440058019011a001c00b82ab095a)) (q (ReplayFast.packedGroup 2 0x2962006c00115090026000898a800b23f4000c01d007a004c0928009001a000401e800480030024000801a801b002400880070032003c5674009803a00f4009801d007a002400e8031002a003401082ab059e000420e8baf05f2258449c806117f60c6c0a6401580120074006802105560094000808d12a2) (q (ReplayFast.packedGroup 1 0xec0084001800e005c0008005003e000c4d3401b85aa0d844d2858a8003000458b401980022aea00bc00115b9005600089e68027000458c40118002) (ReplayFast.packedGroup 0 0xc0028015002e000400d800c8003000400940038012003c00280190016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18878 : (runProg 6 (evenMask 217) (s18878,get4 s18878 0) p18878).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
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
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1055 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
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
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [24, 58] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z5926 := (m.poolC false [43] [24, 58] 0 1 (by decide))
  have Z5930 := (m.poolC false [45] [24, 58] 0 1 (by decide))
  have Z5934 := (m.poolC false [46] [24, 58] 0 1 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6033 := (m.poolC false [5, 9] [24] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [58] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6103 := (m.poolC false [6, 9] [58] 0 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6141 := (m.poolC false [6, 43] [24] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [24] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [58] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 63] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6601 := (m.poolC false [39, 43] [24] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6629 := (m.poolC false [43, 45] [24] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6645 := (m.poolC false [43, 54] [24] 0 0 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6673 := (m.poolC false [46, 51] [24] 0 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6697 := (m.poolC false [51, 63] [24] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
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
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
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
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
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
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h30 h44 h66 h68 h85 h98 h104 h108
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u70 := (R u68 (R u66 (R u65 Z62 65) 66) 68)
  have u74 := (R u68 (R u66 (R u65 Z63 65) 66) 68)
  have u82 := (R u68 (R u66 (R u65 Z64 65) 66) 68)
  have u4 := (R u68 Z141 68)
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s18878 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z6469,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u27 Z1397 27),Z7301,(R u27 Z1397 27),(R u27 Z1397 27)⟩,Z2660,Z3690⟩,⟨⟨Z648,(R (R Z6912 u70 70) u74 74),Z648,Z648⟩,⟨(R Z1658 u94 94),(R (R Z7531 u82 82) u104 104),(R Z1658 u94 94),(R Z1658 u94 94)⟩,Z2863,Z5138⟩,⟨⟨(R Z827 u72 72),(R (R Z7011 u70 70) u104 104),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u101 Z2000 101),(R (R Z7776 u44 44) u108 108),(R u101 Z2000 101),(R u101 Z2000 101)⟩,Z3096,Z5648⟩,⟨⟨(R u21 Z1162 21),(R Z7133 u98 98),(R u21 Z1162 21),(R u21 Z1162 21)⟩,Z2392,Z3343,(R Z6102 u74 74)⟩⟩,⟨⟨⟨(R Z326 u5 5),(R Z6605 u104 104),(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z1489,(R (R Z7363 u44 44) u108 108),Z1489,Z1489⟩,Z2699,Z3811⟩,⟨⟨Z682,(R (R Z6932 u70 70) u82 82),Z682,Z682⟩,⟨Z1818,(R Z7555 u82 82),Z1818,Z1818⟩,Z2887,Z5297⟩,⟨⟨(R (R Z985 u67 67) u81 81),(R Z7029 u70 70),(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨(R (R (R Z2167 u74 74) u98 98) u108 108),(R Z7808 u104 104),(R (R (R Z2167 u74 74) u98 98) u108 108),(R (R (R Z2167 u74 74) u98 98) u108 108)⟩,(R u30 Z3174 30),Z5756⟩,⟨⟨(R u8 Z1207 8),(R (R Z7156 u44 44) u108 108),(R u8 Z1207 8),(R u8 Z1207 8)⟩,Z2449,Z3433,(R Z6186 u74 74)⟩⟩,⟨⟨⟨(R u8 Z373 8),Z6657,(R u8 Z373 8),(R u8 Z373 8)⟩,⟨(R u30 Z1518 30),(R Z7405 u82 82),(R u30 Z1518 30),(R u30 Z1518 30)⟩,Z2776,Z3854⟩,⟨⟨Z728,(R (R Z6954 u70 70) u82 82),Z728,Z728⟩,⟨(R u101 Z1896 101),(R Z7663 u104 104),(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u121 Z2932 121),Z5439⟩,⟨⟨(R u21 (R Z1065 u5 5) 21),Z7056,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,(R u37 Z2296 37),Z3258,Z5870⟩,⟨⟨(R u57 (R u27 Z1258 27) 57),(R (R (R Z7195 u44 44) u74 74) u108 108),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,Z2554,Z3517,Z6269⟩⟩,⟨⟨⟨Z565,(R (R Z6893 u70 70) u104 104),Z565,Z565⟩,⟨(R u91 Z1598 91),(R Z7466 u104 104),(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2806,Z5091⟩,⟨⟨Z773,(R (R (R (R Z6994 u44 44) u70 70) u98 98) u108 108),Z773,Z773⟩,⟨Z1958,(R (R Z7743 u98 98) u104 104),Z1958,Z1958⟩,(R u121 Z2973 121),Z5505⟩,⟨⟨Z1107,(R (R (R Z7088 u44 44) u82 82) u108 108),Z1107,Z1107⟩,Z2355,Z3283,(R Z6040 u70 70)⟩,⟨⟨(R u27 Z1368 27),(R (R Z7251 u74 74) u98 98),(R u27 Z1368 27),(R u27 Z1368 27)⟩,Z2627,Z3620,(R (R Z6362 u82 82) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z6534 u98 98),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u91 Z1421 91),(R Z7314 u82 82),(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2664,Z3716⟩,⟨⟨(R Z668 u69 69),(R Z6917 u70 70),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1726,(R (R Z7541 u82 82) u104 104),Z1726,Z1726⟩,Z2867,Z5151⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R (R Z7015 u70 70) u104 104),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u8 Z2031 8),(R (R Z7780 u44 44) u108 108),(R u8 Z2031 8),(R u8 Z2031 8)⟩,(R u121 Z3132 121),Z5691⟩,⟨⟨Z1180,Z7143,Z1180,Z1180⟩,Z2415,Z3376,(R Z6113 u82 82)⟩⟩,⟨⟨⟨(R (R (R Z349 u67 67) u69 69) u72 72),(R Z6612 u104 104),(R (R (R Z349 u67 67) u69 69) u72 72),(R (R (R Z349 u67 67) u69 69) u72 72)⟩,⟨(R (R Z1498 u85 85) u94 94),(R Z7373 u104 104),(R (R Z1498 u85 85) u94 94),(R (R Z1498 u85 85) u94 94)⟩,(R u37 Z2714 37),Z3818⟩,⟨⟨Z686,(R (R Z6938 u70 70) u104 104),Z686,Z686⟩,⟨Z1830,(R Z7643 u98 98),Z1830,Z1830⟩,Z2894,Z5376⟩,⟨⟨Z1004,(R Z7033 u70 70),Z1004,Z1004⟩,⟨Z2207,(R Z7813 u104 104),Z2207,Z2207⟩,Z3192,Z5774⟩,⟨⟨(R u8 Z1221 8),Z7169,(R u8 Z1221 8),(R u8 Z1221 8)⟩,Z2477,Z3445,(R (R Z6204 u74 74) u104 104)⟩⟩,⟨⟨⟨Z475,Z6676,Z475,Z475⟩,⟨(R u30 Z1524 30),(R (R Z7427 u44 44) u108 108),(R u30 Z1524 30),(R u30 Z1524 30)⟩,Z2781,Z3868⟩,⟨⟨Z752,(R (R Z6958 u70 70) u82 82),Z752,Z752⟩,⟨(R u37 Z1906 37),(R (R Z7668 u44 44) u108 108),(R u37 Z1906 37),(R u37 Z1906 37)⟩,(R u121 Z2936 121),Z5450⟩,⟨⟨Z1095,(R Z7068 u82 82),Z1095,Z1095⟩,(R u101 Z2310 101),Z3263,(R (R Z5926 u44 44) u108 108)⟩,⟨⟨(R u121 (R u91 Z1284 91) 121),(R (R Z7203 u74 74) u82 82),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,Z2568,Z3524,Z6286⟩⟩,⟨⟨⟨(R u68 Z608 68),(R Z6897 u70 70),(R u68 Z608 68),(R u68 Z608 68)⟩,⟨(R u30 Z1622 30),(R (R Z7471 u44 44) u108 108),(R u30 Z1622 30),(R u30 Z1622 30)⟩,Z2829,Z5098⟩,⟨⟨(R u8 Z785 8),(R (R Z6999 u70 70) u98 98),(R u8 Z785 8),(R u8 Z785 8)⟩,⟨(R u37 Z1962 37),(R (R Z7747 u98 98) u104 104),(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u121 Z2979 121),Z5582⟩,⟨⟨Z1111,Z7109,Z1111,Z1111⟩,Z2371,Z3309,(R (R Z6070 u70 70) u104 104)⟩,⟨⟨(R u91 Z1379 91),(R (R Z7266 u74 74) u104 104),(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2642,Z3637,(R (R (R Z6374 u44 44) u82 82) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u66 Z182 66) 68),(R Z6546 u98 98),(R u68 (R u66 Z182 66) 68),(R u68 (R u66 Z182 66) 68)⟩,⟨(R u91 Z1426 91),(R (R Z7336 u44 44) u108 108),(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2670,Z3746⟩,⟨⟨Z672,(R Z6923 u70 70),Z672,Z672⟩,⟨Z1765,(R (R Z7545 u82 82) u104 104),Z1765,Z1765⟩,Z2871,Z5161⟩,⟨⟨(R Z908 u2 2),(R (R (R Z7019 u44 44) u70 70) u108 108),(R Z908 u2 2),(R Z908 u2 2)⟩,⟨(R u57 Z2070 57),(R (R (R Z7797 u44 44) u104 104) u108 108),(R u57 Z2070 57),(R u57 Z2070 57)⟩,(R u121 Z3142 121),Z5735⟩,⟨⟨Z1184,(R Z7148 u104 104),Z1184,Z1184⟩,Z2432,Z3384,(R Z6139 u104 104)⟩⟩,⟨⟨⟨(R u8 Z356 8),(R (R Z6629 u44 44) u108 108),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u30 Z1505 30),(R (R Z7378 u44 44) u108 108),(R u30 Z1505 30),(R u30 Z1505 30)⟩,(R u101 Z2729 101),Z3823⟩,⟨⟨(R u30 Z690 30),(R Z6942 u70 70),(R u30 Z690 30),(R u30 Z690 30)⟩,⟨(R u37 Z1875 37),(R Z7648 u98 98),(R u37 Z1875 37),(R u37 Z1875 37)⟩,Z2903,Z5404⟩,⟨⟨(R u68 Z1025 68),(R (R Z7039 u74 74) u82 82),(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨(R Z2220 u108 108),(R (R Z7820 u44 44) u108 108),(R Z2220 u108 108),(R Z2220 u108 108)⟩,(R Z3206 u94 94),Z5783⟩,⟨⟨Z1232,(R (R Z7178 u74 74) u98 98),Z1232,Z1232⟩,(R (R Z2486 u104 104) u108 108),Z3488,(R Z6220 u74 74)⟩⟩,⟨⟨⟨(R Z485 u2 2),Z6697,(R Z485 u2 2),(R Z485 u2 2)⟩,⟨(R u91 Z1584 91),(R (R Z7445 u98 98) u104 104),(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2797,Z4914⟩,⟨⟨Z757,(R (R (R Z6975 u44 44) u70 70) u108 108),Z757,Z757⟩,⟨(R u37 Z1910 37),(R (R Z7672 u44 44) u108 108),(R u37 Z1910 37),(R u37 Z1910 37)⟩,(R u121 Z2940 121),Z5468⟩,⟨⟨(R u21 Z1099 21),(R (R Z7075 u44 44) u108 108),(R u21 Z1099 21),(R u21 Z1099 21)⟩,Z2330,Z3270,(R Z6029 u70 70)⟩,⟨⟨Z1327,(R Z7229 u74 74),Z1327,Z1327⟩,(R (R Z2592 u82 82) u98 98),Z3574,(R Z6310 u98 98)⟩⟩,⟨⟨⟨Z631,(R (R Z6901 u70 70) u74 74),Z631,Z631⟩,⟨Z1641,(R (R Z7502 u82 82) u98 98),Z1641,Z1641⟩,Z2839,Z5105⟩,⟨⟨Z807,(R Z7003 u70 70),Z807,Z807⟩,⟨(R u37 Z1972 37),(R (R (R Z7752 u44 44) u98 98) u108 108),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u57 (R u27 Z3015 27) 57),Z5596⟩,⟨⟨(R u30 Z1115 30),Z7113,(R u30 Z1115 30),(R u30 Z1115 30)⟩,Z2377,Z3315,(R (R (R Z6076 u44 44) u70 70) u108 108)⟩,⟨⟨(R u91 Z1383 91),(R (R Z7270 u74 74) u104 104),(R u91 Z1383 91),(R u91 Z1383 91)⟩,Z2648,Z3645,(R Z6393 u82 82)⟩⟩⟩,⟨⟨⟨⟨Z300,Z6585,Z300,Z300⟩,⟨Z1446,(R (R Z7354 u98 98) u104 104),Z1446,Z1446⟩,Z2695,Z3763⟩,⟨⟨Z678,(R Z6927 u70 70),Z678,Z678⟩,⟨(R (R Z1813 u67 67) u97 97),(R (R (R Z7549 u44 44) u82 82) u108 108),(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,Z2876,Z5189⟩,⟨⟨(R u27 Z945 27),(R Z7023 u70 70),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z2117,(R (R (R Z7801 u44 44) u104 104) u108 108),Z2117,Z2117⟩,(R u121 Z3150 121),Z5748⟩,⟨⟨(R Z1198 u85 85),(R (R Z7152 u44 44) u108 108),(R Z1198 u85 85),(R Z1198 u85 85)⟩,Z2439,Z3415,(R Z6173 u74 74)⟩⟩,⟨⟨⟨(R u8 Z363 8),(R (R Z6640 u44 44) u108 108),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u30 Z1509 30),Z7390,(R u30 Z1509 30),(R u30 Z1509 30)⟩,Z2753,Z3833⟩,⟨⟨(R (R Z721 u70 70) u94 94),(R (R Z6950 u70 70) u82 82),(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,⟨(R u101 Z1889 101),Z7656,(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R u57 Z2928 57),Z5430⟩,⟨⟨(R u68 Z1035 68),(R (R (R Z7046 u44 44) u74 74) u108 108),(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨(R u37 Z2287 37),(R (R Z7830 u44 44) u108 108),(R u37 Z2287 37),(R u37 Z2287 37)⟩,Z3240,Z5848⟩,⟨⟨(R Z1250 u72 72),(R Z7184 u74 74),(R Z1250 u72 72),(R Z1250 u72 72)⟩,(R u121 Z2525 121),Z3508,Z6246⟩⟩,⟨⟨⟨(R u91 Z544 91),(R (R Z6887 u70 70) u82 82),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1591 91),(R (R (R Z7461 u44 44) u104 104) u108 108),(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2802,Z5073⟩,⟨⟨Z761,(R Z6979 u70 70),Z761,Z761⟩,⟨(R u37 Z1914 37),(R (R Z7733 u98 98) u104 104),(R u37 Z1914 37),(R u37 Z1914 37)⟩,(R u121 Z2944 121),Z5477⟩,⟨⟨(R u30 (R u21 Z1103 21) 30),Z7080,(R u30 (R u21 Z1103 21) 30),(R u30 (R u21 Z1103 21) 30)⟩,Z2350,Z3274,(R (R Z6034 u70 70) u74 74)⟩,⟨⟨(R (R Z1357 u74 74) u82 82),(R Z7233 u74 74),(R (R Z1357 u74 74) u82 82),(R (R Z1357 u74 74) u82 82)⟩,Z2606,Z3603,Z6333⟩⟩,⟨⟨⟨(R Z642 u5 5),(R (R Z6908 u70 70) u74 74),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R Z1653 u94 94),(R Z7507 u82 82),(R Z1653 u94 94),(R Z1653 u94 94)⟩,Z2859,Z5123⟩,⟨⟨Z816,(R Z7007 u70 70),Z816,Z816⟩,⟨(R u101 Z1996 101),(R Z7770 u104 104),(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u121 (R u91 Z3041 91) 121),Z5618⟩,⟨⟨(R u21 Z1151 21),(R Z7128 u98 98),(R u21 Z1151 21),(R u21 Z1151 21)⟩,Z2381,Z3323,(R Z6088 u70 70)⟩,⟨⟨(R u91 Z1388 91),(R (R (R Z7276 u44 44) u74 74) u108 108),(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2654,Z3666,(R Z6454 u98 98)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z6473,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u27 Z1399 27),(R Z7308 u82 82),(R u27 Z1399 27),(R u27 Z1399 27)⟩,Z2661,Z3691⟩,⟨⟨Z660,(R (R Z6913 u70 70) u74 74),Z660,Z660⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z7535 u82 82),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,Z2864,Z5144⟩,⟨⟨(R Z828 u72 72),(R (R Z7012 u70 70) u104 104),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u8 Z2021 8),(R (R Z7777 u44 44) u108 108),(R u8 Z2021 8),(R u8 Z2021 8)⟩,(R Z3101 u108 108),Z5649⟩,⟨⟨(R u21 Z1163 21),(R Z7134 u98 98),(R u21 Z1163 21),(R u21 Z1163 21)⟩,Z2403,Z3372,(R Z6103 u74 74)⟩⟩,⟨⟨⟨Z346,(R Z6606 u104 104),Z346,Z346⟩,⟨(R (R Z1494 u85 85) u94 94),(R (R (R Z7370 u44 44) u104 104) u108 108),(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,Z2700,Z3813⟩,⟨⟨(R u30 Z683 30),(R Z6934 u70 70),(R u30 Z683 30),(R u30 Z683 30)⟩,⟨Z1819,(R Z7562 u82 82),Z1819,Z1819⟩,Z2889,Z5308⟩,⟨⟨Z989,(R Z7030 u70 70),Z989,Z989⟩,⟨(R (R (R Z2169 u74 74) u98 98) u108 108),(R Z7809 u104 104),(R (R (R Z2169 u74 74) u98 98) u108 108),(R (R (R Z2169 u74 74) u98 98) u108 108)⟩,(R u30 Z3178 30),Z5757⟩,⟨⟨(R u8 Z1209 8),(R (R Z7157 u44 44) u108 108),(R u8 Z1209 8),(R u8 Z1209 8)⟩,Z2464,Z3436,(R (R Z6194 u74 74) u98 98)⟩⟩,⟨⟨⟨(R u1 Z408 1),Z6665,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u30 Z1519 30),(R Z7409 u82 82),(R u30 Z1519 30),(R u30 Z1519 30)⟩,Z2777,Z3861⟩,⟨⟨Z733,(R (R Z6955 u70 70) u82 82),Z733,Z733⟩,⟨(R u101 Z1901 101),(R Z7664 u104 104),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u121 Z2933 121),Z5441⟩,⟨⟨(R u21 (R Z1066 u5 5) 21),(R Z7058 u98 98),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,Z2299,Z3259,Z5890⟩,⟨⟨(R u57 (R u27 Z1267 27) 57),(R Z7196 u74 74),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,Z2557,Z3519,Z6278⟩⟩,⟨⟨⟨(R Z588 u44 44),(R (R (R Z6894 u44 44) u70 70) u108 108),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1606,(R (R Z7468 u44 44) u108 108),Z1606,Z1606⟩,Z2811,Z5093⟩,⟨⟨Z775,(R (R Z6995 u70 70) u98 98),Z775,Z775⟩,⟨(R u37 Z1959 37),(R (R Z7744 u98 98) u104 104),(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u121 Z2974 121),Z5528⟩,⟨⟨Z1108,(R Z7091 u82 82),Z1108,Z1108⟩,Z2358,Z3284,(R Z6042 u70 70)⟩,⟨⟨(R u27 Z1369 27),(R (R Z7257 u74 74) u104 104),(R u27 Z1369 27),(R u27 Z1369 27)⟩,Z2630,Z3632,(R (R Z6369 u82 82) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R (R Z6538 u98 98) u104 104),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u91 Z1422 91),(R Z7333 u98 98),(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2665,Z3737⟩,⟨⟨(R (R Z669 u69 69) u73 73),(R (R Z6918 u70 70) u82 82),(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R Z1734 u2 2),(R (R Z7542 u82 82) u104 104),(R Z1734 u2 2),(R Z1734 u2 2)⟩,Z2868,Z5153⟩,⟨⟨Z896,(R (R (R Z7016 u44 44) u70 70) u108 108),Z896,Z896⟩,⟨Z2032,(R (R Z7781 u44 44) u108 108),Z2032,Z2032⟩,(R u121 Z3136 121),Z5694⟩,⟨⟨Z1181,(R (R (R Z7145 u44 44) u104 104) u108 108),Z1181,Z1181⟩,Z2421,Z3378,Z6121⟩⟩,⟨⟨⟨(R (R Z350 u69 69) u72 72),(R Z6613 u104 104),(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,⟨(R u30 Z1501 30),(R Z7374 u104 104),(R u30 Z1501 30),(R u30 Z1501 30)⟩,(R u37 (R u21 Z2716 21) 37),Z3820⟩,⟨⟨(R u30 Z687 30),(R (R (R Z6939 u44 44) u70 70) u108 108),(R u30 Z687 30),(R u30 Z687 30)⟩,⟨(R u68 Z1854 68),(R (R Z7644 u98 98) u104 104),(R u68 Z1854 68),(R u68 Z1854 68)⟩,Z2896,Z5377⟩,⟨⟨(R Z1014 u4 4),(R Z7035 u70 70),(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨Z2214,(R Z7814 u104 104),Z2214,Z2214⟩,Z3196,Z5775⟩,⟨⟨Z1228,(R Z7173 u74 74),Z1228,Z1228⟩,(R (R Z2482 u104 104) u108 108),Z3446,(R (R (R Z6206 u44 44) u74 74) u108 108)⟩⟩,⟨⟨⟨Z478,Z6693,Z478,Z478⟩,⟨(R u30 Z1526 30),Z7429,(R u30 Z1526 30),(R u30 Z1526 30)⟩,Z2786,Z3875⟩,⟨⟨Z753,(R (R Z6972 u70 70) u98 98),Z753,Z753⟩,⟨(R u37 Z1907 37),(R (R Z7669 u44 44) u108 108),(R u37 Z1907 37),(R u37 Z1907 37)⟩,(R u121 Z2937 121),Z5452⟩,⟨⟨(R u21 Z1096 21),Z7070,(R u21 Z1096 21),(R u21 Z1096 21)⟩,(R u101 Z2311 101),Z3264,Z5930⟩,⟨⟨(R u121 (R u91 Z1293 91) 121),(R (R (R Z7207 u74 74) u82 82) u104 104),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,Z2578,Z3525,Z6288⟩⟩,⟨⟨⟨(R (R Z614 u74 74) u108 108),(R Z6898 u70 70),(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨Z1626,(R (R Z7472 u44 44) u108 108),Z1626,Z1626⟩,Z2830,Z5100⟩,⟨⟨(R u8 Z797 8),(R (R Z7000 u70 70) u98 98),(R u8 Z797 8),(R u8 Z797 8)⟩,⟨(R u37 Z1969 37),(R (R (R Z7748 u44 44) u98 98) u108 108),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u121 Z2981 121),Z5583⟩,⟨⟨(R u30 Z1112 30),(R Z7110 u104 104),(R u30 Z1112 30),(R u30 Z1112 30)⟩,Z2374,Z3311,(R (R Z6071 u70 70) u104 104)⟩,⟨⟨(R u91 Z1380 91),(R (R Z7267 u74 74) u104 104),(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2645,Z3639,(R Z6381 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u66 Z183 66) 68),(R Z6550 u98 98),(R u68 (R u66 Z183 66) 68),(R u68 (R u66 Z183 66) 68)⟩,⟨(R u91 Z1427 91),Z7338,(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2676,Z3750⟩,⟨⟨(R u30 Z674 30),(R (R Z6924 u70 70) u104 104),(R u30 Z674 30),(R u30 Z674 30)⟩,⟨Z1786,(R (R (R Z7546 u44 44) u82 82) u108 108),Z1786,Z1786⟩,Z2872,Z5174⟩,⟨⟨(R Z909 u2 2),(R (R (R Z7020 u44 44) u70 70) u108 108),(R Z909 u2 2),(R Z909 u2 2)⟩,⟨(R u57 Z2080 57),(R (R (R Z7798 u44 44) u104 104) u108 108),(R u57 Z2080 57),(R u57 Z2080 57)⟩,(R u121 Z3143 121),Z5736⟩,⟨⟨Z1194,(R Z7149 u104 104),Z1194,Z1194⟩,Z2435,Z3390,(R (R Z6141 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u8 Z357 8),(R (R Z6630 u44 44) u108 108),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u30 Z1506 30),(R (R Z7380 u44 44) u108 108),(R u30 Z1506 30),(R u30 Z1506 30)⟩,(R u101 Z2732 101),Z3824⟩,⟨⟨(R u30 Z691 30),(R Z6944 u70 70),(R u30 Z691 30),(R u30 Z691 30)⟩,⟨(R u37 Z1876 37),(R Z7652 u104 104),(R u37 Z1876 37),(R u37 Z1876 37)⟩,(R Z2910 u104 104),Z5405⟩,⟨⟨(R u68 Z1032 68),(R Z7041 u74 74),(R u68 Z1032 68),(R u68 Z1032 68)⟩,⟨Z2276,(R (R Z7824 u44 44) u108 108),Z2276,Z2276⟩,(R Z3208 u94 94),Z5798⟩,⟨⟨Z1234,(R (R Z7180 u74 74) u104 104),Z1234,Z1234⟩,(R (R Z2487 u104 104) u108 108),Z3491,(R Z6238 u82 82)⟩⟩,⟨⟨⟨(R u27 Z518 27),(R (R Z6884 u70 70) u74 74),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1585 91),(R (R (R Z7446 u44 44) u98 98) u108 108),(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2798,Z4917⟩,⟨⟨Z758,(R Z6976 u70 70),Z758,Z758⟩,⟨(R u37 Z1911 37),Z7673,(R u37 Z1911 37),(R u37 Z1911 37)⟩,(R u121 Z2941 121),Z5469⟩,⟨⟨(R u30 (R u21 Z1100 21) 30),Z7076,(R u30 (R u21 Z1100 21) 30),(R u30 (R u21 Z1100 21) 30)⟩,Z2336,Z3271,(R Z6030 u70 70)⟩,⟨⟨Z1331,(R (R Z7230 u74 74) u104 104),Z1331,Z1331⟩,(R (R Z2593 u82 82) u98 98),Z3598,(R Z6317 u104 104)⟩⟩,⟨⟨⟨Z637,(R (R (R Z6903 u70 70) u74 74) u82 82),Z637,Z637⟩,⟨Z1649,(R (R Z7504 u82 82) u104 104),Z1649,Z1649⟩,Z2853,Z5115⟩,⟨⟨Z809,(R Z7004 u70 70),Z809,Z809⟩,⟨(R u37 Z1973 37),(R (R (R Z7753 u44 44) u98 98) u108 108),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u121 (R u91 Z3029 91) 121),Z5601⟩,⟨⟨(R (R (R (R Z1142 u70 70) u82 82) u85 85) u94 94),Z7114,(R (R (R (R Z1142 u70 70) u82 82) u85 85) u94 94),(R (R (R (R Z1142 u70 70) u82 82) u85 85) u94 94)⟩,Z2378,Z3316,(R Z6082 u70 70)⟩,⟨⟨(R u91 Z1384 91),(R (R Z7271 u74 74) u104 104),(R u91 Z1384 91),(R u91 Z1384 91)⟩,Z2649,Z3649,(R Z6394 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u8 Z306 8),(R (R (R Z6601 u44 44) u104 104) u108 108),(R u8 Z306 8),(R u8 Z306 8)⟩,⟨Z1447,(R (R (R Z7355 u44 44) u98 98) u108 108),Z1447,Z1447⟩,Z2696,Z3773⟩,⟨⟨(R u30 Z679 30),(R Z6928 u70 70),(R u30 Z679 30),(R u30 Z679 30)⟩,⟨(R (R Z1814 u67 67) u97 97),(R (R (R Z7550 u44 44) u82 82) u108 108),(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,Z2878,Z5190⟩,⟨⟨(R u91 Z967 91),(R Z7025 u70 70),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z2135,(R (R (R Z7802 u44 44) u104 104) u108 108),Z2135,Z2135⟩,Z3158,Z5749⟩,⟨⟨(R Z1200 u85 85),(R (R Z7153 u44 44) u108 108),(R Z1200 u85 85),(R Z1200 u85 85)⟩,Z2443,Z3417,(R (R Z6178 u74 74) u82 82)⟩⟩,⟨⟨⟨(R u8 Z367 8),(R (R Z6642 u44 44) u108 108),(R u8 Z367 8),(R u8 Z367 8)⟩,⟨(R u30 Z1512 30),Z7397,(R u30 Z1512 30),(R u30 Z1512 30)⟩,Z2758,Z3835⟩,⟨⟨(R (R (R Z722 u70 70) u74 74) u94 94),(R (R (R Z6951 u70 70) u82 82) u104 104),(R (R (R Z722 u70 70) u74 74) u94 94),(R (R (R Z722 u70 70) u74 74) u94 94)⟩,⟨(R u101 Z1891 101),(R (R (R Z7660 u44 44) u104 104) u108 108),(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u57 Z2929 57),Z5431⟩,⟨⟨(R u21 Z1051 21),(R Z7047 u74 74),(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R u37 Z2290 37),Z7835,(R u37 Z2290 37),(R u37 Z2290 37)⟩,Z3245,Z5849⟩,⟨⟨(R Z1252 u72 72),(R Z7186 u74 74),(R Z1252 u72 72),(R Z1252 u72 72)⟩,Z2541,Z3510,(R Z6254 u98 98)⟩⟩,⟨⟨⟨(R u91 Z548 91),(R Z6889 u70 70),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1592 91),(R Z7462 u104 104),(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2803,Z5078⟩,⟨⟨Z764,(R Z6980 u70 70),Z764,Z764⟩,⟨(R u37 Z1915 37),(R Z7736 u98 98),(R u37 Z1915 37),(R u37 Z1915 37)⟩,(R u121 Z2945 121),Z5479⟩,⟨⟨(R u30 (R u21 Z1104 21) 30),(R Z7083 u82 82),(R u30 (R u21 Z1104 21) 30),(R u30 (R u21 Z1104 21) 30)⟩,Z2351,Z3275,(R (R Z6035 u70 70) u74 74)⟩,⟨⟨(R (R (R Z1358 u74 74) u82 82) u94 94),(R Z7234 u74 74),(R (R (R Z1358 u74 74) u82 82) u94 94),(R (R (R Z1358 u74 74) u82 82) u94 94)⟩,Z2621,Z3604,Z6341⟩⟩,⟨⟨⟨(R Z643 u5 5),(R (R (R Z6909 u70 70) u74 74) u104 104),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R Z1654 u94 94),(R (R Z7522 u82 82) u98 98),(R Z1654 u94 94),(R Z1654 u94 94)⟩,Z2860,Z5125⟩,⟨⟨Z819,(R Z7008 u70 70),Z819,Z819⟩,⟨(R u101 Z1997 101),(R Z7771 u104 104),(R u101 Z1997 101),(R u101 Z1997 101)⟩,Z3052,Z5621⟩,⟨⟨(R u21 Z1152 21),(R (R Z7129 u98 98) u104 104),(R u21 Z1152 21),(R u21 Z1152 21)⟩,Z2385,Z3325,(R Z6094 u70 70)⟩,⟨⟨(R u91 Z1390 91),(R Z7279 u74 74),(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2656,Z3668,Z6457⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z6474,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u27 Z1402 27),(R (R Z7310 u82 82) u98 98),(R u27 Z1402 27),(R u27 Z1402 27)⟩,Z2662,Z3694⟩,⟨⟨(R (R Z665 u69 69) u73 73),(R (R Z6915 u70 70) u74 74),(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R (R (R Z7539 u44 44) u82 82) u104 104) u108 108),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2865,Z5148⟩,⟨⟨(R Z829 u72 72),(R (R Z7013 u70 70) u104 104),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z2028,(R (R Z7778 u44 44) u108 108),Z2028,Z2028⟩,(R Z3102 u108 108),Z5656⟩,⟨⟨(R u21 Z1164 21),(R Z7137 u104 104),(R u21 Z1164 21),(R u21 Z1164 21)⟩,Z2406,Z3373,(R Z6104 u74 74)⟩⟩,⟨⟨⟨(R (R (R Z347 u67 67) u69 69) u72 72),(R Z6609 u104 104),(R (R (R Z347 u67 67) u69 69) u72 72),(R (R (R Z347 u67 67) u69 69) u72 72)⟩,⟨(R (R Z1495 u85 85) u94 94),(R Z7371 u104 104),(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,(R u37 Z2703 37),Z3816⟩,⟨⟨Z684,(R (R Z6936 u70 70) u98 98),Z684,Z684⟩,⟨Z1821,(R Z7563 u82 82),Z1821,Z1821⟩,Z2890,Z5309⟩,⟨⟨Z993,(R Z7031 u70 70),Z993,Z993⟩,⟨Z2170,(R Z7810 u104 104),Z2170,Z2170⟩,Z3186,Z5760⟩,⟨⟨(R u8 Z1218 8),Z7167,(R u8 Z1218 8),(R u8 Z1218 8)⟩,Z2465,Z3441,(R (R Z6201 u74 74) u104 104)⟩⟩,⟨⟨⟨(R u1 Z411 1),Z6673,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u30 Z1520 30),(R Z7424 u98 98),(R u30 Z1520 30),(R u30 Z1520 30)⟩,Z2778,Z3862⟩,⟨⟨Z739,(R (R Z6956 u70 70) u82 82),Z739,Z739⟩,⟨(R u101 (R (R Z1904 u69 69) u97 97) 101),(R Z7665 u104 104),(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u101 (R (R Z1904 u69 69) u97 97) 101)⟩,(R u121 Z2934 121),Z5443⟩,⟨⟨(R u21 (R Z1067 u5 5) 21),(R Z7060 u104 104),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,(R u101 Z2304 101),Z3260,Z5894⟩,⟨⟨(R u57 (R u27 Z1269 27) 57),(R Z7199 u74 74),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,Z2560,Z3521,Z6280⟩⟩,⟨⟨⟨(R (R Z590 u4 4) u44 44),(R Z6895 u70 70),(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,⟨(R u30 Z1620 30),(R (R Z7469 u44 44) u108 108),(R u30 Z1620 30),(R u30 Z1620 30)⟩,Z2815,Z5094⟩,⟨⟨Z776,(R (R Z6996 u70 70) u98 98),Z776,Z776⟩,⟨(R u37 Z1960 37),(R (R Z7745 u98 98) u104 104),(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u121 Z2975 121),Z5538⟩,⟨⟨(R u30 Z1109 30),(R Z7092 u82 82),(R u30 Z1109 30),(R u30 Z1109 30)⟩,Z2365,Z3297,(R (R Z6062 u70 70) u98 98)⟩,⟨⟨(R u27 Z1377 27),(R (R (R Z7258 u44 44) u74 74) u108 108),(R u27 Z1377 27),(R u27 Z1377 27)⟩,Z2632,Z3633,(R (R Z6370 u82 82) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R Z113 u4 4),(R (R Z6540 u98 98) u104 104),(R Z113 u4 4),(R Z113 u4 4)⟩,⟨(R u91 Z1423 91),Z7334,(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2666,Z3739⟩,⟨⟨(R (R Z670 u69 69) u73 73),(R Z6920 u70 70),(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R Z1735 u2 2),(R (R Z7543 u82 82) u104 104),(R Z1735 u2 2),(R Z1735 u2 2)⟩,Z2869,Z5154⟩,⟨⟨(R Z904 u2 2),(R (R (R Z7017 u44 44) u70 70) u108 108),(R Z904 u2 2),(R Z904 u2 2)⟩,⟨Z2064,Z7789,Z2064,Z2064⟩,(R u121 Z3137 121),Z5703⟩,⟨⟨Z1182,(R Z7146 u104 104),Z1182,Z1182⟩,Z2429,Z3380,(R Z6130 u98 98)⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),(R Z6621 u104 104),(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u30 Z1503 30),(R Z7376 u104 104),(R u30 Z1503 30),(R u30 Z1503 30)⟩,(R u37 (R u21 Z2719 21) 37),Z3821⟩,⟨⟨(R u30 Z688 30),(R Z6940 u70 70),(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z7645 u44 44) u98 98) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,Z2898,Z5378⟩,⟨⟨(R u68 Z1021 68),(R Z7036 u70 70),(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨(R Z2217 u108 108),(R Z7815 u104 104),(R Z2217 u108 108),(R Z2217 u108 108)⟩,Z3198,Z5776⟩,⟨⟨Z1229,(R (R Z7174 u74 74) u82 82),Z1229,Z1229⟩,(R (R Z2483 u104 104) u108 108),Z3447,(R (R (R Z6208 u44 44) u74 74) u108 108)⟩⟩,⟨⟨⟨(R Z480 u2 2),Z6694,(R Z480 u2 2),(R Z480 u2 2)⟩,⟨(R u27 Z1558 27),Z7430,(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2788,Z3881⟩,⟨⟨Z754,(R Z6973 u70 70),Z754,Z754⟩,⟨(R u37 Z1908 37),(R (R Z7670 u44 44) u108 108),(R u37 Z1908 37),(R u37 Z1908 37)⟩,(R u121 Z2938 121),Z5462⟩,⟨⟨(R u30 (R u21 Z1097 21) 30),(R Z7072 u98 98),(R u30 (R u21 Z1097 21) 30),(R u30 (R u21 Z1097 21) 30)⟩,(R u101 Z2317 101),Z3265,Z5934⟩,⟨⟨(R u30 Z1324 30),(R (R (R (R Z7208 u44 44) u74 74) u82 82) u108 108),(R u30 Z1324 30),(R u30 Z1324 30)⟩,(R (R Z2590 u82 82) u98 98),Z3536,(R Z6293 u82 82)⟩⟩,⟨⟨⟨Z618,(R Z6899 u70 70),Z618,Z618⟩,⟨Z1631,(R (R Z7473 u44 44) u108 108),Z1631,Z1631⟩,Z2831,Z5101⟩,⟨⟨Z804,(R (R Z7001 u70 70) u104 104),Z804,Z804⟩,⟨(R u37 Z1970 37),(R (R (R Z7750 u44 44) u98 98) u108 108),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u121 Z2982 121),Z5591⟩,⟨⟨(R u30 Z1113 30),(R (R Z7111 u44 44) u108 108),(R u30 Z1113 30),(R u30 Z1113 30)⟩,Z2375,Z3312,(R (R Z6072 u70 70) u104 104)⟩,⟨⟨(R u91 Z1381 91),(R (R Z7268 u74 74) u104 104),(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2646,Z3641,(R Z6382 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R (R u68 (R Z192 u67 67) 68) u72 72),(R Z6569 u104 104),(R (R u68 (R Z192 u67 67) 68) u72 72),(R (R u68 (R Z192 u67 67) 68) u72 72)⟩,⟨(R u91 Z1429 91),Z7339,(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z2687,Z3754⟩,⟨⟨Z676,(R (R (R Z6925 u44 44) u70 70) u108 108),Z676,Z676⟩,⟨Z1787,(R (R (R Z7547 u44 44) u82 82) u108 108),Z1787,Z1787⟩,Z2873,Z5187⟩,⟨⟨Z936,(R (R (R Z7021 u44 44) u70 70) u108 108),Z936,Z936⟩,⟨(R u121 Z2093 121),(R (R (R Z7799 u44 44) u104 104) u108 108),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z3144 121),Z5737⟩,⟨⟨(R Z1196 u85 85),(R Z7150 u104 104),(R Z1196 u85 85),(R Z1196 u85 85)⟩,Z2437,Z3403,(R (R Z6142 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u8 Z361 8),(R (R Z6632 u44 44) u108 108),(R u8 Z361 8),(R u8 Z361 8)⟩,⟨(R u30 Z1507 30),(R (R Z7381 u44 44) u108 108),(R u30 Z1507 30),(R u30 Z1507 30)⟩,(R u101 Z2734 101),Z3825⟩,⟨⟨Z701,(R (R Z6947 u70 70) u82 82),Z701,Z701⟩,⟨(R u37 Z1885 37),(R (R Z7653 u44 44) u108 108),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R Z2911 u104 104),Z5412⟩,⟨⟨Z1033,(R (R Z7043 u74 74) u98 98),Z1033,Z1033⟩,⟨(R u37 Z2278 37),(R (R Z7825 u44 44) u108 108),(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R Z3210 u94 94),Z5800⟩,⟨⟨Z1236,(R (R (R Z7181 u44 44) u74 74) u108 108),Z1236,Z1236⟩,Z2511,Z3495,(R Z6240 u82 82)⟩⟩,⟨⟨⟨(R u27 Z522 27),(R Z6885 u70 70),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1586 91),(R Z7453 u104 104),(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2800,Z5058⟩,⟨⟨Z759,(R Z6977 u70 70),Z759,Z759⟩,⟨(R u37 Z1912 37),Z7678,(R u37 Z1912 37),(R u37 Z1912 37)⟩,(R u121 Z2942 121),Z5470⟩,⟨⟨(R u21 Z1101 21),Z7077,(R u21 Z1101 21),(R u21 Z1101 21)⟩,Z2339,Z3272,(R Z6031 u70 70)⟩,⟨⟨(R (R (R Z1354 u74 74) u82 82) u94 94),(R (R (R Z7231 u44 44) u74 74) u108 108),(R (R (R Z1354 u74 74) u82 82) u94 94),(R (R (R Z1354 u74 74) u82 82) u94 94)⟩,Z2594,Z3601,(R (R Z6322 u44 44) u108 108)⟩⟩,⟨⟨⟨(R Z639 u5 5),(R (R Z6905 u70 70) u74 74),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1650,(R (R (R Z7505 u44 44) u82 82) u108 108),Z1650,Z1650⟩,Z2855,Z5117⟩,⟨⟨Z810,(R Z7005 u70 70),Z810,Z810⟩,⟨(R u37 Z1974 37),(R Z7757 u98 98),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u121 (R u91 Z3038 91) 121),Z5604⟩,⟨⟨(R (R (R (R Z1146 u70 70) u82 82) u85 85) u94 94),Z7115,(R (R (R (R Z1146 u70 70) u82 82) u85 85) u94 94),(R (R (R (R Z1146 u70 70) u82 82) u85 85) u94 94)⟩,Z2379,Z3317,(R Z6084 u70 70)⟩,⟨⟨(R u91 Z1385 91),(R (R (R Z7272 u44 44) u74 74) u108 108),(R u91 Z1385 91),(R u91 Z1385 91)⟩,Z2651,Z3661,(R Z6396 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u8 Z308 8),(R (R (R Z6602 u44 44) u104 104) u108 108),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u30 (R u21 Z1449 21) 30),(R Z7357 u98 98),(R u30 (R u21 Z1449 21) 30),(R u30 (R u21 Z1449 21) 30)⟩,Z2697,Z3799⟩,⟨⟨Z680,(R Z6930 u70 70),Z680,Z680⟩,⟨(R (R Z1815 u67 67) u97 97),(R (R (R Z7551 u44 44) u82 82) u108 108),(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,Z2879,Z5192⟩,⟨⟨(R u91 Z971 91),(R Z7026 u70 70),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z2140 u44 44),(R Z7803 u104 104),(R Z2140 u44 44),(R Z2140 u44 44)⟩,Z3172,Z5751⟩,⟨⟨Z1201,(R (R Z7154 u44 44) u108 108),Z1201,Z1201⟩,Z2444,Z3418,(R (R Z6180 u74 74) u82 82)⟩⟩,⟨⟨⟨(R u8 Z368 8),(R (R Z6645 u44 44) u108 108),(R u8 Z368 8),(R u8 Z368 8)⟩,⟨(R u30 Z1513 30),(R (R Z7403 u82 82) u104 104),(R u30 Z1513 30),(R u30 Z1513 30)⟩,Z2774,Z3840⟩,⟨⟨(R (R (R Z723 u70 70) u74 74) u94 94),(R (R (R (R Z6952 u44 44) u70 70) u82 82) u108 108),(R (R (R Z723 u70 70) u74 74) u94 94),(R (R (R Z723 u70 70) u74 74) u94 94)⟩,⟨(R u101 Z1892 101),(R Z7661 u104 104),(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u121 Z2930 121),Z5432⟩,⟨⟨(R u21 Z1055 21),(R Z7049 u74 74),(R u21 Z1055 21),(R u21 Z1055 21)⟩,⟨(R u37 Z2291 37),Z7838,(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3246,Z5851⟩,⟨⟨(R Z1253 u72 72),(R (R Z7188 u74 74) u82 82),(R Z1253 u72 72),(R Z1253 u72 72)⟩,Z2551,Z3512,(R Z6262 u104 104)⟩⟩,⟨⟨⟨(R u91 Z557 91),(R (R Z6891 u70 70) u98 98),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1596 91),(R Z7463 u104 104),(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2804,Z5089⟩,⟨⟨Z765,(R (R Z6992 u70 70) u98 98),Z765,Z765⟩,⟨(R u101 Z1939 101),(R (R (R (R Z7741 u44 44) u98 98) u104 104) u108 108),(R u101 Z1939 101),(R u101 Z1939 101)⟩,(R u57 Z2948 57),Z5493⟩,⟨⟨(R u21 Z1105 21),(R (R Z7085 u82 82) u98 98),(R u21 Z1105 21),(R u21 Z1105 21)⟩,Z2353,Z3281,(R (R Z6036 u70 70) u74 74)⟩,⟨⟨(R u27 Z1362 27),(R (R (R Z7249 u74 74) u98 98) u104 104),(R u27 Z1362 27),(R u27 Z1362 27)⟩,Z2623,Z3613,Z6345⟩⟩,⟨⟨⟨(R Z644 u5 5),(R (R (R (R Z6910 u44 44) u70 70) u74 74) u108 108),(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R Z1655 u94 94),(R (R (R Z7523 u82 82) u98 98) u104 104),(R Z1655 u94 94),(R Z1655 u94 94)⟩,Z2861,Z5126⟩,⟨⟨(R Z824 u72 72),(R (R (R (R Z7009 u44 44) u70 70) u104 104) u108 108),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u101 Z1998 101),(R Z7772 u104 104),(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R Z3076 u44 44),Z5634⟩,⟨⟨Z1158,(R (R (R Z7130 u44 44) u98 98) u108 108),Z1158,Z1158⟩,Z2386,Z3326,(R Z6096 u70 70)⟩,⟨⟨(R u91 Z1393 91),(R Z7292 u74 74),(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2658,Z3670,(R Z6461 u104 104)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z6486,(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,⟨(R u27 Z1403 27),(R (R Z7312 u82 82) u104 104),(R u27 Z1403 27),(R u27 Z1403 27)⟩,Z2663,Z3713⟩,⟨⟨(R (R Z666 u69 69) u73 73),(R (R Z6916 u70 70) u74 74),(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R (R Z7540 u82 82) u104 104),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,Z2866,Z5150⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R (R Z7014 u70 70) u104 104),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u8 Z2030 8),(R (R Z7779 u44 44) u108 108),(R u8 Z2030 8),(R u8 Z2030 8)⟩,(R u57 Z3117 57),Z5659⟩,⟨⟨Z1173,(R (R Z7138 u44 44) u108 108),Z1173,Z1173⟩,Z2407,Z3375,Z6110⟩⟩,⟨⟨⟨(R (R (R Z348 u67 67) u69 69) u72 72),(R Z6610 u104 104),(R (R (R Z348 u67 67) u69 69) u72 72),(R (R (R Z348 u67 67) u69 69) u72 72)⟩,⟨(R Z1496 u94 94),(R Z7372 u104 104),(R Z1496 u94 94),(R Z1496 u94 94)⟩,(R u37 (R u21 Z2710 21) 37),Z3817⟩,⟨⟨(R u30 Z685 30),(R Z6937 u70 70),(R u30 Z685 30),(R u30 Z685 30)⟩,⟨Z1824,(R Z7566 u82 82),Z1824,Z1824⟩,Z2892,Z5315⟩,⟨⟨Z1002,(R Z7032 u70 70),Z1002,Z1002⟩,⟨(R Z2193 u44 44),(R Z7812 u104 104),(R Z2193 u44 44),(R Z2193 u44 44)⟩,Z3187,Z5768⟩,⟨⟨(R u8 Z1220 8),Z7168,(R u8 Z1220 8),(R u8 Z1220 8)⟩,Z2471,Z3443,(R (R Z6202 u74 74) u104 104)⟩⟩,⟨⟨⟨Z429,Z6674,Z429,Z429⟩,⟨(R u30 Z1521 30),(R Z7426 u104 104),(R u30 Z1521 30),(R u30 Z1521 30)⟩,Z2779,Z3866⟩,⟨⟨Z751,(R (R Z6957 u70 70) u82 82),Z751,Z751⟩,⟨Z1905,(R (R Z7667 u44 44) u108 108),Z1905,Z1905⟩,(R u121 Z2935 121),Z5444⟩,⟨⟨(R u21 (R Z1068 u5 5) 21),(R (R Z7061 u44 44) u108 108),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,(R u101 Z2307 101),Z3262,(R Z5922 u104 104)⟩,⟨⟨(R u57 (R u27 Z1270 27) 57),(R Z7200 u74 74),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,Z2561,Z3522,Z6285⟩⟩,⟨⟨⟨(R u68 Z596 68),(R Z6896 u70 70),(R u68 Z596 68),(R u68 Z596 68)⟩,⟨(R u30 Z1621 30),(R (R Z7470 u44 44) u108 108),(R u30 Z1621 30),(R u30 Z1621 30)⟩,Z2827,Z5095⟩,⟨⟨Z777,(R (R Z6997 u70 70) u98 98),Z777,Z777⟩,⟨(R u37 Z1961 37),(R (R Z7746 u98 98) u104 104),(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u121 Z2976 121),Z5555⟩,⟨⟨(R u30 Z1110 30),(R Z7108 u98 98),(R u30 Z1110 30),(R u30 Z1110 30)⟩,Z2367,Z3303,(R (R Z6069 u70 70) u104 104)⟩,⟨⟨(R u91 Z1378 91),(R (R (R (R Z7265 u44 44) u74 74) u104 104) u108 108),(R u91 Z1378 91),(R u91 Z1378 91)⟩,Z2641,Z3635,(R (R Z6372 u82 82) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u66 Z181 66) 68),(R (R (R Z6544 u44 44) u98 98) u108 108),(R u68 (R u66 Z181 66) 68),(R u68 (R u66 Z181 66) 68)⟩,⟨(R u91 Z1424 91),(R Z7335 u104 104),(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2667,Z3742⟩,⟨⟨Z671,(R (R Z6922 u70 70) u98 98),Z671,Z671⟩,⟨(R Z1737 u2 2),(R (R Z7544 u82 82) u104 104),(R Z1737 u2 2),(R Z1737 u2 2)⟩,Z2870,Z5158⟩,⟨⟨(R Z906 u2 2),(R (R (R Z7018 u44 44) u70 70) u108 108),(R Z906 u2 2),(R Z906 u2 2)⟩,⟨(R u57 Z2067 57),Z7791,(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u121 Z3138 121),Z5734⟩,⟨⟨Z1183,(R Z7147 u104 104),Z1183,Z1183⟩,Z2430,Z3382,(R Z6137 u104 104)⟩⟩,⟨⟨⟨(R u8 Z355 8),(R Z6625 u104 104),(R u8 Z355 8),(R u8 Z355 8)⟩,⟨(R u30 Z1504 30),(R (R Z7377 u44 44) u108 108),(R u30 Z1504 30),(R u30 Z1504 30)⟩,(R u37 (R u21 Z2720 21) 37),Z3822⟩,⟨⟨Z689,(R Z6941 u70 70),Z689,Z689⟩,⟨(R u37 Z1874 37),(R Z7647 u98 98),(R u37 Z1874 37),(R u37 Z1874 37)⟩,Z2900,Z5379⟩,⟨⟨Z1022,(R Z7037 u74 74),Z1022,Z1022⟩,⟨(R Z2219 u108 108),(R (R Z7819 u44 44) u108 108),(R Z2219 u108 108),(R Z2219 u108 108)⟩,Z3201,Z5780⟩,⟨⟨Z1231,(R Z7176 u74 74),Z1231,Z1231⟩,(R Z2485 u104 104),Z3449,(R Z6218 u74 74)⟩⟩,⟨⟨⟨(R Z484 u2 2),Z6696,(R Z484 u2 2),(R Z484 u2 2)⟩,⟨(R u91 Z1580 91),Z7432,(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2792,Z4719⟩,⟨⟨Z755,(R (R Z6974 u70 70) u104 104),Z755,Z755⟩,⟨(R u37 Z1909 37),(R (R Z7671 u44 44) u108 108),(R u37 Z1909 37),(R u37 Z1909 37)⟩,(R u121 Z2939 121),Z5467⟩,⟨⟨(R u21 Z1098 21),(R Z7074 u104 104),(R u21 Z1098 21),(R u21 Z1098 21)⟩,Z2329,Z3269,Z5946⟩,⟨⟨(R u30 Z1325 30),(R (R Z7228 u74 74) u98 98),(R u30 Z1325 30),(R u30 Z1325 30)⟩,(R (R Z2591 u82 82) u98 98),Z3564,Z6301⟩⟩,⟨⟨⟨Z628,(R Z6900 u70 70),Z628,Z628⟩,⟨Z1640,Z7477,Z1640,Z1640⟩,Z2832,Z5102⟩,⟨⟨Z806,(R (R (R Z7002 u44 44) u70 70) u108 108),Z806,Z806⟩,⟨(R u37 Z1971 37),(R (R (R Z7751 u44 44) u98 98) u108 108),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u57 (R u27 Z3003 27) 57),Z5594⟩,⟨⟨Z1114,Z7112,Z1114,Z1114⟩,Z2376,Z3314,(R (R (R Z6074 u44 44) u70 70) u108 108)⟩,⟨⟨(R u91 Z1382 91),(R (R Z7269 u74 74) u104 104),(R u91 Z1382 91),(R u91 Z1382 91)⟩,Z2647,Z3642,(R Z6384 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R (R Z272 u2 2) u5 5),(R (R Z6574 u44 44) u108 108),(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u91 Z1430 91),(R Z7353 u98 98),(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2688,Z3756⟩,⟨⟨(R u30 Z677 30),(R Z6926 u70 70),(R u30 Z677 30),(R u30 Z677 30)⟩,⟨Z1788,(R (R (R Z7548 u44 44) u82 82) u108 108),Z1788,Z1788⟩,Z2875,Z5188⟩,⟨⟨(R u27 Z941 27),(R Z7022 u70 70),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u121 Z2102 121),(R (R (R Z7800 u44 44) u104 104) u108 108),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u121 Z3149 121),Z5747⟩,⟨⟨(R Z1197 u85 85),(R Z7151 u104 104),(R Z1197 u85 85),(R Z1197 u85 85)⟩,Z2438,Z3412,(R Z6169 u74 74)⟩⟩,⟨⟨⟨(R u8 Z362 8),(R (R Z6638 u44 44) u108 108),(R u8 Z362 8),(R u8 Z362 8)⟩,⟨(R u30 Z1508 30),Z7386,(R u30 Z1508 30),(R u30 Z1508 30)⟩,(R Z2748 u85 85),Z3830⟩,⟨⟨(R (R (R Z718 u70 70) u74 74) u94 94),(R (R (R Z6949 u70 70) u82 82) u98 98),(R (R (R Z718 u70 70) u74 74) u94 94),(R (R (R Z718 u70 70) u74 74) u94 94)⟩,⟨(R u37 (R Z1888 u5 5) 37),Z7655,(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩,(R u57 Z2925 57),Z5414⟩,⟨⟨(R u68 Z1034 68),(R (R Z7045 u74 74) u104 104),(R u68 Z1034 68),(R u68 Z1034 68)⟩,⟨(R u37 Z2285 37),(R (R Z7827 u44 44) u108 108),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3219,Z5847⟩,⟨⟨(R Z1248 u72 72),(R Z7182 u74 74),(R Z1248 u72 72),(R Z1248 u72 72)⟩,(R u121 Z2516 121),Z3496,Z6245⟩⟩,⟨⟨⟨(R u27 Z528 27),(R Z6886 u70 70),(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u91 Z1590 91),(R (R Z7454 u44 44) u108 108),(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2801,Z5069⟩,⟨⟨Z760,(R Z6978 u70 70),Z760,Z760⟩,⟨(R u37 Z1913 37),Z7680,(R u37 Z1913 37),(R u37 Z1913 37)⟩,(R u121 Z2943 121),Z5471⟩,⟨⟨(R u21 Z1102 21),Z7078,(R u21 Z1102 21),(R u21 Z1102 21)⟩,Z2342,Z3273,(R (R Z6033 u70 70) u74 74)⟩,⟨⟨(R (R Z1356 u74 74) u94 94),(R Z7232 u74 74),(R (R Z1356 u74 74) u94 94),(R (R Z1356 u74 74) u94 94)⟩,Z2600,Z3602,Z6325⟩⟩,⟨⟨⟨(R Z640 u5 5),(R (R (R Z6907 u70 70) u74 74) u98 98),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1652,(R Z7506 u82 82),Z1652,Z1652⟩,Z2857,Z5120⟩,⟨⟨Z813,(R Z7006 u70 70),Z813,Z813⟩,⟨(R u101 Z1995 101),(R (R (R Z7769 u44 44) u104 104) u108 108),(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u121 (R u91 Z3040 91) 121),Z5611⟩,⟨⟨Z1148,Z7116,Z1148,Z1148⟩,Z2380,Z3321,(R Z6086 u70 70)⟩,⟨⟨(R u91 Z1387 91),(R (R (R Z7275 u44 44) u74 74) u108 108),(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2652,Z3663,(R Z6397 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u8 Z310 8),(R (R (R Z6604 u44 44) u104 104) u108 108),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R u30 (R u21 Z1455 21) 30),(R Z7362 u104 104),(R u30 (R u21 Z1455 21) 30),(R u30 (R u21 Z1455 21) 30)⟩,Z2698,Z3810⟩,⟨⟨(R u30 Z681 30),(R Z6931 u70 70),(R u30 Z681 30),(R u30 Z681 30)⟩,⟨(R (R Z1817 u67 67) u97 97),(R Z7552 u82 82),(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,Z2886,Z5294⟩,⟨⟨(R u91 Z980 91),(R Z7027 u70 70),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R (R Z2165 u74 74) u98 98) u108 108),(R Z7806 u104 104),(R (R (R Z2165 u74 74) u98 98) u108 108),(R (R (R Z2165 u74 74) u98 98) u108 108)⟩,(R u30 Z3173 30),Z5755⟩,⟨⟨Z1206,(R (R Z7155 u44 44) u108 108),Z1206,Z1206⟩,Z2445,Z3432,(R Z6185 u74 74)⟩⟩,⟨⟨⟨(R u8 Z369 8),Z6653,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R u30 Z1517 30),(R (R (R Z7404 u44 44) u82 82) u108 108),(R u30 Z1517 30),(R u30 Z1517 30)⟩,Z2775,Z3841⟩,⟨⟨Z724,(R (R Z6953 u70 70) u82 82),Z724,Z724⟩,⟨(R u101 Z1895 101),(R Z7662 u104 104),(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u121 Z2931 121),Z5433⟩,⟨⟨(R u21 (R Z1063 u5 5) 21),(R Z7052 u74 74),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u37 Z2294 37),Z7848,(R u37 Z2294 37),(R u37 Z2294 37)⟩,Z3257,Z5857⟩,⟨⟨Z1254,(R (R Z7194 u74 74) u104 104),Z1254,Z1254⟩,Z2553,Z3515,(R (R Z6268 u44 44) u108 108)⟩⟩,⟨⟨⟨(R (R Z560 u67 67) u73 73),(R Z6892 u70 70),(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u91 Z1597 91),(R Z7464 u104 104),(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2805,Z5090⟩,⟨⟨Z768,(R (R (R Z6993 u70 70) u98 98) u104 104),Z768,Z768⟩,⟨(R (R (R Z1957 u70 70) u98 98) u104 104),(R (R Z7742 u98 98) u104 104),(R (R (R Z1957 u70 70) u98 98) u104 104),(R (R (R Z1957 u70 70) u98 98) u104 104)⟩,(R u57 Z2956 57),Z5497⟩,⟨⟨(R u30 Z1106 30),(R (R Z7087 u82 82) u104 104),(R u30 Z1106 30),(R u30 Z1106 30)⟩,Z2354,Z3282,(R Z6038 u70 70)⟩,⟨⟨(R u27 Z1367 27),(R (R (R (R Z7250 u44 44) u74 74) u98 98) u108 108),(R u27 Z1367 27),(R u27 Z1367 27)⟩,Z2626,Z3616,(R Z6354 u82 82)⟩⟩,⟨⟨⟨Z647,(R (R Z6911 u70 70) u74 74),Z647,Z647⟩,⟨(R Z1656 u94 94),(R (R (R (R Z7524 u44 44) u82 82) u98 98) u108 108),(R Z1656 u94 94),(R Z1656 u94 94)⟩,Z2862,Z5136⟩,⟨⟨(R Z825 u72 72),(R (R Z7010 u70 70) u104 104),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u101 Z1999 101),(R Z7774 u104 104),(R u101 Z1999 101),(R u101 Z1999 101)⟩,Z3089,Z5636⟩,⟨⟨(R u21 Z1161 21),(R Z7131 u98 98),(R u21 Z1161 21),(R u21 Z1161 21)⟩,Z2388,Z3341,(R Z6101 u74 74)⟩,⟨⟨(R u27 Z1396 27),(R (R Z7300 u44 44) u108 108),(R u27 Z1396 27),(R u27 Z1396 27)⟩,Z2659,Z3689,(R (R Z6466 u44 44) u108 108)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18878 ok18878)
