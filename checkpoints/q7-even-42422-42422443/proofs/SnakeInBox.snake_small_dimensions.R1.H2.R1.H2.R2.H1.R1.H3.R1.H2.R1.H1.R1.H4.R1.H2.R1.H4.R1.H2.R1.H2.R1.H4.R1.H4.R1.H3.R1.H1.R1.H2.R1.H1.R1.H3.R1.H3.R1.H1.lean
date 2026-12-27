import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s28922 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522875) (lf 118759872987196) (lf 57349)) (node (lf 125906229469349) (lf 12482723868) (lf 125906229469349) (lf 125906229469349)) (node (lf 4362592287) (lf 7084333445201925619756) (lf 4362592287) (lf 4362592287)) (node (lf 66527500738633) (lf 999883789067599898) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 110512261111941) (lf 3441021) (lf 110512261111941) (lf 110512261111941)) (node (lf 102815948431523) (lf 109964048269376) (lf 102815948431523) (lf 102815948431523)) (node (lf 1035945575395639430) (lf 1026930672914923592) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 2007219) (lf 84671925010446) (lf 2007219) (lf 2007219))) (node (node (lf 14429642899) (lf 117657073008668) (lf 14429642899) (lf 14429642899)) (node (lf 11879702701) (lf 9150539907251877609496) (lf 11879702701) (lf 11879702701)) (node (lf 122610110881943) (lf 16577052686) (lf 122610110881943) (lf 122610110881943)) (node (lf 17114816731) (lf 1044956069761974292) (lf 17114816731) (lf 17114816731))) (node (node (lf 122606352326807) (lf 105562445185088) (lf 122606352326807) (lf 122606352326807)) (node (lf 16711622837) (lf 1135032458745249820) (lf 16711622837) (lf 16711622837)) (node (lf 69825498701855) (lf 7969660047360073564168) (lf 69825498701855) (lf 69825498701855)) (node (lf 3293443) (lf 1071977668331552800) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1335435) (lf 3293523) (lf 1071977670881689670) (lf 1335435)) (node (lf 11745435815) (lf 116558836432926) (lf 11745435815) (lf 11745435815)) (node (lf 1581121) (lf 8412616112101741101100) (lf 1581121) (lf 1581121)) (node (lf 136904835899593) (lf 999892585160622122) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1215997190170861574) (lf 13087637548) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 97318390292621) (lf 139652204838996) (lf 97318390292621) (lf 97318390292621)) (node (lf 119310502125705) (lf 1035945568885276758) (lf 119310502125705) (lf 119310502125705)) (node (lf 8121131061) (lf 990900779202691086) (lf 8121131061) (lf 8121131061))) (node (node (lf 88520954912905) (lf 1144021518340046878) (lf 88520954912905) (lf 88520954912905)) (node (lf 31339638464533) (lf 864783491727163420) (lf 31339638464533) (lf 31339638464533)) (node (lf 53332287348761) (lf 12013928496) (lf 53332287348761) (lf 53332287348761)) (node (lf 1153060609606975708) (lf 8560081968405024210970) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 18144022470681) (lf 1026937276360065108) (lf 18144022470681) (lf 18144022470681)) (node (lf 103916399583387) (lf 774711501327269928) (lf 103916399583387) (lf 103916399583387)) (node (lf 70925010280481) (lf 7969732104954111623176) (lf 70925010280481) (lf 70925010280481)) (node (lf 3293455) (lf 13959987236) (lf 3293455) (lf 3293455)))) (node (node (node (lf 11074117765) (lf 3391845) (lf 15973613678) (lf 11074117765)) (node (lf 89464347826474012186542088) (lf 138549740404776) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 141300197728433) (lf 9150620983040286703660) (lf 141300197728433) (lf 141300197728433)) (node (lf 201218077802542) (lf 999907978323411014) (lf 201218077802542) (lf 201218077802542))) (node (node (lf 7748434236364146507923) (lf 15436636262) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 61026049810447) (lf 139654620758136) (lf 61026049810447) (lf 61026049810447)) (node (lf 128657491771530) (lf 891787497708085256) (lf 128657491771530) (lf 128657491771530)) (node (lf 16443416757) (lf 140747018862606) (lf 16443416757) (lf 16443416757))) (node (node (lf 32437673631771) (lf 954857688331354156) (lf 32437673631771) (lf 32437673631771)) (node (lf 516135) (lf 1116988373152940060) (lf 516135) (lf 516135)) (node (lf 119311441764553) (lf 16577658968) (lf 119311441764553) (lf 119311441764553)) (node (lf 140203773386943) (lf 8560289133987883630618) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 105563922088088) (lf 138551552344160) (lf 105563922088088) (lf 105563922088088)) (node (lf 68723570860085) (lf 7084387486198430908456) (lf 68723570860085) (lf 68723570860085)) (node (lf 13134604255219359170596) (lf 990900778800037896) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3522845) (lf 108863060230186) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13355901063) (lf 3359091) (lf 15973711982) (lf 13355901063)) (node (lf 6789194545579406164104) (lf 11677728814) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 827465) (lf 1135006070466150452) (lf 827465) (lf 827465)) (node (lf 17248936145) (lf 1153043559793819742) (lf 17248936145) (lf 17248936145))) (node (node (lf 117108257235077) (lf 1116999920173121560) (lf 117108257235077) (lf 117108257235077)) (node (lf 8781505959783715651750) (lf 7895963151853741735960) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 121510330785941) (lf 135801498337328) (lf 121510330785941) (lf 121510330785941)) (node (lf 141303956283609) (lf 936842190913880084) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 33537051025429) (lf 1035935128356700206) (lf 33537051025429) (lf 33537051025429)) (node (lf 2023575) (lf 1117002666804314140) (lf 2023575) (lf 2023575)) (node (lf 14832853147) (lf 972854494453497864) (lf 14832853147) (lf 14832853147)) (node (lf 70926620958785) (lf 8560136014899087638560) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 55528357437477) (lf 95667712540696) (lf 55528357437477) (lf 55528357437477)) (node (lf 139101174472891) (lf 9150539916047970631720) (lf 139101174472891) (lf 139101174472891)) (node (lf 131407277777063) (lf 891790800940744718) (lf 131407277777063) (lf 131407277777063)) (node (lf 3260715) (lf 990910677089189936) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 286739) (lf 3522881) (lf 130854501072956) (lf 286739)) (node (lf 125906229436549) (lf 786460) (lf 125906229436549) (lf 125906229436549)) (node (lf 8523341871) (lf 810742497369554988) (lf 8523341871) (lf 8523341871)) (node (lf 13282196222757368004680) (lf 114359947853856) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 900812293645844612) (lf 3408255) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 6862972516324592599178) (lf 136352327729216) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 4899528713) (lf 9150611991234194735176) (lf 4899528713) (lf 4899528713)) (node (lf 2023603) (lf 87970459942926) (lf 2023603) (lf 2023603))) (node (node (lf 1253401) (lf 125357412614172) (lf 1253401) (lf 1253401)) (node (lf 106114751766697) (lf 1026904284635856920) (lf 106114751766697) (lf 106114751766697)) (node (lf 122609976533143) (lf 1112511164086730778) (lf 122609976533143) (lf 122609976533143)) (node (lf 9372081034554964132026) (lf 127553281785876) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 87421577519247) (lf 1135014321366990912) (lf 87421577519247) (lf 87421577519247)) (node (lf 12416524441) (lf 1144052852273938460) (lf 12416524441) (lf 12416524441)) (node (lf 1576329145255452702) (lf 8781316786604770230280) (lf 1576329145255452702) (lf 1576329145255452702)) (node (lf 3547567) (lf 9445777888822361391136) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7158066364012550996100) (lf 3408215) (lf 130855172161606) (lf 7158066364012550996100)) (node (lf 15503515811) (lf 138549069316126) (lf 15503515811) (lf 15503515811)) (node (lf 70922862469153) (lf 8486457131592242069548) (lf 70922862469153) (lf 70922862469153)) (node (lf 15638012073) (lf 891809492638416944) (lf 15638012073) (lf 15638012073))) (node (node (lf 1215997190170861574) (lf 12483387450) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 103915728511141) (lf 15301640288) (lf 103915728511141) (lf 103915728511141)) (node (lf 128107132035209) (lf 1117018059967332448) (lf 128107132035209) (lf 128107132035209)) (node (lf 7852564565) (lf 1044949472289554446) (lf 7852564565) (lf 7852564565))) (node (node (lf 119307280490633) (lf 954855489308098600) (lf 119307280490633) (lf 119307280490633)) (node (lf 93091568025198314593337364) (lf 1026913080728420380) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 66526963769429) (lf 1112516664597741638) (lf 66526963769429) (lf 66526963769429)) (node (lf 1153060609204125884) (lf 990895282449776666) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 53328528793625) (lf 1144030866671910996) (lf 53328528793625) (lf 53328528793625)) (node (lf 7010609527555859234970) (lf 7084333443002902364200) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1859683) (lf 936842190108573704) (lf 1859683) (lf 1859683)) (node (lf 3227925) (lf 8781623046772594769956) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1006706695) (lf 3539303) (lf 14765719640) (lf 1006706695)) (node (lf 128104447402149) (lf 105564659515436) (lf 128104447402149) (lf 128104447402149)) (node (lf 141300197695649) (lf 9372080991117006307372) (lf 141300197695649) (lf 141300197695649)) (node (lf 16040943791) (lf 14765654156) (lf 16040943791) (lf 16040943791))) (node (node (lf 46731190542357) (lf 17047249022) (lf 46731190542357) (lf 46731190542357)) (node (lf 131403519221931) (lf 774702701744455704) (lf 131403519221931) (lf 131403519221931)) (node (lf 14430150867) (lf 1044933528968298504) (lf 14430150867) (lf 14430150867)) (node (lf 974951) (lf 936836693355659284) (lf 974951) (lf 974951))) (node (node (lf 1270046982769180699) (lf 1035935128222482476) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 1564857) (lf 1135006070465789980) (lf 1564857) (lf 1564857)) (node (lf 119311441666201) (lf 14899634270) (lf 119311441666201) (lf 119311441666201)) (node (lf 9445881518900173848766) (lf 130852219371546) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 105563922088088) (lf 1117018065000661092) (lf 105563922088088) (lf 105563922088088)) (node (lf 35738221977645) (lf 864783493874843688) (lf 35738221977645) (lf 35738221977645)) (node (lf 1099005867797004452) (lf 1044949471886901256) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3277089) (lf 14765342762) (lf 3277089) (lf 3277089)))) (node (node (node (lf 22541666164743) (lf 3375481) (lf 130856782774366) (lf 22541666164743)) (node (lf 8560118009301034123400) (lf 105565196386356) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 56630687899719) (lf 8486457139288823463994) (lf 56630687899719) (lf 56630687899719)) (node (lf 17248886961) (lf 15973056622) (lf 17248886961) (lf 17248886961))) (node (node (lf 954846693886673028) (lf 92368305192988) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 8781505959233624260750) (lf 9371702677753190219800) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1098999269854716114) (lf 14765416588) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 9445854497302812229816) (lf 990888684977258516) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 18144022454287) (lf 963877534721294388) (lf 18144022454287) (lf 18144022454287)) (node (lf 3825639465) (lf 1035944469373550620) (lf 3825639465) (lf 3825639465)) (node (lf 14698569883) (lf 1152998479548645384) (lf 14698569883) (lf 14698569883)) (node (lf 17249067261) (lf 8560181050895361425440) (lf 17249067261) (lf 17249067261))) (node (node (lf 88255274378863047984037892) (lf 116558433779736) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 106115557138605) (lf 1026913080728879144) (lf 106115557138605) (lf 106115557138605)) (node (lf 9076870068535266394310) (lf 891794099475628052) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3211569) (lf 999920075367235632) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1204357) (lf 3260741) (lf 1044949476047650886) (lf 1204357)) (node (lf 8412526037914533249156) (lf 16912449564) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12953575583) (lf 8412553061706957799468) (lf 12953575583) (lf 12953575583)) (node (lf 128108608659625) (lf 10738565152) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 1155211) (lf 3309953) (lf 1155211) (lf 1155211)) (node (lf 8633913991695749628042) (lf 126457259802696) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7047159881) (lf 963886874932985940) (lf 7047159881) (lf 7047159881)) (node (lf 1859795) (lf 93468018163726) (lf 1859795) (lf 1859795))) (node (node (lf 48930482233353) (lf 136352529055772) (lf 48930482233353) (lf 48930482233353)) (node (lf 864788446912544936) (lf 837756396002066460) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 9076798002144061472918) (lf 16577200160) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1711436586065756220) (lf 7969714100451206758426) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 122608365592719) (lf 109964249792584) (lf 122608365592719) (lf 122608365592719)) (node (lf 1531963) (lf 7895981169550786134046) (lf 1531963) (lf 1531963)) (node (lf 139652943790294) (lf 8781343808202534502408) (lf 139652943790294) (lf 139652943790294)) (node (lf 3227913) (lf 990888686051000356) (lf 3227913) (lf 3227913)))) (node (node (node (lf 73733) (lf 3277145) (lf 14497218648) (lf 73733)) (node (lf 8486285992611741450374) (lf 105564391079976) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 106115691421857) (lf 1026915279752134700) (lf 106115691421857) (lf 106115691421857)) (node (lf 16846282987) (lf 1044931879969292336) (lf 16846282987) (lf 16846282987))) (node (node (lf 783713206178758790) (lf 13423370312) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 846773498580123812) (lf 17046683744) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1044949476249747592) (lf 1144050653250650208) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16712114405) (lf 8560262105793049591822) (lf 16712114405) (lf 16712114405))) (node (node (lf 119309428007049) (lf 1026927928699289640) (lf 119309428007049) (lf 119309428007049)) (node (lf 134702859460773) (lf 900814488306286620) (lf 134702859460773) (lf 134702859460773)) (node (lf 66526963769417) (lf 122059750793310) (lf 66526963769417) (lf 66526963769417)) (node (lf 115457138711704186634747998) (lf 1044949473094860826) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 53330676293661) (lf 1117010364661170262) (lf 53330676293661) (lf 53330676293661)) (node (lf 9224227823600260169882) (lf 6862999535715749363752) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15369789603) (lf 7305703361494888349704) (lf 15369789603) (lf 15369789603)) (node (lf 3490073) (lf 130852890460196) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4764852231) (lf 3162479) (lf 8781650096957661364312) (lf 4764852231)) (node (lf 97318121808009) (lf 11543511084) (lf 97318121808009) (lf 97318121808009)) (node (lf 9445602264933595545760) (lf 8412616113201252728878) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 140203773485287) (lf 120960775716952) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 83418980732527781374738436) (lf 878296495538143256) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 96218744414351) (lf 963853888912588824) (lf 96218744414351) (lf 96218744414351)) (node (lf 14430134419) (lf 98415821291534) (lf 14430134419) (lf 14430134419)) (node (lf 2023655) (lf 8781370836397368541204) (lf 2023655) (lf 2023655))) (node (node (lf 120409073901723) (lf 1144021519279570988) (lf 120409073901723) (lf 120409073901723)) (node (lf 1564851) (lf 102261024309276) (lf 1564851) (lf 1564851)) (node (lf 136903761928345) (lf 16577790056) (lf 136903761928345) (lf 136903761928345)) (node (lf 70927023841377) (lf 90170691190816) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 11208532131) (lf 1135043458626453624) (lf 11208532131) (lf 11208532131)) (node (lf 68723839311901) (lf 8412616109902717845544) (lf 68723839311901) (lf 68723839311901)) (node (lf 134155989721252) (lf 1044956068956667912) (lf 134155989721252) (lf 134155989721252)) (node (lf 3260709) (lf 130853293113386) (lf 3260709) (lf 3260709)))) (node (node (node (lf 9740205152082650513412) (lf 3473785) (lf 140753058660456) (lf 9740205152082650513412)) (node (lf 32438747504683) (lf 109963645616186) (lf 32438747504683) (lf 32438747504683)) (node (lf 1468229559387742214) (lf 9298194943326812946490) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 130857454665904) (lf 990873291411587086) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 954862087250813060) (lf 107214061027356) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 35737416605737) (lf 864774697781821464) (lf 35737416605737) (lf 35737416605737)) (node (lf 1098999269854716052) (lf 135805256433768) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 8523849851) (lf 103364025614356) (lf 8523849851) (lf 8523849851))) (node (node (lf 52228882915351) (lf 1135014320561684532) (lf 52228882915351) (lf 52228882915351)) (node (lf 4362543129) (lf 1117010363385823260) (lf 4362543129) (lf 4362543129)) (node (lf 138553297944788) (lf 990869992474001416) (lf 138553297944788) (lf 138553297944788)) (node (lf 17249050873) (lf 13959954464) (lf 17249050873) (lf 17249050873))) (node (node (lf 99517145063587) (lf 126454038577176) (lf 99517145063587) (lf 99517145063587)) (node (lf 864795044787683500) (lf 8486529186987256873000) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 9076870067985174806694) (lf 9933258772) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3424565) (lf 8781650074967428808752) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1204359) (lf 3227975) (lf 8191327255104513048646) (lf 1204359)) (node (lf 3154452519) (lf 95668115193886) (lf 3154452519) (lf 3154452519)) (node (lf 17114325179) (lf 864785692898099244) (lf 17114325179) (lf 17114325179)) (node (lf 136904835915977) (lf 11007000612) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 9463480452) (lf 10604339230) (lf 9463480452) (lf 9463480452)) (node (lf 33538124898341) (lf 117661971955796) (lf 33538124898341) (lf 33538124898341)) (node (lf 119311039013063) (lf 1117009263874277460) (lf 119311039013063) (lf 119311039013063)) (node (lf 2007157) (lf 8560081961807954444302) (lf 2007157) (lf 2007157))) (node (node (lf 84122774184073) (lf 783713205909569566) (lf 84122774184073) (lf 84122774184073)) (node (lf 1532083) (lf 1144001175226662940) (lf 1532083) (lf 1532083)) (node (lf 66526426882133) (lf 1112485876392656938) (lf 66526426882133) (lf 66526426882133)) (node (lf 141304224719069) (lf 8191120065332397817882) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 8191210140627843104910) (lf 1135017070347386952) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 94905178124558541550665770) (lf 9150539910550412492830) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1144036915530088606) (lf 6493992579054663139336) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3162383) (lf 936857585150640164) (lf 3162383) (lf 3162383)))) (node (node (node (lf 9463472261) (lf 3375457) (lf 140752254009472) (lf 9463472261)) (node (lf 57727112224777) (lf 11275075624) (lf 57727112224777) (lf 57727112224777)) (node (lf 141300197744801) (lf 1144008871808598060) (lf 141300197744801) (lf 141300197744801)) (node (lf 1126030764498763946) (lf 12617613372) (lf 1126030764498763946) (lf 1126030764498763946))) (node (node (lf 10403094675) (lf 1138784) (lf 10403094675) (lf 10403094675)) (node (lf 1433647) (lf 139653278580836) (lf 1433647) (lf 1433647)) (node (lf 1925315) (lf 9372063007504822370404) (lf 1925315) (lf 1925315)) (node (lf 16980549845) (lf 8560289127390813863950) (lf 16980549845) (lf 16980549845))) (node (node (lf 7969822186296669536392) (lf 878300894926897196) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 9002857885867424759956) (lf 1116987273641295900) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 103972048137830297584173128) (lf 1704115) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 141304358887647) (lf 118757591285786) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 10625756967207516225564) (lf 125357412614240) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 35738222026781) (lf 8412526037910170271784) (lf 35738222026781) (lf 35738222026781)) (node (lf 1876069) (lf 96766150443016) (lf 1876069) (lf 1876069)) (node (lf 3277083) (lf 8560081977201117233194) (lf 3277083) (lf 3277083)))) (node (node (node (lf 13355786375) (lf 3285391) (lf 140751984918616) (lf 13355786375)) (node (lf 128104447385737) (lf 139649520484396) (lf 128104447385737) (lf 128104447385737)) (node (lf 1630403) (lf 7084387492795500675124) (lf 1630403) (lf 1630403)) (node (lf 1144045712696983726) (lf 127558113919080) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 83418980840616371656237060) (lf 963877532842246168) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 131403384971407) (lf 8412426949922274918424) (lf 131403384971407) (lf 131403384971407)) (node (lf 5973385237) (lf 135800021942298) (lf 5973385237) (lf 5973385237)) (node (lf 113643749955258445950943320) (lf 990882087907393556) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 981886983751221386) (lf 963877534318641198) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1564823) (lf 105559559241756) (lf 1564823) (lf 1564823)) (node (lf 1117012018828214424) (lf 17181892736) (lf 1117012018828214424) (lf 1117012018828214424)) (node (lf 70927023611969) (lf 8191147090228696973344) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 15235113123) (lf 10200776728) (lf 15235113123) (lf 15235113123)) (node (lf 95509714816837451367415836) (lf 9371846801737359360040) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 108203214755541699262988326) (lf 130851011411976) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3522857) (lf 8560181059691454447664) (lf 3522857) (lf 3522857)))) (node (node (node (lf 92919001325703) (lf 3219847) (lf 92919001325703) (lf 92919001325703)) (node (lf 1342104577880973346) (lf 126456320278586) (lf 1342104577880973346) (lf 1342104577880973346)) (node (lf 127008023044231) (lf 1144019866924875840) (lf 127008023044231) (lf 127008023044231)) (node (lf 2023669) (lf 6051225688587089690638) (lf 2023669) (lf 2023669))) (node (node (lf 10671562903) (lf 109960491499548) (lf 10671562903) (lf 10671562903)) (node (lf 1369129474381430828) (lf 9150485864056349065240) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 103367511432038939215151126) (lf 806241099852414990) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16980599019) (lf 13959856148) (lf 16980599019) (lf 16980599019))) (node (node (lf 88521357615247) (lf 107214866743354) (lf 88521357615247) (lf 88521357615247)) (node (lf 8120639513) (lf 138546787385372) (lf 8120639513) (lf 8120639513)) (node (lf 16913244372) (lf 6493920521460625080328) (lf 16913244372) (lf 16913244372)) (node (lf 1157564759124410560) (lf 118757993938976) (lf 1157564759124410560) (lf 1157564759124410560))) (node (node (lf 99517413531813) (lf 10603446300) (lf 99517413531813) (lf 99517413531813)) (node (lf 1135012671898681516) (lf 9298194933431208296488) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 57731273498665) (lf 891797398010511386) (lf 57731273498665) (lf 57731273498665)) (node (lf 3359031) (lf 140749300564016) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 155653) (lf 3309885) (lf 14765490236) (lf 155653)) (node (lf 125905424130181) (lf 12885426204) (lf 125905424130181) (lf 125905424130181)) (node (lf 8523358271) (lf 7379481350381815316524) (lf 8523358271) (lf 8523358271)) (node (lf 66527500738601) (lf 1044919785341386778) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 110512261243017) (lf 3539325) (lf 110512261243017) (lf 110512261243017)) (node (lf 129205167038635) (lf 116561118134336) (lf 129205167038635) (lf 129205167038635)) (node (lf 1646665) (lf 1117002666804510792) (lf 1646665) (lf 1646665)) (node (lf 2056439) (lf 9445426598155821203470) (lf 2056439) (lf 2056439))) (node (node (lf 10671546503) (lf 117660831105052) (lf 10671546503) (lf 10671546503)) (node (lf 106114751783081) (lf 963853889584152600) (lf 106114751783081) (lf 106114751783081)) (node (lf 119311441649815) (lf 114361222987796) (lf 119311441649815) (lf 119311441649815)) (node (lf 17114816699) (lf 14765162516) (lf 17114816699) (lf 17114816699))) (node (node (lf 105014166282383) (lf 107215269396544) (lf 105014166282383) (lf 105014166282383)) (node (lf 12953526441) (lf 1117019159478976540) (lf 12953526441) (lf 12953526441)) (node (lf 69825364418591) (lf 990873291008933896) (lf 69825364418591) (lf 69825364418591)) (node (lf 3318163) (lf 1153042461624369184) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1335443) (lf 3391829) (lf 122059079008326) (lf 1335443)) (node (lf 11342766215) (lf 117658348077086) (lf 11342766215) (lf 11342766215)) (node (lf 35738221944865) (lf 8486403088396713525292) (lf 35738221944865) (lf 35738221944865)) (node (lf 136904835899561) (lf 1044928581434409002) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 148436083138566) (lf 11678081070) (lf 148436083138566) (lf 148436083138566)) (node (lf 103915460059301) (lf 14362083414) (lf 103915460059301) (lf 103915460059301)) (node (lf 128106595147913) (lf 1117010363385905238) (lf 128106595147913) (lf 128106595147913)) (node (lf 8389566565) (lf 8560181040999756775438) (lf 8389566565) (lf 8389566565))) (node (node (lf 101715631349909) (lf 878296496611885096) (lf 101715631349909) (lf 101715631349909)) (node (lf 33538661720085) (lf 900812289282998300) (lf 33538661720085) (lf 33538661720085)) (node (lf 66526426882121) (lf 16577331248) (lf 66526426882121) (lf 66526426882121)) (node (lf 1153060609606975676) (lf 96767358402586) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 35736342749213) (lf 1035944475614822484) (lf 35736342749213) (lf 35736342749213)) (node (lf 138001394393243) (lf 8412490009113151242280) (lf 138001394393243) (lf 138001394393243)) (node (lf 12987084341976450662432) (lf 990882087102087176) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 3326223) (lf 990910676283883556) (lf 3326223) (lf 3326223)))) (node (node (node (lf 11074183301) (lf 3359079) (lf 17181573248) (lf 11074183301)) (node (lf 89464347826477860678582280) (lf 139649252048936) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 141300197728417) (lf 9371981911925203976236) (lf 141300197728417) (lf 141300197728417)) (node (lf 201219084509230) (lf 1044943974597197894) (lf 201219084509230) (lf 201219084509230))) (node (node (lf 1220629) (lf 16644137080) (lf 1220629) (lf 1220629)) (node (lf 97318524510375) (lf 139654889193596) (lf 97318524510375) (lf 97318524510375)) (node (lf 1712328) (lf 114361222889480) (lf 1712328) (lf 1712328)) (node (lf 9298276040562678857908) (lf 6493947549655459119124) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 32437539397651) (lf 954870334929666092) (lf 32437539397651) (lf 32437539397651)) (node (lf 516119) (lf 1135002771930857500) (lf 516119) (lf 516119)) (node (lf 136903762043093) (lf 135804586000478) (lf 136903762043093) (lf 136903762043093)) (node (lf 9445881521099734106334) (lf 122056126218266) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 10805821592) (lf 139647305891936) (lf 10805821592) (lf 10805821592)) (node (lf 33539064438813) (lf 7379535391378320605224) (lf 33539064438813) (lf 33539064438813)) (node (lf 128108474425509) (lf 8191246156226359771144) (lf 128108474425509) (lf 128108474425509)) (node (lf 3178785) (lf 972891880130543658) (lf 3178785) (lf 3178785)))) (node (node (node (lf 13356032135) (lf 3391859) (lf 17181671552) (lf 13356032135)) (node (lf 8560118009301034123428) (lf 126455514972206) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 6778691657) (lf 9298023806540972556346) (lf 6778691657) (lf 6778691657)) (node (lf 17248936113) (lf 15570403432) (lf 17248936113) (lf 17248936113))) (node (node (lf 117110136316053) (lf 1135014318682636312) (lf 117110136316053) (lf 117110136316053)) (node (lf 8781442908838841073806) (lf 756688306724732952) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 134705007239381) (lf 135802974732358) (lf 134705007239381) (lf 134705007239381)) (node (lf 136905641238745) (lf 7969759133148945661972) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 33537319477269) (lf 1116988374428614702) (lf 33537319477269) (lf 33537319477269)) (node (lf 9076653869361316282518) (lf 1135017065582231580) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14967070931) (lf 120955675410440) (lf 14967070931) (lf 14967070931)) (node (lf 14167680482238421270592) (lf 103364830920736) (lf 14167680482238421270592) (lf 14167680482238421270592))) (node (node (lf 55528894308389) (lf 98966247473176) (lf 55528894308389) (lf 55528894308389)) (node (lf 103916399665325) (lf 963862685677174824) (lf 103916399665325) (lf 103916399665325)) (node (lf 128108608413863) (lf 120955809660942) (lf 128108608413863) (lf 128108608413863)) (node (lf 3309867) (lf 8191327243009885143088) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1161947396767268868) (lf 3547567) (lf 140750105870396) (lf 1161947396767268868)) (node (lf 6641602578041397330052) (lf 15301640220) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8523341855) (lf 9150395803058917769260) (lf 8523341855) (lf 8523341855)) (node (lf 13282128667113555558440) (lf 120957017620512) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 7379454317793297612932) (lf 3441023) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 8633859947400709554314) (lf 138551351017536) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57730333745223) (lf 9150620998433449492552) (lf 57730333745223) (lf 57730333745223)) (node (lf 2056419) (lf 7969732108252646506510) (lf 2056419) (lf 2056419))) (node (node (lf 18143619751945) (lf 126453166161948) (lf 18143619751945) (lf 18143619751945)) (node (lf 11879686313) (lf 1116976278525444120) (lf 11879686313) (lf 11879686313)) (node (lf 9076798002144061571270) (lf 1112507865954451488) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2072701) (lf 130851816718356) (lf 2072701) (lf 2072701))) (node (node (lf 105014032031887) (lf 1144019867797536832) (lf 105014032031887) (lf 105014032031887)) (node (lf 16711622825) (lf 7822176178857304195102) (lf 16711622825) (lf 16711622825)) (node (lf 122610245099679) (lf 6051225685288554807304) (lf 122610245099679) (lf 122610245099679)) (node (lf 3383707) (lf 130852622024736) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1089541) (lf 3490135) (lf 120960776274008) (lf 1089541)) (node (lf 11745419399) (lf 139648580960286) (lf 11745419399) (lf 11745419399)) (node (lf 96718788228421268288241696) (lf 963864884700430380) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 136904835670185) (lf 972874285931233328) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 86871016292486) (lf 13087752250) (lf 86871016292486) (lf 86871016292486)) (node (lf 97318390243469) (lf 15435874400) (lf 97318390243469) (lf 97318390243469)) (node (lf 128107668906121) (lf 1135033558256894048) (lf 128107668906121) (lf 128107668906121)) (node (lf 7852564533) (lf 13959806990) (lf 7852564533) (lf 7852564533))) (node (node (lf 101715631349897) (lf 954870334661230632) (lf 101715631349897) (lf 101715631349897)) (node (lf 93091568007182266614972436) (lf 1035920280117379100) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 53332287332377) (lf 13289021510) (lf 53332287332377) (lf 53332287332377)) (node (lf 2089087) (lf 103364428267546) (lf 2089087) (lf 2089087))) (node (node (lf 53330676293663) (lf 117660831187030) (lf 53330676293663) (lf 53330676293663)) (node (lf 9224227824150620029098) (lf 7379481348182792060968) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6913040483) (lf 7969759126551875895304) (lf 6913040483) (lf 6913040483)) (node (lf 3277077) (lf 14765293604) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1543577607) (lf 3178857) (lf 1153042465382465624) (lf 1543577607)) (node (lf 97318121824393) (lf 109962706092076) (lf 97318121824393) (lf 97318121824393)) (node (lf 141300197630113) (lf 7896017207143898185774) (lf 141300197630113) (lf 141300197630113)) (node (lf 17114718439) (lf 122059750473822) (lf 17114718439) (lf 17114718439))) (node (node (lf 46732801155093) (lf 107212584484888) (lf 46732801155093) (lf 46732801155093)) (node (lf 97318524477583) (lf 783709901133414424) (lf 97318524477583) (lf 97318524477583)) (node (lf 14698586323) (lf 1112516660436992008) (lf 14698586323) (lf 14698586323)) (node (lf 974935) (lf 990879888884105236) (lf 974935) (lf 974935))) (node (node (lf 1270046982634954770) (lf 1116987274916986924) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 1515687) (lf 864793387331960860) (lf 1515687) (lf 1515687)) (node (lf 136903762026697) (lf 16577708126) (lf 136903762026697) (lf 136903762026697)) (node (lf 9408965512754617893054) (lf 6493992592248802672672) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 12886220952) (lf 1135032463510175844) (lf 12886220952) (lf 12886220952)) (node (lf 35738221977629) (lf 9150449844055423057960) (lf 35738221977629) (lf 35738221977629)) (node (lf 127558718603428) (lf 13959757832) (lf 127558718603428) (lf 127558718603428)) (node (lf 3178789) (lf 122057199960106) (lf 3178789) (lf 3178789)))) (node (node (node (lf 40134926082057) (lf 3408249) (lf 140752387571806) (lf 40134926082057)) (node (lf 8560118009301034107016) (lf 116560312827956) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1468229559387750471) (lf 9150539925943575281722) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 15638077617) (lf 17181016192) (lf 15638077617) (lf 15638077617))) (node (node (lf 954862087250813074) (lf 107213658325020) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1450033) (lf 8412490000317058220056) (lf 1450033) (lf 1450033)) (node (lf 990910679573217428) (lf 16577691788) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 9187586568371679461560) (lf 8191147083631627206676) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 52229017165851) (lf 107214464090164) (lf 52229017165851) (lf 52229017165851)) (node (lf 3825639449) (lf 1117009263874179100) (lf 3825639449) (lf 3825639449)) (node (lf 16846119067) (lf 5460875831733246869512) (lf 16846119067) (lf 16846119067)) (node (lf 141304359002305) (lf 108862389141536) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 88255274414894044026257412) (lf 117657945423896) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 139101174472885) (lf 1116985074618466344) (lf 139101174472885) (lf 139101174472885)) (node (lf 9076870068535266394278) (lf 120956212314132) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3244337) (lf 14765391920) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1335429) (lf 3293509) (lf 13960265798) (lf 1335429)) (node (lf 8412526040113556504708) (lf 17046683676) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 17114341567) (lf 9150422824656682041388) (lf 17114341567) (lf 17114341567)) (node (lf 16712016103) (lf 1153009474933358624) (lf 16712016103) (lf 16712016103))) (node (node (lf 1171595) (lf 13087473688) (lf 1171595) (lf 1171595)) (node (lf 1417261) (lf 136352864600136) (lf 1417261) (lf 1417261)) (node (lf 5973286921) (lf 8412679184486756958292) (lf 5973286921) (lf 5973286921)) (node (lf 1859763) (lf 936845489046159374) (lf 1859763) (lf 1859763))) (node (node (lf 84628054252200188107210772) (lf 138547794247708) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 434227) (lf 963857187447488540) (lf 434227) (lf 434227)) (node (lf 9076798001593970114710) (lf 12013830180) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141304224768221) (lf 87971265249306) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 7010483411371519295630) (lf 1026930679290298440) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 33539064422427) (lf 774706003769131038) (lf 33539064422427) (lf 33539064422427)) (node (lf 122610177982622) (lf 7969714090555602108424) (lf 122610177982622) (lf 122610177982622)) (node (lf 3260681) (lf 8191147092427720228900) (lf 3260681) (lf 3260681)))) (node (node (node (lf 2483200005) (lf 3277151) (lf 122060556337246) (lf 2483200005)) (node (lf 1384489) (lf 109962437656616) (lf 1384489) (lf 1384489)) (node (lf 141300197744829) (lf 1035922479141093420) (lf 141300197744829) (lf 141300197744829)) (node (lf 16040943787) (lf 11812306992) (lf 16040943787) (lf 16040943787))) (node (node (lf 1204243) (lf 14228217940) (lf 1204243) (lf 1204243)) (node (lf 792728653582860428) (lf 126459138850916) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1044953874296258696) (lf 1144052852273938528) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16712114389) (lf 118756785979406) (lf 16712114389) (lf 16712114389))) (node (node (lf 6789122479188201341064) (lf 1116985075893731368) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 134702322458773) (lf 954857684640038940) (lf 134702322458773) (lf 134702322458773)) (node (lf 53332287234073) (lf 127557308932200) (lf 53332287234073) (lf 53332287234073)) (node (lf 115457138711704186634747966) (lf 13959905306) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 53330676293657) (lf 1117010368419266646) (lf 53330676293657) (lf 53330676293657)) (node (lf 1548349) (lf 7084360464600666636328) (lf 1548349) (lf 1548349)) (node (lf 15772475619) (lf 7969786148149640167432) (lf 15772475619) (lf 15772475619)) (node (lf 3162395) (lf 140748495257636) (lf 3162395) (lf 3162395)))) (node (node (node (lf 9597689991) (lf 3211631) (lf 127557845188696) (lf 9597689991)) (node (lf 128104984289445) (lf 125355869110316) (lf 128104984289445) (lf 128104984289445)) (node (lf 9445602264933595480224) (lf 9150485876150976970798) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 131407411994799) (lf 1044953870201847896) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 83418980840616371656237074) (lf 878297595049787416) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 131403384971431) (lf 83569326391320) (lf 131403384971431) (lf 131403384971431)) (node (lf 14698569875) (lf 135799216635918) (lf 14698569875) (lf 14698569875)) (node (lf 2023639) (lf 6493992585651732906004) (lf 2023639) (lf 2023639))) (node (node (lf 837756402512576650) (lf 900815592314437678) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1466535) (lf 1026922976333217820) (lf 1466535) (lf 1466535)) (node (lf 977398781112287384) (lf 15973376110) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 70927023841345) (lf 936842191719186464) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 11476967587) (lf 1144050654123114616) (lf 11476967587) (lf 11476967587)) (node (lf 68723570810925) (lf 8486403086197690269736) (lf 68723570810925) (lf 68723570810925)) (node (lf 1892455) (lf 14765064200) (lf 1892455) (lf 1892455)) (node (lf 3309861) (lf 140748897910826) (lf 3309861) (lf 3309861)))) (node (node (node (lf 79791760605869319544422404) (lf 3506553) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1342097980676988962) (lf 116560715481146) (lf 1342097980676988962) (lf 1342097980676988962)) (node (lf 127008023060679) (lf 900825485033406528) (lf 127008023060679) (lf 127008023060679)) (node (lf 140753059315888) (lf 8559955861018387841038) (lf 140753059315888) (lf 140753059315888))) (node (node (lf 5838675991) (lf 107214463729692) (lf 5838675991) (lf 5838675991)) (node (lf 11215908654132681343016) (lf 7896107267041817853976) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1761367) (lf 1466508) (lf 1761367) (lf 1761367)) (node (lf 8389615675) (lf 990900779605344276) (lf 8389615675) (lf 8389615675))) (node (node (lf 52228882915343) (lf 1144021519816441908) (lf 52228882915343) (lf 52228882915343)) (node (lf 8120705081) (lf 1144031961552699420) (lf 8120705081) (lf 8120705081)) (node (lf 14832845012) (lf 8559928836122088685576) (lf 14832845012) (lf 14832845012)) (node (lf 141304224751809) (lf 990910676015448096) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 125905424130211) (lf 136349643374616) (lf 125905424130211) (lf 125905424130211)) (node (lf 1135012671898730676) (lf 9150611973642008690728) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 1908841) (lf 1153002877863591956) (lf 1908841) (lf 1908841)) (node (lf 3473717) (lf 127555160834096) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 1335431) (lf 3260743) (lf 118760544075846) (lf 1335431)) (node (lf 6912548903) (lf 102265185058846) (lf 6912548903) (lf 6912548903)) (node (lf 12819226783) (lf 9150449846254446313516) (lf 12819226783) (lf 12819226783)) (node (lf 16712016101) (lf 792727002301202474) (lf 16712016101) (lf 16712016101))) (node (node (lf 94567463469188) (lf 13087522846) (lf 94567463469188) (lf 94567463469188)) (node (lf 33538393350181) (lf 14227865684) (lf 33538393350181) (lf 33538393350181)) (node (lf 128107132035271) (lf 9150611997831264501844) (lf 128107132035271) (lf 128107132035271)) (node (lf 8389599349) (lf 96766553096206) (lf 8389599349) (lf 8389599349))) (node (node (lf 88520954929289) (lf 963877533244899358) (lf 88520954929289) (lf 88520954929289)) (node (lf 1466531) (lf 774711497837576220) (lf 1466531) (lf 1466531)) (node (lf 48934106603545) (lf 12013879338) (lf 48934106603545) (lf 48934106603545)) (node (lf 141304224719037) (lf 93468823470106) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 8191210140627843072142) (lf 1144024269602144328) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 94905178124558541550665754) (lf 1026907583170740254) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 70925010329689) (lf 6936714436824497684488) (lf 70925010329689) (lf 70925010329689)) (node (lf 3211535) (lf 108862657576996) (lf 3211535) (lf 3211535)))) (node (node (node (lf 10000343173) (lf 3440993) (lf 14899871838) (lf 10000343173)) (node (lf 57727649128457) (lf 125355600674856) (lf 57727649128457) (lf 57727649128457)) (node (lf 106115557171361) (lf 8486529189186280128556) (lf 106115557171361) (lf 106115557171361)) (node (lf 1957999) (lf 114362497990726) (lf 1957999) (lf 1957999))) (node (node (lf 14161191059) (lf 1597536) (lf 14161191059) (lf 14161191059)) (node (lf 26941189349391) (lf 136354877866086) (lf 26941189349391) (lf 26941189349391)) (node (lf 1925339) (lf 9372081021903331885156) (lf 1925339) (lf 1925339)) (node (lf 16980549813) (lf 122055320911886) (lf 16980549813) (lf 16980549813))) (node (node (lf 7969822190145161576584) (lf 837764098019508268) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 9002839869819446395028) (lf 1135001672419213340) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103971162662587912732344344) (lf 1704055) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 141304358887615) (lf 1044956070164627482) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 10625756967207516225560) (lf 126456924258400) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 68723839311931) (lf 9150395800859894513704) (lf 68723839311931) (lf 68723839311931)) (node (lf 7047258211) (lf 7969840191345168711688) (lf 7047258211) (lf 7047258211)) (node (lf 3293467) (lf 96768432144426) (lf 3293467) (lf 3293467)))) (node (node (node (lf 10134610055) (lf 3309935) (lf 14899970142) (lf 10134610055)) (node (lf 101716705222793) (lf 102266258800686) (lf 101716705222793) (lf 101716705222793)) (node (lf 1728707) (lf 9297996781644673400884) (lf 1728707) (lf 1728707)) (node (lf 17248936169) (lf 1802380) (lf 17248936169) (lf 17248936169))) (node (node (lf 99516071190675) (lf 107212585041944) (lf 99516071190675) (lf 99516071190675)) (node (lf 131403384938639) (lf 6641584554839210524696) (lf 131403384938639) (lf 131403384938639)) (node (lf 12544308436063486623764) (lf 135800424595488) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 113643749955258445950943288) (lf 8191093040436098662420) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 8043618172539877081226) (lf 95666840535086) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 2023615) (lf 1135012667535654940) (lf 2023615) (lf 2023615)) (node (lf 14967087323) (lf 639588122027474952) (lf 14967087323) (lf 14967087323)) (node (lf 70926889590881) (lf 8560081971703559094304) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 8338730055520019054755) (lf 86871619387416) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 95509714830349899516968988) (lf 7896161319033439420456) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 128108608643271) (lf 140746616209416) (lf 128108608643271) (lf 128108608643271)) (node (lf 3162411) (lf 108863462883376) (lf 3162411) (lf 3162411)))) (node (node (node (lf 110511187370119) (lf 3375485) (lf 110511187370119) (lf 110511187370119)) (node (lf 96218878664867) (lf 136351925076026) (lf 96218878664867) (lf 96218878664867)) (node (lf 1035945575462789314) (lf 9150539933640156676168) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 2056437) (lf 6493947546356924235790) (lf 2056437) (lf 2056437))) (node (node (lf 10268893319) (lf 109964249595932) (lf 10268893319) (lf 10268893319)) (node (lf 1369129474381430824) (lf 7896161310237346398232) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 122610110882003) (lf 114361222938638) (lf 122610110882003) (lf 122610110882003)) (node (lf 16980599003) (lf 118757188632596) (lf 16980599003) (lf 16980599003))) (node (node (lf 105014166282395) (lf 1135009370007896122) (lf 105014166282395) (lf 105014166282395)) (node (lf 12953526453) (lf 139646433230876) (lf 12953526453) (lf 12953526453)) (node (lf 1826911) (lf 6936642379230459625480) (lf 1826911) (lf 1826911)) (node (lf 3162371) (lf 8781623044573571514400) (lf 3162371) (lf 3162371))) (node (node (lf 95119098552453) (lf 11274616860) (lf 95119098552453) (lf 95119098552453)) (node (lf 1564735) (lf 9371981909726180720680) (lf 1564735) (lf 1564735)) (node (lf 66527500755017) (lf 114359545200666) (lf 66527500755017) (lf 66527500755017)) (node (lf 3408183) (lf 108864268189756) (lf 3408183) (lf 3408183)))))) (node (node (node (node (node (lf 155655) (lf 3350935) (lf 122058407919676) (lf 155655)) (node (lf 125906229502117) (lf 13422362652) (lf 125906229502117) (lf 125906229502117)) (node (lf 4228341791) (lf 6862999537914772619308) (lf 4228341791) (lf 4228341791)) (node (lf 57731139051561) (lf 10335911962) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 756688309476966532) (lf 3359103) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 129204361715875) (lf 12885688384) (lf 129204361715875) (lf 129204361715875)) (node (lf 5973286983) (lf 1144024264971386952) (lf 5973286983) (lf 5973286983)) (node (lf 2023651) (lf 7969714093854136991758) (lf 2023651) (lf 2023651))) (node (node (lf 14429708439) (lf 9328918556) (lf 14429708439) (lf 14429708439)) (node (lf 11879702697) (lf 8412679151501408124952) (lf 11879702697) (lf 11879702697)) (node (lf 122609976631495) (lf 12013699092) (lf 122609976631495) (lf 122609976631495)) (node (lf 16846250171) (lf 122055723565076) (lf 16846250171) (lf 16846250171))) (node (node (lf 122606352326799) (lf 1116998270033264704) (lf 122606352326799) (lf 122606352326799)) (node (lf 12953526425) (lf 1135043453861691420) (lf 12953526425) (lf 12953526425)) (node (lf 1576329145255452758) (lf 8191020976244990836744) (lf 1576329145255452758) (lf 1576329145255452758)) (node (lf 3416479) (lf 122056528871456) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1597587) (lf 3490133) (lf 127556637229126) (lf 1597587)) (node (lf 15503532199) (lf 10603986974) (lf 15503532199) (lf 15503532199)) (node (lf 70922862567473) (lf 9150485875051465343020) (lf 70922862567473) (lf 70922862567473)) (node (lf 16712016073) (lf 11409653802) (lf 16712016073) (lf 16712016073))) (node (node (lf 148437156880390) (lf 13087653934) (lf 148437156880390) (lf 148437156880390)) (node (lf 95119232770189) (lf 136353804124246) (lf 95119232770189) (lf 95119232770189)) (node (lf 128107668971721) (lf 1144031961552781398) (lf 128107668971721) (lf 128107668971721)) (node (lf 8389566549) (lf 108861181181966) (lf 8389566549) (lf 8389566549))) (node (node (lf 119307817394325) (lf 878300894658461736) (lf 119307817394325) (lf 119307817394325)) (node (lf 64324987297813) (lf 954855485616750620) (lf 64324987297813) (lf 64324987297813)) (node (lf 48934106505241) (lf 12617932860) (lf 48934106505241) (lf 48934106505241)) (node (lf 9445872513900345000124) (lf 8781442897289941483546) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 53328528793629) (lf 1117009265149542484) (lf 53328528793629) (lf 53328528793629)) (node (lf 105015911211163) (lf 8486276985408123666472) (lf 105015911211163) (lf 105015911211163)) (node (lf 12987084341976450662432) (lf 90169080578056) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 3178773) (lf 8191327236412815376420) (lf 3178773) (lf 3178773)))) (node (node (node (lf 738671712145571973) (lf 3424615) (lf 999920078051590232) (lf 738671712145571973)) (node (lf 97318121824421) (lf 95669054717996) (lf 97318121824421) (lf 97318121824421)) (node (lf 106115288670369) (lf 9298276000423524368428) (lf 106115288670369) (lf 106115288670369)) (node (lf 16040943847) (lf 13288702022) (lf 16040943847) (lf 16040943847))) (node (node (lf 29138736029715) (lf 16644595832) (lf 29138736029715) (lf 29138736029715)) (node (lf 105015240155307) (lf 711652306021744664) (lf 105015240155307) (lf 105015240155307)) (node (lf 5839167571) (lf 972875934930239496) (lf 5839167571) (lf 5839167571)) (node (lf 991351) (lf 84672327663636) (lf 991351) (lf 991351))) (node (node (lf 10404224882845128286226) (lf 94567328907308) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 93696104730989123072213014) (lf 837768490630152220) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 119311441764505) (lf 2023644) (lf 119311441764505) (lf 119311441764505)) (node (lf 9445881521099734106302) (lf 8781650062872800903194) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 105563922088088) (lf 139651063988320) (lf 105563922088088) (lf 105563922088088)) (node (lf 68723570860077) (lf 7822257249148155150376) (lf 68723570860077) (lf 68723570860077)) (node (lf 134705812644005) (lf 108860778528776) (lf 134705812644005) (lf 134705812644005)) (node (lf 3211553) (lf 13960036394) (lf 3211553) (lf 3211553)))) (node (node (node (lf 7305658333200028598407) (lf 3539315) (lf 127558247841886) (lf 7305658333200028598407)) (node (lf 8560081976655523119240) (lf 136351119769646) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1459221260487163908) (lf 8486403096093294919738) (lf 1459221260487163908) (lf 1459221260487163908)) (node (lf 16040730801) (lf 1071984264059142248) (lf 16040730801) (lf 16040730801))) (node (node (lf 117110136283269) (lf 1144021517937393688) (lf 117110136283269) (lf 117110136283269)) (node (lf 8781505959783715651726) (lf 8412471985918548705304) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 121510599237781) (lf 13960110220) (lf 121510599237781) (lf 121510599237781)) (node (lf 9445854497302812360920) (lf 93468420816916) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 10478020867438799962132) (lf 1135014320159031342) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1515577) (lf 116554675683356) (lf 1515577) (lf 1515577)) (node (lf 16846151899) (lf 1044912088491556872) (lf 16846151899) (lf 16846151899)) (node (lf 14167680481138641207360) (lf 936857584882204704) (lf 14167680481138641207360) (lf 14167680481138641207360))) (node (node (lf 55528894341157) (lf 105563317338136) (lf 55528894341157) (lf 55528894341157)) (node (lf 139100906021045) (lf 8412679160297501147176) (lf 139100906021045) (lf 139100906021045)) (node (lf 131407143526599) (lf 1044913188271620110) (lf 131407143526599) (lf 131407143526599)) (node (lf 3326251) (lf 118759067680816) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1106053) (lf 3178821) (lf 972891882009591878) (lf 1106053)) (node (lf 8412526040113757855906) (lf 15435874332) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12953575611) (lf 9297969755648862617644) (lf 12953575611) (lf 12953575611)) (node (lf 13282196222757233557544) (lf 999887087602483232) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 900812294652502150) (lf 3506559) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 8633913991695816810634) (lf 139650862661696) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 48933166964745) (lf 9298276015816687157320) (lf 48933166964745) (lf 48933166964745)) (node (lf 2056403) (lf 90169483231246) (lf 2056403) (lf 2056403))) (node (node (lf 48930482233365) (lf 126456924258332) (lf 48930482233365) (lf 48930482233365)) (node (lf 12953460909) (lf 1143997876692320280) (lf 12953460909) (lf 12953460909)) (node (lf 9076798002144061571222) (lf 1112511164489383968) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 14020102025499227619388) (lf 140747421515796) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 122606218076303) (lf 1144021520621748288) (lf 122606218076303) (lf 122606218076303)) (node (lf 16711622809) (lf 756691605259616286) (lf 16711622809) (lf 16711622809)) (node (lf 140202699612319) (lf 7969687068957837836296) (lf 140202699612319) (lf 140202699612319)) (node (lf 3178761) (lf 140748226822176) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1409359877) (lf 3178841) (lf 999917878491463768) (lf 1409359877)) (node (lf 15503581351) (lf 94569274638376) (lf 15503581351) (lf 15503581351)) (node (lf 96718788228421268019740704) (lf 8412679162496524402732) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 9150634525732254580904) (lf 120958091362352) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 95667109314694) (lf 12886040640) (lf 95667109314694) (lf 95667109314694)) (node (lf 103915728511117) (lf 16643981408) (lf 103915728511117) (lf 103915728511117)) (node (lf 1044953874766045382) (lf 1144040757645852768) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 7852433461) (lf 990910674807488526) (lf 7852433461) (lf 7852433461))) (node (node (lf 119307817394313) (lf 92368305651752) (lf 119307817394313) (lf 119307817394313)) (node (lf 101716973625493) (lf 1116985074618007580) (lf 101716973625493) (lf 101716973625493)) (node (lf 66526426865737) (lf 16577511494) (lf 66526426865737) (lf 66526426865737)) (node (lf 70927023726687) (lf 108861986488346) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 35736342732825) (lf 1026938375871692886) (lf 35736342732825) (lf 35736342732825)) (node (lf 9224227824150620029082) (lf 8412499016312405999656) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15504023779) (lf 93467615510536) (lf 15504023779) (lf 15504023779)) (node (lf 3293461) (lf 122056797306916) (lf 3293461) (lf 3293461)))) (node (node (node (lf 2617319431) (lf 3211625) (lf 8560289168072744091736) (lf 2617319431)) (node (lf 128104984289447) (lf 116559775957036) (lf 128104984289447) (lf 128104984289447)) (node (lf 7121298999747529801888) (lf 8486367060699206123566) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 16040911023) (lf 127557308612712) (lf 16040911023) (lf 16040911023))) (node (node (lf 46732801187861) (lf 878288798956634136) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015240155279) (lf 810731499300290584) (lf 105015240155279) (lf 105015240155279)) (node (lf 14295916691) (lf 12013600776) (lf 14295916691) (lf 14295916691)) (node (lf 2040055) (lf 8560009907512451268628) (lf 2040055) (lf 2040055))) (node (node (lf 1270046982769172498) (lf 1116999921515298860) (lf 1270046982769172498) (lf 1270046982769172498)) (node (lf 1515671) (lf 900822184887795740) (lf 1515671) (lf 1515671)) (node (lf 119311307448473) (lf 1153057309192093790) (lf 119311307448473) (lf 119311307448473)) (node (lf 2105473) (lf 936838893184253984) (lf 2105473) (lf 2105473))) (node (node (lf 1335331) (lf 1144039662764933220) (lf 1335331) (lf 1335331)) (node (lf 68723839311925) (lf 9298023796645367906344) (lf 68723839311925) (lf 68723839311925)) (node (lf 1099005867797004452) (lf 8191327221019652587528) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3195173) (lf 8781650071668893925418) (lf 3195173) (lf 3195173)))) (node (node (node (lf 9740061028098481635332) (lf 3424633) (lf 9445804944504986124382) (lf 9740061028098481635332)) (node (lf 1400875) (lf 138550545711156) (lf 1400875) (lf 1400875)) (node (lf 1468220762355195910) (lf 1035930175722487866) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 17248690353) (lf 1153052355886841966) (lf 17248690353) (lf 17248690353))) (node (node (lf 7822230218758660702340) (lf 94567328481308) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 26941189365801) (lf 7084333434206809341976) (lf 26941189365801) (lf 26941189365801)) (node (lf 1098997070630109332) (lf 122057804316766) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 9445854497302006923448) (lf 96766955749396) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 52229017165847) (lf 1026927929504596020) (lf 52229017165847) (lf 52229017165847)) (node (lf 8120639541) (lf 1135023662652096540) (lf 8120639541) (lf 8120639541)) (node (lf 9224371956933029675162) (lf 6051171642093026263048) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17249067257) (lf 972891879459455008) (lf 17249067257) (lf 17249067257))) (node (node (lf 88255274414894044227608580) (lf 10201333784) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 139101174472877) (lf 1134999473396383784) (lf 139101174472877) (lf 139101174472877)) (node (lf 9076843046387410583718) (lf 999880490532716564) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3309873) (lf 8560289146082511536176) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1597573) (lf 3162439) (lf 1071971073811923014) (lf 1597573)) (node (lf 8412526040113757855876) (lf 92369580261406) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 12819325103) (lf 9297996777246626889772) (lf 12819325103) (lf 12819325103)) (node (lf 15638257865) (lf 891802895568650276) (lf 15638257865) (lf 15638257865))) (node (node (lf 1269899) (lf 1138716) (lf 1269899) (lf 1269899)) (node (lf 26941055131685) (lf 138551887888456) (lf 26941055131685) (lf 26941055131685)) (node (lf 7047028745) (lf 9150548947436481200212) (lf 7047028745) (lf 7047028745)) (node (lf 1728691) (lf 990888684574605326) (lf 1728691) (lf 1728691))) (node (node (lf 84628054252200188107210760) (lf 138551552344092) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 483379) (lf 86867861291036) (lf 483379) (lf 483379)) (node (lf 1777753) (lf 16577232932) (lf 1777753) (lf 1777753)) (node (lf 141304224768189) (lf 7969732114849716273178) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 8191075032088930599054) (lf 1117002668079775816) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 34638576050203) (lf 9371720695450234617886) (lf 34638576050203) (lf 34638576050203)) (node (lf 139652943790238) (lf 8560009900915381501960) (lf 139652943790238) (lf 139652943790238)) (node (lf 3293449) (lf 96768029491236) (lf 3293449) (lf 3293449)))) (node (node (node (lf 172037) (lf 3318163) (lf 127558114476136) (lf 172037)) (node (lf 26940786647049) (lf 116559507521576) (lf 26940786647049) (lf 26940786647049)) (node (lf 106115691323553) (lf 1116987273641721900) (lf 106115691323553) (lf 106115691323553)) (node (lf 15772442795) (lf 120958896668732) (lf 15772442795) (lf 15772442795))) (node (node (lf 1812111379) (lf 14228676692) (lf 1812111379) (lf 1812111379)) (node (lf 846773498580123788) (lf 136354743648356) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1044953874766045320) (lf 9150621013826612281444) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 16712114357) (lf 1044956069359321102) (lf 16712114357) (lf 16712114357))) (node (node (lf 7969714099905612644488) (lf 1135014319756378152) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 6936804533563976614036) (lf 94564442800156) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 66526963769369) (lf 135805256990824) (lf 66526963769369) (lf 66526963769369)) (node (lf 115457138711704186634616894) (lf 990910675612794906) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 10625612834976808796184) (lf 1135024766928781398) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 35738222026805) (lf 7896017203845363302440) (lf 35738222026805) (lf 35738222026805)) (node (lf 15504007331) (lf 990888684171952136) (lf 15504007331) (lf 15504007331)) (node (lf 3195163) (lf 936845490925207594) (lf 3195163) (lf 3195163)))) (node (node (node (lf 10134560903) (lf 3244399) (lf 8781695132953935151192) (lf 10134560903)) (node (lf 101716168319113) (lf 136350985551916) (lf 101716168319113) (lf 101716168319113)) (node (lf 9445602264933327044768) (lf 9150620984139798331438) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 140203773485231) (lf 14496661592) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 83418980840614172431630340) (lf 878300893584719896) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 105015105904783) (lf 1026904284635299864) (lf 105015105904783) (lf 105015105904783)) (node (lf 8043744303020015894674) (lf 135799619289108) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2039929) (lf 936838892378947604) (lf 2039929) (lf 2039929))) (node (node (lf 981871590588432522) (lf 900827139535339566) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1466519) (lf 1116994970222805020) (lf 1466519) (lf 1466519)) (node (lf 1117012018962530456) (lf 16577839214) (lf 1117012018962530456) (lf 1117012018962530456)) (node (lf 70927023808609) (lf 93469226123296) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 15235063971) (lf 1144050657881211000) (lf 15235063971) (lf 15235063971)) (node (lf 68723570810909) (lf 9150485872852442087464) (lf 68723570810909) (lf 68723570810909)) (node (lf 61029942616135) (lf 122054918258696) (lf 61029942616135) (lf 61029942616135)) (node (lf 3424553) (lf 103365904662576) (lf 3424553) (lf 3424553)))) (node (node (node (lf 9740205152083657170950) (lf 3539321) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 1342104577880981547) (lf 12483035194) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 118210990497927) (lf 1116998268757999680) (lf 118210990497927) (lf 118210990497927)) (node (lf 1007699) (lf 81373390077966) (lf 1007699) (lf 1007699))) (node (node (lf 5838725143) (lf 102263909990428) (lf 5838725143) (lf 5838725143)) (node (lf 11215908654132681343016) (lf 900803494800850968) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 52232775721043) (lf 2023564) (lf 52232775721043) (lf 52232775721043)) (node (lf 8523833403) (lf 108861583835156) (lf 8523833403) (lf 8523833403))) (node (node (lf 52228882882575) (lf 954865384912748602) (lf 52228882882575) (lf 52228882882575)) (node (lf 3825541145) (lf 126450683084828) (lf 3825541145) (lf 3825541145)) (node (lf 16913244378) (lf 78074452492296) (lf 16913244378) (lf 16913244378)) (node (lf 17249050817) (lf 8191327234213792120864) (lf 17249050817) (lf 17249050817))) (node (node (lf 99517413499043) (lf 138548666662936) (lf 99517413499043) (lf 99517413499043)) (node (lf 1135012671898730668) (lf 9371972902526925963304) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 66527500755045) (lf 738675010679635994) (lf 66527500755045) (lf 66527500755045)) (node (lf 3506485) (lf 8781695110963702595632) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1597575) (lf 3293511) (lf 1044956073117417542) (lf 1597575)) (node (lf 6912598055) (lf 105563719991326) (lf 6912598055) (lf 6912598055)) (node (lf 17114325167) (lf 9298023798844391161900) (lf 17114325167) (lf 17114325167)) (node (lf 15638241481) (lf 846770197829746730) (lf 15638241481) (lf 15638241481))) (node (node (lf 11543879818) (lf 13087604776) (lf 11543879818) (lf 11543879818)) (node (lf 97318390292645) (lf 136353669906516) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912455614601) (lf 9298194957620464107604) (lf 114912455614601) (lf 114912455614601)) (node (lf 8121131109) (lf 8560136005003482988558) (lf 8121131109) (lf 8121131109))) (node (node (lf 119307817394327) (lf 107212987695134) (lf 119307817394327) (lf 119307817394327)) (node (lf 1466515) (lf 810740295393411100) (lf 1466515) (lf 1466515)) (node (lf 53332287348809) (lf 891811144321777712) (lf 53332287348809) (lf 53332287348809)) (node (lf 141304224522429) (lf 7969786158045244817434) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 8191210140077751713934) (lf 963886881576763476) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 94905178124557991190806554) (lf 6862963506918730334248) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 53332690018337) (lf 7305649318299359805448) (lf 53332690018337) (lf 53332690018337)) (node (lf 3244303) (lf 972891879727890468) (lf 3244303) (lf 3244303)))) (node (node (node (lf 11074084997) (lf 3490145) (lf 15570960488) (lf 11074084997)) (node (lf 89462576903014139050622984) (lf 126455112319016) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 141300197728441) (lf 9150611975841031946284) (lf 141300197728441) (lf 141300197728441)) (node (lf 69826438291503) (lf 972886380559138886) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10403111059) (lf 15301959780) (lf 10403111059) (lf 10403111059)) (node (lf 61026184060971) (lf 138553901154406) (lf 61026184060971) (lf 61026184060971)) (node (lf 1794187) (lf 806234502379896840) (lf 1794187) (lf 1794187)) (node (lf 16443547861) (lf 127552879132686) (lf 16443547861) (lf 16443547861))) (node (node (lf 7969822190145161560200) (lf 878304193461829676) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 9002857884217955877012) (lf 810743593928343580) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103972048137830297584074776) (lf 2023632) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 141304358756543) (lf 14765211674) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 10625756967207516209176) (lf 136348770959456) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 33539064504365) (lf 9297969753449839362088) (lf 33539064504365) (lf 33539064504365)) (node (lf 6778806309) (lf 103363220307976) (lf 6778806309) (lf 6778806309)) (node (lf 3326235) (lf 7969840210036866383914) (lf 3326235) (lf 3326235)))) (node (node (node (lf 11208351879) (lf 3342703) (lf 1153043565162528862) (lf 11208351879)) (node (lf 128105521225897) (lf 105564793733166) (lf 128105521225897) (lf 128105521225897)) (node (lf 1859779) (lf 864790090944610356) (lf 1859779) (lf 1859779)) (node (lf 16040927441) (lf 1044957168736731230) (lf 16040927441) (lf 16040927441))) (node (node (lf 117108257235091) (lf 1026927927625547800) (lf 117108257235091) (lf 117108257235091)) (node (lf 131404458745999) (lf 6862945483724127797272) (lf 131404458745999) (lf 131404458745999)) (node (lf 121510599237843) (lf 135801095684138) (lf 121510599237843) (lf 121510599237843)) (node (lf 113643749955258445950812216) (lf 90169885884436) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 18143888236565) (lf 107214061436974) (lf 18143888236565) (lf 18143888236565)) (node (lf 1368215) (lf 1026930672914726940) (lf 1368215) (lf 1368215)) (node (lf 14832853203) (lf 666609719791747080) (lf 14832853203) (lf 14832853203)) (node (lf 70926889590849) (lf 96767761055776) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 1351717) (lf 92369177608216) (lf 1351717) (lf 1351717)) (node (lf 106115557187765) (lf 954855486422417448) (lf 106115557187765) (lf 106115557187765)) (node (lf 128108608643239) (lf 9445804897225986129928) (lf 128108608643239) (lf 128108608643239)) (node (lf 3195179) (lf 972891880533196848) (lf 3195179) (lf 3195179)))) (node (node (node (lf 92919001325701) (lf 3391869) (lf 92919001325701) (lf 92919001325701)) (node (lf 102816082665643) (lf 138550948364346) (lf 102816082665643) (lf 102816082665643)) (node (lf 963880284776317062) (lf 963880277863219272) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 2007267) (lf 7969687072256372719630) (lf 2007267) (lf 2007267))) (node (node (lf 14429659287) (lf 116557561364508) (lf 14429659287) (lf 14429659287)) (node (lf 1369129474381414440) (lf 954846690329395224) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 119311441748167) (lf 1112516660839645198) (lf 119311441748167) (lf 119311441748167)) (node (lf 16980598971) (lf 8781623037976501747732) (lf 16980598971) (lf 16980598971))) (node (node (lf 122606352326811) (lf 1135014320964337722) (lf 122606352326811) (lf 122606352326811)) (node (lf 12416622761) (lf 1035953265466703900) (lf 12416622761) (lf 12416622761)) (node (lf 69825498701911) (lf 7305577260705321746440) (lf 69825498701911) (lf 69825498701911)) (node (lf 3195139) (lf 999920074293493792) (lf 3195139) (lf 3195139))) (node (node (lf 125905692598437) (lf 11543085084) (lf 125905692598437) (lf 125905692598437)) (node (lf 4362592315) (lf 9298275998224501112872) (lf 4362592315) (lf 4362592315)) (node (lf 66527500754985) (lf 972862191303327770) (lf 66527500754985) (lf 66527500754985)) (node (lf 3522871) (lf 13960183868) (lf 3522871) (lf 3522871)))))) (node (node (node (node (node (lf 286727) (lf 3440961) (lf 127555966140476) (lf 286727)) (node (lf 125905692565637) (lf 14227767324) (lf 125905692565637) (lf 125905692565637)) (node (lf 8523341883) (lf 7084360466799689891884) (lf 8523341883) (lf 8523341883)) (node (lf 66527500509225) (lf 1153006176398475290) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 900803497552822404) (lf 3383707) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 129205167055019) (lf 125357211287616) (lf 129205167055019) (lf 129205167055019)) (node (lf 7047028807) (lf 8486529204579442917448) (lf 7047028807) (lf 7047028807)) (node (lf 2023635) (lf 8560009904213916385294) (lf 2023635) (lf 2023635))) (node (node (lf 14429642887) (lf 13087014940) (lf 14429642887) (lf 14429642887)) (node (lf 12953460911) (lf 9150548914451132366872) (lf 12953460911) (lf 12953460911)) (node (lf 122609976631447) (lf 114361223036954) (lf 122609976631447) (lf 122609976631447)) (node (lf 16846119099) (lf 8781650059574266019860) (lf 16846119099) (lf 16846119099))) (node (node (lf 122608365609119) (lf 1116999922857476160) (lf 122608365609119) (lf 122608365609119)) (node (lf 16711688377) (lf 1144050653250650140) (lf 16711688377) (lf 16711688377)) (node (lf 1576312652513853470) (lf 81372987424776) (lf 1576312652513853470) (lf 1576312652513853470)) (node (lf 3514795) (lf 127554087092256) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597603) (lf 3359063) (lf 8781695123058330501190) (lf 1597603)) (node (lf 11745419427) (lf 136350046027806) (lf 11745419427) (lf 11745419427)) (node (lf 70922862567457) (lf 8412670155297269645356) (lf 70922862567457) (lf 70922862567457)) (node (lf 16712016041) (lf 1153014972491497514) (lf 16712016041) (lf 16712016041))) (node (node (lf 148437157003279) (lf 13087703092) (lf 148437157003279) (lf 148437157003279)) (node (lf 103915460059277) (lf 139652339056726) (lf 103915460059277) (lf 103915460059277)) (node (lf 119311039013001) (lf 1035953265466703968) (lf 119311039013001) (lf 119311039013001)) (node (lf 8389566517) (lf 972891878251495438) (lf 8389566517) (lf 8389566517))) (node (node (lf 101715094446217) (lf 900827139132686376) (lf 101715094446217) (lf 101715094446217)) (node (lf 93091568025198314593337380) (lf 92365419511836) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 66526426882073) (lf 16577429564) (lf 66526426882073) (lf 66526426882073)) (node (lf 1153060609606779068) (lf 7969840201240773361690) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 35736342749209) (lf 1135023667417153620) (lf 35736342749209) (lf 35736342749209)) (node (lf 138001260044443) (lf 9150359772062875484200) (lf 138001260044443) (lf 138001260044443)) (node (lf 1585337444088872992) (lf 6494019600652427411464) (lf 1585337444088872992) (lf 1585337444088872992)) (node (lf 3195157) (lf 118758262374436) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1105927) (lf 3457383) (lf 1044956074325377112) (lf 1105927)) (node (lf 92919941079177) (lf 102266124582956) (lf 92919941079177) (lf 92919941079177)) (node (lf 141300197695665) (lf 9372062976718496792620) (lf 141300197695665) (lf 141300197695665)) (node (lf 17114718443) (lf 1153030365654286406) (lf 17114718443) (lf 17114718443))) (node (node (lf 29139004497941) (lf 16913031292) (lf 29139004497941) (lf 29139004497941)) (node (lf 97318524510351) (lf 756688302966538264) (lf 97318524510351) (lf 97318524510351)) (node (lf 1522263958689046546) (lf 1112507864343838728) (lf 1522263958689046546) (lf 1522263958689046546)) (node (lf 1040503) (lf 6493974571253223391252) (lf 1040503) (lf 1040503))) (node (node (lf 1270031589472165906) (lf 1026927928967725100) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 1515699) (lf 864790088797028380) (lf 1515699) (lf 1515699)) (node (lf 136903762043081) (lf 1112516666208354398) (lf 136903762043081) (lf 136903762043081)) (node (lf 9445881521099733975230) (lf 127553684439066) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 12886220958) (lf 1035953271707844708) (lf 12886220958) (lf 12886220958)) (node (lf 68723570860061) (lf 9297996775047603634216) (lf 68723570860061) (lf 68723570860061)) (node (lf 134155989721314) (lf 972891877848842248) (lf 134155989721314) (lf 134155989721314)) (node (lf 3244321) (lf 118758665027626) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1122313) (lf 3252619) (lf 8781695136252470034526) (lf 1122313)) (node (lf 8560118005452542083208) (lf 102266661453876) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1630279) (lf 8412670162993851039802) (lf 1630279) (lf 1630279)) (node (lf 17248886993) (lf 1153049057351958632) (lf 17248886993) (lf 17248886993))) (node (node (lf 810731505810817156) (lf 107212987154460) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 8781505959783715618958) (lf 9297915701458217795608) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 134705007206549) (lf 135804182691928) (lf 134705007206549) (lf 134705007206549)) (node (lf 9445854497302812360888) (lf 7969786154746709934100) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1302559) (lf 954870335466537012) (lf 1302559) (lf 1302559)) (node (lf 4362543157) (lf 1026937269984591900) (lf 4362543157) (lf 4362543157)) (node (lf 14967070875) (lf 9396355080) (lf 14967070875) (lf 14967070875)) (node (lf 141304359002361) (lf 7969885240535582031904) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 88253503491431971867082756) (lf 109961363914776) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 139100906021037) (lf 9150548923247225389096) (lf 139100906021037) (lf 139100906021037)) (node (lf 131407143297191) (lf 9530605582) (lf 131407143297191) (lf 131407143297191)) (node (lf 3178801) (lf 8781623053369664536624) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1138821) (lf 3195205) (lf 999913479773864006) (lf 1138821)) (node (lf 8412490009117514285188) (lf 16643981340) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12953575599) (lf 7084387488397454164012) (lf 12953575599) (lf 12953575599)) (node (lf 15638257893) (lf 1044923083876270112) (lf 15638257893) (lf 15638257893))) (node (node (lf 900812294652502148) (lf 3539327) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 8633913990596238000266) (lf 116561655005256) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 57729259986953) (lf 9372062992111659581512) (lf 57729259986953) (lf 57729259986953)) (node (lf 2056371) (lf 936842190511226894) (lf 2056371) (lf 2056371))) (node (node (lf 48929945329673) (lf 136348770959388) (lf 48929945329673) (lf 48929945329673)) (node (lf 12953460905) (lf 9150611964845915668504) (lf 12953460905) (lf 12953460905)) (node (lf 9076770979996205891734) (lf 12013797408) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 14020102025499227619388) (lf 6493974574551758274586) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 122606218043535) (lf 954873081494143048) (lf 122606218043535) (lf 122606218043535)) (node (lf 9150449853405299277976) (lf 7084324430306089467934) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 140202699579551) (lf 84671522357256) (lf 140202699579551) (lf 140202699579551)) (node (lf 3211529) (lf 93469494558756) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2483101701) (lf 3211609) (lf 1044953874765250648) (lf 2483101701)) (node (lf 15503515783) (lf 102265856147496) (lf 15503515783) (lf 15503515783)) (node (lf 106115691421873) (lf 9371909854331165917228) (lf 106115691421873) (lf 106115691421873)) (node (lf 16040943843) (lf 999895883695505456) (lf 16040943843) (lf 16040943843))) (node (node (lf 95668115988618) (lf 13087801408) (lf 95668115988618) (lf 95668115988618)) (node (lf 103915460010125) (lf 16912449632) (lf 103915460010125) (lf 103915460010125)) (node (lf 972891882211819656) (lf 1135043453861691488) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 16980582645) (lf 8191327224318187470862) (lf 16980582645) (lf 16980582645))) (node (node (lf 119309428072601) (lf 107213658783784) (lf 119309428072601) (lf 119309428072601)) (node (lf 103915996881045) (lf 1134999473395925020) (lf 103915996881045) (lf 103915996881045)) (node (lf 66526426865689) (lf 118761215909976) (lf 66526426865689) (lf 66526426865689)) (node (lf 70927023595583) (lf 972891879056801818) (lf 70927023595583) (lf 70927023595583))) (node (node (lf 53328528777241) (lf 1035945575126450262) (lf 53328528777241) (lf 53328528777241)) (node (lf 9224218816401005428890) (lf 9150368779262130241576) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 15772459235) (lf 8781415865796572561416) (lf 15772459235) (lf 15772459235)) (node (lf 3375385) (lf 127554355527716) (lf 3375385) (lf 3375385)))) (node (node (node (lf 4764803079) (lf 3309929) (lf 122060286967896) (lf 4764803079)) (node (lf 101716705222821) (lf 117659287601196) (lf 101716705222821) (lf 101716705222821)) (node (lf 9445602264933595545776) (lf 900815589428756526) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 17114718383) (lf 1704076) (lf 17114718383) (lf 17114718383))) (node (node (lf 83417800140907063963435012) (lf 878294296514854936) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 131403519221903) (lf 864774695634042904) (lf 131403519221903) (lf 131403519221903)) (node (lf 14698602707) (lf 16577003528) (lf 14698602707) (lf 14698602707)) (node (lf 2089207) (lf 87970862596116) (lf 2089207) (lf 2089207))) (node (node (lf 102815008776339) (lf 1135001673426501676) (lf 102815008776339) (lf 102815008776339)) (node (lf 2023609) (lf 954865381221548060) (lf 2023609) (lf 2023609)) (node (lf 136903762026649) (lf 15570722920) (lf 136903762026649) (lf 136903762026649)) (node (lf 70927023841401) (lf 990882088712699936) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 2885984291) (lf 1135033563021803622) (lf 2885984291) (lf 2885984291)) (node (lf 68723839311917) (lf 9371810772940340330536) (lf 68723839311917) (lf 68723839311917)) (node (lf 134155788370084) (lf 118756383326216) (lf 134155788370084) (lf 134155788370084)) (node (lf 3227941) (lf 127554758180906) (lf 3227941) (lf 3227941)))) (node (node (node (lf 9740205143286557491204) (lf 3449251) (lf 130857453863016) (lf 9740205143286557491204)) (node (lf 25841543503907) (lf 105565599039546) (lf 25841543503907) (lf 25841543503907)) (node (lf 1468229558448218118) (lf 9298185936127558189114) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 140753462165680) (lf 6051198666989325418510) (lf 140753462165680) (lf 140753462165680))) (node (node (lf 954862087049461892) (lf 107213926793244) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 35737416622121) (lf 783709904489005080) (lf 35737416622121) (lf 35737416622121)) (node (lf 1098999269653364884) (lf 135804585345118) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2056315) (lf 7969840197942238478356) (lf 2056315) (lf 2056315))) (node (node (lf 52229017165839) (lf 1116999922052169780) (lf 52229017165839) (lf 52229017165839)) (node (lf 4362543145) (lf 117654187327516) (lf 4362543145) (lf 4362543145)) (node (lf 139103053766869) (lf 936826796945555464) (lf 139103053766869) (lf 139103053766869)) (node (lf 17249067201) (lf 1044949473497514016) (lf 17249067201) (lf 17249067201))) (node (node (lf 95119098552483) (lf 125354526933016) (lf 95119098552483) (lf 95119098552483)) (node (lf 139100905971885) (lf 1144006672785342504) (lf 139100905971885) (lf 139100905971885)) (node (lf 9076870068535266164902) (lf 1044916486806503444) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3391797) (lf 122057602613296) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1138823) (lf 3211591) (lf 1153035867104739398) (lf 1138823)) (node (lf 1368103) (lf 94568603549726) (lf 1368103) (lf 1368103)) (node (lf 12819325087) (lf 7379562415175108132908) (lf 12819325087) (lf 12819325087)) (node (lf 15638257833) (lf 120957286055972) (lf 15638257833) (lf 15638257833))) (node (node (lf 1400971) (lf 1597468) (lf 1400971) (lf 1400971)) (node (lf 33538393350187) (lf 139651399532616) (lf 33538393350187) (lf 33538393350187)) (node (lf 57730333745161) (lf 1026937269984690260) (lf 57730333745161) (lf 57730333745161)) (node (lf 9224480056518695862450) (lf 8191147080333092323342) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 88520954929301) (lf 139651063988252) (lf 88520954929301) (lf 88520954929301)) (node (lf 1482931) (lf 1116979577059786780) (lf 1482931) (lf 1482931)) (node (lf 53332287348821) (lf 806241101731463210) (lf 53332287348821) (lf 53332287348821)) (node (lf 139105067049149) (lf 90170288537626) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 8191210140627843104918) (lf 1117002671837872200) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 67623924883483) (lf 8412616104405159706654) (lf 67623924883483) (lf 67623924883483)) (node (lf 139652943757470) (lf 87970057289736) (lf 139652943757470) (lf 139652943757470)) (node (lf 3326217) (lf 103365099356196) (lf 3326217) (lf 3326217)))) (node (node (node (lf 303109) (lf 3342687) (lf 1802448) (lf 303109)) (node (lf 57727649128485) (lf 117659019165736) (lf 57727649128485) (lf 57727649128485)) (node (lf 141300197744817) (lf 1135001672419639340) (lf 141300197744817) (lf 141300197744817)) (node (lf 16846250155) (lf 1044938477039059004) (lf 16846250155) (lf 16846250155))) (node (node (lf 10134659219) (lf 14362894422) (lf 10134659219) (lf 10134659219)) (node (lf 846773498580074636) (lf 138553766936676) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1794243) (lf 9298276031209849946212) (lf 1794243) (lf 1794243)) (node (lf 16980549861) (lf 14765113358) (lf 16980549861) (lf 16980549861))) (node (node (lf 7969822190145161576596) (lf 878297596391964716) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 9002857885867424759972) (lf 1026915279751708700) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 66526426767385) (lf 1703987) (lf 66526426767385) (lf 66526426767385)) (node (lf 141304358985951) (lf 8191327230915257237530) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 10625756950164884652056) (lf 1144031966183538774) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 35738222026797) (lf 810740298346299432) (lf 35738222026797) (lf 35738222026797)) (node (lf 8634112179769926238370) (lf 8560081958509419560968) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3244315) (lf 7969786166841337839658) (lf 3244315) (lf 3244315)))) (node (node (node (lf 11208302727) (lf 3260783) (lf 130856380121176) (lf 11208302727)) (node (lf 128105521160357) (lf 138550008840236) (lf 128105521160357) (lf 128105521160357)) (node (lf 9445602263833815416992) (lf 9371981913024715604014) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 140203773452463) (lf 122060555780190) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 83418980840616371454885892) (lf 954870333587488792) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 131404458746027) (lf 1116976278524887064) (lf 131404458746027) (lf 131404458746027)) (node (lf 1744981) (lf 98416626597914) (lf 1744981) (lf 1744981)) (node (lf 70926621024345) (lf 7969732111551181389844) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 981886983952621706) (lf 954870335063883822) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 1564839) (lf 1135009369000722460) (lf 1564839) (lf 1564839)) (node (lf 1117012018962432152) (lf 17181335680) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 70927023808577) (lf 7969786161343779700768) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 11476983971) (lf 1144052856904466556) (lf 11476983971) (lf 11476983971)) (node (lf 68723570745373) (lf 9298059825442386935848) (lf 68723570745373) (lf 68723570745373)) (node (lf 108203214782563847118798886) (lf 127552476479496) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3457321) (lf 990900781484392496) (lf 3457321) (lf 3457321)))) (node (node (node (lf 9740205152083657170948) (lf 3187075) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 1342104577746755618) (lf 125356808634426) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 127007083520135) (lf 1135012667535917120) (lf 127007083520135) (lf 127007083520135)) (node (lf 111830139851395718072385586) (lf 9445399576558056931342) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10268893331) (lf 107214866432028) (lf 10268893331) (lf 10268893331)) (node (lf 1369121227842879528) (lf 8412616101106624823320) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 52232775721031) (lf 140754065391744) (lf 52232775721031) (lf 52232775721031)) (node (lf 17114833147) (lf 972891878654148628) (lf 17114833147) (lf 17114833147))) (node (node (lf 88521357615255) (lf 954870335869190202) (lf 88521357615255) (lf 88521357615255)) (node (lf 8120639529) (lf 136347495694364) (lf 8120639529) (lf 8120639529)) (node (lf 138553297944788) (lf 6051198663690790535176) (lf 138553297944788) (lf 138553297944788)) (node (lf 17249018049) (lf 8560262115688654241824) (lf 17249018049) (lf 17249018049))) (node (node (lf 125906229436579) (lf 139648178307096) (lf 125906229436579) (lf 125906229436579)) (node (lf 1135011022429913260) (lf 9150620980841263448104) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 57731273498697) (lf 792718206208180250) (lf 57731273498697) (lf 57731273498697)) (node (lf 3522869) (lf 130853695766576) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1204363) (lf 3342663) (lf 14765572166) (lf 1204363)) (node (lf 11342766243) (lf 109961766567966) (lf 11342766243) (lf 11342766243)) (node (lf 17114325151) (lf 9371810775139363586092) (lf 17114325151) (lf 17114325151)) (node (lf 15638241449) (lf 120957688709162) (lf 15638241449) (lf 15638241449))) (node (node (lf 1171471) (lf 11543863340) (lf 1171471) (lf 1171471)) (node (lf 103915728511147) (lf 138552693194836) (lf 103915728511147) (lf 103915728511147)) (node (lf 128107668906183) (lf 1026938369496318038) (lf 128107668906183) (lf 128107668906183)) (node (lf 8121131093) (lf 103363622961166) (lf 8121131093) (lf 8121131093))) (node (node (lf 119307280507017) (lf 1135014319085289502) (lf 119307280507017) (lf 119307280507017)) (node (lf 1482805) (lf 837761893560287260) (lf 1482805) (lf 1482805)) (node (lf 66526963769431) (lf 1112511165563125808) (lf 66526963769431) (lf 66526963769431)) (node (lf 139104664395965) (lf 8191147086930162090010) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1318945) (lf 116561319559252) (lf 1318945) (lf 1318945)) (node (lf 105016045559979) (lf 7379472340983537303592) (lf 105016045559979) (lf 105016045559979)) (node (lf 70925010329633) (lf 936838891573641224) (lf 70925010329633) (lf 70925010329633)) (node (lf 3260687) (lf 1044949473765949476) (lf 3260687) (lf 3260687)))) (node (node (node (lf 10000375941) (lf 3514795) (lf 1071984268622545000) (lf 10000375941)) (node (lf 89464347826477860678582308) (lf 136350717116456) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 106115557105825) (lf 9371972904725949218860) (lf 106115557105825) (lf 106115557105825)) (node (lf 201219084509286) (lf 120959567757382) (lf 201219084509286) (lf 201219084509286))) (node (node (lf 14161240211) (lf 15302418532) (lf 14161240211) (lf 14161240211)) (node (lf 61026184060943) (lf 138555109113976) (lf 61026184060943) (lf 61026184060943)) (node (lf 1925259) (lf 806241099449761800) (lf 1925259) (lf 1925259)) (node (lf 16443547829) (lf 130851414065166) (lf 16443547829) (lf 16443547829))) (node (node (lf 1269787) (lf 864785695783780396) (lf 1269787) (lf 1269787)) (node (lf 516153) (lf 1026916379263352860) (lf 516153) (lf 516153)) (node (lf 103972048137830297449857048) (lf 1112511168247480408) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 140204578824415) (lf 1153042461221715994) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 106113677910169) (lf 136352529055840) (lf 106113677910169) (lf 106113677910169)) (node (lf 33539064504349) (lf 9371756729744811786280) (lf 33539064504349) (lf 33539064504349)) (node (lf 7047258149) (lf 936857583271591944) (lf 7047258149) (lf 7047258149)) (node (lf 3490077) (lf 103365502009386) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13355835527) (lf 3482023) (lf 15571058792) (lf 13355835527)) (node (lf 128104984289417) (lf 109962840309806) (lf 128104984289417) (lf 128104984289417)) (node (lf 696393) (lf 9298023803242437673012) (lf 696393) (lf 696393)) (node (lf 16040927409) (lf 14899314782) (lf 16040927409) (lf 16040927409))) (node (node (lf 99516071190661) (lf 1035935126880305176) (lf 99516071190661) (lf 99516071190661)) (node (lf 7010555477762724118670) (lf 7822176175558769311768) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 119311307530389) (lf 98418102992944) (lf 119311307530389) (lf 119311307530389)) (node (lf 113643491687329514818043960) (lf 6494019607249497178132) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 33537319477275) (lf 1026927929101942830) (lf 33537319477275) (lf 33537319477275)) (node (lf 2023591) (lf 1035937872303685660) (lf 2023591) (lf 2023591)) (node (lf 16846135515) (lf 891789701160681480) (lf 16846135515) (lf 16846135515)) (node (lf 70926889394241) (lf 7969840204539308245024) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 29140078370853) (lf 94568200896536) (lf 29140078370853) (lf 29140078370853)) (node (lf 106115557187757) (lf 8412670153098246389800) (lf 106115557187757) (lf 106115557187757)) (node (lf 131407277777095) (lf 792711609138413582) (lf 131407277777095) (lf 131407277777095)) (node (lf 3244331) (lf 13960085552) (lf 3244331) (lf 3244331)))) (node (node (node (lf 110511187370117) (lf 3416479) (lf 110511187370117) (lf 110511187370117)) (node (lf 129204361732267) (lf 139650460008506) (lf 129204361732267) (lf 129204361732267)) (node (lf 1035937878814244998) (lf 9150548940839411433544) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 2007251) (lf 8559982882616152113166) (lf 2007251) (lf 2007251))) (node (node (lf 10671546515) (lf 116561319460892) (lf 10671546515) (lf 10671546515)) (node (lf 106114751783085) (lf 8412670144302153367576) (lf 106114751783085) (lf 106114751783085)) (node (lf 122610110881991) (lf 12013649934) (lf 122610110881991) (lf 122610110881991)) (node (lf 17114816747) (lf 999920073488187412) (lf 17114816747) (lf 17114816747))) (node (node (lf 88521357582479) (lf 1144021520219095098) (lf 88521357582479) (lf 88521357582479)) (node (lf 12416622745) (lf 1117018059967332380) (lf 12416622745) (lf 12416622745)) (node (lf 53332690001951) (lf 936830095480487944) (lf 53332690001951) (lf 53332690001951)) (node (lf 3227907) (lf 14765260832) (lf 3227907) (lf 3227907))) (node (node (lf 99517145063557) (lf 11677319196) (lf 99517145063557) (lf 99517145063557)) (node (lf 4362592303) (lf 9372080988917983051816) (lf 4362592303) (lf 4362592303)) (node (lf 57731273269289) (lf 120956614967322) (lf 57731273269289) (lf 57731273269289)) (node (lf 3359035) (lf 990910677894496316) (lf 3359035) (lf 3359035)))))))
set_option maxRecDepth 524288 in
private def p28922 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13028bec2a521b945ee0e9820aa2f32f1c1da8bbca2ef04840435175854a431a8b9c1d3054a082a437c8590f912116422886f111545c6049915d001a02aa8b7c55b0e7216528b6c55b0b2945ae16c863321b945a62ad85950ae615d439f9108a2c702448b15167812a02e45f051658126458e02980aaa2c318cc148515f8172159c0aa515d812602628adc6d30d9e16628acc6d30d9e16428abc5bf1f6145561a986930bd5204e3c18812a2a711140e447b990b21ee28a8c1d3056d1c5638a871b0d2d0c461548310a29f10e42248362a29b0c7418d8028a297193485d51498c9e1de23f6c8350fd940e60c28592a06740e42cd9032a28f02240438389026d45160bf818306c5450e10d85d6a28312ec2c947478c8e13021f1c1010a190ea63678746866f0c641f18339066e0ea402181f5017200a289fc38b04d139ee18c8e7aa27b1bc4386513b8146449603787998f3221dc3c64e97869a0d240ce4e7b882e0ea249dc5510dd923d643387908ddb1b341c386250dd923b636686ec915b22b447a83c511d922b61e383d71275226689d88ad033e3a5c44c88ad033e1dac8808e7a9133449444c513b912a069445c5101897a165489b8590910b4404442509b8d9a426a89cc38d213544de04a8093082244d60828192a2671acc886513188261dbc22a4e7b833e025404981951cf53a5e25e85751d2d22b645c88ad036222521cdc31502820e6a897c315073544b61a683490325449604a809322492026404880b11061c3274bc0911c59221e44388849cf7226404a80931cf63c7c0b48e969cf70254049816b02de39ea895c00f002e1acc37286e909520e2c045512982e6051a893c35908a91f8e41a87e304e9203e43c880ea24b104422a834d032526163158984a2470414264850ea2430d740c9511f9032219c3ce511d814600140a347f190de1fc23ffc8870ffd089630b82248f0b13143c24225844a17b23fbc7f71129188e36686230dcd43ae36690eaa237129c261511989fe164a88bc4a704d1445626e8696a1fb1b141b690fca227049407351118c4e2182885c6cd07161abc885510f8d6e1c8a4c0c38308260c3c22744f1930213c2886c6cd0716442e31386e6a2131ae4391510781c615ca4c5c6b70b8d26064c0898aa1eb15cc39350f382c237fa3fbd0f321e91e263c487f686530c4c19451058dee1c82411c87f104543ce8798095012205746ff5103862e0fac1bd86bb06714406443886890bf0ddc36291008faf217c3eb49c387da1c9a4c5c98b0ec2270a403c80710db21bc436433d862e0cf24c0c7550eae2602878c097012a0c64878510184861b7c87fc7d710be21c287ec6df064e43ee3f7886a8333107c0c94195832a0d640cc50f98d761c9287bc789101143d60488deaa1e7024470550f1881a0ea2423c85f108d218636686b507021b9a3c5c78b10c219da3c2c7851046136a877c5ad0bd91fbe43f87ee8ff31e2c3fc83448fab201c43787d49087221c42150938b5a171a3d7c34521261eba876c22d0c9a17ba875c6af0dcd43a63478362a1cf1afc19d47b1895604b404547878f0e1ec2872c3190d9e1c0c34b50e3862e0cda19dc317067543863798399862a0e6286fc4ab0111209e443882685cb1bdc3a242e385c60d5c17250dd812e074c14550dba1aa034286cc0fd0271435e0e88230a1ab20443d5c8590f55434e26484ec97c315840aa472986320eac3418362866b0c5c19a47278e5219ec3934b2196422ecc1df8bc092671b4c07e84c90a1924b618c83a8925324b44998529125117463668be08b971b4411485b50bd5115e2e5867d0ba104f626c8e70826b04f41a6813488a7115c1a4845297972f3c5e48755179543461c4813b06ba099a867cc2d0a3e30c2866c6bd0b8d432e60c8757187143261c48268a18f010404d50c582722fae0488beaa18704ec0c38362a1830e140df813a888f111c21b8362a17f13fc23e484f9026182c3c1c783109d42f61c1826906ae113a5f5c03f013120be29f880f10f220ba23fc45908fd274e366898587161bb2278c9d3137a1d644c244eb89d619fc278426b81fa04ea132c265069609aa580c38b0dd52bf657e8b01160e145c5854be781c613b25f1c38d0dd92f861c686ea97bb2f6c5f38beb0a2e2f825edcbdb17c614645ee4bdb8a3e14a45ed4afd95f62c0c28c8afc95f7147c2948afaa177024c05650b9845a16b42f550b78d621b9285ac093015602b40448087020a106c1c4907ca13f123c84f50b38122026204dc09101351f6e43b87da85570aac04d50b182d242be02880a2a15b1e0c3f150ab8242039a3e9c8350fa542a684182728fbb21e43ee50a780920292852c05121470afc0525083a1061f72850c5670981427e0278070a13b0af4139509b8d5e1ba284cc037046e16fc0f4509784be022284ac089010e0e24131486390fe218a40ac8771029424e44387f8a1230944044508f80a20292846c2590111422e43b8798a113046c1b1508790ee1eca842c7b5210721e43cd47cf90ce1f3a840c6a50e1d20f641f883ca0ff131427c507d8da208941b1420388321c0c1d641f383e6080c014507b880206ac21646578d9e195c83cc22d0be141de11285eaa0eb152412ec0fd0a19093612e824d06c541ce03084808baf16ac2eb44bf897e12e40fdc1ef03f600a236cc6c50db1) (q (ReplayFast.packedGroup 6 0x13dc235525782e6029a92ac1f10051494e07386c101d1494637e83aca49f06148b2524d815a45148b2446b8baa11aa925c0e701d21b0487152498d7e0cf2923c16717c1491627b846ca40b073c902524381761a5a078c0f103cd49063008b2ca47f0b64148523d8ad60e9c0ac523ba4121e6403652398046083a431c863067103c618f80eb81e200440755237825e072a91ac5690d2d48ce0b980a2a463001c237522f84960212916c37d0d820ce2915c5ad0bd548a615d908ea14f0b04853522780be0b1c85d52258156016c1b1522389921432844c12b2111203640a880ca443074c147521f882a475a90ec8150f190aae02082aa8e731ce42c8521b8e0e0eb290cc363242f03fc0818028a42b422c0515213816a051a854d0a9015148460e78272a41f13fc23d520d8f1a2054236520b80aa0212904c0492145481e34691d2a40b0b0413944718cb2165c2e984f308e1480e0e88028911f20044475201816a052a8fcc5d508dd477e237864110b620728ecc03d04a202128ddc0b902a9458621a9160a34704848ef42cf859e42ea8c7c0490145045e08b812306c5460e16780aea287017c05845e18bc208c2895c6330ff6454414650fd8bbe11fa125c24b04b60d8a861c05f015542d61018290a0ff422c0524be7812e016422c91f895f70c648dd489181f2430a43fc053216921f634191d890f31b3489548778d4243f2433c097231d1b26364914290cb0a5471948598d822f9a155c0910555214629a8afa8baf1b242eb45d98d9217621cec315073913e636584f8907f1b2c83f46dd8d8a1b7236dc6c50db51b7e36286de8e6b1b1c39a47318d8e1cc2399c6c70e650c9e189832686570c4c195480b8632460a402c0972345200640588008fb3202c3ec47c190161f023f2c8050fc91ef640287bc8f4720143d1400b90f2002a3e6c8790f9920ae41f882a904b20fc41247bf907e1efa420c87f10f920d643f8840906320d44484803906a200a410c85910611dfe433877e9033219c40c477b90ee1dea3bec87710a119de4328676898f2084263400b8efa002a3c0c78100151dfe3bf800a8ef71dec0055185812a024c0ca493b8eee24ea89cc6cd22711bb63bb86ec930b1b344c242258da208921f1c4d107c50b9636782e48c470e2c31150ed8da243b2877c6d121dd26063b7898097c302545f04be38d9a2f8a85bc6cd216d2c063668b00a1731b4485c4157812a055a0a9c09502a5056604a815882b702540ad428f812e0a3a144c0970511120622c848088f7116423d40b1812602c2839c45920e51d0e367874287630c641d843af86320eba3a5c6cf0e951d16367874487570c641d5428d812e0a32148c09705210a2e04b828a82ab02540aa44d588b6135204ec09101391bae36686ea8dcf1b3437346e58d9a1b923a4c6cf0e91030618e80c08dd31b343744339862e0ce22f6c6d10bd941e636890788be31b442f845e98da217a283bc6d120ed17ae36885ea8bdf1b442f7447d88b211f22dbc45d0b6d076e18d81da815f024c05740ab812602aa83ac6d320e90976369825c8a171b4c28545138da6144a286c6d30a1914463698510a2ab025c8c246898d124552885c771221524ce2a2893290af190c2c488571067216441951ff812a008c1408158a3fb0a7486e51fb901e1e3a8f9c55f23e547e601e81d3005147de165836290b720d442d51ef8e5a190a81cc55b20714586222805490c7010c107405580aa015c1b147fb812e4582304c5d50c111e5e016810f00dd026604880390131023e4028796811b0234006808e868b013c8f74215868a19dc43187fa841b0854009820c815b024c02e82db015947d60c48362a3e7157434b4dfb9bf638228dcd0ad0f751ff61a2880b0ff91ed643c87b48f9346e43e451858c6a46128f4c0930ace06348f451f1847601d28f7c111091a01ba8afc09522bd080e18c8202930f260c4c68755130d47b62ad8572a3d70e0c0e551e982aa006405551e78e020ea25fecbfd17da1d545ff51e585aa0d8a8f1c385236204ea8f0c05323bf00ec04251bb8aea15cc37e86b92375475620891d503350eb618c841707594776088806ea3b7382c0af8dfea3b31a2c31885ed0cb12a265468a850eaa2a22287c6d30992150428751d786320eb28eac34d089944d62c8841b2269474e369850ea3a31a5c8c8845d0981473e369845b0a1d473643781b48f671ecc06888770f49472e11d82fca393024415281d3051d45a68b79168a38f071c0e18385089d47162728572a38708ec84f51c1807e02e407751bf8036083a8dec31f01dd463e16c8633231d37ee0af8dfaa37713841d591a30d2d46e642c87928e7f1cfc34b514781f2451a8dbc59f150946d611d811100e946ce06887a78f1e1e4643c87a680ef219c3c8807580ee000403a51b186b211328d7c2fd235b1e4443387eaa18303e486051ab8d861a5a891c6d3224546a62c886d3020a143a3d4c8670f51469e049915b0b2602ac264854100b6143a8d2c1d30421468e22e86350981468631b919f8c6a1a5a8cec1d90051466e0da91998f6621dc3e1519780a642ea8cac55b0ae9464e26091918c6218bc34b41b9884606e28c7c291003602c28c6c211065a0d8a8c5c0b5019d462601284c0a30f0424074518583b20a428c1c6fd0755460622e8696a2fb18cc8be517f8c66) (ReplayFast.packedGroup 6 0x4c103828f2666486a103c533040e196c22b46bd8e321af42bc45338386156c2b0801315e60674082853295e7106c20b87fa8a674ccc29945378de24c443878841111114ce32d86610026219c0e185610ab612ec90d87fb03960b5c32687750eee067483992630af20d541b091f309c612b4292d0530a3b1474292853315ea147c57c45338a4e148464145258a3a31f4579853518fd147628e8525160614c458345258a6e14cc651451d8a3a148c2928b0a90cf219c9ab85788cef1e2433b535d8afa20fa9adc88710714d6633084aca6af1dd40e5535586b6106c428486783964d540e1855f0ac2156c25d84b7097a110c21c931510ce06741aa8361020603fc8f981d9051e00a42ad8561087206741b0835523e64d6c22584430aba4d5c9ac8099007a0ada054c05101514d6e2f29072a6b319842f984b10eee155a6dfc495090e36fa9abc4ed17d6010c15b53558ade070c2b0855b0cfa138c35e86b32666486c9aa84490872112c330819d06ba0414081935722561934082835d0be641cc256935904c609a401e933ea6b302349a753578be645d404c8263096a11f42f6934ea6ab158490d85f30ab61de439d864b0c9e1984331819d0ff644ac1a6835d020a074c04c826320e612d49a75353847608dc6d252c58d424b129a8c7ff10f538ee2438e3aa69f40345e94db180a201246d8534d809201c29a5c4bb0136004c14753498086039a806d00d0916123c6e3500da01a125c6df5307840e115a64cc6190a961baa64ac5610ab63ccc77c80b520763ff40b08eab1923495c57ed085225121463fd9155063647ca297cafd0a5e2144290851b1931214664a852b194514be29788510a4e3242433c6d30ac2156c082819d24360d4420d915523e507162af8561096e0b6498381c5243644ac3fd801322b907160e2931510cd4d1e0c69164a68b059c2c9534380be42fa8bfc09722fd4a9615f92a4a68312ec0a88290a67f040c07c8086a28f021c044914704424a6297dc15925f605522c4c72d0b114cf6156809c8fc71f8c3dd533b89ee4ce6028846ca66f0c0485d5335893a130a999c44303954cc60c381c8a497048c22281caa45f048401d8435087e11149258055016e48ba997c17901554cb6027846ca657042c0ae80b501a24ca63d2908b25454c9e006801901221584260815917c2026c2ba841705060f9c40553258416083c30d8860960318ac2a58b00a6471a7436c53218c9a08b42f5531f8ace055a3eac029229a089c1b1442d8faa10b237cc6f90df61302399c4090e650b7616e8183015d4c7615e8274a637128c02c90fca6331a8436f53178dea44ba98ac40d23ad4c4e02f90baa6231bc4399530f8ed2107432782e488571d4c201842a880310042154c8b8e8e1d12643c6790d0e13b25eac5290db92f4e6438bd517a617d45e84c879916180c2fe8c869917322c2fc8c88a61b1d741b986dd100f201c215530b8dee0ea2984c55b09814c1e16380970c660b3c8c184c1003605e490d87faa60b1e0c40e530384061962980c29d03a612ec2b0855f21ba0a3c16291d6a5ff107c3a55141a282164420f8744a5fb1f5c3f952ada55a46ea97dc41710154be60c281c8a5ef156c2c952f58ac215ca979c4bb0ae54bc60598be0a5df00fc04d525d805a4972976c56102b14bae097811d06c5485690a878ca5d305f48dd52e7830a02aa972c6910c714b8e0e7800a83d3073c0f452e1830a460a96fd08b0fcd464e22c9192a5bb178c1b152db8ace066a850c63321414a3694684c0a5b30124018913aa2bf06348af52cf8d7e4b3a91fc633247d4b5e3ef87cf03d10d162468344a5ab063c05552d38aca18dc26052c78f6a1f749638146a38b156c8e252d18f4649b2967c20521c54b360c89162a5970afc05352c980b211fc43f847ca58f002413952c586da1b6a961c2c1211d4b063cd87b5028d4afe2d98480a57b02d401a926b25771e948438146a56b4ad406852b98aea15cc35c86f90d2d4ade24f90fca56b001403752b38ab613fc24086510b214ac622c849f217d1c0e05a928488331c0c20c8744a55f15840cd92ad882e0562955c82110354aa6150809aa54f013c016848f23f2487492e52a582d2029c320885b0f4149c6016804924ba1e348459270a28f451c04352a382d2463a950c27701660e440ac529f90321eda94ec05323ee092c09391e0a537041428852998262047c1b151f7815647dc85d529786fe0ce24cbc9270c06265a16dc2db05ba0d8a94ac05323b1479616891e4a527063c0c88362a3ef106c8fb5291807a014c848528f89a2474a906c0b902b10d161a2804f09ee4832946c1590e0a0eaa945c55b0ae14a260fb8028a50f0d240cb528582d6051a8fac05b00ba0d8a414c18b23e913e626284f909b6208c414528388321c0c1d55281824e015293fc01b042149f68c890a0a4f7420c05351dd8926477293cc16f0b3a49b40db927790de1e7a93ac78d211649b2935c4d924d549ce0318362a4e305a4051526f816a0342936c16f014549ae08680d0a4d313ec26a526783a60a7410752658582029a850c0952141498e0ec85b6a4c3044492fc04900dd4976085806e89eb0884170439785160a3c110841505cd0e5615d80a4842b0e541cb8214898f13d426340c5839e0a540f380c50efd496e3d487b6a4b31ad41c086e888d7))) (q (q (ReplayFast.packedGroup 6 0x1c9a13ac7db04e94f6e420886aa4f749ec902490b8bfa242a986c69b26194f6620e930aa7af1c742ba53d58dea1cd279bc16f1e6d4f4e1be86bf04020cea9e7c6f50b021cd2216c6b5279d0dbe1b7842d047d4f461c08338a79f0e0437553cd87021ad487153cb87de15da9e4c68b0b8d3abe0488e549d0b4f24742816b1d5d4f260b981691ee94cfe22c845b1a0d22e645d88b90051451e20d808701124cfc8a3812704420d8a9e3d0a500a2447c8fc53c597c6274c04653c3814e4b7c17c53c1839e42729dfc44307e94ef638f8696a76f15849db53bb8406165a9dcc05f00514ede1d08156a76b073c13b53b3a4120afc9d853af82c205a4211810b275d4ec696f82f6a75f06d493b918ea75701049d553ad831602e494653ab855e026a9a1c4592685484e0ae9212a7530c8c0b08b1ca74f0dfc19a46438c8602929d2c4ff26a94e8e0088158a7430164044539f80a247e29cec61d08ad4dce1509372a73704a404653998e5a2a5a8dfc00d237d190e3d0885b0c854e5e00d85cb08fd4e5624785d526da18fe40e885b0c7d4e4e2d08aaca723181c51e538f807a499a8aac5e90bde1a2c8aa880506ae159c8eb47e58fca21729c6c49d00b211fa3d3c0730f4e033a9c5d21d00e54e2601c809aa70f013c247909f243a47e29c2c43f03954e0e3dd90ad04ed05de05e817702a94e061be8334a6ff0cbc105537d80be43f242bc0ab2176059c15c8856a6f70dfc0718138a6f3086c2ecc5ab0bb14dde0b781d8a6eb00e49544cfb812a15ac1d18cfaa6e70b1c04d800d21750cc6107820d03aa0cc434b52d1a6760144968881ea6e30a9c04d5345902a422c0289339014613cc9a2536f8932130a9b6c04f08dd4dae8f98570a6d3074c14453678c1e42e29b2c0bf09a94d8e0c290c2a6c304444ef483f81ea20fa939c36d0db946760309272a31346748c4535f831a056a9aac55b0b214c0e027848900dd49fe11f86dfa1fe1b7a92bc5a10b363e128cec4272339485626284daa33b10947ae51899ec610a47ea5151a062124c6e5512588b21302566c323159941ce02f847c9a6303d427c4d2f870a1142683c0fd23a5340e0279244906b20d44354cfba3120562661c00d24fd320e13f84c098ff43ec1954c15882e0eaa606d27f0109301e26c810d13d130163148264961713cc99c4851816a44a239dc173231d149602090b285a72814503846314150a0674685bf1d79038623f91d281bb038406e8028840f1454286852e83b3012490a8070838b3bc426c900081cb039460e8c0d076a3052072c0e5181e0f0460340e587760f34602404581ca011438e8719038a07640e341c58ac2156c90d9355038a0b6408e41d98eea011208ec0f903390116022857901ca07648598c830ac2157c42891750236047463f80130ff60ae45f581bf22e2081a0ecc0e5190615e402291750ac2157c428811b023a31fc8a48d06823b110c698411b81c62c2a022c8510af2330c64180e50976047422187792292196c367873b0c960b4c02291f303b2498c14582a308ad01162ae8561096e12f427186c109ce0fe41518281008a046c8448055018208c403e8028808b0114681813885a70fcc36081c4823b196c64185610abe31fc331912b0c9a0b4c0728cfb0cc210e42ad85791266330c292812d023a1534864914f08f61a148668e4d225638ec8394525a2560b4c2928121190e4222292d12b05a6156c49990c9096a11ec2928e4c90a315e464180e50aba156c1a7812f02460e141c4812b04ba1de48a486610cb6192c25a847b10a219f4866934f1c9a03941bf83851a5e34c615383f89a5f039464183852292157c2b08c7f1a0f1fec00990b290a315742768c950ac212ec98188509a0712dc25e80f781f603dc0144cfba29244aa672c0550051330e33086810632071416c82b901ca04242b0855b198633940928cfb1a62341c69780310092495c249912499cb0c6c25d8319051e1a040e282d9057215842ad8cfb1a62341c68180b5192233940b082a71ff9330e661809919c941ce3268bd299070394641854f0ee215e264ac71d0af1320e64180e5071a196c3754c838e321acc2bc4c7f84064c543bc41ed846e0c8c0f64c7d8f9e1eda583c52f19cd2bd602480511abd14968068a91146617f454942078cc232520ecc31b03b247ca0e2c20710a1039607293330389081e25d86d10d9e1962072c5610ab6070c74b8525040e2c1c90d84430e3a0fe457a857903fe0394585c6c106752c1e10385250ab615840e18e9709760a3c14681d303ae0b2432d826295f338e4433c29b1c3114ce5288a4f0a3e2952103c1c3040e2c1c0e54525838615842ad84b7097a14cc57c8525082e0a0490b819c8d7b03fc014452595f214cc0e186bd0e3214942bc46bd8ac2156c25b84bd26aa06741b0810301fe214413d80288a4b070c2998af90ade2c1c43385610ab61b0435e86b309c60fcc8d287790e761984331865b0c96067415b8105013241cc2578524960f15842ad84b7097a110c21c844b2166067408180ff22a200a257cc53310ce070c2b0855b09762bd490d828f051a006c18d81d905ae06741b0810523e61c6435e85790d66138c32690730cc20214257851d0c5a414a57ac5610ab612dc25e84430e3a0fe41fa8579062e1b0420b819d06c2040c07f919d23e514ce2b081c30976) (ReplayFast.packedGroup 6 0x525e085815d016a034426b91eca567011c02792b3202506f608681bc89bf137ca4b501189ca4042a4dc55b2936139c8c954a189f61a5aa4fc705075d52761538fbaa93711642ad917f232615dc977871f0561177e23e84810bbe12d2a34c39328d1526626c8f72a92f02ec934426b87c603bc074837f04d503c6977829301e14ace22c92b2a2c70af48b1549589f61ce2a49c7190ae11d8e214872d0ec552462ad93090aee00941f780eea91f084401180eea5674acc984548d908e21c2a45c49f08fd522636786d105b218cc32c432d824e0cb2a43c0991c9d52160b592bca9072fac77c548186b20d7417047e38fc60512a3fc31706360842a3ec54d0ae151e63d480cea8c30c5c18d86810d26171c108543786ae065aa10c255048e0d8a9e5c2d921754e8e2738696a6fb03e41b1432d865a4d220a7c0ff029d4b5e0b581b8a2d70a8c8b550fba1f649ca911c2d92625470620a82e0a37304149115163852e09d22c7c58f0ef1118601e825508c1404619780ea8373057c0dc42579a7a095a43fc18d28c2056a12bcd3904ae404428146118ace4eac71d859522ea4a0a281d0130912372a22fd1c10ac24bbc9e59420837b058c0de425790fe4044727845f04ad1186196820a88bf017c958915084af120c02f847f0bb611f49be845922a2140c27e91b904ae3e848b190371e663f7c6e5823520763dc48a8803108c2117c3d98ef925de13941538ffd02be2d9c3088b248f67042c381815d016a1eca8b1c05f090611f427e845922c546e66e5803120763dc48208fdf1f8a0af48b18f3308c246e47fe93ab1f4208d40e7829525ae48428dcc29702be0e4c98e91b928d1458e0499163206d161e0b58586a6970a9c1d0934b2746026a13ac42307260be413a87e6a2c715848b151c981724d2271dc56102ad095e02f845901260a9402081d31c7600a48f28257041e082c2e2832d0d2e030431b91c89c77017c22c8093054a01040e98e3b00514726152804103a6472412b83a7041e171434b5163a57213028a3d0c3286e4c4a6e4c2bd0c8121fe43f8dc8a023120c8a38e4e9c9b10442264e3ba2860a240a7c417029e065a6e4c4831c76451c6dfcdbf202212246e44e3b9c7639328a3c0530072458c8a3919690ff120c02f847d08fe393c43f9479207951ee21482fca8f312546e55477a8ea15cc38f91f2a8eb15d42bc84e323e54eb62b093aca8e71584906514d8126014c01e914ca8e3014c02f84b2a51308249445239802248e2a37d079093617aa96ac05b25a951b622c84b111614a7602e91f6a0fb1b44369805f09011af616681830161096e12d808c84bf096c98982cd0596430c22c8053012600ec08c91e1229a049c94e944d0da2120212dd313059a430ca07805304be096c35e808108fe11f4344810520f91af612d825f26260b3416590c308b2503c0298093229a4b24a2684810da2172c35e546b809e5112a34c16b0291519e18e831902b151964058158a8c705e45f09461803202aaa2fc2550109517605c8043065e03ba91ac56b2469516e147921f051551660118152a75b024c9d69166a8af062c946453f8dae14faa2ac185015d514e02e90baa8a30054013820aa89f1afc8715225a28a4892a26c6d3020a0d8a35ec0530126092c04086bc823304648f0544b865e0832404c753101107b601981ec90ff00e443f51a7a186469a93dc2c124f549ae01a926aa3bb00c48ee52bd82ba4af284bc4a9212d4b161b692c4a6bb145c9ae532b805a4caa5eac69f17a921de1898876a7e310449f854018a2e50029f0c40327c14f5620393d4a6f317e49bc4c998d66326298cc36d26314c5e2039316a4d3158c93446c98bf21b229f7c3eb27dd498e31a926282370dfc08d43e38da60f8a311c6b10c454216842814ca8932b04546875d1585218e431820ca88f15848925445890e47e2a21c059093a4242a20c0f9033550fe2b08574a87b103c17353e78d7e171a85fc459217d4b4e01e93e682f705ec21a81c6a0ef025c96946118b5a184483b537f80864dfaa1dc5610aed50e600287c50f2203428bbc03b22ed424601e9090a86f106c1705435825a12b20dbc10d036d50ce3e787dea86316fc51d542f81b600a2a16c05f256d50ae024926c8f171e2c43d870ea853017c9585427900a1a5a8c0c45b230149d6024927523b950960b380aaa847158404890b3013a004400a8be102b213040c5828325195086977803f017215848dd91c102b203a42bb86bb082e202c1bf82a521c51c0e0ae8702a83f18cc146526f82ba49baa0ec53513dd506e35986e4a5d3159c974521b82a2486aa0cc235009200bca0bd41100e15056150809ca827122499c54118f1a422c1ca540f80a60b3a9f8c1bf1a5d4b169f890fb2589503605c8152a407116403192028a0314042c9540b81fa151409b54098caa1302404c6f1101210aaa03c6f30e19501604a80912807476c71a54018afe20fa9ffc6c101c64a5a880c4bd220206fc2ca469d8d3a180c9fec3770db54f3e20393cea7f7209c43d53f9820a0672870c7ff21c12c063598b008f031f4c3c053f7843208fa9fac6a706514fce31389d2a7e31a8419353ef86f64fb635d90e2a7d71dcc1c3909aa7d31b5c73152738d4249ca9f3c251041d4f9635786e4a7c710743a453e18ea64f7e3788734a7bb10541d847db87de)) (q (ReplayFast.packedGroup 6 0x1c5c38f8023017e467c147517780b212748bb42e986920ba29cdc4f7194b166c3968ca4a45f12ec2bb5161824245849174ce58d0e13a226fc4df0d2d16260b98588858b0a74128803d25ae025c66581d30416118435f85c70d0a117434585af28b60a2c05c82c519c94a0601d8089250202329c7d2590dd24dfe3588210a6b712ac9cd52f9894e424297bc361069e04da96bc3170636082a964c49d27414636021947f0036016c8c6414d862e05328dec08f24bd0756021832f237a4dfc01181d5219a03ba95ac74f25894ace07c8132a5431cac54487570eb22ab294bc085286a0222942c63909810dbe201836ea4fb51541668185213a4b9c02e927ca4ff0ddc93f527da5d6489422292f8862310fc1884d9d9b4212146ce526b8d7e4a5a926c68d0e41332e128938e9993332c6648362a3b346742848480a2c345848ec513b809244ea922c7611569490e14e828ea393156c9a251bd8552512a8cdc1cb01f2071a8ccc6b30a9e17428c5c79d10324cea8c3c4a32741445609081ca8b8b17142e18696a11b15c481fc4e32229405619791c881af014c06b426b80a609ac9264d3b874251ca69bd0530b7e3e9a3f0c4ab01ad1ee620a827d05c116f611d938686cb0d9481f44c788ba075401443db8b3e10a40dd4365890e4052192c2a308990c8639a935b0b45085631b828a829b0dec1b140d7807a4232004c00901ae45440048e4f01ae00e42418d3920624b24242901281ab017c23f804ba62608b48a34009809600247278f33009b462c859404b8012393c8cc800d25ce00fc02080390056035c7ef90311b963e8477c903b046a043c19290410096059c8619013009e4e2c922404b816a043c26c8d3b1a6e0274149804b1f8a0a9c7fe832302c24aec06c404b816a043c26c8235057a073c90887df0fc242b43d487cf0efe1ee426380d503d2012c026814d06420852192d2e7207602d46e59031021e136411a8d3d1a7234ec69b82dd015a4f2c05590bb244a3f140b382b906ca0a540e792110fbe1f8485687a90f9e1dfc3dc84c701aa07a4025804d029a085619285bd0429035e8cc800d284a0024727919923163ccc006803f1df202d40208fa10072372c0158d3d1a723f7c81b809d07b60a4c82080d71ffa0a9c7e282bd039e48443ef87cf0efe4264027903d230e404a06bc0b502c20c8c0a380d70f6e0424a3c5199a2ba393a8c9c2b10139462e006932e87b702b416e83daa30f4c4c8a3822d2915427636986cf0b2d0f6e91292eb2139035e0b080b50386072c0b38421028e1eec3db88030f520f6c06b870b09ae15e284ed15d013a003402081cb279610ec1584c7d83a60a423e5c29105160adc3d9c3df0395177e3b582e488bf4ffc19c82fd8d7615e2135c03d0256517a12bc22104c506f6207844e82871b342aa40f18d0e0302004c257290e393c0048fde8167057c0858323231500267b881431b960024018903b20620d142ce81112026017c0598ef901e23e8411a80750f1e1e4c3e687dd10de40dc97781bd1f8a0a9c7fe842325ae06ec799816722cd06f69778293007e073c84e81e720820c7c2ef83e304d6132412e80e681e300c481883452026017c0598ef908b216749d590371ffa45d47e293ad1e66057ca34919925ad02ce0189031068a404c088859d09b21ecc79980b31ffa4eac9a58fa11f8a08d414a81cf00ea1e3c3c987dd1042427429d904109e6177a059c1110846058c0de87c50f8e1e4447a92b48013372c0a1903b0a4a3e8481b80091df200fc11a803109ca117c799816b05fa3ff4211815f01e21e3c3c987b510de051c0da80b3230d03c603a80710212001c00280f118fa4a1217ec0091df213949778293007e08d401882a71f8a073c17e878f0f9a1f748de9099213a013c81e9041285a404a17ec0091df24bbc1538fc5039e139422f8f33052608d4018807500e2042400280f10f961f3c84387eb250a06b417e4009846a00c40858075206e1e3c3c687910f6a1f343ee87031e6615848c98fc526963ff414d832302c6079c00480cea32700c414a81cf213a4264820903d285a404c02792a10ef518460b5919b0e05052e088810b1ded050e6e58f7124fa40c4088814b1f4208d403a878f0fba40dc0a18f33031a38ec5f080110032026c0588293057209f49088fc4828700c481881111f4208d403a878f0f2209d477c879310de1e543f680930ab64bbc14981431ffa108c0af82f3036a0ae40b3914301624bdc2b9805b04ef13248e94143a5de0a4c3ee87cd1f4208d469e8d3900620a9c7e281cf213a079c820831f0c221384273949b2326404c13b804f0286002a308d2ef0ab600fc2bb949101de1c5c38f862f248509d626c926e829749f4049814b1e6606343089036829740c47b8814b1df240dc69e8d391ee24eac9778ffd05260a940af8fc523da1384273919320820af413a51938ab646448c99309095e23ea0a5c15d016a49ac3d293ab210e3ff40a5839322ea3f1293ecdcb006249f481b51bd8f9a0a540e7800b03ce02cc8de527d9ee2471477c810b24fa41049598fa1046a01d43c7878d0f222054a4b8f33031a4bdc27984ff265a404aa4bcf71238a525c77c52b3a566063430852b3a7563ff4799917522c63f1293ed1c51df234f469c8093256649743c78791292e3ccc0c692f517c2138c26e802524f9) (ReplayFast.packedGroup 6 0x614a2a9039003a474c8b6868d083a322a42ac0671ffa130c049882f1faa401c25994710476430c989936302fe497c42a82d1250a120485c85eb0d2219f471c917517d63e5c60281c509da53bc5ef52858a1a15742648572a4bf1164324864d098212042ae850c90ab4c4c22c8093228e08b4240850d0d1a1a442ae9284905f40047fe885529fa19b4805925f1ec61994261900909364af402f9363105e401295ed0071ffa19948048dbd1d3e38e4155809d1f2e4e741508301061653bc11c8fbf05822eb292fd00129fa36f424980311ffa044495e8e9f24be38e43c782ab17d619ac4078f97038a53bc23252bd90aa400480190c302ce38e45f594231de24af479554fd9ffa2154a218f97093a4e3480086650cd619b4a5b900708ae53bc80584910dae322242ac85529f736f4a7cc0991c7153de0b492bc90ab3ff403388550985425e0179096a9a3042ca68516982f2430a051c0991b7a013c84588152146028c681900902ce45a480254f58092028c39d8167200a45a480154f38afe4012a78d001299e3bc45f58e38a9df16fc80354ed83f2039aa75c0ad05ba489291bc449246d53a624c9342a9cf10a480554e581264f2c31982d90036007426080af24361fea8e6c4a509851e7e8e6879ea3e312548f853678c9a4d9a05ec061017a11f40828be0a4430a8c91053398dfa0ec288fd11f2671538e327841d0e8953861fc827d07e5537e1b494b8a9bb004400c8088a96b006c009808899cb3394a5a9420a9b713646f554d988360b9aa6bc41b28991a561aa86950a19535673194d38b7e38629d8d3b10149095e1828256836f16740db54d182de44eaa67c48d009e340ca66d21d0f2d532e859801117c15326031924ea98f10ec0e546538ca608b492753478ad64d1a841c567012a449213cd08304f153162b39344a9871acc37554c1831a16528e7c55b25aa024c8cb911b0c9e19242c891cf261152fe02980b0a97b08a42da85ec8f7f0ca40b287bf0fe952ee3bb861b0dcd4a3e2a480fd08e604ec94785ed00f601fc1148028a9730c9c97e824086570dac065832aa96f184c37288ed0cfa0d2c2f54ce58cf23392a5ac6950d0213a207dc0f901f602aaa59c74f151552c69508ab0a05b40cc816546586ba0d2c09c5461890e4f1a891c55b0e72448c8b75457a176106c05543998dea0e62080c4d1020203020bdc561216602742ba817b00220a84a32544b88261034384541780be11fa6e4c5d31b91503e11a93b8a15700ec85553b98092505a84cc00721314ed6049831b063a11649dc52df82320022668c2b9108f0aec15f8cd0800b001c00247f3908e1fca6a9c31b063248fa668c31b0632346c3fd8d5296b733440b48b5a99db4b7c1794b5980920e52578c3cb176129be1a9835106360c64144828f0c660b9a0d0ca6f035206845ac4a6f95e206945674a6994d229bc1e08a8a83d7073c01981ea99af04ec0734b5b82ce0c6418e8cd119ae05bc0ad856719d921fe2b3887e96972d6c1e08b4aa7171584a33538381d20dfc077534781720e8c0ac52e58a1a4a5634692e4a5230414286524f8b6617aa27ec4fd249d18fe2ea946b0e5a18fa3bfc1cf0efd49a61558e4ea49f02fca25445f86fe117a918c567031a164a8fbd28b24d21c5a419c4f71a061cb42c2c81b106616123bfc0b507261dfc3ef93b4a3c300bc11c9386a2cb024c859856100220054a2b8be0a12f123c0278239271647e211fc377047d215633584b290a71aec19e42738c82214c42a87dd103248c413945878b0e1c0a41bccb117c62c322c3c5870f7b1ef441b446b891611aa7cfc93903c6251a559c68d0e451af66048ba103c630c212fc0fd0a21096e0b08393039e0a649c1920083d70c8c0f5411984b6097c128803b0d7a0aaca308cf502311af612f82ab04be4a442548e4e85970ab404d411984b6014c8f08119024e47da12fc25b17d6503c734825b04be503c029803b1c9e425c8cb82cb0bde115c70c8e451566398a12dc25b05561af4927425ba81e096c35e8fb09f333e7c2438f988d7b026402991650d7a52cc94a9197059633cc67a9088a2cb465c8b2830127114596a589197059619ac8b28053281e52cc94a944325f203e42f7916502ce37c47088e451caa398c2ea92bd1c0a4d1c72f85111943167427b8ca0a967096c70c54b184b6393c1558fa084b7096c9c48301232d52be2df905e956717542df8ab2a49f503c734425ba81e39a40298e4f1be219b488d8e6b1caa096c9278e5f105f1cb42cd885684b713648cb82cd059600dc708866b021a1684731825b0b7e1b5c4178464a95b52b472184911c7952b624384851ca5096e6798cf51cc612442438e551c8a4a6412d4cd999b2335c1b147d18f561f4212dc4a104b552ae71b815f1c1d30ee61d8ba30bfa30f2a54cd531aaa0d8aa53c1790381529622581caa9471cb45585499a9323b2aa4dc0f9032d4ef638e943e8e2f1c5c9de50e98d0643a2a4bc67d0c71524627080bb01d1522e024925ca5b74b6c0ac547989b23c0aa34d0cf18792da65928b690bfa2daaa2fc4d92091512e26e84d4a86b156c88c424f849e09141b1542d93f617e45065425860e4a829d6c16722754e8602c849d08f9033e1ae834b026d01a605f84ec800b079c0028069019d0ba61a582e89503292c1868a80a33f15841d083f502b2)))) (q (q (q (ReplayFast.packedGroup 6 0xeac0eb82c3262a4e9c87881250e52202c55dc30d05152a46117941e901712e425d941f00ba066c8dd4729881a053c9d381251a5e0dfc871867b262a457c2b391bb0cd2059c9d393ef27fe15e409481091f5e374475a901d005e122489d414f881a4ffc1bf83170e522c54697844d029e202c1d586830cf61a2c1278a910af219a43369034858f08fc34d82c695230dfc2f9830d0b8e218a29bcb2b174a0f5c5fc44df8a6e2a442ff85fd16c2314c6478c7b184a3234204863d0d4a137a548ca910c0e2aea29bca3f147a17ec5d58b2317ae2f645cf84090c7a1a6c26fc3d70a6d0b1e87f86d8842b0f5c0514205920623ac47f891512221a9428c885e829f0dfc2068b15089a1ca414e814f21d20b0c10a414f858e0dfc2068b15089a1ca414e9439066608148788317029a4604161814f283e47f402a863509be4302163c40d162a0dfc22682ab27fe103458a837f089a081490d8ceb25e645648fe82c7033508165b7837f081a1ca48788b73075624b433d820506712dce5b7837f081a2c54226872921e20a741619439042a081498a4b6f86fe103458a844d029a43a433c93150672459c1558cea962b06fca5980df01b6049458a840d21e242745b9920302992c569ff81bf2966535c06f840d162a05348598cea962b2c549ff81bf2966535c09280db01be0dfc206872921e2480c1029315125a45d45b782150456507c58cce511c7e2c6472b4b6fa2ea09f494b8de31ca238fc72b8dff02e613dc511420586be0ccc18b91bb096e1c1c2b48b6f283e42f434b8205045e498a5b9d2e916e6481c98a4b73a5d24eea5b7c4b70976507c85e822b21b92c6627b88b6962b52cc0df840d0da6511c0a64b1396262c545b7858316f52c562c0857f16e52c4e58a8b130afa2c62a71c05d0155535e8b385790dfa4c527ffc5171ffd4a5e02e80b08bc308c42f085e7252d52ee23991d2a9670dfc19c840d0cf60eac8ba845f1cb551be83a847f0a25511e87880df01b6480c289868d099e46ec98a543986fe0ce409986bf25a5053e2068729037e066c0a7844d00ba0464014804302651ca60e881d30e5150be944944ea83f037ca17528d84464a329e0c69b280d4d469a2878ca3f701cc8fd84648f03073c3c081e8a64f193c170527982de49e4a1c81b6a643121496852bd8ab60614a2a916d234e4c3c94552b982de4b2a164c2c9283d4ab60fc837ca533020c1c48629060a09a2946c21f00514466439883d0b493cde37f87428a7313dc2cd85388333088417340618ab613fc85f911926aa01840cc4f11a18602ac02d85109d0b3a147888f371cf94a16383945aa4df3d0c0b78e80a1530b040b990a8a4db1164259447988f23e1a92fc5bf1bad490e2d0859f2089472e348867d09d13d060b781691e8111e62df8f50820f0f8c0148479020e14422dac2290b6a076a8dbc6052313078c7d7514b8cda19ac47650bd925a0eac05c856b1a0542e60b981d8a003061496a80af18b640048e9509f8822113a406c80d08c940ce805902b816a05840685009890a4cea803c10d24dd400e046808900ae4a62265c4cd09960562800c68d0ac6538c2ca4c5b8b26165c2b294e28e1b1bcc3869351225d0df61be93ec98b30884a6b4c2f8c264c82615c3d3078a31625cac57b206640aa5c8cb9118562e4c2c18c38972330bc5c8857d172930be2bf8581185d0ede1db83cf0792316a7fdc78f00e13f5611a823b1f5d3efe3ab94b282f74cf40bd4f97812a511a7b1c22d28dd3cae00e93269de30a549e04e9f870e52ea71cc0b925590cae356832a8733101c1cc44fd8ad213f26dec1d32485035e25480d69a4f00348594afb8ab62bea681c09525191e9e01687a6866351fc1984bdf89764ae2051cffd1a06028c6938fd5023236f474f8bde9a4f2f7c0e4900901463ff425284a70932401c6de8ffb1a4b00c42de4a318dfe13020e4c0a31ffa072488d8dbc83933ff40e4865d200d07260188d0301463ff40e48ffb093211bea0b805f2295072611d909f0f1a20543c7880f091e013c03382eb03924014237932d09e628c47fe86611ec6402c2299189236d28c668180a31a4e349416e80ad244a4bac0e584490be6028c1c390bd0aaa28fc26b85f508c907263ca87ed0476340c0518d271a4a28c47b1818528aa0b7405682b925d6072421082fa94631e543f68e391ffa130c0cf823b00ce0bac7fe86612016114c8c491cb14620a4c8638c049d3f38e424c8ffb094a3a7c8034d0381463ff45ef84991ff6129c6de84a5200e38e46818fd51d3f0aac7cb91e10cca4022681cffd1c72028c74f8bdf09323fec2538dbd00621294803848304764f1c84f81d920121e340b3908b29ea400ca658f2a97bf130c7fe4855891a340a417c48b278d028e8008ffd0146124c24284911b7a3fec8038e39271a00e430b92c8814738e48018099014636f20e2c1692275028e80080a31ec6044403381c51d3e508c5f58f2b1de204d40ae89d8838b00c40518f63105e3f54800804924c21e348458bdf24da428c7fd9005201211641ca855b22fe3efa051c82f1faa40047fe88551d3e53e46de8031092601248018e3921662fac0208ef1038a3e5c3cb878f0f1a028c4078ffb08ca53bc81cc49b09852f7e40a91c92676401242ad00329f63ff4261809310aa126c3338ffb29e240142ad92e725aa) (ReplayFast.packedGroup 6 0xc3c18b897b132e1c9c55c86d71226402c532894f029a17f43698bda964715e4887855f0ae52ae639380a32092503409285492806283652585fd141926562cb8b13200925ee2f9835f06ae435c6978055233a0494259494f929e14a461483d71939253e65583c718d9244e5b4852916ea17f459348ad8d7e17cc84946f5915a253c4bd83c31225137e16486bf0be6424c16486bf27fe1dd42bc876f089610dc26a822b05560dfc19c80db060e0c3c0a784df0276046403d85e121ae500c0c9814d0da642745898cee89bf08ac16486bf09aa19b421b837f06720c1c18785f3062e04a42e384b10d0a467486b814c89ab08ac16486bf06fe0ce40a78307061a4da4394830f27fe1354395899515721bd43a6877509bd2ae653b82ab0be6104421a8437281a500c2bc93c9221d29de55c85fb0c0e2caa4cac5f3059216b49f344d584560b2435f837f0672053c183830d26d21ca418785f321261354209876f0deb34bc09286f50bf64e4237ac99514ee1bd455ccb230bfa2d7a53bcc650bfa2f0a4cacb9f0bfa308a37ac3c320161b5c7de827114bd135654b85fb0c0e2fea250c4d50e121a5a164c14f04560c1c1868729061e0b249ff83170942037c10782ab03a2265c55c8aa914ee1d542f986f5132a2ca459f8b6706ee17f434f85290dba2df443485cb110e18ec3994995861a265480583c314a5265622387751329265e367841302991286186822b061e48e48df814f0e520b241bf8339220619ec2da84a10a6e4244099843508960aac0a9845f1416265c5b08abb0c961d125b0d00b21e637ca55dc7550eb632ea4cbcbe90c0e32022dac37f067219e418b93f1037e111c0e8943889430dfc19c867d0cf619e4881830d04560c3c8df814f060e1ca416485f3062e12840998139086a112c97585490556117c86b8a0b157612c42da85e70e8916d62cb85b51cae265c5c845b5a0162ae43a78ab689430dfc19c8679061a08ac1879239059217cc0a7803d25a607440a68435026e1284a5e809b02a616d422f940316f92d4e3ad905c847b0ddc11e90ff0db91ca61838728966f103c368822d02991ca60a78a7b061a1ca452a4b2d8bc2064a532c411086a5034a0147298e5209c4532492996c22cb42ff8b828e53283c0a7822b061a4da415583c31c390b26187830d0e5208ac1648013008650e2164c22b0b72083c0e889290e520b240a78b3727e234bc1ad84130b7246fc91c84c7041e4ffc1bf83170556054c5b98b5305fa2dba5b9c0270be64a3c5b98b81814638140af8e1096e7165c5898e5e96df2d4c8f9857296a7500ca164b3784564ffc18b84470eea0aac4cac57919d524a64ca8928962b43cc6f549b186fe0c5c19c81390cf242240e892d28e5308ac155844b037e10d42dc85f3029e0dfc1868307237e1ca419c910308be19e433d867d029a074486b92d302722654494854913622aee33284990bd126c62f984b10bce1d144d886031ffa292e5258a91963e2cbc1e28b1a9497165c72b8b9107ae0f0c5e349b1957e269453d8aad15820f1c3a8900a934b165c5898b3916aa0f1480249958c0a180451f49299526180c519480b9646180c5b04729a37e17cc06f81250242083c0e8814d0da61b4424087288a6f14dc5e945f7867219fc06042c98b7208ac0078021061a083a115d3ff06fe0c5c9d3944f21c64f349f786790456005c01084bd117a15dc2fb830f0592501418384350462045a2fbd3ff27de08ac9d384bd0aee0dfca2788bd21c619fc9e6830f27fe0b24a0281251d5e24a43018605137a26944ca8517297626c2164c90f0c0623a2115c37f274e037c9f7944f029e08ac16482930136028ca698a908bd71d3c80545b590162ad229bc5370bee18143008bf68a6f14dc2fd85ff17e514de5f8860719690b2618793a706fe438c33e93ef279a513c2f985370bda17ac22c830d059216d4a0f8477149630f45d186071841292e5258605145914de1868537187508ae9d380df06fe513c9e680db029e4fbc871867d04564a34114830d15762c5429bc0a3166e17d43018536966f311459c83c718252c560518b15078a0f5c58f860316a92c5658a83c3165e180c5c24b1598e217e45e34abb861a30ec0518a918586265e1eb83c318dd264e65c8cb70ea232a2405c5fd1475178696d81528613476c161cb8116a60f1459b422984522a42115c30f004e00741158307046108ae013801d08b20d5c2f9822d0bd2198c3328d2f0bc20494258900d132e264a0ebc3c50145053e1bf90f1081a053c9d390e3279a4fbc33c867b029a4c541d581d7101608ac2f98abb05862c5400e84b7097246ec14593f1037e0c24a2982310336198c8aa4b15858617cc0eb880b01b6037c9ff837f062e507c9468055045e0c3414584bb23764fc43a6866d0ede12c426f4abb8be64e9c1bf90e30cf2202c9e6944f089a06fc09281212376099425b941f045e1ca625984c3269d08ae878840d029e4e9c1bf90e30cf2053433d83ab03ae202c98a80df0e5211340df90b3237612dc25d941f04560adc145480b86fe0c5c22c919d283d1ca6206837f029e438c33c867b07564c549d393ef21e24ffc394880b25d2159c09d93750aee396a405c14d03ae0b0c40581bf237612ec55d480b86fe0c5c09d80550232507c0cd84b723751ca6206837f029e438c33c814d0cf6)) (q (ReplayFast.packedGroup 6 0xbac0a793ff0cd2075c2bc93f10a2a15240928d2f082626541848a4b049e08145a8828d878a2cd2127cb8516762d0c0f08b3e840b165c5898b531349075e07a93ef27fe0dfc11f814f045609340fa830d060e0c3c334866b040a197c871867b279a04ec21a8745049e0a345aa8b8503ae2ce2146c28d0eb61d545c4428da0162cc42949058849f2d445bc81d7166908169f8837f21c619f433f93ff27de4f3406d80df0a5a0bac033807b26b604848c38d2f1a0e0d5c2098231040a00a40ed828d097648bc2cc82c9162640b45bb8b790e9e2dea102c20511e208644754231921e0bfc75740f5849a03d428a823124b20bf41278a0e85fb09349ff8a06849f03d4294824d141108c60fa80f504620dfc9ff824d049e08fc28a844b027601ec21b852d04560bfca0f81d10cd20bf217fc8fd0a522412118c23f01be14541bf844b0276020c03d823127fe093417f4231862e1b342168621088e18640e8823106f90bfe127831716d6243c5bb941f0a2e07445b886d3088d093e28a88ff267e240c28b890681eb0c3c18393ff045609340ee80f50daa0bac36f40f583ea0ccc06f823f06fe0c5c07a824f0d9a10b4310862b0dd218642258447027607441be807b04630bfc118424f849a283a07ac1f50a5a093411f814f27fe0dfc2a481250aa22dac07a8997049e1aa43528b7f170a4b3c59c84ab0eea34ba255cb7716e22e1c2be8b550822103c2cb897b168209c4710424f849a08fc2a88b770a922dc407a8997170e15f49ff8b6b0186093c2088d31162d093e126814f047e15445aa80f5132e2e1c5bb854916e215f49ff8b6b024a030c697874d27aa1e1444440f5849a053c11f855116aa244448793ff16d615245b88b77024a036c061835703a234bca0f874d00ba135458b80f5280215fc415888d27aa2e1c3b58b850d4a13e20fac52d049a08fc11582eb029e4ffc1bf8317274e0ce488181dd0cf21a6435a81f5026604e421a81bf089614542a492eb049e085c29184ab095e2e1458b8b7116722ddc5aa86f328020f149fd8710895f49fc58f8b2f16362c9c1e2875b201512ae5b28b6b164a2db43ad82c683eb0f0c1bf83390cfe030435f86b50cf208fc88193a7049a08ac175814f27fe0c5c033808300fe01ec66584ab086a04b44d8908905fe07d410b90d72976081401488fd121e240428c8eae8957046409b84d5095638dc26f8e0e8787025411f814f095e036ca06815927e206fc26a84b70ace15a408c9075078619b433484b087870c5c83e805f07861202257c37f095e04dc11f8133010614549ff83390d7e1ad49d3824d0456053c29185b5113d148e0ee82eb05fe1b7a257c37f06721afc33c93a7029e0c5c21a81bf049e0c3444f424d8456093437a84af08be3962257c4af029e5034a3981bf0a451bd61868894895f0c3444a822b049a253c22593ff095e2c8c72c44af861e08ac126894f0586037c21a830d27fe33c40a68e5906fa4fbc2bc42c388be2c52126c2c3047e4ffc1bf866b0cd21bd422f80df01b6093421a8121024a15e425786bb27da1c8c90190e8849b19a41868895029e093411f861d27e22cac44fd40d02a648e49d348958556026c06f93a68deb053c334866b061a1c9c5968ffc86fb07441074253896e15ca126c30d029e4ffc1bf831704a60df49d390e301be19e42bc809b14ca0932296c2ab17d64e9a291c23f04560dfc29193a7026604dc15584ab1cb1148e0a7837f062e036c5f58a6519d62d340a643c38452111a161c30d097a02440a793ff058615dc37a8e3485874ffc25e8095012215cca01844b0e4d08fe11f814f112a22a40488097061a0c1c44f88a3078609c470e423f84560bac0a793ff06fe0c34183830f0586438c19c81dd0146148c456844b024a496411f8a0516c229342948531151d148e0ee830f060e0c341758421025242448df80591d3e08fc5028b2d16c21dd4887868d1a0e29c42968523153128165028a070a5a283a456c0a3029e0c34183837f0586438c15581dd06720c3c11582eb27fe04ec28a88ad0cd219ac9f8823f1d3e0b4c5268ab9143529c654083c314e1286e50b83c31435293652883c314e908fe36f8b4f16be2d8411f8a4d078629ca5b0ca55078629ea5afca5b078629125a7ca2d078628ba59fc21924fd22b69ff87290dbe2cb44a7877527e2503236fc9fb140e27fc507823f843208fc1bb869f0dbd137e6f28e03115a388a17eccf102990b0e35f82fd09be037c186809b04560b0c71b82c30cd63ff2161c6790d761ad435f82fd09be037c186809b27fe036c33d867f061e053c1bf8317058629940a68b4d28062cfc0df844b024a19ac32f862d0bc61d141148d070b2e395c5ca8b91078625e25a6d40d037e4a7426a4b3f85fa08ac261903489bf0c3c186814f27fe4e9c2da82ab2472054c58a82d285870b0c26f4b15962a38d217ed3ff05f92cae3358b2a85870b0c2318b30966727f450083c514212cc65998b4f078a2db2596cb2d14fa0f0c52b4b2d87ae0f1c523483f8b0620fa125c24b25012cae6fd8ffc96232ac4551858314492ae60d28e0892f70a749b4494fa956380a456c39302d22c42115c5f304561ca63bb886089bf2d8c5a683c5166113562088b2c8593165c5898e6084574ffc16486bf09aa137c5918729115a4fc411582ab06fe0ce40a78307061a) (ReplayFast.packedGroup 6 0x13e4550414f94f628bc53984f914e903d61ab835f01261f5485d407d81ea0dfc03e8357089a06fc0a781bd043e4e9c0fc81ff0136181210fd3ff0af2087c11180df01b60494114823100523abc11fc8b9118614a4459423197d612dc99f859308b22c62114d3cd049210b20dec07d06fe03d40de414f86fe03d403e814f037b0d5c0b8c775089d059614882b4829f0dfc07a807d06ae113c3bb81bd02ca053c53d814f02e228ba0bac6f10b02102c1904171829e29d407a837f00fa0d5c227844d033e1d34294823109f105960de837f01ea01f41ab844d02e2113c3a681bf02ea1a941e386f303ea220443d888310da1ffc3e0816506721afc11f828d04522e3434e8b9a851b03d41bf807d06ae11340df8a26847f10141cd422989f22f5419f912f028228520b2c19f018605940a08a15144a13e45134175955e0dfc07a807d06ae11340df8a2902e206f418a84051482053c07a837f00fa0d5c22681bf27fe15e40ba940d024a0c220bac14f01ea0dfc03e8357089a06fc9ff8579033e113c10b93a706721a6435f81750a4a0b0a0bac74d02a6004400c80ab21662adc55f86030d3a1b14102837710d21fe40ba8de2837b4ffc54f93ff0af205c41bf80f500fa0d5c227874d089a06fc0a793ff037a2e64635840502820f1c379912f1e522004a06888306721a640fa41bd82e20dfc07a807d06ae113c3a6844d037e053c9ff869b037a08fc30185fd04520f1c0514229a7fe0dfc4bb897518ce31a435f82290671097e2c0840b27bd08fe3a6869b27fa21ac4208a7303eb0f1ca0341bd97162f142028141078e1c320b8d3ff140e0dfc07a807d06ae11340fa870b02e206f4227874d033e14b45048a0f0a521b64118c873107a169a102c52922321b620fac171037a03d403e814f06fe0d5c22681bf089e4ffc508876b141216641ce41bd86fe03d403e8357089a17cc0de86b5085a049419c41bd895e17cc1bf80f500fa0d5c227874d089a06fc0cf835f029e4ffc35f944f03ee4b3c104833901b60494216823124061dbc3ba825f05fe08bc0fa81bd152107d64ca900523a6158c2ca41bd96d214dc1468913223213e203ec2d30be61ca4169820503ea08fc07a81bd0be60dfc13190c900fa01e4041820103e208ac16486011222243c01442c9921222f4014422b91f223ec01441bd85a608fc257820508be0b249ff857905a617cc0fa823f045610441ad81bd132e053c1bf92cf05fa0f0c23b84a100f602bc0328475132a283429b44a186fe1afc19c944f041207dc9ff8317285e0bfc26384b7097215242504477921e242c47443c38d7e0c5c87785ad2456116423b84730c8a50bc25e84a085fb1afc16985f3047e424c26a42c981ea440c169823f27fe1dd422982c9221e1bec87a42c9a7fe049411885f306fe048413484ab059249b435d93ff0c320f0a169c37f01ea181c35d910305fa0b4c11f93ff0b33281c34f8a0e85fb1dcc2cc42d38b6a08fc1158411132e053c9ff8a0905a6280417e8a068c3315cc2af87228b6b08fc507439d94020b4c5038a0f05fb0bf4509425f8af6097c589417186fe03d42da416d8de60c54362821906ee4ff443487ff110e1fe49ef931102da05c478782bd0739181e22f8605a7fe15e472d42fd8a521d5417e45f79422284c3a78a0e8bd70bb44fd45b58d6a0ce43bb859988a60494374453796aa2e141e28b388a5b1a7c3528b848a47221c9ea44f986ee2f5226fc529141d117e5f5845e851b2d441468b7889ab29dc49444af9416283c30189fa895712ac302924089572dfc3038b2888bf14949d34205845610440a782050976055a223c0a31c660a5c71244378be617b429b42d3941227e42c08a12840b08140a7822b08220dfca0683390d7e4ffc11f82d2886b42cc15a42fd8db222149ea42c990162d72102c1bd029e08ac208940d274e31f40a7822b0822054c05f931f20ea055c1bf940d06721ad42b08011220608fc4cb80f50592081409942c986fe503419c86bf02a6004404190b3056a227a102c411087242cc5048a11056a081211fc22b0822053c11f82c9281a0bf45c042ff8666036c06f8317283e131c25b84b9267e128217ecbeb059303d411f822b082206f40a79103274e0dfc099803d2166117c161815302ae008c25d829105f908fe1158411132e053c1bf823f0672117c33f82c902a64c7c00890b31c92130c83a824d1cad0bf615a8b2d1c690b2622f93a70a4a2c52127cf3b1e6a1b5c79f423f829e265c1158411087208fc0929259281a4ffc16491010b2e4cfc17e824f05fe0c241e1c6f921f10c2653e8a9f157e05042948f3485ff0bfc1e38a7314f614a43ad904a85ff402c794875b028229ea17ed25914ea2ab455885950aca43e455783c70bd50b26092940d05922fac72b42c9849a097433f868d0e4a0b2453a8a25155e05041e38f288593093c2c08ac114fe2b0c5508141078e14a4793424f9442289c51585290eaa412a126cb11049a28ac2be8a22847f4ffc11f8572849b15fc2c08aa6847f4ffc2bc86bb0df61c8a115c37f029a19e419c8beb19e906f607a93ff06fe103c0de814d0cf20ce41158beb19d508ae3ba857883eb0dfc06d85f683af06fc26a40f583ae0dfc07a944f0a5a0934a6a8a0a83af0c3c183830d06fe03d4871869927de4f34a2781f50a5a0f0c126823f0456))) (q (q (ReplayFast.packedGroup 6 0x2c741da8b1e8203014407ac2bf2761038e18c83170eea2f1c5de83bf165d037e18c831717660f045e040db86320c5c8bc8319062e0eec1e68bb080fb03d4679807d0d261a041a9834706360c6469c8ccd1a9e19943308d2104d21b9c6ab80db047634ac06f85c902021fec32680e28203344c34086930b92353c690823b1a7204042378a3f1476126436b8d368203346c0178d2104760d4c1a882df19fe3344a078bad0c022eba06fcd571a420d4c1a8834706360c5c020917304164ed468d82af05be33fc15d844f039210945d440db8d260d4c23385ed068e1a0437382690202036c06f80e282031a0434985c681eb026467940e3947e28f42fa8a3a81bf3f541a98351068e0d5466482371979036e020947e80fb197469c407b94da0ed453e4079955a2abc3a78ab080af01e403e83e906fe015c9d5809b01be439a02bce5b00ae01e403e83dd07d60dfc2bc811b01c64dec099854d087e06fc21884430aea38ec2ad84c323ce087c18b94750b8619ca02bc07900fa0fac06d8121025a015c2bc86bf09da15742ba405781b6048409684eb00fa01e417f80db0886048409683e927120dfc87381f7041203d49e98431037e0f741f580571ca201ec50484df140d015e18b808929ba015c02a8153132e087a03dc07b0202288445a8a9d153629cc0a0861d0052147c127814d153104060808aad117229d451285190c3a0504551814d049d040628b8529118a2a940148101029b134498f825c81eb007c00b8eaf09d608fa06dc2ff00f201f41ee83eb01ea05b406d832f03ae053c0a684bd27ae1fda0a7c201065e1d3435f83b3004a12dc9eb83c302b20b4c14688ff1222245447b88eb0a5a092a0a6c1d700fa036c1978079041207dc0b683eb0052053434380c1287e33aa0a6c37f00fa0ecc1f583dd07d201e417f80f5086605b406d832f026e075c0fb820900521f8428a820103ba1d3403386bf062e053410b82490a9a15242bc8295051207fc72c813f02ae1b140fa8a41146a28dc517869b098a0c543799407029e1e2a0abc13f0e9a2afc53d8a9d154a0c5437986a50d9613143c59081029f16a40ab814e83eb1d3435f85fd03ea424c55e41f586ee1a6c11e86dd10d6210411881f505da29e459b8a5a852b01f41bf80db065e092409b84a725bd0a2650389fb142216645078a011412092ea0393db09f1092603c80db03ae0824100808882af02fc34b856b0e6e066c0ab41d786fe01f406d832f00f20824100816d01ea10cc22082ff07d20f741f583170032015c03d805300aa265c0eb85e10da61b4484e81ff09aa2c4c6a38d1f0cb60b9c1fd40db82da01f407a843308820bfc03c86bf07d20f741f583b306fe0c5c873811b192a04a4125829501b6006c02b805300aa265c36986850b9a196c173828904910a5604b8eaf052a25044a285291295092e22e85ce81b701e41bf90e701b6037c01485b10d7e092c2e64249852a0922125c07906fe439c06d80df0052187c30e94b482db01f41f4938881eb05b41bf807d01ea0cbc09b839b00f20fa41ee83eb218e092c2088413064200640a982d30af2502c2cb8405849a397a190d0c7041202242a684a70641092e1bf824b00fa0fa407a90c702da0cbc09b807904120e6c1ee83eb062e11540ff85e10032537497c854d064315e472441ff826e0b4c2bc854d0112400c02b832082db0dfc03e80f5065e04dc03c820907360fa41ee83eb062e05b4a05854d04960224a6e81d700ae054c4cb85971626101421781ff200510168638455081e38bc1fdc9ff0bd627f21e1c45b0aea13ba146c907120a4a220b6c37f06120dfc03e80f5065e04dc28a81dd0736019c17f83e907d605b2125c119051a11520b6c9ff13f628442cc8a0f141227f417682190eb608f207ac07908ae01e41cd861d296a0c5c1bf807d07ba01e487380db01be0fac1f482ff0736046c094861d06120a24125845506b603d420883fb2262026c2f983eb07d20f740b683eb0af20a521cec7092301092e21781190496075c2f086cf043d0e6e03c837f04020c3c30f845506ae098a19fc4a908ad0cc63a78a428643336466d815d19a9092e09b824b02750c26207830708a90a5670b8e2d052a387a17fc0790d7e3a7a17ec41307510b4e6ff8deb02ba382a161d08b0f4903d6a06920d03ae20a425b80f4851b104420794be8493293c52b8a4714a209241188a5910f615f4291407980fa0fa403c809d1cb509263ad8751188d08c652b8a47278229520b6ca4514ae291c52a8a1714b228b434d874f02d908a62b0855d018101e603e83eb06fe15e408d80e300f24dec099854d0a8a06fc1ee8e3b088610c41f58229132e05342cb81fe8453110c21f83eb0af21b0418b857503a20d7c25d91f3098616dc2ee867280f301f41f5857902360fa401e8079048e0df203cc07d07d60f7418b899700f206fc2189089088638ec10fd09d03fd01e603e83eb0af2046c01e80e307d20dfca05813709ba153c2a6821f097a12dc2b0855f018201e48df8331098e11f436884370c5a354210fc07d07d615d203cc03d00f249520ffc6cd0da609346848d4d043e07fa111c35f253903d602e80f4843f087c111814114121d6c508422394fa1d6c53a421f944a1d6c51441ff941e29ec0a08a26837b1d6c507414f910221ec43687ff029e4c5c5608ab11486) (ReplayFast.packedGroup 6 0xc0e1c183028e53145422d8459118a14d428f88931a0e22da392d2d11cc11c362fe88c48df712dc2ca46f591ea4772374c01521651b8e2df8fb28dbf11646df946c8d8b08ec16f46ab8baa2302354c015216639aa352c45b08b214d428f88d71a0e2672350c34d224d14ee955853a8d3f2d2c1dac3b5079a2d5a34ec67f15651a4e24184c28d1f143484191d28d0f0144a2246819c1638d40b18dea8ceb1dcc14a439f90aa12348de881e85af0b5c319829105160e7c15b424f8712093a339c6f70d5e1d9c39143438afa221c41393df06864d72316c69b227916d606585b48c570e0c18791308c3b1d3c37890808c331184011832c8c0f1da4172460584aa00f404694b506fe082a2b3c567298117c6208840f015d177634d875b0db90c0e207830308a90c9e35381df064e4bf42ee45ed8eee44322f5c3ef255917861bd83e90899177617693f686531a843aa90fb065117268ce8480803f28c4645400f803e003c07345c3a3ea02c22dac36b27e9032606680c911a916c635581e3297116b61bd83e9089d16a68968e4c855b0ab49c44559a0ee509a2a9c5590aa61b8ca50459989c2139c8e84597809e043c039458b85823eea291c523107107a601b81e88aef0a4c9c484d59c4a219470c44bf89aa12fa2abc5532266155a127c221049d158e3a58778845f17bc876822f2175153e91292eb298d1376a3a947709ba1c5a23dc6d30da211ea2a2d4cd28d514de38e866e8a5b32c4659875d18f11466346867b0e0e13b42bb44f9869a0d240cd44df819a0ca226dc0cd0f7d135626a8c1d0e9e306a26ac7570ea6311225fcc49183e1d7462344bd881a103c3fd44af802a026a19cc6bb067112ae11a802f05bd128e3cc920889431be4884447f86ae0d2413441e98b7e07a223bc58b252111d610e863d0bad11be07e946e82eb14ac0ba445f8822066a1ffc3ff261911062ad93d680c3018479592b0886f42cc04e800d266d10be02c84a30115102e0b990850e75100657e873a87f71cec0b980b525810be617c934c873738441c0c29301390cee2ea8aaa817702ec021832f09c203ba0a4c7b502910c862b184c08637515c170431984764eca17fd457032d09ce15e827285f31e6405242df80924d343cc90a281ef03dc09b41a984723d420bac1a90ea205d20fdc3d50a5203340fd42af86e6068c20042678ec2099a14ac3870dcd0a3620991e685130cbc021948e84cf0dcc0d8880717a9098620d9218849f106c9be424b8d4e0f3419342498a96506a11fc6b3071a153c374423d8d66150c37442318aca164208ac0f30229087e2c1840b107e4f7c415888c842f1ad49e842098d6a0e0419d41ff84fa0ec20fdc6a506521fd43c488251106136c33a870e83ef0a5c98e41f5a10e44a2071c59b01c50726244936c82af126423f40e3891a20ca06fc319063a159c9af40db85220aca032c06505260274679407d8eaa2fa2032cd3901c6019403e86930d1e1a041a88347062e19ac33686891a9e355c3a286e701b634ac98983050602171c06f820d039217d461d40db80ca19ac1a386810cda1b9c1a8868f00fa1d1406d80a31aae353c34480e3023233340ab85d501be0c3418582a91a2608e45e58bfb0eae2fda06fcc4318821d5461940db80ca036c1558cf281b70ecc03280e3023233340ab807d0d260d4c1a381f70be234ac69c866b03ea353c1338d130472175406d8ba517f20c3406f41f78766038c0328319062e4c4c183830101ca34e40fac68f0d0219b439141d7830a45b20e4cc3d174e302c62085f92311038e07181c9271233ca0e4cd3901c601f4032866b0d124e341a386810cda1b9c1a8868f0e8a055c180830d19fe355c6a78d2b0baa07241608d1b054233ca0e4cc4d18ae1d5c62a40e399e60194071866b1a71038e349868103ae07742e78353068e075c0ee82670d02072437383510d1e01f43a2868900ca353c2df8c3b061a0ab46668d570e4608e407141d780ca0aac68941c980ca19b469c415780fa055a071cbcb17fa1d4c3ae875f19610196679806506a201f41a980e305c2349c85d40e381c60536153809c81c70d4c6908099068e45d41308351062e2fac6668d130146341411a8323029a2ecc071844e82db2aec4c940659a420d4c1a8807d068e0d54a54807d02da019467f81d706a60d4417381f51a7205b40e4938d1a5507d62ea8a6283af0d4c1a882e7108d072667f806506a60d4403e834706aa333411d804901ea52a20b6cd3900fa1a2430a84c280cb34e403286671a9d019667f835100fa0d4c1a3835500ca0afca54406582da333403281c905f20bdc11a8d131aae33cc212804101460abc96b41c9809241fc3f3416d9a72353c0a9c4a9098504063ec887527f9019603e8d39046601941a3835304d2054c9c68d210202055e1a98351068e0d54a54406580fa0d4c1a8834706aa52a4690807d02a618a4032847f008e08cc07a8cfe80cb08cc69c835306a201f4173862902a6055c12c810106a60d54032816d063a33e468e8cbf1a2e337c24482c1012225540fd8c0282db0c6c18c831d14de12fc148415786a60d1c130938d06a208cc1aa8d212952040667f81011a55054e30b8688829f0c5c18e90aa81c70c6418b814d1642038c0a783c1078e2c720a7c319062e2ec41ea8b1e829b0c6418b814d07722bc20a6c319062e)) (q (ReplayFast.packedGroup 6 0x137c33686de89bf005400e84de8a53231c257851501161a6c36a889d05d6117422c86630cda17a436f88c1104a019c3fc44df8f120222262c45d08b2086410d88a50cae2302257c8c70cd2022a23bc5150a9a152445a88b72802485444d80c32565118e22e86990d461a6c2e789c888a3005400e90de882712ec8a043c7829e458213ac35504e90f1620e9326878714a435243b587960ed21cec03126050d0e3a8834286eb1ab426f432188b60c82168c2d128a50dae1e78c2a84570434115425f8ea2097a0ffc41503fd0da6110929886571abc33a4327899e11da18ac4130bbd022e385808a818b0c1441940058f9e0312000c00100090c4e14c877e85fb4e2c8cf429580ba463213ac34d23b102ce01780b2845700d413a421582ba18420f6c29b03d9079611f887883bf231c045c6a901160c4a0d6c15905a503b60ef8931124a079449140c9917e22c423188b481170334064808b0d5212dc00a8025042a06b418f822b138a2a5c49d86ed041223942a38571135203b406585911d96167c77f422b870e44c431588b10826005400e8459127618940428295096219ec3328744835b085406683870192211c0458327062a08ac045897305fa06b2193c62b222225ca18ac925124e0bf63128860842b03341c380c9108e120c10a81ad0c5608ac44e41ad908e019436680cd0192022c25c84b7035a25cc359823d073908ae11980cd019212dc013801522620c3410788bf114207842ba8faa842b120c066838701920c24423808b042a135c23181ad12be104c898862b062a11441868931138e0ecc4a383690bfe0c9a10ac483019a0e1c0648309108e022c10a823f035a26844ab8413226218ac18a8451061a24ac4d183b312860da42fc8326842b03341c380c906120194366808b04560a542f69181042a17cc3c288e511a6233c1d9913106d20c9c18688d084570c7c241884700ca0e1c366845d004e005422c867b0d6606b44d08413226218ac17e85bb0e8a0c3433282111256154c0ef8f98842b0dac066838701920c2442380650d9a022c14a85ed230217cc30987850766227410a89cd12be44c4193830d128d08561b5806b0b62086410d896081e705cc78940c9819a0cac04584b708b61164064835906a2104c208840d01e610c44e2897f1242165435a851312e626dc1e094f2819308541958387089e21ec00a802506ea16b444a86e906560f0c01283df108e21ec1d98027002a007406488f3059223dc47f86a70de6118c388822b110224ec3f885b51195032606484c31c91032649d80c91bd50dd62578e5a842b10fc04584b9004e0c34183828b06e24a0c4a88215122d0dc6051837111de0f1c49e437187ae0f1447b40cd819a22ba195c6a9062723143ad8027002a007401288b88117022c463878b0d5108f61bd840d07ba1142079c4b9096e0d6c206839c8117155c39584b7002a0094079808b12761bb4312820911c6151c4e08861134e15c44da859112e203b42be80cb1dfd022e42380f31396155c1c3872b096e005400e84591332118c1b889a70c26189c11f823d1382273c49a808b0e6e26d42c8857d08d2370a079c8470d521d444dc86f10d521d442ab86c7096e005401286a301e624ec37686250412236c2a38861133e15c44d5896b01da131406583131e0103ce35487510aae0e1c39586c7096e005400e8459065626444cf823f0d6608f446d82950bda26ac2c88613125e022c07989bb00d60dd4234821b26f233046e188490e5e1ff22ddc8d7004e005400e845927e64e3c495808b03c601ac6ce432b8d521d44231899086270c4c2df85bb0cee0caa2abc72b113e1aa2066c0cd118d0dc643089cb004e00542418463134e1acc8868211100d0c5630987d88413189412440cd8d521d7c0668906835b266c4e684631351044e42388be819b1aa43af80cd0c361fd400a8025022608fc07792590aa208244c8411381861aa422e801508b60094073925301d2496428a854b0a861fdc46d8557135643943098371035a24bc36580f312f226ec10d8113062a0ff43d7461b802a00943ae861b10c222323aec6a9002a009407788610fe9186e3fa86a8819b033443d8015216637aa104c99f0c36118c4dc40cd8d521d7c25c8459019a0c5c3ae86cd10f61ad44309259042e08248c08cfb05a644443128e3f0f6226442448d629147116c36084ee819b1aa43af87f5078625ac066899e819303244b380c711ad227e3fb898d13121d444c1489581de223611f80e690f712dc2ba420984124eac10b47578eae261a432c6cf0dee01948c0485f935203344b943e58d761bf41f28722908f1174358861b0b8d188e01380150c46084a3abc847138a1d5c4df48478ec21d644ea483f8c3e115a419c41d0c9e06623aec75d0d5120ae3579104878712dc35983c290530c3422947d988ba11643ec48258e1a2302405cb15112d201e49a8999139646dc4b84801881e0b823fdc45d08b2193483c41df9f3e077c0f0896c8ff3086c42f47378e6e26623fbc7f713ae1d644e047f78ebe1d4c4e247f58eba27443b089c08f63005400e87b08fcf1ae427447e1883e0b923aec75d0ebe26fa3ecc64b0bd11f0636786f72301092e1b3824a8f7f25342fa89468f171d3c462470d8e1a22723c4c5510109188e311820a8f0b12e425b83872896114239bc06b11c5) (ReplayFast.packedGroup 6 0x6fc4538057115d06fe1b68c7f24e505f606284c3019a116425b817d095e0da4041858f09661454a3e85490a9a04940df88af118a067c045874d06e61b74439883d07fe022c3a685a712b906fe045874d096e00943b78443037e1ba40aa8b15122e23fc473821f120505f60e183410396022c221817d040a1dbc25c84b70e121ddc06284c30cc2033422e8065002a116c01290b30aea0b248ac869724a6202a164c3830116110c21c83ab05920dc21d5c45b08b2041428942c98972009c15a82b7052208840cc8269228a05fc2538ce5160d081625b802502b105f6066808b018a072c3bb858f088610e43b78383098619843a6845d08b2089403283410972009c00a85830aa608148eb83ab216605f414587cb03fa07e416489af136e23644d589b312b21bc429a855707fb22141fe42c988ba116c22c86d30a161a5c2a086c2840b0d04062808b03960e0c2c1876f0eee130c066845d08b2089400a845b0cf6171c10290b302fa16ec4d789b3135a17d4731417d896e05f42ca4205819a022c06281cb0eee163c221876f033e130c3a6845d08b2089425b8027002a007401285ab0af616442ca81810a1e42cc2ba80e9162a241c486891111fe0b242fa82048b57022c0e58439088624b41a080c50cc20e0c2a985830ede1ddc26180cd08ba1164112845b0b5616d42ddc5130a160d7488b45b5935e26dc4d589b312b226b448d863d0bea160483345ab8972009c145801d21760d0425b8015004a4fe4859857512061f2ca768b148aa712e4013801d044206643dc82e101564cbc97385528b07033404580c503961ddc2c7844308721dbc1c18661068212e425b8027003a13cc2c88583044206643dc82e101564cbc2a9c17f0aa6516a2c7c45d0d321a6c35185c71391160e04584b703961dbc279859108ba1164112819f0eee160c00a90b31cbd160e2c188e50afa236a2c1c58301161d341cb855710d221cc443883d0b1e26ec4e2895d0de20ff22c7c08b0e9a169a2c1c9d50afa26fa231c8df11ca236c23188e08aaf0de436e45278dba2312237c6a70d3625ba1cbc5270a4226fa1b2c51b0a2e236a08ac57d20890316045874d019a11640138015003a0094062872b022a0d942568515072e067c3bc8b010a8e22e445a88b70afa11ba2a9c01d21d20674258c221217511be1a188390b450e5e0668365072e11642568115018a1cac04584b7004e005400e80250ef222e40d98b010a8e15c445b85910afa3df2234c63b0ce10d9606280cd08ba116411280650e5612e400a801d08b2230445886df010e12c4234824f0cb2229431e836488d32304395845b003a116444d86fb08de22dc2348583201d12c622c86d30d9a22dc46284690bf634a208ac0c50de21cac045874d019a117422c822500ca12dc0138015003a00941c18777022a1b7c04388c11162231445c869b0bf61ca436c8869110e097c1fe889b114a316412788b70b2215f46a3411581161ddc1c180c50de21d34066845d08b208940328027002a007401284b1095a0e5c03385151182231445c889306f217744348873110e1e1c12f83fd1136229462c88b7022a11d60d7889688c71a6c045874d08ba118c445886d0db249cc2fa88d511ba080435f85cc88c71bc4045874d04be23341fe88d30b62316431d88d90afa1cc21fec63d0e65031604583fd018a22bc0138015003a009445c81b1112d0e5e22c83968367009c00a801d004a06ca1cbc083096103161cb88c9018a022c3b68027002a007401288c5115e22e4452872907ff0ffc203c3d1112d0e5e1a080cd003a42ec464864f0ce106ce45788b90366224a066c0cd118e0e5c04583fd8ede23221cbc0cd118e022c32d874d072e103430f85f308ba116411283410de20ff40cc88c1117e229423a863d108a1cca1fec62909860d0400443978c5203341c1861f0c4e17cc22e8459044a01940ef874d0ede23241cb89cf133227444e5897d138214c499188691086221c23a93d5279e25942be891f18b226d21cbc5f30c52189c30f80cd0706077c3b788c90e9a1bc422e8459044a01940138015003a009446088b1118a22fc45588b90a62101c99188691086221c23a873504be22942be889b18b222da066c341002a0334333865b0aa60ff404d88a10972009c26a8009072d0ff62a980cd0cb61d343138341003a22bc2ab90bb28ae088427a87b904da231c2f98463118a22ac1b986db07fa0eec87088688aaf22bc2a980cd0cb61d3430f86270c5217cc22e8459044a0d040138015003a00942d588c7118222c446288bf08c60dcc36d886910861ffc2ab88a5043a175c2ec82bf08d222dc45c858f113606ac0e38e888aaf088406282e705c61054464826d0aae22aa2d8c22129b116ae31488b1068216ac457845d08b2089446080cd0aa61d3431385f308d2231c46288b708c60dcc2c786db113621d487b907b117516ae22c8fda8b1f033422d8459020a163c289455787760e622a9c1dd0c3e189c2f9845d08b20894294c0cd0e9a231c46088c5117e22bc34d83730b561b6c41a85c0895f1544041926c86830d04463808b002a19a4336830b0dbe026c128883f29aa22fa1a0c015003a1164463808b095e19a4294421981161d3422e84590682086410d84c5114a230446490790c764c42294c66d0dbe12b404444af918e022c2578529118a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x41435c87c1119222ec187830d00ca015c08286b90f821aa400a845d004e116c0128755118a1b34423823f27d6150c992869704624fbc07680e7112604044538897018e3b6a08fc7751051041604588b48193015c35492730ee62312045c08b00ae009c00a801d004a032418a81051171044e35788c4820b18ec02b86f70d9e08cc22e845b00ca192c34b88c10d6e1abc35d870d117e231439488a70d92523498c40c99192135c08288bb0d52015c3aa88c5108e0cac31280c8820b1dd402b410182fa0412045c89d00ae01943ba910b0d522314080808b0f81040646487551175022e02b86bb0d6e442c187845d08b2089425c8027002a0c544c0930f0c760ecc37483e107da0a4410984d5129224e449b88ef128e1efc1b6821d06ea1fcc2eb408386a2113202bc083113a020c045810108a2005400e8085011215440ef80570ef21f642a684b70ae2129c412903480af020c00a801d0116021404481010a92047c098812d0aa2145446381df0e9a0d043b7805708de04cc08983770dba21a4435884102ca056c4b4834312e505964d589c5043e2474208844d076618720adc1fb12060d0c48b41338106005400e808b010a0224080854d1169044e0418015003a022c0428089020215444624101918e077c0418015003a022c042808900ce4cfc099811302021ddc0ad8625085a174434c819902ca145c45b4165925e26e44b58983043617e40f181648333020c00a801d0116021404481010c4a466445a4165879a537a080c1011189044e0808083002a00740458089022618944624113a0a6044c099c083002a0074045808903be06fc46041018106005400e808b0112077c0df8085267e231c3a6806706821a6c0998165020206647f241bf88ba116430a93590bd104061bb821b0bfa040412141999376147c4d74133810622741bb81990daa077c2108779098a020c17788a50ff620940458067004e009400a801d1172231c042933f116e147c2ee88710fae09040ee8089096e116c9ce813310b215c482441998daa22bc0df85f3118e077c0cc8201114906fe0418015003a022c0ef86d50112117422c84ad0cc217a441281df01160ddc463869b0e9a019c9fe886910e2221c3eb81bf043209020dfc083002a0074045808908b212b404281dd067e414c45d933f08b6147c1e189ad10b2078c4b4408b83be009c00a801d004a1d34463808b0eda1ddc42388b9119222bc45f86a3080e06fc4448841227906fe12f81f927c1022e0458083113a231c10088a5037e1d340138015003a009446283770d361b6c435887310ea210441e90f7033222bc44b83d1055e226c20d88b922921de439481b10e1e168c377857b0e9506663a688c5118e1a6c041889d06ee1b6c43488870682009c00a801d004a1dbc46488b904be226c0be93d511560664450820507ae225a102c69b06ee1b6c43588410c59066600a819884031d340138015003a009417788af0ede1ddc46488b9118a102439483770d361b74434888704be4f7c0fcc17d113506fe22e84590be6044c36f88c10cc217a20ccc3df04fa10d20bac5bf1fe5022e041834108ba116444e88c7011605d433386610bd2230410d8199037e07740898fd91b6e122445881f924d9044e041889d0bf2044c38641f98a2a22bc045874d058e23143b68551119206cc1b741bf88ae22fc2fc8ff28333020c463808b06821ddc4128ff282fb15ec2be83ab116d05d61a08fde82cb020c44e415b8d62005400e8089010a137c31085d08267227445381e3117d04162c0889a819b028c4338e32818b031415f82bd1d1d031674982c11f69020e463808b018a130c04180cd0a2a04cc082876d0e5222ea099c115160204cc46c836511ad04ce09983650a42267a099c9ab0a56267208ac115072e26ac29a89b2822b236c470851f11b1041625b845b08b2142c06dd1d3020a1652066c083019a0d0409981750116020c0df81b30ede0e0c0be80c5098619840668341096e007401284a70dd2036c0b28115089a1044a2b840d0b2a056c742889a82cb0e0c25c802704ae0a2c2bb88a0822b020c0df81b301160d0406680c50cc205f426184a708ba116411287770ede1ba41c18065003a091c08a90bb08c611d445d4115811610cc1c18341097212dc00a801d004a066417080ab24420e8462c83dd0b2215d407382d3122e241c08a890281b71dbc3bb838300ca036c110840f05c20c9412b40db870612e425b802702ca11341ef85750e12036c22e801508b600940fe81f901ce13ac67391aa82cb12e4013840d086605920dfc17d018a130c0df84a71ef106fe0998083019a0d040bac08b0e9a117422c8225118222bc44983830eee1dbc134858f118a232411083790dba1bc41fe88a48267020c0be80c50986022c33080cd08ba11641128341096e009c00a801d004a10840d981bf094e11fc0998b010eda151c89f859106ba088485d819b1192224c45c88b502ea226a0dfc4591eee3dec3558f6682671084066858f08ba1164112834104ca077409988c1114e231410088bf0bea14a2099c08b0e9a0d9c12587ef10d6149a041c17d018a130c066834108b20e2425780830b1e099425990c903ba14541ae8133018606fc2a6808b0e9a009c00a801d004a22e445a8205118a0dcc5ea420590d221ac413882308ed06fe045874d118a) (ReplayFast.packedGroup 6 0x29a403d83bb079a299a072c3b701ca0dac62f83bd18c50f261fe83cf18c20f2463b43cf87a60f3c62e43fd981230dc1e68c18876f10841db80e485f3012417c40018fa61ea400043eb87d62f221fdc41f26150fae5f6875317dd0bfe17f80aa865b0ec41f9431d8f8a1f0c3da908b2239098e01d83d683430d2c2264177824200f42b080b902ee38e419681a0843f087c1314317863a0c5c1aa834719ad0f863cc873a800b00bc00240f382de03ca036c3a5238d001611a839528221e74002806c87bb122c96843d7812a02e401441ed8b7e07b21e1c665206d0efe11c8f9487730f445de40c189a603021d7c6651c9d0eae27d873e83ab0aa40ea43a9865e4d2218dc31b21750e5e090901486f3059c0b491671c090dde05d945d268e4e8a1bac0950ac2078a1b8d34506df1e348e1436da58616e49338e2486d345bc08a816709e6447c85743658ac208621a8c55f03c50d0e00892fa86834874996424180a2422c40a80a5048242ba12fc25f03950cfe2a782b0836706cc051433985763f2a19bc62f09b90cae118919486534cf405141b38baa06ca192c5d5037d0b9e78192a720c10b261a48334806700cc97142c78536028a157c5650c62078a14bc36106b6064c8ad428b82d23b1213ec7b50e0509ce1258ff9084e028a07bc03901224b345f58053232e0b8427a834b044e03dc042427181220802133c0330625098615e8ef10fca47ba12fc37b0669095e05c8e3903f1094e2ca944d0b21092e21194e6848f0b6414541bf80a206fa121c1611e2509060b382b908e108fe102856c802b00542ac401f802a007a118c0150941089600a92168443005413040f7802a03da10fc0152519041e00a8106843b00548a6421b802a502206ec01501b9086600a917e842f00548504205802a1be2100c015261107ee00a87d483f3005468141f7802a41da0f9c0150e8d07ae00a81f283c700542604029802a00a20efc41f0b1a044a0dfc2c123bd06ce14b82728357006c23041a7853248120d0d42124150666891857282fb07dc7c54171883644841734165a50a0a3a0adc393016a1f8a0a1c707075d050600a93890122156c641919682671ea4001413182c20fea096c29903d5049694985c2822b156c39c4103834206ac0d381a315a5036697780910ac2005405c803f241a055471c819b09f203e490b810324a6039c8ff833681a73f8426c8ee88007036400180d2822700548f38a310751041600a8097098220148ac8bde8203516414840ed9faa3fb411d82391f2503a66198c310bf22e82065c093012e0b8a064c27d05c5022e7d78fcf2832375a041d45f28f23bea02bc34d236100967bc810b1df500560418015115d007638e80a2802b005402b84b7112e15cc35c80250d521c7400e88a70796028a013c6d30285007602b80150e261c6438e808308ba116c18b86970da60d3c3668339003a06cc08a825309ca072c685401d896e441a00ac01521660072012c0ed117500760418057002a009400e81b30396009c04586b90e361aec9298681119623fc47980cb1d9d022e0138083003a06cc0e5806500ae12dc3e088bb112e2324045810122b23432045c45d08b61c540828696804f22ec3548083003a072c0d98057002a00940648761024a03a408987590106009c032805701161f04096891710be3b2a096c4b908ba116c18b82170f821a5c67d82d3122d049635480570d7203b2064c083115d022e041805710ca1d5a013c6cd0d9e1d5a00ec08b00ca009c0128015003a22e406480ed0d52020c457889703620ecc02b84b708ba116c38a87c10d9a456446488c50e52100c08082671a7e343445a8125114604b2076c083115e015c3ac88651191032604188af00ae1c6c35786a90ec22312045c08300ae12dc0138015003a0094045813f25f6519c91e88af112e22e40d880c9114e0d9c1e580ed0d321ae426d88b481db009c0128015003a22e402b84b708ba116c3e086971192456408090048193009c0128015003a22e402b84b708ba116c35d87c10d2e23248ac81011a85022e064808300ae009c00a801d004a071c92888ab115e225c45c83b9162a049499f808b116e3ffc45a40c9a806225a045c45b0fcd020e0768057026203241bd8171019204c404588b527fe020c20881c2819304c444b8015004e007401288a711720324099840d11560efc05140c9804e009400a801d00ae020c45c88a7033e1d343b5877311921ca40809119019104ce0988057011622d435c80ed0d52113c1a383870f8223143aa88c88263020c02b808b116a1ae40768015216612e422e8027003a00941d983eb08860f841f688a711420a3c45c84d503ba188c10988c50e52171c2f98876825b005422d802509de444c274408380ae022c45a86b9112e03b400a90b3097212dc013845b004a116404183e107da056445588a1051e04b43e081310d4204cc22a840f082222942ca889b04e2144c0a0824d1e3104ce1f0802709720fb414783eb0706514426a413180ae022c45a86b9112e005485980ed010604b43e088c907d6229c1d9802708b6007401287730e3a22e4462872909de0db40618328825b015c076801521660d1c1a884550e3a33a2041c45d08b6114c082812d0d2e0d1c041412d869e0d6c22640ed80ae1dd40764105896e009437e871302b2500a076c05700ca)) (q (ReplayFast.packedGroup 6 0xf1c6ae43ff9c6614a46b343c787fe1b121b6ce6302ee4cd403994ad1bce4cd41b68e2b278e38f21b6d33506233914174c82f1c6501ce0bb836d1cc61a4c0398de681a3013c2a2407380ca09dc336863b078e0344039843f270a466c09c838905d20c421e3c66d29a6115c1ff80d100e610fc9c281c702122f8c0b38403227635a21b6cde71cc605dc349856d02ee0f1c01e8251266a39146f8805123f200d426c8817103e203c3d1836d08c90f1e7318177266a52b40bb856d266a534c72285630b1e37c20bbc30d02ed0c3e11d803105bd05de727817708d10aa65f58e5a848b2fac708402197d633d4925914b0cda01948f6919509c204140108e2483ab45dc6b3402185820aa40108245061e12da010c4e703aa218c010823085530aa4180896304610cae65889bd05310c365f58e4e861708dc2df860d10261192172c2e505fb19b482f82ab09d6115c7819049055613646e9810f1f56418c2df86d715fe2f8c64d42e580724e2418592c8858b0aac22b84791f0e04d47678f79092200d426c846510221eac336933d0122365c0878aff283608c4587943f0dae40cc789429fa66a42cc261804103ea120c0158eed1fe63a6c7f28db91f2a1364024810f02ea08e48fd41f5813a024499e866d02f60c340e581c72336431474b811d865647b2039c3ff1be239546b380a3021e136402480732056381404a943f04624bd2039c7ad0f56216c40887930aa611942fc807281a319b404b80d1287e4bd464382fd0461034699a83ff0cda130c241863b1be2395426c80d1087e4e14285829f038e0fe41f884170239034670280b5266a359c0248e55021e028c26f81611c32034416287a503ea397a08ec2e5023a1c7c9aa90d323d90b1604b930103c618dc2098505020905de755933d282a3ff47e2903d1df242cc02085771f4105b63f0859081532fac88a816d015238c467883c682db377c66983c68153175488a8121038610440b3803b29222fac9cf881f0f4602a4160816d058a338470d8177012e074c082819c858b44540908beb078e4e141628cdc82db2faca6a84571c6644540908beb078e52949c286d10cf21a0c36686cf19ee329c391816c8b4716fc11b884f08c9165e04c90b3008236922c7d39f006e13644064589813209de25984c28303156c8b68591030209dc8f64583878e44522c0c309069650f22bbc5bf025915b604c8e548ac7026470c4459812a11622acceeb01b23c7a271c4e32925050644793d481ef050407b412d834e50cc09645579cfa1b5c74145539c4a379c160864085ab064416a9142805b00b48d980748a870a9404d453b8ca6078a29ad48105fd14a611d85288a5b14b4088810f1da114b677e810b1ef5079e3e881e68a5300b416f4527a75618cc10c81d3054a3e5c0b24279858249940e782788a1710fc9c2919b06fe04e212bc56104ad11f6240861508f90d0e2b090b3068615d227fcf470b7e3c5a08ad19523da1ae42ad8091040245641189191022a525489144fd829a539208ac091040218bc8f6919517be08c4282811489f3024c2ad94550436075a14bcff505823ee2030c29700c113be859800d059d00ce978803289cb3a347a88edd24e23c5a26dc4db1e25107e3288480852f158427e84ff21063cac8ac92bf17bd018604884ff0ab60a5ca1a93a500c2078c896841f0b92064c1ae924e89bf08e425644db81463b3c01281a9095a3d42269c16924dd131e35c90d2898b499c9f3917a85fb10fc17e44c1821e215427b853a89730d74a1b44b7838e22440e542fd853e0bf2257c56125f512b605a816106461e9a250cf5d02223f9222ec45d08b6043c763415587c614342b48154891b1c142464025804a113e088844e893f0fc41bf81ca835306a47c3413382661f7a246c70703c511fe2ad919522b21c5a0a3c16102e602d42c487bd028d0cb626485708237046c2af832c88ef0cf49e6833506f619ec2b14475a7d23952238cbe324b2274c85b8c0c886310ec218836288df4c6c7314463903e1e8c0544461806249d222ec11108b73d5c6d9810b1dcd01a62b092f50aea1c6403492fa885f158421744598172131c1a9442fa2ce38e4a2090148373057c0dc431d84b210ba163c15f0b3a06e618e81b881eb012411a82c701e911466c38dcf021a365a227c10f1d9d113694d8f10842b042c10a442787c6109c07744398f321e5a21ac1631599109e49980e6862704340a58dc6808b011410c4001805e000214ccf370e861c040f1400186460a64189839302c248043dd80010f6d106e0248266881b073c14c90a886ef51948644353a7160dda082c55b0209018624f8060841b42dc106416589760592135c48d0819088e1a98222843b087413542478c66091a08fc3ed023d077e04881f30cc2193c0ef80ae80c34d0c030440d805a165a111c35d044510269b19000833b08940ce4055807a02243028054880f30e460c8753186d0f361e68a94841b21844e9820c86cf0d9c4044403950e491455443ff806200d46ae43fd95124a84a58876115810f4e5088a090ebe280a0dec1bd14210f3e5968b328383113c0e043bb8d3e2d145a483bb168d0f260e1909f03950cc65208331147d0ef620f8112876f0f241de407b80f60eda1e6ca930e9e2a5a1e4c52d1f7e32bc3a98c74877b0f2480543b7a0160dae950944880f7) (ReplayFast.packedGroup 6 0x472472240cb8f1a47746b3407381ca402a02acde71caa01cc131938d0bb600f418e93a104b212a402a819f0c76041c15f80cb07c609745f3868d0aba0b8c31c81e3012a461411e40cb857e03f42ed85d30cce11ec0cf863b0a0a183c3098137019609444b1853112b504de032855b057e18ec100864110ba1e8c965816722da007c37f83490c721a5c09b83332349098e72a807309520154083814704c60b947224263857e067c31d855b0cce098c72384290b4231cc2c08c4e84c7014416f908e820f015471940739bce015401e863b00e6339c71581071ca638f4a5693c6820f4e849c680590ba6041c95280951bf908f648c816f080501ce99a8072820f172c014810709a208f2128c63b1132032c15f8952847b156c34481e3037f16cc5ef407380aa0c4473140559bce19ac72a9443295a00f4336847100e6510c02a8e431c82391c2ce86d71559015631d944300e619b401e847100aa06fc9688e5c80ab0194128803d033e332c14e84c522f61a1434585af0e8636f48fe83e5082a08f402a836b09061c947234073a886094401e855b04c619b40398e431c46399c238805105821684321942514c1098e01e82510ab601cc2618483288639140dfc5d5037e3892039c29d00e5054e727802102a6098c6f38d671c32130c24184ab1c65100e0b48e0084c7098c6f342e99ace118472f42638cd639546b384931c3200bc088926122761e3c407837929aa10fc23241539c9e0084201815304c50b961728e5e84c7379c72a82e90c7639149c68059093a4e5c2e9844b1cc6098c22b863b1c660afc2318237092253545e88c5106f216c45cb4463a54a37d2225ce631c66386424880370b4610fe26c8df085d30ba473144039bce393c33584031caa115c233866d087e4f140a38e6b29aa11d4644443f8cda120c7318e6b29aa10fc23a881d0f06182221fc48b273d100e99a8e44858701241619208878f124c89d430f80920b04162c0a505871bd43ce40a782d208ac16180a68267058c1918133034d01de03b879c804302a416280211d6e14948248099061e2fac1e38ee907fe360a1e3c0991fd60f1c2498dd287ff124c25543c787fe374a187cbeb1f223b647d18099061e368a010c021015219ac81b42c59cb602a601080a905890c3e24983fe858b3844162830f1d110e9e8f691950d72434c0b6430f9ee20c3c261436d806a136405a90db08c90c3e25484831ef22fac7678d9707fe3d72162c66b1ee105de1338ec8815302a42418177098602648a84177804202a472781772072073e0e78d61091238f20e7c493090a357a0bbc56d266a051e2428e4481530084054830f028e18ec0bb90390a4a2fac0fa81cf1aea3a6c74682351cea3aec7528eb3058a21520e7c52517d6073c1b684ab1f4e0ffc76e436d839e0afc31d817703ea02748598011207214945f5859706da532c976943f25ea4a6c06483e70d720cf46c38dd51b9e371405184f70646312a1b6cdd51b9e363c6e2933b02e6118a0e7c63b02ee07d404e82932166004481c85251b6236e47ca836d0562073c1bbd2ed07ce50fa0e7cfbb1fde3c8c0e790a886db2fac31d8177013a42cc0158011054e028c1b692ed287e4bd41d386b90cce1c8a1b6ceed1fde3c8c0688fe4828f2fac7558dcb0a4a0ddc1b68fdf267a05ec7fe83c72062410c77c903b1e66166c0a343c7889652940e3919b1d2e43121b6c63b23da465435c8fdf09da1a34348836c86ef12ac76a83ff1f390db604894150c720802187cde700420c3c727416d82da164a187c66b1caa18ec0bb8e5f207238cc1728e4485fb32947354177a07205da172d18b21490b7e321879d0e562064585859082ef156c333817703010b1640f808f04d505de2ba87e1062a071a09ed08b241238ca068c10f09b202d40b0902b24b644a2054c153290d008601080d1015204f482384931ba104f601080d1015212546e940d1804205dc0548e5b20be2fac06884eb05ca374c1628e711d2a3ab4087823b027a27a41bb8a34858b374c7f583190a5212ac14990c71db103465f582c501a237047798ea10a523f5a068c2df278e39c475680d11ae10b7e7748fe101a236d2162cbeb05f902a604c8e5b004305dc0108e11015202641628f7709263652162c4950922364a054ce1101520b7c5f58e871b2a01247bb8ecd058a1e5c2518f5a85bf02a47088beb058a3a247ae830f1b2d0a7e08784de8153384499a858880e72014262402182ee00843498525013202a47d7807303ab375c2558ebc8153149404c80a904ca0274859807300564c1c9a98a3b050216fc16f8da480e72fac03940a997d60bac039c29f0b1100860bb80731cc6008405481ab892212546b040a9a66a52b2010c021015206ac1b68de7061e07521b6c0211c6506ae71981ab1ab634946f041aba78e0c3c6af40a9a66a4454090814f0842070c0b384110152379c090803b057e4f1c96593c319c61e8414987ed05f608cc11b91a3241606ac70a40a9829e4cd40548e28804301943498de71caa398c1b6924b0cda452c1e38e6b0dae230c556859b1cbe00848f682010b5e43321e3d4d308ae2ad436b8e6a86db0bac99a85830152338a039c07306da0f1c2018d61092a394a201c3c7080610e62498d64880712441e3c3c71bca38c46f78e531aca0ffe024843924110f1e6f38e3307fe))) (q (q (ReplayFast.packedGroup 6 0x942284251807a11c2111c06708b9084e2cf8762841f0bac22341e18696088a0e2c35904e906de2b4936480f71de403d41b38ef20eda0d5c515035610e20d1cab5283a2aa20d0c2050e41032602880491af90316107922d042502fe28a8054816747b42708104814f4cd4a43403380420154048819f014a02640538561017e04dc7d380b3269600cc6e7920903c21e6c08581a280673b9c6d98fb700920b0401940b38c760a7405982bf018a08d490481e10f42042c3f68eef08460a6c17940c58166067c6dd80c51b0102ce0cf813508b63b9c21a80a2814f02640018beb014e024406480b3267a068477d41a38fba3bc477141a18346068415f863b198a331c6c68169016a05749658c910f3637343ee855b23da3bc40f185751b5618d45ef871d099205b20d1cdb31e3a02d40ae932b0802135c8f68fe2816719ac0598d811dde06dc77340b38166373c0d0c10b03c102ce6d98f1d01464ca405940c99e2a3b5c6d080b52656057420084d723da3e92053c0c91e5e2fac6e38f9d033e04d40a58ef703c23f740b882cb269600447e180a717c105c67fe829d086903266e3816925461e6c5f587b524263bda062c1630646108c5a380c51679029e0b381b2814b008402a8091033e02640538561014a02fe97780d9241a38e48ca915907ce2bea052c137027e067c09a80c9017e00bc08881e102e206849a5858b01c900ce0d980a502ce00cc3cd41718222067c31d84610926156489d919502ce45b418a8102817f04dc0cf8135019218ec0e280bf26960b8c6c382bf021a2b2c0b88167034638ec5f08aed039f00441ef809a82e34d2c0d98dac817f067c09a829d02e235ec211829b039e059c0b78be11b0a02fc8f691950d7213b20e7c2bf2785071631d8d79021a06849a58da705820b8c56581b3034a2bba0d9d27b04f20a4c1c8809b00224bb20d0c29d02e306cc05140c981920b0c7ca40c984a218ec6cc8d77057e03249a582e3057e2782064cd99033e366c2118163159e2b2c062d43d081e0682053c00301322fac062866b014e032408881e1039e0712064c19f026a36e46c382bf0c7604346c7819f02d2057456281711595029e0648d991aee362c15f80a683c300bc02482352475071676184930389032616181cf1da503161318beb033e18ec09a814b03c242cca65809d13b20044015816725da0a5c064816313c23ff40a680c483c3052c0f082cb269600440158be125da059c1c882a504f20f1c6d442a5878e367a0f0c14b033e04d47fe8fa103c20a740d98d7f061e3b8214ec33d0d761b04a1d41e19ffa0a84954801100562f840b382970366058c9c0924915922b1c0f08ad4852f0f1c6bf426397d603f20a5c14b062635fa128c111021a35da0d9c10d086904f61d9819f02d228642d48a5c8007000c09e8eb3027a3af409e82ab1d5606cc74d93ab22ea028c7488d7508460af411d811123e246b417d41b3a75645d499a8e9b1d4a3a4424881b2827b0264155813d20a618ec8ba82510586375a128cdb7052e0392083c42302d2057c083413d85560264020813d01360a4c7f283191b9d08f601884950d8904f615593ab0c7604f48ba82e304ae067c09a8251057e0b0c22880a3047a361a128c0a304a235e41878ede84a304340b1858b159508f60b18aca838b067c0b494f71af200c422e913a827b0aac9d5813d25de0a9424881c5058636b405191631b1d0716791819f02d236e425092d8827b0aac0cf8491027a073c6bc8ec3006211740e2413d858604f20eaceed039f53dc79141078f3e4b2a001c107000602640e78faf1d3235cc758849303a9073e759809904ca3a3474d823717d6067c09a89dd022204346b540778c16213442587cd102a42648fc4003820e02640018faf20a63fcc1ff8dd68007000c7d38fe51b9e1254255400384ca115c03b8003046e50c2001c07708ae09942df8003039e36e411c80e517460b04a4e41cf8b7e067c14992ef026a36e4250823915c9000e24885bf0146000c5f58eec80ef3e546d281111faa482424b8076800700dc08681630646136423290d5000506de15f82352412108c14d8cec82a705bc95c9277036d041e0838eb301320a0499e813717d6054c6b98e9d1cfe39cc08884930479054e04c815308ae0a040e7933d033e2fac09a81371aea044411c849715ca2bdc3368985161e1b5c2ab900b1cee08f60af836c839f067c7548d6f1d4e12d411c849702222f448688af682a702647d78e8b1ada2fac08884971cde4cf40518163050204dc1b68e78820f026409b810720a62fac77d8f391b9e12549384107826e067c5f5813502a6041a09bd33d17d6158485994cb013a004415092ed25f604da0a9c45717d6054c6eb8f091e8e124c9384153827a04442df89ee827b363ca7b8d86820f4cf45f59415020e42cca658011095e4bb409bc5191829041e7d7819f020e125c27241079b1653dc6bb40fd9df253dc79940e580920b1202ace5b0042393c0a980551bcd032e2d0853e80ab01540728d671caa012409e80ca81cb3954072805501fa0124065908b2856397a072c05501ca03f4024855b0c76032c845918f014a059c5ad82b9058245b42c985051c4a156c8ac829d26d2005420c87190ae903f602a8d6681cb395402a80e501fa357c2308e4081fb073c9688e5e81cb01540e78af50196) (ReplayFast.packedGroup 6 0x465408e8155017e04d405184230372040c56781631b12463c3ce88f5020d06e63b580a10b2105569c580b304ad03660dd8199021a01540a582eb0082145404f80d9017e04d40e7842302aa058c78381b91b11055628a8acf00ae47540aa943f15a62b449f5851f15ad073e08680a2837702640cc41b9822216740b7942b24ee06ea086c055058606645f580550a2a043402cc55b00b1043608685150332026409a804100aa02fc04f8195017a276a086c51500aa04349de819902960bac04f81b90d42117c71d81cf17c106e60a5804100aa066404c80bf26964ef428a813505d6027c171804103722bb4214906d08c237720dcc041057636bc2308fcc83330154165410da77a15841d340bd82d205bc7a24059a32a1c74050816c80ab043402c81d502960bac02a866108a5015602a819900b207540a586610496066c175821703c901560cc805903aa01540a582eb013e156c1458219041e0ad40dc8661049602f20dcc4530b5245ba05ec55b0432027c49f8c190402168405e8c0105761984713419ba806280a0ccc14b00b206e480284230336019c02a82a505160662152c14b013e0654269806705d6145450e91e3062106e6230819b833602646ea819b0132016402a814b013e16740b780a30372363c06c8dd28337066c0a582eb00b20adc57c8e5f00b2015404f8e5b051606542ce816f17250a2e1b28256833701545f58d671cb6066c163814b00b2028c0ea83650cba0a941458e5e858f066c02c814b05d6083c15a8e5b02960164051842303aa0154175809f05ca0654163866708a6134c5c742c7813e065417482a4833701640ea814b05d614549d0931b093a1a541f18be7041e0ad40cd8e5a851705a4163419b80b2075402a814b013e066c14542e982d2285a145c09f032a0bac330824b08a62e3c60b84911e8107e624994188333374c230905a80b3043402c81991cb506ae32e8276833301540ea865d1ace0de40d581f880b3396c0ea805502960bac28a809f051601640cc42a59e863cb41ee8f46833314547028e45264242c472f87a10cba46540cc88310e1639ac21485a108ea1d9202cc03b271a4e8402c931b093a1b442f385e5212a0cbc213806505390a2e2b0938b0336456415241e5856a083c52441998ab606620eace4f021b2fac02a40fd8b4227b2072c5a1150902f62ad8655226a45b2050d1ed098e4652045c55b235245b202ac0551e0603f405e81d500aa02440a58d87009211840838f050f1a156c84582191dca197415d80690516028202ac51503aa04d402a84eb180d015607e865d00aa124424981d51bad015602a865d01f90156a7b81d5029601546c78461020e3d0c3c6855b211608645ac8f1a80ab02f428a81d5026a0434048814b0ac201a410c805502c6028c9d581e50115015626c803500aa37547e582bb01c90796175852504ca4d4c4ee40fd83aa052c1898dcb01fa085c024810728223f120eac099017904ce11b85bf15c902f672d8515017a04d46f880cb021a14540d589e7096a19844f685a11cd502f66f880bd0197197472740bd817a393c73184d90a2a1244a7b80cb093a4e349d085090a0a04cc330868f0c960804703916d131e079489b84f08197124426c810d1c8a0da48e48e6b105a032a05ec2e9013e393c05e819503aa0c3c6f6816f1bde0f746f4849d1bde124450f430f806a136418a8055061e057427984f7274237e218ad4f71c010c3e2ce85871c0902f605e81d5a636397c9908e44817b393c72f8515013e02f473183dd1c8902f624e93a1017a0f8c9578154829701040a58ff7062a2fac0a581d50cba3f7a0eac31d06320c540a58899061e0754034c55b0432080428a80690a2a04d42ad91ed232a3cac38e86b90dca434c28e8591083e12ca18ec14b063236e42308fee8633026418ace3302970c3c28a814b062a2fac09b80411e1653dc7a4431582960b2e0208e6882970c3c1d7866517d6026428a813501fa145404c814b05563e8401b8dcb1df245440b882cb0022491c89d43139b96118481d429d81761c5c8ca41f982224b620cdc5610172459ca3982191c7207e40cd83a306c20a72188c11113b5029627b80a4854b0254152430f9fd601041e190608617051c248846e8587010483042a5855e0a762b080950b324bd20a9c201026719149c641078092477205fc5150a5a04346c440a588da206c410853c8083145404f8021017e026414e813300820a9415f80bf0616145404f80a52756028c211830f0122098c6c3810702c6363c0a982c31ba90c3e9d5863b013e45d417180990146027c12b813d1b1d0c2e05f80410132374a152c04102660a94179c0991b710b0e9d5917500d301a408e42a5826638ca02ac10d24f1010615281330a2a027c16180e5058201547f580a50082150c7dd42e5885e095a16fd05f28d6407a162d23522490ab628a8f85004a0e7c7b542a5813e145401041338266019c14e8515017e0aac5f58135004a027c28a80a5053f13aca3c89e8826702fc155829f0cd602fc5f5829d013e145401080a509d604cc09a8d831ba2368c08684d90b7e115c57f413397d64dd41568f03021a13647d581331f910a7e04f8515014a40da05fc09f017d04ce09980a2853b027c28a819f00410a5e78290651f5a0a7c7a140d18062034213cc037061509d621d849e84c7)) (q (ReplayFast.packedGroup 6 0x504a0afc09d05261994033852504ca01940188d231f2a05540ba82391e462ca405a81610f02028c0a68fba829f35447f981551faa42e47a340458062398c72f84950cca38cc11d934d0f1a422c0228e5a8207040c018800f1ef2413c0a79052820719940818f851a92352c832849524e23d0c0aa905a8207040c0188f7f029e417a081c103092a19847c38ff302be41c2081c03129a2343c6888f871eba05540818f1282631254244902480a31974002c0051c9e003c8188d391a7a045481b40059df200fc81d8051000a40f472784950062058c7ef823b269a0be40ec878f05720aec0b987cd1f8a3ccc9a5917d1ffa07b47d040059c9e00fc77c80512076003c81881631fbe05a480992b7001a40dc00790311a7234f402481551e6604c47fe93ab26e23e840028fc482d340dc01f84891df240ec02881631fbe00c40b48f3302e604c40ec8ffd046a4eac7d04169801e40c469c8d3d02a9058e0249037065250540bd82ab1f8a3ccc1338fa080a340ec0188f7129a212542449037207a393c028865f1fbd01460078051205e34d46998f6f28561e6c3da870302aa3cc2028c00f0cb6058c859800d256e43f40288f6c82c73d9480b815f821605bca15927707b5053e24a94d080a3120ca68403f826e359c09b814f007e37146c38dd31b9636e40288035199e33340078dcf0cba375c0aa8d8f016a165c04e8525046e16fc149845704ca2ca43c081611b5a0534051415586ea4bd4318862f207d053e09b86651b95045608a833704e1052e82f8f3d090e531209bc137290d050e19b8374827b156c2c983ab22d900fe01f810d026e369432e866508ae09946eb8db926a650c209bc099001e446c72a410da90e372a05fc1630485010624c90bf002e4e942ad81f2807f00fc9b7803f266a003c6e7403f9b9600f48598e4e801f00fc00782c2807f02fc0078041013200fc6ec8ff717d61494024849300623c2c7d8810f046a50640ec8fd102ce0534a6580a3095a3d2201fc0bf007e026400780410a2a027c0fa904081e71da42c840bf801e0b2a015c3bb076a0ee2007c00f01e600ac32e80650986120c332810d0cc22fac05f811520c63eaca3c8feb0286417a05fc00f01e600ac32e84c309061994086866117d6024428a814d013202fc06c8fab1fd650647e440d98ab6034605081f326a902fe0a38db8805700fc00780f30056053405182190c6604dc05f810d0cc22fac28a80992166197426180d901a2003400984b3090612040a3864d0c96012414b829124360932015c137017e0434079800f0cc22fac04c90b30cba130c04e802b08ae09942418293027a051c0248fd5269a28ec3ca878d09fe1fb484582f724660ce20a3c0990b2e376c6c38dd709b2050e36b8278827b09947f78ff91f2a36e47f9859b02ea08e45f440bf821a003c5f58515013202fc0a68365014613ac7818fab1ba60c8ca3c810f13d24e9c53540bf813a026415880bf1f923eac7f581f91ba504de33280f2821b149400740d19b723fbc77680d11e4503ce81b8515001e02648a88d3901e6043408a903a821b145404c915101e63ff46e58beb1df2043c01880d11e664eb4a6540f38a4a3e8404c8dcb267a05347ef94191f89036619384cf0a1a09741a68359038102fe04e90b300220dda05ed49f0286078a053c67f249901a61328a38801f003c727865d0062124c0248e630cca38cc11d80710f1a422c72d80451cbe156c10c83951c49011639d8b591c0a0d94712400f801e359c727865d1c9e4cd40a38e19075e38cc73194d508ae08dc45e8e5b1cc6391401f85150cc239ac02284751cbe18349829008808b156c0f98180801f003c6b38e4f03a600f499a81471cb6145401f8097266a3914319809f014e197402282011be239ac72f84d908ea01a2053c1210c66025c1b291150386080425e819c801f359c185803f1c9e027c0538665001e396a053ce4f1c4a37c43328e330576029c32e84d91cb6398c722803f0a2a198473582510dae01a472f81810ab6193c4b181f280d340249558538801f048488a81c30cc2104400782b50c320f22007c14f0242010ca48832f07520e5c0078023033a0804317847e807f01a401f8f7e80d301a401f80411f1501a605e8beb017e197405e80f30122036428a8067026a08042ad809f00d202848ca8739021a4f94259851c821b156c8ac93550b261d0432881c50325041e33081f30116164434e84c9251503ce05f80f30cba00fc7c340f3817a2fac0794103847600c49a683e11f0903ce06c803f00620ab401f8515017a036424b8107026e019c09a85f30206149c132845708f203cc11d826315c903ce04f819500ce04d47ac822301e62b62081c031092e00fc0868102826f0d940188f5d021b08ec9dc8f54820f036402480bd007e145409b82ab17d64cf428a84970be6136a06cc0bd007e0362081c03f1eb9036604c8d96817f00fc7b840bd807e384202ac23f03c500fe01f8055058500fe0cc810d00aa052c17580410a2a027c0dd80d9017a028c21180bf007e0c5c05982e31e923f4415d813c817f052c02a810d037603640518423008202fc0818f49275e3c2a081c0411b2236240b4815f036a1f143c8822a817b06645f5805501b2010405e809f032a06ec28a80bf026a276a06cc1bb0332024408680550296010428a856101b2) (ReplayFast.packedGroup 6 0x24c10041c189c2139c8d041bb80be215a002c005050106e60028cfe834f0014680419d800a35d20ccc0051d4906560028e9a832700147444181800a39d20bdc0051cfd05ce0028cfc82e30014740416f800a3ad20b4c0051bcd055e0028eb8826f001475d412d800a3a8a07ac0051d7d039e0028e8c81b3001475940c9800a3b0204fc0051d21025e0028ebc811f18cc1384061800a3aaa028c12f038500fe00c800d01cd00de0c2840909865154a718c5b05c220042a493308067001475b402182ae078a005d33300163252007d33d282a0d0a005c54d098500160058037000a003c7f59061026e374c904879b0fba3bc401f8fc8801f00cc007936f004100ce01b806100660bcc019808f00c2025c04c8050812f018404c800f000a00dc010946102be199c6eb408f8066018404c8dc48067001401b800b00663f6c81492090f361f747788fc1007f0184005814d01e900ce0198037001e00840028ff70016130c25291e11fe500ce005802f000a00cc04b808f007e41ba04bc00b026212aa047c00b046a00bc030800520d212240ec816702e6532c7a44033801e4734010400f80160774007809f006500fe2ad803e806f002c0ee800f013e00dc019d049000a00cc82b403780420184048800b000a00dc88d866d0cd64dbc036933d023901b68308dd3203e478482f4037800a0084030800b22364dbc335933d014600dc8308dd305be205c3ee81a7282a3f2201bc02100c200dc99e80a30cd64dbc88d800517d6002ca0a817b00da023c0288f0b1e92106c7e8408f8016023c0648ee5081a3b12047c08f1f823f3c78d868702c24a7c428408f8016077412d84ff025901b600590691e0a41942bb8fca806f0014010806117d6002c01b90691f0a3c1499e936f0cd6028c81190650aee1a1c2438fcb103e4dd4047948b1ba900de010806117d6002c99e80a30cd6025c253803700a2361c6eb8577282a36b201bc02100c22fac9b780970906129c01b866b000a002c0368f8b23c23e1a036c00b005e53449bb806d1e1100de0058f6b1dea371401b94d0812f130c0104061812e0082024d36f1c8900867278005001641040108fc500921e6c3ee8ef1034e0ca47ef40498132372c00290410042429c7e24021a90e00841508fdf054e0014820800b01ea372a010d03725de3be4002800f206234e400581dd013e0084799809b2696004401c92ed17c2372c1d281670092463c3ce88f501b23dc4085817124ba5104030850281b300148209037001605ec07a8fde804340dc9778ef9001e40c469c8005208234f400580b50136003400980391b9650547ef84ab0906140c85f903b081603d41c884dd0c6a0a3a005c02100161494727402181b2002a001c0030041058e831866720bd0366292809781b238cc04b866b1cc5025e0078e5502c60014734800f1caa396c9b78e45090e33cc67a81691cbe156c1928e25012e07dc40281e3207e4bca0b4c0051cd2003c72a80d91c664dbc722863f0cda39aa06cc00f1caa001473480d91cd6199c731823d02c7446c6b340d9800a0bac0078e550e9a057a00bc499002d002e70c80d91f42003c04f8fa71a263eac002911b238a156c6d28edd02c63d440308f9b0912002a0b1c55b098647b48ca85410a9a4d5c0b640d99f42386400780d91f4e3e547d680051f620afc9b78597047a3e6c7d78489094a199c52f8fb327c64e6206cc00f013e03647d18033000a3ea206ccbeb1dba3eb49b78f9b01b23d440b180991b49058e01a848929a103667d5936f1f364cf40518beb1dba00147d8911b0cd60274a0a817b1f5e03641498f8f1e2e4e7c160817302c24b1c40b415f8986129433741578826053c2c840db8d1a15940a780db0b21053e2b286ff03c5052e34886390641018e03185e302ad04560979152802f42fc00b8114812b02541624115a41e42fca64820082072f7c1ba4101a5fe1de2028cdd9000b0144002800f1ca9036624484871bad011688d94868083148c2d24005800a01048e282a88083036400280450082446c5f58e5f19ea38cc6798d671cc600c411d849503b205cc70281551cb5036632e804080d3417c7d581e91f9101465f58004808b1994020c30d000900fe247837080174d44a454005807e0014022805100163c2424a800f1df600c40208f02801701440228005007e003c0058e55007e003c0288005008a002c04880d92091002e3498031008201a49b786650062012482f8feb203e470c3c7878d2116052c9a29229211e04fc05a84bb1f920ae40058241029a073485a406980621a4c72d80418ab60104332915900d2019408a40699cc6391471991c906dd0116002803f00a201147828df1001e3bec0188f09092a01b4033936f1dea1994776934d05f207643c682b905762054772941322fa15fc034406d847608e47768edd055637c2022c051000a00fc02281030062003c330806d209e41949b78495204619947f7823b238607643c68167211620545ac908f03923f2c15c85d30c66086432c828d038d01b6018800f00da414c24a86651fca08ec0ec816702e63ce4a65904880db00c49b78131029e19943308feb20be08ec0ec82f902ce05cc15c82bb1e7a3f24319814d00da04020a7c66500ca4dbc09880310092019c292826508ae053c0af823b147628e49a681d90b7e15fc3c68f9b102a)))) (q (q (q (ReplayFast.packedGroup 6 0x465ca448d531c1a19742618203244604bc25940619cbe000c0568f850cba45c429290b305ba038c22b806502fe003400990bb0c9a19242db80930aba352c08d4005a0b600dc7bf4003800a000a01ac0dd0ae500ce24e8090800b2fac0b440038066000c03086650006025c030816905564cf400780f5015214540c0824901ce028c0b894150002027a001c195012e041c001806102d204dc0c080990a4a00d404880e7046a001407a80a926de066403b8246800b018429280e7013202440d381b90cba1984002845704ca03245f48b290b3603640aa936f02e2066405a8161009e028c3c0823e820f0a4c04e8168812f06040cf8003012e041c0488135021603640ec8136820f02640b44097820e025c0308665012e04b4048810b01ea055c0b482ab01ce425c0cc4157812e090c030412da6de018204bc061020e4dbc0488003012e0654030865d02160194109812d02e6055c1ce81550f1e09f40bd4213821601948f8878f0f6a04dc0d3870302aa05c204bc091000603d40308035026e06640ca804f091216f492e80970f1e1e543da88310e0605c4a1f870b0426199c0644107a2360182001c1690132000a068c55b020d000e2ad81d503c6000c31782af01a2156c8ac8065207e47b212dc59b098108a6114857283271abc37540718d2219f4276400380c201c42f9803701ea02440b481930066000c00b91c503324a9c0c0407180c2091c07a807102d2199c01b81930122036408880c90b4227b4128cbeb0269091e8e6809682df13cc0b742438cd6025a11fc14d013d04be8b582d9279602b4057801b00b6091c91f82d707420d8c0cb812f0f65080e16c912b244602b4057817904060eb432e887c82a3105c0a88196843b19eca4b41dd893603520e6c667038500568e680150cdd063e0c78500833b064439e8594802b07dc2ad84e3100a005484684fb01e506360e2818d10fe159ca7180af050e0f12048c0911acd061e61a93e5080d061624683b0828f0b2423b40778b7e175424380768127024c0f141338e5a0872048c0911b7210dc0ce40918a4a36940ce8ccf199a077417581331b2e02748b881830122061c05684fd067d02461758dd31b96090c0ee819d0266365c602939d28c6363c8b8803709062fac6c380911b9e06146eb8147046e16fc3308b29047e058405141859b9e37546e5849b0cce19746e2844d1bb60ef49cd8dd88267372c5f5819f030a061c6e7813504c604cc33380fd1bb504ce0ee82eb1bae099422b8132830f37641758dcb048606740ee936f239a30149ce8dc5045e375c2ea82370b7e2fc20c2c2eb1ba6372c1218beb1b0e333c66681dd030a055432e8c05273a363c6eb815d046e16fc59441859b9619846ed819f1b9e04d413185a11b9607749ce865d24be2c2201bc1cd030e061401b81690ab615d422081d50cda149404e81e300ca1da4158863503ae1642124c0d9223606720c3c037006600dc2ad81d502d215cc2ba86b9013a07342618beb023a0fb40e381cb030e153400f90d30b21073601b806082db156c0e682490a8e05b42b841c38ab6008406d814b0385075e2ad915923da13245ef41c3a3a6022c1ac8744830b00dc01940518d3a0cb201bc18500ca4b54a2a909d04ce00dc02891e4806f099c12881d704b6070c01b426784b610220ebc25b0386024c0eb814f03d1075e0eb903684bb3f541df425b830a4274a7192d500ca453c0e3425180ca49f20e1d2e10012061433084090986515462d85490385079e3578720800f001c0f341cf839e1d7c3ac8bfe8487130c08642178e5a085a120d2d5012608042ad84c30c5e191c2c88649262642ec0d5850f003247da11fc667001508ae43f84190acd08762ea8cac842f13dc2c2846a83f30b649e580af0036016c5799341032d07a63a2819103d1040624c941681c714948c940d7820209b4a31809300ca0ecc00580ad05ba038c06b915d0a4a45c40068013260e05fc85d864d0c9216dc0f1855d1a46046e21887170236072a071d46300ca027407141018526027471940e381c619840b484f905ba024c0898ff9098619741368ce105ba02b4a75854f087609d41159339097d038e0718168801719bc29b93d700164654221855f098608ac08081c681c709b410b818303f2157c1d880e30cde14dc9df40e389864af48e690390952199c0718ff883f3130c95e93d71ff219bc8e690390952038e7f78fdb1fca36e40718ff681af01940b481f901ae028a10bd4e3015e20040e340d784da0acc26182170cce4af432e903901ae4734107421784da0acc26192bd047e0904a3890bb0156085ca3880930cde193432481e3064e12042598d2304390906005866f015a0b74670854e847f08ac2a8854b047b072c1f6857884571bb40e58be32332325210bc71d27ae198422187790abe07b20fcc06502d2130c33581f8823715d408d8578841f397c6b38e6b1cd239140718e5483f30c0405781832626078408c84b3014633d42a7416f821605ba0fac41d022502c69ee83b1082e02c20f9c535217507b697f874b03d3107405741db80be076a0f2c31b00b6065c17080ae83b7012c24041d98b3a27b20eac091012605a20e7cbcf0ea22f320b7c48906820e72038c169000605ba017c02f009e108c8d78070839b4f94a0d928a83930d7c342948903b504f60b3813c838b) (ReplayFast.packedGroup 6 0x348a099c003000204ca0a2cbe517ea15f45f4414180023f5412e8ff2826f04dc5738add07822b6a09bcae915c62b8456e857d02820e62066c001019904ce1be91bf063504b6001800106ba016c18d411d80060174258411b94a628b452a85330c06414a06bc0010006035c68c411980020d2c1ab8454822b075400183bd03ea02ba083d05313e627bc2fa89f081ef27cc4f6851f13d503d625f807281bf000c87690ba8093000c0ea9073282e4c4c86183270a7500060008665000610dc02485150002396c3368e6b020e11d406f8037098605b49c98e1081bf000c000866d1cd639a402485150232397c107872d0b3606ea024c0df0092395472f8e5b000219b407a404981be000407b80491ca903de73480f7020f19ac00040f79cc600043368e6b0006046431f809081eb07542ad8021098615048f6400f847228ea000ce4f24d2000499e8ffc8003000c9b9800f023202447998fc51f420004a4140a5869a4a1a04ac1d50e961bfc1a8400f801e393c0019373001e02548b29036812b003c99e8e4e8127430c001406d93b227b40d889e4801f19b4001800f00ca041c07b81e10cd619948388d5120de024c3a4836320ca1cb4036812d1f0d01b6001806d02f20452007c665000601b408c8091012a003c33680bd26de029204ac0950cda418a04ac0030232024403680f7092a41843a6809501261d247bf905b0b3e1cb431f8c850932407a052ce6b1c8a39a49ca872d1cbd0256001806d00ca03dc0f08119012200dc0bc9169230604549128d591a5a352c31f8d54812708ac001406d8cda199409b806d0126067c07a40938006075409b866b017a041c052805f21864c4c913830706020254286848120e63d8c329867d012606840a883f5079e028a052c06d20b2000c33581e10bde02f409b806d014a3dd4828904d2032490c19d40a5817a04dc036866b01ee1d240528f7720aa490ca5140a5800619ac0f085ef017a04dc03680f70e923de482b901b248604ca036c13701ee02f43a48145023601b433c86830e4205246a18003089a19ac08c8091014a04720a4c00302f202bc18386cd06d501b6001810703c2019407b8363017a046c2268145026e19ac3a4811901220524052811d088a529c00180f70232024405e87490cd604dc0a2811b089a0524052811d02f24cbc0578301060a006c006837f041601b208ec59b1f021cb49cd811d1ed21b5c41b411d8212166c08e40a58006166c08c80910222052c24b86d7014a20dc39690208297000c08c80910222067c2cd814b2946409a0a5c0030b36113408c84f727362c0c1288e64829302f409b905a8237000c0a281370cd6019407b80bd0e92041c0f0916920fa430c989922706c60c1c18080950a1a0524921811a828b000c09b866b00ca03dc05e8749020e0784835814522d241f48619313244e0d8c1838301012a14340a4859d1f050256001907d00ca19fc34686910c7202520a4c00303aa017c24090731ec6194ca5b86910cfa472c04981a1040e05441bf83f503650516001866b023209da09bc0030cd602f408381e1001e0dd49278137028a052c0a48e6c8297000c02f922725ca12020a4c003017a41ac00794630cd611347238e671c26175465040a5809e02920a2c003026e19ac1ba800f28c603dc05e874924ae051436b8e5f1cd21cb410b8e45244e0874372832a828b41bca519064826f000ca3180f7017a1d2482c904f1ef2415c396812d8b3e2ac208ec72d27362c340888f6a8237166c7be41078006016c0c480aa81ef000c166818b015d03d60018f73009a3942079d4af1f55039e37190708133039c04c84c3094a4122073c0030132039ca74904881cf026482f80e70122446c82440e7a03e00dc073866505ce3dfa073c003009e00c401b8f7f1fd63c0c79e823b238616f405a87950f1a41843bd87ed0cc213f48318fc9085251ec13782fa80db000c08c806d1f55037e21b800281b316fc11c8b288133037404c80d881bb145401b8091026a113c28a829e81b300dc05e82d30a2a13aca6d8a0681934b548e940bf83aa000c06f8201246218bc0eb40bda3d2000a030c00500c2005404740a9800651c4261409f9316433494540718ab6465405080f2802b000c00a81c5006e03dc2618071029a025c259931304fe027204bc00303aa4b54261855b0936199c010805123a501c601b8f54802b156c8ac803700ca00547aa4061800a0184038855b02be4f5c051407180e2023e01b8e1081170754346814a80e307542ad8beb01464654050871d004101860ea800304da00dc789800507660e4c05e839b011e018406180bf011601c4861931302ce0ae40ad408b800602d41c9855b006e130c045928b234e059c0a287bb215a05f47ae408b8006156c0af819d0986120c0c78065016a00dc1cd839322b21c2c30387710eea45b42c881670a92056c0a282b90f7642ec401804700ba0f6404f8363063e08cc1c7407183aa000c0e280db038618e40a5807101164a2c39e8606811f000c01b8091223603dc15a8a4680c300dc1228ece800b0014030800303aa00dc789808f012e156c8ac866100ca090408e409f80620e4c0a48ffa811f000c01b8e0900120aac04782cf267a2fac7a68f53008e05dc7fe4097800607540a991ce80c3000c030800909de392a030c66500c2000c27e800305b2)) (q (ReplayFast.packedGroup 6 0x4ac0484127824e02420cac2550121064612c809081030204048418f894e0242094c129012101fe03f8090830f12a4048412182420242022c045012100e601c8090807700ec048403d807a0242029c053012104be032812e82a3432c0c34147833e0542017c235005d025e8e68096805700ac59040b990a6051a03bc23700ed005e1348016816f02e405b405980b20a620c6d1b5001d037e30a80de82ef47c40074175829e4e1a0b9c767105505c632e81dc810f014c043408980a60222042c0530109054e1388d2c829f08ec007410780be120206cc3830305012e0218458801f012c027800901b20a4424d845702e2013c06c82910012126c0ba8009009e0364148849b041e013c06c829100ce012c122800f02e1036606c804f048e002481c865281b3053c06c804b009e091c15c809300ce04fc2e9936702a6041c2f9849502f205c42df823917a22fcc305847310962f945f4877d0a3e19040cd4171809605da083c04f0126036402f820f020e11f20a9c1530c26083a0a9c04f048e4d9c02580670be605e40bb814102ea28ea09fc05f027d053e06c804f048e19240a7404b8096013c81c80088097013c00482470096054c326810082a7012c02782470c92013c025814f848e024c02f864d027f1204083c32705410376123864904010366004936f009d012e0259175045d012e027852504c607441a5800901aa126404981db064e017c1478247057e04b402580670542087437580d701b2436494a850d006e088c119810700e2037206cc04302660844197818081af16bc2e340c383da18dc380819c816f006405b82c480b3053c0f4404f809e2fac117404f8456035c02780c3001206ec04c8e5a809f084c06b804f00b2036409f81b9006e06ca09fc13f000a00248e68061034207148f081730a4a054a030c0610011036606b804f00b20024033815d03ea4734117820f0a4a05e40bb845701b101660f1818d0329013e06b80670a2a013c0f18009098606340d584b3031e07340a68096809f084c06b804f027e00140b8810f09b2145406180312056028c02c81e282e3084c08787ab0f260e72027c4d9009e00c480387ab0f26477206bc21301ae08ba0a4c48909b2096a08bc249056650fa06bd4cf01ae045c0a482170912013c92e878f0f6a1c0c2928171046606449de82488323069c953819082e3019c0bc80090cc20a7c2cf81411471035ea6780d7029300248e681f481af035c10b8067001208cc26184b300ca42cc11f800b001a056c91b814901c6048e120816c81af019c10b80090586090c05680650986038c25980d70599045e00480670366473429281e102e205e40d485bf08ae28ea04cc0bd013101768cd81c7039605540918117048201740b641e5830a0fca0d2c19f05aa069454281e513d90b5650e89db03cb0ab41c28182839f073c1f541d58b5e262a000c001088d01860008060802b000400a403583aa00d2068c1d501a1000e00081e5000507ce00081f3000507b60f6800283f307e400141db8002076c001418583aa06120c6c003000206320f4c1e9000504be0018001025d077600081dd000507260e4800285a3000418d800282030404001400b8002002a058c0b10005080e00180010405038e00080e2838707540e141cd83aa073206dc1d501b500860ea8020829f07540a742cf889a000a02ac1d500a90b362a7800285970b54001420183aa0802164c0011001087e0ea8001043d088e00082228533075414c404b8002012c00142c7a47e000a0efc1df00050b1617f800284e70004139411383aa044a092c12500050b0e27e800281db00040764175800205d202bc00100ad0b0600083c4857f000427a42bb80021a8215bc0010f710ad600084d48567000429b401f83aa007a158c0010b590abe00085e08463075411842ad8be2000a112c1d5044908860ea822085574cbc00142a985a2000a152cf1100050a860ea9124853f00047fc4297a9ca000a14ad4eb0005034e00080d281f703ec0014291a82e000a147d45700050a3600091c085174b540014281852a000a13ed293000509e6839800284ef0b6c00140d5800203540014009800600040044271a0fa000a137d489000509a6a14800284cf4f2c001426580025202131c001228e000a12ed22500050946a3880028497518c001421b83aa086a124d423000501360268002848f4c4c001424580023012102c1d5040907ee0ea81fa84870b740014241a3ca000a056c0ad000508fe8b8800283d707540f54233800219ba02ec05d0005016e02d8002845f0004719422b80023bb210bc0011fd5084e0008fda841f00047f9420780023eea0fac0011fc9078e0008fee83c300047ad41c580023fb20ddc0011fd106e60008fe2836700047ab41a780023c820d0c0011fe106760ea81e2833700047f3419980020b820cac0011e4506460008f24831f00046fb418b85b2000a0c4c00108a5060e00084548303000415a417f80020ada0bec001056505ee000826880a7014c0014179800209920bbc0011f2905ce0008f9282e300047a5402983aa00a2057c0af000502ae055800282db42ec00141698322000a0afc1790005056e0bf800282af062400141558306000a0a9c0011c5d017e02f8002808315f402040c98006032422641518002114c125819a829708bc00141498002) (ReplayFast.packedGroup 6 0x35c02e80311c8a05d4731405da6de396c72a809302ce017c1558271005a18ec06b8065001608cc05382a901aa01740188e05014637c426c810f016a058495d902a805b39a40508e691cb6035c261806701ba33d41258243030a00043308065052a00b40c08e051c4a398c73580a3029e0e4c2128b9d0706303a06ec26f025e080a06bc0d72072391206bc65d1cd2397c333811508ce39ac8e682cf27363952063ca6b018e27a206ac2ad08920972065c11d02f102fe0108181006e09440b6828f05a20afc0e880a700ce00f404281330416048493540a782da0b4411680ab025a076c972813e802700f400940958c9e0252010c0110011004e0958068802300440718beb1dca008401b90b31f9600e40098fc71f92037406b8fc10cce05247e940138026038a010c0e30042004e05380130115029e0088fc8804300440718beb27563e3c10390b3007208d401080be8023004407140838b8a330a03ec12700d30654042405581820672008c011002f00e4859401197d64eac000800f0022004c04c8fab20b608d400b86610cba418c08a809108ae03cc82f806917ea12543e6884d00fa183200bc001002e418480f807704c2058a009c00f275647340488fd5216600340558013022e0b44119800b088212e2009c4c326de42cc00680df02da004c9d5939d239a01940ef8649040216dc26e86d31a9634540bd8d508023003c5f593ab002208d47ea8edd1f4e3eac0b886671f363ecc0a48fad0cba070a008c02117d60044041904901323c0c275810f15be04d407d813906fe0e14859804d06960d24006818505a205b41f986610c92029c02a408380422fac9d5800f000242cc00680ab02da0ae405f80dd02b6035c32e81910272072c21082f50fd21fac3ee88f524223b747d3826b1f3500460108beb09ae020c04e90b30022003406580d50cba02fc06bc4c301ba019a06ac16d23da04b40c88139047a0b12065d43b07ce4bb205fc135004a2772010d3ab023a0244859800d0cba0b42000c3810001005e24c80d48003396c72780171caa47340008e4f002e39540458031045e38940108e631cd205dc0ba87951c8a216c6e48100800302fc72780171caa022c00082b50212042c8088df0817f393c00b8e5500020e6c8e680210015005e7278001056a0a4c28a8017073600dc26180dd059e33d472f8e4509ee02fc033865d0cce39a414c82fc817f0194125805301120a3c0058185009709d414a4017845e145472782b50526005c72f859d017e39ac02580890092083423a82cf1c8a13dc651404b8a2a005c72f859d19ea067c00082b5006204441a28e4500be032c702804b026a27b2065c515002e397c7278031068a39140888493017e39ac00082b502d652141ed8df10f8e010c19788f5084e063413c849b1cc502fe00b8e5f00020ad4149871d277a3814a428df1065e0fe41fb84330309008600b8e5f1c9e33d4679822f000219740a18e631c0a00b41cd808b00421984735408b831e130a016c243015a0b32010c001056a05ac21482151be2404408481770f920f6a00bce4f19ea33cc1178001056a0a4c01b820101ae0e6c0108e63029e125400b80bf0cc218bc7028e6b053a10a46f8810b02ba02d40bb802d0f26135c26c886f251639540da871f0279005e7278293056a035c0108e63092a053c1178037073600c471280011cd205d415e8e45002e39540c687950fda0bec21484411cd5008601b839b0526393c15a80d70ab633cc00080cb0116395400b91c50cce39146f8816f0041022e045820119ea1454070849b037e0a42070c4410385035e10080530342022401e828f0c92087406b813281bb40e4050800a81a30d3407f80f9044a02140f7821e818b067432482328143091c049864d0c92040409f4097812e15840ce84c3030e0754a1f40978ac206740d080970986061c32482330ee250fa04bc023012e39540d08561033a02a426181870c920282054c27f030102862b0819d00a602ac0ab828f0342028401e8133050a00a4062822881430334a6a9468812f15840ce80530156055c0af828f034214442868049006619fc34686910112199c0b8865d05221d2c066817f067a06243918c2f050e03d2011c0bd0045014602980ab0342487c0fb8e7a8047002472d855b22b20144011834d06aa0d641ae8507024a094c10d810504c9014672d8051232a156c339859080a3396c2ad8591012e395429791950ed208c2011c051004501860c994c32515014672d855b00c245640288667015233cc0914051840218cc2ad915900a2474c02f82cb0466126c070806525b9018672d855b04020d1c011880503ad008e04b8e5b004615ec72a800103024d8403040979cb6008c01ac037026a08042ad828b02760d2c04b805f01ba091c01a828505a1025e26180d1012e019a011c55b00a604340d0828b09860a3c10091590066192406d80a1007606a40938035004607ea050c201014201c420941a983420804324806500a60a3c01d808501660afa0d3c385027506461a583490331022601e8191030e02220d0c05302d904ce15f81328337014c01d80ab02da0224127808682f716fc0a2404980660122033c067096504e603381388277019c09d413580ce04d20bcc06702f502460338178810f021c048408981120242042c0850121023604680908257))) (q (q (ReplayFast.packedGroup 6 0x9e029828f034200a401e80fb0116130c024802700fe00cc16881f3044e0f5c067403d8342014c14780ab0052008404584c3009200cc167809500aa05f401e80d1010a009c15f4055800229444ef8a4f14b214842be904e80670004010820101b6192494a8191057e038431c80c900c206042d7811a8053014c00b810d00ca0aa426180ab030e00cc01480630ab6456413e805529a9018e019810d0986061c02980ab002e018c162807729a9018e086808b002e014c13384c3030e08cc9de81a106ea0a1ca3980968053014c086828f0156018c014949a80c7130c0298267030e08cc05582a9011601942ad915900d209f2019c10d00a6099c2618187046602ac154808b00ca00cc2ad915904fa018c034c12700e1018e08684c3030e00cc1008635013e01cc031403380c60434261818700d215841ba8805005201cc86681d50ae100a608681a106ea0a1ca3982850ac22014261803301160b3c0298267030e08cc05582a900ca4bdc03f802900dd01ce4f78aa9035e282a034c10d00a602ac05284c3030e0b14147949b01fe01cc045801700d2530c0d18e5480d3043402984c3030e02ac1628017051e526c01980ff00e6022c16780691ca901de01e81d3044901ce029845703d600f4042406fa8760dd40db8719234101a60348c9f192e146c584406980d22bfc2908c9280d314ac28b8b0480c7005c70840298052088426681030149016e0b682c504fe080202ac03d00d1012e01d8084808f0e1c01c4045a3720c9c2b840138126001433084c309060104009810901f6009c04585490a9a00c49aa85730ac20b14023806f0f2621bc00780051c22397c126803782ce0f6c73540278142019c12881a10c9208041ba82c48027198402080a1098602b400280130a2a019c12881a1007a01a4042828f0156099c0088649018a0c0c476935506ea157c2978197016215bc068822506d60fd40f880728027198402080a10986024c0028065006e019c02580130a8239ac9aa83fd05760ab40c48039069e050c022401380960284261803700ce009c2aa91ed069a004a025c093006e02842618067000a198402082090a8e009c1a6834926aa15cc2b08045832e101201bc4c3031e00da020c1150c8e080201cc2ad030500de0498e54804f19840568093000a022c0658027051e05b4133801103060b042aa90eb1cd6073c0a78e62804f022c0658027014219840568065001a006c02d827706c602bc0b480130aaa21849bf86e68027144c267857280230194147944d0155002e15680d8800b00440298017000a048401d81cb010a0474032828f070633d412e40058022005c0058039002206840c58001000e092c0cf8005002e011401b84c300660b3c029828f012a061c009939d02fa34dc0208c308027011403280131a820a5201cc011002e002c0328039002633d414a40398022014c003824b0156056c00b800b0cc206842618187018a030401c8029051e062c0c28001008a00dc01982cf00ca05f40e4804b00a900e600881a1000e005c005818b0002092c0cf80050cc2130c029803301be011401b82cf051e02540c3803d01024e740be803901d20104073859b1a6d0106616857d187d00e60038011002e0684005818b007a05f4261939d0102198402981870002092c0cf8005051e00dc04a804500ca414c7338cf11f5e166c14a815106f61af2005c0070986092c00881870016010401c8e628083014c055815b051e019400080cd0552018a01cc039000e130c00881870016014c055815b0066037c0228037059e0a3c0d0824b00ca0104154805500c7004c01e81d304ba03c40144055a73a05fca6a8c31185a433c28b8521187a309c8cc8aea8083064415f8181017e4e7407494d5187630b4a618517184d00e600384c30022061c119874d0016014c01980df008a00dc167828f03420254125819f20a600e40108001030a0afc0c080bf273a34dc0748c3f1822010461640398022011401c8e54809b032c1c1838b07f900460cf8011005900ae0618661022500460cf800f000e130c01b823f17d642cc04e80930022056c00682a705520b0c061816d01460adc13f819d0aba00ac0268233093618a43128077094a144c031809b046a0c8c02a407780ee0cd204dcfa71f5a3ec47cd939b1f6501de1bf825e80c73bec7828ef51e164e6c7864055976e2ed45dd8bb1177e1d5428f8040809b028c007824b006e199c05c80551faa3d1c78493a91f5d00ae003809d002242cc006816d04fe067415482c3056e0a9c05180370186130c049939d052608fc0aa8beb001e01942f9814f00aa08cc05c804d04ba035491b81cb005601741c6856f17ba413c69b8144809b054c68a80771aa9001e0038045009a17cc28a80630122024c0534063800e0114026814f092a14545198499014e017e2f980310126004405a82c30b7e455c0ba8f9a80ab032c1c491ea809b001c022803700ca417c82d8d45094a197433390610532418c3968a970912407c02f810100c60a3c30b92eb148601ac4fb4007a092396c5f5804d01260044a3c814d014600e4018800f09263c0c79e8fab021e08d414d83232056001c2564039809a2fac02981a1007202ac04d815b04f609fc02a8028816b115c04881411475029e0cf8e55005a0112049d1750021017619382a4805b003c0478e11005a) (ReplayFast.packedGroup 6 0x454011c03700610046014801b00121d340128011006a00dc011802d1509008e0118030806f000439340358002490c7be859b1ee500b63a6827300590046004874d017a00d4028801102fe022411940118022060201ac0010e9a003c0a3808e804b00a400d8035006e00940478e55001e10a4072403b80020fbc1f3828b00ca1b3c37b81e90e4202b43a080110d721adc1b1817d01d60e2414440258e9a004c3a68009004a06841458065007e0dac0c5803b008205f403e8276804b00ec03286cd004a061c0cd4041800219e43418720807f00243a68233030e130a01bc035006e00043a683fd00621abc89c925921360f9c1a680eb007e0b1426584e8806f1d3408a40238046068201ac0350e9a045400080bd05a600da01ed3d907f602ba01bc00109d6280c50380d30852526201ac03100021d3401a80d3293210a41fe8a03150a44e40d789e4806b00042758aa115061d6454d403180622a345458751150900c60188ac30ebe2ac2018c7530eb22aba015ca1314061d4c508402980361d3415681890072002c15883ed070e0e1400a8029006200ac000804b001e0cc403c823524863d3a018c02b016e4d22017c2a7004100ae00084eb0bee01e49219499018e3b2a014c0010e9a002400d801500720e1c0c483ed017a17dc014809905a500a65f580278002396a012c8ed071a0e2c04240238e9a193c14c401f800206b200ec1290076021a00dc01b14b20074524875914a1007600d8a59000a1d3401c838714aa1d54528401b8e9a005608a801380b21d0400f864f0b1a02ba008c26700360b1a000c0010011000e1a7835b03050006001800100221d34006d1cd04650006004800105860082000c005000218cc10c820103f10006013800d00021974008874d0082004c026817d1faa28b2008c0270022003c001851500120014032801d00422fac049814d04da0b0c9b784c3239a052c7ea8457012211e400a823324c62fa405c85a7177220ec436927317e61b34370854b0ee24daa00ec009004e00b4008c00900064dbc004802700220074735805f20e100760138009003a008c722805f2049008e0138131009e008c73180210a4a05347d780a3053600ba011c009004e00c40ba805f1cd100763308008802300248e68002801b003c0134003801200140138011026a03ec5f5813b06960d241c4801d004600d4006800104ae27f45168003029e19744a7400d800a009c00881350012008c01a80b701f604ec1bf834f00ca00941ba947303820a1c077800d02d900960028027002204d40048023006a02dc00e80fb02760d3c03282c5001a006c9c1816503820672011c01d0022009c00280fb02760e241bf8349069604d40d3806507e20fe401280b31a7602dc162949b001a02bc9c1828700450096013800f000206145248a2d06ea0bbc5228649051900760088027000a03ec09d837f06920d3c0d3813517d60074012817d0176010c014802b23da02dc077402b80ca139c8c8819d06ea15bc0f24029804e001407d813b07120d241a5834f026a066413182d1050202bc070949b06ea16bc1a94025803a0044013800501f604ec1bf8349034e04d403280b31a76016ca4d80b7001a02bc9c1827f29c2008e2b7819c803b00440138005001203ec09d838d06fe0d241a5813517d6069c0c0817f006a007414b8043293602dc01580af270609fc15b819d0ade01ea008c011004e00140128011004e00145f58036803b15841ba82830152056400c816c802300440048005004e008c01e8205003a278c1f785eb0d762774391814f0cce3e1a00ec03d13b20044002801d0796047c4f2401d807a008c00880a3005200741f689e50092279c022862513e501263498008808b00144f687611f1900a600e800527ca27cc02283ed13ca00a47c4876113d900a60048027029e277404881fd13de18044f38029056501167af900b0dae3d8201ec02313b200440048005004e27d48ca803d13c60f5402286670cc2130c4f685750af20944033855f0ac20174055810725fe02944f58c9913ee15f407b8f74808b0014013811513ee01144f28033031101163538366807b46544fa802313b200440028045007a0ecc1e8818913c901160049195000a199c33084c30aea0944216855f051e02ac97f82af0ef100f608a925913ee27cc3a786f10d36402c38783e91106279487b83730855008e01189ec80670ecc007800b00720e1c1f483ed13ba27cc4f189f5029e08d495a4023800a008c4ec8011036201b40d2811f00724654a1f80a4804700440048005004e1d343338661098627b40368251023e0ab43b7816d015615d48ca8045055e27dc25d855f0ac207cc4f5819703fe0294136857d00ae488406580ed026d00460138009013a004401e802d1caa008c019403d804e001404e80368023009c002809d006e00444ef40379caa0444708401180020274013800f006e0bc417689e513c2009c0078235029e0aa41d980051caa38440088309070e0dec4f989e301fa4b12008c0090cce10f43bb84c304a2004407b403780020274013800f000a0e6c72a849300ea1e4c437803d1c0a02f49de93b7006e397a01ec9d900ca05746f880b30067076472f4029814219740334027804e00160028008804f04340138053051e06840328029030e473432e82d1057e0d7c046819b019d)) (q (ReplayFast.packedGroup 4 0x9c04980f30169000e0018293013a009a001c0010012001c00080090022003c2528003000a006c3a6800d0312002c4e18047005e1d3400a80010662053c72c400d80260024008800f094a000c00d874d0032007400683fd0a961544075401d8e9a005401840198e9a0084161823280270024008800f094a006c3a688610032004c3a6801506d500661f48188802700043ed400f89860022006c03d007600da002c18f0039000e011874d022a00040128013003600340178005002200243a6836b0232000c01c800b07be0fa42fb83850662007c0a7800f1cb20a8c32e8018803f063c046400f8026009400480050e9a0dac005833100720e1400680110036003c7ea84a5079a01ac01989f680330004169806505920b440d08019029e007c72c856b0ad2020c0be40258e9a0014023801300621d3408a80238002004c00d800d005e00143a680bd05a60f4c5048039070e06f2009c00100360034017800507da004c05e82d3140628243ac8761142605cc5074013800208143a6801b001a0fb401e81e707f900363a68037000200243a6800d0026026408a401380021d3400281890d020f4a006c0010e9a00140c4800d0d0200aa006c74d0022002401082c3001900460008009000e006c0148011004a1d34009802f0e9a008a012c02f0e9a) (ReplayFast.packedGroup 0 0x1380170012001433380010006418a002c0090002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28922 : (runProg 6 (evenMask 217) (s28922,get4 s28922 0) p28922).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1081 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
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
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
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
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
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
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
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
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [58] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h8 h34 h38 h72 h78 h98 h103 h112 h118 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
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
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s28922 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3596,(R (R Z7715 u54 54) u118 118),(R u1 Z3 1)⟩,⟨Z924,(R (R (R Z4756 u8 8) u72 72) u78 78),Z924,Z924⟩,⟨(R u27 Z1559 27),Z5420,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2661,(R Z6927 u6 6),Z2661,Z2661⟩⟩,⟨⟨Z183,Z3876,Z183,Z183⟩,⟨Z1073,(R (R Z4849 u8 8) u72 72),Z1073,Z1073⟩,⟨(R Z1817 u103 103),(R Z5768 u112 112),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u121 Z2934 121),(R (R Z7065 u54 54) u118 118),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u91 Z554 91),(R Z4158 u78 78),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u120 Z1231 120),Z5026,(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨Z2203,(R (R Z6160 u54 54) u118 118),Z2203,Z2203⟩,⟨(R u121 Z3143 121),(R Z7279 u46 46),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z757,(R Z4526 u112 112),Z757,Z757⟩,⟨(R u91 Z1424 91),(R Z5181 u78 78),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2392,Z6757,Z2392,Z2392⟩,⟨Z3325,(R Z7477 u46 46),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3704,(R Z7785 u46 46),(R u65 Z29 65)⟩,⟨(R u91 Z967 91),(R (R Z4775 u8 8) u72 72),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1606,Z5467,Z1606,Z1606⟩,⟨Z2687,(R Z6966 u6 6),Z2687,Z2687⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),(R (R Z3992 u8 8) u72 72),(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨Z1124,(R (R Z4875 u8 8) u72 72),Z1124,Z1124⟩,⟨Z1853,(R Z5818 u112 112),Z1853,Z1853⟩,⟨(R u57 Z2950 57),(R Z7139 u46 46),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z602,Z4252,Z602,Z602⟩,⟨Z1321,(R Z5077 u78 78),Z1321,Z1321⟩,⟨Z2230,(R (R Z6482 u54 54) u118 118),Z2230,Z2230⟩,⟨(R Z3205 u118 118),Z7339,(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨Z778,Z4600,Z778,Z778⟩,⟨Z1481,(R Z5320 u112 112),Z1481,Z1481⟩,⟨Z2454,Z6799,Z2454,Z2454⟩,⟨Z3388,(R (R (R Z7543 u40 40) u54 54) u118 118),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3776,(R (R (R Z7815 u40 40) u54 54) u118 118),(R u65 Z67 65)⟩,⟨Z1013,(R (R Z4797 u8 8) u72 72),Z1013,Z1013⟩,⟨Z1647,Z5500,Z1647,Z1647⟩,⟨(R (R (R Z2829 u39 39) u53 53) u56 56),(R Z7004 u6 6),(R (R (R Z2829 u39 39) u53 53) u56 56),(R (R (R Z2829 u39 39) u53 53) u56 56)⟩⟩,⟨⟨Z455,(R (R Z4032 u8 8) u72 72),Z455,Z455⟩,⟨Z1164,(R (R Z4902 u8 8) u72 72),Z1164,Z1164⟩,⟨(R (R (R u101 Z1904 101) u102 102) u103 103),Z5993,(R (R (R u101 Z1904 101) u102 102) u103 103),(R (R (R u101 Z1904 101) u102 102) u103 103)⟩,⟨(R u121 Z2982 121),(R (R Z7171 u54 54) u118 118),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z621,Z4334,Z621,Z621⟩,⟨(R u27 Z1371 27),(R Z5112 u78 78),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2251,(R (R Z6644 u54 54) u118 118),Z2251,Z2251⟩,⟨Z3257,Z7388,Z3257,Z3257⟩⟩,⟨⟨(R (R Z824 u72 72) u78 78),(R Z4668 u112 112),(R (R Z824 u72 72) u78 78),(R (R Z824 u72 72) u78 78)⟩,⟨Z1507,Z5352,Z1507,Z1507⟩,⟨(R Z2563 u54 54),(R Z6850 u46 46),(R Z2563 u54 54),(R Z2563 u54 54)⟩,⟨Z3458,(R (R Z7602 u54 54) u118 118),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3833,(R (R (R Z7840 u46 46) u54 54) u118 118),(R u65 Z129 65)⟩,⟨Z1036,(R (R (R Z4819 u8 8) u72 72) u112 112),Z1036,Z1036⟩,⟨(R u38 (R u34 Z1724 34) 38),(R Z5636 u112 112),(R u38 (R u34 Z1724 34) 38),(R u38 (R u34 Z1724 34) 38)⟩,⟨(R u120 Z2893 120),(R Z7030 u6 6),(R u120 Z2893 120),(R u120 Z2893 120)⟩⟩,⟨⟨Z500,Z4112,Z500,Z500⟩,⟨Z1196,Z4944,Z1196,Z1196⟩,⟨Z2150,(R Z6056 u6 6),Z2150,Z2150⟩,⟨Z3090,(R Z7219 u40 40),Z3090,Z3090⟩⟩,⟨⟨Z677,Z4404,Z677,Z677⟩,⟨(R u91 Z1392 91),(R Z5154 u78 78),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u101 Z2311 101),(R Z6724 u6 6),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3283,Z7440,Z3283,Z3283⟩⟩,⟨⟨Z896,(R (R Z4737 u8 8) u72 72),Z896,Z896⟩,⟨Z1530,Z5387,Z1530,Z1530⟩,⟨Z2627,(R Z6892 u6 6),Z2627,Z2627⟩,⟨Z3522,(R Z7667 u46 46),Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3619,(R (R Z7730 u54 54) u118 118),(R u1 Z15 1)⟩,⟨Z929,(R (R (R (R Z4761 u8 8) u72 72) u78 78) u112 112),Z929,Z929⟩,⟨(R u27 Z1571 27),(R Z5436 u112 112),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2668 u56 56),(R (R Z6938 u6 6) u40 40),(R Z2668 u56 56),(R Z2668 u56 56)⟩⟩,⟨⟨(R Z190 u72 72),Z3882,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1089,(R (R Z4856 u8 8) u72 72),Z1089,Z1089⟩,⟨(R u34 Z1822 34),Z5776,(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R u121 Z2938 121),(R (R Z7079 u54 54) u118 118),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z565,(R Z4168 u78 78),Z565,Z565⟩,⟨Z1238,(R Z5036 u112 112),Z1238,Z1238⟩,⟨Z2214,Z6276,Z2214,Z2214⟩,⟨Z3155,(R (R Z7287 u54 54) u118 118),Z3155,Z3155⟩⟩,⟨⟨Z761,Z4548,Z761,Z761⟩,⟨(R u91 Z1428 91),(R Z5192 u78 78),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R (R Z2406 u39 39) u45 45),Z6762,(R (R Z2406 u39 39) u45 45),(R (R Z2406 u39 39) u45 45)⟩,⟨Z3339,Z7485,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3718,(R (R Z7794 u54 54) u118 118),(R u65 Z34 65)⟩,⟨(R u91 Z977 91),(R (R Z4782 u8 8) u72 72),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1626,Z5476,Z1626,Z1626⟩,⟨(R u120 Z2692 120),(R Z6973 u6 6),(R u120 Z2692 120),(R u120 Z2692 120)⟩⟩,⟨⟨(R (R Z326 u5 5) u39 39),(R (R Z4002 u8 8) u72 72),(R (R Z326 u5 5) u39 39),(R (R Z326 u5 5) u39 39)⟩,⟨Z1132,(R (R (R Z4883 u8 8) u72 72) u112 112),Z1132,Z1132⟩,⟨Z1863,(R Z5840 u112 112),Z1863,Z1863⟩,⟨(R u57 Z2954 57),(R Z7148 u40 40),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z606,Z4278,Z606,Z606⟩,⟨Z1330,(R Z5082 u78 78),Z1330,Z1330⟩,⟨Z2235,Z6588,Z2235,Z2235⟩,⟨(R Z3210 u118 118),(R Z7347 u46 46),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨Z784,Z4620,Z784,Z784⟩,⟨Z1494,Z5329,Z1494,Z1494⟩,⟨Z2488,(R Z6810 u40 40),Z2488,Z2488⟩,⟨Z3415,Z7550,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3792,(R (R (R Z7820 u46 46) u54 54) u118 118),(R u1 Z89 1)⟩,⟨Z1019,(R (R Z4802 u8 8) u72 72),Z1019,Z1019⟩,⟨Z1651,Z5508,Z1651,Z1651⟩,⟨(R u120 Z2836 120),(R (R (R Z7010 u6 6) u40 40) u46 46),(R u120 Z2836 120),(R u120 Z2836 120)⟩⟩,⟨⟨Z472,(R (R Z4048 u8 8) u72 72),Z472,Z472⟩,⟨Z1178,(R Z4906 u78 78),Z1178,Z1178⟩,⟨(R u121 Z2093 121),Z6014,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7194 u40 40),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R (R Z642 u5 5) u45 45),Z4352,(R (R Z642 u5 5) u45 45),(R (R Z642 u5 5) u45 45)⟩,⟨(R u91 Z1379 91),(R Z5125 u78 78),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2258,(R (R Z6678 u54 54) u118 118),Z2258,Z2258⟩,⟨Z3262,(R (R Z7395 u54 54) u118 118),Z3262,Z3262⟩⟩,⟨⟨(R (R Z828 u72 72) u112 112),Z4684,(R (R Z828 u72 72) u112 112),(R (R Z828 u72 72) u112 112)⟩,⟨Z1511,(R Z5366 u112 112),Z1511,Z1511⟩,⟨(R Z2589 u118 118),(R Z6859 u40 40),(R Z2589 u118 118),(R Z2589 u118 118)⟩,⟨Z3472,(R (R (R Z7620 u46 46) u54 54) u118 118),Z3472,Z3472⟩⟩⟩,⟨⟨⟨Z149,Z3858,(R (R Z7846 u54 54) u118 118),Z149⟩,⟨Z1040,(R (R Z4827 u8 8) u72 72),Z1040,Z1040⟩,⟨Z1773,Z5675,Z1773,Z1773⟩,⟨(R u120 Z2903 120),(R (R (R Z7034 u6 6) u54 54) u118 118),(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨(R Z507 u78 78),(R Z4126 u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1200,Z4951,Z1200,Z1200⟩,⟨(R Z2164 u98 98),(R (R Z6078 u6 6) u46 46),(R Z2164 u98 98),(R Z2164 u98 98)⟩,⟨Z3101,(R Z7232 u46 46),Z3101,Z3101⟩⟩,⟨⟨Z726,Z4440,Z726,Z726⟩,⟨(R u27 Z1396 27),(R Z5160 u78 78),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u101 Z2320 101),(R Z6730 u6 6),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u120 Z3292 120),Z7457,(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨Z906,(R (R Z4742 u8 8) u72 72),Z906,Z906⟩,⟨Z1537,(R Z5397 u112 112),Z1537,Z1537⟩,⟨Z2641,(R Z6908 u6 6),Z2641,Z2641⟩,⟨Z3546,(R Z7673 u46 46),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3637,(R Z7772 u40 40),(R u65 Z21 65)⟩,⟨Z933,(R (R (R Z4766 u8 8) u72 72) u78 78),Z933,Z933⟩,⟨(R u91 Z1585 91),Z5448,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2677,(R (R (R Z6943 u6 6) u54 54) u118 118),Z2677,Z2677⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3891,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1094,(R (R Z4863 u8 8) u72 72),Z1094,Z1094⟩,⟨(R u34 Z1832 34),(R Z5789 u112 112),(R u34 Z1832 34),(R u34 Z1832 34)⟩,⟨(R u121 Z2942 121),(R (R Z7104 u54 54) u118 118),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z583,(R Z4180 u78 78),Z583,Z583⟩,⟨(R Z1248 u72 72),(R Z5061 u78 78),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2221,(R (R Z6340 u54 54) u118 118),Z2221,Z2221⟩,⟨(R (R Z3183 u46 46) u54 54),Z7300,(R (R Z3183 u46 46) u54 54),(R (R Z3183 u46 46) u54 54)⟩⟩,⟨⟨Z770,(R Z4564 u112 112),Z770,Z770⟩,⟨Z1447,Z5214,Z1447,Z1447⟩,⟨(R (R Z2429 u103 103) u112 112),Z6777,(R (R Z2429 u103 103) u112 112),(R (R Z2429 u103 103) u112 112)⟩,⟨Z3353,(R Z7506 u46 46),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3729,(R (R (R Z7800 u40 40) u54 54) u118 118),(R u34 (R u1 Z39 1) 34)⟩,⟨Z985,(R (R Z4788 u8 8) u72 72),Z985,Z985⟩,⟨Z1635,(R Z5488 u112 112),Z1635,Z1635⟩,⟨(R u101 Z2740 101),(R Z6978 u6 6),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4012 u8 8) u72 72),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R Z1143 u118 118),(R (R (R Z4888 u8 8) u72 72) u112 112),(R Z1143 u118 118),(R Z1143 u118 118)⟩,⟨(R Z1867 u98 98),(R Z5851 u112 112),(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R u121 Z2974 121),Z7154,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z611,Z4292,Z611,Z611⟩,⟨Z1351,(R Z5092 u78 78),Z1351,Z1351⟩,⟨Z2240,(R Z6610 u40 40),Z2240,Z2240⟩,⟨Z3232,(R Z7373 u40 40),Z3232,Z3232⟩⟩,⟨⟨Z793,Z4638,Z793,Z793⟩,⟨Z1499,Z5340,Z1499,Z1499⟩,⟨(R u121 Z2523 121),Z6820,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3437,(R (R Z7564 u54 54) u118 118),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3818,Z7825,(R u1 Z101 1)⟩,⟨Z1027,(R (R (R Z4806 u8 8) u72 72) u112 112),Z1027,Z1027⟩,⟨Z1655,Z5545,Z1655,Z1655⟩,⟨Z2843,(R (R Z7016 u6 6) u46 46),Z2843,Z2843⟩⟩,⟨⟨Z481,Z4064,Z481,Z481⟩,⟨Z1186,(R Z4913 u78 78),Z1186,Z1186⟩,⟨(R u121 Z2106 121),(R Z6030 u6 6),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7200,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z660,Z4368,Z660,Z660⟩,⟨(R u91 Z1383 91),(R (R Z5131 u78 78) u112 112),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2269,(R (R Z6692 u54 54) u118 118),Z2269,Z2269⟩,⟨Z3267,(R (R Z7408 u54 54) u118 118),Z3267,Z3267⟩⟩,⟨⟨(R u65 Z859 65),Z4724,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1516,Z5376,Z1516,Z1516⟩,⟨(R (R Z2593 u98 98) u118 118),(R Z6870 u46 46),(R (R Z2593 u98 98) u118 118),(R (R Z2593 u98 98) u118 118)⟩,⟨Z3493,(R (R Z7630 u54 54) u118 118),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3862,(R (R Z7850 u54 54) u118 118),(R Z164 u8 8)⟩,⟨Z1044,(R (R Z4839 u8 8) u72 72),Z1044,Z1044⟩,⟨(R (R Z1791 u33 33) u39 39),Z5700,(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,⟨(R u120 (R Z2908 u118 118) 120),(R Z7047 u46 46),(R u120 (R Z2908 u118 118) 120),(R u120 (R Z2908 u118 118) 120)⟩⟩,⟨⟨(R Z511 u78 78),(R Z4136 u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1212,(R Z5005 u112 112),Z1212,Z1212⟩,⟨(R Z2169 u98 98),(R Z6088 u6 6),(R Z2169 u98 98),(R Z2169 u98 98)⟩,⟨(R u57 Z3106 57),(R (R Z7245 u54 54) u118 118),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z737,Z4464,Z737,Z737⟩,⟨(R u27 Z1400 27),(R Z5169 u78 78),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R (R Z2376 u102 102) u112 112),(R Z6742 u46 46),(R (R Z2376 u102 102) u112 112),(R (R Z2376 u102 102) u112 112)⟩,⟨(R u120 Z3301 120),(R (R (R Z7465 u40 40) u54 54) u118 118),(R u120 Z3301 120),(R u120 Z3301 120)⟩⟩,⟨⟨Z911,(R (R Z4746 u8 8) u72 72),Z911,Z911⟩,⟨(R Z1547 u78 78),Z5403,(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨Z2646,(R (R (R Z6914 u6 6) u54 54) u118 118),Z2646,Z2646⟩,⟨Z3566,Z7680,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3645,Z7777,(R u65 Z25 65)⟩,⟨(R u27 Z941 27),(R (R Z4770 u8 8) u72 72),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u91 Z1592 91),(R Z5457 u112 112),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2681,(R (R (R Z6956 u6 6) u54 54) u118 118),Z2681,Z2681⟩⟩,⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),(R (R Z3982 u8 8) u72 72),(R (R (R Z295 u72 72) u78 78) u102 102),(R (R (R Z295 u72 72) u78 78) u102 102)⟩,⟨Z1100,(R (R Z4868 u8 8) u72 72),Z1100,Z1100⟩,⟨Z1849,(R Z5799 u112 112),Z1849,Z1849⟩,⟨Z2946,Z7114,Z2946,Z2946⟩⟩,⟨⟨Z593,Z4198,Z593,Z593⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5072 u78 78),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2226,Z6404,Z2226,Z2226⟩,⟨Z3196,Z7327,Z3196,Z3196⟩⟩,⟨⟨Z774,Z4584,Z774,Z774⟩,⟨Z1469,Z5282,Z1469,Z1469⟩,⟨(R Z2434 u103 103),Z6794,(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3382,(R Z7531 u40 40),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3758,(R (R Z7807 u40 40) u46 46),(R u65 Z62 65)⟩,⟨Z1005,(R (R (R Z4792 u8 8) u72 72) u112 112),Z1005,Z1005⟩,⟨Z1642,(R Z5493 u112 112),Z1642,Z1642⟩,⟨(R Z2748 u118 118),(R (R (R Z6989 u6 6) u54 54) u118 118),(R Z2748 u118 118),(R Z2748 u118 118)⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R Z4022 u8 8) u72 72) u112 112),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1148,(R (R Z4893 u8 8) u72 72),Z1148,Z1148⟩,⟨(R u101 Z1899 101),Z5861,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u121 Z2978 121),Z7163,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z615,Z4320,Z615,Z615⟩,⟨Z1356,(R Z5099 u78 78),Z1356,Z1356⟩,⟨Z2244,(R (R (R Z6618 u40 40) u54 54) u118 118),Z2244,Z2244⟩,⟨Z3245,(R (R Z7380 u54 54) u118 118),Z3245,Z3245⟩⟩,⟨⟨(R Z801 u8 8),(R Z4652 u112 112),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1503,Z5346,Z1503,Z1503⟩,⟨Z2541,(R (R Z6826 u54 54) u118 118),Z2541,Z2541⟩,⟨Z3446,Z7574,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3823,(R (R Z7831 u54 54) u118 118),(R u65 Z118 65)⟩,⟨Z1031,(R (R Z4812 u8 8) u72 72),Z1031,Z1031⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5587,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R Z2858 u103 103),(R (R Z7023 u6 6) u46 46),(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨Z485,Z4092,Z485,Z485⟩,⟨Z1190,Z4931,Z1190,Z1190⟩,⟨(R u34 Z2132 34),(R Z6040 u6 6),(R u34 Z2132 34),(R u34 Z2132 34)⟩,⟨Z3073,(R Z7209 u46 46),Z3073,Z3073⟩⟩,⟨⟨(R Z669 u78 78),Z4392,(R Z669 u78 78),(R Z669 u78 78)⟩,⟨(R u91 Z1388 91),(R (R Z5141 u78 78) u112 112),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2275 u112 112),(R (R Z6708 u54 54) u118 118),(R Z2275 u112 112),(R Z2275 u112 112)⟩,⟨Z3274,Z7429,Z3274,Z3274⟩⟩,⟨⟨(R u65 Z875 65),(R (R (R Z4733 u8 8) u72 72) u78 78),(R u65 Z875 65),(R u65 Z875 65)⟩,⟨Z1525,Z5381,Z1525,Z1525⟩,⟨Z2618,(R (R Z6881 u54 54) u118 118),Z2618,Z2618⟩,⟨Z3515,Z7656,Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z175,Z3868,Z175,Z175⟩,⟨(R (R Z1068 u5 5) u53 53),(R (R Z4844 u8 8) u72 72),(R (R Z1068 u5 5) u53 53),(R (R Z1068 u5 5) u53 53)⟩,⟨Z1811,(R Z5737 u112 112),Z1811,Z1811⟩,⟨(R u121 Z2930 121),Z7054,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u91 Z544 91),(R Z4150 u78 78),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R (R Z1225 u8 8) u56 56),Z5018,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨Z2193,Z6122,Z2193,Z2193⟩,⟨(R u121 Z3136 121),(R (R (R Z7269 u40 40) u54 54) u118 118),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z752,(R Z4488 u112 112),Z752,Z752⟩,⟨(R u27 Z1404 27),(R (R Z5176 u78 78) u112 112),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R (R (R Z2381 u78 78) u102 102) u112 112),Z6752,(R (R (R Z2381 u78 78) u102 102) u112 112),(R (R (R Z2381 u78 78) u102 102) u112 112)⟩,⟨(R Z3313 u112 112),(R (R Z7471 u54 54) u118 118),(R Z3313 u112 112),(R Z3313 u112 112)⟩⟩,⟨⟨Z920,(R (R (R Z4751 u8 8) u72 72) u78 78),Z920,Z920⟩,⟨(R Z1552 u78 78),Z5410,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨Z2651,(R Z6923 u6 6),Z2651,Z2651⟩,⟨Z3572,(R (R Z7686 u54 54) u118 118),Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3603,(R (R (R Z7720 u46 46) u54 54) u118 118),(R u1 Z5 1)⟩,⟨Z925,(R (R (R Z4757 u8 8) u72 72) u78 78),Z925,Z925⟩,⟨(R u27 Z1560 27),Z5421,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2662,(R Z6928 u6 6),Z2662,Z2662⟩⟩,⟨⟨Z187,Z3879,Z187,Z187⟩,⟨Z1077,(R (R Z4850 u8 8) u72 72),Z1077,Z1077⟩,⟨Z1818,(R Z5771 u112 112),Z1818,Z1818⟩,⟨(R u121 Z2935 121),Z7067,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u91 Z555 91),(R Z4160 u78 78),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1232,(R Z5029 u112 112),Z1232,Z1232⟩,⟨Z2205,(R Z6202 u40 40),Z2205,Z2205⟩,⟨(R u121 Z3144 121),(R (R (R Z7280 u46 46) u54 54) u118 118),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z758,(R Z4528 u112 112),Z758,Z758⟩,⟨(R u91 Z1425 91),(R Z5184 u78 78),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2401,(R Z6758 u46 46),Z2401,Z2401⟩,⟨Z3326,(R Z7478 u46 46),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3708,(R (R Z7788 u54 54) u118 118),(R u65 Z31 65)⟩,⟨(R u91 Z970 91),(R (R Z4776 u8 8) u72 72),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1620,Z5468,Z1620,Z1620⟩,⟨Z2688,(R Z6967 u6 6),Z2688,Z2688⟩⟩,⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),(R (R Z3994 u8 8) u72 72),(R (R (R Z322 u5 5) u8 8) u39 39),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨Z1126,(R (R (R Z4876 u8 8) u72 72) u112 112),Z1126,Z1126⟩,⟨Z1854,(R Z5820 u112 112),Z1854,Z1854⟩,⟨(R u57 Z2951 57),Z7141,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z603,Z4256,Z603,Z603⟩,⟨Z1324,(R Z5078 u78 78),Z1324,Z1324⟩,⟨Z2231,(R (R Z6484 u54 54) u118 118),Z2231,Z2231⟩,⟨(R Z3206 u118 118),(R (R Z7340 u54 54) u118 118),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨Z780,Z4604,Z780,Z780⟩,⟨Z1483,Z5321,Z1483,Z1483⟩,⟨(R Z2458 u46 46),(R Z6800 u46 46),(R Z2458 u46 46),(R Z2458 u46 46)⟩,⟨Z3390,(R Z7546 u46 46),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3784,(R (R (R Z7816 u40 40) u54 54) u118 118),(R u65 Z69 65)⟩,⟨Z1014,(R (R Z4798 u8 8) u72 72),Z1014,Z1014⟩,⟨Z1648,Z5502,Z1648,Z1648⟩,⟨(R (R (R Z2830 u39 39) u53 53) u56 56),(R Z7005 u6 6),(R (R (R Z2830 u39 39) u53 53) u56 56),(R (R (R Z2830 u39 39) u53 53) u56 56)⟩⟩,⟨⟨Z459,(R (R Z4038 u8 8) u72 72),Z459,Z459⟩,⟨Z1175,(R (R Z4903 u8 8) u72 72),Z1175,Z1175⟩,⟨(R (R (R (R Z2059 u72 72) u102 102) u103 103) u112 112),(R Z5998 u40 40),(R (R (R (R Z2059 u72 72) u102 102) u103 103) u112 112),(R (R (R (R Z2059 u72 72) u102 102) u103 103) u112 112)⟩,⟨Z2998,Z7176,Z2998,Z2998⟩⟩,⟨⟨Z624,Z4336,Z624,Z624⟩,⟨(R u27 Z1372 27),(R Z5113 u78 78),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2252,(R Z6656 u46 46),Z2252,Z2252⟩,⟨Z3258,(R (R Z7389 u54 54) u118 118),Z3258,Z3258⟩⟩,⟨⟨(R (R (R Z825 u72 72) u78 78) u112 112),(R Z4670 u112 112),(R (R (R Z825 u72 72) u78 78) u112 112),(R (R (R Z825 u72 72) u78 78) u112 112)⟩,⟨Z1508,Z5353,Z1508,Z1508⟩,⟨Z2571,Z6851,Z2571,Z2571⟩,⟨Z3469,(R Z7605 u40 40),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3835,(R (R (R Z7841 u46 46) u54 54) u118 118),(R u65 Z130 65)⟩,⟨Z1037,(R (R Z4821 u8 8) u72 72),Z1037,Z1037⟩,⟨(R u34 Z1726 34),Z5661,(R u34 Z1726 34),(R u34 Z1726 34)⟩,⟨(R u120 Z2894 120),(R (R (R Z7031 u6 6) u54 54) u118 118),(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨Z501,Z4116,Z501,Z501⟩,⟨Z1197,(R Z4945 u112 112),Z1197,Z1197⟩,⟨Z2155,(R Z6068 u6 6),Z2155,Z2155⟩,⟨Z3092,Z7220,Z3092,Z3092⟩⟩,⟨⟨Z683,Z4410,Z683,Z683⟩,⟨(R u91 Z1393 91),(R Z5155 u78 78),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u101 Z2313 101),(R (R Z6725 u6 6) u46 46),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R Z3288 u56 56),(R (R Z7441 u54 54) u118 118),(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩,⟨⟨Z898,(R (R Z4738 u8 8) u72 72),Z898,Z898⟩,⟨Z1531,(R Z5390 u112 112),Z1531,Z1531⟩,⟨Z2630,(R (R Z6895 u6 6) u46 46),Z2630,Z2630⟩,⟨Z3524,Z7668,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3620,(R (R Z7731 u54 54) u118 118),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨Z930,(R (R (R Z4762 u8 8) u72 72) u78 78),Z930,Z930⟩,⟨(R u27 Z1572 27),Z5440,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2670 u56 56),(R (R Z6940 u6 6) u46 46),(R Z2670 u56 56),(R Z2670 u56 56)⟩⟩,⟨⟨Z191,Z3883,Z191,Z191⟩,⟨Z1091,(R (R Z4857 u8 8) u72 72),Z1091,Z1091⟩,⟨Z1826,Z5780,Z1826,Z1826⟩,⟨(R u121 Z2939 121),Z7088,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z576,(R Z4170 u78 78),Z576,Z576⟩,⟨(R u120 Z1240 120),(R Z5039 u112 112),(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨Z2217,Z6324,Z2217,Z2217⟩,⟨Z3158,(R (R Z7290 u54 54) u118 118),Z3158,Z3158⟩⟩,⟨⟨Z764,Z4550,Z764,Z764⟩,⟨(R u91 Z1429 91),Z5199,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2421,Z6765,Z2421,Z2421⟩,⟨Z3341,(R (R Z7486 u54 54) u118 118),Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z35,Z3722,(R (R Z7797 u40 40) u46 46),Z35⟩,⟨(R u91 Z979 91),(R (R Z4783 u8 8) u72 72),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1629,(R Z5481 u112 112),Z1629,Z1629⟩,⟨Z2693,(R Z6975 u6 6),Z2693,Z2693⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z4004 u8 8) u72 72),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1133,(R (R (R Z4884 u8 8) u72 72) u112 112),Z1133,Z1133⟩,⟨Z1864,(R Z5845 u112 112),Z1864,Z1864⟩,⟨(R u57 Z2955 57),(R (R (R Z7149 u40 40) u54 54) u118 118),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z608,Z4280,Z608,Z608⟩,⟨Z1331,(R Z5083 u78 78),Z1331,Z1331⟩,⟨Z2236,(R (R Z6590 u54 54) u118 118),Z2236,Z2236⟩,⟨Z3211,(R (R Z7350 u54 54) u118 118),Z3211,Z3211⟩⟩,⟨⟨Z787,(R Z4624 u112 112),Z787,Z787⟩,⟨Z1495,Z5330,Z1495,Z1495⟩,⟨(R u57 Z2490 57),Z6811,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3417,(R (R (R Z7554 u46 46) u54 54) u118 118),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3793,(R Z7822 u46 46),(R u1 Z90 1)⟩,⟨Z1021,(R (R Z4803 u8 8) u72 72),Z1021,Z1021⟩,⟨Z1652,Z5513,Z1652,Z1652⟩,⟨(R u120 Z2837 120),(R (R Z7011 u6 6) u40 40),(R u120 Z2837 120),(R u120 Z2837 120)⟩⟩,⟨⟨Z475,(R Z4052 u78 78),Z475,Z475⟩,⟨Z1180,(R Z4907 u78 78),Z1180,Z1180⟩,⟨(R u121 Z2096 121),Z6016,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7196 u46 46),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R (R Z643 u5 5) u45 45),Z4358,(R (R Z643 u5 5) u45 45),(R (R Z643 u5 5) u45 45)⟩,⟨(R u91 Z1380 91),(R Z5127 u78 78),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2263,(R (R Z6680 u54 54) u118 118),Z2263,Z2263⟩,⟨Z3263,Z7399,Z3263,Z3263⟩⟩,⟨⟨(R (R (R Z829 u72 72) u78 78) u112 112),Z4688,(R (R (R Z829 u72 72) u78 78) u112 112),(R (R (R Z829 u72 72) u78 78) u112 112)⟩,⟨Z1512,Z5370,Z1512,Z1512⟩,⟨(R (R Z2590 u98 98) u118 118),(R (R (R Z6860 u40 40) u54 54) u118 118),(R (R Z2590 u98 98) u118 118),(R (R Z2590 u98 98) u118 118)⟩,⟨Z3488,(R (R Z7624 u54 54) u118 118),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z161,Z3859,(R (R Z7847 u54 54) u118 118),Z161⟩,⟨Z1041,(R (R Z4829 u8 8) u72 72),Z1041,Z1041⟩,⟨(R (R Z1786 u33 33) u39 39),Z5677,(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨(R u120 Z2904 120),(R (R (R Z7035 u6 6) u54 54) u118 118),(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨(R Z508 u78 78),(R Z4128 u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1201,Z4960,Z1201,Z1201⟩,⟨(R Z2165 u98 98),(R (R Z6080 u6 6) u46 46),(R Z2165 u98 98),(R Z2165 u98 98)⟩,⟨Z3102,Z7233,Z3102,Z3102⟩⟩,⟨⟨Z728,(R Z4444 u112 112),Z728,Z728⟩,⟨(R u27 Z1397 27),(R Z5162 u78 78),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u101 Z2322 101),Z6731,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3294,(R (R Z7458 u54 54) u118 118),Z3294,Z3294⟩⟩,⟨⟨Z908,(R (R Z4743 u8 8) u72 72),Z908,Z908⟩,⟨Z1539,(R Z5400 u112 112),Z1539,Z1539⟩,⟨Z2642,(R (R Z6911 u6 6) u46 46),Z2642,Z2642⟩,⟨Z3547,(R (R (R Z7675 u46 46) u54 54) u118 118),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3639,(R (R (R Z7773 u40 40) u54 54) u118 118),(R u65 Z22 65)⟩,⟨Z934,(R (R (R Z4767 u8 8) u72 72) u78 78),Z934,Z934⟩,⟨(R u91 Z1586 91),Z5451,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u120 Z2678 120),(R Z6945 u6 6),(R u120 Z2678 120),(R u120 Z2678 120)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),(R (R Z3976 u8 8) u72 72),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1095,(R (R Z4865 u8 8) u72 72),Z1095,Z1095⟩,⟨(R u34 Z1833 34),Z5790,(R u34 Z1833 34),(R u34 Z1833 34)⟩,⟨(R u121 Z2943 121),(R Z7110 u40 40),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z588,(R Z4182 u78 78),Z588,Z588⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5065 u78 78),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2222,(R (R Z6390 u54 54) u118 118),Z2222,Z2222⟩,⟨Z3187,(R (R Z7304 u54 54) u118 118),Z3187,Z3187⟩⟩,⟨⟨Z771,Z4568,Z771,Z771⟩,⟨Z1455,(R Z5215 u112 112),Z1455,Z1455⟩,⟨(R (R Z2430 u103 103) u112 112),Z6786,(R (R Z2430 u103 103) u112 112),(R (R Z2430 u103 103) u112 112)⟩,⟨Z3355,Z7507,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3754,(R (R Z7803 u40 40) u46 46),(R u1 Z43 1)⟩,⟨Z989,(R (R Z4789 u8 8) u72 72),Z989,Z989⟩,⟨Z1636,(R Z5489 u112 112),Z1636,Z1636⟩,⟨(R u101 Z2742 101),(R (R (R Z6979 u6 6) u54 54) u118 118),(R u101 Z2742 101),(R u101 Z2742 101)⟩⟩,⟨⟨Z406,(R (R Z4014 u8 8) u72 72),Z406,Z406⟩,⟨(R Z1144 u118 118),(R (R Z4889 u8 8) u72 72),(R Z1144 u118 118),(R Z1144 u118 118)⟩,⟨(R Z1868 u98 98),(R Z5852 u112 112),(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R u121 Z2975 121),(R (R Z7155 u54 54) u118 118),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z612,Z4302,Z612,Z612⟩,⟨Z1353,(R Z5093 u78 78),Z1353,Z1353⟩,⟨Z2241,(R Z6614 u40 40),Z2241,Z2241⟩,⟨Z3233,(R (R (R Z7374 u40 40) u54 54) u118 118),Z3233,Z3233⟩⟩,⟨⟨Z796,Z4640,Z796,Z796⟩,⟨Z1500,Z5341,Z1500,Z1500⟩,⟨(R u121 Z2525 121),Z6822,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3441,(R (R Z7565 u54 54) u118 118),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3820,(R (R Z7827 u54 54) u118 118),(R u65 Z115 65)⟩,⟨Z1028,(R (R Z4807 u8 8) u72 72),Z1028,Z1028⟩,⟨Z1656,Z5548,Z1656,Z1656⟩,⟨Z2845,(R Z7018 u6 6),Z2845,Z2845⟩⟩,⟨⟨Z482,Z4068,Z482,Z482⟩,⟨Z1187,(R (R Z4914 u78 78) u112 112),Z1187,Z1187⟩,⟨(R u121 Z2109 121),(R Z6032 u6 6),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7203,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R Z665 u78 78),Z4382,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u91 Z1384 91),(R Z5132 u78 78),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2271 u112 112),(R (R Z6702 u54 54) u118 118),(R Z2271 u112 112),(R Z2271 u112 112)⟩,⟨Z3268,(R Z7415 u40 40),Z3268,Z3268⟩⟩,⟨⟨(R u65 Z862 65),Z4726,(R u65 Z862 65),(R u65 Z862 65)⟩,⟨Z1518,Z5377,Z1518,Z1518⟩,⟨Z2594,(R (R (R Z6871 u46 46) u54 54) u118 118),Z2594,Z2594⟩,⟨Z3495,(R (R Z7631 u54 54) u118 118),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z165,Z3863,Z165,Z165⟩,⟨(R (R Z1065 u5 5) u53 53),(R (R Z4840 u8 8) u72 72),(R (R Z1065 u5 5) u53 53),(R (R Z1065 u5 5) u53 53)⟩,⟨Z1799,(R Z5710 u112 112),Z1799,Z1799⟩,⟨(R u120 (R Z2911 u118 118) 120),Z7049,(R u120 (R Z2911 u118 118) 120),(R u120 (R Z2911 u118 118) 120)⟩⟩,⟨⟨(R u27 Z522 27),(R Z4140 u78 78),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R Z1222 u8 8),Z5013,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2170,(R (R (R Z6090 u6 6) u54 54) u118 118),Z2170,Z2170⟩,⟨(R u57 Z3112 57),(R Z7259 u46 46),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z739,Z4468,Z739,Z739⟩,⟨(R u27 Z1401 27),(R Z5171 u78 78),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R (R (R Z2377 u78 78) u102 102) u112 112),Z6744,(R (R (R Z2377 u78 78) u102 102) u112 112),(R (R (R Z2377 u78 78) u102 102) u112 112)⟩,⟨Z3303,(R Z7468 u46 46),Z3303,Z3303⟩⟩,⟨⟨Z913,(R (R Z4748 u8 8) u72 72),Z913,Z913⟩,⟨(R Z1549 u78 78),Z5405,(R Z1549 u78 78),(R Z1549 u78 78)⟩,⟨Z2647,(R Z6916 u6 6),Z2647,Z2647⟩,⟨Z3568,(R (R Z7682 u54 54) u118 118),Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3647,(R (R Z7779 u54 54) u118 118),(R u65 Z26 65)⟩,⟨(R u27 Z945 27),(R (R Z4772 u8 8) u72 72),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u91 Z1596 91),Z5461,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u120 Z2684 120),(R Z6959 u6 6),(R u120 Z2684 120),(R u120 Z2684 120)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R (R Z3984 u8 8) u72 72),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1106,(R (R (R Z4869 u8 8) u72 72) u112 112),Z1106,Z1106⟩,⟨Z1850,Z5804,Z1850,Z1850⟩,⟨(R u57 Z2947 57),(R (R Z7115 u54 54) u118 118),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z596,Z4224,Z596,Z596⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5073 u78 78),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2227,(R (R Z6438 u54 54) u118 118),Z2227,Z2227⟩,⟨Z3197,(R (R Z7329 u54 54) u118 118),Z3197,Z3197⟩⟩,⟨⟨Z775,Z4588,Z775,Z775⟩,⟨Z1470,(R Z5292 u112 112),Z1470,Z1470⟩,⟨Z2441,Z6795,Z2441,Z2441⟩,⟨Z3384,(R (R Z7536 u54 54) u118 118),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3760,(R (R (R Z7809 u40 40) u54 54) u118 118),(R u65 Z63 65)⟩,⟨Z1008,(R (R Z4793 u8 8) u72 72),Z1008,Z1008⟩,⟨Z1644,Z5494,Z1644,Z1644⟩,⟨Z2806,(R (R Z7001 u6 6) u40 40),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z441 65),(R (R (R Z4024 u8 8) u72 72) u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1151,(R (R Z4895 u8 8) u72 72),Z1151,Z1151⟩,⟨(R u101 Z1901 101),Z5862,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u121 Z2979 121),(R (R Z7164 u54 54) u118 118),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z616,Z4322,Z616,Z616⟩,⟨Z1357,(R Z5100 u78 78),Z1357,Z1357⟩,⟨Z2245,(R (R (R Z6619 u40 40) u54 54) u118 118),Z2245,Z2245⟩,⟨Z3246,(R Z7384 u46 46),Z3246,Z3246⟩⟩,⟨⟨(R Z802 u8 8),(R Z4656 u112 112),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1504,Z5349,Z1504,Z1504⟩,⟨(R u34 Z2544 34),Z6832,(R u34 Z2544 34),(R u34 Z2544 34)⟩,⟨Z3447,(R (R Z7575 u54 54) u118 118),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3824,(R (R (R Z7834 u46 46) u54 54) u118 118),(R u65 Z125 65)⟩,⟨Z1032,(R (R Z4814 u8 8) u72 72),Z1032,Z1032⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5596,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u120 Z2890 120),(R (R (R (R Z7024 u6 6) u46 46) u54 54) u118 118),(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨Z488,(R Z4096 u112 112),Z488,Z488⟩,⟨Z1193,Z4939,Z1193,Z1193⟩,⟨(R Z2140 u46 46),(R Z6044 u6 6),(R Z2140 u46 46),(R Z2140 u46 46)⟩,⟨Z3074,Z7210,Z3074,Z3074⟩⟩,⟨⟨Z670,(R Z4394 u112 112),Z670,Z670⟩,⟨(R u91 Z1389 91),(R Z5146 u78 78),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u101 Z2304 101),(R Z6713 u6 6),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3276,Z7430,Z3276,Z3276⟩⟩,⟨⟨Z878,(R (R Z4734 u8 8) u72 72),Z878,Z878⟩,⟨Z1526,Z5382,Z1526,Z1526⟩,⟨Z2623,(R (R Z6882 u54 54) u118 118),Z2623,Z2623⟩,⟨Z3517,(R (R Z7657 u54 54) u118 118),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z176,Z3873,Z176,Z176⟩,⟨Z1069,(R (R Z4846 u8 8) u72 72),Z1069,Z1069⟩,⟨(R Z1812 u103 103),Z5758,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u121 Z2931 121),Z7056,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u91 Z546 91),(R Z4152 u78 78),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R (R Z1226 u8 8) u56 56),Z5021,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨Z2197,(R Z6138 u40 40),Z2197,Z2197⟩,⟨(R u121 Z3137 121),(R (R Z7275 u54 54) u118 118),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z753,Z4506,Z753,Z753⟩,⟨(R u91 Z1421 91),(R (R Z5177 u78 78) u112 112),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2382,Z6753,Z2382,Z2382⟩,⟨Z3317,Z7472,Z3317,Z3317⟩⟩,⟨⟨Z921,(R (R (R Z4752 u8 8) u72 72) u78 78),Z921,Z921⟩,⟨Z1553,Z5411,Z1553,Z1553⟩,⟨Z2655,(R (R Z6924 u6 6) u40 40),Z2655,Z2655⟩,⟨Z3574,(R (R Z7702 u54 54) u118 118),Z3574,Z3574⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3613,(R (R Z7724 u54 54) u118 118),(R u1 Z9 1)⟩,⟨Z927,(R (R (R Z4758 u8 8) u72 72) u78 78),Z927,Z927⟩,⟨(R u27 Z1565 27),Z5431,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2663,(R (R (R Z6929 u6 6) u54 54) u118 118),Z2663,Z2663⟩⟩,⟨⟨(R Z188 u72 72),Z3880,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1081,(R (R (R Z4852 u8 8) u72 72) u112 112),Z1081,Z1081⟩,⟨(R u34 Z1820 34),(R Z5773 u112 112),(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨(R u121 Z2936 121),Z7075,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u91 Z557 91),(R (R Z4162 u78 78) u112 112),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u120 Z1234 120),Z5030,(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨Z2207,(R (R Z6222 u54 54) u118 118),Z2207,Z2207⟩,⟨(R u121 Z3149 121),(R (R Z7284 u54 54) u118 118),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z759,Z4542,Z759,Z759⟩,⟨(R u91 Z1426 91),(R Z5190 u78 78),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R (R Z2403 u39 39) u45 45),Z6759,(R (R Z2403 u39 39) u45 45),(R (R Z2403 u39 39) u45 45)⟩,⟨Z3331,(R (R Z7480 u54 54) u118 118),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3713,(R (R Z7791 u54 54) u118 118),(R u65 Z32 65)⟩,⟨(R u91 Z971 91),(R (R (R Z4777 u8 8) u72 72) u112 112),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1621,Z5470,Z1621,Z1621⟩,⟨(R u120 Z2690 120),(R (R (R Z6968 u6 6) u54 54) u118 118),(R u120 Z2690 120),(R u120 Z2690 120)⟩⟩,⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),(R (R Z3996 u8 8) u72 72),(R (R (R Z323 u5 5) u8 8) u39 39),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨Z1127,(R (R Z4880 u8 8) u72 72),Z1127,Z1127⟩,⟨Z1861,(R Z5822 u112 112),Z1861,Z1861⟩,⟨(R u57 Z2952 57),(R (R Z7142 u54 54) u118 118),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z604,Z4264,Z604,Z604⟩,⟨Z1327,(R Z5079 u78 78),Z1327,Z1327⟩,⟨Z2232,(R (R Z6522 u54 54) u118 118),Z2232,Z2232⟩,⟨Z3207,Z7341,Z3207,Z3207⟩⟩,⟨⟨Z781,Z4610,Z781,Z781⟩,⟨Z1487,Z5322,Z1487,Z1487⟩,⟨(R Z2460 u40 40),(R (R Z6803 u54 54) u118 118),(R Z2460 u40 40),(R Z2460 u40 40)⟩,⟨Z3412,Z7547,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3787,(R Z7818 u46 46),(R Z87 u98 98)⟩,⟨Z1016,(R (R Z4799 u8 8) u72 72),Z1016,Z1016⟩,⟨Z1649,Z5506,Z1649,Z1649⟩,⟨(R u120 Z2833 120),(R (R (R Z7006 u6 6) u54 54) u118 118),(R u120 Z2833 120),(R u120 Z2833 120)⟩⟩,⟨⟨Z462,(R (R Z4040 u8 8) u72 72),Z462,Z462⟩,⟨Z1176,(R Z4904 u78 78),Z1176,Z1176⟩,⟨(R u57 Z2067 57),Z6002,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7185 u54 54) u118 118),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R Z639 u5 5),(R Z4342 u112 112),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u27 Z1377 27),(R Z5115 u78 78),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2253,(R (R (R Z6664 u46 46) u54 54) u118 118),Z2253,Z2253⟩,⟨Z3259,Z7390,Z3259,Z3259⟩⟩,⟨⟨(R (R Z826 u78 78) u112 112),(R Z4672 u112 112),(R (R Z826 u78 78) u112 112),(R (R Z826 u78 78) u112 112)⟩,⟨Z1509,Z5354,Z1509,Z1509⟩,⟨Z2582,(R (R Z6853 u54 54) u118 118),Z2582,Z2582⟩,⟨Z3470,(R (R (R Z7609 u40 40) u54 54) u118 118),Z3470,Z3470⟩⟩⟩,⟨⟨⟨Z139,Z3841,(R (R Z7843 u54 54) u118 118),Z139⟩,⟨Z1038,(R (R Z4823 u8 8) u72 72),Z1038,Z1038⟩,⟨(R u34 (R Z1736 u33 33) 34),Z5667,(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,⟨(R u120 Z2895 120),(R Z7032 u6 6),(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨Z505,Z4120,Z505,Z505⟩,⟨Z1198,Z4946,Z1198,Z1198⟩,⟨Z2156,(R (R Z6070 u6 6) u40 40),Z2156,Z2156⟩,⟨Z3099,(R (R Z7224 u54 54) u118 118),Z3099,Z3099⟩⟩,⟨⟨(R Z694 u46 46),Z4416,(R Z694 u46 46),(R Z694 u46 46)⟩,⟨Z1394,(R (R Z5158 u78 78) u112 112),Z1394,Z1394⟩,⟨(R u101 Z2316 101),(R Z6727 u6 6),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R Z3290 u56 56),(R Z7453 u40 40),(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩,⟨⟨Z901,(R (R Z4740 u8 8) u72 72),Z901,Z901⟩,⟨Z1533,Z5391,Z1533,Z1533⟩,⟨Z2632,(R Z6897 u6 6),Z2632,Z2632⟩,⟨Z3525,(R (R Z7670 u54 54) u118 118),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3632,(R Z7769 u40 40),(R u65 Z19 65)⟩,⟨Z931,(R (R (R Z4763 u8 8) u72 72) u78 78),Z931,Z931⟩,⟨(R u91 Z1580 91),Z5441,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2673 u56 56),(R Z6941 u6 6),(R Z2673 u56 56),(R Z2673 u56 56)⟩⟩,⟨⟨(R Z192 u72 72),Z3885,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1092,(R (R Z4858 u8 8) u72 72),Z1092,Z1092⟩,⟨Z1827,Z5786,Z1827,Z1827⟩,⟨(R u121 Z2940 121),(R (R Z7092 u54 54) u118 118),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z578,(R Z4172 u78 78),Z578,Z578⟩,⟨(R u120 Z1242 120),(R Z5041 u112 112),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨Z2219,Z6332,Z2219,Z2219⟩,⟨(R Z3180 u54 54),(R (R Z7291 u54 54) u118 118),(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨Z765,Z4552,Z765,Z765⟩,⟨(R u91 Z1430 91),(R Z5201 u112 112),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2424,Z6772,Z2424,Z2424⟩,⟨Z3351,(R (R Z7487 u54 54) u118 118),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3725,(R Z7798 u40 40),(R u1 Z37 1)⟩,⟨(R u91 Z980 91),(R (R Z4784 u8 8) u72 72),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1631,Z5482,Z1631,Z1631⟩,⟨Z2697,(R (R Z6976 u6 6) u46 46),Z2697,Z2697⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z4006 u8 8) u72 72),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1135,(R (R (R Z4886 u8 8) u72 72) u112 112),Z1135,Z1135⟩,⟨(R Z1865 u98 98),(R Z5846 u112 112),(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R u57 Z2956 57),(R Z7152 u46 46),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z609,(R Z4286 u112 112),Z609,Z609⟩,⟨Z1347,(R Z5085 u78 78),Z1347,Z1347⟩,⟨Z2237,(R (R Z6592 u54 54) u118 118),Z2237,Z2237⟩,⟨Z3219,(R (R Z7367 u54 54) u118 118),Z3219,Z3219⟩⟩,⟨⟨Z789,Z4628,Z789,Z789⟩,⟨Z1496,Z5334,Z1496,Z1496⟩,⟨(R u121 Z2516 121),(R (R Z6815 u54 54) u118 118),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3418,(R (R Z7558 u54 54) u118 118),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3794,Z7823,(R u1 Z91 1)⟩,⟨Z1022,(R (R Z4804 u8 8) u72 72),Z1022,Z1022⟩,⟨Z1653,Z5537,Z1653,Z1653⟩,⟨(R u120 Z2839 120),(R (R Z7012 u6 6) u40 40),(R u120 Z2839 120),(R u120 Z2839 120)⟩⟩,⟨⟨Z478,Z4056,Z478,Z478⟩,⟨Z1182,(R Z4908 u78 78),Z1182,Z1182⟩,⟨(R u121 Z2100 121),(R (R Z6018 u54 54) u118 118),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7198,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R (R Z644 u5 5) u45 45),Z4360,(R (R Z644 u5 5) u45 45),(R (R Z644 u5 5) u45 45)⟩,⟨(R u91 Z1381 91),(R Z5128 u78 78),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2264,Z6688,Z2264,Z2264⟩,⟨Z3264,(R Z7403 u40 40),Z3264,Z3264⟩⟩,⟨⟨Z830,Z4692,Z830,Z830⟩,⟨Z1513,Z5371,Z1513,Z1513⟩,⟨(R Z2591 u98 98),Z6864,(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨Z3489,Z7625,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3860,Z7848,(R Z162 u8 8)⟩,⟨Z1042,(R (R Z4836 u8 8) u72 72),Z1042,Z1042⟩,⟨(R (R Z1787 u33 33) u39 39),(R Z5688 u112 112),(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨(R u120 Z2905 120),(R Z7036 u6 6),(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨Z509,(R Z4130 u78 78),Z509,Z509⟩,⟨Z1202,Z4968,Z1202,Z1202⟩,⟨(R Z2167 u98 98),(R Z6082 u6 6),(R Z2167 u98 98),(R Z2167 u98 98)⟩,⟨Z3103,(R (R Z7235 u54 54) u118 118),Z3103,Z3103⟩⟩,⟨⟨Z731,Z4448,Z731,Z731⟩,⟨(R u27 Z1398 27),(R Z5163 u78 78),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2325,Z6734,Z2325,Z2325⟩,⟨(R u120 Z3295 120),(R Z7461 u40 40),(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩,⟨⟨Z909,(R (R (R Z4744 u8 8) u72 72) u112 112),Z909,Z909⟩,⟨Z1541,(R Z5401 u112 112),Z1541,Z1541⟩,⟨Z2644,(R Z6912 u6 6),Z2644,Z2644⟩,⟨Z3550,Z7678,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3642,(R Z7774 u40 40),(R u65 Z23 65)⟩,⟨Z935,(R (R Z4768 u8 8) u72 72),Z935,Z935⟩,⟨(R u91 Z1590 91),Z5452,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u120 Z2679 120),(R Z6950 u6 6),(R u120 Z2679 120),(R u120 Z2679 120)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),(R (R (R Z3978 u8 8) u72 72) u78 78),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1096,(R (R Z4866 u8 8) u72 72),Z1096,Z1096⟩,⟨(R u34 Z1834 34),Z5793,(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨(R u121 Z2944 121),(R Z7112 u46 46),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z590,(R Z4184 u78 78),Z590,Z590⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z5066 u78 78) u112 112),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2223,(R (R Z6392 u54 54) u118 118),Z2223,Z2223⟩,⟨Z3188,Z7313,Z3188,Z3188⟩⟩,⟨⟨Z772,Z4578,Z772,Z772⟩,⟨Z1461,Z5221,Z1461,Z1461⟩,⟨(R (R Z2432 u103 103) u112 112),Z6789,(R (R Z2432 u103 103) u112 112),(R (R Z2432 u103 103) u112 112)⟩,⟨Z3357,(R (R Z7509 u54 54) u118 118),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3756,(R (R Z7804 u40 40) u46 46),(R u34 (R u1 Z44 1) 34)⟩,⟨Z1001,(R (R Z4790 u8 8) u72 72),Z1001,Z1001⟩,⟨Z1640,(R Z5491 u112 112),Z1640,Z1640⟩,⟨(R u101 Z2745 101),(R (R Z6986 u6 6) u46 46),(R u101 Z2745 101),(R u101 Z2745 101)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4016 u8 8) u72 72),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1145 u118 118),(R (R Z4891 u8 8) u72 72),(R Z1145 u118 118),(R Z1145 u118 118)⟩,⟨(R Z1870 u98 98),Z5854,(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R u121 Z2976 121),(R Z7159 u46 46),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z613,Z4308,Z613,Z613⟩,⟨Z1354,(R (R Z5095 u78 78) u112 112),Z1354,Z1354⟩,⟨Z2242,(R Z6616 u40 40),Z2242,Z2242⟩,⟨Z3234,(R Z7377 u46 46),Z3234,Z3234⟩⟩,⟨⟨(R Z798 u8 8),Z4644,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1501,Z5344,Z1501,Z1501⟩,⟨(R u121 Z2529 121),(R Z6823 u46 46),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3443,(R Z7570 u40 40),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3821,Z7828,(R u65 Z116 65)⟩,⟨Z1029,(R (R Z4810 u8 8) u72 72),Z1029,Z1029⟩,⟨Z1657,Z5578,Z1657,Z1657⟩,⟨Z2847,(R (R (R Z7019 u6 6) u54 54) u118 118),Z2847,Z2847⟩⟩,⟨⟨Z483,Z4072,Z483,Z483⟩,⟨Z1188,(R Z4915 u78 78),Z1188,Z1188⟩,⟨Z2112,(R Z6036 u6 6),Z2112,Z2112⟩,⟨Z3052,(R Z7207 u40 40),Z3052,Z3052⟩⟩,⟨⟨(R Z666 u78 78),Z4384,(R Z666 u78 78),(R Z666 u78 78)⟩,⟨(R u91 Z1385 91),(R Z5135 u78 78),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2272 u112 112),(R (R Z6704 u54 54) u118 118),(R Z2272 u112 112),(R Z2272 u112 112)⟩,⟨Z3270,(R (R Z7420 u54 54) u118 118),Z3270,Z3270⟩⟩,⟨⟨(R u65 Z866 65),Z4728,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1519,Z5379,Z1519,Z1519⟩,⟨Z2600,(R (R Z6875 u54 54) u118 118),Z2600,Z2600⟩,⟨Z3510,(R (R Z7640 u54 54) u118 118),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3864,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R (R Z1066 u5 5) u53 53),(R (R (R Z4842 u8 8) u72 72) u112 112),(R (R Z1066 u5 5) u53 53),(R (R Z1066 u5 5) u53 53)⟩,⟨Z1800,(R Z5735 u112 112),Z1800,Z1800⟩,⟨(R u57 Z2924 57),(R (R Z7050 u54 54) u118 118),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R u27 Z531 27),(R Z4142 u78 78),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R Z1223 u56 56),(R Z5014 u112 112),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z2171,(R (R (R Z6092 u6 6) u54 54) u118 118),Z2171,Z2171⟩,⟨(R u57 Z3118 57),(R (R Z7262 u54 54) u118 118),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z742,Z4478,Z742,Z742⟩,⟨(R u27 Z1402 27),(R (R Z5173 u78 78) u112 112),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R (R (R Z2379 u78 78) u102 102) u112 112),(R (R Z6745 u54 54) u118 118),(R (R (R Z2379 u78 78) u102 102) u112 112),(R (R (R Z2379 u78 78) u102 102) u112 112)⟩,⟨(R u120 Z3305 120),Z7469,(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨Z914,(R (R Z4749 u8 8) u72 72),Z914,Z914⟩,⟨(R Z1550 u78 78),Z5407,(R Z1550 u78 78),(R Z1550 u78 78)⟩,⟨Z2649,(R Z6918 u6 6),Z2649,Z2649⟩,⟨Z3569,Z7683,Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3649,(R Z7783 u46 46),(R u65 Z27 65)⟩,⟨(R u27 Z954 27),(R (R Z4773 u8 8) u72 72),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u91 Z1597 91),Z5462,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u120 Z2685 120),(R Z6960 u6 6),(R u120 Z2685 120),(R u120 Z2685 120)⟩⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u102 102),(R (R Z3988 u8 8) u72 72),(R (R (R Z297 u72 72) u78 78) u102 102),(R (R (R Z297 u72 72) u78 78) u102 102)⟩,⟨Z1122,(R (R Z4873 u8 8) u72 72),Z1122,Z1122⟩,⟨Z1851,Z5809,Z1851,Z1851⟩,⟨(R u57 Z2948 57),Z7124,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z598,(R Z4228 u112 112),Z598,Z598⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5075 u78 78),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2228,Z6458,Z2228,Z2228⟩,⟨Z3200,Z7336,Z3200,Z3200⟩⟩,⟨⟨Z776,Z4592,Z776,Z776⟩,⟨Z1473,Z5315,Z1473,Z1473⟩,⟨Z2442,Z6797,Z2442,Z2442⟩,⟨Z3385,(R Z7539 u40 40),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3762,(R (R (R Z7812 u40 40) u54 54) u118 118),(R u65 Z64 65)⟩,⟨Z1010,(R (R Z4794 u8 8) u72 72),Z1010,Z1010⟩,⟨Z1645,Z5496,Z1645,Z1645⟩,⟨Z2824,(R Z7002 u6 6),Z2824,Z2824⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z4026 u8 8) u72 72),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1152,(R (R Z4896 u8 8) u72 72),Z1152,Z1152⟩,⟨(R u101 Z1902 101),Z5974,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u121 Z2980 121),(R (R Z7167 u54 54) u118 118),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z617,Z4324,Z617,Z617⟩,⟨Z1358,(R Z5102 u78 78),Z1358,Z1358⟩,⟨Z2248,(R (R (R Z6620 u40 40) u54 54) u118 118),Z2248,Z2248⟩,⟨Z3247,(R (R (R Z7385 u46 46) u54 54) u118 118),Z3247,Z3247⟩⟩,⟨⟨(R Z803 u8 8),(R Z4662 u112 112),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1505,Z5350,Z1505,Z1505⟩,⟨(R u34 Z2551 34),(R (R Z6836 u54 54) u118 118),(R u34 Z2551 34),(R u34 Z2551 34)⟩,⟨Z3449,Z7581,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3825,(R Z7836 u46 46),(R u65 Z126 65)⟩,⟨Z1033,(R (R Z4815 u8 8) u72 72),Z1033,Z1033⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5601 u112 112),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u120 Z2891 120),(R Z7027 u6 6),(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨Z489,Z4100,Z489,Z489⟩,⟨Z1194,Z4940,Z1194,Z1194⟩,⟨Z2144,(R Z6052 u6 6),Z2144,Z2144⟩,⟨Z3075,(R (R Z7212 u54 54) u118 118),Z3075,Z3075⟩⟩,⟨⟨Z672,(R Z4396 u112 112),Z672,Z672⟩,⟨(R u91 Z1390 91),(R Z5151 u78 78),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 Z2307 101),(R Z6714 u6 6),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3277,(R (R Z7431 u54 54) u118 118),Z3277,Z3277⟩⟩,⟨⟨Z883,(R (R Z4735 u8 8) u72 72),Z883,Z883⟩,⟨Z1527,(R Z5383 u112 112),Z1527,Z1527⟩,⟨Z2624,Z6883,Z2624,Z2624⟩,⟨Z3519,(R Z7660 u40 40),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z181,Z3874,Z181,Z181⟩,⟨Z1070,(R (R Z4847 u8 8) u72 72),Z1070,Z1070⟩,⟨(R Z1813 u103 103),(R Z5761 u112 112),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u121 Z2932 121),Z7061,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u91 Z548 91),(R Z4154 u78 78),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z5022 u112 112),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨Z2198,Z6156,Z2198,Z2198⟩,⟨(R u121 Z3138 121),Z7276,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z754,Z4508,Z754,Z754⟩,⟨(R u91 Z1422 91),(R Z5178 u78 78),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2388,Z6755,Z2388,Z2388⟩,⟨Z3319,(R Z7474 u46 46),Z3319,Z3319⟩⟩,⟨⟨Z922,(R (R (R Z4753 u8 8) u72 72) u78 78),Z922,Z922⟩,⟨(R u27 Z1554 27),Z5415,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2656,(R Z6925 u6 6),Z2656,Z2656⟩,⟨Z3579,(R (R (R Z7709 u40 40) u54 54) u118 118),Z3579,Z3579⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3616,(R (R Z7727 u54 54) u118 118),(R u1 Z10 1)⟩,⟨Z928,(R (R (R Z4759 u8 8) u72 72) u78 78),Z928,Z928⟩,⟨(R u27 Z1566 27),Z5432,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2667,(R Z6931 u6 6),Z2667,Z2667⟩⟩,⟨⟨(R Z189 u72 72),Z3881,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1083,(R (R Z4853 u8 8) u72 72),Z1083,Z1083⟩,⟨(R u34 Z1821 34),Z5774,(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨(R u121 Z2937 121),Z7078,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u91 Z558 91),(R (R Z4164 u78 78) u112 112),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u120 Z1236 120),Z5033,(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨Z2209,(R Z6262 u40 40),Z2209,Z2209⟩,⟨(R u121 Z3150 121),Z7285,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z760,Z4544,Z760,Z760⟩,⟨(R u91 Z1427 91),(R Z5191 u78 78),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R (R Z2404 u39 39) u45 45),(R (R Z6761 u54 54) u118 118),(R (R Z2404 u39 39) u45 45),(R (R Z2404 u39 39) u45 45)⟩,⟨Z3337,(R (R Z7483 u54 54) u118 118),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3716,Z7792,(R u65 Z33 65)⟩,⟨(R u91 Z973 91),(R (R Z4781 u8 8) u72 72),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1622,Z5475,Z1622,Z1622⟩,⟨(R u120 Z2691 120),(R Z6970 u6 6),(R u120 Z2691 120),(R u120 Z2691 120)⟩⟩,⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),(R (R Z4000 u8 8) u72 72),(R (R (R Z324 u5 5) u8 8) u39 39),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨Z1129,(R (R Z4882 u8 8) u72 72),Z1129,Z1129⟩,⟨Z1862,(R Z5838 u112 112),Z1862,Z1862⟩,⟨(R u57 Z2953 57),(R Z7145 u40 40),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z605,Z4276,Z605,Z605⟩,⟨Z1329,(R (R Z5081 u78 78) u112 112),Z1329,Z1329⟩,⟨Z2233,(R (R Z6524 u54 54) u118 118),Z2233,Z2233⟩,⟨(R Z3208 u118 118),Z7346,(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨Z783,Z4616,Z783,Z783⟩,⟨Z1493,Z5324,Z1493,Z1493⟩,⟨(R (R Z2461 u40 40) u46 46),Z6806,(R (R Z2461 u40 40) u46 46),(R (R Z2461 u40 40) u46 46)⟩,⟨Z3413,(R (R Z7549 u54 54) u118 118),Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z88,Z3789,(R Z7819 u46 46),Z88⟩,⟨Z1018,(R (R Z4801 u8 8) u72 72),Z1018,Z1018⟩,⟨Z1650,Z5507,Z1650,Z1650⟩,⟨(R u120 Z2834 120),(R Z7008 u6 6),(R u120 Z2834 120),(R u120 Z2834 120)⟩⟩,⟨⟨Z471,(R (R Z4044 u8 8) u72 72),Z471,Z471⟩,⟨Z1177,(R Z4905 u78 78),Z1177,Z1177⟩,⟨(R (R Z2086 u33 33) u45 45),Z6004,(R (R Z2086 u33 33) u45 45),(R (R Z2086 u33 33) u45 45)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7190,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R (R Z640 u5 5) u45 45),Z4348,(R (R Z640 u5 5) u45 45),(R (R Z640 u5 5) u45 45)⟩,⟨(R u91 Z1378 91),(R Z5116 u78 78),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2257,Z6676,Z2257,Z2257⟩,⟨Z3260,(R (R Z7392 u54 54) u118 118),Z3260,Z3260⟩⟩,⟨⟨(R (R (R Z827 u72 72) u78 78) u112 112),Z4676,(R (R (R Z827 u72 72) u78 78) u112 112),(R (R (R Z827 u72 72) u78 78) u112 112)⟩,⟨Z1510,Z5361,Z1510,Z1510⟩,⟨(R (R Z2588 u98 98) u118 118),(R Z6856 u40 40),(R (R Z2588 u98 98) u118 118),(R (R Z2588 u98 98) u118 118)⟩,⟨Z3471,(R (R Z7615 u54 54) u118 118),Z3471,Z3471⟩⟩⟩,⟨⟨⟨Z141,Z3854,Z7844,Z141⟩,⟨Z1039,(R (R Z4826 u8 8) u72 72),Z1039,Z1039⟩,⟨Z1765,Z5674,Z1765,Z1765⟩,⟨(R u120 Z2902 120),(R Z7033 u6 6),(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨(R Z506 u78 78),(R Z4124 u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1199,Z4950,Z1199,Z1199⟩,⟨Z2162,(R Z6076 u6 6),Z2162,Z2162⟩,⟨Z3100,Z7231,Z3100,Z3100⟩⟩,⟨⟨Z724,Z4436,Z724,Z724⟩,⟨(R u27 Z1395 27),(R Z5159 u78 78),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u101 Z2317 101),(R (R (R Z6728 u6 6) u54 54) u118 118),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3291,Z7454,Z3291,Z3291⟩⟩,⟨⟨Z904,(R (R Z4741 u8 8) u72 72),Z904,Z904⟩,⟨Z1535,Z5394,Z1535,Z1535⟩,⟨Z2639,(R (R (R Z6898 u6 6) u54 54) u118 118),Z2639,Z2639⟩,⟨Z3545,Z7671,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3633,(R Z7771 u40 40),(R u65 Z20 65)⟩,⟨Z932,(R (R (R Z4765 u8 8) u72 72) u78 78),Z932,Z932⟩,⟨(R u91 Z1584 91),Z5443,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u120 Z2674 120),(R Z6942 u6 6),(R u120 Z2674 120),(R u120 Z2674 120)⟩⟩,⟨⟨(R Z193 u72 72),Z3886,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1093,(R (R Z4859 u8 8) u72 72),Z1093,Z1093⟩,⟨Z1828,Z5787,Z1828,Z1828⟩,⟨(R u121 Z2941 121),(R Z7099 u40 40),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z580,(R Z4178 u78 78),Z580,Z580⟩,⟨(R u120 Z1245 120),Z5044,(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨Z2220,(R (R Z6338 u54 54) u118 118),Z2220,Z2220⟩,⟨(R Z3181 u46 46),Z7295,(R Z3181 u46 46),(R Z3181 u46 46)⟩⟩,⟨⟨Z768,Z4554,Z768,Z768⟩,⟨Z1446,Z5211,Z1446,Z1446⟩,⟨Z2427,(R (R Z6776 u54 54) u118 118),Z2427,Z2427⟩,⟨Z3352,(R (R Z7498 u54 54) u118 118),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3726,(R Z7799 u40 40),(R u1 Z38 1)⟩,⟨(R u91 Z982 91),(R (R Z4787 u8 8) u72 72),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1634,Z5487,Z1634,Z1634⟩,⟨(R u101 Z2738 101),(R Z6977 u6 6),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z4008 u8 8) u72 72),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1138,(R (R (R Z4887 u8 8) u72 72) u112 112),Z1138,Z1138⟩,⟨(R Z1866 u98 98),(R Z5850 u112 112),(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u121 Z2973 121),Z7153,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z610,(R Z4288 u112 112),Z610,Z610⟩,⟨Z1350,(R Z5086 u78 78),Z1350,Z1350⟩,⟨Z2239,(R Z6602 u40 40),Z2239,Z2239⟩,⟨Z3221,(R Z7370 u40 40),Z3221,Z3221⟩⟩,⟨⟨Z790,Z4632,Z790,Z790⟩,⟨Z1498,Z5337,Z1498,Z1498⟩,⟨(R u121 Z2519 121),Z6816,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3432,(R (R Z7561 u54 54) u118 118),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3799,(R (R Z7824 u54 54) u118 118),(R u1 Z92 1)⟩,⟨Z1026,(R (R Z4805 u8 8) u72 72),Z1026,Z1026⟩,⟨Z1654,(R Z5544 u112 112),Z1654,Z1654⟩,⟨(R u120 Z2841 120),(R (R (R (R Z7013 u6 6) u40 40) u54 54) u118 118),(R u120 Z2841 120),(R u120 Z2841 120)⟩⟩,⟨⟨Z480,Z4060,Z480,Z480⟩,⟨Z1184,(R Z4910 u78 78),Z1184,Z1184⟩,⟨(R u121 Z2102 121),(R (R Z6020 u54 54) u118 118),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7199 u54 54) u118 118),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z656,Z4362,Z656,Z656⟩,⟨(R u91 Z1382 91),(R Z5129 u78 78),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2265,(R (R Z6690 u54 54) u118 118),Z2265,Z2265⟩,⟨Z3265,(R Z7405 u46 46),Z3265,Z3265⟩⟩,⟨⟨(R u1 Z836 1),Z4704,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨Z1515,Z5372,Z1515,Z1515⟩,⟨(R (R Z2592 u98 98) u118 118),(R (R Z6866 u54 54) u118 118),(R (R Z2592 u98 98) u118 118),(R (R Z2592 u98 98) u118 118)⟩,⟨Z3491,(R (R Z7627 u54 54) u118 118),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3861,(R (R Z7849 u54 54) u118 118),(R Z163 u8 8)⟩,⟨Z1043,(R (R Z4838 u8 8) u72 72),Z1043,Z1043⟩,⟨(R (R Z1788 u33 33) u39 39),Z5696,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨(R u120 (R Z2907 u118 118) 120),Z7039,(R u120 (R Z2907 u118 118) 120),(R u120 (R Z2907 u118 118) 120)⟩⟩,⟨⟨(R Z510 u78 78),(R Z4132 u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1206,(R Z4972 u112 112),Z1206,Z1206⟩,⟨(R Z2168 u98 98),(R Z6084 u6 6),(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨Z3105,Z7241,Z3105,Z3105⟩⟩,⟨⟨Z733,Z4460,Z733,Z733⟩,⟨(R u27 Z1399 27),(R (R Z5165 u78 78) u112 112),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2361,(R Z6740 u40 40),Z2361,Z2361⟩,⟨(R u120 Z3299 120),(R Z7464 u40 40),(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨Z910,(R (R Z4745 u8 8) u72 72),Z910,Z910⟩,⟨Z1544,(R Z5402 u112 112),Z1544,Z1544⟩,⟨Z2645,(R Z6913 u6 6),Z2645,Z2645⟩,⟨Z3564,(R (R Z7679 u54 54) u118 118),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3644,(R Z7775 u40 40),(R u65 Z24 65)⟩,⟨Z936,(R (R Z4769 u8 8) u72 72),Z936,Z936⟩,⟨(R u91 Z1591 91),Z5454,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u120 Z2680 120),(R (R Z6953 u6 6) u46 46),(R u120 Z2680 120),(R u120 Z2680 120)⟩⟩,⟨⟨(R u101 (R u65 Z239 65) 101),(R (R (R Z3980 u8 8) u72 72) u78 78),(R u101 (R u65 Z239 65) 101),(R u101 (R u65 Z239 65) 101)⟩,⟨Z1097,(R (R Z4867 u8 8) u72 72),Z1097,Z1097⟩,⟨Z1838,(R Z5796 u112 112),Z1838,Z1838⟩,⟨(R u121 Z2945 121),Z7113,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z592,(R Z4188 u78 78),Z592,Z592⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5070 u78 78),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2224,Z6402,Z2224,Z2224⟩,⟨Z3194,(R (R Z7317 u54 54) u118 118),Z3194,Z3194⟩⟩,⟨⟨Z773,Z4580,Z773,Z773⟩,⟨Z1467,Z5271,Z1467,Z1467⟩,⟨(R (R Z2433 u103 103) u112 112),(R (R Z6790 u54 54) u118 118),(R (R Z2433 u103 103) u112 112),(R (R Z2433 u103 103) u112 112)⟩,⟨Z3359,(R (R Z7519 u54 54) u118 118),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3757,(R (R (R (R Z7805 u40 40) u46 46) u54 54) u118 118),(R u34 (R u1 Z45 1) 34)⟩,⟨Z1002,(R (R Z4791 u8 8) u72 72),Z1002,Z1002⟩,⟨Z1641,(R Z5492 u112 112),Z1641,Z1641⟩,⟨(R u101 Z2746 101),(R Z6988 u6 6),(R u101 Z2746 101),(R u101 Z2746 101)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4020 u8 8) u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1147 u118 118),(R (R Z4892 u8 8) u72 72),(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u101 Z1898 101),Z5860,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u121 Z2977 121),(R (R (R Z7160 u46 46) u54 54) u118 118),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z614,Z4316,Z614,Z614⟩,⟨Z1355,(R Z5096 u78 78),Z1355,Z1355⟩,⟨Z2243,(R (R (R Z6617 u40 40) u54 54) u118 118),Z2243,Z2243⟩,⟨Z3240,Z7378,Z3240,Z3240⟩⟩,⟨⟨(R Z799 u8 8),Z4648,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1502,(R Z5345 u112 112),Z1502,Z1502⟩,⟨Z2537,Z6825,Z2537,Z2537⟩,⟨Z3445,Z7571,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3822,(R (R Z7830 u54 54) u118 118),(R u65 Z117 65)⟩,⟨Z1030,(R (R Z4811 u8 8) u72 72),Z1030,Z1030⟩,⟨Z1658,Z5580,Z1658,Z1658⟩,⟨Z2850,(R (R Z7022 u6 6) u46 46),Z2850,Z2850⟩⟩,⟨⟨Z484,Z4088,Z484,Z484⟩,⟨Z1189,(R Z4918 u78 78),Z1189,Z1189⟩,⟨Z2117,(R Z6038 u6 6),Z2117,Z2117⟩,⟨Z3069,Z7208,Z3069,Z3069⟩⟩,⟨⟨(R Z668 u78 78),Z4388,(R Z668 u78 78),(R Z668 u78 78)⟩,⟨(R u91 Z1387 91),(R Z5136 u78 78),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2274 u112 112),(R (R Z6706 u54 54) u118 118),(R Z2274 u112 112),(R Z2274 u112 112)⟩,⟨Z3271,Z7427,Z3271,Z3271⟩⟩,⟨⟨(R u65 Z868 65),Z4732,(R u65 Z868 65),(R u65 Z868 65)⟩,⟨Z1520,Z5380,Z1520,Z1520⟩,⟨Z2616,(R (R Z6878 u54 54) u118 118),Z2616,Z2616⟩,⟨Z3512,(R Z7654 u46 46),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3866,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R (R Z1067 u5 5) u53 53),(R (R Z4843 u8 8) u72 72),(R (R Z1067 u5 5) u53 53),(R (R Z1067 u5 5) u53 53)⟩,⟨Z1801,(R Z5736 u112 112),Z1801,Z1801⟩,⟨(R u57 Z2929 57),Z7052,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u91 Z541 91),(R Z4144 u78 78),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R (R Z1224 u8 8) u56 56),Z5015,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨Z2175,(R Z6100 u6 6),Z2175,Z2175⟩,⟨(R u121 Z3132 121),(R Z7265 u40 40),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z751,Z4480,Z751,Z751⟩,⟨(R u27 Z1403 27),(R (R Z5175 u78 78) u112 112),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R (R Z2380 u78 78) u102 102),Z6750,(R (R Z2380 u78 78) u102 102),(R (R Z2380 u78 78) u102 102)⟩,⟨(R u120 Z3308 120),Z7470,(R u120 Z3308 120),(R u120 Z3308 120)⟩⟩,⟨⟨Z918,(R (R Z4750 u8 8) u72 72),Z918,Z918⟩,⟨(R Z1551 u78 78),Z5409,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2650,(R Z6920 u6 6),Z2650,Z2650⟩,⟨Z3570,(R (R Z7685 u54 54) u118 118),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3651,(R (R (R Z7784 u46 46) u54 54) u118 118),(R u65 Z28 65)⟩,⟨(R u91 Z964 91),(R (R Z4774 u8 8) u72 72),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u91 Z1598 91),Z5463,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u120 Z2686 120),(R (R Z6965 u6 6) u46 46),(R u120 Z2686 120),(R u120 Z2686 120)⟩⟩,⟨⟨Z300,(R (R Z3990 u8 8) u72 72),Z300,Z300⟩,⟨Z1123,(R (R Z4874 u8 8) u72 72),Z1123,Z1123⟩,⟨Z1852,(R Z5817 u112 112),Z1852,Z1852⟩,⟨(R u57 Z2949 57),(R (R Z7125 u54 54) u118 118),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z600,Z4248,Z600,Z600⟩,⟨Z1307,(R Z5076 u78 78),Z1307,Z1307⟩,⟨Z2229,Z6476,Z2229,Z2229⟩,⟨Z3203,Z7338,Z3203,Z3203⟩⟩,⟨⟨Z777,(R Z4596 u112 112),Z777,Z777⟩,⟨Z1475,Z5317,Z1475,Z1475⟩,⟨Z2445,(R Z6798 u40 40),Z2445,Z2445⟩,⟨Z3386,(R Z7542 u40 40),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3763,(R Z7813 u40 40),(R u65 Z66 65)⟩,⟨Z1011,(R (R Z4796 u8 8) u72 72),Z1011,Z1011⟩,⟨Z1646,Z5498,Z1646,Z1646⟩,⟨(R (R (R Z2827 u39 39) u53 53) u56 56),(R (R Z7003 u6 6) u46 46),(R (R (R Z2827 u39 39) u53 53) u56 56),(R (R (R Z2827 u39 39) u53 53) u56 56)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4028 u8 8) u72 72),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1158,(R (R Z4901 u8 8) u72 72),Z1158,Z1158⟩,⟨(R u101 Z1903 101),Z5982,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u121 Z2981 121),(R (R Z7170 u54 54) u118 118),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z618,Z4326,Z618,Z618⟩,⟨(R u27 Z1363 27),(R Z5109 u78 78),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2249,Z6636,Z2249,Z2249⟩,⟨Z3251,(R Z7387 u46 46),Z3251,Z3251⟩⟩,⟨⟨Z809,(R Z4664 u112 112),Z809,Z809⟩,⟨Z1506,Z5351,Z1506,Z1506⟩,⟨(R u34 Z2557 34),(R Z6848 u40 40),(R u34 Z2557 34),(R u34 Z2557 34)⟩,⟨Z3456,(R (R Z7585 u54 54) u118 118),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3830,(R (R (R Z7837 u46 46) u54 54) u118 118),(R u65 Z127 65)⟩,⟨Z1034,(R (R Z4816 u8 8) u72 72),Z1034,Z1034⟩,⟨(R u38 (R u34 Z1723 34) 38),Z5606,(R u38 (R u34 Z1723 34) 38),(R u38 (R u34 Z1723 34) 38)⟩,⟨(R u120 Z2892 120),(R (R (R Z7028 u6 6) u54 54) u118 118),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨Z499,Z4104,Z499,Z499⟩,⟨Z1195,Z4943,Z1195,Z1195⟩,⟨Z2147,(R Z6054 u6 6),Z2147,Z2147⟩,⟨Z3076,Z7215,Z3076,Z3076⟩⟩,⟨⟨Z674,Z4400,Z674,Z674⟩,⟨(R u91 Z1391 91),(R Z5152 u78 78),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u101 Z2310 101),(R Z6722 u6 6),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3280,Z7437,Z3280,Z3280⟩⟩,⟨⟨Z894,(R (R Z4736 u8 8) u72 72),Z894,Z894⟩,⟨Z1528,Z5384,Z1528,Z1528⟩,⟨Z2626,(R Z6889 u6 6),Z2626,Z2626⟩,⟨Z3521,(R (R (R Z7664 u40 40) u54 54) u118 118),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z182,Z3875,Z182,Z182⟩,⟨Z1072,(R (R Z4848 u8 8) u72 72),Z1072,Z1072⟩,⟨(R Z1814 u103 103),Z5765,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u121 Z2933 121),Z7064,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u91 Z550 91),(R Z4156 u78 78),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1229,Z5023,Z1229,Z1229⟩,⟨Z2201,(R (R Z6158 u54 54) u118 118),Z2201,Z2201⟩,⟨(R u121 Z3142 121),(R Z7278 u46 46),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z755,Z4512,Z755,Z755⟩,⟨(R u91 Z1423 91),(R Z5180 u78 78),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2389,(R Z6756 u40 40),Z2389,Z2389⟩,⟨Z3321,(R (R (R Z7476 u46 46) u54 54) u118 118),Z3321,Z3321⟩⟩,⟨⟨Z923,(R (R (R Z4754 u8 8) u72 72) u78 78),Z923,Z923⟩,⟨(R u27 Z1558 27),Z5417,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2657,(R (R Z6926 u6 6) u46 46),Z2657,Z2657⟩,⟨Z3589,(R Z7712 u46 46),Z3589,Z3589⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28922 ok28922)
