import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s32015 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17249067261) (lf 129757136912476) (lf 57349)) (node (lf 1008911880453079192) (lf 878300895061114926) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 565315) (lf 9298276029010826690656) (lf 565315) (lf 565315)) (node (lf 128108474425509) (lf 120956614574106) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 110511187370119) (lf 3408175) (lf 110511187370119) (lf 110511187370119)) (node (lf 101716168319113) (lf 98966515908636) (lf 101716168319113) (lf 101716168319113)) (node (lf 1053962173398139018) (lf 7305793433487435923464) (lf 1053962173398139018) (lf 1053962173398139018)) (node (lf 7449960547) (lf 108862389141536) (lf 7449960547) (lf 7449960547))) (node (node (lf 10268893319) (lf 3342687) (lf 10268893319) (lf 10268893319)) (node (lf 1564857) (lf 17047289982) (lf 1564857) (lf 1564857)) (node (lf 122060220809366) (lf 122055186694156) (lf 122060220809366) (lf 122060220809366)) (node (lf 1007733) (lf 129754184122416) (lf 1007733) (lf 1007733))) (node (node (lf 14832607389) (lf 11678081070) (lf 14832607389) (lf 14832607389)) (node (lf 139100906021045) (lf 8265105201110486532124) (lf 139100906021045) (lf 139100906021045)) (node (lf 122610245099679) (lf 90169483231246) (lf 122610245099679) (lf 122610245099679)) (node (lf 70926889361469) (lf 127555160834096) (lf 70926889361469) (lf 70926889361469)))) (node (node (node (lf 1597575) (lf 3162371) (lf 9445777922907221852254) (lf 1597575)) (node (lf 125906229436579) (lf 109964250579008) (lf 125906229436579) (lf 125906229436579)) (node (lf 954873085387358340) (lf 8559919828922833928200) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 9003056068993060733092) (lf 8117414153830718210074) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 1269899) (lf 3391803) (lf 1269899) (lf 1269899)) (node (lf 4093943821) (lf 123155906297886) (lf 4093943821) (lf 4093943821)) (node (lf 16040714439) (lf 7231763265011608305676) (lf 16040714439) (lf 16040714439)) (node (lf 16980484325) (lf 9445732852826087604256) (lf 16980484325) (lf 16980484325))) (node (node (lf 10805780617) (lf 3539307) (lf 10805780617) (lf 10805780617)) (node (lf 8120639529) (lf 136354743648356) (lf 8120639529) (lf 8120639529)) (node (lf 14832853147) (lf 7305793435686459179020) (lf 14832853147) (lf 14832853147)) (node (lf 8121131061) (lf 129755526299716) (lf 8121131061) (lf 8121131061))) (node (node (lf 122606352326811) (lf 15301959780) (lf 122606352326811) (lf 122606352326811)) (node (lf 4228341807) (lf 1035937876062027806) (lf 4228341807) (lf 4228341807)) (node (lf 70925010313297) (lf 130851414065166) (lf 70925010313297) (lf 70925010313297)) (node (lf 141304224719037) (lf 108864268189756) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 11074084997) (lf 3162383) (lf 11074084997) (lf 11074084997)) (node (lf 15503532199) (lf 126457260564582) (lf 15503532199) (lf 15503532199)) (node (lf 8486466154191170060422) (lf 8117288043145546956808) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 131407143297191) (lf 8191345245313766752282) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1234031379621265427) (lf 3162439) (lf 1234031379621265427) (lf 1234031379621265427)) (node (lf 131403384938639) (lf 98967723868206) (lf 131403384938639) (lf 131403384938639)) (node (lf 1728595) (lf 8191048000041778364428) (lf 1728595) (lf 1728595)) (node (lf 17114718415) (lf 8117360116132747804708) (lf 17114718415) (lf 17114718415))) (node (node (lf 8043492070650799079562) (lf 3539315) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 138001528627387) (lf 8412471988117571960860) (lf 138001528627387) (lf 138001528627387)) (node (lf 12839492374438441861204) (lf 127552744914956) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 16443416757) (lf 1802332) (lf 16443416757) (lf 16443416757))) (node (node (lf 8191210140627843104910) (lf 1008913529116033048) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 9371810785588751483038) (lf 9372080988917983051816) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1013431976714698912) (lf 122055320911886) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 70927023726687) (lf 8117459212916736180292) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 9597689991) (lf 3277083) (lf 9597689991) (lf 9597689991)) (node (lf 57728186064937) (lf 1144037459110920203) (lf 57728186064937) (lf 57728186064937)) (node (lf 1044949476249747592) (lf 1114120) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16712016103) (lf 127554087092256) (lf 16712016103) (lf 16712016103))) (node (node (lf 12147957893) (lf 3391829) (lf 12147957893) (lf 12147957893)) (node (lf 12953460905) (lf 123157785346106) (lf 12953460905) (lf 12953460905)) (node (lf 121510330785989) (lf 6936714439023520940044) (lf 121510330785989) (lf 121510330785989)) (node (lf 17248919785) (lf 120957285662756) (lf 17248919785) (lf 17248919785))) (node (node (lf 88521223397517) (lf 3359103) (lf 88521223397517) (lf 88521223397517)) (node (lf 4094124061) (lf 9297996768450533867548) (lf 4094124061) (lf 4094124061)) (node (lf 69825498701911) (lf 84671925010446) (lf 69825498701911) (lf 69825498701911)) (node (lf 8523833403) (lf 140753058660456) (lf 8523833403) (lf 8523833403))) (node (node (lf 10625756967207516225560) (lf 1035913685531148316) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 141300197744817) (lf 9371954901322555981888) (lf 141300197744817) (lf 141300197744817)) (node (lf 59930162520133) (lf 8560009910810986151962) (lf 59930162520133) (lf 59930162520133)) (node (lf 1153061708313116862) (lf 130855172161606) (lf 1153061708313116862) (lf 1153061708313116862))))) (node (node (node (node (lf 155655) (lf 17249067201) (lf 129757271130206) (lf 155655)) (node (lf 15235080355) (lf 109964250480692) (lf 15235080355) (lf 15235080355)) (node (lf 1614019) (lf 9298194966416557129828) (lf 1614019) (lf 1614019)) (node (lf 130307766132933) (lf 130852219371546) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 110512261243017) (lf 3522863) (lf 110512261243017) (lf 110512261243017)) (node (lf 128104984289417) (lf 116558702215196) (lf 128104984289417) (lf 128104984289417)) (node (lf 5436465167) (lf 8117459179931387346952) (lf 5436465167) (lf 5436465167)) (node (lf 15906726115) (lf 9445669802431304302624) (lf 15906726115) (lf 15906726115))) (node (node (lf 10671546503) (lf 3539297) (lf 10671546503) (lf 10671546503)) (node (lf 1564823) (lf 136353669906516) (lf 1564823) (lf 1564823)) (node (lf 1794139) (lf 140746884644876) (lf 1794139) (lf 1794139)) (node (lf 1666398940121808978) (lf 1540156) (lf 1666398940121808978) (lf 1666398940121808978))) (node (node (lf 18144022454287) (lf 12483387450) (lf 18144022454287) (lf 18144022454287)) (node (lf 139101174472861) (lf 9371954881531346681884) (lf 139101174472861) (lf 139101174472861)) (node (lf 8265145767599913156766) (lf 8191093037137563779086) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 114852675792889672658288700) (lf 8191345257408394657840) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 1335443) (lf 3547567) (lf 1335443) (lf 1335443)) (node (lf 1026919682362613922) (lf 1026927930309902400) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 1630279) (lf 7231763262812585050120) (lf 1630279) (lf 1630279)) (node (lf 57731273482311) (lf 8781496940485470027802) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 9463480452) (lf 3522875) (lf 9463480452) (lf 9463480452)) (node (lf 1351139265865973796) (lf 95668786282536) (lf 1351139265865973796) (lf 1351139265865973796)) (node (lf 16040714383) (lf 8707502790911056789516) (lf 16040714383) (lf 16040714383)) (node (lf 61030076833839) (lf 107763145932836) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 828750302635278472) (lf 3309933) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12416622745) (lf 138555109113976) (lf 12416622745) (lf 12416622745)) (node (lf 14698569883) (lf 8560172032700990390284) (lf 14698569883) (lf 14698569883)) (node (lf 7852564565) (lf 120959567364166) (lf 7852564565) (lf 7852564565))) (node (node (lf 122606352326799) (lf 16644595832) (lf 122606352326799) (lf 122606352326799)) (node (lf 8523341871) (lf 7822257249148155150376) (lf 8523341871) (lf 8523341871)) (node (lf 12987084341976450695200) (lf 8560081961807954444302) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 139104664527069) (lf 120958896275516) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 13221601413) (lf 3293455) (lf 13221601413) (lf 13221601413)) (node (lf 15503581351) (lf 1008923977362178134) (lf 15503581351) (lf 15503581351)) (node (lf 110514274869385) (lf 7305649318299359805448) (lf 110514274869385) (lf 110514274869385)) (node (lf 1071984270166769830) (lf 90170691190816) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 10403111059) (lf 3342663) (lf 10403111059) (lf 10403111059)) (node (lf 1071953480082833550) (lf 125356003328046) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14430150867) (lf 6051252709085342334988) (lf 14430150867) (lf 14430150867)) (node (lf 140203773452463) (lf 8117414159328276348964) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1286173) (lf 3424633) (lf 1286173) (lf 1286173)) (node (lf 137451705696443) (lf 6862972507520915324956) (lf 137451705696443) (lf 137451705696443)) (node (lf 139103322218715) (lf 8191345237617185357836) (lf 139103322218715) (lf 139103322218715)) (node (lf 1693423836756607032) (lf 1949806) (lf 1693423836756607032) (lf 1693423836756607032))) (node (node (lf 18144022470681) (lf 1144021517937393688) (lf 18144022470681) (lf 18144022470681)) (node (lf 70922862567457) (lf 8265006135112823734324) (lf 70922862567457) (lf 70922862567457)) (node (lf 1153045214430625952) (lf 140747018862606) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 14093889002893577404510) (lf 129755526299716) (lf 14093889002893577404510) (lf 14093889002893577404510)))) (node (node (node (lf 10134610055) (lf 3211553) (lf 10134610055) (lf 10134610055)) (node (lf 89464347826474012186542088) (lf 1035953271707844708) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 647179) (lf 130851011411976) (lf 647179) (lf 647179)) (node (lf 16712016101) (lf 7674638256163890004000) (lf 16712016101) (lf 16712016101))) (node (node (lf 954848893111255172) (lf 3359063) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 1387172460663054372) (lf 139650460008506) (lf 1387172460663054372) (lf 1387172460663054372)) (node (lf 14832804037) (lf 90169349013516) (lf 14832804037) (lf 14832804037)) (node (lf 17248919729) (lf 130852890460196) (lf 17248919729) (lf 17248919729))) (node (node (lf 12684861595) (lf 3539327) (lf 12684861595) (lf 12684861595)) (node (lf 35738221977629) (lf 9371810766343270563868) (lf 35738221977629) (lf 35738221977629)) (node (lf 69825364451359) (lf 84671925010446) (lf 69825364451359) (lf 69825364451359)) (node (lf 16980599003) (lf 107763951239216) (lf 16980599003) (lf 16980599003))) (node (node (lf 123705863954589) (lf 1135014318951071772) (lf 123705863954589) (lf 123705863954589)) (node (lf 106115557105825) (lf 1035953272043389028) (lf 106115557105825) (lf 106115557105825)) (node (lf 59930430971941) (lf 7231862351899992031258) (lf 59930430971941) (lf 59930430971941)) (node (lf 70927023841377) (lf 8781713137456840015942) (lf 70927023841377) (lf 70927023841377))))) (node (node (node (node (lf 1106053) (lf 17249050849) (lf 130857453863016) (lf 1106053)) (node (lf 55528088969251) (lf 1144021519816441908) (lf 55528088969251) (lf 55528088969251)) (node (lf 1613893) (lf 9298276032309361573990) (lf 1613893) (lf 1613893)) (node (lf 128108474179749) (lf 96767358402586) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 7379454317793297612932) (lf 3473717) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 8560118009301034123400) (lf 136349911810076) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 7449862223) (lf 127552476479496) (lf 7449862223) (lf 7449862223)) (node (lf 1126030764565946594) (lf 129753110380576) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 1253401) (lf 3457381) (lf 1253401) (lf 1253401)) (node (lf 4362543157) (lf 136353804124246) (lf 4362543157) (lf 4362543157)) (node (lf 6241869851) (lf 8191147079233580695564) (lf 6241869851) (lf 6241869851)) (node (lf 2056419) (lf 129754989428796) (lf 2056419) (lf 2056419))) (node (node (lf 52228882915343) (lf 1638411) (lf 52228882915343) (lf 52228882915343)) (node (lf 1135012671898730652) (lf 9150620974244193681436) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 9371950412022486253726) (lf 103363622961166) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 141304224768237) (lf 8707863098672456384560) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 872488965) (lf 3227913) (lf 872488965) (lf 872488965)) (node (lf 1026919682362613892) (lf 1135014321366990912) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 127007486189767) (lf 84671522357256) (lf 127007486189767) (lf 127007486189767)) (node (lf 13208364209916567371814) (lf 8560172040397571784730) (lf 13208364209916567371814) (lf 13208364209916567371814))) (node (node (lf 9961593105863866925062) (lf 3440961) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 61026184060943) (lf 13423149096) (lf 61026184060943) (lf 61026184060943)) (node (lf 184724396580942) (lf 6051225687487578062860) (lf 184724396580942) (lf 184724396580942)) (node (lf 13503516619794991923246) (lf 120957285662756) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 85232590957988797898440714) (lf 3285391) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 16711688377) (lf 7895918118056491204636) (lf 16711688377) (lf 16711688377)) (node (lf 53332555817045) (lf 8707754992490189996044) (lf 53332555817045) (lf 53332555817045)) (node (lf 16712114405) (lf 140750776959046) (lf 16712114405) (lf 16712114405))) (node (node (lf 105014032031887) (lf 17047249022) (lf 105014032031887) (lf 105014032031887)) (node (lf 12953575583) (lf 1035937876733116456) (lf 12953575583) (lf 12953575583)) (node (lf 141302345490653) (lf 103363622961166) (lf 141302345490653) (lf 141302345490653)) (node (lf 9445872513900345131228) (lf 130854501072956) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1105927) (lf 3522835) (lf 1105927) (lf 1105927)) (node (lf 22542605918217) (lf 1144031966183538774) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107132035269) (lf 8191093033839028895752) (lf 128107132035269) (lf 128107132035269)) (node (lf 57731273498665) (lf 8191093047033168429088) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 12147957907) (lf 3342667) (lf 12147957907) (lf 12147957907)) (node (lf 3288719401) (lf 139649654702126) (lf 3288719401) (lf 3288719401)) (node (lf 14430134419) (lf 7231844329804901122060) (lf 14430134419) (lf 14430134419)) (node (lf 16040960209) (lf 8707745998485074772004) (lf 16040960209) (lf 16040960209))) (node (node (lf 33537051025421) (lf 3539321) (lf 33537051025421) (lf 33537051025421)) (node (lf 1548349) (lf 6862999529118679597084) (lf 1548349) (lf 1548349)) (node (lf 139103322218653) (lf 9445723834631716569100) (lf 139103322218653) (lf 139103322218653)) (node (lf 140754200461544) (lf 129757136912476) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 53330676293663) (lf 878297595318222876) (lf 53330676293663) (lf 53330676293663)) (node (lf 96718788228421268288241696) (lf 8486457139288823463994) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15772459235) (lf 9445804900524521013262) (lf 15772459235) (lf 15772459235)) (node (lf 141304358985951) (lf 8781641078763290329156) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 13356032135) (lf 3408169) (lf 13356032135) (lf 13356032135)) (node (lf 92919941079177) (lf 1144050657881211000) (lf 92919941079177) (lf 92919941079177)) (node (lf 1794255) (lf 8707655911099364409352) (lf 1794255) (lf 1794255)) (node (lf 136904835899561) (lf 103364830920736) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 954862087519273092) (lf 3539287) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 12685058213) (lf 136352327729216) (lf 12685058213) (lf 12685058213)) (node (lf 1761367) (lf 8707601870102859120652) (lf 1761367) (lf 1761367)) (node (lf 15638077617) (lf 9445732855025110859812) (lf 15638077617) (lf 15638077617))) (node (node (lf 10805813389) (lf 13087473688) (lf 10805813389) (lf 10805813389)) (node (lf 68723839311901) (lf 1026930676673052700) (lf 68723839311901) (lf 68723839311901)) (node (lf 105785658228184424664121374) (lf 87970459942926) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 17114816699) (lf 8781532981377116962864) (lf 17114816699) (lf 17114816699))) (node (node (lf 106113677893785) (lf 109964250300446) (lf 106113677893785) (lf 106113677893785)) (node (lf 141300197695665) (lf 8412724220483030745172) (lf 141300197695665) (lf 141300197695665)) (node (lf 59930162274341) (lf 8191093043734633545754) (lf 59930162274341) (lf 59930162274341)) (node (lf 70927023611969) (lf 129756331606096) (lf 70927023611969) (lf 70927023611969))))) (node (node (node (node (lf 1597573) (lf 17249018049) (lf 140753461313646) (lf 1597573)) (node (lf 55528894308389) (lf 1008913531397734458) (lf 55528894308389) (lf 55528894308389)) (node (lf 11953940565910645915652) (lf 7231754255613330292744) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 134705543946405) (lf 8781442897289941483546) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 122891) (lf 3424567) (lf 122891) (lf 122891)) (node (lf 7315267621) (lf 102265185058846) (lf 7315267621) (lf 7315267621)) (node (lf 14966989007) (lf 8781695088973470040072) (lf 14966989007) (lf 14966989007)) (node (lf 1639378441399517284) (lf 8560280130087163756576) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 10330428900450345598984) (lf 3424615) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 4362543145) (lf 136354475212896) (lf 4362543145) (lf 4362543145)) (node (lf 8255135771) (lf 103363488743436) (lf 8255135771) (lf 8255135771)) (node (lf 2007157) (lf 1605700) (lf 2007157) (lf 2007157))) (node (node (lf 86441664369572614550798358) (lf 14228676692) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 4362592315) (lf 9372080982320913285148) (lf 4362592315) (lf 4362592315)) (node (lf 53332690051105) (lf 120955809267726) (lf 53332690051105) (lf 53332690051105)) (node (lf 139105067180221) (lf 8117450201319434911804) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 4630618117) (lf 3244301) (lf 4630618117) (lf 4630618117)) (node (lf 6912598055) (lf 116561655914580) (lf 6912598055) (lf 6912598055)) (node (lf 127007083520135) (lf 84671522357256) (lf 127007083520135) (lf 127007083520135)) (node (lf 131407277777095) (lf 122056126218266) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 927828394254614662) (lf 3195205) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 11142328850567662002214) (lf 126455112319016) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 14027448521) (lf 7231817308207136849932) (lf 14027448521) (lf 14027448521)) (node (lf 17114718443) (lf 130852890460196) (lf 17114718443) (lf 17114718443))) (node (node (lf 120409073885339) (lf 3391859) (lf 120409073885339) (lf 120409073885339)) (node (lf 9150449853405299277976) (lf 9371657643955939688476) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 68725987057749) (lf 8191291194421656813580) (lf 68725987057749) (lf 68725987057749)) (node (lf 16980549845) (lf 127557308317776) (lf 16980549845) (lf 16980549845))) (node (node (lf 122608365592719) (lf 878304192119652376) (lf 122608365592719) (lf 122608365592719)) (node (lf 17114325179) (lf 9298194933431208296488) (lf 17114325179) (lf 17114325179)) (node (lf 141302345490593) (lf 107761669537806) (lf 141302345490593) (lf 141302345490593)) (node (lf 9335178535360133824700) (lf 8707854098070271393852) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 4764803079) (lf 3490073) (lf 4764803079) (lf 4764803079)) (node (lf 57727649128485) (lf 1117015862219309152) (lf 57727649128485) (lf 57727649128485)) (node (lf 1044949476249747652) (lf 103363220307976) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1621361843598311464) (lf 114359947362336) (lf 1621361843598311464) (lf 1621361843598311464))) (node (node (lf 14295670931) (lf 3260753) (lf 14295670931) (lf 14295670931)) (node (lf 1369129474381430824) (lf 138550545711156) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 51132995625029) (lf 8191075021639542636556) (lf 51132995625029) (lf 51132995625029)) (node (lf 16040927409) (lf 8560226089090658467876) (lf 16040927409) (lf 16040927409))) (node (node (lf 51129505521677) (lf 3391869) (lf 51129505521677) (lf 51129505521677)) (node (lf 68723839311931) (lf 8264979100320919928860) (lf 68723839311931) (lf 68723839311931)) (node (lf 1135030266232520860) (lf 8707908114877520871436) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 140754200363192) (lf 130856782774366) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 53330676293657) (lf 954870333855924252) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115691421873) (lf 9298185936127558189114) (lf 106115691421873) (lf 106115691421873)) (node (lf 15772442787) (lf 7231844337501482516506) (lf 15772442787) (lf 15772442787)) (node (lf 140203773386943) (lf 8781587036667273412678) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1188972292462395396) (lf 3522857) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 128104447402121) (lf 123155503644696) (lf 128104447402121) (lf 128104447402121)) (node (lf 1925315) (lf 8117414143935113560072) (lf 1925315) (lf 1925315)) (node (lf 136904835670185) (lf 8707709967489032486944) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 5838659603) (lf 3342685) (lf 5838659603) (lf 5838659603)) (node (lf 1098981675520925860) (lf 15302459492) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 122609976631495) (lf 107761535320076) (lf 122609976631495) (lf 122609976631495)) (node (lf 1071986469257216176) (lf 108863462883376) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 121506840682637) (lf 10604339230) (lf 121506840682637) (lf 121506840682637)) (node (lf 106115557187765) (lf 8412670146501176623132) (lf 106115557187765) (lf 106115557187765)) (node (lf 123710025162911) (lf 8117288046444081840142) (lf 123710025162911) (lf 123710025162911)) (node (lf 2072701) (lf 114361021104176) (lf 2072701) (lf 2072701))) (node (node (lf 864779649745649816) (lf 878297596123529256) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 9445602264933595545760) (lf 9150612004428334268512) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 107598382910851810972958756) (lf 107762474844186) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 70926620958785) (lf 8781650092559614853200) (lf 70926620958785) (lf 70926620958785)))))) (node (node (node (node (node (lf 90117) (lf 141304359002305) (lf 130856648556636) (lf 90117)) (node (lf 1008911880453062808) (lf 1008913530592428078) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 581699) (lf 9372063005305799114848) (lf 581699) (lf 581699)) (node (lf 130307497681093) (lf 122056126218266) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 92919001325701) (lf 3440943) (lf 92919001325701) (lf 92919001325701)) (node (lf 128104447385737) (lf 102265050841116) (lf 128104447385737) (lf 128104447385737)) (node (lf 5436465223) (lf 107761266884616) (lf 5436465223) (lf 5436465223)) (node (lf 8255299691) (lf 114359947362336) (lf 8255299691) (lf 8255299691))) (node (node (lf 14429659287) (lf 3440993) (lf 14429659287) (lf 14429659287)) (node (lf 1515687) (lf 123159530176596) (lf 1515687) (lf 1515687)) (node (lf 118211594469526) (lf 127552744914956) (lf 118211594469526) (lf 118211594469526)) (node (lf 958563) (lf 130853695766576) (lf 958563) (lf 958563))) (node (node (lf 121508719730829) (lf 13087653934) (lf 121508719730829) (lf 121508719730829)) (node (lf 139100906021021) (lf 9371909845535072895004) (lf 139100906021021) (lf 139100906021021)) (node (lf 140202699612319) (lf 6493992582353198022670) (lf 140202699612319) (lf 140202699612319)) (node (lf 68727329366109) (lf 129754184122416) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 1204363) (lf 3195139) (lf 8781713150650979549278) (lf 1204363)) (node (lf 125906229469349) (lf 963877535526600768) (lf 125906229469349) (lf 125906229469349)) (node (lf 1026930679425286276) (lf 78074452492296) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9003074083391570215076) (lf 8191201130125690634266) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1155085) (lf 3440955) (lf 1155085) (lf 1155085)) (node (lf 7315365925) (lf 136350046027806) (lf 7315365925) (lf 7315365925)) (node (lf 13893165199) (lf 78074720927756) (lf 13893165199) (lf 13893165199)) (node (lf 138554371817700) (lf 9445777888822361391136) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 12416458905) (lf 3178861) (lf 12416458905) (lf 12416458905)) (node (lf 8120639513) (lf 139653278580836) (lf 8120639513) (lf 8120639513)) (node (lf 14967070931) (lf 107761535320076) (lf 14967070931) (lf 14967070931)) (node (lf 8389566565) (lf 130855037943876) (lf 8389566565) (lf 8389566565))) (node (node (lf 88521357582479) (lf 15302418532) (lf 88521357582479) (lf 88521357582479)) (node (lf 4228341791) (lf 9150539910550412492830) (lf 4228341791) (lf 4228341791)) (node (lf 53332555735073) (lf 140747018862606) (lf 53332555735073) (lf 53332555735073)) (node (lf 141304224653533) (lf 8117459208518689669180) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 13221568645) (lf 3211535) (lf 13221568645) (lf 13221568645)) (node (lf 11745419427) (lf 136352864755832) (lf 11745419427) (lf 11745419427)) (node (lf 8486466157489704943750) (lf 90169080578056) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1071984270166999238) (lf 8560280126788628873242) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 1237139) (lf 3211591) (lf 1237139) (lf 1237139)) (node (lf 131404458745999) (lf 102266258800686) (lf 131404458745999) (lf 131404458745999)) (node (lf 5839167571) (lf 8559982881516640485388) (lf 5839167571) (lf 5839167571)) (node (lf 17114718383) (lf 8781442902787499622436) (lf 17114718383) (lf 17114718383))) (node (node (lf 8043618172539944263818) (lf 3252619) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 138001394393243) (lf 8486258964412544385052) (lf 138001394393243) (lf 138001394393243)) (node (lf 12839366271999406669852) (lf 129751768203276) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 2039929) (lf 1818718) (lf 2039929) (lf 2039929))) (node (node (lf 8191210140627843072142) (lf 1026927927625547800) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1581121) (lf 7084387492795500675124) (lf 1581121) (lf 1581121)) (node (lf 1153045214564941984) (lf 127552879132686) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 70927023726655) (lf 120959433146436) (lf 70927023726655) (lf 70927023726655)))) (node (node (node (lf 10134560903) (lf 3408159) (lf 10134560903) (lf 10134560903)) (node (lf 57727649128457) (lf 1144037459983581280) (lf 57727649128457) (lf 57727649128457)) (node (lf 1044949476249731208) (lf 120955406614536) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 15638257865) (lf 129753110380576) (lf 15638257865) (lf 15638257865))) (node (node (lf 14295670937) (lf 3424597) (lf 14295670937) (lf 14295670937)) (node (lf 105564995961000) (lf 125356808634426) (lf 105564995961000) (lf 105564995961000)) (node (lf 14832804051) (lf 7231862344203410636812) (lf 14832804051) (lf 14832804051)) (node (lf 15906709713) (lf 122056797306916) (lf 15906709713) (lf 15906709713))) (node (node (lf 103914654638235) (lf 3383707) (lf 103914654638235) (lf 103914654638235)) (node (lf 8389107771) (lf 8265006121918684200988) (lf 8389107771) (lf 8389107771)) (node (lf 53332690001951) (lf 6493947546356924235790) (lf 53332690001951) (lf 53332690001951)) (node (lf 8255266875) (lf 140753461313646) (lf 8255266875) (lf 8255266875))) (node (node (lf 10625756967207516209176) (lf 1116978478823964700) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 141300197744801) (lf 1008922878186094676) (lf 141300197744801) (lf 141300197744801)) (node (lf 55531981545509) (lf 8707583863400931000346) (lf 55531981545509) (lf 55531981545509)) (node (lf 1148555359906676926) (lf 140750776959046) (lf 1148555359906676926) (lf 1148555359906676926))))) (node (node (node (node (lf 548871) (lf 141304358772929) (lf 130856782774366) (lf 548871)) (node (lf 124255955353763) (lf 963877534721294388) (lf 124255955353763) (lf 124255955353763)) (node (lf 1630403) (lf 9371981942711529554020) (lf 1630403) (lf 1630403)) (node (lf 130307766132901) (lf 140747824168986) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 756688309476966532) (lf 3309873) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 128105521160329) (lf 123155772080156) (lf 128105521160329) (lf 128105521160329)) (node (lf 6375989319) (lf 8191246156226359771144) (lf 6375989319) (lf 6375989319)) (node (lf 16846266603) (lf 120957017227296) (lf 16846266603) (lf 16846266603))) (node (node (lf 14429708439) (lf 3375461) (lf 14429708439) (lf 14429708439)) (node (lf 1368215) (lf 138552693194836) (lf 1368215) (lf 1368215)) (node (lf 6376104027) (lf 7231916387398939181068) (lf 6376104027) (lf 6376104027)) (node (lf 2056437) (lf 120958896275516) (lf 2056437) (lf 2056437))) (node (node (lf 34636831121435) (lf 13087752250) (lf 34636831121435) (lf 34636831121435)) (node (lf 139100905971869) (lf 8486529180390187106332) (lf 139100905971869) (lf 139100905971869)) (node (lf 9371954918371161194654) (lf 8707601871202370748430) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 114852675792889672121417788) (lf 8560280138883256778800) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 1597587) (lf 3383707) (lf 1597587) (lf 1597587)) (node (lf 1026913085091496068) (lf 1116998270033264704) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 12027736550504854511682) (lf 8707502788712033533960) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 61029942616135) (lf 7305793443383040573466) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1171471) (lf 3350935) (lf 1171471) (lf 1171471)) (node (lf 1433647) (lf 98967321215016) (lf 1433647) (lf 1433647)) (node (lf 8781650092566125265038) (lf 8781289767206029213708) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 69826438324271) (lf 108862657576996) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 32437673631771) (lf 3162479) (lf 32437673631771) (lf 32437673631771)) (node (lf 16711622837) (lf 139654620758136) (lf 16711622837) (lf 16711622837)) (node (lf 16846119067) (lf 8707745985290935238668) (lf 16846119067) (lf 16846119067)) (node (lf 7852564533) (lf 122059079008326) (lf 7852564533) (lf 7852564533))) (node (node (lf 122608365609119) (lf 16912572540) (lf 122608365609119) (lf 122608365609119)) (node (lf 8523341855) (lf 9297996775047603634216) (lf 8523341855) (lf 8523341855)) (node (lf 12987084341976450596896) (lf 8707655914397899292686) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 139104664527037) (lf 122058407919676) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1351813) (lf 3326223) (lf 1351813) (lf 1351813)) (node (lf 15503515783) (lf 1026938375871692886) (lf 15503515783) (lf 15503515783)) (node (lf 128107132035271) (lf 7674584199774221926408) (lf 128107132035271) (lf 128107132035271)) (node (lf 1071983720075411622) (lf 6936714450018637217824) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 14161207443) (lf 3162443) (lf 14161207443) (lf 14161207443)) (node (lf 1071961176731410574) (lf 126455514972206) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14698586323) (lf 87970325725196) (lf 14698586323) (lf 14698586323)) (node (lf 9372022478413690945710) (lf 8560136017098110894116) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 18143888236557) (lf 3449251) (lf 18143888236557) (lf 18143888236557)) (node (lf 1126004373065261210) (lf 7822203199355556839452) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 139103053766813) (lf 8560280119092047478796) (lf 139103053766813) (lf 139103053766813)) (node (lf 1693419988130267192) (lf 2097280) (lf 1693419988130267192) (lf 1693419988130267192))) (node (node (lf 35736342749213) (lf 878288799225069596) (lf 35736342749213) (lf 35736342749213)) (node (lf 70922862469153) (lf 9298167918430513791028) (lf 70922862469153) (lf 70922862469153)) (node (lf 1859683) (lf 8781641049076476379150) (lf 1859683) (lf 1859683)) (node (lf 14093889002893577404478) (lf 130855037943876) (lf 14093889002893577404478) (lf 14093889002893577404478)))) (node (node (node (lf 11208351879) (lf 3277089) (lf 11208351879) (lf 11208351879)) (node (lf 89464347826477860678582280) (lf 1117018065000661092) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 876635) (lf 7231916385199915925512) (lf 876635) (lf 876635)) (node (lf 15638241481) (lf 96767761055776) (lf 15638241481) (lf 15638241481))) (node (node (lf 954862087519273106) (lf 3408215) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 103916265447589) (lf 13423345728) (lf 103916265447589) (lf 103916265447589)) (node (lf 16443482325) (lf 8117306059743079727116) (lf 16443482325) (lf 16443482325)) (node (lf 15906513073) (lf 140748495257636) (lf 15906513073) (lf 15906513073))) (node (node (lf 14832345243) (lf 3178881) (lf 14832345243) (lf 14832345243)) (node (lf 68723839311925) (lf 954873082634993692) (lf 68723839311925) (lf 68723839311925)) (node (lf 69825364418591) (lf 8191048001141289992206) (lf 69825364418591) (lf 69825364418591)) (node (lf 16980598971) (lf 8117450194722365145136) (lf 16980598971) (lf 16980598971))) (node (node (lf 106113677910169) (lf 1144000076588236828) (lf 106113677910169) (lf 106113677910169)) (node (lf 141300197728433) (lf 1117018065336205412) (lf 141300197728433) (lf 141300197728433)) (node (lf 64328477483077) (lf 7305649328194964455450) (lf 64328477483077) (lf 64328477483077)) (node (lf 70927023841345) (lf 120960238452816) (lf 70927023841345) (lf 70927023841345))))) (node (node (node (node (lf 1138821) (lf 17249050817) (lf 140753058660456) (lf 1138821)) (node (lf 6778298403) (lf 954865384912748602) (lf 6778298403) (lf 6778298403)) (node (lf 1459221260487139394) (lf 5682227753418909384712) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 134706081079493) (lf 8117360110635189665818) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 900812294652502150) (lf 3522869) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 8560118009301034107016) (lf 138548935098396) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 6375989263) (lf 129751499767816) (lf 6375989263) (lf 6375989263)) (node (lf 1941613) (lf 130852622024736) (lf 1941613) (lf 1941613))) (node (node (lf 18143619768329) (lf 3539301) (lf 18143619768329) (lf 18143619768329)) (node (lf 3825639465) (lf 139652339056726) (lf 3825639465) (lf 3825639465)) (node (lf 8255168603) (lf 8560081960708442816524) (lf 8255168603) (lf 8255168603)) (node (lf 2056403) (lf 130854501072956) (lf 2056403) (lf 2056403))) (node (node (lf 52228882882575) (lf 1638539) (lf 52228882882575) (lf 52228882882575)) (node (lf 1135011022429913244) (lf 9298194926834138529820) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 1843297) (lf 107761669537806) (lf 1843297) (lf 1843297)) (node (lf 141304224768221) (lf 8781650074967428808752) (lf 141304224768221) (lf 141304224768221)))) (node (node (node (lf 2483101701) (lf 3326217) (lf 2483101701) (lf 2483101701)) (node (lf 2751782947) (lf 1144019867797536832) (lf 2751782947) (lf 2751782947)) (node (lf 113812943986823) (lf 6936669400828223897608) (lf 113812943986823) (lf 113812943986823)) (node (lf 13208337187768711561254) (lf 108861986488346) (lf 13208337187768711561254) (lf 13208337187768711561254))) (node (node (lf 9961593105864873598986) (lf 3522881) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 61026049777679) (lf 116559507521576) (lf 61026049777679) (lf 61026049777679)) (node (lf 22549241934) (lf 84671790792716) (lf 22549241934) (lf 22549241934)) (node (lf 13503584176538449985582) (lf 122056797306916) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 87421711769747) (lf 3309935) (lf 87421711769747) (lf 87421711769747)) (node (lf 12416524441) (lf 8264852999531353325596) (lf 12416524441) (lf 12416524441)) (node (lf 68725987057755) (lf 8781541968785162420236) (lf 68725987057755) (lf 68725987057755)) (node (lf 16712114389) (lf 1704016) (lf 16712114389) (lf 16712114389))) (node (node (lf 122606218076303) (lf 878288798956634136) (lf 122606218076303) (lf 122606218076303)) (node (lf 17114341567) (lf 1117002670025932840) (lf 17114341567) (lf 17114341567)) (node (lf 123710025212065) (lf 8117414147233648443406) (lf 123710025212065) (lf 123710025212065)) (node (lf 9445872513900345131196) (lf 140750105870396) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1006706695) (lf 3375385) (lf 1006706695) (lf 1006706695)) (node (lf 26940786663433) (lf 1026943873429831776) (lf 26940786663433) (lf 26940786663433)) (node (lf 114912455598217) (lf 8560027915313891016712) (lf 114912455598217) (lf 114912455598217)) (node (lf 66527500754985) (lf 96767761055776) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 14295441555) (lf 3178833) (lf 14295441555) (lf 14295441555)) (node (lf 4362477615) (lf 102266661453876) (lf 4362477615) (lf 4362477615)) (node (lf 14698569875) (lf 7674566187574735667212) (lf 14698569875) (lf 14698569875)) (node (lf 16040960177) (lf 108862657576996) (lf 16040960177) (lf 16040960177))) (node (node (lf 51129237069837) (lf 3187075) (lf 51129237069837) (lf 51129237069837)) (node (lf 35738222026805) (lf 9297969746852769595420) (lf 35738222026805) (lf 35738222026805)) (node (lf 139103053717661) (lf 8560289126291302236172) (lf 139103053717661) (lf 139103053717661)) (node (lf 1153058410180968632) (lf 130856648556636) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 35736342732825) (lf 837755301926486044) (lf 35736342732825) (lf 35736342732825)) (node (lf 96718788228421268288176160) (lf 9150539925943575281722) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 15369789603) (lf 6051252716781923729434) (lf 15369789603) (lf 15369789603)) (node (lf 141304358887647) (lf 9445732872617296904260) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 7305658333200028598407) (lf 3424553) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 128104447402149) (lf 1144052853146370172) (lf 128104447402149) (lf 128104447402149)) (node (lf 1925327) (lf 7231970428395444469768) (lf 1925327) (lf 1925327)) (node (lf 16712016073) (lf 8117414157129253093408) (lf 16712016073) (lf 16712016073))) (node (node (lf 1237015) (lf 3178845) (lf 1237015) (lf 1237015)) (node (lf 134702859460773) (lf 138551351017536) (lf 134702859460773) (lf 134702859460773)) (node (lf 52232641372183) (lf 8781388846397831544844) (lf 52232641372183) (lf 52232641372183)) (node (lf 17248690353) (lf 8781695104366632828964) (lf 17248690353) (lf 17248690353))) (node (node (lf 12684894365) (lf 10470121500) (lf 12684894365) (lf 12684894365)) (node (lf 4094074909) (lf 1035937875927810076) (lf 4094074909) (lf 4094074909)) (node (lf 105785658228184424395685918) (lf 6493974567954688507918) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 16846250171) (lf 108863462883376) (lf 16846250171) (lf 16846250171))) (node (node (lf 123705863938201) (lf 963877533244899358) (lf 123705863938201) (lf 123705863938201)) (node (lf 141300197630113) (lf 8486511196778003169364) (lf 141300197630113) (lf 141300197630113)) (node (lf 64328208785445) (lf 8707601877799440515098) (lf 64328208785445) (lf 64328208785445)) (node (lf 70926889590881) (lf 140751448047696) (lf 70926889590881) (lf 70926889590881))))) (node (node (node (node (lf 1138823) (lf 141303956119745) (lf 9445732885811436437596) (lf 1138823)) (node (lf 6778429477) (lf 1135009370007896122) (lf 6778429477) (lf 6778429477)) (node (lf 125908377215173) (lf 76974940848136) (lf 125908377215173) (lf 125908377215173)) (node (lf 9003074085041039229124) (lf 7231970438291049119770) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 221195) (lf 3473719) (lf 221195) (lf 221195)) (node (lf 4094042125) (lf 13423067166) (lf 4094042125) (lf 4094042125)) (node (lf 16040730831) (lf 5903597691702104670220) (lf 16040730831) (lf 16040730831)) (node (lf 15906726117) (lf 8707854082677108604960) (lf 15906726117) (lf 15906726117))) (node (node (lf 10805780631) (lf 3457383) (lf 10805780631) (lf 10805780631)) (node (lf 4362543129) (lf 138553498501216) (lf 4362543129) (lf 4362543129)) (node (lf 14967087323) (lf 8117414146134136815628) (lf 14967087323) (lf 14967087323)) (node (lf 8389599349) (lf 120959433146436) (lf 8389599349) (lf 8389599349))) (node (node (lf 88521357615255) (lf 14362894422) (lf 88521357615255) (lf 88521357615255)) (node (lf 4362592303) (lf 7822176178857304195102) (lf 4362592303) (lf 4362592303)) (node (lf 70925010329681) (lf 122055320911886) (lf 70925010329681) (lf 70925010329681)) (node (lf 139105067049149) (lf 8191237177614407335996) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 4630814725) (lf 3260685) (lf 4630814725) (lf 4630814725)) (node (lf 11342766243) (lf 117661167542358) (lf 11342766243) (lf 11342766243)) (node (lf 127008023044231) (lf 8117261021547782684680) (lf 127008023044231) (lf 127008023044231)) (node (lf 131407277777063) (lf 127553684439066) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 927837190347636870) (lf 3227973) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 97318524477583) (lf 136350717116456) (lf 97318524477583) (lf 97318524477583)) (node (lf 15101206735) (lf 7674539165976971395084) (lf 15101206735) (lf 15101206735)) (node (lf 16040943791) (lf 140748495257636) (lf 16040943791) (lf 16040943791))) (node (node (lf 102815008776339) (lf 3424627) (lf 102815008776339) (lf 102815008776339)) (node (lf 1414197357364871227) (lf 6862945485923151052828) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 53332555767837) (lf 9445669791436188024844) (lf 53332555767837) (lf 53332555767837)) (node (lf 16980549813) (lf 129756331606096) (lf 16980549813) (lf 16980549813))) (node (node (lf 7010483411371519295630) (lf 878307490654584856) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 12819226783) (lf 9371981909726180720680) (lf 12819226783) (lf 12819226783)) (node (lf 123709890896033) (lf 8781532962685419290638) (lf 123709890896033) (lf 123709890896033)) (node (lf 9445872510601273245884) (lf 8781641074365243818044) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 4764852231) (lf 3522841) (lf 4764852231) (lf 4764852231)) (node (lf 31338833158153) (lf 1117015865977405536) (lf 31338833158153) (lf 31338833158153)) (node (lf 936859236700815496) (lf 107761266884616) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 15638257893) (lf 1310752) (lf 15638257893) (lf 15638257893))) (node (node (lf 10537345157) (lf 3293521) (lf 10537345157) (lf 10537345157)) (node (lf 106114751783081) (lf 105565599039546) (lf 106114751783081) (lf 106114751783081)) (node (lf 64327672045637) (lf 8560009903114404757516) (lf 64327672045637) (lf 64327672045637)) (node (lf 17248936145) (lf 8707800041680603316260) (lf 17248936145) (lf 17248936145))) (node (node (lf 51131384602653) (lf 3416479) (lf 51131384602653) (lf 51131384602653)) (node (lf 4094124085) (lf 8412553052910864777244) (lf 4094124085) (lf 4094124085)) (node (lf 1135028616763703452) (lf 8781695091172493295628) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 2056315) (lf 140752387571806) (lf 2056315) (lf 2056315))) (node (node (lf 10625756950164884652056) (lf 963877533110681628) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 106115691421857) (lf 9298194943326812946490) (lf 106115691421857) (lf 106115691421857)) (node (lf 8634112179769926238370) (lf 7674566195271317061658) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 1153061709118554334) (lf 120959567364166) (lf 1153061709118554334) (lf 1153061709118554334)))) (node (node (node (lf 1188972293469052934) (lf 3375405) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 101716705222821) (lf 86871887822876) (lf 101716705222821) (lf 101716705222821)) (node (lf 1925339) (lf 8191201120230085984264) (lf 1925339) (lf 1925339)) (node (lf 9150634525732254580904) (lf 107762877497376) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 5838725143) (lf 3162463) (lf 5838725143) (lf 5838725143)) (node (lf 516153) (lf 15436677222) (lf 516153) (lf 516153)) (node (lf 118211661586583) (lf 114358605185036) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153052362329948336) (lf 1441840) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 121508719763613) (lf 13087522846) (lf 121508719763613) (lf 121508719763613)) (node (lf 106115557187741) (lf 8486457122796149047324) (lf 106115557187741) (lf 106115557187741)) (node (lf 140202833862863) (lf 8191075022739054264334) (lf 140202833862863) (lf 140202833862863)) (node (lf 68727732019293) (lf 8117504237917893689392) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1008894837821505688) (lf 109964250382376) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 9445602264933595480224) (lf 9298185957018279116896) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 107598678076773038304034852) (lf 108861986488346) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 14167680482238421467232) (lf 9445732879214366670928) (lf 14167680482238421467232) (lf 14167680482238421467232)))))) (node (node (node (node (node (lf 155653) (lf 17249067257) (lf 140752253354076) (lf 155653)) (node (lf 11208532131) (lf 1026927929101942830) (lf 11208532131) (lf 11208532131)) (node (lf 680003) (lf 9372081019704308629600) (lf 680003) (lf 680003)) (node (lf 130307497681061) (lf 127553684439066) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 110511187370117) (lf 3457327) (lf 110511187370117) (lf 110511187370117)) (node (lf 101716705222793) (lf 105563585773596) (lf 101716705222793) (lf 101716705222793)) (node (lf 6376005711) (lf 8117450172732132589576) (lf 6376005711) (lf 6376005711)) (node (lf 13355992209000642732130) (lf 8117504229121800667168) (lf 13355992209000642732130) (lf 13355992209000642732130))) (node (node (lf 10671546515) (lf 3490145) (lf 10671546515) (lf 10671546515)) (node (lf 1515671) (lf 125358553464916) (lf 1515671) (lf 1515671)) (node (lf 122060220711062) (lf 129751768203276) (lf 122060220711062) (lf 122060220711062)) (node (lf 958547) (lf 107764756545596) (lf 958547) (lf 958547))) (node (node (lf 8117414157133615939724) (lf 12080734260) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 106115557138589) (lf 8412724189696705167388) (lf 106115557138589) (lf 106115557138589)) (node (lf 140202699579551) (lf 6936714440123032567822) (lf 140202699579551) (lf 140202699579551)) (node (lf 68726792364093) (lf 130853695766576) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 1335435) (lf 3318163) (lf 9445804944504986124382) (lf 1335435)) (node (lf 125906229436549) (lf 1008911878976176192) (lf 125906229436549) (lf 125906229436549)) (node (lf 8412670170696942895236) (lf 6493893499862860808200) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9003074085041038983332) (lf 8560136011600552755226) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1206980094170578948) (lf 3473723) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 7315169293) (lf 138549069316126) (lf 7315169293) (lf 7315169293)) (node (lf 16040845519) (lf 8190993956846249820172) (lf 16040845519) (lf 16040845519)) (node (lf 1957999) (lf 96768029491236) (lf 1957999) (lf 1957999))) (node (node (lf 12416393353) (lf 3195245) (lf 12416393353) (lf 12416393353)) (node (lf 12953526453) (lf 136354877866086) (lf 12953526453) (lf 12953526453)) (node (lf 16846151899) (lf 8117450174931155845132) (lf 16846151899) (lf 16846151899)) (node (lf 8389566549) (lf 114362497499206) (lf 8389566549) (lf 8389566549))) (node (node (lf 122606352326807) (lf 15436636262) (lf 122606352326807) (lf 122606352326807)) (node (lf 8523341883) (lf 8486466131094915432478) (lf 8523341883) (lf 8523341883)) (node (lf 70925010313249) (lf 96766553096206) (lf 70925010313249) (lf 70925010313249)) (node (lf 141304224653501) (lf 8781541995173441486908) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 1155205) (lf 3244303) (lf 1155205) (lf 1155205)) (node (lf 15503515811) (lf 136352865214584) (lf 15503515811) (lf 15503515811)) (node (lf 114912455614661) (lf 6936714436824497684488) (lf 114912455614661) (lf 114912455614661)) (node (lf 1071984270166999206) (lf 9445723842328297963546) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 1269907) (lf 3227975) (lf 1269907) (lf 1269907)) (node (lf 855780697969049742) (lf 13423198254) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 6107603027) (lf 8707556834106585333772) (lf 6107603027) (lf 6107603027)) (node (lf 131407411994799) (lf 7305757420083579682852) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 8043618171440365453450) (lf 3375481) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 138001528610971) (lf 9150341751067296202780) (lf 138001528610971) (lf 138001528610971)) (node (lf 12839492374438441861148) (lf 130851279847436) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 1693423836756607080) (lf 1900648) (lf 1693423836756607080) (lf 1693423836756607080))) (node (node (lf 8191210140077751713934) (lf 1035935126880305176) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 35738221944865) (lf 8264979113515059462196) (lf 35738221944865) (lf 35738221944865)) (node (lf 9445746397716005126304) (lf 129751902421006) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 69827243663455) (lf 122058944790596) (lf 69827243663455) (lf 69827243663455)))) (node (node (node (lf 11208302727) (lf 3440927) (lf 11208302727) (lf 11208302727)) (node (lf 57728185999369) (lf 1144037459110920259) (lf 57728185999369) (lf 57728185999369)) (node (lf 745551) (lf 122054918258696) (lf 745551) (lf 745551)) (node (lf 15638257833) (lf 130852622024736) (lf 15638257833) (lf 15638257833))) (node (node (lf 14295670941) (lf 3473749) (lf 14295670941) (lf 14295670941)) (node (lf 11363716799950966136868) (lf 136351925076026) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 14295916741) (lf 7305649320498383061004) (lf 14295916741) (lf 14295916741)) (node (lf 15906709681) (lf 127554355527716) (lf 15906709681) (lf 15906709681))) (node (node (lf 121506840682651) (lf 3408255) (lf 121506840682651) (lf 121506840682651)) (node (lf 68723570860061) (lf 9150449837458353291292) (lf 68723570860061) (lf 68723570860061)) (node (lf 69825498701855) (lf 6936669404126758780942) (lf 69825498701855) (lf 69825498701855)) (node (lf 17114833147) (lf 103365904662576) (lf 17114833147) (lf 17114833147))) (node (node (lf 88521357631641) (lf 1116999920441557020) (lf 88521357631641) (lf 88521357631641)) (node (lf 106115557171377) (lf 1135023667752697940) (lf 106115557171377) (lf 106115557171377)) (node (lf 64328745951333) (lf 90170288537626) (lf 64328745951333) (lf 64328745951333)) (node (lf 2105473) (lf 8781650087062056714310) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 548883) (lf 17249050873) (lf 140752387571806) (lf 548883)) (node (lf 1351717) (lf 1008913530995081268) (lf 1351717) (lf 1351717)) (node (lf 1728707) (lf 9298276031209849946212) (lf 1728707) (lf 1728707)) (node (lf 134705812644037) (lf 6936768489915630878746) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 900803497552822404) (lf 3375413) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 8560118009301034123428) (lf 125354795368476) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 7449731143) (lf 120955406614536) (lf 7449731143) (lf 7449731143)) (node (lf 16040943843) (lf 122056528871456) (lf 16040943843) (lf 16040943843))) (node (node (lf 14429642887) (lf 3391845) (lf 14429642887) (lf 14429642887)) (node (lf 104465954029718) (lf 123159664394326) (lf 104465954029718) (lf 104465954029718)) (node (lf 6241869907) (lf 96766418878476) (lf 6241869907) (lf 6241869907)) (node (lf 2007267) (lf 122058407919676) (lf 2007267) (lf 2007267))) (node (node (lf 52229017165851) (lf 12886040640) (lf 52229017165851) (lf 52229017165851)) (node (lf 864795044787683484) (lf 9150611967044938924060) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 9371954918371161129118) (lf 9445471634152094990350) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 114852565098911132447113276) (lf 8707854091473201627184) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1597603) (lf 3178761) (lf 1597603) (lf 1597603)) (node (lf 8412526037914533249156) (lf 1116999922857476160) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12027664488512300269574) (lf 5903651732698609958920) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 61029808365639) (lf 8117450182627737239578) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 9961448981879698046982) (lf 3375425) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 26941189316623) (lf 102265856147496) (lf 26941189316623) (lf 26941189316623)) (node (lf 1712209) (lf 9445372553860781031436) (lf 1712209) (lf 1712209)) (node (lf 69826438291503) (lf 114360215797796) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 50029859676187) (lf 3211631) (lf 50029859676187) (lf 50029859676187)) (node (lf 12953526441) (lf 139654889193596) (lf 12953526441) (lf 12953526441)) (node (lf 9224371956933029675162) (lf 9445615748240659480588) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 7852433461) (lf 127556637229126) (lf 7852433461) (lf 7852433461))) (node (node (lf 87421577519247) (lf 16913031292) (lf 87421577519247) (lf 87421577519247)) (node (lf 12953575611) (lf 954873083440300072) (lf 12953575611) (lf 12953575611)) (node (lf 12987084341976316379168) (lf 8781442890692871716878) (lf 12987084341976316379168) (lf 12987084341976316379168)) (node (lf 139104664395965) (lf 127555966140476) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1613957) (lf 3358995) (lf 1613957) (lf 1613957)) (node (lf 8486285992611741450374) (lf 1035945575126450262) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 114912455614601) (lf 90169080578056) (lf 114912455614601) (lf 114912455614601)) (node (lf 1908841) (lf 90170691190816) (lf 1908841) (lf 1908841))) (node (node (lf 14161240211) (lf 3195211) (lf 14161240211) (lf 14161240211)) (node (lf 8781505959783715618958) (lf 136351119769646) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14295916691) (lf 6493974566855176880140) (lf 14295916691) (lf 14295916691)) (node (lf 16040960233) (lf 8781496945983028166692) (lf 16040960233) (lf 16040960233))) (node (node (lf 33537319477275) (lf 3473785) (lf 33537319477275) (lf 33537319477275)) (node (lf 137451571470490) (lf 8412499009715336232988) (lf 137451571470490) (lf 137451571470490)) (node (lf 139103322218709) (lf 8707854071681992327180) (lf 139103322218709) (lf 139103322218709)) (node (lf 1693423836756508728) (lf 122060555403356) (lf 1693423836756508728) (lf 1693423836756508728))) (node (node (lf 53328528793629) (lf 756690508633669660) (lf 53328528793629) (lf 53328528793629)) (node (lf 96716463925156082222497824) (lf 8265006138411358617658) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 6913040483) (lf 9445723835731228196878) (lf 6913040483) (lf 6913040483)) (node (lf 14093889002893577273406) (lf 140750642741316) (lf 14093889002893577273406) (lf 14093889002893577273406)))) (node (node (node (lf 13355835527) (lf 3326241) (lf 13355835527) (lf 13355835527)) (node (lf 89464347826477860678565896) (lf 1135043454868357240) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 12175328519692063621130) (lf 96766150443016) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 15638241449) (lf 8117360113933724549152) (lf 15638241449) (lf 15638241449))) (node (node (lf 954862087250788484) (lf 3424599) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 12685090997) (lf 123158187999296) (lf 12685090997) (lf 12685090997)) (node (lf 16443416773) (lf 8191093036038052151308) (lf 16443416773) (lf 16443416773)) (node (lf 17248886993) (lf 8560280132286187012132) (lf 17248886993) (lf 17248886993))) (node (node (lf 103914386186381) (lf 3309953) (lf 103914386186381) (lf 103914386186381)) (node (lf 4362575901) (lf 963880281889751068) (lf 4362575901) (lf 4362575901)) (node (lf 105785658228184424664186958) (lf 8781343811501069385742) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 17114816747) (lf 8191237171017337569328) (lf 17114816747) (lf 17114816747))) (node (node (lf 123705863954585) (lf 1144021518205829148) (lf 123705863954585) (lf 123705863954585)) (node (lf 141300197728417) (lf 1117019164847833190) (lf 141300197728417) (lf 141300197728417)) (node (lf 57731139018789) (lf 90170288537626) (lf 57731139018789) (lf 57731139018789)) (node (lf 70927023808609) (lf 122059750096976) (lf 70927023808609) (lf 70927023808609))))) (node (node (node (node (lf 1204357) (lf 141304224555201) (lf 130857722298476) (lf 1204357)) (node (lf 3557105701) (lf 954870335869190202) (lf 3557105701) (lf 3557105701)) (node (lf 1459212463387459588) (lf 6051162634893771505672) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 134706081079461) (lf 8560081968405024210970) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 900812294652502148) (lf 3359031) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 4094042149) (lf 139648446742556) (lf 4094042149) (lf 4094042149)) (node (lf 7449731087) (lf 130851011411976) (lf 7449731087) (lf 7449731087)) (node (lf 7315742821) (lf 140748226822176) (lf 7315742821) (lf 7315742821))) (node (node (lf 31338296188937) (lf 3359079) (lf 31338296188937) (lf 31338296188937)) (node (lf 3825639449) (lf 125359358771296) (lf 3825639449) (lf 3825639449)) (node (lf 6376087579) (lf 7231970430594467725324) (lf 6376087579) (lf 6376087579)) (node (lf 1859795) (lf 108864805060676) (lf 1859795) (lf 1859795))) (node (node (lf 52231030431759) (lf 1638595) (lf 52231030431759) (lf 52231030431759)) (node (lf 1135012671898681500) (lf 9298275991627431346204) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 53332690051153) (lf 114358739402766) (lf 53332690051153) (lf 53332690051153)) (node (lf 141304224768189) (lf 8781695110963702595632) (lf 141304224768189) (lf 141304224768189)))) (node (node (node (lf 4630585349) (lf 3178765) (lf 4630585349) (lf 4630585349)) (node (lf 3154452519) (lf 1144019866924638272) (lf 3154452519) (lf 3154452519)) (node (lf 127008023060679) (lf 7231817306008113594376) (lf 127008023060679) (lf 127008023060679)) (node (lf 131407277777123) (lf 9445624763136495632410) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 113811198828687) (lf 3547567) (lf 113811198828687) (lf 113811198828687)) (node (lf 61027123585039) (lf 123156577386536) (lf 61027123585039) (lf 61027123585039)) (node (lf 184724396580942) (lf 6493947545257412608012) (lf 184724396580942) (lf 184724396580942)) (node (lf 13503584176538181550126) (lf 127554355527716) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 102815008792731) (lf 3482023) (lf 102815008792731) (lf 102815008792731)) (node (lf 16711622825) (lf 8412426952121298173980) (lf 16711622825) (lf 16711622825)) (node (lf 51133398294557) (lf 114358605185036) (lf 51133398294557) (lf 51133398294557)) (node (lf 16712114357) (lf 120960238452816) (lf 16712114357) (lf 16712114357))) (node (node (lf 122608365592731) (lf 878297595049787416) (lf 122608365592731) (lf 122608365592731)) (node (lf 12819325103) (lf 9150593959243499175976) (lf 12819325103) (lf 12819325103)) (node (lf 141302345490641) (lf 8560136005003482988558) (lf 141302345490641) (lf 141302345490641)) (node (lf 9445872513900345000124) (lf 8191345264005464424508) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1543577607) (lf 3408153) (lf 1543577607) (lf 1543577607)) (node (lf 57727112241161) (lf 1035951066443415563) (lf 57727112241161) (lf 57727112241161)) (node (lf 128106595131529) (lf 9445471630853560107016) (lf 128106595131529) (lf 128106595131529)) (node (lf 66527500738601) (lf 103364830920736) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 12147990675) (lf 3211601) (lf 12147990675) (lf 12147990675)) (node (lf 35737416622121) (lf 105565196386356) (lf 35737416622121) (lf 35737416622121)) (node (lf 8043744303020015894674) (lf 87970325725196) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 17248936169) (lf 9445624768634053771300) (lf 17248936169) (lf 17248936169))) (node (node (lf 51131384569883) (lf 3219847) (lf 51131384569883) (lf 51131384569883)) (node (lf 4362575931) (lf 900822190524940316) (lf 4362575931) (lf 4362575931)) (node (lf 1135030266232520916) (lf 8707863078881247084556) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 140754200461496) (lf 127558247841886) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 53328528777241) (lf 109961632899100) (lf 53328528777241) (lf 53328528777241)) (node (lf 96718788228421268019740704) (lf 9298167921729048674362) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 15772475619) (lf 87971265249306) (lf 15772475619) (lf 15772475619)) (node (lf 141304358756543) (lf 114362497499206) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 1122313) (lf 3457321) (lf 1122313) (lf 1122313)) (node (lf 97318121824393) (lf 1144052856904466556) (lf 97318121824393) (lf 97318121824393)) (node (lf 1695883) (lf 7305757404690416893960) (lf 1695883) (lf 1695883)) (node (lf 16712016041) (lf 8191201133424225517600) (lf 16712016041) (lf 16712016041))) (node (node (lf 2080579607) (lf 3195229) (lf 2080579607) (lf 2080579607)) (node (lf 16443220149) (lf 139650862661696) (lf 16443220149) (lf 16443220149)) (node (lf 1540282755446358038) (lf 96766418878476) (lf 1540282755446358038) (lf 1540282755446358038)) (node (lf 1153052362330144976) (lf 103365904662576) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 14832378013) (lf 10469531676) (lf 14832378013) (lf 14832378013)) (node (lf 8389107765) (lf 1117002669220626460) (lf 8389107765) (lf 8389107765)) (node (lf 140202833862875) (lf 6936696425724523053070) (lf 140202833862875) (lf 140202833862875)) (node (lf 16846119099) (lf 8117459201921619902512) (lf 16846119099) (lf 16846119099))) (node (node (lf 123708011454621) (lf 1144001176099864606) (lf 123708011454621) (lf 123708011454621)) (node (lf 7121298999747529801888) (lf 9298185950421209350228) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 107598678076773038304280644) (lf 96767358402586) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 70926889590849) (lf 8191345275000580702288) (lf 70926889590849) (lf 70926889590849))))) (node (node (node (node (lf 1204359) (lf 17248821441) (lf 8781695135152958406748) (lf 1204359)) (node (lf 99517145063587) (lf 1144016569262653498) (lf 99517145063587) (lf 99517145063587)) (node (lf 117111478853765) (lf 8117197971152999383048) (lf 117111478853765) (lf 117111478853765)) (node (lf 9003074085041039229092) (lf 7305757414586021543962) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 1155211) (lf 3522871) (lf 1155211) (lf 1155211)) (node (lf 7315365937) (lf 116558836432926) (lf 7315365937) (lf 7315365937)) (node (lf 14027448463) (lf 6051171644292049518604) (lf 14027448463) (lf 14027448463)) (node (lf 16980484331) (lf 8781641058972081029152) (lf 16980484331) (lf 16980484331))) (node (node (lf 10268893321) (lf 3539303) (lf 10268893321) (lf 10268893321)) (node (lf 8120705081) (lf 139653010145376) (lf 8120705081) (lf 8120705081)) (node (lf 14832853203) (lf 8191201122429109239820) (lf 14832853203) (lf 14832853203)) (node (lf 8121131109) (lf 122058944790596) (lf 8121131109) (lf 8121131109))) (node (node (lf 88521357615247) (lf 15033524320) (lf 88521357615247) (lf 88521357615247)) (node (lf 4362592287) (lf 7895963155152276619294) (lf 4362592287) (lf 4362592287)) (node (lf 53332689952801) (lf 127552879132686) (lf 53332689952801) (lf 53332689952801)) (node (lf 141304224719085) (lf 8560172059089269456956) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 9463472261) (lf 3293453) (lf 9463472261) (lf 9463472261)) (node (lf 11745435815) (lf 123158725681248) (lf 11745435815) (lf 11745435815)) (node (lf 7896134315035445444742) (lf 87970057289736) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 128108608413863) (lf 129752707727386) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 927837191354310794) (lf 3293509) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 105015240155279) (lf 138549740404776) (lf 105015240155279) (lf 105015240155279)) (node (lf 15101206729) (lf 84671790792716) (lf 15101206729) (lf 15101206729)) (node (lf 17114718439) (lf 7305703376888051138596) (lf 17114718439) (lf 17114718439))) (node (node (lf 120409073901723) (lf 3473779) (lf 120409073901723) (lf 120409073901723)) (node (lf 11585104751533025091610) (lf 900812294920142876) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 68725987057693) (lf 120955675049996) (lf 68725987057693) (lf 68725987057693)) (node (lf 16443547861) (lf 130855843250256) (lf 16443547861) (lf 16443547861))) (node (node (lf 8191075032088930599054) (lf 109964250251288) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 17114325167) (lf 9298275998224501112872) (lf 17114325167) (lf 17114325167)) (node (lf 141302345474209) (lf 8191246159524894654478) (lf 141302345474209) (lf 141302345474209)) (node (lf 2089087) (lf 8781695117560772362300) (lf 2089087) (lf 2089087)))) (node (node (node (lf 4764917767) (lf 3162395) (lf 4764917767) (lf 4764917767)) (node (lf 57727112224777) (lf 1135030260728823904) (lf 57727112224777) (lf 57727112224777)) (node (lf 8560226109437932765320) (lf 108860778528776) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 128108608659657) (lf 120957017227296) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 12147990681) (lf 3342673) (lf 12147990681) (lf 12147990681)) (node (lf 11879702697) (lf 13423296570) (lf 11879702697) (lf 11879702697)) (node (lf 1531287651155091538) (lf 8707583855704349605900) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 17248936113) (lf 8781587017975575740452) (lf 17248936113) (lf 17248936113))) (node (node (lf 51131384569869) (lf 3441021) (lf 51131384569869) (lf 51131384569869)) (node (lf 33539064504349) (lf 8486340029205837201436) (lf 33539064504349) (lf 33539064504349)) (node (lf 1135030266232471708) (lf 9445777877827245113356) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 8523849851) (lf 129757942218856) (lf 8523849851) (lf 8523849851))) (node (node (lf 87046201075363972919820312) (lf 1008892087766876188) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 141300197744829) (lf 9150593972437638709312) (lf 141300197744829) (lf 141300197744829)) (node (lf 1876069) (lf 87971265249306) (lf 1876069) (lf 1876069)) (node (lf 1153061709118554302) (lf 122059079008326) (lf 1153061709118554302) (lf 1153061709118554302)))) (node (node (node (lf 1188972293469052932) (lf 3391789) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 97318121808009) (lf 92369446043676) (lf 97318121808009) (lf 97318121808009)) (node (lf 1794187) (lf 8560136001704948105224) (lf 1794187) (lf 1794187)) (node (lf 1925227) (lf 8117450185926272122912) (lf 1925227) (lf 1925227))) (node (node (lf 10268893331) (lf 3277151) (lf 10268893331) (lf 10268893331)) (node (lf 516135) (lf 16644636792) (lf 516135) (lf 516135)) (node (lf 122609976533143) (lf 1146892) (lf 122609976533143) (lf 122609976533143)) (node (lf 1153052362061512880) (lf 120958090969136) (lf 1153052362061512880) (lf 1153052362061512880))) (node (node (lf 12684861581) (lf 11275427880) (lf 12684861581) (lf 12684861581)) (node (lf 139101174472891) (lf 9150539909450900865052) (lf 139101174472891) (lf 139101174472891)) (node (lf 140202833862815) (lf 8781370833098833657870) (lf 140202833862815) (lf 140202833862815)) (node (lf 70926889492573) (lf 120958090969136) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 8265006124671624773784) (lf 1008898684836642856) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 9445602264933327044768) (lf 9371972933313251541088) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 130307766132963) (lf 114359544709146) (lf 130307766132963) (lf 130307766132963)) (node (lf 14167680482238421270592) (lf 122060555403356) (lf 14167680482238421270592) (lf 14167680482238421270592)))))) (node (node (node (node (node (lf 548869) (lf 17249067233) (lf 127558247841886) (lf 548869)) (node (lf 15235063971) (lf 1035935128356700206) (lf 15235063971) (lf 15235063971)) (node (lf 811075) (lf 9150621013826612281444) (lf 811075) (lf 811075)) (node (lf 125909316706469) (lf 129752707727386) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 110512261111941) (lf 3506479) (lf 110512261111941) (lf 110512261111941)) (node (lf 128105521225897) (lf 13423050780) (lf 128105521225897) (lf 128105521225897)) (node (lf 7449747535) (lf 108860778528776) (lf 7449747535) (lf 7449747535)) (node (lf 16040960235) (lf 8191291205416773091360) (lf 16040960235) (lf 16040960235))) (node (node (lf 14429642899) (lf 3514795) (lf 14429642899) (lf 14429642899)) (node (lf 1564839) (lf 126458065109076) (lf 1564839) (lf 1564839)) (node (lf 999917328870719638) (lf 130851279847436) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 811091) (lf 108864268189756) (lf 811091) (lf 811091))) (node (node (lf 1302559) (lf 13087703092) (lf 1302559) (lf 1302559)) (node (lf 139101174472885) (lf 9298167905236374257692) (lf 139101174472885) (lf 139101174472885)) (node (lf 9371954918371161194702) (lf 90169483231246) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 114852675792889672658419772) (lf 140749300564016) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 1597579) (lf 3514795) (lf 1597579) (lf 1597579)) (node (lf 810740302977712260) (lf 1008913531800387648) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 1026937276495052932) (lf 6936615357632695353352) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1892455) (lf 8707709964190497603610) (lf 1892455) (lf 1892455))) (node (node (lf 85771370446980) (lf 3506491) (lf 85771370446980) (lf 85771370446980)) (node (lf 7315365901) (lf 139648580960286) (lf 7315365901) (lf 7315365901)) (node (lf 14966972559) (lf 8559928838321111941132) (lf 14966972559) (lf 14966972559)) (node (lf 69826438324327) (lf 103365099356196) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 101715631349897) (lf 3244397) (lf 101715631349897) (lf 101715631349897)) (node (lf 12416622761) (lf 138553901154406) (lf 12416622761) (lf 12416622761)) (node (lf 14967070875) (lf 8191237151226128269324) (lf 14967070875) (lf 14967070875)) (node (lf 8389566517) (lf 1622086) (lf 8389566517) (lf 8389566517))) (node (node (lf 105014166282383) (lf 16644137080) (lf 105014166282383) (lf 105014166282383)) (node (lf 4228243487) (lf 900822191330246696) (lf 4228243487) (lf 4228243487)) (node (lf 70925010214945) (lf 8117360104038119899150) (lf 70925010214945) (lf 70925010214945)) (node (lf 141304224522429) (lf 114361826410556) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 11074117765) (lf 3260687) (lf 11074117765) (lf 11074117765)) (node (lf 11745419399) (lf 138551888470140) (lf 11745419399) (lf 11745419399)) (node (lf 128106595147973) (lf 7231862342004387381256) (lf 128106595147973) (lf 128106595147973)) (node (lf 1044962122311188646) (lf 8560289133987883630618) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 1728659) (lf 3293511) (lf 1728659) (lf 1728659)) (node (lf 1071961176731410598) (lf 123156980039726) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 5839151123) (lf 9445426597056309575692) (lf 5839151123) (lf 5839151123)) (node (lf 140203773485231) (lf 103365099356196) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 8043618172539877081226) (lf 3408249) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 104466222637210) (lf 9297915703657241051164) (lf 104466222637210) (lf 104466222637210)) (node (lf 12839492374438441811996) (lf 140746884644876) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 13872528070710125199416) (lf 1933420) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 1318945) (lf 1116999920173121560) (lf 1318945) (lf 1318945)) (node (lf 70922862567473) (lf 9297996781644673400884) (lf 70922862567473) (lf 70922862567473)) (node (lf 1153045214564843680) (lf 130851414065166) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 69826438225983) (lf 127556503011396) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 13355786375) (lf 3490079) (lf 13355786375) (lf 13355786375)) (node (lf 89464347826477860678582308) (lf 1144037463741677664) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 876623) (lf 127552476479496) (lf 876623) (lf 876623)) (node (lf 128108608430249) (lf 140748226822176) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 810733705035399300) (lf 3490133) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 1387172460931514421) (lf 138550948364346) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 134705007206597) (lf 7674584201973245181964) (lf 134705007206597) (lf 134705007206597)) (node (lf 17248919761) (lf 129753378816036) (lf 17248919761) (lf 17248919761))) (node (node (lf 10537361549) (lf 3441023) (lf 10537361549) (lf 10537361549)) (node (lf 4362575925) (lf 9298023790048298139676) (lf 4362575925) (lf 4362575925)) (node (lf 69825364451415) (lf 7231817309306648477710) (lf 69825364451415) (lf 69825364451415)) (node (lf 16980599019) (lf 7305793455477668479024) (lf 16980599019) (lf 16980599019))) (node (node (lf 106113677910173) (lf 1134992877333479452) (lf 106113677910173) (lf 106113677910173)) (node (lf 106115557171361) (lf 1135030264822464608) (lf 106115557171361) (lf 106115557171361)) (node (lf 59930430971973) (lf 6936714446720102334490) (lf 59930430971973) (lf 59930430971973)) (node (lf 70927023841401) (lf 9445732873716808532038) (lf 70927023841401) (lf 70927023841401))))) (node (node (node (node (lf 77978150488493595035746308) (lf 141304224751809) (lf 129757942218856) (lf 77978150488493595035746308)) (node (lf 2751766563) (lf 1135006071473012788) (lf 2751766563) (lf 2751766563)) (node (lf 1859779) (lf 9372063007504822370404) (lf 1859779) (lf 1859779)) (node (lf 134705812644005) (lf 7231916395095520575514) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 900812293645844612) (lf 3391797) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 8560081976655523119240) (lf 126454307012636) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 5302181903) (lf 122054918258696) (lf 5302181903) (lf 5302181903)) (node (lf 16846282987) (lf 127554087092256) (lf 16846282987) (lf 16846282987))) (node (node (lf 7895918115861830975622) (lf 3424613) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1515577) (lf 126458199326806) (lf 1515577) (lf 1515577)) (node (lf 8255152219) (lf 8117360102938608271372) (lf 8255152219) (lf 8255152219)) (node (lf 2007251) (lf 127555966140476) (lf 2007251) (lf 2007251))) (node (node (lf 52229017165839) (lf 13087801408) (lf 52229017165839) (lf 52229017165839)) (node (lf 1135012671898730676) (lf 9298185919634883772444) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 9371954918370892693662) (lf 96766553096206) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 114852675792886373586534460) (lf 8781641067768174051376) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 7158066364012550996100) (lf 3211529) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1026919682161262724) (lf 1135012668542779456) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12027736546106338197510) (lf 6051225685288554807304) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 61029808136231) (lf 8191237158922709663770) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 9961593097067773902854) (lf 3408193) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 61027123601455) (lf 105564391079976) (lf 61027123601455) (lf 61027123601455)) (node (lf 184724396580942) (lf 5903651734897633214476) (lf 184724396580942) (lf 184724396580942)) (node (lf 13503584176538450182222) (lf 1343524) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 85232590831888008332066826) (lf 3260783) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953526425) (lf 8264898033328603856920) (lf 12953526425) (lf 12953526425)) (node (lf 1810525) (lf 108861046964236) (lf 1810525) (lf 1810525)) (node (lf 16980582645) (lf 130855172161606) (lf 16980582645) (lf 16980582645))) (node (node (lf 122606218076311) (lf 17046790270) (lf 122606218076311) (lf 122606218076311)) (node (lf 12953575599) (lf 1026930677478359080) (lf 12953575599) (lf 12953575599)) (node (lf 123710025212113) (lf 7231970431693979353102) (lf 123710025212113) (lf 123710025212113)) (node (lf 139104127525053) (lf 129754989428796) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 13221798021) (lf 3391763) (lf 13221798021) (lf 13221798021)) (node (lf 1384489) (lf 1117010368419266646) (lf 1384489) (lf 1384489)) (node (lf 128106595147913) (lf 8117306057544056471560) (lf 128106595147913) (lf 128106595147913)) (node (lf 66527500755045) (lf 8117306070738196004896) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 10537345171) (lf 3244363) (lf 10537345171) (lf 10537345171)) (node (lf 1450033) (lf 138550143057966) (lf 1450033) (lf 1450033)) (node (lf 14698602707) (lf 6936696424625011425292) (lf 14698602707) (lf 14698602707)) (node (lf 17248936173) (lf 107763145932836) (lf 17248936173) (lf 17248936173))) (node (node (lf 51129505521691) (lf 3506553) (lf 51129505521691) (lf 51129505521691)) (node (lf 137451705688218) (lf 9297942725255005323292) (lf 137451705688218) (lf 137451705688218)) (node (lf 123709890928797) (lf 8781641047976964751372) (lf 123709890928797) (lf 123709890928797)) (node (lf 141303956185273) (lf 127558113624156) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 35736342749209) (lf 878294296783290396) (lf 35736342749209) (lf 35736342749209)) (node (lf 96718788228421268288241712) (lf 1035937877941076026) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 15504023779) (lf 8781650056275731136526) (lf 15504023779) (lf 15504023779)) (node (lf 14093884496544365527102) (lf 8560280149878373056580) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 13355901063) (lf 3375401) (lf 13355901063) (lf 13355901063)) (node (lf 97318121824421) (lf 1144050654123114616) (lf 97318121824421) (lf 97318121824421)) (node (lf 1695939) (lf 8117360100739585015816) (lf 1695939) (lf 1695939)) (node (lf 136904835899593) (lf 8560081971703559094304) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 954862087519223940) (lf 3473751) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 12416622757) (lf 125357211287616) (lf 12416622757) (lf 12416622757)) (node (lf 1098999269653364932) (lf 8560027917512914272268) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 17248886961) (lf 8707854084876131860516) (lf 17248886961) (lf 17248886961))) (node (node (lf 121508719730843) (lf 10201686040) (lf 121508719730843) (lf 121508719730843)) (node (lf 8389140541) (lf 1008916278163537948) (lf 8389140541) (lf 8389140541)) (node (lf 105784551419033653416149022) (lf 6051252710184853962766) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 17114816731) (lf 8560172052492199690288) (lf 17114816731) (lf 17114816731))) (node (node (lf 123708011454623) (lf 837756401438113822) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115288670369) (lf 1144050658216755320) (lf 106115288670369) (lf 106115288670369)) (node (lf 64328745918533) (lf 8117306067439661121562) (lf 64328745918533) (lf 64328745918533)) (node (lf 70927023808577) (lf 127557308317776) (lf 70927023808577) (lf 70927023808577))))) (node (node (node (node (lf 1335429) (lf 17249018081) (lf 140753327095916) (lf 1335429)) (node (lf 6778331173) (lf 963877535123947578) (lf 6778331173) (lf 6778331173)) (node (lf 1459221259480481796) (lf 6936606350433440595976) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 130307497435301) (lf 8707655920994969059354) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 106507) (lf 3408183) (lf 106507) (lf 106507)) (node (lf 3288637453) (lf 92369580261406) (lf 3288637453) (lf 3288637453)) (node (lf 14027448519) (lf 8560280116893024223240) (lf 14027448519) (lf 14027448519)) (node (lf 8389501029) (lf 8191345248612301635616) (lf 8389501029) (lf 8389501029))) (node (node (lf 1261038684137005078) (lf 3408231) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 8120639541) (lf 126458870415456) (lf 8120639541) (lf 8120639541)) (node (lf 6107586587) (lf 7305757406889440149516) (lf 6107586587) (lf 6107586587)) (node (lf 137455329886418) (lf 114362363281476) (lf 137455329886418) (lf 137455329886418))) (node (node (lf 86440483642843358226989070) (lf 14228217940) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 1564735) (lf 9372062967922403770396) (lf 1564735) (lf 1564735)) (node (lf 70925010329693) (lf 1163278) (lf 70925010329693) (lf 70925010329693)) (node (lf 139105067180253) (lf 107764756545596) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 2483134469) (lf 3195149) (lf 2483134469) (lf 2483134469)) (node (lf 6912548903) (lf 1144021520621748288) (lf 6912548903) (lf 6912548903)) (node (lf 118210990497927) (lf 7305604282303086018568) (lf 118210990497927) (lf 118210990497927)) (node (lf 128108608643271) (lf 120956614574106) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 783713206178758790) (lf 3178821) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 11142112670088899641358) (lf 125355600674856) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 22549364817) (lf 6936669403027247153164) (lf 22549364817) (lf 22549364817)) (node (lf 16040943847) (lf 129753378816036) (lf 16040943847) (lf 16040943847))) (node (node (lf 120407194837147) (lf 3359091) (lf 120407194837147) (lf 120407194837147)) (node (lf 16711622809) (lf 9297870667660967264284) (lf 16711622809) (lf 16711622809)) (node (lf 68725718605853) (lf 8117504218126684389388) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980549861) (lf 122059750096976) (lf 16980549861) (lf 16980549861))) (node (node (lf 122606218043535) (lf 878300893584719896) (lf 122606218043535) (lf 122606218043535)) (node (lf 12819325087) (lf 9298167911833444024360) (lf 12819325087) (lf 12819325087)) (node (lf 123710025113761) (lf 8781496933888400261134) (lf 123710025113761) (lf 123710025113761)) (node (lf 9445872513899808129212) (lf 8560280145480326545468) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 2617319431) (lf 3424537) (lf 2617319431) (lf 2617319431)) (node (lf 26940786647049) (lf 1035951072684589152) (lf 26940786647049) (lf 26940786647049)) (node (lf 128107132035209) (lf 96766150443016) (lf 128107132035209) (lf 128107132035209)) (node (lf 1621353597059760168) (lf 108862389141536) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 14295474323) (lf 3244369) (lf 14295474323) (lf 14295474323)) (node (lf 4362477609) (lf 123157382692916) (lf 4362477609) (lf 4362477609)) (node (lf 1744981) (lf 8117288045344570212364) (lf 1744981) (lf 1744981)) (node (lf 16040927441) (lf 8117504231320823922724) (lf 16040927441) (lf 16040927441))) (node (node (lf 33537319477261) (lf 3375485) (lf 33537319477261) (lf 33537319477261)) (node (lf 35738222026781) (lf 7822257242551085383708) (lf 35738222026781) (lf 35738222026781)) (node (lf 1008927827197329564) (lf 9445732841830971326476) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 136905574121656) (lf 129757271130206) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 53330676293661) (lf 109964250284060) (lf 53330676293661) (lf 53330676293661)) (node (lf 96718788228420168508112928) (lf 8486529196882861523002) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 15504007331) (lf 6936696432321592819738) (lf 15504007331) (lf 15504007331)) (node (lf 140204578824415) (lf 8191291226307494019142) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 1188963496369373188) (lf 3506473) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 128104984289447) (lf 95667712540696) (lf 128104984289447) (lf 128104984289447)) (node (lf 1794243) (lf 103363220307976) (lf 1794243) (lf 1794243)) (node (lf 15638012073) (lf 8560136014899087638560) (lf 15638012073) (lf 15638012073))) (node (node (lf 5838675991) (lf 3277149) (lf 5838675991) (lf 5838675991)) (node (lf 16443154597) (lf 15034024032) (lf 16443154597) (lf 16443154597)) (node (lf 1540278906820018198) (lf 103363488743436) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 1153052362330144944) (lf 107763951239216) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 103914654638221) (lf 13087506460) (lf 103914654638221) (lf 103914654638221)) (node (lf 8389107741) (lf 1135017067730141212) (lf 8389107741) (lf 8389107741)) (node (lf 140202833862871) (lf 87970459942926) (lf 140202833862871) (lf 140202833862871)) (node (lf 9372081034554964132026) (lf 8781541988576371720240) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 123708011454617) (lf 1144021518340046878) (lf 123708011454617) (lf 123708011454617)) (node (lf 9445602264933595545776) (lf 9298276022413756923988) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 107598678076773038304280612) (lf 103364428267546) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 70926889394241) (lf 9445723872015111913552) (lf 70926889394241) (lf 70926889394241))))) (node (node (node (node (lf 1335431) (lf 9482770506747171569856) (lf 9445777921807710224476) (lf 1335431)) (node (lf 125905424130211) (lf 1144021520219095098) (lf 125905424130211) (lf 125905424130211)) (node (lf 1026937276696404162) (lf 8190984947447971807240) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 8707908163813707907236) (lf 103364428267546) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 1171595) (lf 3359035) (lf 1171595) (lf 1171595)) (node (lf 7315267597) (lf 117658348077086) (lf 7315267597) (lf 7315267597)) (node (lf 14966972615) (lf 6936615359831718608908) (lf 14966972615) (lf 14966972615)) (node (lf 139104127639781) (lf 9445723845626832846880) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 88520954929289) (lf 3309929) (lf 88520954929289) (lf 88520954929289)) (node (lf 3825541145) (lf 126459138850916) (lf 3825541145) (lf 3825541145)) (node (lf 16846135515) (lf 8560136003903971360780) (lf 16846135515) (lf 16846135515)) (node (lf 8121131093) (lf 127556503011396) (lf 8121131093) (lf 8121131093))) (node (node (lf 105014166282395) (lf 15033983072) (lf 105014166282395) (lf 105014166282395)) (node (lf 8523358271) (lf 900822190659158046) (lf 8523358271) (lf 8523358271)) (node (lf 70925010329633) (lf 129751902421006) (lf 70925010329633) (lf 70925010329633)) (node (lf 141304224719069) (lf 8781532987974186729532) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 1122437) (lf 3326221) (lf 1122437) (lf 1122437)) (node (lf 11342766215) (lf 125357748936804) (lf 11342766215) (lf 11342766215)) (node (lf 8486430125394151096454) (lf 6936696422425988169736) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407143526599) (lf 140747824168986) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 7600842271574514024582) (lf 3342661) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 131403519221903) (lf 139649252048936) (lf 131403519221903) (lf 131403519221903)) (node (lf 123159329751240) (lf 8117261023746805940236) (lf 123159329751240) (lf 123159329751240)) (node (lf 16040911023) (lf 96768029491236) (lf 16040911023) (lf 16040911023))) (node (node (lf 6862900449933387776138) (lf 3506547) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 105016045559963) (lf 7822176177757792567324) (lf 105016045559963) (lf 105016045559963)) (node (lf 68725718556701) (lf 122055186694156) (lf 68725718556701) (lf 68725718556701)) (node (lf 16443547829) (lf 140751448047696) (lf 16443547829) (lf 16443547829))) (node (node (lf 8191210140627843104918) (lf 963877532842246168) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 17114325151) (lf 9372062974519473537064) (lf 17114325151) (lf 17114325151)) (node (lf 1153045214564942032) (lf 120955809267726) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 70927023824991) (lf 108864805060676) (lf 70927023824991) (lf 70927023824991)))) (node (node (node (lf 4765048839) (lf 3195163) (lf 4765048839) (lf 4765048839)) (node (lf 31339370061833) (lf 1135030264486920288) (lf 31339370061833) (lf 31339370061833)) (node (lf 1044945627757707400) (lf 114358336749576) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 128108608659625) (lf 122056528871456) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 14295474329) (lf 3375445) (lf 14295474329) (lf 14295474329)) (node (lf 12953460911) (lf 116560715481146) (lf 12953460911) (lf 12953460911)) (node (lf 1531287651155091524) (lf 90169349013516) (lf 1531287651155091524) (lf 1531287651155091524)) (node (lf 16040730801) (lf 9445669804630327558180) (lf 16040730801) (lf 16040730801))) (node (node (lf 10805813403) (lf 3539325) (lf 10805813403) (lf 10805813403)) (node (lf 68723570860085) (lf 9150422815860589019164) (lf 68723570860085) (lf 68723570860085)) (node (lf 1826911) (lf 6051225688587089690638) (lf 1826911) (lf 1826911)) (node (lf 8389615675) (lf 130857453863016) (lf 8389615675) (lf 8389615675))) (node (node (lf 10625756967207516225564) (lf 1008913529384468508) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 106115691323553) (lf 9298167925027583557696) (lf 106115691323553) (lf 106115691323553)) (node (lf 57731139264581) (lf 8117288053041151606810) (lf 57731139264581) (lf 57731139264581)) (node (lf 1153061709118423230) (lf 129755660517446) (lf 1153061709118423230) (lf 1153061709118423230)))) (node (node (node (lf 92919001325703) (lf 3440941) (lf 92919001325703) (lf 92919001325703)) (node (lf 128104984289445) (lf 95667980976156) (lf 128104984289445) (lf 128104984289445)) (node (lf 1925259) (lf 8781496930589865377800) (lf 1925259) (lf 1925259)) (node (lf 7449976939) (lf 8191237162221244547104) (lf 7449976939) (lf 7449976939))) (node (node (lf 10671562903) (lf 3318163) (lf 10671562903) (lf 10671562903)) (node (lf 1396149973103722518) (lf 16913072252) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 122060220809414) (lf 120955675049996) (lf 122060220809414) (lf 122060220809414)) (node (lf 1153051262549885104) (lf 127555160834096) (lf 1153051262549885104) (lf 1153051262549885104))) (node (node (lf 14832345229) (lf 13087604776) (lf 14832345229) (lf 14832345229)) (node (lf 103916399665309) (lf 9298113862040845713436) (lf 103916399665309) (lf 103916399665309)) (node (lf 140202699612375) (lf 9445453619753585475598) (lf 140202699612375) (lf 140202699612375)) (node (lf 70926889492541) (lf 122057602613296) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 1008911880453079196) (lf 1008913530189774888) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 9445602263833815416992) (lf 9371981940512506298464) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 128108474425541) (lf 1261594) (lf 128108474425541) (lf 128108474425541)) (node (lf 14167680481138641207360) (lf 127558113624156) (lf 14167680481138641207360) (lf 14167680481138641207360)))))))
set_option maxRecDepth 524288 in
private def p32015 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x29a8b2c1250619458e090808ca2c3048c186515f80c241f242ec773069120fe455883e88d30484074446588d211940a5885c90d724c4435515d8b4e3cc28adc857110523d64aa88f49133226417f51598a46140a8abc51b0b19455628d85b10b19454e39c87b2a29302748a4515182b615128a7c0a1229b03143dd514b813e452603080b8a28f027c0bc80a6923f247c20b514582f6080a8a1c03100f121864988860a283168c80151118b4639ea3cac7950f421c5a494c067089210fa42ec9231252254c47f885d107a444289fcffd0b463a3289ec5a11f99222e47f888aa27706a42c4510d8072443289cc40b20660c3421f8441047611d424f802f09a2140289bc04d09d2108289ac1a3034e0c32899c237204d43262d184b6a17f23fc494458f809e1092199c3330251162e2c784710b1529ce239847b0b1129b63b788070aea1f6a35cc6c10d72120252cc1070a0128ce1dc90c8945f0cd41484a2b94da28ac51787e7146528ae3f787f514e5210642089531059070651581c1217e2962666cccd02a639b2898c30506020712897d0f3134d44b62d9855891a32344236512b91722352894c4b1224f20fc45588dca24b0edc1a34831928620c2891c9a70fe626724eec9dd13c5447e19886730eb1274e1bb836313a543d623e84750b1a447c2c34961a1ea2582890c9551249432e86582e6a23f028404f83b1021606ea88ec3b310120ff24fac5391ef927be095833c91270e641cf89ef112627d288dc96312c128ae0e08a2aa2330cd43a951178a2a0644097511586120ff2889c1f507f544460528005025d22e64aa88b8a21b4434052510f8992140a886c415221720fc45588bea213004c0118203070e039a422c8c512862112883c8fb12a6234a459c8b3116a257a0e7c979039e25ba44fc963113d326e050809f013a33646578191193543fe33290fea20b0284858c381216130b60a98c2ca2070b4c4c05101931a269c3f789aea1ff090432350f9875e43e287ec737065a0e1c11182f8a1f7297417350f9847a0b6c16246718ce21d4a877c23d0589436e18b90daa1cb0cd439786750ea5437639b90dca1170cb41d982e107ed298e531908a91d343d4474504984ce0bfc824886ea123066417f909110c9298e8728a6293bb27743f989e691270ee487748299052224a87bc7650fb523864ad88e0a1eb258c4a250e38642438a879c9ab0fea263243ac93510e943c6050809f0afa06f2877c0a121db1dc41a750eb999633fc0a78cb294c728cc3fc8a62916322c44a4c94b129143a639b87b4a1cf209c4a750e58fda1fbc51250cf8142433a871c26b21c31d2c86fc875126a253286ec6a10f6508561908721042a436e3a582e514bb223c4a341c1838229743fa8a2483831fcc3fc8a2e837b06f418481c0a1b320dc4aa8868a1af1cdc350861b0e221ec286ac73b0f69434e41488b29d33390c6a5814b1d3143462e7861a90af252c42b50cf875a0d1a477c8ef123724d448d49378e6a0cac3a9482b905624dc38450cd8b9e191a865c8af111f256c44750c98ee21f7a44ac82b112a0bfa439c8b1129621ca48ac9631229287608b82ff2092214a4f5c2490d7e192242cc0a113d627d450e812b06c237da413c82710b1431e3b88716941f0d9c1b78a0e94df3a9478082a519e929b65368a6f0fd628aa862c2a71de9430e1d090c18ebe0cea85fc7f714d942f648a896310a542ee10b8266a17324544b1886ea16f258c47442cb8eca1f72164c2c9060e0b2a85ac175040542ce102824c8f7714840a047b78f761c2c3db50b18ed60d32857c103115b1324280462587360f5417f90491159187e12285d70c890ffe30f870d0c490fee1ff830107f542b619a87330ead42ae0ba84e90aad42a639e861aa14f202c852c3b30fbd428e1998290a14305c484fc09d008a029a84ec12903560c3284dc32f03d604a284cc3f107c20c3248fc8bd0cae2096412891e8153027402380a8924f249c45dc9431175425e1968291212b0c1c1fb417f808a05fc0534bb586621d62597cb2f21022ed2849c049084542464a58898887f102c21f508f813a0124054508d866a1d62845ca6f14b21fc45155089865a0ccc100457f8d721204267857f0ede140418487dea10f1c2c38984ee910b24d44425085820604a2149c2410c910a3e14783030525420e19a8756a1030cdc3ac507f866e1d5a83ec09f017541ee12490798b9e191283bc7310ea141d60858585077e140438987dea0e7027c05c80bb011e023408583bb066640ca838c09d015141be20085e7006a105a47bc93111ed41b620085f10076105a835c4cb0e2d41a6019825d00f1419e3438480a0cb148c38b50638562415a830c5270901417e01d905d84ae416e02c8078a0b31cbc3aa5057813202c282ac289011d414e199828ca0a30cbc1fe504f89ea1c24475895b127123064a988c0a09b007c00b808ea0970bfc446904992c62252823c27d011d411602d80b0a0870a0c0475041906a40fe4a98840a07b047c186503b92a6217281cc49d017540de29c87250f1124164838904a06b0e641aa833a81b7130c27a40cf819e036c017503384820c32818c3b90ee20d2a817c39d03a20f52364c6c9205b0924325502b84821912333c2410cce10d432342878206140213bc28704ee0c32814c31106a60f3a813c5cd0c61) (ReplayFast.packedGroup 6 0x185c21343b987721dc43f1489b8bee244444d522d817201a41865205892a4812915c50b0a8540f6093903ca45313f40875227907e0292912c8c1116d488e2f68416a44300e41608217082d487e30986a30e72109a90ec8c3106e029290dc7390f694866460882ca42f1a8c2a98426a42b011c05352138506022a908c44900ce0232907c105021200ba906c187116e218681f80ae908f218442380aea0c31294830520b8842482639e861ca40f46ec045520580a6418a31ac2070c69480e0af91dea403228445751ff857a0d228fec4a300da0aac05f51fb840a00ba8fcc4e50e2d25a64548968a3ef013421351f582be40a28f9c6070c321c5a8ecc04b23b147c649986b0a3df010c0338449011d47ae81d851123d604ba8f6d03b0a2204c48f5c00d10a147a6315842ea3cf1ac48f2c933118d478e020827d01154786454833aa3bf03140a051c187be47028eec0310149377e0908ddea2e301342748426a2c30afc83e514d888e439288bc053015d443608d9160a213128421e46358c0218d42ed50db857e427625480bca0e7014c82b5049894601b405f5029818a03a231dc63b04993f963b883b90691376e15890449273064449c8009801202ba5e0c02901cd1ace33f82b10d6525b631c843e92c709d4142830c92b7128c03680b892b300c4824491f8802247a4aac0ff21391b0603090728aff1b042bf4953812e44324a5c1732211250e24191b89283120c259493f853a46aa49ec72121b524ee25291709273026c88b44158802105220cc4010831104e2008412882f100420b4131813604c2215c403085510be201842e825f026c09740b3813202ca056c099015902be04c80ae885b100c2164935873240a2052c0970149243e0af8bc0916b22d46ed4907894e453245ac4831fc9213e45a884e915322d44544889916a222243cc8b510f1216e45a885a9197252c465489992962262471c94b121d22ae4a588e2909722ac425489792aa225a007c955001d239e48388e6922324d4488492b92b624e2411c95b104524864ad8958921b256c48648a192b6228243ec95b10f903064b180c091ff23fc4b648c592862312428c95310a120864a9882091f7254c49548cf92a623ea384c9410e11233649f8708919724ec384489b927a1c22342c9210d0911b6467846c912f23342364851919611b217fc89b05fd213644b82fe81832134060484f90a20302411c84f0181003e411800e9043208400751db8142027c0de416182c2029a822c48f013241128eac0430845447e40c911e94b3134452c4671866a19c22c7c4090b1d422e404908a8f7702843dd41438142050a09fc0a1027d05160508144828f02840a344438816110a05bc09f016d02fe04f80be828302840a044d5881a1352220c40b088110f6205843c8bb7103c2ed441f8812107a213c409084d109620484248847102421140b9813e02e281cc09f2071029e04e80a6a26f10248ea40bb895202ea872c409226d424e24e914a91272034872439d873a224a498c409212524be26b855691fb24bc49888fca3b30c3409182ef01cd475e45c882ea3ab013c2738619084d474e25084809faf147c7eb51c58242466c1428275226a47140fc4bc1813e2f028e8c4710aad473e15d90b2a39b0aec186493391fe24ca8e5c5ff0c1a1c5a8e4c40908c2108a8e3c7c10d6544ee253851b0b6644ea8e2d135013e0f7c16d830d00d202da8e1c2ab0d6147061f791baa37f012c11540b180b60264201882f1086230c03b8079015e02c421680f7074e08d482451bd813220bc4218077015e04440c381faa377018c8dd51b9812e46e28ddc0650619459e33f86b2a093450c03b831f209142e685c826682f302740bc9166a36f00e48db51b9806246da419c8ab106546de25988d5106e02928dac2a51d4d025614480938126004404a51b38f0a1512160c059228508a61188017045102ee04f806b058202ea7fcc1ad06193f5e28e87169bb73f5c245848d1ff1334e145830c9977334c0ab8cba99a7334c0a88dda913b0bfc45a889c90bf255442f51b1805203b2210c4090841453604f8527036645328d7d1ad199e32dc0a78d1aa35b46b40a581591c4146b673981531bad46ae14f8cf6a353098c03d51a7905e20de4aa8836a34b011483851a3881a12028d0c409009e108a8cfc3cb1f65467614f8faea317289c51b87ed145945368c58140998345346a48155198145360a8815d1c812f060ce914c977b1dbc3ef4bb7977a2edc3f68bc0a33701846efc03f0115335e1db834a997f052484f4caf995e055c0a6815b197d32be66b815d02aa32ba66bccd702a2377a8cccaf515da1fb45784919929624628cbc2ef044d4656008918ca327132438b519184c6416a49cc9390e11463e00f822aa31b007c113518b803a02e2433c90710cd32ee0a68cba82ff02740bf5189897a2baa492c8f511a901f6492895511a901ee03e800100f5461e27384e122f5426e07f909aa30b20ec43581e2a307161c8c0c10b0a05240e4a4890291db252c476517f847a0b1a896c51b225945f646e886d915621b28bdc68f0d1a1c5a05ec09f017945e61168fd985de0c327ebcfe51fb212447eb4fe5890e12147f2517782ea155a8bac5bb097d45ce1318078a2e31f642c6516f8e1a1c443dc516d876e45ae3b58348a2d3103c38b5167807a)) (q (ReplayFast.packedGroup 6 0x4ece14b8d62a763122425953afa25612ca973c72125cd4eb6414895ea757227c4ab53a980a601e29d3c05326b54e9602580e6a74740fc82253a18cba433297ec04b25fa03a29cfc67f090e2142430c05310c220d29cec18709e215ca9cdc1870b114e660a98511025d4e5e2858485112d4e56893936ea727016c217539187760b1a9bbc837207e4ddc052538f821203fc046538d80724cda9c5c03d20e14e2624e84bea70f1f042b8538580b610b29c1c04308921b0292fc121007e0f7c1f483ef24be46ec0619230a703067405c537f833a424a9bec03100a641cc057914300ee0e9c07a82d1046a25629bdc12526f30bb40735377800202ba9bac05908594dce8958414a6e3054c9b7c03901494db6113822b0cd224da841c67921054dae35f936984921912484c1190b56216c48445778aee429c389828690e700bc121830c87ab21cc1ea47678ece1da4240536787521f2a9b2c011003e08ba9b1c2c3034e02f24b6c44f00ce25b29b0c7210e950d2e1d6834aa6bf1c9429f8788a1cf01b4251907c97db1d743e54beb90020ef436182ca97d31c7c08b90e70e912ece1cf83d097631af43f046b98d721f725d7cbe917662ec43278bae97d32fac32a865317d12fae5f6865117d522c63fa831d0e9222c41e8535d91ae12ca9adc48909664c8c82b52ff8eca1f7a43ec0990322145497f80ae90e3099c154887d10e14d6628d84a509014c4e0279312a6af121c259446d880611b29aac05926a747a49a8c8c512814d3e0ac931126394d361df87e2a697168425753498ef21552299c5330d31246646088310a1923b648c88ed0c621c1c27a534788e629cc2c383bf0fb9143602c850b0a194b8e97191dea68b173408a934184ce4d042fb534380b200d4200882f1186235403b842d0962044c2ce81d5014a254c41c929911761ca420b5233a46617da9a0c90d10e14cfe23d8556a3f313b48fc533d830e0d240a3533ba672449c98e533980624cde0ac80a4a66b4c6c258533390c220b2998c15f0342477a997c60922e14cb625381a901714cae0d481fea6531c5434853278d161a2427384e10e2d4c9643088d2a63f122498f84b0a647212c46e532190a2234a98fc8d3207e445a98ec5a3096111b68f4867f08d94c6e41988dca633208c4265309a61210ba98bc7a30aa94c5630b8228a627185c8e448c5918a235a988d12701494c3e4928546a61b144444b530ba1b60afc89a83ef04f60b8a984c65120b54c1e20585d30b9e00bc220843f093e2962982c49f087d4c0e29381c2a603156c3b38690a5ff212c46852fd81860c3297dc7790d454be63b5834aa5ef20cc03c52f5a57206de0db80b8a5e7149429192dc8a1f016c24780ae88db2314236450d8a1e143401a842d00ee03dc20a8417085a10bc26d85cd209d49be22a926ea5e3118487252efa2920eec8af52ed894e06e48a452eb856202ca974c14522da0502360c4a300ce10fc360843ca0c7125483152e7862e1d1a972c30b058d4b8e1db8144a5c3129c0d99148a5bf14ac29492dd8c06184c38b52db8fa21dda424c93310914b660c49116a5af09142eb820aa5ab112487252cf80c24ae44b192cea5a706b40d8896325a30c34967c12523354b36085850499a709e466952cb8e6e1872964c1ad0a014b1e2488850a577018495d92c0a58b03140178205061a06c415e80b6a57302e495c907c948b27ec32a8a44a587138c93052c180c2478a95fc0bf257b06dc0dc830ca57702e483e8125023a4ae61dd91cca56f01040309046a56b1344281522b8b3248aa959c16b018a0512958c0ef035a49fa42ec48110ba0512957c51b0aa94ab6417883723b94aae06392a989f21352953c11103b54a96110802ea54722a438452a1840a0c3294fc18d0a2a04ba94ec06900d60c32942c04f0a5614a48f98426a3d312348f44ff983623fe228cc0c5250a477a28bc5170a321374466c8e711994a6e9308480a50b05140d89284a17308dc85c9132a533130c27a84dd11c223aa423c5110312211c0975297824a46ea939c40b24e54a560c380aea05305ac8145293823a0c32948c07106194a3e249818f015d4a3602d848f0312052c945c0af20820292944c7a909d6156a943c68720c302848305285a2d6156a941c61722e14a06224804d09d203a407780ff24ff0ca4094527d80a601da93dc0390bce442e88580a4a4f310bc42280ae92db12844b652778b2e150293ac03d014d49ce34391d2a4931cd492452718a421eec0a28559033e45aa937c60923a9484e0209212a4db124c0c880b2a4d70874017526981ce1d040744cd78ed6335a933c1a9094e452a932c4a9017644d48a5516189524582931c48d0c5610aa885d10b082d498634586890e2d497e07380e924bb1d0417c525b8086185c13e822b003e048404552598a56477a92bcfd70e2e1a2c24052558bba105a929c40909014946351924f8f461bf2926c64524971c54280524986561d52923c0c709a94916014822a81e3185c8d040eb81e2005407552438c06184c20d8fd70ab6490634f8480a47f14a438b523d8b9a08dc31887292477245c48685f6a3471ea43cb8fd723461c5a91cc19d240548de025822b005203a291ac3b522d548ce42d8912a423010c90841e580c207940d381a32463258c045522f8892185c8ea4911808604849084771809e) (ReplayFast.packedGroup 6 0x534612e803328ad533e244931ca99b124c05752f7a5ee22fa963c50b258d532e0309160a8ef1264a3b496983d60fe23e5c3a50ec20cec4b487caa99352cc52e92e6a98f031409f51fb881601c48fd4e758fc228cc1d983909baf375c0c88e74a98b1d7c3c451af995e46baa61c6970f0d43d623e847521ea07ac2c654c18e3a1954a5fc3210e8d52f61ba821b05c9071608581c4a97703dc08b54b992ba25243a450838e66420a459c2a51e8d1c9e39382e687a30c7438d83590ebe0f444598786a96f1c2c3ab54b58cea4232a59c72105c952c619294af8e760be282cc80f066241622a8c5510b9152b604f8d70a9570a94756541d8e425072a54c72f0ea1529e3ae87cca94b0ed41a75231804a004c924908d045922be0d281ab2461218643091dc911b1d741cf888d111e20a488d88af12be1f341e885990f11528e370875493c3194c4f0549fa64649b20e7c09d039e33f2458c71b1161526e3d38558a55b1d843e65105831e38e2878c03100a64ab403c494b9df6226614d8f08879b1cd41e643d586320f5413343cd86561d5a1bfc32b0e6a0be20e7c94b12e6526c23f889906a20e2c1c2837f135626344c4875f07320cec45088af039e0a7c14b82d71e8e3abc4be82230d45073e4b7831b079e0f343f587f7038e073c4d790f113392266784889929462624012801305420a6c15383631d5e3bec7a389ab0d420b8411548999e1226341b78355135644144c448839132220c15c494b814237fc4a581531e815276a4e8ddd02a63a2aa4ec14b02b238da4a5d49f1296396aa49ce1f029639c2898c1571bb9252ea4e87410292526c050809f1296080c0fc854d0b6616f48988755225e3d2a4a5c149293611f4a5194930ab2252c4c494a186c23c22a49d4a303de5284a4954a386f2433aa4ec1492936004c01180e8a93711f4050809d01c60374a4e8dff1cb633f44b981531e82155c0f685b3293625e2a50c989025625e2a4ed49d293f028404e8dff029633f2a4ec0dd12e5526e04f8d9703223d0aa4cc7130fb9525ea4b8d77031a3702a4bc19103123a32a4ac29f1e8d524e0508dfea923102c206940aa91f267c4ce802ea71f0eec046808f271e049411e830ca91b1f540d5858c908b21148f4548b86121402480c84b1201501e02082eb0502089a0c1c183242917d62fa94070e8d522604686770115521e244805304c6514a3d6c7ad0e2d520e28d8499290552162918586a90716bc2c6548182ce427a9e6d03f27994fce24993f2a8ff11e4365547d8362031442e4b638b4e2d8aa3dc32d07f951e603582c6a8ab0164a2a54778b6e12faa2ad455128151d63278abaa8e7082c017543f80da236ca1f893308d61abaa38c067011d51be2788442a8db016c8f441e38222078aa35c66b07fd51a615f90e6a6434c842575333a66601daa33c053006212cc46a88d311ae20dc81f883123ba02bc03b814928cb061c08881fca8c7031490185290f76518693484ef01d1517e3e08b00a31f00448c7545d803e187c21f51e7891a479ca14545b80ce10faa2cc5cf0c85515e24480530966515698d8078a8a712cc98d9142a8a3250498d82c0a433018481c505b80b2416c90c91e8a89f01841428275226a02da8a2c3e922895136064819b0281512e1788226a89305a4483544782e60fb41ca544584e2081411354438186047407654418c2a181438b543f8946236c4698933119e15c42b6818709e202fc22182ab0c4e1ad2a1ec595090a12d2a1dc3ed07d21bf29a1c483268550e60218424a86f118c24b845ea86b08dc3195433805208148ec46338b9a18ca984c03511aa234c46b88b9118220c49848416a863121c25a5385891e4e1244dc67f0d06226a9d7d3af278950be1158229040e0bcc38b412f8a22053c09751b382b6166428591b2a85b00d420a539b807210529c2c8c1207e016c9c280af09e24e6aa15c47b0d3a156aa14c059085d509e3bc8698925f0524497542582161402a11c4450841489e0ac8545244e23e2a10c1a912b54c5e28d85b1262d507e07d80da89bf14e439284dea83b0c5c3a4541b8062506a948c06f252124e649c8834a837014c2449335a66a01da216c48d08595066014801701d946c602591b1045d505e8708266a82b130c26e54138692051246cc8d90961504689480a4a3a7102c8e9540f82964dbaa06c06d094610f21fcc32f07f1502e0818502a8130c241808128a80f24344a3540594ba0ba2a01c04b01da5006014822ca7ff167425853fd8cee0a3a9fdc35515a94fe60218426a7ef123c9c253f5891212c29f9c191222d4fc63278afaa7df127405c53ed830203aa9f5c71f0e914fa62a687390f614f9e0c180a6a60b140c9828500a7cb0c8c07a8898a7c7022433b8460a7c347cc9efc04f084d2f0e1b6837306c22f0a9ebc2a727ad3d767ae93dd854e3c3a703ccb3054e381a9edc50108853c0614d90c51e014f660bd8390a7af0a8475b41018ac64a6207ec10101fa00ba9eac417225612c29e9c03500ed4f460bd93cf8f4e15729e6c8d309654f2e2f885e91a5124e681d903f092624e29e4c837278f235425953c58bce105a885c03922154f0e02d935aa783041c01753bf8ca62bf29dec63f08854eee082802e99df33bc2f88d58815b014c05653b98eba2fb43c493b792422592312c2d5046a18929dac4890165))) (q (q (ReplayFast.packedGroup 6 0x184aaf8041011a022c251895b04e2069c916555f8082049caaf5601847a0a32affc3af07ed44d602080612afe04841388281011a44d44ad55fd875e0b1a0bec17d1e654b1e33f92c6abf70f1c74455f9880223042868850abef0bc4a2595f580524e92827c4db09b2413aaf9c81d07f557c61d987e0a80701dc03c8111049e500aaf7c04b1fb105f6aea817d19f957b646a90c8abd7168c7be417d82fa3bea9a2c62f268918e621e84430c72118aaf4c641088548f602c8483006a235446988d72aea22e44608831285a105ca14923d00f1579e24293ae82fb05f472d55e5818a06faaf1c2991dc123be06d88ef226557067598eb91bca1214ae0508594b203bc0748329210905f60be95b91e8d060e10385da82fb3d1c630818302fa43247a0417d806a235445c942d082e135c2ee817d2bc5060e0c195e3853a3c22972c09b25c9233626188cd28295786632890718611f5e3eb8776abbf577c116417d808e05f2aefc02901dd57762ee841282fb05f417895db81de5766014822ea477173491d86309237246c4a655bf824a56faaebc24f0cad57569c58cfca5cb14449cf521386124b92046c08d24261162ae9c62b1cad53261b594c8aba3437c3a355cf99a6022a7f4c48709063fa2ae6c17d014d572e01f811d018603a29f6c12505da4fb2ae4d12b2a59571e18381beab8b0a04138830cab8705a40a255c18cfe55baadfc2ef274956f608e80c3021d56ee0c08556ab730a6475755b79ff2453aadad17b0d9556ce895906cab63167489f51c3890e19fc8e19048a32f01041409196a3fb061c8fe55af8052089aad6c2f127d956ae0dc82c3858641227ecc09f02d6453c06280ef035a06c47ec55a994b200baad3c2f1071d032607f80c90f7556969cf88d2ab474c748f588d2ab4314842ad559f818a05a49d2556f813655baaa1c5272a854e464ad939121cd51f6290947ca567148495952a5844a4a92922c0152489567613d82ef0451112e816844b0c89566e0ab815d1d095666aa18184836f01a40db55978a22054c2a2559585e205ccac85593881611744ca559187d20e52ac7c30b2b1b01ac95c558b80da256c0d192b8a35b50ac3514fb58292055c8d689071f69562626484eeab03560475c5587857a069c05b5585a07a024aac1c3e907e63ecaac0c2a11e2555fe090919aaafb16542d08ea0a777021c87382bd094654d49674087a1ce0af44ad84a300c20a149dd8087087e10f40859032a7770a1414490e7057a0aec4ad84a30816532c03086c12a72110c30f93baaaf7018401f957988b2023a915c159245555de2469374aaeb120c984c059261155cea8e93feaae31214ab7c51510a155b6114936505ba41f2ab5c05923d155a613d95449c9f168c2ce8f4c820b041407f93a49ba7393c0a98dd2a3af012c114822f049e00a49d280ef0222135c03d91d72859559e2ce85a72035559605c81ad2571558e2539561836602e20b2c165033a1eec00e80b8aabf0a04045555d869e0ed483e5559818a05a4aac555b818a556602582f101dd48fe295923eaaaf01848b15555882a554e89584b6aaa311ec351554f91aa50f2a3ec09f229e05aca3e554d833e47ec8ec554b88c610faaa4c4a7035202f2aa3c62b23cd55161758228aa8703140a3554188e61a8aa9fc73f05f154f638587110c4154eea9c8442a45b44d4916553982160c32a9bc5ed2a2544b63d7817b225923ee47d88d2a38f12448e353bb80c2027c4b18087277554d608e919aaa6700e4a8e8940aa6344aca1e546185e208a2883c467220d041e0839460a8c7057ca31488d8fd22232312c3190c4921f6249887c908f053c4235281a50243928f6c09b23d947ae04d91ea9ceb43dc73a43d18fea0f42a97c48326392fa61918be8a697121c9a554c9862e5322a5ec723297948c683b9230a91b16e4a464f0186a23c02862c29f21894dee01f937aa36b0a9c8da552d8076488aa95c033244548a60379228aa531764a854969876225a2a21c03f288552ce18b94b2a88b0104a225393891e4e4a956c3a5255950d63289434a77b12849de53d18b7a4f429b0c31726c14d8e2549362a267194489954b1870e52c2024c049084118d634686348ce31cc43385527a2564ec2a92cb2b15ea1fd45965523aa3a12ca821c041208554862058480aa3f019c2269046aa3b44ac20b551b81fe070aa8cc5dd0d45545e41d936eaa2b1ebca7c5513882e54468959356aa1f142c2b7550d8cfe1ac2a85c7730d21441e28585950d5650f48838570a8c3040c27d9460aa131cfc30d5507a21a039a8fac03f024247d232fc5cf0cbe40aaa82c5b30aad512e025944a8b1f18442c7492fa73624bc9b755038802254a8a7c16b229d540622491d4a9ff114c8ea54fd8a3e4b729e9c05927a553ee2419428a9f314840b7855aa9ef058c19f819f027d53d60b18140a9e718ac3585163807e458aa78c12123c5411e0209046866f0cdc3aa54ef917224b2a76c62b123d4156021845520a953ae93092faa9d3127c24054e780a646f2a72c0d1005d538e2a48480a7ff12149ff4fd9a3f63f62a70c053251d537e2409169881a45a2a6ec5450cfa4beaa6dc7330ea1536622891a18c224682245c4030a16122c42854d78bba107a8e4c04d23914cc62939330a9ab1144304842291b3150c24288f711b1534e02184490841) (ReplayFast.packedGroup 6 0x444090927d210231543fc8b20ab2b0a942f38eb4aa9b19fc34c520d854a0a9c6c24ef3812e36d6ad29356802f00a400b80ee81671bc41528d971de636d415382a500720a2476383e905c60aac75693b1016623540c38837014a052409081f89de73bcc77640b389124ec499180b29de73bcc8a2c2a71e11415e06291d89de709fca3081210cd602526dacead054a36d46214eed9b2e3ccc6da8c609dbb518462c4db589120a94326962e993351846c847a78a4251340ba804b0142148490180c52a9914de03390468a671bcc37786dd0a6e14cc15282a71d5a00e404b840109124ec49d788d511a63b2c779883711724e7c052841509ae14d49e88eec8a6f14dc37785331e6609f41f982e3055600e404b840109124ec49d788d511a620dc45c903f014a105c20a80b302921a540c3889703fe14d42de8f4e8a670a9c6ca86ef1b3a179c36e8039012e10049e288bd116e22ec85f88d71b2214cc2de914502f64f443d38c5381c65642625c03909124ebc1528ee491cf019c22c45378dde314c6cb8c990de6239c36e8537054a312a29bc039082e22f485f88b7012e100402982a522160a9c76e920d0cfe125476b88510a6e1a6264ccd9718a61bbc3798f3918be00e42f38417117e20cc45b903f0dba1bcc1f9805300ee49ec153811102923e9cb1080af030e07f4408959492b312540298835107240fc41880af20ae256403b4c7da3f60c32629c6ef007236d424493af18fa0a94b188c5298fb36d4377820d0dba0a9c01c8489275e025c2009631193231f433f93b111aa20dc45c8897014a105429a84d727a2325ab18c03909124ebcb17d3b111a6235c81f883126f936d637780392c5e1b741539631278a10546da84d727a158be37780392c5e22f445f88bb217e20fc46b80a51b3a36642f393af096e119c29e8698ac6354446d04dcb91ae4d5a299cdcb1b4219fca188533273d372e9ab8dcaac5f00e49e28dc2ac5b0a94757562ba47e051ab14c4fd0619589e26b9373a6e612cab12c45718c151c62279470a16b048485a5623854a361ab10c4951e7948362de83f31f4e3b740bd87a727a2564424a84d701c6105490681fc91f74d5c24388fa815b061c15580ac92b303d41d382b312b124be41b88b9125d587e036843cac3b14840b78558ab3f0bc4acf538f80c248649c79092ac3705ac2908518986331942798c30ab4305acad052af8b5e4abab0cd12723b9011e0238efaac2f052c9885615ab7a13fc38784c92b96510c0b982f8a8df11c425391d128de156ab09c2972c130a7c77355e580c2557c9324047a92a011aa86c16b120d53b680785ed1dcd51be3d385c6a79f05440a58e78a47b06049e745178a22145a919c5e722cf00e4a7648e591ca045443a8266a28f3cdc2798dfca26b030caf2437d875a0df48b550bd82ea157285cc26320b53b662078207005d1d2e191874a91cf17c42f38ed88a271a0c28988508917121ca86425f854a00e404b840109060164a998941275e097c2f788e70d2a235446988d709164e6c44b88c11062131443b505f80724eba473c8b7117e230441994fb05824f4c18f8217217121dea2894fb27a60c7c11b826709ba239c43b489b82f61572340c6811135408e192830c9fd30a947524e398cca1be25f4c5e72a252646242902291df169c25b46fba1ce09249c8463989e622da023c0471e6513ce248956e84a7031c277417d8b66146c49d404782fa33f489a8efb09e6094c02395b884a713cc12988ef09e61bec129816100ea10044c88be90c724d5a5f4d00b28423f824c8c4f30df6094c0b0807508022504b09863991b6234c49992e50c7238e237dc25309e623bc129914709e601d4801935711b6234c4998ffd0c73121c2088401094e06a4a10954908b60aac4c89167273e1bec3de85090b721632129c4f3006a01d40e384110d4a4d8c05d8be91fd2157c2428595287a4ebcaaa88d509ae22e420b85e104a605c42548f2700da18e488692329fd302ec9b184a90d4a0a6403a84112c2605c47f48ee31fba48b40368639060a29648ec4fe982e2508499681b71da600748ec4be9a28e3d02279cf83008a071c5f4848520be48f42ca943d1fd2234c03688cf09e5417e5f484850abe01d40e3841109524d8c05d923d287a235482f88b91fbe50b4036863909ae42f291ed147200142f652c81712c112fa60e38be91fd250848044fe99fd23f7c80a905f26ad2fa680494210d4a48f47ef48ef890a12cc469855f053210040b080a92b8118c607a8be889e7128c4ad90e72722061c124946f2a1d097e01a88ee84a750f446988c1090a4dd4a1e88d71062234c460803528aa53ec9e984f304be094c85e8630ac27016401a848311df250446a88d311ae22e44608831285a23bc20b56118fde2fa2b07c2ef01d548f601a94551282095c91e513582fa33f47a3913518c158362818590a26b583493391351e8558360bc8f40a26b1044a1e88d5117241b489a8eaeab9f40f4ae75585894610fc4ad863d034e068c6699584ac17145444b892c91f723ec8b35609a21a03a2919ca5901d142f685e8116a0bf235c919883120bd48ce01a88d51172105ca16872911ae20c446988c100b255d49ba842f27a601e407b85cd04be48cc08b48ef806a01e49ba842f27a603dc477560790060b2ab02c73b0ab9580e52c8442811b)) (q (ReplayFast.packedGroup 6 0x100415290b5236a3ad4756867f278a40f424388b701162144ae080150a120674a7a4639854a3aea1eac3d50dba18e247dd363017612a49164639815a0f5404680bb054a4c2c75d43d587aa02346348f630dde18e43798f3c8c733d7c83788bb11ae02b401c8941282e3cba1eac2a7054a02340568039080219fc1ea90e72a92314c47d849d017a06743798fb31f46093c49385e72466105c71a86391fcd23ee056808d054a0a9c1ea90e718a6312c47d8c5918ba459c7d14c4b854e3c3c6338f2d1e72312c7d14c53ab060b8c37786f1049e09fc62a8edf28a23b521eac67f011a02b416780390556069c1ea8c53124e179c20b88bd1266365424694f29b2b1bcc7984c53859e02b404682ab034e0f5433f80390802256c0ce89270bce105c45b8c53092255bc3798e0a98a750843798f5a924f1bcc7b043d580721044493845d07aa179c20b88bd126623ec62e8c5f0c56122a47dc0390bce105c45d88d7116e23049ab956b1e490f5633f82a7054a071c7878c671ec23ce479683ed11f651448f38aeb0c5e0e7c1ea49278cfe00e4200942112b6067449385e71b95249e79c8f551b2a38120d3c08d0dde3d2a046c08d015a478c030958724320aec0d3889ba07a4b020d3d1e3015a023490c82ab26fe532c9338401012e0a9485a8eb31bca19fca77408da3c61b7c04641a382be415a046cf4903460a9ca4c80ad23c6127401c84010cfe02342f38417124e22f445b87790efa24cc46081a72072552405e8051033a47a46fd84f31e55069e15591c7034e3cacab58c64834f4cb402891e91e0e3ca428d817b1b41023615380ad23c61274046889b207202f403581a71e1e48b413d8fa291370a9c05691e3093a023415d82bd1e1e48b41f4956905d6177449387790efa0e540bd8f4e83470a9ca4c80ad23c61274046942112b6439c03681a703460aec44d8f132b1655a483c844314b205cc8ec489b815a439c155895b033a508415391e3011a00e404b84010cfe55d42f38417124e22f43bc877d1266471c7868f4d07d216ec44d817b18a6080aabacf551c0a53be248960b238d5266a4c82a5007253bc2f38417116e42d44608c432ad63aaaa77c2a5011a3ad2a4cc2a5011a02b4a1090e7216a310c7598eb5055619fc8e394ef20dd478e8f180ad054a526405d930b1d59526604687e52b29517e75592331d69505ea1090e7057e3d7caf38f58a3c702b404691e30fca1a4c152941729961bd2a0bc41108c6505c63480bb2616310aa0bc7e50dea0afc86d916121ce552402894170b36121457b945303de093c17154179eaa3cac9f4d5751281478e3f2808d0d261a9437a51678bce093c8b351bd8bba51828c6c321282d451e49988db26ad42d61528eb89897093ca28408d8de21b647a4808d2c5a02b43be8401124e17746258f43216a3cca493c039082e249caa650b58a163bca7d1c3e905c5312e13f918f2659023637886d9015a58b413f82a70822312c0468041023e0184ac38f0907d2573c15d82e298973d24b168f410cfe09fc15387e5015a00e47d18c4b116a42d420b88bd117624cc46b9147238e0aac17183e91f4e12be2cd84aea28f12cc7f650b5854e09fc7d180ad0fca312c45a841108b61774114918f2492561c33d87e10c4e517c7f68fdd191e12cc46294fa989716cc6254fa38cfe02b401c8401094650840b28fa30bba372e20b88b71176372c8a34fa3894608a4ac582eb1e11365628a8ef298974cb489d81a90a36129caa480690a06163415e94988a67124c428444180ce1102059d29109fa110a056cc4b016614cc01c82a71b2a46349ee85e7082e22ec46b93b11f4e1b7c056412da382478a056cfb3015a58841f783df0072179c20b88bb11ae4ec47d388bd217e22dc0258097080204b47d18c7f024209f49034fa3aa9a1de47d1412d8072179c20b88bb11ae4ec47d388bd217e22e445b8097080249ec7898053207e19fc24a954d10a246f4057877d0a1207bc2dd812d24063882056c0390bce105c45d88d727623e9c45f8833116e22f485f8fb30802588481f8693012e02b485a8fa318fe048413e82032b4a024a7d1c8c10cfe1254aa688510efa14246d08c792a3e51b47d150b58d261de43db954d0b7642d463f518d9b2a312c01c83e902e60bc49f485e7082e22dc45f88bb207e20cc46b959127621b7c056918d18bd56462f382f102e656443bc8039082e22f485f954d117e20cc45b903f07d202b4634918d8096048413e918d23c54fa66ca8c4b016614cc01c93e9082e22ec46b962327621b7c79c5623807214cc0598c4b27d2105c45e90bf02e60bc4ac887790d3219fc80853e987d205cc178838d2b221dac02586930bba08a4117826f00524e94077910d27d20edc0ff4d95854e36546c84da18b7615626cac0390166312c6ce85e7082e22f485f817305e256443bc954d1b421a64233905f0dbe3652b10c14924f5565634986f4815b014c93e91430222093c0fc80ad05c54cce0299332989714cc0598c4b2c45420628585409897312c349841107fe0a9415395951f4e3b2c2f39080a9cf16ec0ba8558a10300e420b88bf106622e48858af9029212f436f90811d9a497c24a94e71889569625e86f4ab2b00e46259595082e22fc419817307d20a94349841107fe4204349841107fe2be415284bd1d5942065778203162a) (q (ReplayFast.packedGroup 6 0xa94349841107fe483493d938d15f2052c764844d1bce453c6ca8ec49b9708cc31993dc9b4700fc047929701252fa6319823308ce00e420882a5054e3e9c6e594cb1b463b2c5f48ecc9b970a9c31982330072382c8958dca9c170a9c9d88d909b974f147874c99a7763c92319c233054e18cc3788fa68c670a9c23382331c1623549ab863329963c4a319c6331c16235442182a72c5a119c14482331932442c6e5896d1b223c1c9fa81cd0a1d372e70588d5054e08cc6e54e0b8c66119cb16804105120a9c1198039106e22e49c680a5082e10540a4814b0bba135cace822b248a572c1028df71e160c3429092e29b974d5c7d84c99854e17749d88c9887530604a37425f82d2477a119c4670466097c1d4849d25750ea623382330822097c1d48da384fa31a69dd957a8753119c119825f04fa4adc335946084bf119c11982a504be486424e82bd0de2532c75c93bb259e517c127953484bf0a94233823329963ae40468e4900c200e4756935711aa20dc45c938d014a105475881490296135c6f293ed28de5592119c4670d261044634864d046609f412f927a846731a4326869308220ffc23382330072179c20b88bf107e22dc81f82a50752360493d938d15f2052c758844d1bca3aac6d0d14f1b2b061c2874c69846631763788f448467119cb16827d0d261044a3085dd18ba442c119825f8292097a119c46704fa512c01c94610bba105c45d88d7117e20fc01482f1288a01041a8910b271a05240a580e726f608cc08e93b11e6a37f4186833f2565317601c84672c5a09f4a3085dd082e22ec46b808d1ae24ec472c4c55906e23549d84c53a99e312e893938c95df105c20a85dd09ae012c17881812bb518e60ab815918f1119e630805780ae18e483788bf107e20cc233849d15de312c99c927b0292055c0a58c53017a40e4008801f00a201ac0349143049e0b8c11383b12045314e326869308220afc15d8c531c123d4c789825f04f656da629c49d20de22dc460864d0d261044ab58c531e0e37dc785840b28f9314e16e825e9897015c31c846715de023461e82a720de22dc46088bd126642fc2f3808d2a9a55ac62590e71cad312e72a8e5712b61de433f86f31896399c3be81811cb9312e15d82ab0de60b7c7338395238e0bac95e8e5e95df015c31c846720de22fc41985e70c9a1a4c01c841107fe0ea493d8af9097a2c540ea81d700ee2bbc02882df207130f636f8e64924f0a947244467a0de22fc419864d0d26104493d8149054e58b4319814b124e014c8a1824f08cd249e6c8825f049e01ec088959f1ad12386025801f00d245e234ad14f256645b4ad046399e8a1bc402b44c5a8c23c22233cf0900725184178944b0bba00a420b93a5117e0444419927c846709fc6c88d611b32326495984c52ab5015e1198c5f08ce41bc45f88330466015c349841124f605241538fa70c72052ca55825f049e01ec088959f1bf9119e11980571fdd08ce02b8233011a00e463385e7278a22ec46b93b1187a55cc93d814902965784611423380ae1a4c01c8411054e2384493846718a6312c11985e720de49ecab988bf117605240a5883311ae12dc0ea807b049e097c78689071bed097e02582f128c2512c0148207215203ba119c2a708ce314c62582cf04661a9434a825f20923cb234ac2a718a6312c01c8695221655cc0a4814b1eaa241c70246958d263d7417880970802177434a956928c2475c137814902d24af48ee8e051eaa55c441a4c53807212249d78f4488cf023434980390822398472a85e720de4ebc93d95132a6622f445d8467091212140a48e651cae42fc46b8d711cbe4124ad58699096e06cc3bc853d0b2639742ae82f123ae0e4c8548711069d249e04682cf00720aac9d3892718960afc119c0390466179c93d95132ae605240a58f59120e3822119c2331ebd312e01c8d911b3a179c83793af24f622f445d8467029242fc46b869911de0bc43bc8da307d60e52493ce611ae2179c15f95131cc9238602b88e0922f05240a248e191c20ea415280391d6a179c93d95730292052c75989071bc9238615280391d6a360424493ae8f7705bc92287ba898b138c275860106861c5a02bcf3300ae3182060c5dd2a65015e32682cf054e030413f8057098a097c36c8f2e898b0b3c01c9357098a235444d8f0690ef46f420b44c5a6ae235441b91dd08023bcc01c88b9082a14d426284170bde235c41888d311820a9443b40579dda18cc36c80571e912206ab98f5880af10a4055864d059e015a319c08d1cb5030677680ab0c9a0b3c06083a90466097c15bc2a51d5508ce15280390802121c77993572676235446988d7117223044188417082a17bc262887700ad030636c82cf0c9a3bb40558429075242d402bc039012e10042438ef326ae4cec46a88db11a6235c41b88b9126620c48ee8417082a052c2f784c50182015c15b88e109b9030603c80770226137446f88e101820adc119882087530a940468e48856f121c33f8917110218cc24586af07520ada44dd461117249520e4c48911aa234c46b8837207e20c48ee9117039249f231cc08d1cb10f561538edc834f1ef48cc87ef0fe22c62056c4a32b15023605683d5011a513cabf408d815a0f5403095870576226c04680ad07aa532c0d3863905760184ac382dd0de6499c0308039012e) (ReplayFast.packedGroup 6 0x20b625392f490431ebc7af45f3a26e013c21385dd0c0e1a647eb93488427312c04b803b080601649a188b9244250b420b882d106217cc10988c111ae2084abb93ff01f24a62427c5dd284d1a9e28e94fc8bc7021c6304211a63a32320c6c609083d044e04b8059007612342018f35267205648858953106a20e42f985e309b223044678831117650a4abb807700f257e428686a702260844341904f10421c242cc884f031a15c262fcc9918be3cec37281e51e71317e0438c5e83cb00cc0f24c4d810e3132711c0c52b85326678c8c69a34a245e1198cfc910333dc3c28cfe88db05fc67e428580b209d6246846c83cb097482d41e1a44a55aa0dbc77d2a9902d61908266810f021c05a806129e104960548cfc810f02d4043806104fa4b040db811d024a220405b81bf07620b8a043c1e1010e06dc78e41e1a7ba021c73d80b52582044413e80610b3a4ffc46e886d110202dc0c381e107860b8a092c0b52582049408e809f00c2102402092c483b745f40ed40b5a4f64e2c0f280b5036e4eec7ee81e5016a4eec69781e5016a4eec13a82851d024eec7199167006e3b4a142c1e5016a0a140f280b526063262354c83711aa4ffa13ac1e5036e00fc9dd80612996027c06286a9050a102482a802f0c3e09d48cd95350222049495c91b508e24e1c05b85c1030e3f5474084912b623fbc6348ac711ba1ab44368b1d03b60ee448b46a9a432424c15d92d2850b4eec0438f1483cb06dc01f93bb00c2561cabf91c512c60a140f29614816b06dc05a8d3f036e02d474681b70d52018494b9055016a401c8b6935711aa234c41b88c123d20004052814b02b2055c7208f551c4545b694b9303016a06dc79b4f5589d24fb49eb40b59cb64a5c3548f550c56157c981806120aa4f742ce943122da236c8b880b5104a1774aeb516d8abe4eeca6585c122da0a4c9e7516da7760184a65953522da157c2e081bf279e0c1c32453dda52e4c0c79940b580c2466ca9a8125257202d48b6d16d016d02d60df83b1016a0b8a9ebd30300c213a40c083a92b964ae27aac06120aa3d121d4c4e907511aa694b8cfd00c200fc0628409013e00bc13a919b024a54d495c90552996187cab193030d524e1c7aa862b1d1a17047f695b1162d1aa603090552996102401f809f018a00bc30f9563260609d48cd9535024a4ae48da93870b821aa472d93cf8c563ccc7f7c59d162d1aa674785c1012e12342018fef0b3a31a45638b1711aa1aa49cb8ffea70f13a41d48694a2cf585c9ff427584ea0a1401f8061013e03147fc9565016e11bc2389167057a00bc8ef820b02d21c441a4537f8c3e082c9258442a6f71744348870b0c394c2e2d384b4a24f449c9ab53038086114c9c752d182061412967d3ff1f894aee1528ea8a56f3c141508ea8a52f021c78c417182e249d28dac09f057a21ca440c2bb057a0b7444041b7894e06dc8da51cf8cc6473a93dd4cb1e91499e25381b6a4ab00eca9b520daa2241b28dad1b522bd47c601d8ce8a3cf4e2c67451e3aa5a35028eccd1f029a336a043c0872ba9475e68c91cd829a33528dec1591ba537560ac8dd4810f396437580869ec31f0458e4087810e39627afc039106e22e40528417082a05247b04c69ab6212c2440d53525a1021e440841118d2021c7af51b5857a4b3a8bcc7a929bd31a620886e518d145b6a9a919b024a0af48e6516788e202d40a34c4b989654ba895c9330d5d3d7e1448458958b03fc0df4881aaae220416e9166923f086477248819ebe4adc119803908220184a65907d21ce129c8958f3318d2093c149891f158a2bec7a288811dd2544c35685dd16021ba487b9540910300e4a9b85ed1101247e73280391d1e247c72651679ebe1044634512b88220ffca768af8923f17b4ae9891ea0df1ebcb0e505787d61bd27fac6e51e8d1eb62bc85008f371e6c3d64fb98b46559a786c5a51fe92dee8da8b7a9af33c346bc81571b653ec627180c701d1389e1788e269f4705646314c2d985a05640a58c3a9c4f012c7d14de3a79e389c0ab8de28f4f05d43d34b7da60605125bdd3d71e212cfe59f8b7b0ca62df274dc27b04de0c32097ca7d0ca22a3a004c189001204ba73cce7902ae057474d4e799cf205647dc4fa3882e10542ee84d72bb53d8e7af8f449ec3177426b91ac9ebf1b9472c4f5b9f520a847704f59890612c2123c873048e0c3279ecd9105423602798cc590542310a796c067089a458a795d4372a42117a444c91d11120ae263bc15d18ed287618f805320e602bc11a8a1c9e4b146c0ba95049e1b05640ae8d749de7216c08b4eed88f6156a76fc4871b9d04b6090812d24bd3b761708202943b03d41d38a1c9dab08cc6494ecb8f02151a75dc0c502be039a6eac1531ba93ad674d81531bc5399e1c080ee9cb308cc7a348e7824200fc04988e70115395e08e92069c6b182ca304e0baaa6105a6e5c1cd03aa4cca6d0c2331e2131063d786a2985b30b46204d95a07e41ca45ec1531bc918ce24a851503224e1a233c7af235908ce5f486330466119c3498039054e3654a659219055646d47ae8f132a3e179c33f8f07082e123431591f1117936562338be9046618cc04682a71caa372c6ca951f1b223c1c01c85e7082e22fc41f88b7207e0a9c93d938d02963c2c6d08df69b2b00e42f38417117e20fc45b903f054e))))) (q (q (q (ReplayFast.packedGroup 6 0x19fc471856e8bdf01b469a84a3087e189c243867f2862236c499848b055641240c38cbd1a7a15be0a795a28a2f3ccc10983d5088e439462f806d0946111c21f86272c3e0134a1888db1266122c155904902161404272865b08490f5622390e5010e145c7f7856f042230b446a88d3106e0a9405283d5000e313c9728c2e8adf157c243933b0ade235441b91dd054a052c7da81151bdd15be243933b26161bbc8024517888e439404385171fee0a941ea8c51189e1674285856e8a2f01b42518447087e189cb0f90e5009a021cad8943111aa236c41b893323ba122c0a482ab210a4124272942484273ccc04382130c72306c34986a50a2e17846918d350cba50c22f0d4490366550c79d90490e2247fa28bcd232a1a121c20080350966235446988b9285a105c2f085ef0a2e32f231ccf330426021c60d8f3304264d5c6398d2318be237443688d5117250b490684d719d218e465e809f0096321606291fb12b6031402581871ff20bbc07780ed02924a9a639d3571a46235445c942d241a135c674804b1fb2197665e863991aa22e401a84170bde1784a16840111a6145e04d8517273d084e043865d1bd2084c10888d511a620dc31c94491f46424c0038c848c7318e46394211890e0842109cde9010e54349ab88d5106e0a9481d90930426311a849d36f029630e281dcc7302ae052c6194de9890e4cec1198fc320765124119935711aa20dc8ee82a50296084c6f4503b8466121c99d8fc32a1a4d5c46a883723ba055c0a58e1a8cbb19742f14fa3810e3e8c0524c73a6de0a9c6394ff7810e38d232ec487267608cc7fb92cf11aa20dc8ee82a502963c6c754865d1bf13fde11992cf11aa20dc8ee81571e093ce603684a31e72512ca2e861f08863ce4a2582f10946102c043809f09fa13e484991f30a4a106ca0c8767090204a43b983e52b4d3ce603684a304de09ec7fb482d89d245c40c0851b2556494c2ad85d10f351806026806d0946102c04f84e922e2060484284430c3e3ce2006d03b09e6003494f4343818a0d0cae14213830201b413f946105e2084c30084e30f360e541f2882c8cbb567caac90af0cb93fde95e80b89fdf01b425195609e77128c205809f0a4e06ccaa1950b09013ce683c907b005e0c1c89a90489db7001c9724ed7888e468267dccfb24a53ade00380a49c6b4ffc647456f80da128c21f86272c3e13c424388db11a624cc467848b23fa15ba69ac5a31a7933ee28087132651339e2ce8d3e98bf168c2ce8d48978322b42ad45d58baa19124a9c5010216256a472cff70b323fea3ddc3052ac9197603684a32c3e110c32e87ba91c7061c4ad48c79062078243bc0c5229e05ac958902880af396c043805718c1143633f84e922e2177434c82a70ef2143478443d58c2209fc1ea450d8302156a160c29328b2187c1154057a34a1234799805719fa4cec9aa82c10a1a3ffa160c48d1e6633f499d8057058218248b88f40858312347998cfd2676015c1608877022a226e8008881854a3b8243bd00110e30a9c7d442c19e6633f402b91710c2221c435282c090e321c49ab88d5106e47740ab82a51f5d21c677382a71d8d1c1e062818480af015c78c462f829638b2306c2a71f2d084e025827f05e2084a2ffd12b118d1436214808725e1137620481810f5e4394274917124860ea6238855a8583027c0c084e922e217fc30683a91fae4c04929421381de00a4a2541e180620bc40258059058201dc12781111782512a08ac27f0c225182089d0e522e218442304057a34a00d4167850d06a2044c9aa80570d2633f4625821326860aa445c887f285a105c47188ab0e5217dc38384dc80af045404381e10426015c75b41e1822a337c9068d04822b00d4246889b10ee4c72089c50d0822123420181e119ce025c08a8ed702264ce40ac88351072254c88588c1106222ec39484d92ad61a04afc41158822021c02b8edb06a200d402c848d059e1ebc7af882f1186450c03b956b285204543178c5f10e1078602c8d351c6a33ec79c81e122d9143601a8f3b0a1a33f46258213268620dc05281571d4d14369aa80350a1a22046259343106e22e4052942d02ae052c26b8f0b2c3637da440c6e51a05143601a80870a1a312c02b9343106e02940ab8f108a1b083424682cf1a0a4d5c47288d511a6235c29785a311ea22e4460883119ee2204286915091cb4d5401a935728aa235446988d711722304418942d082e53ec47295769e7700d42088059091a100c04382cf1f4e3cec673805702ae254c9b7910b106a20e439488c1106255aca14914300ee18bc31681151fde4d0276dcc5f1db53cee7d3803500b2123420182cf041a3cec3498cfb02ae254c9b7910b106a20e439488c1106255aca149143268a01da79dc08719f6015c79d4aef808a573244dd17d26aa00d4577889aa2fb01649a188b922d921de46a94551172093c43b489b9a964d5c13f889b11a92bbe01a951115dd339e62f8ce69c6b09fc71a516d85e200d420b84151c4e177426b81492806469c9b74d359a6a3fc276bcc5f1dad424e253804b2b3a08ac8c79245040a46d495f4fef8822317a69ac2331a693f569cb954e98cf021c6334f5591aa4d5a64cc83126b9321664292e518691eee13f918f239e55a47fc87ba91cb4f4c394862f11ca505248cc8d511a6235c42888b91231) (ReplayFast.packedGroup 6 0xe9460f522d8a464aaa0bec1ab02f9018e03195bc8163123c058485d81422172912c409248544e69489138a4431244a1f52198eda120268ecd1d1085483635e8586a41303149718c5aa3ff06744ad51fd8ac63eaa8f2d0412671475e2498099207e2144005928ea39f02ec9b1922c9c1b38340438d649e23431478851c5a662386a8e1d5e51b61410e03390428013235400488d2a36b57242594e0b807617b470551b3840e18fc61751a789664c6c93e51a18466011a8c3c483266945f638a861ca2db41dca6d91f6a2a313a4895c04d2845424e22890e4a0db12549754165893a059281dd46d23ca1ac6315867f091a1ac27fbc6c3077a1f727f9c2971ddf0a7c7774fed98420b1a7ecc2971d5d3f061d783bb04013ed669192bb1f913e8e1dd82cc9f370eeca9c4f3b8fce1fb45ef4cef9e7633ba2f4cf3b1f9217a46714f3b8bce17b467842dd85ba580279cc03f28c501e603c8a1d24f93c96a06806d093a10fc4ad90390216492c9b54ef58a4205ac2ab46c58d8a09242ea4edb907e4cda1a1c52b06853386a80844900ce4c1c6704c7b98f653e275bc5d10c39399e29380a1081653a2004c85f207e002271ad32724a537ae24f8de980ce10fc32f808e9b9716bcadd4d3589d23c924acc835207e48144ac4d1d906e3062673d18718593386a80920929a5322e4ad93890af25032644c5af0a361ebc0c08558990b054c8ee4c81848a175c3234c7b8302031473392b298eb206433487528207040c21a8129256a191c0408085048a00ba639c7f52991319618a82e898bf19a483b4c5b818a56fc0509087008246ec62d80e3023a0c34ae28205045a00bc39e916898b7031484392692b3e13bc265941298ab185ca7f4bc397860032628c2a11de9312602582f1045d30ce61990050b2a3fca623c7e715e530de0d38b1c9867165c2cd8fea986340347f685a11ff930be34485da985b10249ac4c21a0fa0eec05c4c1f8ec20cea60dc617009e08aa60cc1530149305602994cc98271ccc3aa4be98d0e3c8a56ad35129f514de224853691c701b4251843e90ef122483946a9a6ae4c8c902465d8d0e4d6232bc087008d18e65708ad706be2c6a300c609088e108a2f7c5a10a8d178609b81848adf146c2ad451784c65152286cad515b60d7c57944f3a0824dba1eac8d526ee234a109c4890062072462a84b11b964772108c8d328610636223818c80fb052c35491dc80af2b8456b835315d900365418a8106a62a12003c0e9065203ba001c0571e66000c0038d2f090e021c108800d00fa32240ac82a7263a31d446a88d3289220dc61b8edb014901f6243851b096601f4286400d8422121c043933b001908460438211090e4cec1198fc12a1a0f54715400780063ccc02b8d2f0cfe021c04b800719164ffc46a883722420a94624821309e632240ac8eb7272d13ce8b891370c0e3f5c2864213810e001c108c2331901001e24380872676001c006cf29090e19fc27491710bba12cc15288d5106e44848ee869902961de4ad081131bd5001e1198f14800733f400182131e661a94043800d09e6145c10888d511a620dc1528fef185a029400382a70ade4b9463c8f39189d15be0438c2f1e7230ca28bc4f30abe121c352933b09660a9446a883723ba05240a58fb5120e3ce46f744f3813e128c243867f010e13a48b8851b105a177425988d5106e448434c82a70ef2156c0a491dd18b10036006808717d2316a006c4870d261a9499d8233001a178471683d58966052cb0c400d8466121ca8685ef0965000e1098f3307aa000c2798087001a34f42b78cbc89e7021c00686a519ce50c446e886d009a01b4251840b013e0314017861f088613cc28b8169210a1394964895a8a2f339ca1888d511ea18e428b82a31a3101ee12e807a8a2f33ac8d98ce089e7102c036804d013e031401784a30d263b6427984e509da1c5c280852b02161204a94814689e7013404f8c84801b1a94673943111a60134274860110ee13cc28b800d0c7333b41518d1c801b19fc8eb800c8a2f32dc1518cb089e719fc673943111aa44848b885dd0d321de427488d3226e181c7eb855b029232f40068d3e800719fc04385171832307c61084010bce4ffc46a88d3117213cc83693c50826304c60a800309ae57bc9cb8c1c8a2f121c352808726ae235446d88b9104a01b425184630c7210fc02586270a2e338c69493cb04ba195a28bc693006a4ebc677841687ab19fc04383d50a2e38d446a88d3106e238c32e8c2d014a001c618465d8d4a021c4718e3511aa20dc469804d012e01b4251840b013e0314017861f088619740528007273e318c2858c6491c71a9471a88d3009a19fc274860110ee0a9c63d8c330296003228bc6a507aa013403684a30816121c043809f2676145cad8943111aa20dc8ee814b0cba110c30f802f018a380232ec149009a021c84284e512a5145e352804d090e13a4300887709662354153883723ba052c70f43d58d4a021c1ea82a50a2e012c31cc06d0946102c04f84632c3e5174ad445178466311a1eac487267608cc78d823300da128c04383d509c6118c967961f087e236c28086271266042c8e143d584660f5428b94310bdf235441b91dd029637e228bc5930b4e16747e9923d054e3e6a1eac2332bde4aea109cf330426111c87283d50a2e3fbc2f7456f890e)) (q (ReplayFast.packedGroup 6 0x4ec84c896907f20ecc06e85dd231e491476c822b01c60ca490a813f0bce04bcb028bd68bcf00b4326861f02061b4c5ec860d19f2179c7d78cc5029a3372306ce590c1a378a5ecc58b16622f6472c8f1c97b3349c2f38d5497af04bc5dfcfd70aad04be8d7812e972318ec1ef85dd17212eae5d58bbb96760d8c5a34bab86ee0d845d54bb995fa19545584bb7967a19545ba4b9181c22cbe115820520452c7e2ee863b00260094115463b839e0ca417c870d01ba0384a58837f2a7e193409d80e30c76408c84c83b305c22c7c323864508164b5c3c38439084a1b4c053928f16f617a45ec4b1f963e2cbc5eb8b8b180e30246058b5b86c21f9c7d94b2fa5422c8258fcb5b1f662c7c3289474963f2c9432a8bb90fce2eea31dc32905f21c3406e80d101c252c41bf953f02760c1c31d8399148a029c58f91bb25222cbc9478b5b17b12cbe32686eb08c22eba58fc0e101ba0ca4a9f837f01a2038c09d94b105f21c3431d8399148a029c183870b165e2c7a5c0c5a11f512cbe16f8b5b251e1b4c59786e907f12cbe08881f703d6497c85e83f3016e3ecc3ee8b91165e2edc32a865118212cbe7d9864d17b62cbc68c864f17023d6a597cb2f0fd22efa5edc651042e2e047644b9197b62d165c8865116892f6e68c86551e7a43c47984b5b96b60d8c1bb8b3b0caa2d7a5adcb5b06c22d1c32a8b9496b72f6c3288baa963f2d6c0fb83f3163e2f6659c837706c22f6258fcfb3251e1b4c3ee8c0d25422c7a606cc0f181a1fa45fc52a18ca62ada5adc3f9103a1ba42ae8129010e2df45ad928e96fb2df409f4b5b995e2ce65c7836316b529161228b388c770b8401680210c760b7c126463b881200b4010840b0c9a092432186df0c7611745228a3ea1bf0d8c947413b86520eb409d931f05f1426e194840b25221e1a59cc24b0f0d04ee1d6832901ba2ce409d91bb21352fce29f853d16052e0e05a871b21bd2e0629f853d17e504ee5c190cf06520eb41868b8107ea037459c8347027603848fd8e9b07f24a8412691df8dde1b74a2c91bea1bf437c3a24b8386520eb45c082df07e927964e789d913d2279439290e2970307ac0f88b39875a2ce48ef8346967311c423b92b496671e1c23b91df1c6d2cc65988b33170215ac5c44b338aca158c5c14b3196662cc42b08b38a68701ac9f742bb80d60aec05b533581a203840718787291e26644bb93298a763ea298fc70b06914c3e7c88a8b0a722a227c8ca93161614ec58d463b849a18ec32095789a23344414d82a71f213446688829d1aa94c2e952953e9b4334646d08f968f0f0384a724399847e0e621d2c76105321e1c9d583a4879f0e6c1e7530783224c7a981c941118a4fda79cc153236d37ae0908f388cbf37ac32f41c980620722539c6c3058d1b1e23d859114e61b1c1de85b50fb93b6e347848091f33b6c47c53018b6a1bda97ad22d27c14a9e3e08fb2a403016c95391e8a30b3d8c68f50fda67205648c25035815e40fc46994ce951f063c8364a1d888e238a3a6c489116e22ec81f88c111ae143c9fb856309611c0681f8831143a450a1c0c3811e09024e22c8092870308cc67b42dd95220b74546871d0e910b7654892f515221cfc547874d2606193419382dd05f20e043a44399847600ba1c0c35114fe1c0438d8a9321fa0e045428a8307320f3e169903524020f3a547ca91044629f43a68a910c9a194c5438a8f0b9e4c0420d90a90d422a4c38d8748a6034c0454853038e7e29f4548874d0c9a194c5438a8f0b9e188420d9301a7d62a2297ad41d15014bae3b687daa20b146c3d193170ab2135c0a49502859b08f41664d6382a6358a833c445190d345e04f84a920cd32de2d1930f2639327e64f8cb71a2e333c244818909664c8c2874f1184663c126b4c95b017201a42824c97a92e37748828d6884b309647608f11189d096612c8f8b04ae325a12cc25904ba31ba972c17f1e814b8e5778f08a5a7102c204845ea59f174c1054bcb97960d4c5ef52c98af24b32962c7150e2214b2960c5a50b3e3ff2311c70b0e22188a95fc7150e1a13ba95dc40b2575391e0c781891c8d375e6eb8d74a577125c240439987320e6c56152b994b200bc21d810d0a094ad61a38349018a14ac42e529b88124bcc94d400989120024a6751b7890645e604b91b6a1771e5c34e91789fef287403b45b7893216dc0d49267017a42ec7fb8502a43b00c490e93928d3f146c8b884e9081212646e592af24a61cdc3b3869f0f654ac60268600958b50245624211a73e0842955c3b107ed4a9e46293b0a30f01648c3529f9832054c49c50cba75220bc45c952a9fef1c4c2918ff70b1942ee2c4858b0a4a3fda7cdc75f0f0e31ce9d5833c978f195410c8c72976708d416890ba96a70c9ca57478f847a3e6a3c5c78b0e021e3a1ebc32706190f4e1eb82fb07a52d4618890cb17650dce5a8835b06ea0dcc5b04b5196a62d441bb8bc696a70d8c1b08b52a1f71c8487d92e6a52f0d541b78367178d4a3e5bd8cf6a4fb0c0c18581288cbf019c22480432422023c857865f088133860218ce0a4f74a3c99193fea0bb00cc82e524b84ae3c461318ee49e033c047884f3b8fde3cea628c29718a1490e14f8fe8a367168cabe444b8492112a1e8c39907a11ace24a86b298eb18148d94c65866231d260fc0c525c51cb63968c64874b) (ReplayFast.packedGroup 6 0x57a233cc5c70ade172213fc6790e86083406e827702060b3c071827f04460b7c5d6427f839e19e43a1820d01c2037413b80b502060b3c071832912d209fc59783af175909fe13f8089043a4b4c3c349698102463c09483df1d3519e617b80e1016a0ca45eb83cd0cde19e43aa864b213118ee0e7802e84ef09dc09d92b30c7509de0a48d29020609dc5c181f707e60524071896916e618363068cc31a3e05546a5496985c2040c13b8b8303ee03841ef814901c647dc5b591851ec6330c0aa90231a96192ca58855c8c1b28647874277839e052405a813b01c60ca433586f10dde25a469494c717b20384068917104ee07dc1ef81210aba116c63e94ae84ef0524694813b04ee02d433586ef12d2531c5ec91710de21b9433182df01c60ca41fc8c11076636842ae91d10e7652bc3d980bd231e1c4c28f858d050e18342218c9e9b431bbc0a48d29027609dc05a866b12d2531c5ec917101c21bc4372810306522ee4a3880871b423d8c6f18f1102ae05446ec4da19822327e64f91cd1c0d34a607080a697b304ec37780b50cd61b9413b91af07be0384811864b0f6e32ec947464b840a08aa323c4770aad09de0a4813b01c60ca413f8b5305122ee4070855d014e2f6413b463b829204ec19480d1213e2f643239022816b073c08182cf0276038c19482df05c218ec17c80dd041a192c694927f07e6492405a4d29841a0b8416f82cf208e463c63280b5975a34a46d08de1016a0d8456f4de186c22b926d0c361158534a61b08aac979f08d48c64bad94fa2a2453f8a91016b08d405a83210e3e43825b6c819126d28660a8815d1c85192e31d80dd06520be4081864b242a3eb437286111b41192e194863b05f20b848df8205209a2db4811463b8e7e192c07080dd014e038c2128103027618ec50c8d1f1f6e2eb44b486e91b412eb6a638e2502a62a1a50cc63b0e7e038407184250dca038406e80a71b4118ee39d87350e7e192c07080dd014e0344385870f05c204ec194863b17b2408c32391af175a07dc0f583f30de21b6433d863d0fba2914a05858b198230cc1b08a188c8f531c0a281eb0c8e0f825d6c73b0c96040c09d80dd179e18ea5bbcb6f16ea1fcc5bb464b8e7e038c39a873b0e1a0b84081813b0652038406e82f7256605fc8d6855d03ee20741fc8307175a2e0c36c867b0c9651c40944d2795060d8c5494b7f96ae0d8c5bf4cbb86ee0d845734c1199763e9a606c56b283d2f6e6778d28979f3ffc71d81551f592e9e5d38128975b18ec9474ba792c6368a5d2cb1d161a15ac5504b9f888210f4250861e973b1d5482c881b0ab92e0e5c191d919852e0e5c18e2502ae37825c1c151029639da5b5ce311f3a05446944b5586c62d7c5a48b3b046a2e0a50dc2a71e4127765b58b770a722dba081c64d079a040a323c4712b1918ee5bb836316a9172e8fd864487c30ec45ed41038c76193409d80e30206037490a85cb0c8e0f844b494c716e6286c3b886a10dd62e448d78f4b13ba0ca4068846308b20204205930a972304842314a1b81ba286c31d4b738aba437428f8556967b3ecc80b82a71a8d2c7e2c58b311f55286e90a8cfd1e120a9c7a349e782ba3d024e9c9d314360d844f343e18c8e18ec08182210e7e0b84326832907e61ba41f085cf23be2e4430d43e187e60f84323863b06520b7c1708129010242cc811464781ba04ec5eb82e1163e040c31d864d0b9e191c8238b3d16db0f7ca044b3d8c76193408185cf0c8e1cfc06882250442073c952909b08120b04369861a8c8f092c811864707be019ca044b1f91be5284583cb3d0ca62dca46fcbcf0ca62e9a2e5c63b02061cfc06e832901a2089409d82df17ae0b8407181f7103a0fe41d98b1f11be172c58048df81022ee22e5c021003620740fb83f9060e25a43268129010e019c86685cb0a061c4c38a84cf21ba156c2e486eb0842186a2e5c3b3103a193421085cb0c361a6c35086eb16463f5c2e445cba98e207490a85cb0e22174430287b3097612045b6852f0a36237c58386531759237e46f8c97173a194c5d248df8e3e130ca0a8c9711be2e7c3b0882a96db170c5ec855f167e1c7c5aa876116da130c495896511d64ab4a0f87e7166d12ee23884bb169b156c2e44b2389aa1ddc38b4b1f903a07dc1fc83b3060e25a419480d101ba18ec32680e30252411c25e85c90b8e146c59184590816127c985859108fe10d42ad86a1163d2c8e19480d101c610243b88b9126161bd49d0812f88ea11fc3654103827618ec16f8bd705c204bc32680e3065226848c7924501c2037417b822b1db200b41028c0b16462d340fb881d07f225a46068427020530368239408969b2c5457187ed0c9a1d846068b41169a2de419086530e3e1d245c589450c3e446c3529366981b42641b08fb298170ecc8114c09810210e4039909d0c91301e1d7824920452f5e09d8bd715c92f6e5be81ba97b30ec41ef94c7235d2f5e06e94a115212ee60fb8128825f18ec097826f17720f7c1eb4bb9825e18ec13e927e825f177431d80e327be04ba5c8c44902512c7e16f83b307c2179e36586f4825f18ec02585dd0c7649148c78bb917222c7c32680e3065208ac76c802d025e0bdc40e83f9076625a4081c2df103a12f42e485c708b23f5c916849f24ae164437a81032b6904be31d85dd045608145dc8b91163e))) (q (q (ReplayFast.packedGroup 6 0xf845d18bd302560d94a638e2087c3020c29e8329016a01cc18383f70fca0fd40f5813b01c61c6c1f083210866194c2ab94b907f1155e0718a15142629145e844b98aca0eaca5344338fca14f438d94bf128e248456f83f986ca53121f0cb9b17520e8c09583650ebe31cca624083865202d4039830707ea07c40718a89065202d4039830707ea07c40fb83f907c2020c1fb81eb027620242194437920616a2219ca8b15221de46088b3087f30f8404180b500e604ec194830707ea07ac1fb81f103ee038c549880315162dfc59b43e1865202d4039830710320fda041c64d079a020c19480b500e60c1c1fa81f117e5020e3268329016a01cc18383f70fca0fd40f881eb03ee071c09d80e32a7e088411280d102420f340e791fb1012204c4f28b5b04962c1c23084ad09720f840418bba87c32c7c7d585030a461632041cb3f16be2d645fa89030b5501ce40d864d079a206c06e80d107f202d4039864d06520a34851808300fe022410e89d513ae00ba039c81b01ba0fe40398bf2825f04bc5a28b8c825f04bc5a0864f168504be3298655171501ce06e855701c602d45ec881b0c9a03441fc902307620f84605813b065254fc3d986b7025e27344f08081086602f40398437163e2d7c5d5865316ba0d8c5c94433886612e422e87710df12786194953f0442038c5ad49cd93c627844e6412f865254fc068902307620f8460580e313ea2d245b8812f25492dc6237947e9693020484e807293eb1cfc20584a10d9611fc23d917b254a10dc26a46b78e7e43342e79079081610e421a86b7261611f459147b386521cfca9f8225016a2f642ab881b0c9a03741fc80e308422c1c86890790d9e0fec0908b7713e91da621c8ed88aaf02d45ba881b01ba03441fc902307620f84071881307f61ecc86e86a10ed2155c3db47b381c6073c326832902420a445b892d30f6647dc23147b381c20ca4a57873b01c61ecc25c876721a9206e194881b0e762dcc5a480dd07f2038c5bfca890e3e2a425b9c80f0ea902de03080b6969302d440d8b75169203741fc90230762302c09d8a8b16632f5c5988a828f67155c8e884bf0a3e3f5c5b987b31db2081c3718c09185d2dd60fb881507f52d261fc80dd15212cde5418bd715222cc659d8a9493eb0374071855d07f2408c194812907c64c3c80249e58abe4b44598481b96ea03741fc90230762302c05a813b103627945a48bd901c62dfc394855d16b227d41948b6117322cdc59d8b950e6a33d477f94a31e012d2609d83f916ea037405a8c0b13ca038c5bf829b17b215745ac8cff0a722a4a59dc7ed177d27964f28b5516922cea5aacf6523563eba5a4c6e11e1d2cee7d98a93152a1f9c5484b3985a229f24f2c3290e6a20643aa481b96ea03741fc80b510363d941948a8d2a7e46ac7d7860b1e1d206e06e83f92046302c09d80e316722dfc40d81f707c642f45ac924916be2e5c4f28f4a903704ec194953f0446038c1fc80dd16fe02d41fd8b3b10362d64071855d152614e47a04b478cde0f3259dc0b507f60834071813b07f203745bf83e118222d2459d8b95179e2d1a59dc7e516aa0d8c1688b3a96932d241b18b4e98231c7c3928b9496bf2d7c1b18b9497f70c845d94bcf85a22f3a5fac32127d52e5e29c8b9720092e1e29c8b87172f1fcc3f48b96970f2f5c80d4b7581ba427a59bcb87166e15945cc4b5996b20d8c5c34b07960e2dd25f9ca8d1522195453e4bf19eba3564689829d1a3d2f660fb95f297af2a2c53d856515292efe3a28bb792c24ab25b8cbb716e10fe681183b102760524a6383f903ee2efc811814924ea50221fcc14920460ec409d83f9298e32fc5dfcbbf029b2f5c0a6815119952f5e8988cb2977f524c67b4bad9c9e3a2a5d2cba50a7614f45fa4ba597e214fc5fd4b6b840e1c5a5adc2f701a203843c38ed908ee11e4a488b22962705245f98f90954f30ec60e815118f12a7e7c48e1318de369c9838f7a87f304ec05a8c0b07c2408c1d883e307f249240908149298e038c54f954921ea162ca488aa7153a2c4c59e90d50e261d9c24f8502967b05245738f91025638da589c53d16260d945728b2f8fe64012589c53d1f6638843f9812b15c92a9e2c5924915c22c6458e8aa70b1a149486a8b5b16352a9ea4880d101c60ca424f849900e64c2c8fb845b15ed2a7e0a494c7153e428450c4a9f8c8e0a1c38787130f6a2a7c5708b0315422c6c095853f06ca388254fca9d0aca2ba4596812b06ca387a54eca9d15462a9c29d87ed2009191e5d28647154e158454f4a1999823eaa1fcc14901c60ca42ae873b295e0fe41038bbe939f3ecc7d5859b1f4d0fe60a480e323a202f409083f922ed191e2b1856516250fe6194814901c61574a57873b23a2191c99f847d0ed214747eb87870f6651042ed8073087218dc31f84bf0df90f861d7902287bf07ac1d881be85f3502c2c4427f986630c213bc1eb07c1040e25e8678816b02d4194827f01c654fc8fb80dd213e040c50c40b581ba09fca588329016a04ec081827705be0b8437783f917721b6437282f90e160dfc84f812907be1f744e78b2f16be437c5ca4b2f967a1fcc4f2c7ed1731273e5ac90df170d0fe619482f90e1a038ca58837f01a203841678075010204841fc8307039e51cc4f289d1046a273a50ccf1f1ec6340a4b4c0710942) (ReplayFast.packedGroup 6 0xca408081f701c60f84039838505ea2e7417885770a42146c1ef851f214e01fc11f8387016a0de41a885c708ae0e941448a6f2c262bfc5808d090fce2bf21d2c5c708ae19ec3788c0714de584c1d285d68aef01cc1c380e3070a156a1d2c57715a22b3c3f383a48baf2ca455d8b210aae1a5c10b8df2874b2b445678ac915862b3438d83a50d2e33c22bbca6f05a22ac203fc0d1020201cc1c2838700fe15dc2d78287099e2f022bbc10103ee02d42bb85d7103a171a2ebc5b10dfd15de1948073070e0e1408080e30f6601fca4880e10aee0f841d48eed016a0fac1ec90232376291443985e680ff04040718073070a0e1c03f83b31016175c2d78bbd0ab5175e039810103ee01fc1d9838507c20ca440583fd12c6302c1c380e30f664fe41d483292376368c22c840b148a110a03fc07305ea01fa11fc03d27cd01fe0398387070a038c3d983e127f20ea477680b506f20ca411f807f01c205fc3e683af07ba0f642eb80811036272c2f48af89397584c537481b9a06490c80745d7881e00bc2eb86cb0ded1f36207902323760824017407f8e22103c38a8041285e01fc3d9c47d0ab50f8608081f724fd08fe7eb8b22828709c4325410180e60e141c380e30ab901fe020807f24d502d60398385016a038c23340b587c21ecc1948073070e0de41c280b51816040411f95512a8205140a1801d076254e42c381c3010e0ff483e86cf058d1ece1f0832900e60e1c1bc8385016a302c080823f2aa255041a8881b0f6629ec5eb8a9315062a3454a8a8b0ebe0e8c39187e929864edc3e647b380e60e1c05a8c0b07c20ca4aa09551020208fc40d843305f21ecc35184bf0d120204481c2f104161e1a40dc3b12a72161c0df47b380e60e1c1bc80b51816040411f835107c21ecc5b6869304e618bc81183dd04fd18be3178aa107462b823d9c69306521b9437086e307fa0e5c1d88273249209fc317caa116362c645708b1d02561c6c3f38f9a87c30ca4039838706f20e1405a8101047e554440e92490b922bbc1788e230da21bac37184bd051a1a8c2ea8baf1dca04ec1f0423f87b640f2080c0b500e649fc1ed9022816b01cc17880e101c6109c039838508ce0e1c080909f0dd61b941f483eb016a55441bc823f1dca0f8471185c90c763a6211fc10100e60e14071846706f20e1c84f86e516da1b4c37583e907d602d4aa8843305f2291471185c9025e18ec11f8d371a4a353c92a8cea847f08fc12c8dd31d3a49547424259829638da11fc62f1cf904ee74c8e3b029e054c66d4101816a01cc1c382f92a820e141bc8351065208fc5b6813b01c6119c07080d105e2040413b824580d60912080c30702021a4c31d825914fa2af45598abb156a2ab454b871f0fe60e8c0958f9a8c772c4c987413b81c601cc1c3813b0b531a1c351455795222b940958aa288ff194c55e43e194fa085c546413b80e60e1c1948307070a02d4080823f16da04ec1fe86e7223a119c8dd909f08660be4aa0837901c203441788427048a09dc1398a4507c204bc5eb900687c32c4c1f0443388fe1a8a122c30704890f86a63827307c234dc6a58ceb1a4a2eb470543e187c2052c66682971ba50f8670982971bdd08ee74b8d490296390209dc467060e0be4aa081eb07da50ec35184bf08fe11ec344868b089a1ae42c68643027608ec097900685f311e43514245813e21cc83e423f86520c1c37083fd0242038403980b501c6109c1c3954106520c1c37083fd03d60f841c284670dc604041bc8245081601c431e843f0886447c06882f5298e1a8c23f847b0d16498443986b909f209fc11f8ab5158e0b4454f424580e60e1c37183852a820ca418386e107fa07ac05a80e101c6119c366810101a2492422d867b048a092ca47827f04e61f743b7871305f10f8603580b884e75504aa8858c847f2c4c7c88a89170e2a2a11dcb131ff902d607080e300e60e141208467016a08ec13c808916da3d3c57e93f115f108ee03982e104760bc49fe423b80e60e1c05a838508ce029caa0823f0482109421f823b00e60b84178828e8477093c3718f1b19fe00e479a8f2928aa318a05ac073070a0ca41c3830705c2040405a930e820307dc40e83fc816b01cc1c382e1060e0ca405a83fd103a2c4a05ac073070e07dc5894083971e2de429c8b8480e702d41948073060e0fd40fb81eb03e2020c1f080e30aba08ec11f80e101a209cc0808b130c76427c0138d3d1666054499a4101839e0e64a4889d9139627a44ef89db182214e407d810084e70dfc13983cc87c301cc19480b507c1020e19480b500e6020c1f0c30710260fda09dc55f25a2191a041c329016a01cc18383f7103204ec1f0843315ce04ec572808302762ab419480b500e60c1c1fa81f702762b8409d80b5065201cc18383f707ea071c0f5853f15321f945fa894f120a16a42b28329016a01cc18383f702762024574443387c20ca405a8073060e0fd404183f70fca07ac219853f0e4a0d943af83f912ba255c4a4889f0d6e155c05a832900e60c1c1fa81eb15451ade1d189ee8aaf2fd49f582fb067a04ac54b4433865202d4039830707ea07ac5528083027602d41948073060e0fd40f581f103ee038c2ae94c716790f860718b0b065202d4039830707ea07c40fb80e30aba2c0c0418329016a01cc18383f503e207ac09d80e30a7a)) (q (ReplayFast.packedGroup 6 0x3dc08c462f90060e1c1fb4623826a4492086c10d278118761c3880f07ed17f626493048bcf0e0c97c45d3851251c22b7c0e901da0bc40c2455d8912121c65544df8a9a13ba25dc67f092a234224dc627091511fe0f780b887f301b4251954a8743129c2d981a922ad09de328891e84b300c485c424590f22544a5f41cd8a7a1e2209dc9b10fde26a2081cabb1572193c55b4101806a014c24484b326b60e94a2b88d3046a0c7c81f8bb3015e21bc1d380f511290386309929a80ff01fc1948065025101ce58c8b1b0fce2c72032c073070a34a403983e901c201941c2838701c60bc412240e180ca040203fc12100e60bc403f40b59dee0a7c67c407f81c60194039807f247a02d41f58385070e091205bc2591cb902d6039838524e901fe03982f100fd020e59c8a7e8103021c05b83fc80ff040c03280b500fe1cfc039838506f20e1c1a8832901c60384068875501062bbc1d083f90936188433d84110812534c040845309760ff404386d304ee2df4a2c856f0fba1d6c09d8a910aba2a2c23f81cd0d2e228c4558a8909be2a4a0e6cb61039a2d5a23fcb4f1696073629c8b2e8277157409d81cd08fe174c55a8653162d073658c85e71d160734551456fa8b209dc349855d06a215bc2fe8b190bce3a2c0e68a9c8bcf14f42f345fd8aba04ec23f85d30c5d11fe23f8b268ba714f43f98e371d3e052c6a8456f8aba18ec5498a91165e2a2a25dc30707660f6448193a10dfa11d4365449b80e601fc1948755070a2bbc071810300ca0e1c2e785d309360f642ae824487f31cfc1d087550c3a173c2e983f907b2126e81191bb04990fe63aa911d0dee1bfc24d86ca87431a6c75b4083865201cc1c2807f01c20194071866b07f2029c3358385070e1574041845685eb1ddc8b442458c76115a081c07f0652040a032c07f065207dc40e80650207088c170866d07fa0c1c1464065903a07dc0718073070a0de41c3832901c203440818245065201cc1c3838503ee038c40e80e105ea2bbc178837900fe01941d087cd0e7e108425d856f0c421b8c33c456f83ee0ff41d887550b9e17f42b783a90ab602f428d8c97153515be09d84570ca6375446f8ba1025632ca17ac56f03ee20743e68073070a0de407082f1014e170c17a85271c4515be40e80e300fe01cc1c2838701c20bc40bf856f03ee171c25e842107fe1bc42abc9cb19f912ee039832903ee0fe2032c1f70652019409442f585ea375487543e18fce2afa032c073070e0e140fb80e3103a040c0708073070a0e1c40e80d107421f341bc808f00ca01846058277298e2ab454b8abd157e04ac3f38e3e87430e8405a8aba8743038c05a807f0e7e01cc40583a10b9e196c07082f10c42206c21084bb1df50e8640580b5074212ec40d8efa8743202c3e6881d01c602d403f807306f20e1c1a883e105e2206c5848acd164a2ca45728725046a14fc3af83a121862294454888512be0ae43c686a50d5a1a4c4408b2b21ca0ecc31187dc87c3202c40e81f7016a01cc1c28379065203840688245014e21cc1ec902307c2155c659487390360ff41d885571969206e1688acc90170ca440e81f70ea91f3619481f7103a1d54039838514fe207407180b500e60e141bc8387101512ee039832903ee0bc40688bb901c22074071807f0e7e0e141c383d90cd612f425d85c70b923bb43d9851b24a61f32405c1f706a229f45498a9115062ce419082350742430c45188a51292221416e82b9150e1f9c35284bd152a29b45a647cd8f9a18823aac3af05be0ff234bc3a1067519ee210862088af33fc212cefd05f70a5c75842f5913633fa0a1c76f20c902d603f8b4708ad01fe071807e810b01040a140838cf6277203fc0e100e60e1405382f5010a109417882fb016a0e1c03f80830d2e07dc31d469799ba33442f88cc881070ca40398379070a02d404282fb05e2038421282f5014e01fc0e380d1048a020c1fcc3d9174d020e0418ce31a560a646854083950e053c66285f1196101fe0398387070a0bd404181f701c2029c04280d105f601fc1bc832902520fe413b94c719aa32f40a78b350312328a17ac0e100e60bec17a4245a98e388c13b8ff908e211dc122467b8cf614fc29d8be68cf72f9429e8be28bcf300429d8bf68baf249c73142fb86520bec0fb8129010a01cc1c285e705f607dc03f80b506f2038406882f107f209dca638a8702b246f41528eb4816f0ec41d780b687f320749c785c885f701cc1c283870c76175c0428073070a0de41c3835115ee2a1c57f867b0d2e2c845828ae30fe61c6c3af83f912ba255c4a4889f27d60bec19d467b80fe02d47a845d7810a115e39a807306520f343aa83ed07ba04a481182791b450f8613b81bf094e56321d2c489234d0bd61c280a700fe34f2042c3a505ea01fc039838508ae0f842eb8085014e34f42f3c07f016a01cc178889a8baf01fc05a8073070a0ca409480e105e20fa405385779d823e341528d0e88af01fc0fb83de87c301cc1c283870c75020e5d28082874b01fc05a8073070a0e1c1f081f701c20bc4053863b07490f8617a807f016a01cc1c2838701c20bc405383e1074b3fcc1d243e18c760f7e25e85c885eb01fc05a807301c2207417a43a59a9a0a6467542f5870a0bc41f583870c76029c69e82f5054a0a5c7c642f59dde3b0203fc101103a) (q (ReplayFast.packedGroup 6 0xc405842f98062256217ac49f10590b9603588e081670c1405942678d264682001c1c700050936248851283df26b4095cf4b05ca04ac0168019004200ac4d487f3291d04ae0f7812b05ea0cbc3aa8995081612f49f18021005a102422c8663049a116c2e3840d2816099c4d883b30afa018c18642f5932a12f40f7812b08120064010840b05ea2acc5a742e583de447c4ca427783223772095c1ef02560b9413b42f584ce26c2172c1f50a9e00ac00c81f701d109de095826708ee1034237840b04ee0c241d983b1075a0b941ed8a67143e27dc2c687350a0e2844528835f23f909de13b812b06620fdc0b9812b04ee19a417c82f524920e4a17acb3506262cfc2ab427787d204ac198802d003200ac33482e106fe09dc60980ec84ef04ac33483e9005a0b841bf81eb03e204ac00c802b03f60cdc07741ef84ee263a095c277131e3d2c4d487f304ce00b400c80210056523c7a587f3062a05240e38477005607bc0fb814112f626c44b8812b05ea262a095c0f507661d7c1b283a30d6e04ac451855f27ca57c45d886c3134a08e44c14315964207d44bb4313875a0c941bc83f685eb0ecc876426784ce26b45a28f4a85cb11e423b83ad05e9099e3de911f148e19a47a587e904ce294c5b58a3e84cf1ef488f8f4b0fd2099c51e854f1471099e7a587e90f7a10342058a3d176a19343308675148227ec11b924914120c4c10c82671476140ca4892c901e626f44f8872d0756412a133c219062608dc7a587e9147a1c8c3ae84c3110e20a443c831505ca099c4de8351059e2f62443c5cd0e110c5618a882929791ef63de82771e96289c5b58a2084ef09dc4d6454f803200ac19b8c130a9e0cac073427796ae3d2c3fb888714be52d44ff82770cd2294a4ffc673147909de2ee89ff005a006449b8b4d045a283413b8a568cd319c43348b42910f2dcc5ab454f881210342a78b6090cf219c4434a2794be28dc51887e9144d2dd65ba918a970b1ce45bfc409081a13ba5bcc40f081254225bbc40f08121cc4334861a967f00b400c8b3f045d2dd65ba8a670fde296a5bac7f90fe229c25b9cb6b13292db633683fe96d710242058673097a11625abcb571e952d8639984ee969b103c2058b4c96bf2cdc4d24a1b99f2286c78240b5816a3f225aed5792b2511fe010846f08fd2d6e339899496b3103c20586bf205929d611b90e294bf2d6453a87f114bd2d663fb87eb14cd137e39c84de9533364c54c8ef696af1fd44d44b4f8116116a5a6c6bd0c852d2e181909496931d948b44b4788f211bc559832d0eaa1b2a5a2c7e713512cbe204840b165d2cde59b897e9687103c204802d00324db4398862096834adc67c4b3f8ce2089a59ec1531c352ce60c7928a85b70cb416d4b378ca626a259ac01920e12cce247803926e52cc62479178965f11644ca4b278812102c22d8994964b1024ac9481b84c6206a591c62b13492c860168019004200aca474b1f894e027c2928eda962709748654167807e059c0534b0b823a48a2584c30522292c1e050852124e52c162d08eca84a703ac12980e6960719c49b64af980a64a2a257c485095d2b9e315921c95c7203c3924adf8a465102568c52528812b3e7d9829b1f0d073638d875d03992b0e2a9921a95730ec40f383f495670cb4170911c955b1f9c3ae935e954b19545fd4aa1870e204c19282df2bfd2a7e8cb80292b7d09b6ae8826c953b3e046338dc291230ec41d780bc90a71c6c3f9874885b70ebc16d83fc8f5b1dac858914f21a91e2e3c593ad05c91c1608587ac8bcf04d41db85e68d731cc46324319863208dc10c872b05ca224443a82d704cd13d619187ed01ee52ec429885b216e254427a87050e910cf690c86b8825704ac19e40bfa53a02fa54dc11b00fd1c0e25e866b08b117ee14b8cf88bf317e438185fa8bd317a45ed4a9985623c8a54bd38b0aad2a265aa8f01053a33d2543d49f287929be8b48fd71a2d29b63d282f1288d227e8b8889f23e5291628f87670ab5285617880171891284e3cc87ab0ee2185c2728b6b189127d62de949a801740fc33f88510016418a125c64913d6092c81c49ef8f8212442ffc62b0bfe55aa4f4c7c1157d27963539550883f147428f91cb083e139c238847b1fae18dc2ed801f087d278ea3280ae93c3300c60287f517c115460f9855093bf01342748c7a93bb125c2268de893b70c94196822c93b30c5c87d479d8f221e748b449d78f321eac8b449d58a161df493b403384ae00cc40d49cd8ece454a4e5c30706020a424b1c5812849229e11c86ad204d0cf61d1833d0332219c45348b18762070a1cdc39b1161257e244903492bb000499249578a4e0502493c5a70b4239ca46cc5950a1623623c6c4450f19247e26b94d6920720dcaf648e980ce113c04848df8a420314974465f8086197a468c2991ec922ae68c82971d8d22a628793231281175e2eb8cca914b18ac58b489f818e012c0c082f109c603ba44dc4990a46120244ac7ef0ff22e2216ec88f128e0b72439cf5f11a921be2d89104908330840df464180e2190421f481b80a64ea4420906290170d6456e47cd809a109c91680e08a670264299478d99163c923c4c1d311611d6e38f8c0d11d21d22392c3310ea51a5e1d98bbc8cf70bc402595de86ff46fc1bf43378e660cda33cc5250b0d18ee1c590d48233) (ReplayFast.packedGroup 6 0xac00c8021291e26b40458853129a21d4134820d011e11dc204946b0432038c4cc855506e107363a1898f05fa19340e681ee85fb03cc00c8021025607bc3a1808f081e102420584590db6190c5af81ef02560c844d6871b0fca01d4a5f8945129a446c43a83ab05fa09a21d5c1ef081203cc00c80210256023c20584590dce0e7e14c900e86e314e414c9000842b03cc00c8021025607bc04784090816207425e870308b219341ee898f03de26b419080f300320084095808b134608545e3897701ba261a10ac3710fca1c6c3a389471242201c4d8839f155a1e244cc897113b2038c4c341cd8fca26a44d6871b01e625fc1908747128a446c3aa802d003200840158809103a26c4a4783ab12f607341bb835106ea25dc55c8325130d07363ae871b06421d1c4a38921042a40dc0e68987133203944bb412b935a04ac59386ed25a626521fac0f312fe194459b8b7713450f8e2af85610a7a266a1eec0f312fd07de0fb905087731c8409a434b8e620064010808f011619bc83f421992fe261c10c89a2866b15944bd431b8ad62862079c9ad105a03cc25e8994859b0dac39341d5860a0c2c14841a188ee1034237840b09fe0586281810b0b1903ce0b0812b105a1b9c3f9875503420b340958161066a0764404832d01e620b4237875508ee0084015831b03aa0fd41d88c21075a16340a38c9712f50c6e09586e7152d07560b0833503b204ac3aa87f3105a1b9c36d846f081e102c87f881910120cb4204802d003200840158271069641f418d81d5070a08bc85480ec83ab267c0ea8976869704ac1ee8755058d0cd6079882d02561b6c37387f3049e102400c840b1d1e3a4c7408e7b1d2248cc8388cd4859b04ac3f2840f081643fc4d2898f12e20cb440c880905220ee44d489b1047a0c8c3a4875d0696260a0d0c16101e620b409586db0fe6103c20590ff078607642058e8f1d262c8c7404161905a11bc25f87f30ebd04d618b9405283903ce416846f097e1fcc205840901e6022422f40f3838e20b4237812b0db61b9c25687f3081e102c87f875508ee0084079832d103220241f183ed0772158c05c858d059a068409a8fab066a2944524856513e504d63aa87f3105a11bc079832d08ee04ac40485630b1a068436d83e3004202e416681610dce20641dc83ed038e12b4207840b21fe0064780836320e234044dc8135142d158e3aa80f3065a04ac1f68161101211e423b8777081e0064206802b157249a438b453d881a102c085850682c304ac07983ed07c605841a4434b92c21ab20d0c40d081613fa0b0c755105a04ac07983ed0696202440c86e70fe6103c20590ff08120064206870b0c3614f40b081a109fe29345278a4b0c9e2fc20d0c47708de06842c6453d825603cc1f183ed068d0d2e3f9812b105a1b9c079881907720f8c36d875522fe0d2a1dcc40f08121c6438d87230c3629aa1a5c46f08ee04ac079880909e2161c1f68819065a071c41686e7095a103c20590ff0eaa102419a8fab0a7a0ee41a594e7210d14f623b85551ffa1e1480443b9825620b4373847708de03cc40484f10b0e1d54207840b21fe12b40e3832d10320fb419a8fab003205846884335826a27242b089c0826b0cd409587e5026a25144a7911b120a0ee452b8a6714061d7435643b982561f942b085630b5a27dc29e8ab913d90cd6538856114b50c6e4e289c913821cfc4e3413586461d22079c1c7025620b436d84ad081e1d542068021040203cc40f83bf026a157c99687d103420b3438b8719069e04ac3f28335063626a43a4894f120a16ac4cf41358eaa20b409586db038e03cc40f82010f7a266c23784bf0dce1fcc207840907724d34385861b026a0cd418d86690e361c8c535431b86460c6c5164669838e0cd409587e50cd21d244d44669838e1024205894f104e04641cdc07508bd0cd64dd89c7137226d41ac839a826b08f433440f3838e20b423784bf02561f943f9875508f211dc207840d08160cd484188050aaa04d43bb87170e321cd40798309291a140c3e48999005a0064010802b13621e3ca4740f388de12fc969812b0dce12b454b80750402071c09587e504e25714a9c80f30e891f265288a2314160dac5a8478f8ac214e47fe4745805a0064010802b131e26c44b8948f13360c6c2b08908826b080410183b7026a0d3c19a94b68e7f1c6c09587e5081e10243c7896712921d14a0e864f136e270c111873f0c411e3e3ae812b0fca0eac4d986ad136a20a43c786a5137e15843e446ad8d5a4d9a0ecc02d0032008401581d8905b1fcc59741d9931e523c0ec8970905308f47d147f38cee26523dec40d081646023afc08925a51d563aa89ad025617a620480190dde1ba43798b2520e209f47da8b6d134639642f4475588120064010840b135a04ac377875485fb04ac3f2840f08160bf411a82370d6e260c4d289b1205a1a945f647558de62d72364c74312fe0b3c207840b0dba1bcc3218b25134a2d7c03a8a748d6f103c2058235046e260c36489a48ceb11ec9a34669877a29ca330c0c3161519060bd89f48c5f103444d461d876618ba195c32b0c3915f60338b9e8a9f114c8334513864652ea133c4ad04cd130e28d8dca897300e420b43ab8fd212e21bfc49d27010de63978ae286cb133c4b143378942190218ac3b32c0d04ae3bc812a8163)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1fb4572421980322ef490c87de826b120c09a8940842b0aac9e141f780da439c25182ab0936110a0f7c3a71105076618882cc83af0a8c46841cd9532122a0d0c88b05b105b60ac8b388277195c6e24135918a10ba079c0350749023e4698940805b12cc4ae9372805705b40534027853634ba010c2b1150d00660138b73004200644ca4021862a009a00cc4090816009c25e845908b601d433b864d042a26a44cc802d12fe1c7c00c86b705aa438a00cc08f16921cec5f58027097a00ac204840b08b20064010845b2912154433186770c9a1c0c10a8a01140e28144fc89d106d20c62016c215005604ec7a5402b804e20440474027804e263c0168019004200aca4780f3011e07dc3fc821881e73d2c04780f30f261e7c8b440f3803241c404780f3026a1cbc0f7880d1e9504d6016802b00320084a478027131e0b3c047840f081226a43fc8f4b026a261c39d86e90dde186c4d185e90e3a1b2209ac027131e26a418e87f9011e50744a890d3205e24d44bd898b0bce25dc0eb836907a503ce0d08f4b026a03cc047840f08162034400821503b243fc1228027011e11dc206846f039a179c100858d01be0a1c4d489b112f6266410d899a839b00b400c80210056523c4d489b1131607344c38bb728390916013808f071603745a982010446179c0168019004200aca4789a91362262c0e689a3134a1c743278b3a83b306847a5808f01e6103c204802d003200840ec873b01ba022c122822b0d42186c3768b26848b023c7a5879d0aad076613581d884370c743ad41d983423d2c09a8409003211bc015840b01da048459384bf0dda117a0d0c02703b2263c0d0899e83b3023c39781ee826b04d40ec81ef83ee267a0eccf4b03b2023c40689a883b304d40f78f4b03b2396a0f7c74303dd0766079802703b2037c06e899f131e1f94047831d03a226644c393eb12f61c7c4a385e7111e262c1a982e6826b023c39781351352267c7a580270ff2263a09ac135011e1cec4c34135811e1cbc4d4808f0fca1cdc38c8027283a04d418b8947111e0b9c10d836714510856013898e83df009c0478b4916e903ce079802d00560064010948f03de07dc7a5808f081e10343ca41f7804e263c04787f1169226c20f7c027131e023c3d0872f1e9606863fc89a881e7023c23b802b25d203cc013808f005a0064010802b03fe335c4c5898f12ee523c1ab8b8526522662079d1af12ed009e10a80f3011e00b400c80210056266412281c704da009c07183250c3a25c44d881ef06560fdc4d48815291e073427a81a1133507be10a808f004e0c9430e89b104da03cc4cc80e3048a07dc4bb8019014e11dc206846f08160c241d88c1f2c1a07ec4bd85070a9a0c6c4cd402784da023c07989990e7207dc4bb82150032029c23c840f005a009c010846f0056261c5bf854d291e07bc19083ad2346262c1ae8b5483df00b401580190042023c07989990e7209145bf854d291e14bc4c381c70fca200c4d881cd086e07ba190c26d011e03cc4cc8739042a3d2c1fb8331169226a43f689b084db091404780f313321ce410a801903ee029c2078409005a0d441c383ed130e2dfc3d78557041a2cfc11789a90c36193449e4245811e03cc4cc873903ee25dc10a8019014e103c204840d048a1c5c3cd9086848b103c206824507f5085600c81f7014e03cc047840f081a08541f983eb133225dc39c82458e2e11dc015876b0f2605148d74215811e091439c8b4913620854136899e862b023c204840d09bd09b60478409081a137c122426b970a023a122c0f3133107de04780f3081210344cc87390aa613ba0f7c08f1e96507440789a881b742dc06d40f381e6023c0f781f70629086639789a883ef1a940478765049e103c20686bd0e2e269439b872f0e762cdc4d189a9130e44cc48d936083df26c4047840f081207bc39b86a10c3619ac4ca41ef83de08544cf8b73135203cc204840b1346265432a84bd03ee260c10c88a7134a198c22c421983ee260c5b989a901e6268c48e8879154907de0f78b73135203cc4d186550e3e093c04782df075e2a840fb8987043225c43968a5d0e9508567a5808f0fda26a45ad837883df204c04741cd87c60cd2079c97f01e6023c18a89b105c2204c4498f4b135226543f68677133e12f437e40f392fe023c207840b21fe204c4498b471e9626a40e680f3169107364d88b710fda43e423f899e8257560468340f3811e1cec39b82e1005a00648458b3513ae08bc2ab408f839a03cc00c80210256023c0f78673135107be12281cd01e60064010812b011e07bc10a87550812102c22c86db04d609b41cf8269135204ac079802d00320d2c17ec3cd045909b612281ef01e60064010812b011e08541fa426b9ee63e043158f84848b03cc00c80210256023c0f7826b134907360798019004204ac04781ef04d608544d687e500ea1d54204871b039a0f7419082451ed23e0c17e864d0cd609b42f88a6885fb0854204840b08b21b6c17e426b881e102420586630c861b6c22c4245864208dc329824504d50bf6205840f0c86102401680191f02194c32a8a6928d62de411341cd81e60064010812b011e07bc10a81cd12fd09a67728ee90c563b4a10ac40908161b843738458839b0c840e682150e8607bc1e1881f0d6e03cc16a898316b22d7c0958075005a) (ReplayFast.packedGroup 6 0x579400746699e3218b62f48c4b0072003c24191b72a664dcc0a481570bba135c50a8f0a8c53312c7a945ef8bd2003c14d8f05000a1d1a275c4eb2585005ea25818105e2005a2f3c4e90ac2227a2f2c025039e089a084c687014214840b5914f018a11bc29c8c1f0386042407f81052b3e134c97495408bc7097429387028b971e0c2f286988b5b28547b244138bd6136c209446989c605d4234457f8b2a420222ac52b24710a261788173274a03ac01484d72bba312204ad05508aa007c14480948af713843b845758b5a4c4a10ac00f095a10a4020827d2af2470410a82e28a270054a0044a58d161c9a23dc68903050fae26784fe855f0abc3e386b484bb12942c8847b0d95003e00785e8841f23049fb84f1207e143c0c384a50afd001614d8004801f3abc007820f04ba5142107c00f0746083c45986d307d5083e10783a283330ae44338198898f32540438dc687db31fc0438db687d748047a443a3852e3bea098c159196d00164a088d510be20dc241840302a614442f38c190002001409a9399026218a43b183a307d90ab67c78c4b1ee10a2e26c85ca84a3147c237400f8bd2003c757420f8bc6365a007cf4511661b9477d85e9052e0944107800f053e1c8c6214251841e003c8d28251052e0ab41458e5b1896115a156c039053e085a145c20f052e3b94774828b1b0d096e8fa8dec84a3083c00782971dca582420587af05361b34766421789062504469903f118241149c982ad0755083e241800f00720a7c04b83eb096646dca99937311ae0a5c14d8831041e085c263825b0e52120c201825084b7234c460848300724dcca998729012e100c12d8c4e898f234c460848300724dcc26b95330e5217748db8149012e100c2978467188a096e56a957701b618b41264217895a011c39d420f801e00e414b9533236e025c107800f09064dcc3948403042e094626c853b0a6a1a049904217a34a115a107c4ad07d6120c01c829f08220a5c2f7937309ae54cc2ee91b702920a6c2338ea6801f46943c28d0d0f0a19a47c287851d7e1e243c787870f0a00dc1078e5b001e3e02107c48301f357ac25888d5106e4cdc7be400f854a00dc04b8483095a100c0e38f830c123df4026842318da01643708f870b424d2ca2a918711aa234ca08825b04a2083c10b88c102a6003c4d0957701f2131c339931910460e5c3e188550a262fe460785bf0aea15ec19e478f8f0a3afc3c387851f020a949978f828f131e1c3c28ebf054a3bfc9378f828f0f3da43c2cfd90bd119a677d85e9052e3b9414f86688eef3d1c3b5c29f1df51d9e7f48f828ecb51444a088d305a24e8a3afc9430bd11d7644282b881f740fc46080fa8eb7021c6cb4755806a2c4a3a4c7a50df903ee287904527264fdc1d3823901f6066447688648e8f567c6fc4745852a3c123a1c50908dd04b609681f88e7f583c97e473b9b5630ac82e8d8a8e6f16546e04735808e365a145d265051655fa398cc25008e31aa396d44d03451ade25286b68e4f14942374723806a2b54a2a8257046d1c86062962b1fca431caac84cb04bd1c7e2e483fb078a2bb2381d54304be3f92377c03528ad1b267f286ca8d6f1494347846e846f00d42419455046e0eaa356c5e70a225372342c5a70b3a355a33bcc4d1b0d19be256866b808e3712334c6cd1dcd176e2ed8fd681b700d406d94548cbb4f9c0eb46538b4e40621e4c59d20150f161e28f8707923d92328c303048d190e28d84a708dd18762d3859d2049186e2d3859d1de115fe2bf85908bef002470845f19e3a4b846c9413b82763c822f7cd8b0cae3b4223fc0c5183e11fa2f4d1a519f90f161e2919e8bcf026c98645cb8d02225a2d6c04304fa16ae3b8861709c24c9c351879706b915fe3e985c927090a2622a828900861844a1c80e30459159650986a28033006458f4563803249022b0c01914890cf600c833c8aa700644e645518032538a2a0c019241d091e00c8246821b0064086439980320e6207ec01901f914f600c87868a73006468b450780324ae227ac019256913be00c928689bf006432e44d380324a92268c01928f9126e00c9256890300643b3447f8032217223cc01920c111de00c857e88df006424040cf8032033a017c019005d117e2c1821888b70a7c7294437a8961164826442f8a3a147ca209550881f1ebc205440da3663a7a205cf5f11aa2502204c051231e47a42ee88c307eb22e425c43eb89120faa1f9c2b126b50fb68f0868487d74f346ed43e38eea0d321eec4d328810f4e6bd859b1afd0f0e241952326e625049f48ad528aa173439488d7046e20c49a0831f27a50de601a8378849b093446643af8d9e3e1a1d5d52326e61ca491d439f8906100c9ab867f12310de624189412612120c4a094552a464dcc56a88d311ae1ca42e688c1106217dc9ba93d3122603dc18f8ef281b7120c4a0952326e62b5446988d70e52173411b88c1106217dc91d957727a6242c07b80da83df03d40f7437191ea17ba1b4c11d00fd0d761158229040e1d0438b435780320314026802e8697057ca63433599060cae0438db88643482c8ea431b8322124c0a9928a86331a2492992be862f133c26892730b950c5639e919285cf24942a042cd8fd61fbc594428780b6123c4238005251909b69918a8e84d7545434a4245a62223ba10dcae115d2)) (q (ReplayFast.packedGroup 6 0x3c620cbc00f00024a0c2f48093032e0a0c30594610559065e00280010126083c00792831e3d000600081970bd2003c0f189e71e11065e000800f24de00142f4820f1f0249bc14d81e31e1d00060028001001e17a40cb8215001e182c14194610c9a17a413083af1ec909862f48039012e003c1068483080612cc9b9953311aa04d426d825d8a6a0a2a0cbc00f0c160a0ca3085e901260ab477b4001832e000400785e9042b3c6c0ac815302ba396c6fc85ef1e09000600785e9042a00047c5815902a605743458e5a8003001431680011df908562f4803902920014007848326e654cc26b85dd142a17a414d8f0f0bd204d43168000832f001410780931e3d017e1078fc680bb498423740018bd205740a9848326ae234c460926311b62094499888b11aa22e49a9800100ba017c900862b012e003c106840326e612e4209853509b2177c44b8683209e24ac415886310f60aa41578197109a441c13082d9063a1962107c5e926a64d5c0009310812746dc2f44005800a024c7a3412fa07e143c0c39045055609740a1820e8127003c2568429012649bc2ba812f001e09f40498617231e1b4c98a85e905e253c434c8e5a825f003c049926f095a10a42ba800f04fa024c98a926f079a0104369842905821dc43a084d70c2e463c2f4848309ca0394a78812f1cb64074098d4eb0261024e007827d0bd212b4214809302921b4c10a86e5011e396c0ab814b0cd60dc47cf466b8bd2103c20588df1c51085637280930da6021c2f4866b1b763f440ac82151cb519ae007827d0bd212b421480c10d3216a60478e5a818317a4007827d018251821b8c6e504fa10da049c6d30bd2024c5988fca8127021c2f491b71b75023e0908092800b00140478f4685130d0c8fc9558811f0a240478f48842f3c4c0ae8f52811f023c941800e811f085c2f4808f1eca0dc41d7c15d1ef90dc610b808f1eca3df4007877109ae250446a88f5160a0eba047c217001e1dc430b84e509da0dc404785e9001e40fc460850f2726061c313847b1e8205240ae81531bee496438b4289801e4a0c2d482891f09078e3b884ed09ca49840f14289801e17a4241821705121a1c3b884d70c2e1a8c3bc81310cd6369a2d4c5e90b5219cc364469982b2055c7dd46738b52003c9378617095a021434c8dc700c219be7f6907c8b53003c2f48483042e19bcaf283710ce617a21b8c00f0c2e085c2d487790ee2135c2f486cf1282235409a8371159d19ce6df815d1b6119be343877109ae185c72d866f0d461de4098829b1b6519be30b85a90cd71dc427684a9013e18d624086cf0f69085e10b800e8acb05cc62482f1024257d210bc68703c7185c2b240059e323d1c0f180050c9a18d436682171e0518d62f4840b0f521e5c007866b1e0618d45378da48cd717a420786cd0d91078e0f18f18875705740a991c51f550ab614d8f0483c717a425681e3008e0ab47c68dab0ce6314c72d42ad800a0ab4256866b03c717a401c800f000a1934106848303c60ab4337903f118241149c98239075519be2f48b31116e234c9cd8f590a763bf2156c64d042d078e0078005050617a40f1866f1b5a0ab4abf8e5a8cdf17a433786c985363c4a337c00f0c160a0ca304669956a10ae16b8aec8513396caf28da483c7003c3168e5b2bca365a09ac29b1e1500160028f1882131164aab4005800a042409a87031f0504d609a82171dfd04d62f4840f166200e4241813505123d9209ac5e908161ea43d18779081e016c0078941278654cc09a88d511b62b3c16985dd0c4e193c47f847b0ffe3f5c2c9892e8213001433785e9001e103c20587a303c604246d48f951eca3e1c04f95e5095214e43438e5b07f615442a583c502ae2d8a084c5e9081e003c21581091cb60a6c8e1442b8bd20a6c7de4109838e17a4207800f234a04245c191b682131a1c23c810883c717a420780390906078c7b2834ba36e0a269b9815702a2135c72d91f51be9078e2f4840b0f461de420780390a5e003c24189412a664dcc46d88d305362b3c2ef85eb11fe23040f18e5b23863c4a0f1c483078a169c3ff87fd0c9e04d4215805d119a1efc94c400585123c8414481e31cb619a478f8ef700b617a4007894117d24f0c09a88d30556189c81f850f1e463c6c0c380051bf2480c1a5812108e2567c364428983c6396c33482890e0619ce2f48b31001e3e3479c815d0ce6385a381c5e91662052401c800f12820a6c46a8faf0a7f22e471342898bd22cc400787030a7e0a247c78f3902ba19cc70c47038bd22cc400782171f163ce40ae868b9c2a19ce7b285ef8242567a10bc5e90072003c10682168a7f14fc2f78efc8c531d3425c45ef8bd22cc40ae8f650292178e01c800f090654cc9b985dd09ae285229fc5e91662052401c805b001e2ccc4a093c32a6604d446a88db05360b4c32788b911fe1b3c29f8e271e1514fe29d853f0ffe3d2a0f1c5e903c618a479141e38cd218b478f8f1b00b649ec00494cf12be234c46e8187207e2304436904527ee4e4c15584f10c4e078c70785e31ed9078e2f481590b460b4c0f185ee8cd319a472d86730d163c8a34cc7492a811a2e78182898bd2003c4a088d5053622e41448f128ce7003c33995e51b2519ce33985e90072120c4a0937311aa135c41b8d9926e21a2a144c12105111a2e8fa8d608ce7) (ReplayFast.packedGroup 6 0x2c40978005001e18442f480db02ba054c0a480bf09064cec72d8005001e1dc427684e5017e2b5406086271b2237dc23d84550e2d04be21480050002003c2569313016103ee05f8483002e120c2f480bf01f61d7c0ae815302920014214933b1cb6000400784ad0202046c36c8094823702fc3af8149018102566c880951bed04062f4829f1eca03062f480bf0182003a07dc0bf090603ec00bc017096503ee07d86d3016103ee07d86cd016103ee21480bf090617a499d8e5b00620014000800f095a4c4c06d81531b8a03ec28b900e81f74c4c04a8e1681b71d7c05f40b18bd202fc0078483128612cc0a4815d11ae231c7d740938142024a04ad23908aa4a1426591f32391024e062804f05e20a2476c860726c901de61c8153154d005e2f4803100b2003c106848311a6235c81f8831208a143c8a1807705a208d407a83a726fa0c7c17f93550eb9001678c85e9002e003c1068483000a417c14f80b10bd200141198267053e3692002c005002e14bc04a4017846e024c00b80fb0bd2396402d800101b617a401c800f041a120c4a093732a66234c394903f118241142879393074e08e491d9027053e222207dc5e90126005c72c80010906417c3818c70802f17a40498b3102920014000840f0816005c7b192010da631fc0a888df1871036e1f98c56812717a4000809301b6000476a85e881b712b4126812e812700142f48001081e46dc62c815702a2396c61c890f1845005e002800118ae17a4207800105363162002c005002e024c7e180fb0bd2036c72c800f041a120c7c6905f016302c408083f481f71d942f440db8d260252049c00f012617a400b875f029203062418c9903c1024e2f48005002e1d7c04984832676396c02d83ab0b2a50f4a0d88d30e02235a049c4830bd24cec04b8b311e72024c130905f073e040431480fa802f005c0028001190617a4598815d0002036c62c40938bd222dc469939b0a763d62002c0931f86024c6dc85e9000a03043af81490236120c99d8e5b00620164049800f234a083c46b8831228601dc12781112bee286a107c153029212c4a1e859307560fa499581ff033a38ba08dc0050182120c2f4933b1cb6024c369875f02920574107935502363e7a107c5e9000a024c06084832676396c372875f0292046c10a40c181260cd40024093800a024c00782cf0bd208cc01c820d0785024e00b80050bd208cc13085e9000a08cc049815d041e030406d8fae841f17a40ae800101b6309a060c5e9000a024c0008153187205242148c4b1cb612b4372819d0da6241c22e82bb0c922bec060943d0bd2025c007820d0906100c46a88d311724e6c25c87290a6a1364428820f0c561a02107c5e902ba036c1f640c18bd2057406d8faa812717a41198001192617a404b840309064dbc41a9503106e23547ac853110a2442c26c872901261b4c2634093801e08341078680800b024c7e180930bd2001406085e91286024c11bc0011905024e00285e9012608dc14f82671eca05746d34237846e0254130c5e9001e08346258378846f024c0028236849b0a7c39842378bd2000463b8c8c825f011c61540bf8002318205ac29f1ed10016002812f1e36052400085e9001e46940ac81531cb602fc05a811b8bd2003c2418a6d03c220c446b913d096102fe0258c29186a027c0ce9239018a567c23894f70236048c12380be825f00140a485e30bd1036e2f48039029200040078c4b02a6396c71388bf117620cc46b81e1287a30e49988c8e812b01642f48039012e003c1068483080612cc9b9953315aa4fa44698729046e173446080db049a10b200bc00118c5001600080930ebe320a000c017001e001404a85e9000200141198f18802f005c00091450bd1005e1458261000a003c13e842928c2512c00b8607003e3204a788e5b025e17a40078f4f050e0a24702412f801e001413e944b003e53c472d94610c0e186400b805b095a25044549201260649ec469818909e20abc09782891c110abe1448e0285171d6c002401789d2005a130c005001e09f425684290b5209842f48001000a469414585e900020014119800f04fa1a4ca30944b040e22a485481892ab237e2145c2a7070109862f48001000a08cc19541978b822a2a002c0051df504c67b780471b5103060ae8f96811f0bc40b993a480bf3f5c2ad40058bd20a7c000cf47000203040988429095a003c372827d2506023c72d8087059e00142f4805f0292055c0a581971ec63e720cbc00f250617a49ab920111aa36bc70688df1ebd017e00080c1001e1b9494180050bd2083c7b1805e8263003c94184ad08520dc2060c0010dca003c000808704fa00142f480c1262a185c3b882f105ee135c272925b1cb604c46bc815702b248047db41318bd2120c10781311e9d03060078001010e00142f480c1032e017c10a935324020144a788d78842b3f3c0ae8f9c80bf017c0024197801e09f42568429086d0306007808704fa17a47b19201041e1024a7880c11af100060cb82151eca003c00092831dee17a424180390695065e0078001000a065c13082830c16518400792830bd24d5c469903f1bb60a2c6c98f052afe055c72d428b8bd2120c01c93730536135c6c8826b2afe524a130c5e9000a003c0009283042a0ab42f486a5095a493c2054215801e000494185e9081e))) (q (q (ReplayFast.packedGroup 6 0x2a145468a7d15220f1432a8e60835f1b3c49b80db05de1b4c02584a10d0e06bc0c285e101aa028492991fb2a7213520d7c0db05de02c436783fb18ea0dd40d78347235e081e5428355150506be17782f707f6012c05080c5247e47ec9748145058a0c347f281af0b8a0d4c7c3808306961034acd820686971714215834a86eb0bbc0588fa71f66249c1ba81bb235e0c2c54583df086d0dd67d38fb3124e0bbc17b83fb00960284062923f23f605141868fe5035e171461b40b18942439c05d86bf2a75005e36986cf07f6036c25085a9139602c400e801b00e2428c5179273002e4e940c285c909de14ac09c821904fe15fc0e1cc371f6502c636985a91396036c02586cf18ea1a1c0e1895b016205240c280a1018a47ec851801709ae11e42e283750ae90d4e0d3952481630fec2f794c7235e2a145408a8301620d4c1ea45ef86920d1c3858531818a14c21eacf6507f6531c8d78a85078a35c461f8e77290e333a0e1c6d30b5207544e5868707aa070c23c81ba8bc72bb41698ac687ab1284343809f21ce1afc22183d507f116a611480da8aff09fc561857e8b0b06941b385758aea3e9a1b3c36706b64fea1b3cad306ce2b6a2bacf651f5623642ba457f8afe2f2c5ea457f8afe0dac1af8bcc8aff2f141ac8bc88aeb04d468d456d9e122bac4058afe8a7b030401791af12e50476917853d2b8a019c025811c8a7b012c1168029040a039cadf92928a7700347d944db8a76136c6a8453b82ba0544722411d8186041c08e8105021d0dd613f83748a1b2e4428642079a6e081c69c4531a47e0502197c32f0115145e18a84d48a1f5624087450d866e4432282c7392b11136e0aa8cc680c7012c8fd830d2522041c21e806308c51356231843c898f4a5c28644b9ab124422257d41928864592241ccd9221639fa22ac0c500964824077437595ae0dd41ad8b1b22d62b8221bd53925224422206cfb9081910b63d586a2884f1f9c3e544138eea0d22207c7ab0e2d0936126943c881706ac3ec858a81b7469406d44098fee0d647d943f5a27e16545d643eda47e49ca06dc0db1e650f561b292528787014c65143af88c6264a1d5c51b0e2e13e488484d509c2118a1c0c8d5106e503a176c6cf0b7d036e75782ed01b63182176c38119fa0bb436994d1052e3692176c6cd19fa1b4c17642b9822e456c15c439f8b0a110a1c0ccfd04ee51a41d1437989e215b21a5c5c515690cae029816c85ff22f4a08428792064e3206dc0db050e09da15dc84101710a1e4b680610952027c8a5828720f90abe0438efa850f49cc1b293bd26d6110a06dcf33271609dc4b680db050e2c1c15782ff05760cac3698dc306964ecc6af434b8296503c88586cf106e17b446a88ef1b190cae6b782970da635ca17fc2af06f10aee65182af84ee0a1c583896d01b60aec67e82ff1e8a122443782af065637b40c4814b07aa23bc775432b855e392217fccfd057609dc1438b0712da036c0de832b05fe391c1a583810296060453d438192da38ea1a5c96d160e391c2448b8307aa4ec217fc68705fe1224157834b0312052c1ea86cf0c364fd21a5c4891bce37c40ab818f07aa4ffa195ccfd057609dc1438b0712da036c6ee8e8f0d0e0bfc1578e511c96054449c936e85770aec78c428784ee25b4143838106560d2c6cc8039266e20e46c38dc31176488a130c03b04c10e061438379857636e21a5c28719450cae14380db1aed0a1e13b896d050e0cac7a08c5306950dc601f80c08697533c46a88b923c633a2195c28705763f0c2448d2306563b3a19ad2d708850cae01b934e857709dc4b68449066e1b4c908905323dd0a1e06d8e5a84c354c491141638b4e16747f340db82e23ccc13b896d04c2058c06d8287225a1b4c36782bb0582369215dcca7193a32846528cad007617b4a8e84ae850f036c14386d305750b0614b8d86850f328c06dc27702c625b413082870da6036c160868705ff1ebc172c03909125464a9142c185ca3b3a06dc0db1a450a1e13b86d312da098478c894b01b7350424484b311aa22e406d416384ee098467e82c1050e1b4c6df896d1b8636e40b18d870bda0a5c6b1910a850f0b0467e827704c20a1c369896d02c6115c17f848904ce37b49e4937085ff3b94176c2971f01058e0b1803f0242518c75d91f5018a49a40cf819b05da56244b4830c85cb0a5c77b42c199fa1b4c6288ebf05363b1a15dcc511b0a0a6c6c142af891200e4145c5ed2a4500b601f812128c647d40c384d700590a1e1308f1884ef04547934267891246d2130c11512223c9a126c8d511ea15fa11ccb5301d508de01f8e56846b063c13b4217821a141210ac60b011e00a4624420f835624ea0efc3cb0b4a077a103c5971a750786343921f0c6a1a8a097d1f9084d046e4e590ee822b00047994101aa7a4b14296870f0c4103ee962846e81b754b467440c18142031401740bf81424b7c23740b19f4e0f14afd8e68812b081c025809f05ca3b64116853d01aa036439f4017809603b4383873e801f14e400c8ade800b00d497b841680030014000800f095a10a40898f41017e120c00b80fb017e120c2f4933b1cb614bc0028097001e100c058875f0292054c0ae80950202045410b8d911bee36d42849238812b120c2f480bf0ebe05740a9800508524cec72d8001001e12b408d80948163) (ReplayFast.packedGroup 6 0x1b4c3678937002e036c63a861503da1a84343927309a60f8c94882dd0fb216fc174414381b631d400b861503da1a843438143098e0f8c8e98a0f1319050e00b80db00961a843678fb30286009487982270ce2269a0a1c6d3002e036c02586a10d9e185463a9273038a007c11389cb0ce20b740a18bbc838b005c36980db0d421b3c30b8c5f09420b7435e954a823b005c35086cf01b61b4c08e8023018e49cca20876f038a24dc16e41c5802a19c416e411d81b631d400b861503da1a8436786170da603bc49b811d03ea07147f282cd09b5047635086cf1f6644bc35086cf1f660b3406d82230c2a31d493981430b7e0472077c04b01de118c9d283372146089c00f84b8821f13ec087420781aa0052100c989130a0d7c4d54015802a56ba0fac20706da0d8456d41ed81420fb20f0c06709421af423b8442838b2a141b78a92835f191c17641459f66273c039411d9eca273c334406396d22d9c3f38b64802f1b4c25080db00961b3c00b806305ee0bbc49b814501ba2a6c07181210ee2118c19b910d0522047486a822b004a120208ec1c701b631d43438693038a07fc1df83b7033e0b3408e84db035d07160f685bf0a6248b43ec8717059a068c7c38fb309b60ed453f8a8505aa29f20a2c6cf00c612840a290d5039e12020d5d097220201c20a2c6cf00c624dc06d82ef05ee005c02586d318ea128434381e101aa03940af877105ca07d4219955123f60a448c784d50356079c1fb83b31276051403841ab8942473c10081ab038a0efc16e43118876191c2c582ed84fe01cc80642e99f82128410083bf0d9610e42b642e580ce022c10e8433005d07d60f0801703ea07a406d806301ca1dc406a86cf126e0bbc17b81c718ea1a1c176922d2452118c19b830d0e2e1f64292823723a50b7603882cdaa4a0b346238af0846f25e44d3899712de440431841e18da61b3c00b80db00c60bbc11b81e105d908de0fd92ab0405078617782f7009631d499881e1003a006c07492730d6e41aa0f0c6cf18ea1a1c0d581f901820c4c0d1871683872cac551856b162106ee55e83e1157506be5418a9115260f4454240df80ce037a0d5d125035606940d1830d0e2e13e44b441a19f4e36c468c82e51f2d037e25086bd20ea110a061c3bf0431030625084f90a46110c35e859080c7005c36780db00c648bc09081af018246c48438ac2818303043678063211a019c00b9163035e093c06f80db0096048475d86d3245e46c4843834d03423f0436780db18ea128434380c32116079c36582730cce06ea0d0c59303d207d42df87d907820aac2638fa71eca3ecc25b952511b60b340d041bb8c8e09fc31c8faa8187080431183bf018506d63898500835f036c025801700c60484aec93a48183005c0608062823b3e9c7d98b810161037e06d804b002e018c0908ebb0da61b3c08e83470292030414095c507ee510c26b80df0b0a080206fc1e90cc216fa060c0671bbd018e36980c100c6036a060c0170182057c36980db00961b3c25083470b52425c06f9365045e46c401294db03c2118c21f91090d7a14142638fb32a4a0b3457540df81b6037c3b8850c834714943eb414584fe01ca09cc4a10d7a0e7a061c4c7035d030636980db00c6036c0258017045e012c01482052a0d018e4e5822880af012c05080c523f6068a00bc0db0096005c033805700c6061406e8371043a022a031c06301b61b3c02b82f70da60fec63a80c10a6246bc54283c51cb5030649b82f707f60efc1db83bb028a46bc2e48a8b15222a0c5428a9514fe1fe418e876106aa0f3a031c0db002e019c02b82ef0096018c0c280dd06e2087490340b193c23cec60087eb17b901c65678cfc80c7128400b86cf00ae24dc06d82ef05ee48bc3698c7500e202c48d7837512e6571406180628163036c9178071235e0bbc033804b016206ec4b98237043a1502038c2ef0096028406291fb061a316cae540578da61b3c06d804b18ea08343438071060203043ac81b5030a028402b813923a5015e0c285c907f6550c13f80570e3e39c20dac5c907f606d48d78a8d15022a145458a9106221cac17487f905b906d62e483fb018a531c298895701ce03bc7f2873904fe42bc1a9871f0c8e3a82060c68707aa03020d7c3531f65030603883b7077e1b4c06d804b0d9e0fec63a80c1235e16a484685c915222a1444a853a81830edc1df83fb018a05140da80ef0e66171413f8057038501c606d804b002e019c917811d030a0284062837123f612bc06f80710452571428790870e720d24aa8959880e3036c00b868707aa047200bc6cf01b61b4c63a801705ee0bbc49b80c1003601c4148929124e648fc1f18185035e0eec1ba40c18d9e005c49b80db05ee1b4c1fd8c750182272c1ef8375030a035407287212c560d143d68717245a0d2a1bac3fb0a620dd21efc6d30182272c3678017126e036c17b8c750d0e0edc1dd81af07ab06142f080a123a506be1fd8145235e2a145468a7d152229fc1e2865505aa39ba0a2c0c5247e0512060c0db002e0bbc36986cf07f6012c63a81af03aa087414880c1017606140dd91af0bde2a1454183c506aa39520d7c6cf002e24dc06d82ef05ee1b4c1fd804b18ea06bc1ea818501aa0374050872123f658ac186916b24520d2e2e4827f06a60d2c7c343d587f617bca638375a35e)) (q (ReplayFast.packedGroup 6 0x21438b84f92909021617987ab071e0edc139408381b61b3c2e4808305020214250806718ea0c3427e80b3087a022407787ab0f321c5c29180cb021e037c2c340efaaa24832041d46101b5020606880db002e003c367801506a2128434386a50b8a047404180910102518413e82db16120ff44588397075a0ecc57086cb163a1d8419d88a112ca1f3c323843515ed020e06d8017001e1b3c068811d0b8a005402084a100ce01d41a88c75041a0454077811b04fa2bb458c831d023e022453c810d08862c3404180f70f561e6438b84c109ee23ac478888f10b652cc08c8ad703a60e2c545410d841a10d452c948f043a043208fc6cf01a204742e28af68107020c35f85e31f0d046e06d8017001e5182077c0db001e1b3c03740d181b6005400b800f0ac902c634387990682068a041c6bd0161003e250801501b6010400b86cf01a2020c2e481ed04fa088c1408271001e0ff41d983b105861632007c0db0d9e1a1c00782c30d4204e41c782ed0235020e06880db002a185400b86cf06a21a942e280830e4a0474077827d0502047c1fe40ef81b6005c36780d1023a185404187250b8a0d4435280ef023f0eb41d986a103e1047608e81c504363c3474340ef81b6005402086cf0106034403386d3065e0ff2041c0db002e1b3c06885c5002a019c020811f0446087c33880ef024e020c01191db291e25e44c689a703a21fe42068e88824f1e641a0838e81df1b3c2e2827f0d42036c3678671043e09c4111827d071e28cc1628a2b013e03bc512411f8d42036c00b801501a21b3c08f86d304fe17140e095a70942036c00b86cf002a078483b804101a2171463a8687076a0d041db86cb28820c5c0d7411f8d42068406d40d181b6005400b86cf024e034408f83db03d21a1c03282c32b8a474c0d28023245107a61ed82e4823f036c10782e90d421a1c03382c323a6008c1118395071e07cc0f492290182047a176c34128810ba634382c323a60094a25420f81b631d430a804109421a1c0f6822304e21a8409c82c3071e510410790c72c5219e20f6c687058617948e940d181b6005c3678615002a049c3a981ed0b7e036c02080670d9e0ba410f827f01a20784011948e81a3036c367827f04460f6c03286a106a21a940f88615245e0dec06842e987b6036c172c04100ce019404542c5a4e61dd404141ed8d42036c00b82f102e60e520d0c04118ea18540f682f10341070651289fd03820b120d0c227071e00941a7877524e5049e83b828105d60f9c0938338823f51041a095c480cb047c03294452079005600b801505ca1a1c06d86a30f321eac63a87170a460682172c01501b6185c2318993058649ca162c2d71f0d04e625084f90a4616248e98587003604e2161c52315a1046e8e981c1131a03be16291031f0d0246196954480df24dc8468228802b1b3c2df86d300de036c00b86cf09421a1c00a86a30f320e1c85280910451005635080db002e1b3c03786150c2e1b4c2508687023603bc939869705e20054048c32d0121046e06d80170d9e01bc30a872506a20834352837b070a046c939869704fe07c658e8ae100e61f2a08dc9a702360ee44c240ef80460bc4077411ba24626aa037c6cf0b7e1b4c0f880db002e1a1c08d86a30f3201bc0d0c68701b6474c0128c4882371a8408d411d881a2394744411b81b602a406d801703e2068408d86cf0c2e177416182f1071e1dd408e834e85870bc41ca838f029205cc3ba8a33037a14b4267864709063fec80d8d57050e3f4a08dc0db002e1b3c3698f870d0e474c29c8025131a512c08d910283e3036c00b8c750d0e028493985290a5648fca20842c83431b4c06d80170d9e1a1c0f886a30f561e640d082c324e601be29684cf09961dc4231806e85ab46640d38c370ff22caa037d10900224d94037918f05d6272c89c42c380260094531822b13964bfa0f8c6a103e1086e2cf85971d0907c606d861708c62bfc57b87f715d507060098025160607020e2c5a72366166c74b41a1926e4464114411d876e0b0a086cb1515ae2c6458b864f127902464e581d5052240cc11e86ca802f036c05480168107019c020802f07ba49ca03bc06700820244884821f021a571200bc07700ce036c0208017010604741b482230115047603b80830942019c06d8041002e185430b86d318ea1a1c36786a107f60484af28ddf2abe458c12990f921160fdc88986cb075a199c205827f0c720682068c04104a5020e03b806701b6010400b8083044608840458ddf01ba034429e4083894201dc03380db0082005c30a86170da631d404186cf0d42317c0f681850242047401180ed2b12110c35e82dc823b1b3c08e408380ee036c00b86150c2e1b4c63a86cf0d4207b454f8753010646bc4b9811d83c20b72041c0db0082048412940778da61b3c08e83fb212e005c35c86a101b6185430b8c7509421a1c0f680772226081c0f881e701060bbc1fb95ff07661b2c0e2831109a5071677d897d05a22602041c0db0096185c63a84a1044e03b400f80250a2e49cc3ba86b70ede0514038821b06b60d8c56c4077a12e0054177831307ee57fc1d981431eca3ecc04181bb0c1a098c03b8c16828732ec6934015802a03ba08ec6d3002e047435086cf01b6185463a81ed030a050c17780dd01aa24dc0e2898d1356269c3fa8070838b) (q (ReplayFast.packedGroup 6 0x474a016c06109463084873917f2afd00a600d82ff0212006e00d8f1880434104836401b9e820cac0b98121007e3ccc00d81ed00ce008417b844f0cca041a010cf330036048419580290336003c2ae8ca302e60bcca1d84b326461574090802d033e061c0fe85b9004246d4658831724da33b20cfd06d04e100a61958173024200fc0cf808f05e200a407582530e7a31220cfc01b065605cc090803f1e6609e4139819f00ce0bdc2278e39020f516c220849f020e29642fe80e884f333bc13c8489062232a213cd1f12a45067e000819e84e700044b6819f9a620a64672401b8656067c00d4215852e3b4a0cfc1211fb2066e10a8a6d05e5006e1958173024200fc79982ed0df2066c178828304a6183c00d419b8df200e4090803f04360bdc2278e3904f2516c24f819f033609ca10dc001056e086a176cf33065605cc090832f05da0a7c6e242ed8072122417682f12c4e03aa197c96d053e086a176c29f05d90cae4a58cfc86434d5c6e3431d8562341a18bccf305623272010cd530042356a189c93f1e023412188c29919390bfe030803f0242522217bc03f024223a2179c6ff001e1bf2176cee704ce403a175c1bd1e9101c620093710a2220fc03842e9860e41e2172c0011fb50b760008d3285b7000475542d780c2113cac242c589123b7a0cdc121007e066a0cfc0011fba088c14b8ee2833737ac75d819f03360f5a139c4850b2a0a5c17f42719b8e40441338ee88043352c6538021198509b69ca9356848b09147cc81511c5909160ae8b3c846f22e40b98e2684575404224804319c20c8423a85cf125105be0b78521045508b614c829f19c5087e2ce821e8457453c60f951b2b3d088e14188e8843f09b4a18421d835e25b46dd41f180023482005c1f1001507e624981f8843700047ef420f80da128c9c886fb2c0647ea100c59d1d2107e6018832a83e7000479341f18d6615a483641ed800234ba0f4cc1f0e5907869668d6883a7019c26684c90afa00ba0e8c70f22f9073e3628442838b0c2c96741c38062489a0e0c44f208506f6158848a835f00f422786c08357020c0c684a31c690206a80808129a50696912841b0f65068e30b953e8343003c808417d82ae049a0a2c49525b104e601a9522824f00e4122411f8072489a08dd2eb0fb61dbc2374115894601b43e084850b36234c08a9221119e0aac3139049273a110a08cc00f1e450456251806d0b3612443e088db11a6488449988cf0c4e471c221846b06f1043e0008f14821b0ddc1b687fc81ef003c7a440ef801e371a072d3f3120218ca06fca8106b62a0a06ec413068e028423740dba9b61dc2068c47108bd032e24685fe80df41dc03740c181420d5a059c60508f502463498a88801702640054089809615ba042c00f24a1020e223841e8103106c32f4071813212ea032c4730d8d009ea1085b6801b32bc0c2800c801f04540078f26804b0364289401b8a264e9200bcf07004e3be200ac2eb071d003e366800f002e137c06d80150f2e1ea4011851b18ea1a1c38b92a90a9a04e200ac6cf001e005c26f80db0da6027400a89ab0d0e0194918898d134e1fd438d831d1f0e01c4297820d0d260d44620878b130a0b5c111897c802b003c06d8017002a019c583955f0d9e05f489686d307ee024200bc6d30942005406d8041001e31d4343801700361ea43d187970f5e468c38b83fb00460094350822f153605d4044401b802e1b4c00d86cf00cb005406d800f18ea1a1c35283fb06a2310430a8c5f1fae49cc01294071356269c1fe911d075a26bc213898880371b3c06d801500ce003c00b86d3003649cc0118065219e557c5da83f706120ecc1d8808122262f044e988591f563ecc0e187e713550206033955f07ee0ecc5da90cf0ab215540a280e5040101961ed8065011d006e06d800f0d0e006a00bc6d3001e2c1c00b808501021e8c0418015001e02043d480db18ea1e5c38b808500460104234408989c603a2040c6cf010a005c0598f4b01b648c423e8081002a003c2508a2b01be1af4a2d808902ea07e2059c08501b6005400b847d010202cc0128041039e08b2040c6d30102003a059c085002e036c30a87510da60054033800f160e377c11180b3098e44bc7d940b3813a40c416e40b18d0a3352042c00f0d0e128406d8c752346474c00dc51f0a3a510435140178da6036c0078b070a5e31d434386a506a231043d786cf0c2a317c7eb92730a72005c0de898d134e26ac1ce90f30e363e1c9dc91030d8626ba00bc17b05e20e5200ac00f002e137c06d8015226e0eba00ac6d3002a003c00b84df01b6021400d802500462c1c63a86870756068c1a389cb18360eba048c4df225a16cc0be899d068e26244c689ab0d9e1022042c00f002e137c00d802301b631d43d487970755020e8ed8979131a0f14a568ddd0322397a040cb0724e614e48ed89ab131a25e41e28ddd1936375c0a8836b06b225cc4c28989126e03740729031046d005600780db18ea1a1c62086170c2a005200bc01701b6003c3438c410da61b3c63a84a10d4601bc8d18013004a027411589cb25fe06aa00bc0db0c2a185c0078c75002b1a1c23189931fae474a007c0db18ea005c00a8067001e1b3c06880810b92020c048946104fa0ff41d983b1016209cc060840e8107036c36785c9094231d404187d90162) (ReplayFast.packedGroup 6 0x3d1c67e8f410492091c08484ad00be1ba44e784b311aa20dc0a691dc80bf042402f424989d209aa123c10900be164c8b886a72155017e0189411029213a48b886130c061a8402f420b821a3c22104c9e50ab10476256811d293a5042100c109095a16fc6df805313c6506a0fec235182907d61009008834713a477a4195896e235c4188d41078641a4674413380da128c4ad90e7272230840d681330ca1045608a88ee83271bec22140f5a426128c036809f058e0c0c12480f482b7009476c413f939645fa07ac44314b2091a03dc07b1df5035681f80d480f701ec63040dfa562128c03681930c2e0bbcab640d9824601343008303060a036406f40d5831e0adc88393b480f73c648478f19032a01ec0f980f501a9045e3b9827281eb12b40f9807b01ea04fc0f9807b01ea045c2d085a31d221ba474a411783e601ec08b84a3013e3d1c29787cd032e135c28492f32aa21de41739356827f000c72d411783e601ec07a86a5094601b4610895b013e013489a802f027e0aec0858116827f05a40d6813e81f70e34194820281eb14bc3529421015a47fc036958721ce0c0c18284a300da027c07d940d0886111c07a40fba21a036207ad3690d8a03ea06cc04d14b21404017871509ca082c177941881ab0364256800312b6061c06a80f4827f128c0368907018204fc08bd40d0886111c30f40d58d4a14bc05680d5287a236c4698933119e07dc27882fe81ab508406a8faa81eb3c241538cd4817f184c05f40df888619142ea80fa81bb0d243b980dc81b303d4036809f0a5e013408b8185235e037c223860111c63ebc31e815b12b6449495e81a3005e108406c8bc306e60fc43db41a39dae4b5a0adc4ad07ea17045b740df8a5e03d408b91af030a1a940ad895b224a068c06f8e63090e4cec68240df813e01b4026802f0a5e46bc0c284a30f9a036406f8f088347128c036809f0a5e187c22183650af2065c54585a31cc5065e25287cd063247e20adc52f235e061425683f5032d04fe026908509ca140208bc04d01ea1a942978117029204fc3008faf1cf2056c66e413f920e031403680c1009a128c30f8443210a13942808309035a13d409f411780da03042518117088e238ca0692d70b1e1394ab187bb0a01045e036956300da030424380f5018a14bc1fa84b111aa20dc8ee81a300da1a9425184870a5e03d41fa95650182187c22180c5060a0c04177827b0a024c543898529267a045a0d1c6a50946121c29783f50962235447a806d013e064c68280ed09ae13b4272854324c21d0a076c04d23ee4b3c0d1927d01d9064e182830326fd045e30f8443096213c446a88d3106e233c8ee950f1aa903d635280ad0a5e3c2406ac12323fe01b4ac3834707de0c0c18290e72842128c06a827b05de0ce498a84c70e5e1edc8b787b90e9e4da438993da81ab0134251806d013e07d406a802f25ae28749bf40d581aa0d9a03dd08f00f503a6272922c80f733f403d8f0902ba449c8ee407b80f633f42438031269e396a03dc07b01d233f41a8848701ea0a9425988d5106e32146b082d71b0103d601881c7090e014c08b8f4527624e9ca2983a511aa234c15982b504ca20dc81f8c85015e03d4848411780a600c404b867f0d260fa40e384870d4a165418d8fd5287a504446a88d3054a0524890903f20e602bc15982b5030e064c08b87e50412172ca2983a504ca04440fe8807080a101c312889d146a1f1438442099dca024c7024117895a1bd2074c07b03e633f476b962c80f73fd467e8351090e045c6cf8d9d0966235446b8837106232148ee814905da01346c08d6100f641a406293310686044402880e91b36030426b91f904124b3c2ec92fb0499045e01881c706a2121c0298f4509665344a2b83a511a60aa4132903f10fe02bc42b80f5022d0c460008dfa817f498405f41959e920654a3481f285ff12142ca950e832b3c646cb81951e910bde25682b9801e3d1a0cac2b905e6071c0ca81998db23d120cac03100a612249d893a70332234ca2b903f04aa099405781950326220a0ccc03100a612249d893a711aa234c1d29457106e40fc12a8c85015e0e9c07a819885e7423c67e42ed85ae358215cd08f1b2e0ae474984892676351215cd08f1b2e33f417682b90db23a3a15cc03100a612249d893a728a6234c1d2826504aa40fc05783a701ea0ae2176c48926750b5e0498d90858b3d14a688eae842319fc28884872862084446a88d3080e101447a91ed0a8a43043c182c480f74d5c98d807a858b1dec95142b78a16475a13cd56b118a50c213bd1ff294a439a139c77508dd09c6178955902d209c462d92bf247e0cfc3d5839284e30bc422a410585e22a7c12f8c1f288a041418640cf894e018404f92ed22be49d4163917f2336090c067425392da08aa0dec2771222006a083d43d1ead00b63bf87811f19006e77d8f190036041c016419f890a402a084c4850589041e7998107021204ee0e081f2821304ec799810700360bcc37c87a302121b240bcc87326ad04263d181088277003c0bc829f027505e6799817912da07ca0bcc01b1e6605e4244803905e6589c9e8417982f2003c189419b85364672084c42f0c81041e00d8fd9005b05e467e4029837a3f2a00dd0a1003600a487382d712b6041c007802c820f128c030809f0df21afc35d844306ca))))) (q (q (q (ReplayFast.packedGroup 6 0x1ba4326841108c6004c774806f0dde04e412786550bba2ebc922918f1486187c025802e80271934256800f006a1004a8993570026235446986ef0b7a3d7c32a90f729522fbc2b486ab0a65042e7b1810b1cb1004e9ab88d51ebe24bc2a5801282171934256800f0822118c805864d006a544c9ab88d50dde1ba47af865529522bf2083c083000600d42568cfd1cb23d8c007886f020e042c0898d7d1ba2169c477955511aa135c41b826b281e35b2089c64d10de12b4007851b006a1044a89935711aa24bc7af94a908c62bf44c9869d0caa193c2a88ab115f6127c149410b895a003c28d85b3125e235419041079ec63964437803508221d540839527082e1224029864d095a084ca2986551c92118c0378afc820f122428d85b3125e4f1a07fcf51001e3d4a041d1a5010503ce03684a312b60aec08583350a81031e47a86ac810712b4001808319fa003c72c4083818e02c40018cfd1e8203cc04182871cb503ee20884ad0159020e0008f270dca020a079c0f31e81020e20884ad010503ce80a848726763a440008fdf284247fc08388d5106e321471e40ed8292389c8d740b7816e340a04ac4631a5e508404a40c7818e3d22068ca6d2031031e24380b1000600d42008cfd012e3d8c9ab92552a26177c2f588d526e620dc9b780c702ba136429a88970d060aa4465887e818f3d8c9ab88d5106e4dbc243803526e6544c2ee92551b7e052426b86ef01e6093c08892371d6102de92a8cde8163245c001c0031df502be1fc8463015e5032041d421015901ee04f81ab0946020a001cc61000601ec9724003816200047df800328d20342058c1f300060bdc00180d100f633f406380ed016e02c42428f42816302c4254809f054a12cc15388d5106e47740a480fb029637942f38df681f7052415384a9013e39242f38e54816f0fd425b88d5106e477407d823b090a02da07dc87101262202076c2bf2092061c04f81b31e82146c6168ce70d6e19f415280ed01f637fc0a5846523ba20dc46a84b70b2617cc75740fba5ea3922076c4b301fe235205bc4b311aa20dc05b91dc818f12b4a3486d908c2458400880bb0db251a417284210846139c27090cd22f6031a068c00319fa06646cb80310d4a12249d393b1074a515c469831f04aa40fc0f79116818f4d8c86d82bf0952027c92986cb0dba0342058c4e90a4205ac4ef8518815f128c04f851b08de1a24362904909d6017a056c463012b02b4471940d060a0c0c926401380a6121c0189357074a234c088903f252a07ea001cf1900f6000c17281ed095a004c37292f0802712b4089821a8007004c03d8f41000645340578cfd012a02c494180c681bf0c2cae340b18946027c05880ac812b025407681f50962235441b91dd0292128c036804d09d245c484280df088641ec82440df809a13a48429281029a110a04ac4a300da027c056809521ce256c18283ef023a110c362936924a61c4413b80de81db121c4c840df96f605ec9ec854901f5031e251806d013e0134274917109ba184c301849b018e00bc06f80ec81630134274917102ea048c7d8856125b902be8a68181015e4054a1084870946027c28d92532a1a03a4274917105ea4dec6f180b123ba164c8944181815e350a02fc51b00bd02be251809f0107146c92993270d12146c251806d013e439c4ad86c50886017e27c857909361ea42aa40039e82128c036809f0d26017c67e80030106013c89b809509d245c4057860720923f5c92986910e2602c438284430c3e053401740af894601b48b8907b015e110a041c00301061a4c251809f015a256c182811d216a451c0fb40038946027ca10818100063a4c28d80e909d24f8405885610b6205248ee883711aa23bc80c4003a842027c2568003054e0bd472a40ff906e44848ee814901fd0606a108083810642d20a6d17105d244d2057c04f226e128c036809f14b23b647eb80af24a50256251806d013e02b4ac390e712b60c14181827b023a110c9b4907b012904761b28cfa81634f842408554815f1a44389895280bf1a4c02f8ed71e92020e34984ad0006175a02fc44711c618dc251809f0106494ca069421015a0c140da8690802707cc02f807b19fa02bc0098dbf1b8a4a0c24f8f3d0f5e43948b881810349004e03d805f015e33f47a08f490a36127c00982c501624a0c08e8e62816302c47a3401380263d1a08ec1c926ad02be6cb8cfd1e82047476b8f49093e014c2448693006212b49ab945726b6234c12782ab207e0b8c05786f5030e20248aa411d823a3d248a680530d2600c42569357054a515c9ad81c9054e093c15582e320ae392a08ec5b3091245141f49466802718040c680131c6902c62d9804f0ee2185c2d59327242e0b84137827b03fe2554101405f83e601ec02f80b11b2d03fe2749171109e156a058ccfd1e823d0c058805324f6396a058c109228a45341f48693095a1bd42de946680bf017c7a380ff021212b408e814d029246e437280b1032a013c2bd91370c2e498490b40b18dd202c20a6c7af0dd2171c104411d82f61ebc87284e922e20ea40d240ff8dca33fc0188109095a12cc46a88d3106e40fc8ee8149029a17041fa86e9023a39d41008b1d009a03148b681a700e60f641c3837d16fa039c07f94c68403406c74f94e11b99053625686e904fe0fa4374820080bf) (ReplayFast.packedGroup 6 0x116218843901b240ca012c4ad001e3b5c07887710c2e013c16782c912fa2aa437e80d10192366439b8ab5102e040c30f8439004a00ba00bc07b095a003c0098003059e0b2400b924b051e2aa4022924b01920b0200bd2b100a90036256801300060b3c03d800f00aa10a40588017009e185c76b80c701ea272c00680b3018103765648acd159603fc53b871d064617342fa40c19dae1dc424f800f03c6037407d86fc801b3b5c0098003059e07544e58617009e12b4007861f048240ac81985d507ae1c444ed8e6703c60d3c0068f08802f004c00182cf2562492c1478ab10026000c958924b059e0a3c4be849f01d203840098003095a003c167924b051e0b2455480d10dfa2adc8fb84ed002e040c40b911f079a20144068757156a2abc5558abf157a0c3c1b581d90e56223200bc04d0026000c256800f24960b3c164828f155203244be861f087200bc009800324960b3c14780c101ae29f400b90ea816312b40098003059e01ec02a800f085202c4106804f0c2e1dc476b80c70dfa1f9407180f514da42b40098003059e12b400782c901ee03fc064801300063c2414d8ca281ff2b24566864f159503ee07484ed24c247e4292879125b503de0098003059e272c0ea84ad001e187c12083d7045d03d64be849f094a03c43b88617009e47e4059843902b5038e0098003059e0b240688ac9155217e4856890d159a251c38e92e70e962b040718a7681a33674064c48900a6514c18e40c7841a0b3c16484ad049e098c1688ac90bf21bf4485890d0fca24544a3943529822b2c566861f05f902c6256801300060b3c03d800f05920154958924b051e2aa4058943b05a62aba022c045194502c616782c9155204ac1588d9680f73d1c03d80550026000c16784ad001e01b425190e71842013407a40a7a176155203dc055211e128c04f8055094a12b4007801300060b3c873807b0c2e1dc476b813f009e01b404f815b23f101ee02a807b0026000c05382fb19fd029e256800f00da128c04f801300060b3c29780b90df6110c2c0819680ab004c78c404580a60fcc6a2401780260b04001401398c2004c0688013002e12b416787348043503c0c48020800f1484050816b018a012c60f91fb000e40a4064830c802f3184022817f002d011602a80af1e82005c02292150292121c09c85dd26ae428446a9481080237fc0588e5a808b004c9ab80172142121c09c85dd11aa0114a4080a702923c2420082951c923794058c5a3018d02b60078e9280ab2bbc00bccfd0026015400b8001095a00d60078fe0802f00041678035090e4d5c09c937311aa0a5c2ee84d7106e47740a48017142a3aaa00bc0a3002d0156057805500264d5c46a829b1ebe1ebc78440558026015405880ac81a312249d886ef11a60b446ca40ad895a1a4c07f84ad001e02b472d8c531b8d02b6256800f052e226401a80ad0b4212dc46a82371dd102c601a848726ae1aa409c937311aa0a6c14b85dd106e47740a48f0909ae28546c3405580aa02ba056c4ad001e03447744055815a004c1678035090e4d5c46a8837117247740a480551cb64cec7138424815f12b407b4055838e12b400990e7055600d4208848726ae04e49b988d511b6235c14b8837111624cc412883123ba02bc326826322e646a41fc82d900aa189c35a96110cb102be04b8f410e52100412e40ad9132004a04ac52102d611fa041c7a7095501f690982ba80bf146c253809f08de1a244ad806d0df613ac02f844280df121c2428f9280273bec041817f0026020c0018035095a01bc007807d012a000405688b50dd2058c25888d5106e22e420a841709ae17740f6936f281e05240ab84670d2a3872056c09500fa12b400784a3015a1ba4057861d033e12b400784b111aa3d7c41b87af26de503c0ab84d11c5102be057811502fa23bc7d5882111a902be01a8f55106e22e49b78415082e05240ab84d70bba119c7d940ad812a071c03e84ad08221b9437486850239025603e84ad001e10440568e5b012a0004372845d1fc212b400788b50dd212cc46a88371ebe4dbc3d7879721ee243c1a68b0115ba0d849538faa812b12b400780ad05ba12b4007807d1cb61b943748411095a351c69f859b1a8209e404a40ad80fa12b400786e501f63994256800f00fa02b437286e901f612b420885c708c650349ab895b11aa0d9449740ad80fa1b94256841119aa003c056407d815e01f405884ad001e21bc000950d22ba0004797848706220e0425840b1800201f469740af8a3612b4007807d1cb644ec1d085b32a92499c8878555057a4c5c165407d895a104437280ae80df02c47a34013802605fc04140138106000c256810719fa39640078109002601bc085807d1afa4ffc46a883726de3d7c0ab87af1b6d01f672c810b095a003c084803526ae235446d9373106e23fc26b936f0dd23d7c3d78113021a01f40ab86951ac904366bf8d750f82043208ec4630b8e2bda089c59d07a5042e256800f1af6373c9ab88d5106e4dbc7af81570f5e3eaa037d3cd222e061c037914f03f901be1098e5e802712b472c800f02123d8c0008013096604e446a88db0bda20dc7af88ff26de1ebc0378e59095a003c6e38e590dd21ebc6e4859b0f82082a037d36f1b7a36247d581510f4e35aa009cf63021612b472c800f02124f3488b88770eaa)) (q (ReplayFast.packedGroup 6 0x4dbc0a48157009203b402b82b1043e41b40c381cb05b2093c92289571e99015e26b85ac809320dc9b78149001612b4a158084807733f400d935711a640fc01d906d031252046ff403b806a3bea01bd45d06e100d600680c100720024001827d0036544c13685dd02ae131200dce5b0012002c0018045095a006c372827d009100ce25681a1001500ae256800b001e0f22014c001004b12b401a800a801300940148489006600240158039269e00dc14b8f7c806f00242448029005600e49a780331dc100ae0048033004a00a4244804501ba00dc14b934f1ed5002601980250052000c7578efb19fa00f47a08009052a37fc0158f088067009423683a31d5d009601280af001500b6256800b001e3ba2012c0c1005212240168033007600940064033805200b402b8489018200e49a78ee0805b0304006802d0182003401c8029038e122400584ad03e600cc03d941102ae052c04e85c71e1241bc6f6409d8296055c24f800b02f21ebc04a8de680f7169c7754057a3ce000a02ac0ad001500a672d80290016011425680030dca006a016c03909120a2c7b14029808a12b4001801b001a002c00780292762235445c802d008f01142568119001500b601c8f6324463ba2014c003001a1224014802d008e00e402a925526e609b426b8ee102a6096a02ac045095a000c7b1801a808f00b402284ad0006006c244804700aa16fc06e8037282205240908edd0091011e02280471f85015602284ad0006006c019c6e9001500b606084890072002ca89935726e609b42ee88d509ae05247af84670006048411c804880530114256800300360034060802924aa3d8a014c0c100060b6c033826d029201142568003003600fc09080d080173d1c014829f001500a600580c1000612b432b802904663692014c00b091200a4060905f000607cc0e08f44805358b4005c12500ae33f40058029005a000c256865705323602016c0010006011406381af1e2900a6005807b095a000c04e86571b1d003667e938b0005002e03d80570066002c064800d043e0a640008028801b03249ff88d30002000c00680d51df9002e0058003047e33f2014c0031d7225b4755400d9e0625b477c400b8006015c005896d00f6003405b81d71d85003603d800d0066087c7b282a31d490036001807b095a06f4058800300f600a2005c00d00ae01ec0198489095a000c0de8e5b0b3a12d400080550016034c36a83fb078a17143db8bdf005a0a740eb8ec4805b3d940168f8681a73e9414e8f768017234c2568003037a396c0008489001603547ba4055800601ec0008cfd007a0152019c00d00f600cc7bf407b800633f402b803d0ba607ca03bc169020901260228003095a239a023c5951f89003607484ad08da015c00680470006012403b80e303e6019c24f896d089e10fc3138d9709124c7446d893305d501de0748efa809303a40644029895a03d2006c4ad000606f402280d901a6003403084a71cb60004024803d035e4bbc97091491c56499c0c3814f19a6022c864811103b500362568003037a034c2af804501ee01dc72d807b00ce127c4b6844f087e189c014821d053a50c44698045000617c40068d668053011424484b511b624cc01440778006011403b81c1045903de2568003037a034c02280011ece019c24f896d089e10fc7b886272862236c49981cc80af049402b40c9895a0204001405781d2030423684ad000606f4022805701ee3b9414c8e6b0262122406440f7895a011c07b85a31c163aba07bc4ad000606f46bb82671c9903d60de8e6a80af015c77282991f15015eaf180571c163b02074ccfd015233f423680e91e824b8c00181670546000c03a8e4d1bda002433b40e999fa05c400140e388da3d0206ec0451d5103660228fc281a7011488840d1915e04b2064d5b32639031e0228db88183011478c40b785320a7476640b18532393204ec0451ed1026e05b804880f701140874077808a07c2024cd23008b012425682b90089015e2568003037a57ac7364049800607cc9c18057053e000c0f9807b008a012403b8ca280af015c6c78077895a011404d82b880931284494863f00ce1124884896d008602744988049062a074c35b90af291601da04dc0b1053e02c40f98003008a4b5403d80c1018e1284494863f0512026a063c0571ef9026e04d80570bed030602b90c4816307cc67e80a900f5026e256800300ae02060de8e5a80f7000c022896d095a003c11540578006015c29b81f280af12b4022800f0006094c0f940558cba3af414e8ec4808b000479380810005004e96b83711bc900360a7800c8017236c4698933207e002a006c4870cfe026c108818b23d5000e0098003001a0a7c67e80a9001a004cadc800280670a64759400d801a07ca012d34f1e81005e362846e801b31847a3807b095a003c00680a90049003600680552506005a006c00d015212b4007807b004b004c0018f491b2e00cc757400d895a004c00182cf00f6003c16480550852003400b804f0c2e3b5c06380250b820fd402b8ac6804b015400b8ed70026000c03d84ad001a10a4007804f0c2e031c012804500af03246cb404580aa3b5c3b890ad0026000c16784ad001e1bf43f2801300060b3c03d84ad001e0b244c080551dae272c0ea80f10ee2185c0278057008a037485180d30731) (q (ReplayFast.packedGroup 6 0x6c37588b28043002c00d8e590dd6006e0058efb003603047a48fd9003600940108777018200a46ff86e3006d00a600d80211bfe3c9c06a815912963d042908076804b006c01c8e5b1e5a0a5c7938eaf01aa376c0a488430a7e252a011c023019a48fc02e401b9df6525400582971d5e315478c40098062014c417884300f1000e6308f430192006c001800b0062014c24a80091e32424c8a88025201e3f7cab5905b0c56016a012c4e9092a0a9c1528f0913be3abcad68111007a06446ff400980363c64001808301f23d1c15380931e11000e064801b0d4a02ac0018f19010a4ac49978029095600b405086e1004a30cc2df811b1ec1000e001801b1e31000e064800300163d0c0188053092a1a9402b844500123b941348ed32ad6416c02dc05b1192063c419884b1fed0026064800b1e86015c222800880af032487280030106002c05680459d5e00267a281e51e4d000e0648045009a00c40298495250603c404e8029001200b4230816d014203148fd800300ae48fc3b480b2813b03c406486eb1e8a00c404e881b01b9027612c8efa810700c4041401b803600c4064809d240a210c41b88b9052e4dbc0a4894b1c4e3aba04ec01b1df5020e7a0929f1bfd00b60188009253e00b200dc01b00771bac005401b803602347a3401b80363d0c72d81f91e81006e7a180c900360a5c14f82cf007637fc7a3894b01563abc837800b0b7605ba01dd205108622e414f82cf0042396c7a380311296014c200887d0cfa1ebc62085dd0832135c85e93d10b2616ec07280248037006c0c381910076453c0168e11011a03d200dc0c9092a218400d8f090d4a03cc42188211cb23bea00dc14901921a940558351054e0a840a881571cb603ec000802d0036020c04e40fb81f603d607a8e3c81f716ec0629270819303247a440f9ac5a3d1a03dc0a100f503de740956b1d1d004e13e8012819f1b7c7a440c9819e02fa038c0c91f0638447b48f7d00e23e1207ac6eb1c2103ce88b8c15092a402a077ce3b2ad638ca063c0c71f0903b633f89ee81d30a9c5738fde81c7029441a88c12ad63da406ec4451ee503460688f4881b3002c3688f4881ab13cc6ed40d3969657f2067c0cf0ed6034636f800a819f0bcc064cf190183003c0608f46818f003c7c140c18bd20a7c6348efa817f003c7a340b7a71a396a02dc48f00b649e2058c17326f102be050852108dd02b60268497088a44ac21184e5017d027629080a108de13ac135409b8b5e146c8c1948280cf1a3c346812e806f125c2268067006d021602694d4808f12640234081a3ca481203dd23f2575004e229864d15624efc009406f80b609d202fc3032b1d003e368800e80af057c0f440558062206a024c4810f61011e98084be808b184c27691f6807b00c4999403b830e453c11a4033992600cc643403581fa04a2019c2b11bb62124358400180023fc2016c0011bf900ae0008f168053000479b402580023cfa00dc0011d590036696800d1a15004ea7f845328b22bea006c3c71a29002e0008f32801300047f5400780023de2001ce83000312b4005800f1e9200340608039000e121c9a78f41001a001c06080390036459c2ce855f000600d403084870002002c0f9844f11c6503408a800928220a5c0a4815700260104305828304461b84857867b1f6500260048034803707cc7a180010006113c01a88e30c6e0034a0684a3000e030404f800b0a3613e424d801b1e96049c0a492888037002c370800080130abc0014007895a000c02380348003001c01980070002002400d8029095a002c0078003010e00941438f528053002401480070002000c043801b0092000c0438025007212b4005800f007600ac01685ed052e01bc9ea403b8006021c01284ad0016003c43786531c163ba2012c4ad000606f402a4001800e002c256800f0036002401d8001004a015c022803c80af015c256800b001e4504705403d895a000c04381bd013e002c0078cf3007a033ca4080f280af12b40018047810e020201dc007007501160548d44807712b4005800f02fe3512014c007005100262568007001203bc005401b808e001e243800b008a000c00d82cf0182015c01c803b000e4d3c9ab88d5106e503c212813504e23802003c4870036030402b803b000200e4051800b053605e49ab93730f5e235426b88371f42503c45580071bed015e092807b0036015c2568003059e06f4005800f008a017c04f809b007a033c93a85c11c9e2bdc22c813301e501ee092817f0135017e06080091b3a49546c0403b895a00ec0014057895a000c00d803b859e020200dc4870076006c02b808500be00e407c405f80be02a403d405f8036021402b8009095a002c007800300ea017c03d80cf153a3afc7be82611efd021602b801b0016021403d935711aa20844a540858152015c00d8009000601d454e92551d7d01ee00d8d0c80bf006c0048da480af01147b4801b80760024001808700ae006c00682871b31015e001800b2716021c01d80090036328c0bc826d0f5e055c6d8403b895a000c01d80f48093000c020809f001612b4007805f041d00ee0018087006b00246cb401b8006021c0638009895a002c0078f490006002409d80350036071c01d80a3018200e4004848926ae544c629937311aa236c46985dd09ae20dc45c888b207e) (ReplayFast.packedGroup 6 0x3d1c04b8003010e318401286f100b201746ee805f1d1e3a0414285110a2a3a2c0408e8c80bf30f402ec0cf004a016479380031bfe00040438c610bd21bc4018814b014a20d4460956b1e89009601285e880b30004378878c8067000404f849d0b5e146c019403d813e1f8c3b682508043051c0328140801300c401e400380161bcc36f80010dd612740438c61000606748ff8c5d017a0aac004901720323f8c33f9546801300043758c5d23fe00840438c611e863d1c79380ed1e91000e000809f00121bc4010849d00d21bac001806d12b6439c16f805d0a02110ca06844b0d8a1c340428049026e01bc1c881431e11000e00080210012170c37886eb093a017c0438c610c92000c8069013202e406474a90051fc6166428580590c56295413a400380021bc424e805f0c92008400485c300063a3480590071fba4b044524003804200242e186f1015a1f840018e8f20224b047b0400380021bc424e805f0c92008400485c3015a1f8437580031d2240547ef92c100e1000e00080210de200242e180ad0fc2021c630807b1fc23f6c062800280f7000424e806900be02b40438c610dd60084378830d0012170c3f080ed2006165c3be8b1b0f6e52a41f282d480bb1c3c38987150d2201ea004c0010de2127402f80af0baa19f48d28165015a00843f086eb0182032402e80b3016a00246a082331f8d0026000808718c203b4065823319aa002469740cb8002021c73d8fbf0013167c00488e280bb402474890150f820172064c0010dd6008437891a5093a02bc33e805f0baa03040438c610f1a03248079009202a27bc7ef40c98002008424e86f10f1a1bac0b291a5015e19f402f85d5018202b43f0808718c203240628fdd200e18ac57d84bd034503266a282a713be3c22062c7c1018a017474740c580021f043c680ed1d0201762cf805c8183000424e808718c2403480990172032351c11980971f9a1e340f08fe30c56032c1428567161d02d669f82331f8902ce6a282331f9501a60008069035a02e2056c001093a0af40d880bc811b023478c40919e02024468240aba4ce140a053c001014e149c00586bb0109029e00081b3094e02f2051ce9108b6332a032c3832469008600580010146129c0d980bd057e1bac000809f0366149c00e814700d201b42538085022e008428180648147558c00040a19fde0002010c09f0e26008204fc09f000102762268c6081370ffc34d810108dd026663d8094802b00542ab406f876e04f40df40098f82124424e809f00da256c87386f1030e0aac03788fd0011024e08b834e81031bcc2d786df0101021604f849d08dd01c63e08070804f009c00040818932146c019802d0042140c04d83090fb9009e0058027094e0214005942124ce4564a4686f32a9206a49a18081058d021604980852659024e379800a810b16e40d4858b0faa0204a3c954881070cb41eb84c68103002c36d802680fb127404f80a680f312748ba4077861601a433740718c562ffa001c7c10cfe1244297850b0b2e1df45308a65180a000c86b8bfc80df15c42b9850909e2073c79540538fba06e4029405d963a12f4580405b893a000202bc3bd0431015624e807d2071014e1de80bc808f01b40c940458dc6492a01ec8f9245500e604f8642800300046cb4037803a0044073403388de19d4014858680034694000402d8e26149401481610b0d00a6292876d08dd008638a86910c5d000e428889712d624b4001401391e6248c0db891f13a900060008cfc801319fc8e340038d5e193c3fd400180160004375802900620024064801300063d0477d9205108620dc99c8c191cb64cc46ff40098026000c00080091df6322444c40098dd60006a4a80211f06000472c8fc8800300840098c9300a6002400180010b5e032469a91510346424c7488fdf1c7a403c42281448043002c00480130006008427484c322890086a4a80251df500260058f41004200b40098003038e032424a8033006200dc9988e3d183220dc00440378062004c00193311bfe032433f84950132054c2888c19106a21444ba8173228900ce0648013000602646499331011a30e4641851128ee11442a7806f192100b6009802d0066324a016c03900260084064800300621dac7c19331240a347471e4021804200b472d80370073400414f8f7c806f03240098037192602047c14037816a032433f8159092a0264200938d106a40fc4288509006e2184902818700e2097c8624037802600ce14f8c6c805b0084012ce591e310086208801301921a940018021004a00b40238037041a00e40198c911d1e0be499c8ffe806703240098055006500e66368e6b1efa3e04018815901c500de3b380c9052e0ac47738ee520763b4a016d4d90146155a012c0130006126406486a5088a12fc2da86f729b203e2010c013000612640148021009a11142118025293a00c406480a5106a40fc6ff81451cb5009600980030062032424a86a5018a149c73385d10d2200943b9847f028e05240c38af88053004c63040218de20082012c3430d210086010949d0062014c0648495014a4a2c41a88c101ee0624077402180423c2415380c9201e39e407440218192024c022401ba1b2077a009c01301a2006a009c00b00361bc47a280211e3200fc00d86a529fe277401286f318be3abc009801a804b)))) (q (q (ReplayFast.packedGroup 6 0x17c05382f102e631249b280bb2865029e0588cfc80f700fc034804301d60054193807a814b1b8c7a240a3802a01d2050c041013f01a4021403d8d8600f2045c08b0085026e8d28cfd01360a7c01d409b8146525467e409981de03a204bc01501d900e628d85af007213ac03e408d86060c04046407780b60184052406581ba0192018c09d002d004e02d80270b76003c009803080eb01d403b407380ea01ca021c04318c1022e1408c6080d30484630403f807e3182020c04118c101860308c60805300a4072405d8cc6017202ac2ad000d014e3a28006809b17ec003404784b200ea021c061011500d619680828027004c055403180b6003c03e804700be22b2016c05b001e1484050806900fa22b402340298052014a003c007012d0066004800a800f0024003401386ca011a004d08f19fa00ec00c84e90012030c26193170335002601680190012016c009829f00620a5c773403189d2180c3098fd7248e02ca009c01909d2002430b8031002656b40cd4013809a015400981c7008649f405380350652089a018c009003213a40268013038e010c02d801f0442506404c8ac500dd00b600c84e922a20134004809b005a038c9688221283100b600c800900b6454402c80910ba200c42d780c3005a1b6c348409b8012016c8a880590122174401884e900aa074496592af09fd016628d83ea806313a48a8800900b6035c95780e68033002402d94950c2e006422280bd0172013489584e5019614040e280c4803301547a28013008631840188019232220bc41b93371e81006600480192929015602a94d91d5d01562f4829700b1000e04f809a8003000c02a8000808f000c023800081df027c08b4093813e024a029c053000103b6001866f000101e603c800081d3557400040398072000203ec07d000100b604f802c8053027c01440e783c20002069c00301a500d604f8034801b000c00640e5813e046a071c09f042d038600183c481bb000c8bf40db80062d2a06bc09f0ac5035604f833c81a3224400040cf8006115a066c37f0001032e04f80e0819314e400040c7813e42ea062c09f0a0d030e04f869e81834d0c00040bf82ca000205ec8e3000102ee61080008173503400040b59ff20002059c09f093502c6001894a815b027c24040ab92b60002053c0032145029683e800080d701ac00040a380063e0a04bc0031ed1024604f846e811b000c163408780063842042c00307f5020e00183fc8103000c1fb40078006001a03dc003051901de001829080c30184000407380060a3a017c09f005d01c605e800080df02e4000406da0720002033c06d0001016600180590dda3e1a02cc00300b21b5c7c2405988a20024a6c8609234a016487280030aed016600180090c12004c0218c610bba01640189337107a42fc0db8f8280b3000c8d28d0c809f000c1318efa8027396c850804318c2004c67e4049800202ac0f0404388a6010a009c0010006025c00480490806013c7a284510c1201647358f83004e1bb403c8f7f0dae3e1c7be8f85258e004a02cc001013e00240278f450c12536424e86d70cda1bb402c802702360a7c7739015202e402412b89e880b30a7c748404f80760a7c05f804900760a7c12c8009202a185c14b8ee88093013c0248f44809f000400180090c12114432d88e31ee60a7c7ef40498006000432680490f1a3dca024c0010c9a002414f878d1fbe006630b821480130064000938908a23d140008003093a002402c94ff2712114422286e700de013c033805f01b6092c63082630092040a033c00100061b9c1258c61051e492c7a28ab5157e040c1e68bb50eb21d44a548aab155e0c3c38c8abd03b20dac446404f80024e24228804f00ce3d12037c09f0002046c016805280cb0004001806480cf000402c938900061a4ca7f8c61018e3afc0f280dc80b3000c02c908f01210166027800315de155a027c001000601640278009093a0196325918f0cdd017e000800300ed0166000800327121144a7f81d50093272c00a83d726ca000c0008015001212743374015800201ac11e90388013027c000800329fe127400a80190dae00249b186db0176003c10c8049051e42340ea90a30522013c9ef9089065a067410180d7012602c404f832d0aa60d4c0418fb2809300040048049009e23ec17782308093000c007908f0aad00de0018303060e0ff2004c001211e006436b801529fe127436d9171013e000c02b800f23ee13b402484d722da318401b800900e64b04051400980063e1c1318008806f000c01b8f871a8e0a7c80b40378002000c1a980370375015e04f80010186015c05e4037912251ea00cc04d097a108a00ad1f7013e1b6c673908f001e000402c841d002a139400c800306ba155a00ac001013e000ca7f80a70dae016420e84ed09ca009c24e89cb006e061406b800f073201240498291065a005201bc0030002009ca7f86d703aa0ccc4e5828f00b2111400c80670e2e060c12083d7006e017600089eb207101660268422801335748108ea30012407a021c00100864e3a01dcefb000700ec00140178002027c251940d11c6439c4ad8365002d009609180b08007002c0018f47004a02342f440038dbe3d2402c8f270de23d1401280270de63d1c000808718c217a404b828500063d0c28a80ed1c7d0096000809f0bd2) (ReplayFast.packedGroup 5 0x20ec284811100de01c447b801d0a8e135c00080210111001e000800b00123c6c002803b003e396c00587790012016c2d281592672070c41d85090a2221ac0ef818700de01c400e80211bf100160058017003e1de4004805b00c201bc0c38005000e396c01985a502b2077c43488f50a8a142402d80610176010403b809b01ae0324032403380023c6a002c005006300047a04005803e396c005805b00c201bc0c380170ef21f942d281590036545c0ac805b00c201bc0c3886b11ee565c2a384d7000a04440ee80e12ab2021a002c05b00c201bc0208043000a005405a80868037056400d936e802f007c72d8001002e002c06780090066026c3bc805b0b4a1a740488509023e33f200bc0010016016c056801f0fca41c484f92e30022005c31d835100da48d41b3401f8002002c00480030062007c019c04d1d51007e04d86a10016026c00f806d00b602ec00780258096019200fc7e5001600c4019809b00c2007c008801d28963124012860b014500ce00080030012016c3db8b41015a4354874800f04524d9404b40318002000c00480a9213e05dc0298ece805b0cc401a402b80562bd457987e915d900ae0158b2d0fee2c72015c7eb0fe22c6a00cc01900b6015a014c001048a349465c81551a29006602d80290fb20354361858300e1005e1c48084802702641c940018002026a002c04101150006000800b0dc600c40bf8cfd01b23d140238f268003002c3718017005a019c002800f00720002002c0050026002a002c01900560014018c03100c2002c02d8068806300cc00586e3006100ce03080490f5e002c02d86e7006602bc27594f880930124005805b01290126030800b0dce00ce007805b00de0004019805b2592016402484c900f9005e25e8016807f1b8c03b808d0eb100f6035806126ca463c1938074806b0344041402781a200d2009c09b00b6004c03080bb00ee003c06e80130142000c03c801300c2027402e85bb001e016c07680770486013c3739625011a1d6405d80bf0126009c01e803f06a64f647d984c724ba05d403d404f80b61ea434e86a10bb6031a01fc05b00c201bc0f5803f0085004e001809b000b1b8c03c800900260e6a001c09b014e177404f8003019a0294028804f0009000e01380a7015633f405486e30012016c00140ab9e82029c2ee910b02a637fa04fc0a70dc6009c03080cd00b6002404f80410005027e030805b001e01dc05d80dd013d029e05380738076026c3738f4b00b61b9c0138057214233f405580a50c9a013c0398297157e003c77187c11dd102ae02d806100d301dc01f80690176010c00780dc814f428402d809b001e)) (q (ReplayFast.packedGroup 3 0x182c00c800700020044112806d00de03b40468003006e036c0f380cd0025000e3f287530005001e3f2800b01360064002800f00b6005488c80ed00c2028c19682cc8003002c02d809b001e017c30587e5000203b400e9195126e001c068832500fe02040478034800f1f9400580190007001416640018002002c02d809b0fca1814305861500d60c0c102806d005e1d4c1138023000e000c3f2800b01360064002800f0152002417882070052034c02a800d00c5001e00580c100b6037c161869b012100160028125002d001600580170152007c3bc805b000a00ec72d83cb000e00c400d85a502b202dc0e190fd030e) (q (ReplayFast.packedGroup 2 0xfc005800100e600140018076800b1f94005809b00320014000807300b600ec003803b0016001400080731cb60f2c3f28019231200aa003c027005a01140dd40018016016c000809b001e1b8c01e806d01760092001c0050016016c3f2809b001e0064046803505990006005800500b61f9404d800f0c2a) (ReplayFast.packedGroup 0 0x16026c3738f4b0fca002c04d800f000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32015 : (runProg 6 (evenMask 217) (s32015,get4 s32015 0) p32015).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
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
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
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
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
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
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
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
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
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
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 41, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z6421 := (m.poolC false [20, 43] [24] 0 0 (by decide))
  have Z6422 := (m.poolC false [20, 43] [24] 1 0 (by decide))
  have Z6423 := (m.poolC false [20, 43] [58] 0 0 (by decide))
  have Z6424 := (m.poolC false [20, 43] [58] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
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
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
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
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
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
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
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
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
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
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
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
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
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
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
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
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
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
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h22 h36 h38 h44 h72 h74 h85 h102 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u86 := (R u22 Z1095 22)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6421 u21 21) u44 44) u85 85) u108 108)
  have u89 := (R (R (R (R Z6422 u21 21) u44 44) u85 85) u108 108)
  have u59 := (R (R (R (R Z6423 u21 21) u44 44) u85 85) u108 108)
  have u123 := (R (R (R (R Z6424 u21 21) u44 44) u85 85) u108 108)
  have good : Claims4 f s32015 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u120 Z3292 120),(R (R Z7820 u44 44) u108 108),(R u1 Z3 1)⟩,⟨(R Z828 u72 72),Z4372,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5850,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2571,(R (R Z7326 u21 21) u85 85),Z2571,Z2571⟩⟩,⟨⟨Z176,Z3538,Z176,Z176⟩,⟨Z1029,(R (R Z4755 u8 8) u72 72),Z1029,Z1029⟩,⟨(R (R u101 Z1904 101) u102 102),Z6839,(R (R u101 Z1904 101) u102 102),(R (R u101 Z1904 101) u102 102)⟩,⟨(R u37 Z2712 37),(R (R Z7454 u44 44) u108 108),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R u91 Z546 91),Z3757,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1379 91),(R (R (R Z4867 u8 8) u36 36) u72 72),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R (R Z2219 u108 108) u123 123),(R (R Z6966 u21 21) u85 85),(R (R Z2219 u108 108) u123 123),(R (R Z2219 u108 108) u123 123)⟩,⟨(R u57 Z2915 57),(R (R Z7575 u21 21) u85 85),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u74 Z716 74),(R (R Z3994 u8 8) u72 72),(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1533,Z5165,Z1533,Z1533⟩,⟨Z2421,(R (R Z7082 u21 21) u85 85),Z2421,Z2421⟩,⟨Z3174,(R (R Z7669 u44 44) u108 108),Z3174,Z3174⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3317,Z7845,(R u65 Z27 65)⟩,⟨Z918,(R Z4516 u36 36),Z918,Z918⟩,⟨(R Z1760 u102 102),Z6727,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2591,Z7347,Z2591,Z2591⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3591,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u22 Z1112 22),(R (R Z4777 u8 8) u72 72),(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨(R u101 Z1996 101),Z6891,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u120 Z2790 120),Z7482,(R u120 Z2790 120),(R u120 Z2790 120)⟩⟩,⟨⟨(R u74 Z602 74),Z3809,(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R u27 Z1403 27),(R (R Z4891 u8 8) u72 72),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u101 Z2311 101),Z6992,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 Z2950 57),(R (R Z7594 u21 21) u85 85),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z754,(R (R Z4026 u8 8) u72 72),Z754,Z754⟩,⟨(R u27 Z1564 27),(R Z5272 u36 36),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2449,(R (R Z7105 u21 21) u85 85),Z2449,Z2449⟩,⟨Z3197,(R (R Z7698 u44 44) u108 108),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3382,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u91 Z971 91),(R Z4572 u36 36),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1815,Z6787,Z1815,Z1815⟩,⟨Z2639,Z7383,Z2639,Z2639⟩⟩,⟨⟨(R (R Z429 u10 10) u25 25),Z3642,(R (R Z429 u10 10) u25 25),(R (R Z429 u10 10) u25 25)⟩,⟨Z1193,(R (R Z4813 u8 8) u72 72),Z1193,Z1193⟩,⟨Z2064,Z6927,Z2064,Z2064⟩,⟨(R u120 Z2840 120),Z7506,(R u120 Z2840 120),(R u120 Z2840 120)⟩⟩,⟨⟨Z666,Z3841,Z666,Z666⟩,⟨Z1477,Z5082,Z1477,Z1477⟩,⟨(R Z2350 u38 38),(R (R Z7018 u44 44) u108 108),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 Z2982 121),(R (R (R (R Z7612 u21 21) u44 44) u85 85) u108 108),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z774,Z4096,Z774,Z774⟩,⟨Z1603,Z5417,Z1603,Z1603⟩,⟨(R Z2483 u108 108),(R (R Z7153 u44 44) u108 108),(R Z2483 u108 108),(R Z2483 u108 108)⟩,⟨Z3219,Z7735,Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3446,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1007,Z4669,Z1007,Z1007⟩,⟨(R Z1869 u108 108),(R (R (R (R Z6811 u21 21) u44 44) u85 85) u108 108),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u120 Z2678 120),(R (R Z7419 u21 21) u85 85),(R u120 Z2678 120),(R u120 Z2678 120)⟩⟩,⟨⟨(R u74 Z499 74),Z3708,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u120 Z1245 120),(R (R Z4842 u8 8) u72 72),(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨Z2148,Z6948,Z2148,Z2148⟩,⟨(R u120 Z2896 120),(R (R Z7546 u44 44) u108 108),(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨Z699,Z3880,Z699,Z699⟩,⟨(R u22 Z1508 22),Z5136,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨Z2388,(R (R Z7055 u21 21) u85 85),Z2388,Z2388⟩,⟨(R u57 Z3118 57),(R (R Z7629 u21 21) u85 85),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R Z802 u8 8),Z4170,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1641,Z5737,Z1641,Z1641⟩,⟨Z2547,Z7303,Z2547,Z2547⟩,⟨(R Z3262 u123 123),(R (R Z7780 u44 44) u108 108),(R Z3262 u123 123),(R Z3262 u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u120 Z3299 120),(R (R Z7824 u44 44) u108 108),(R u1 Z9 1)⟩,⟨(R u65 Z872 65),(R Z4432 u36 36),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5855,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2579,(R (R Z7330 u21 21) u85 85),Z2579,Z2579⟩⟩,⟨⟨Z187,Z3543,Z187,Z187⟩,⟨Z1034,(R (R Z4759 u8 8) u72 72),Z1034,Z1034⟩,⟨(R u37 Z1962 37),Z6850,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u101 Z2732 101),Z7467,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u91 Z555 91),Z3764,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1388 91),(R (R Z4873 u8 8) u72 72),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2276,(R (R Z6970 u21 21) u85 85),Z2276,Z2276⟩,⟨(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R (R (R Z7581 u21 21) u44 44) u85 85) u108 108),(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩⟩,⟨⟨Z726,(R (R Z4002 u8 8) u72 72),Z726,Z726⟩,⟨Z1542,Z5177,Z1542,Z1542⟩,⟨Z2430,Z7090,Z2430,Z2430⟩,⟨Z3181,Z7673,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3339,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z931 u86 86),Z4532,(R Z931 u86 86),(R Z931 u86 86)⟩,⟨Z1765,Z6738,Z1765,Z1765⟩,⟨Z2597,Z7351,Z2597,Z2597⟩⟩,⟨⟨(R (R (R Z296 u72 72) u86 86) u102 102),Z3596,(R (R (R Z296 u72 72) u86 86) u102 102),(R (R (R Z296 u72 72) u86 86) u102 102)⟩,⟨(R u22 (R Z1117 u21 21) 22),(R (R Z4785 u8 8) u72 72),(R u22 (R Z1117 u21 21) 22),(R u22 (R Z1117 u21 21) 22)⟩,⟨(R u101 Z2000 101),Z6898,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2819,(R (R Z7491 u21 21) u85 85),Z2819,Z2819⟩⟩,⟨⟨(R Z616 u108 108),Z3816,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u91 Z1423 91),(R (R Z4901 u8 8) u72 72),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u101 Z2320 101),Z6997,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 Z2954 57),(R (R Z7599 u21 21) u85 85),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z759,(R (R Z4040 u8 8) u72 72),Z759,Z759⟩,⟨(R u27 Z1571 27),Z5354,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2458 u44 44),Z7114,(R Z2458 u44 44),(R Z2458 u44 44)⟩,⟨Z3201,(R (R Z7712 u44 44) u108 108),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3388,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u91 Z980 91),Z4624,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1848,Z6797,Z1848,Z1848⟩,⟨(R Z2645 u123 123),(R (R Z7398 u21 21) u85 85),(R Z2645 u123 123),(R Z2645 u123 123)⟩⟩,⟨⟨(R u65 Z443 65),Z3651,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1197 u85 85),(R (R Z4820 u8 8) u72 72),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u121 Z2093 121),Z6932,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2850,Z7516,Z2850,Z2850⟩⟩,⟨⟨Z671,Z3860,Z671,Z671⟩,⟨(R (R Z1495 u85 85) u89 89),Z5103,(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,⟨Z2358,Z7022,Z2358,Z2358⟩,⟨(R (R Z3075 u44 44) u59 59),(R (R (R (R Z7616 u21 21) u44 44) u85 85) u108 108),(R (R Z3075 u44 44) u59 59),(R (R Z3075 u44 44) u59 59)⟩⟩,⟨⟨Z778,Z4120,Z778,Z778⟩,⟨Z1622,Z5601,Z1622,Z1622⟩,⟨(R Z2487 u108 108),(R (R Z7157 u44 44) u108 108),(R Z2487 u108 108),(R Z2487 u108 108)⟩,⟨(R Z3232 u59 59),(R (R Z7751 u44 44) u108 108),(R Z3232 u59 59),(R Z3232 u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3470,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1013,Z4676,Z1013,Z1013⟩,⟨(R u37 Z1881 37),(R (R Z6816 u21 21) u85 85),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u120 Z2684 120),Z7426,(R u120 Z2684 120),(R u120 Z2684 120)⟩⟩,⟨⟨(R u74 Z507 74),Z3716,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R (R Z1331 u10 10) u25 25),(R (R Z4848 u8 8) u72 72),(R (R Z1331 u10 10) u25 25),(R (R Z1331 u10 10) u25 25)⟩,⟨(R u74 Z2161 74),(R (R Z6952 u44 44) u108 108),(R u74 Z2161 74),(R u74 Z2161 74)⟩,⟨(R u120 Z2900 120),(R (R Z7550 u44 44) u108 108),(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨(R u74 Z703 74),Z3886,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1512,Z5147,Z1512,Z1512⟩,⟨Z2398,(R (R Z7061 u44 44) u108 108),Z2398,Z2398⟩,⟨(R u121 Z3137 121),(R (R Z7645 u44 44) u108 108),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z807,Z4184,Z807,Z807⟩,⟨Z1646,(R Z5774 u36 36),Z1646,Z1646⟩,⟨Z2554,Z7310,Z2554,Z2554⟩,⟨Z3267,Z7794,Z3267,Z3267⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u120 Z3304 120),(R (R Z7828 u44 44) u108 108),(R u65 Z19 65)⟩,⟨Z887,Z4468,Z887,Z887⟩,⟨Z1712,Z5866,Z1712,Z1712⟩,⟨Z2583,(R (R Z7336 u44 44) u108 108),Z2583,Z2583⟩⟩,⟨⟨Z191,Z3568,Z191,Z191⟩,⟨Z1040,(R (R Z4765 u8 8) u72 72),Z1040,Z1040⟩,⟨(R u37 Z1972 37),(R (R Z6865 u44 44) u108 108),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R Z2748 u85 85),(R (R Z7471 u44 44) u108 108),(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨Z565,Z3780,Z565,Z565⟩,⟨(R u27 Z1395 27),(R (R Z4880 u8 8) u72 72),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u37 Z2285 37),Z6977,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2939 121),(R (R Z7585 u21 21) u85 85),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z739,(R (R (R Z4009 u8 8) u36 36) u72 72),Z739,Z739⟩,⟨(R Z1550 u86 86),Z5184,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2434,(R (R Z7096 u21 21) u85 85),Z2434,Z2434⟩,⟨Z3186,Z7679,Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3353,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z935 u86 86),Z4548,(R Z935 u86 86),(R Z935 u86 86)⟩,⟨Z1797,(R (R Z6766 u21 21) u85 85),Z1797,Z1797⟩,⟨(R Z2616 u59 59),Z7358,(R Z2616 u59 59),(R Z2616 u59 59)⟩⟩,⟨⟨(R Z323 u8 8),Z3616,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1158,(R (R (R Z4789 u8 8) u36 36) u72 72),Z1158,Z1158⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z6918,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R Z2829 u56 56),(R (R Z7495 u21 21) u85 85),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨Z643,Z3823,Z643,Z643⟩,⟨(R u91 Z1427 91),Z5065,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2330,Z7006,Z2330,Z2330⟩,⟨(R u121 Z2974 121),(R (R Z7604 u21 21) u85 85),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z764,(R (R Z4048 u8 8) u72 72),Z764,Z764⟩,⟨(R u91 Z1585 91),(R Z5377 u36 36),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2464,(R (R Z7121 u44 44) u108 108),Z2464,Z2464⟩,⟨Z3205,(R (R Z7716 u44 44) u108 108),Z3205,Z3205⟩⟩⟩,⟨⟨⟨Z88,Z3410,Z88,Z88⟩,⟨Z992,Z4648,Z992,Z992⟩,⟨Z1856,Z6801,Z1856,Z1856⟩,⟨Z2651,Z7406,Z2651,Z2651⟩⟩,⟨⟨(R u74 Z488 74),Z3670,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u22 Z1202 22),(R (R Z4825 u8 8) u72 72),(R u22 Z1202 22),(R u22 Z1202 22)⟩,⟨(R u121 Z2106 121),Z6936,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u120 Z2888 120),Z7528,(R u120 Z2888 120),(R u120 Z2888 120)⟩⟩,⟨⟨Z679,Z3864,Z679,Z679⟩,⟨Z1500,Z5115,Z1500,Z1500⟩,⟨Z2371,Z7026,Z2371,Z2371⟩,⟨(R (R Z3099 u108 108) u123 123),(R (R Z7620 u21 21) u85 85),(R (R Z3099 u108 108) u123 123),(R (R Z3099 u108 108) u123 123)⟩⟩,⟨⟨Z787,Z4136,Z787,Z787⟩,⟨Z1629,Z5675,Z1629,Z1629⟩,⟨(R u121 Z2519 121),Z7172,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3240,Z7757,Z3240,Z3240⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3509,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1018,Z4728,Z1018,Z1018⟩,⟨(R u101 Z1895 101),Z6826,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2688,(R (R Z7437 u44 44) u108 108),Z2688,Z2688⟩⟩,⟨⟨(R u74 Z511 74),Z3724,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u74 Z1350 74),(R (R Z4856 u8 8) u72 72),(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2170,Z6956,Z2170,Z2170⟩,⟨(R u120 Z2904 120),Z7560,(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨(R u74 Z708 74),(R (R Z3976 u8 8) u72 72),(R u74 Z708 74),(R u74 Z708 74)⟩,⟨Z1516,(R Z5151 u36 36),Z1516,Z1516⟩,⟨Z2406,(R (R Z7069 u21 21) u85 85),Z2406,Z2406⟩,⟨(R u121 Z3144 121),Z7650,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z815,(R Z4216 u36 36),Z815,Z815⟩,⟨Z1650,Z5796,Z1650,Z1650⟩,⟨Z2560,Z7315,Z2560,Z2560⟩,⟨Z3274,(R (R Z7800 u44 44) u108 108),Z3274,Z3274⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u120 Z3308 120),(R (R Z7832 u44 44) u108 108),(R u65 Z23 65)⟩,⟨Z898,Z4488,Z898,Z898⟩,⟨(R Z1737 u38 38),Z6721,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2587,Z7341,Z2587,Z2587⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3575,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u22 Z1108 22),(R (R Z4772 u8 8) u72 72),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨(R u101 Z1986 101),Z6879,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R (R Z2774 u38 38) u56 56),Z7475,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨(R Z590 u44 44),Z3787,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u27 Z1399 27),(R (R Z4886 u8 8) u72 72),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u37 Z2296 37),(R (R Z6985 u44 44) u108 108),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨Z2946,(R (R (R (R Z7590 u21 21) u44 44) u85 85) u108 108),Z2946,Z2946⟩⟩,⟨⟨Z747,(R (R Z4016 u8 8) u72 72),Z747,Z747⟩,⟨(R u27 Z1554 27),Z5192,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2439,(R (R Z7101 u21 21) u85 85),Z2439,Z2439⟩,⟨Z3193,Z7691,Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3375,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u27 Z954 27),(R Z4556 u36 36),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1801,(R (R Z6772 u44 44) u108 108),Z1801,Z1801⟩,⟨Z2626,(R (R Z7378 u44 44) u108 108),Z2626,Z2626⟩⟩,⟨⟨(R Z348 u72 72),Z3633,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R Z1170 u21 21),(R (R Z4794 u8 8) u72 72),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u120 Z2043 120),Z6922,(R u120 Z2043 120),(R u120 Z2043 120)⟩,⟨(R u120 Z2834 120),(R (R Z7499 u21 21) u85 85),(R u120 Z2834 120),(R u120 Z2834 120)⟩⟩,⟨⟨Z654,Z3835,Z654,Z654⟩,⟨Z1446,Z5072,Z1446,Z1446⟩,⟨Z2341,Z7011,Z2341,Z2341⟩,⟨(R u121 Z2978 121),(R (R Z7608 u21 21) u85 85),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z770,Z4076,Z770,Z770⟩,⟨(R u91 Z1592 91),Z5410,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2471,(R (R Z7130 u44 44) u108 108),Z2471,Z2471⟩,⟨Z3209,Z7720,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3437,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1002,Z4662,Z1002,Z1002⟩,⟨(R Z1865 u108 108),(R (R Z6807 u21 21) u85 85),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R (R Z2672 u36 36) u56 56),(R (R Z7415 u21 21) u85 85),(R (R Z2672 u36 36) u56 56),(R (R Z2672 u36 36) u56 56)⟩⟩,⟨⟨(R u74 Z495 74),Z3692,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R (R Z1226 u8 8) u56 56),(R (R Z4836 u8 8) u72 72),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨Z2122,Z6941,Z2122,Z2122⟩,⟨(R u120 Z2892 120),Z7542,(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨Z686,Z3874,Z686,Z686⟩,⟨Z1504,Z5131,Z1504,Z1504⟩,⟨(R Z2379 u102 102),Z7031,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨(R (R Z3103 u108 108) u123 123),(R (R Z7625 u21 21) u85 85),(R (R Z3103 u108 108) u123 123),(R (R Z3103 u108 108) u123 123)⟩⟩,⟨⟨Z796,Z4156,Z796,Z796⟩,⟨Z1634,Z5696,Z1634,Z1634⟩,⟨(R u121 Z2532 121),Z7297,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3257,Z7774,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3515,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1025,(R (R Z4744 u8 8) u72 72),Z1025,Z1025⟩,⟨(R u101 Z1899 101),Z6833,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2693,Z7441,Z2693,Z2693⟩⟩,⟨⟨(R u27 Z528 27),Z3749,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R Z1355 u89 89),(R (R (R Z4862 u8 8) u36 36) u72 72),(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2207,(R (R Z6961 u21 21) u85 85),Z2207,Z2207⟩,⟨(R u120 Z2908 120),(R (R Z7569 u21 21) u85 85),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨Z712,(R (R Z3982 u8 8) u72 72),Z712,Z712⟩,⟨Z1527,Z5159,Z1527,Z1527⟩,⟨Z2415,Z7076,Z2415,Z2415⟩,⟨Z3158,(R (R Z7660 u44 44) u108 108),Z3158,Z3158⟩⟩,⟨⟨(R Z824 u72 72),Z4260,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1655,Z5840,Z1655,Z1655⟩,⟨Z2564,(R (R Z7322 u21 21) u85 85),Z2564,Z2564⟩,⟨Z3283,Z7810,Z3283,Z3283⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3294,(R (R Z7821 u44 44) u108 108),(R u1 Z4 1)⟩,⟨(R Z829 u72 72),Z4396,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5851,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2573,(R (R Z7327 u21 21) u85 85),Z2573,Z2573⟩⟩,⟨⟨Z181,Z3539,Z181,Z181⟩,⟨Z1031,(R (R Z4756 u8 8) u72 72),Z1031,Z1031⟩,⟨(R u37 Z1959 37),(R (R Z6841 u44 44) u108 108),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u37 Z2714 37),(R (R Z7461 u44 44) u108 108),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u91 Z548 91),Z3760,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1380 91),(R (R Z4869 u8 8) u72 72),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R (R Z2220 u108 108) u123 123),(R (R Z6967 u21 21) u85 85),(R (R Z2220 u108 108) u123 123),(R (R Z2220 u108 108) u123 123)⟩,⟨(R u57 Z2916 57),(R (R Z7576 u21 21) u85 85),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z717,(R (R Z3996 u8 8) u72 72),Z717,Z717⟩,⟨Z1536,Z5171,Z1536,Z1536⟩,⟨Z2424,Z7083,Z2424,Z2424⟩,⟨Z3175,(R (R Z7670 u44 44) u108 108),Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3319,Z7846,(R u65 Z28 65)⟩,⟨Z924,Z4524,Z924,Z924⟩,⟨(R Z1761 u102 102),(R (R Z6735 u21 21) u85 85),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2592,Z7348,Z2592,Z2592⟩⟩,⟨⟨Z247,Z3593,Z247,Z247⟩,⟨(R u22 Z1113 22),(R (R Z4781 u8 8) u72 72),(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨(R u101 Z1997 101),(R (R Z6894 u44 44) u108 108),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R (R Z2804 u86 86) u102 102),Z7485,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u74 Z603 74),Z3810,(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R u27 Z1404 27),(R (R Z4893 u8 8) u72 72),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u101 Z2313 101),(R (R Z6994 u44 44) u108 108),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 Z2951 57),(R (R Z7595 u21 21) u85 85),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z755,(R (R Z4028 u8 8) u72 72),Z755,Z755⟩,⟨(R u27 Z1565 27),Z5282,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2450,(R (R Z7106 u21 21) u85 85),Z2450,Z2450⟩,⟨Z3198,Z7699,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3384,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u91 Z973 91),(R Z4578 u36 36),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1817,(R (R Z6793 u21 21) u85 85),Z1817,Z1817⟩,⟨(R Z2641 u123 123),Z7384,(R Z2641 u123 123),(R Z2641 u123 123)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3644,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1194,(R (R Z4814 u8 8) u72 72),Z1194,Z1194⟩,⟨(R u57 Z2067 57),Z6928,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u120 Z2841 120),Z7510,(R u120 Z2841 120),(R u120 Z2841 120)⟩⟩,⟨⟨Z668,Z3854,Z668,Z668⟩,⟨Z1483,Z5083,Z1483,Z1483⟩,⟨(R Z2351 u38 38),(R (R Z7019 u44 44) u108 108),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3052,(R (R (R (R Z7613 u21 21) u44 44) u85 85) u108 108),Z3052,Z3052⟩⟩,⟨⟨Z775,Z4100,Z775,Z775⟩,⟨Z1606,Z5587,Z1606,Z1606⟩,⟨(R Z2484 u108 108),(R (R Z7154 u44 44) u108 108),(R Z2484 u108 108),(R Z2484 u108 108)⟩,⟨Z3220,(R (R Z7748 u44 44) u108 108),Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3462,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1008,Z4670,Z1008,Z1008⟩,⟨(R Z1870 u108 108),(R (R Z6812 u21 21) u85 85),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u120 Z2679 120),(R (R Z7420 u21 21) u85 85),(R u120 Z2679 120),(R u120 Z2679 120)⟩⟩,⟨⟨(R u74 Z501 74),Z3710,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R (R Z1248 u72 72) u86 86),(R (R Z4843 u8 8) u72 72),(R (R Z1248 u72 72) u86 86),(R (R Z1248 u72 72) u86 86)⟩,⟨(R u74 Z2150 74),Z6949,(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨(R u120 Z2897 120),(R (R Z7547 u44 44) u108 108),(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨Z700,Z3881,Z700,Z700⟩,⟨(R u22 Z1509 22),Z5141,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨Z2389,Z7056,Z2389,Z2389⟩,⟨(R u57 Z3123 57),(R (R Z7632 u21 21) u85 85),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨(R Z803 u8 8),Z4178,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1642,(R Z5754 u36 36),Z1642,Z1642⟩,⟨Z2551,Z7304,Z2551,Z2551⟩,⟨(R Z3263 u123 123),(R (R Z7781 u44 44) u108 108),(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3300,(R (R Z7825 u44 44) u108 108),(R u1 Z11 1)⟩,⟨(R (R Z878 u85 85) u89 89),Z4440,(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5856,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2580,(R (R Z7331 u21 21) u85 85),Z2580,Z2580⟩⟩,⟨⟨(R Z188 u72 72),Z3550,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1035,(R (R Z4761 u8 8) u72 72),Z1035,Z1035⟩,⟨(R u37 Z1969 37),Z6851,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u101 Z2734 101),(R (R Z7468 u44 44) u108 108),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u91 Z557 91),Z3775,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1390 91),(R (R Z4874 u8 8) u72 72),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u37 Z2278 37),Z6972,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2931 121),(R (R Z7582 u21 21) u85 85),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z727,(R (R Z4004 u8 8) u72 72),Z727,Z727⟩,⟨Z1545,Z5178,Z1545,Z1545⟩,⟨Z2431,Z7092,Z2431,Z2431⟩,⟨Z3182,Z7674,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3341,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z932 u86 86),Z4542,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R Z1786 u36 36),Z6745,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2600,Z7353,Z2600,Z2600⟩⟩,⟨⟨Z300,Z3613,Z300,Z300⟩,⟨Z1148,(R (R Z4786 u8 8) u72 72),Z1148,Z1148⟩,⟨Z2009,Z6899,Z2009,Z2009⟩,⟨Z2821,(R (R Z7492 u21 21) u85 85),Z2821,Z2821⟩⟩,⟨⟨Z621,Z3818,Z621,Z621⟩,⟨(R u91 Z1424 91),(R (R Z4902 u8 8) u72 72),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u101 Z2322 101),Z6998,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u57 Z2955 57),(R (R Z7600 u21 21) u85 85),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z760,(R (R Z4042 u8 8) u72 72),Z760,Z760⟩,⟨(R u27 Z1572 27),Z5361,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2460 u44 44),Z7115,(R Z2460 u44 44),(R Z2460 u44 44)⟩,⟨Z3202,(R (R Z7713 u44 44) u108 108),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3390,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u91 Z982 91),Z4628,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1850,Z6798,Z1850,Z1850⟩,⟨(R Z2646 u123 123),Z7400,(R Z2646 u123 123),(R Z2646 u123 123)⟩⟩,⟨⟨(R u65 Z447 65),Z3661,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1198 u85 85),(R (R Z4821 u8 8) u72 72),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u121 Z2096 121),(R (R Z6933 u21 21) u85 85),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2858,Z7518,Z2858,Z2858⟩⟩,⟨⟨Z673,Z3861,Z673,Z673⟩,⟨(R Z1496 u89 89),Z5106,(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨Z2365,Z7023,Z2365,Z2365⟩,⟨(R (R Z3076 u44 44) u59 59),(R (R (R (R Z7617 u21 21) u44 44) u85 85) u108 108),(R (R Z3076 u44 44) u59 59),(R (R Z3076 u44 44) u59 59)⟩⟩,⟨⟨Z780,Z4124,Z780,Z780⟩,⟨Z1626,Z5636,Z1626,Z1626⟩,⟨Z2488,Z7161,Z2488,Z2488⟩,⟨(R Z3233 u59 59),(R (R Z7752 u44 44) u108 108),(R Z3233 u59 59),(R Z3233 u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3472,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1014,Z4684,Z1014,Z1014⟩,⟨(R u37 Z1885 37),Z6819,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u120 Z2685 120),(R (R Z7427 u44 44) u108 108),(R u120 Z2685 120),(R u120 Z2685 120)⟩⟩,⟨⟨(R u74 Z508 74),Z3718,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨Z1344,(R (R (R Z4849 u8 8) u36 36) u72 72),Z1344,Z1344⟩,⟨(R u74 Z2162 74),Z6953,(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨(R u120 Z2901 120),(R (R Z7551 u44 44) u108 108),(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨(R u74 Z704 74),Z3887,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1513,(R Z5148 u36 36),Z1513,Z1513⟩,⟨Z2401,Z7063,Z2401,Z2401⟩,⟨(R u121 Z3138 121),Z7646,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z809,Z4186,Z809,Z809⟩,⟨Z1647,(R Z5776 u36 36),Z1647,Z1647⟩,⟨Z2555,Z7311,Z2555,Z2555⟩,⟨Z3268,(R (R Z7797 u44 44) u108 108),Z3268,Z3268⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u120 Z3305 120),(R (R Z7829 u44 44) u108 108),(R u65 Z20 65)⟩,⟨(R u22 Z890 22),Z4478,(R u22 Z890 22),(R u22 Z890 22)⟩,⟨(R (R Z1733 u36 36) u38 38),Z6715,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2584,Z7337,Z2584,Z2584⟩⟩,⟨⟨(R Z192 u72 72),Z3570,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1041,(R (R Z4766 u8 8) u72 72),Z1041,Z1041⟩,⟨(R u37 Z1973 37),(R (R Z6866 u44 44) u108 108),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2753,(R (R Z7472 u44 44) u108 108),Z2753,Z2753⟩⟩,⟨⟨Z570,Z3783,Z570,Z570⟩,⟨(R u27 Z1396 27),(R (R Z4882 u8 8) u72 72),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u37 Z2290 37),Z6978,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 Z2940 121),(R (R Z7586 u21 21) u85 85),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z742,(R (R (R Z4010 u8 8) u36 36) u72 72),Z742,Z742⟩,⟨(R Z1551 u86 86),Z5185,(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨Z2435,(R (R Z7097 u21 21) u85 85),Z2435,Z2435⟩,⟨Z3187,Z7680,Z3187,Z3187⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3359,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u27 Z938 27),Z4550,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨Z1798,Z6768,Z1798,Z1798⟩,⟨(R Z2618 u59 59),(R (R Z7363 u44 44) u108 108),(R Z2618 u59 59),(R Z2618 u59 59)⟩⟩,⟨⟨(R Z324 u8 8),Z3619,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1167,(R (R Z4790 u8 8) u72 72),Z1167,Z1167⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R Z6919 u21 21) u85 85),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R Z2830 u56 56),(R (R Z7496 u21 21) u85 85),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨Z645,Z3824,Z645,Z645⟩,⟨(R u91 Z1428 91),Z5066,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2332,Z7007,Z2332,Z2332⟩,⟨(R u121 Z2975 121),(R (R (R (R Z7605 u21 21) u44 44) u85 85) u108 108),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z765,Z4056,Z765,Z765⟩,⟨(R u91 Z1586 91),(R Z5379 u36 36),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2465,Z7122,Z2465,Z2465⟩,⟨Z3206,(R (R Z7717 u44 44) u108 108),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3432,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z995,Z4652,Z995,Z995⟩,⟨Z1857,Z6802,Z1857,Z1857⟩,⟨Z2656,(R (R Z7411 u21 21) u85 85),Z2656,Z2656⟩⟩,⟨⟨(R u74 Z489 74),Z3689,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u22 Z1203 22),(R (R Z4826 u8 8) u72 72),(R u22 Z1203 22),(R u22 Z1203 22)⟩,⟨(R u121 Z2109 121),Z6938,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u120 Z2889 120),(R (R Z7532 u44 44) u108 108),(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨Z680,Z3866,Z680,Z680⟩,⟨Z1501,Z5125,Z1501,Z1501⟩,⟨Z2374,Z7027,Z2374,Z2374⟩,⟨(R Z3100 u123 123),(R (R Z7621 u21 21) u85 85),(R Z3100 u123 123),(R Z3100 u123 123)⟩⟩,⟨⟨Z789,Z4142,Z789,Z789⟩,⟨Z1630,Z5677,Z1630,Z1630⟩,⟨(R u121 Z2523 121),Z7293,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3245,Z7762,Z3245,Z3245⟩⟩⟩,⟨⟨⟨Z139,Z3510,Z139,Z139⟩,⟨Z1019,Z4730,Z1019,Z1019⟩,⟨(R u101 Z1896 101),Z6829,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u120 Z2690 120),Z7438,(R u120 Z2690 120),(R u120 Z2690 120)⟩⟩,⟨⟨Z512,Z3742,Z512,Z512⟩,⟨Z1351,(R (R Z4857 u8 8) u72 72),Z1351,Z1351⟩,⟨Z2188,Z6957,Z2188,Z2188⟩,⟨(R u120 Z2905 120),Z7562,(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨(R u74 Z709 74),(R (R Z3978 u8 8) u72 72),(R u74 Z709 74),(R u74 Z709 74)⟩,⟨(R u22 Z1517 22),(R Z5152 u36 36),(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨Z2407,Z7070,Z2407,Z2407⟩,⟨(R u121 Z3149 121),(R (R Z7653 u44 44) u108 108),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z816,Z4224,Z816,Z816⟩,⟨Z1652,Z5797,Z1652,Z1652⟩,⟨Z2561,Z7317,Z2561,Z2561⟩,⟨Z3276,(R (R Z7802 u44 44) u108 108),Z3276,Z3276⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3309,Z7836,(R u65 Z24 65)⟩,⟨(R u22 Z901 22),Z4506,(R u22 Z901 22),(R u22 Z901 22)⟩,⟨Z1752,(R (R Z6724 u44 44) u108 108),Z1752,Z1752⟩,⟨Z2588,Z7343,Z2588,Z2588⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3577,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u22 Z1109 22),(R (R (R Z4774 u8 8) u36 36) u72 72),(R u22 Z1109 22),(R u22 Z1109 22)⟩,⟨(R u101 Z1987 101),Z6886,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨(R u120 Z2780 120),Z7476,(R u120 Z2780 120),(R u120 Z2780 120)⟩⟩,⟨⟨(R u74 Z592 74),Z3789,(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R u27 Z1400 27),(R (R Z4887 u8 8) u72 72),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u101 Z2304 101),Z6986,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 Z2947 57),(R (R Z7591 u21 21) u85 85),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z751,(R (R Z4020 u8 8) u72 72),Z751,Z751⟩,⟨(R u27 Z1558 27),Z5199,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2443,(R (R Z7102 u21 21) u85 85),Z2443,Z2443⟩,⟨Z3194,Z7692,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3376,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u91 Z964 91),(R Z4560 u36 36),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1811,Z6773,Z1811,Z1811⟩,⟨Z2627,(R (R Z7379 u44 44) u108 108),Z2627,Z2627⟩⟩,⟨⟨(R Z349 u72 72),Z3635,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1180,(R (R Z4796 u8 8) u72 72),Z1180,Z1180⟩,⟨(R u120 Z2045 120),Z6924,(R u120 Z2045 120),(R u120 Z2045 120)⟩,⟨(R u120 Z2836 120),(R (R Z7500 u21 21) u85 85),(R u120 Z2836 120),(R u120 Z2836 120)⟩⟩,⟨⟨Z656,Z3837,Z656,Z656⟩,⟨(R (R Z1469 u21 21) u25 25),Z5076,(R (R Z1469 u21 21) u25 25),(R (R Z1469 u21 21) u25 25)⟩,⟨Z2342,Z7015,Z2342,Z2342⟩,⟨(R u121 Z2979 121),(R (R Z7609 u21 21) u85 85),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z771,Z4080,Z771,Z771⟩,⟨(R u91 Z1596 91),Z5411,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2476,Z7135,Z2476,Z2476⟩,⟨Z3210,Z7721,Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3439,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1003,Z4664,Z1003,Z1003⟩,⟨(R Z1866 u108 108),(R (R Z6808 u21 21) u85 85),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u120 Z2674 120),(R (R (R (R Z7416 u21 21) u44 44) u85 85) u108 108),(R u120 Z2674 120),(R u120 Z2674 120)⟩⟩,⟨⟨(R u74 Z496 74),Z3694,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨Z1232,(R (R Z4838 u8 8) u72 72),Z1232,Z1232⟩,⟨Z2134,Z6942,Z2134,Z2134⟩,⟨(R u120 Z2893 120),Z7543,(R u120 Z2893 120),(R u120 Z2893 120)⟩⟩,⟨⟨Z687,Z3875,Z687,Z687⟩,⟨(R u22 Z1505 22),Z5132,(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R Z2380 u102 102),Z7032,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3105,(R (R Z7626 u21 21) u85 85),Z3105,Z3105⟩⟩,⟨⟨(R Z799 u8 8),Z4160,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1635,Z5700,Z1635,Z1635⟩,⟨Z2537,Z7299,Z2537,Z2537⟩,⟨(R Z3258 u123 123),(R (R Z7776 u44 44) u108 108),(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3527,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨Z1026,(R (R Z4751 u8 8) u72 72),Z1026,Z1026⟩,⟨(R u101 Z1901 101),Z6834,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2697,(R (R Z7446 u44 44) u108 108),Z2697,Z2697⟩⟩,⟨⟨(R u27 Z531 27),Z3750,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1363 27),(R (R (R Z4863 u8 8) u36 36) u72 72),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2211,(R (R Z6963 u21 21) u85 85),Z2211,Z2211⟩,⟨(R u120 Z2909 120),(R (R (R (R Z7571 u21 21) u44 44) u85 85) u108 108),(R u120 Z2909 120),(R u120 Z2909 120)⟩⟩,⟨⟨Z713,(R (R Z3984 u8 8) u72 72),Z713,Z713⟩,⟨Z1529,Z5160,Z1529,Z1529⟩,⟨Z2416,Z7077,Z2416,Z2416⟩,⟨Z3166,Z7661,Z3166,Z3166⟩⟩,⟨⟨(R Z825 u72 72),(R Z4276 u36 36),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1656,Z5841,Z1656,Z1656⟩,⟨Z2567,(R (R Z7323 u21 21) u85 85),Z2567,Z2567⟩,⟨(R Z3285 u56 56),Z7811,(R Z3285 u56 56),(R Z3285 u56 56)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u120 Z3295 120),(R (R Z7822 u44 44) u108 108),(R u1 Z5 1)⟩,⟨(R u65 Z859 65),Z4400,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5852,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2574,(R (R Z7328 u21 21) u85 85),Z2574,Z2574⟩⟩,⟨⟨Z182,Z3540,Z182,Z182⟩,⟨Z1032,(R (R Z4757 u8 8) u72 72),Z1032,Z1032⟩,⟨(R u37 Z1960 37),Z6842,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R Z2722 u21 21),Z7462,(R Z2722 u21 21),(R Z2722 u21 21)⟩⟩,⟨⟨(R u91 Z550 91),Z3762,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1381 91),(R (R Z4870 u8 8) u72 72),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R (R Z2221 u108 108) u123 123),(R (R Z6968 u21 21) u85 85),(R (R Z2221 u108 108) u123 123),(R (R Z2221 u108 108) u123 123)⟩,⟨(R u57 Z2917 57),(R (R Z7578 u21 21) u85 85),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z721,(R (R Z3998 u8 8) u72 72),Z721,Z721⟩,⟨Z1538,Z5172,Z1538,Z1538⟩,⟨Z2427,Z7084,Z2427,Z2427⟩,⟨Z3178,(R (R Z7671 u44 44) u108 108),Z3178,Z3178⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3326,Z7848,(R u65 Z29 65)⟩,⟨Z929,Z4526,Z929,Z929⟩,⟨Z1762,Z6736,Z1762,Z1762⟩,⟨Z2593,Z7349,Z2593,Z2593⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3594,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u22 Z1114 22),(R (R Z4782 u8 8) u72 72),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨(R u101 Z1998 101),Z6896,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2806,(R (R Z7489 u21 21) u85 85),Z2806,Z2806⟩⟩,⟨⟨(R u74 Z605 74),Z3811,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u91 Z1421 91),(R (R Z4895 u8 8) u72 72),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u101 Z2316 101),Z6995,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 Z2952 57),(R (R Z7597 u21 21) u85 85),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z757,(R (R Z4032 u8 8) u72 72),Z757,Z757⟩,⟨(R u27 Z1566 27),Z5287,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2451,(R (R Z7111 u44 44) u108 108),Z2451,Z2451⟩,⟨Z3199,Z7703,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3385,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u91 Z977 91),(R Z4580 u36 36),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1845,Z6795,Z1845,Z1845⟩,⟨(R Z2642 u123 123),Z7387,(R Z2642 u123 123),(R Z2642 u123 123)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3645,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R Z1195 u85 85),(R (R (R Z4816 u8 8) u36 36) u72 72),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u57 Z2070 57),Z6929,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z2845,Z7513,Z2845,Z2845⟩⟩,⟨⟨Z669,Z3858,Z669,Z669⟩,⟨Z1489,Z5085,Z1489,Z1489⟩,⟨(R Z2353 u38 38),(R (R Z7020 u44 44) u108 108),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R (R Z3073 u44 44) u59 59),(R (R (R (R Z7614 u21 21) u44 44) u85 85) u108 108),(R (R Z3073 u44 44) u59 59),(R (R Z3073 u44 44) u59 59)⟩⟩,⟨⟨Z776,Z4104,Z776,Z776⟩,⟨Z1620,Z5591,Z1620,Z1620⟩,⟨Z2485,(R (R Z7155 u44 44) u108 108),Z2485,Z2485⟩,⟨Z3225,(R (R Z7749 u44 44) u108 108),Z3225,Z3225⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3463,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1009,Z4671,Z1009,Z1009⟩,⟨(R u37 Z1879 37),(R (R Z6813 u21 21) u85 85),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u120 Z2680 120),(R (R Z7421 u21 21) u85 85),(R u120 Z2680 120),(R u120 Z2680 120)⟩⟩,⟨⟨(R u74 Z504 74),Z3712,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R Z1329 u25 25),(R (R Z4846 u8 8) u72 72),(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R u74 Z2152 74),Z6950,(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨(R u120 Z2898 120),(R (R Z7548 u44 44) u108 108),(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨Z701,Z3882,Z701,Z701⟩,⟨Z1510,Z5145,Z1510,Z1510⟩,⟨Z2392,Z7057,Z2392,Z2392⟩,⟨(R u121 Z3132 121),(R (R Z7636 u44 44) u108 108),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z804,Z4180,Z804,Z804⟩,⟨Z1643,(R Z5759 u36 36),Z1643,Z1643⟩,⟨Z2552,(R (R Z7307 u21 21) u85 85),Z2552,Z2552⟩,⟨Z3264,Z7789,Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u120 Z3301 120),(R (R Z7826 u44 44) u108 108),(R u1 Z16 1)⟩,⟨Z883,Z4444,Z883,Z883⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5860,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2581,Z7332,Z2581,Z2581⟩⟩,⟨⟨(R Z189 u72 72),Z3563,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1037,(R (R Z4762 u8 8) u72 72),Z1037,Z1037⟩,⟨(R u37 Z1970 37),(R (R Z6863 u44 44) u108 108),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u101 Z2738 101),(R (R Z7469 u44 44) u108 108),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u91 Z558 91),Z3776,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R Z4876 u8 8) u72 72),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨(R u37 Z2281 37),(R (R Z6975 u44 44) u108 108),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z2932 121),(R (R Z7583 u21 21) u85 85),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z728,(R (R Z4006 u8 8) u72 72),Z728,Z728⟩,⟨(R Z1547 u86 86),Z5180,(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨Z2432,Z7094,Z2432,Z2432⟩,⟨Z3183,Z7675,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3351,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z933,Z4544,Z933,Z933⟩,⟨(R Z1787 u36 36),Z6764,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2606,Z7356,Z2606,Z2606⟩⟩,⟨⟨(R Z321 u8 8),Z3614,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1154,(R (R Z4787 u8 8) u72 72),Z1154,Z1154⟩,⟨Z2011,Z6900,Z2011,Z2011⟩,⟨Z2824,(R (R Z7493 u21 21) u85 85),Z2824,Z2824⟩⟩,⟨⟨Z622,Z3820,Z622,Z622⟩,⟨(R u91 Z1425 91),(R (R Z4903 u8 8) u72 72),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2325,Z7000,Z2325,Z2325⟩,⟨(R u57 Z2956 57),(R (R Z7601 u21 21) u85 85),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z761,(R (R Z4044 u8 8) u72 72),Z761,Z761⟩,⟨(R u91 Z1580 91),(R Z5373 u36 36),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2461 u44 44),Z7116,(R Z2461 u44 44),(R Z2461 u44 44)⟩,⟨Z3203,(R (R Z7714 u44 44) u108 108),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3401,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z985,Z4632,Z985,Z985⟩,⟨Z1851,(R (R Z6799 u44 44) u108 108),Z1851,Z1851⟩,⟨Z2647,(R (R Z7404 u44 44) u108 108),Z2647,Z2647⟩⟩,⟨⟨(R u65 Z450 65),Z3663,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1199,(R (R Z4823 u8 8) u72 72),Z1199,Z1199⟩,⟨(R u121 Z2100 121),Z6934,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u120 Z2886 120),Z7520,(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨Z674,Z3862,Z674,Z674⟩,⟨(R (R Z1498 u85 85) u89 89),Z5109,(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,⟨Z2367,Z7024,Z2367,Z2367⟩,⟨(R (R Z3077 u44 44) u59 59),(R (R Z7618 u21 21) u85 85),(R (R Z3077 u44 44) u59 59),(R (R Z3077 u44 44) u59 59)⟩⟩,⟨⟨Z781,Z4126,Z781,Z781⟩,⟨Z1627,Z5656,Z1627,Z1627⟩,⟨(R u57 Z2490 57),Z7162,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨(R Z3234 u59 59),(R (R Z7753 u44 44) u108 108),(R Z3234 u59 59),(R Z3234 u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3475,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1015,Z4722,Z1015,Z1015⟩,⟨(R (R u37 Z1888 37) u38 38),(R (R Z6822 u44 44) u108 108),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u120 Z2686 120),Z7428,(R u120 Z2686 120),(R u120 Z2686 120)⟩⟩,⟨⟨(R u74 Z509 74),Z3719,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R u74 Z1345 74),(R (R Z4852 u8 8) u72 72),(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R u74 Z2163 74),Z6954,(R u74 Z2163 74),(R u74 Z2163 74)⟩,⟨(R u120 Z2902 120),Z7553,(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨Z705,Z3891,Z705,Z705⟩,⟨(R u22 Z1514 22),(R Z5149 u36 36),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨Z2403,Z7066,Z2403,Z2403⟩,⟨(R u121 Z3142 121),Z7647,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z810,Z4188,Z810,Z810⟩,⟨Z1648,(R Z5780 u36 36),Z1648,Z1648⟩,⟨Z2557,(R (R Z7313 u44 44) u108 108),Z2557,Z2557⟩,⟨Z3270,(R (R Z7798 u44 44) u108 108),Z3270,Z3270⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3306,(R (R Z7830 u44 44) u108 108),(R u65 Z21 65)⟩,⟨(R u22 Z894 22),Z4480,(R u22 Z894 22),(R u22 Z894 22)⟩,⟨(R (R Z1734 u36 36) u38 38),Z6717,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2585,Z7339,Z2585,Z2585⟩⟩,⟨⟨(R Z193 u72 72),Z3572,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u22 Z1106 22),(R (R Z4767 u8 8) u72 72),(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨(R u37 Z1974 37),(R (R Z6867 u44 44) u108 108),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u22 Z2760 22),(R (R Z7473 u44 44) u108 108),(R u22 Z2760 22),(R u22 Z2760 22)⟩⟩,⟨⟨Z582,Z3784,Z582,Z582⟩,⟨(R u27 Z1397 27),(R (R Z4883 u8 8) u72 72),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u37 Z2291 37),Z6982,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2942 121),(R (R Z7588 u21 21) u85 85),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z744,(R (R (R Z4012 u8 8) u36 36) u72 72),Z744,Z744⟩,⟨(R Z1552 u86 86),Z5190,(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨Z2437,(R (R Z7099 u21 21) u85 85),Z2437,Z2437⟩,⟨Z3188,Z7683,Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3372,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u27 Z941 27),Z4551,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1799,Z6769,Z1799,Z1799⟩,⟨Z2621,Z7369,Z2621,Z2621⟩⟩,⟨⟨Z346,Z3620,Z346,Z346⟩,⟨Z1168,(R (R Z4792 u8 8) u72 72),Z1168,Z1168⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z6920,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R Z2831 u56 56),(R (R Z7497 u21 21) u85 85),(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨Z647,Z3830,Z647,Z647⟩,⟨(R u91 Z1429 91),Z5067,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2336,(R (R Z7009 u44 44) u108 108),Z2336,Z2336⟩,⟨(R u121 Z2976 121),(R (R Z7606 u21 21) u85 85),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z766,Z4068,Z766,Z766⟩,⟨(R u91 Z1590 91),Z5400,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2469,Z7124,Z2469,Z2469⟩,⟨Z3207,Z7718,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3433,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z999,Z4653,Z999,Z999⟩,⟨Z1860,Z6805,Z1860,Z1860⟩,⟨Z2662,(R (R Z7412 u21 21) u85 85),Z2662,Z2662⟩⟩,⟨⟨(R u74 Z491 74),Z3690,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨Z1206,(R (R Z4827 u8 8) u72 72),Z1206,Z1206⟩,⟨Z2112,(R (R Z6939 u44 44) u108 108),Z2112,Z2112⟩,⟨(R u120 Z2890 120),Z7538,(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨Z681,Z3868,Z681,Z681⟩,⟨(R u22 Z1502 22),(R Z5128 u36 36),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R Z2376 u102 102),Z7028,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨(R (R Z3101 u108 108) u123 123),(R (R Z7623 u21 21) u85 85),(R (R Z3101 u108 108) u123 123),(R (R Z3101 u108 108) u123 123)⟩⟩,⟨⟨Z790,(R Z4150 u36 36),Z790,Z790⟩,⟨Z1631,Z5691,Z1631,Z1631⟩,⟨(R u121 Z2525 121),(R (R Z7294 u21 21) u85 85),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3247,(R (R Z7769 u44 44) u108 108),Z3247,Z3247⟩⟩⟩,⟨⟨⟨Z141,Z3512,Z141,Z141⟩,⟨Z1021,Z4732,Z1021,Z1021⟩,⟨(R u101 Z1897 101),Z6830,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u120 Z2691 120),Z7439,(R u120 Z2691 120),(R u120 Z2691 120)⟩⟩,⟨⟨(R u27 Z518 27),Z3743,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u74 Z1352 74),(R (R Z4858 u8 8) u72 72),(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R (R Z2193 u44 44) u59 59),(R (R Z6959 u21 21) u85 85),(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩,⟨(R u120 Z2906 120),(R (R Z7567 u21 21) u85 85),(R u120 Z2906 120),(R u120 Z2906 120)⟩⟩,⟨⟨(R u74 Z710 74),(R (R Z3979 u8 8) u72 72),(R u74 Z710 74),(R u74 Z710 74)⟩,⟨(R u22 Z1518 22),(R Z5154 u36 36),(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨Z2411,Z7071,Z2411,Z2411⟩,⟨(R u121 Z3150 121),Z7654,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z819,Z4250,Z819,Z819⟩,⟨Z1653,Z5805,Z1653,Z1653⟩,⟨Z2562,(R (R Z7320 u21 21) u85 85),Z2562,Z2562⟩,⟨Z3277,Z7803,Z3277,Z3277⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u120 Z3310 120),Z7838,(R u65 Z25 65)⟩,⟨Z911,Z4510,Z911,Z911⟩,⟨Z1753,Z6725,Z1753,Z1753⟩,⟨Z2589,Z7344,Z2589,Z2589⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3579,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u22 Z1110 22),(R (R Z4775 u8 8) u72 72),(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨(R u101 Z1988 101),Z6887,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨(R u120 Z2781 120),Z7477,(R u120 Z2781 120),(R u120 Z2781 120)⟩⟩,⟨⟨(R u74 Z593 74),Z3792,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u27 Z1401 27),(R (R Z4888 u8 8) u72 72),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u101 Z2307 101),Z6987,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 Z2948 57),(R (R Z7592 u21 21) u85 85),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z752,(R (R Z4022 u8 8) u72 72),Z752,Z752⟩,⟨(R u27 Z1559 27),Z5200,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2444,(R (R Z7103 u21 21) u85 85),Z2444,Z2444⟩,⟨Z3195,Z7693,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3378,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u91 Z967 91),(R Z4564 u36 36),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1813,(R (R Z6780 u21 21) u85 85),Z1813,Z1813⟩,⟨Z2630,(R (R Z7380 u44 44) u108 108),Z2630,Z2630⟩⟩,⟨⟨(R Z350 u72 72),Z3639,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨Z1182,(R (R Z4797 u8 8) u72 72),Z1182,Z1182⟩,⟨(R u120 Z2054 120),(R (R Z6925 u44 44) u108 108),(R u120 Z2054 120),(R u120 Z2054 120)⟩,⟨(R u120 Z2837 120),Z7503,(R u120 Z2837 120),(R u120 Z2837 120)⟩⟩,⟨⟨Z660,Z3839,Z660,Z660⟩,⟨(R Z1470 u25 25),(R Z5078 u36 36),(R Z1470 u25 25),(R Z1470 u25 25)⟩,⟨Z2345,(R (R Z7016 u44 44) u108 108),Z2345,Z2345⟩,⟨(R u121 Z2980 121),(R (R Z7610 u21 21) u85 85),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z772,(R Z4084 u36 36),Z772,Z772⟩,⟨(R u91 Z1597 91),Z5415,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2477,Z7140,Z2477,Z2477⟩,⟨Z3211,Z7728,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3441,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1005,Z4666,Z1005,Z1005⟩,⟨Z1867,(R (R Z6809 u21 21) u85 85),Z1867,Z1867⟩,⟨Z2676,(R (R Z7417 u21 21) u85 85),Z2676,Z2676⟩⟩,⟨⟨(R u74 Z497 74),Z3696,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u120 Z1234 120),(R (R (R Z4839 u8 8) u36 36) u72 72),(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨(R (R Z2140 u10 10) u44 44),Z6943,(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩,⟨(R u120 Z2894 120),Z7544,(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨Z691,Z3876,Z691,Z691⟩,⟨Z1506,Z5133,Z1506,Z1506⟩,⟨(R Z2381 u102 102),Z7033,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨(R u57 Z3106 57),(R (R Z7627 u21 21) u85 85),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z800,Z4162,Z800,Z800⟩,⟨Z1636,Z5735,Z1636,Z1636⟩,⟨Z2541,(R (R Z7300 u44 44) u108 108),Z2541,Z2541⟩,⟨(R Z3259 u123 123),(R (R Z7777 u44 44) u108 108),(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3528,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1027,(R (R Z4752 u8 8) u72 72),Z1027,Z1027⟩,⟨(R u101 Z1902 101),Z6835,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2700,Z7447,Z2700,Z2700⟩⟩,⟨⟨(R u91 Z541 91),Z3754,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u27 Z1371 27),(R (R (R Z4865 u8 8) u36 36) u72 72),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2214,(R (R (R (R Z6964 u21 21) u44 44) u85 85) u108 108),Z2214,Z2214⟩,⟨(R u120 Z2910 120),(R (R Z7572 u21 21) u85 85),(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩,⟨⟨(R u74 Z714 74),(R (R Z3986 u8 8) u72 72),(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1530,Z5162,Z1530,Z1530⟩,⟨Z2418,Z7080,Z2418,Z2418⟩,⟨Z3172,(R (R Z7667 u44 44) u108 108),Z3172,Z3172⟩⟩,⟨⟨Z826,Z4286,Z826,Z826⟩,⟨Z1657,Z5842,Z1657,Z1657⟩,⟨Z2568,(R (R Z7324 u21 21) u85 85),Z2568,Z2568⟩,⟨(R Z3288 u56 56),(R (R Z7818 u44 44) u108 108),(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u120 Z3298 120),(R (R Z7823 u44 44) u108 108),(R u1 Z7 1)⟩,⟨(R u65 Z866 65),Z4404,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5854,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2577,(R (R Z7329 u21 21) u85 85),Z2577,Z2577⟩⟩,⟨⟨Z183,Z3542,Z183,Z183⟩,⟨Z1033,(R (R (R Z4758 u8 8) u36 36) u72 72),Z1033,Z1033⟩,⟨(R u37 Z1961 37),(R (R Z6849 u44 44) u108 108),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u101 Z2729 101),Z7463,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u91 Z554 91),Z3763,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1387 91),(R (R Z4871 u8 8) u72 72),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2222 u123 123),(R (R Z6969 u21 21) u85 85),(R Z2222 u123 123),(R Z2222 u123 123)⟩,⟨(R u57 Z2926 57),(R (R Z7579 u21 21) u85 85),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z724,(R (R Z4000 u8 8) u72 72),Z724,Z724⟩,⟨Z1539,Z5176,Z1539,Z1539⟩,⟨Z2429,(R (R Z7088 u44 44) u108 108),Z2429,Z2429⟩,⟨Z3180,(R (R Z7672 u44 44) u108 108),Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3337,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z930 u86 86),Z4528,(R Z930 u86 86),(R Z930 u86 86)⟩,⟨(R Z1763 u102 102),Z6737,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2594,Z7350,Z2594,Z2594⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3595,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨(R u22 Z1115 22),(R (R Z4783 u8 8) u72 72),(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨(R u101 Z1999 101),Z6897,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2817,(R (R Z7490 u21 21) u85 85),Z2817,Z2817⟩⟩,⟨⟨Z608,Z3813,Z608,Z608⟩,⟨(R u91 Z1422 91),(R (R Z4896 u8 8) u72 72),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u101 Z2317 101),Z6996,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 Z2953 57),(R (R (R (R Z7598 u21 21) u44 44) u85 85) u108 108),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z758,(R (R Z4038 u8 8) u72 72),Z758,Z758⟩,⟨(R u27 Z1570 27),(R Z5353 u36 36),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2455,Z7112,Z2455,Z2455⟩,⟨Z3200,(R (R Z7705 u44 44) u108 108),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3386,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u91 Z979 91),(R Z4584 u36 36),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1847,Z6796,Z1847,Z1847⟩,⟨(R Z2644 u123 123),Z7388,(R Z2644 u123 123),(R Z2644 u123 123)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3649,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R Z1196 u85 85),(R (R Z4819 u8 8) u72 72),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u57 Z2080 57),Z6931,(R u57 Z2080 57),(R u57 Z2080 57)⟩,⟨Z2847,(R (R Z7515 u44 44) u108 108),Z2847,Z2847⟩⟩,⟨⟨Z670,Z3859,Z670,Z670⟩,⟨(R (R Z1494 u85 85) u89 89),Z5086,(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,⟨(R Z2355 u38 38),(R (R Z7021 u44 44) u108 108),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R Z3074 u59 59),(R (R (R (R Z7615 u21 21) u44 44) u85 85) u108 108),(R Z3074 u59 59),(R Z3074 u59 59)⟩⟩,⟨⟨Z777,Z4112,Z777,Z777⟩,⟨Z1621,Z5596,Z1621,Z1621⟩,⟨(R Z2486 u108 108),(R (R Z7156 u44 44) u108 108),(R Z2486 u108 108),(R Z2486 u108 108)⟩,⟨Z3231,(R (R Z7750 u44 44) u108 108),Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3465,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1011,Z4672,Z1011,Z1011⟩,⟨(R u37 Z1880 37),(R (R Z6814 u21 21) u85 85),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2683,(R (R Z7422 u21 21) u85 85),Z2683,Z2683⟩⟩,⟨⟨(R u74 Z506 74),Z3713,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R (R Z1330 u10 10) u25 25),(R (R Z4847 u8 8) u72 72),(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,⟨Z2160,Z6951,Z2160,Z2160⟩,⟨(R u120 Z2899 120),(R (R Z7549 u44 44) u108 108),(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨(R u74 Z702 74),Z3883,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u22 Z1511 22),Z5146,(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨Z2394,Z7058,Z2394,Z2394⟩,⟨(R u121 Z3136 121),Z7643,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z806,Z4182,Z806,Z806⟩,⟨Z1644,(R Z5772 u36 36),Z1644,Z1644⟩,⟨Z2553,Z7309,Z2553,Z2553⟩,⟨Z3265,Z7790,Z3265,Z3265⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3303,(R (R Z7827 u44 44) u108 108),(R u1 Z18 1)⟩,⟨(R u22 Z884 22),Z4462,(R u22 Z884 22),(R u22 Z884 22)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5861,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2582,Z7333,Z2582,Z2582⟩⟩,⟨⟨(R Z190 u72 72),Z3564,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1038,(R (R Z4763 u8 8) u72 72),Z1038,Z1038⟩,⟨(R u37 Z1971 37),(R (R Z6864 u44 44) u108 108),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u101 Z2740 101),(R (R Z7470 u44 44) u108 108),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z560,Z3778,Z560,Z560⟩,⟨Z1394,(R (R Z4878 u8 8) u72 72),Z1394,Z1394⟩,⟨(R u37 Z2284 37),Z6976,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z2933 121),(R (R Z7584 u21 21) u85 85),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z733,(R (R Z4008 u8 8) u72 72),Z733,Z733⟩,⟨(R Z1548 u86 86),Z5181,(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨Z2433,(R (R Z7095 u21 21) u85 85),Z2433,Z2433⟩,⟨Z3184,Z7676,Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3352,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z934 u86 86),Z4546,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R Z1788 u36 36),Z6765,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2613,Z7357,Z2613,Z2613⟩⟩,⟨⟨(R Z322 u8 8),Z3615,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1157,(R (R Z4788 u8 8) u72 72),Z1157,Z1157⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),Z6917,(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨(R Z2827 u56 56),(R (R (R (R Z7494 u21 21) u44 44) u85 85) u108 108),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨Z640,Z3822,Z640,Z640⟩,⟨(R u91 Z1426 91),Z4945,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2329,(R (R Z7002 u44 44) u108 108),Z2329,Z2329⟩,⟨(R u121 Z2973 121),(R (R Z7603 u21 21) u85 85),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z763,(R (R Z4046 u8 8) u72 72),Z763,Z763⟩,⟨(R u91 Z1584 91),(R Z5376 u36 36),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2463,Z7118,Z2463,Z2463⟩,⟨Z3204,(R (R Z7715 u44 44) u108 108),Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3403,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z989,Z4640,Z989,Z989⟩,⟨Z1854,Z6800,Z1854,Z1854⟩,⟨Z2649,Z7405,Z2649,Z2649⟩⟩,⟨⟨(R u74 Z486 74),Z3665,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨Z1201,(R (R Z4824 u8 8) u72 72),Z1201,Z1201⟩,⟨(R u121 Z2102 121),Z6935,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u120 Z2887 120),(R (R Z7524 u44 44) u108 108),(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨Z675,Z3863,Z675,Z675⟩,⟨(R (R Z1499 u85 85) u89 89),Z5113,(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,⟨Z2368,Z7025,Z2368,Z2368⟩,⟨Z3096,(R (R Z7619 u21 21) u85 85),Z3096,Z3096⟩⟩,⟨⟨Z783,Z4128,Z783,Z783⟩,⟨Z1628,(R Z5667 u36 36),Z1628,Z1628⟩,⟨(R u121 Z2516 121),Z7165,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨(R Z3237 u59 59),Z7755,(R Z3237 u59 59),(R Z3237 u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3508,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1016,Z4726,Z1016,Z1016⟩,⟨(R u101 Z1894 101),Z6823,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2687,Z7430,Z2687,Z2687⟩⟩,⟨⟨(R u74 Z510 74),Z3721,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R u74 Z1347 74),(R (R Z4853 u8 8) u72 72),(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R Z2164 u108 108),Z6955,(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u120 Z2903 120),Z7554,(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨Z707,(R (R Z3974 u8 8) u72 72),Z707,Z707⟩,⟨(R u22 Z1515 22),(R Z5150 u36 36),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨Z2404,Z7068,Z2404,Z2404⟩,⟨(R u121 Z3143 121),Z7648,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z813,Z4206,Z813,Z813⟩,⟨Z1649,(R Z5787 u36 36),Z1649,Z1649⟩,⟨Z2558,Z7314,Z2558,Z2558⟩,⟨Z3271,(R (R Z7799 u44 44) u108 108),Z3271,Z3271⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u120 Z3307 120),(R (R Z7831 u44 44) u108 108),(R u65 Z22 65)⟩,⟨(R u22 Z896 22),Z4484,(R u22 Z896 22),(R u22 Z896 22)⟩,⟨(R (R Z1735 u36 36) u38 38),Z6720,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2586,Z7340,Z2586,Z2586⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3574,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u22 Z1107 22),(R (R Z4768 u8 8) u72 72),(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨(R u101 Z1985 101),Z6870,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R u22 Z2771 22),Z7474,(R u22 Z2771 22),(R u22 Z2771 22)⟩⟩,⟨⟨(R (R Z588 u10 10) u44 44),Z3786,(R (R Z588 u10 10) u44 44),(R (R Z588 u10 10) u44 44)⟩,⟨(R u27 Z1398 27),(R (R Z4884 u8 8) u72 72),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u37 Z2294 37),Z6983,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R Z7589 u21 21) u85 85),(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩⟩,⟨⟨Z745,(R (R Z4014 u8 8) u72 72),Z745,Z745⟩,⟨Z1553,Z5191,Z1553,Z1553⟩,⟨Z2438,(R (R (R (R Z7100 u21 21) u44 44) u85 85) u108 108),Z2438,Z2438⟩,⟨Z3192,(R (R Z7690 u44 44) u108 108),Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3373,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u27 Z945 27),Z4552,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1800,Z6770,Z1800,Z1800⟩,⟨Z2623,(R (R Z7377 u44 44) u108 108),Z2623,Z2623⟩⟩,⟨⟨(R Z347 u72 72),Z3632,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R Z1169 u21 21),(R (R Z4793 u8 8) u72 72),(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),Z6921,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R u120 Z2833 120),(R (R Z7498 u21 21) u85 85),(R u120 Z2833 120),(R u120 Z2833 120)⟩⟩,⟨⟨Z648,Z3833,Z648,Z648⟩,⟨(R u91 Z1430 91),Z5071,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2339,Z7010,Z2339,Z2339⟩,⟨(R u121 Z2977 121),(R (R Z7607 u21 21) u85 85),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z768,Z4072,Z768,Z768⟩,⟨(R u91 Z1591 91),Z5401,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2470,Z7126,Z2470,Z2470⟩,⟨Z3208,Z7719,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3434,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1001,Z4656,Z1001,Z1001⟩,⟨Z1863,(R (R Z6806 u21 21) u85 85),Z1863,Z1863⟩,⟨(R (R Z2670 u36 36) u56 56),(R (R Z7414 u21 21) u85 85),(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩⟩,⟨⟨(R u74 Z492 74),Z3691,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u22 Z1212 22),(R (R Z4831 u8 8) u72 72),(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨Z2117,Z6940,Z2117,Z2117⟩,⟨(R u120 Z2891 120),Z7540,(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨Z685,Z3873,Z685,Z685⟩,⟨Z1503,Z5129,Z1503,Z1503⟩,⟨(R Z2377 u102 102),Z7030,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨(R (R Z3102 u108 108) u123 123),(R (R Z7624 u21 21) u85 85),(R (R Z3102 u108 108) u123 123),(R (R Z3102 u108 108) u123 123)⟩⟩,⟨⟨Z793,(R Z4152 u36 36),Z793,Z793⟩,⟨Z1632,Z5693,Z1632,Z1632⟩,⟨(R u121 Z2529 121),Z7296,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3251,Z7771,Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3514,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1022,(R (R Z4737 u8 8) u72 72),Z1022,Z1022⟩,⟨(R u101 Z1898 101),(R (R Z6832 u44 44) u108 108),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u120 Z2692 120),Z7440,(R u120 Z2692 120),(R u120 Z2692 120)⟩⟩,⟨⟨(R u27 Z522 27),Z3746,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u74 Z1353 74),(R (R (R Z4861 u8 8) u36 36) u72 72),(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R (R Z2194 u44 44) u59 59),(R (R Z6960 u21 21) u85 85),(R (R Z2194 u44 44) u59 59),(R (R Z2194 u44 44) u59 59)⟩,⟨(R u120 Z2907 120),(R (R Z7568 u21 21) u85 85),(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨Z711,(R (R Z3980 u8 8) u72 72),Z711,Z711⟩,⟨(R u22 Z1520 22),(R Z5155 u36 36),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨Z2414,(R (R Z7075 u44 44) u108 108),Z2414,Z2414⟩,⟨Z3155,Z7658,Z3155,Z3155⟩⟩,⟨⟨Z822,Z4252,Z822,Z822⟩,⟨Z1654,Z5814,Z1654,Z1654⟩,⟨Z2563,(R (R Z7321 u21 21) u85 85),Z2563,Z2563⟩,⟨Z3280,Z7807,Z3280,Z3280⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3313,Z7839,(R u65 Z26 65)⟩,⟨Z913,Z4512,Z913,Z913⟩,⟨(R Z1759 u102 102),Z6726,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2590,(R (R Z7346 u44 44) u108 108),Z2590,Z2590⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3589,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u22 Z1111 22),(R (R Z4776 u8 8) u72 72),(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨(R u101 Z1995 101),Z6890,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2784,Z7478,Z2784,Z2784⟩⟩,⟨⟨Z596,Z3799,Z596,Z596⟩,⟨(R u27 Z1402 27),(R (R Z4889 u8 8) u72 72),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u101 Z2310 101),Z6988,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 Z2949 57),(R (R Z7593 u21 21) u85 85),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z753,(R (R Z4024 u8 8) u72 72),Z753,Z753⟩,⟨(R u27 Z1560 27),(R Z5248 u36 36),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2445,(R (R Z7104 u21 21) u85 85),Z2445,Z2445⟩,⟨Z3196,Z7695,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3380,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u91 Z970 91),(R Z4568 u36 36),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1814,Z6782,Z1814,Z1814⟩,⟨Z2632,(R (R Z7382 u44 44) u108 108),Z2632,Z2632⟩⟩,⟨⟨Z352,Z3641,Z352,Z352⟩,⟨Z1184,(R (R Z4798 u8 8) u72 72),Z1184,Z1184⟩,⟨(R (R Z2059 u72 72) u102 102),Z6926,(R (R Z2059 u72 72) u102 102),(R (R Z2059 u72 72) u102 102)⟩,⟨(R u120 Z2839 120),(R (R Z7505 u44 44) u108 108),(R u120 Z2839 120),(R u120 Z2839 120)⟩⟩,⟨⟨Z665,Z3840,Z665,Z665⟩,⟨Z1476,Z5079,Z1476,Z1476⟩,⟨Z2348,(R (R Z7017 u44 44) u108 108),Z2348,Z2348⟩,⟨(R u121 Z2981 121),(R (R Z7611 u21 21) u85 85),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z773,Z4092,Z773,Z773⟩,⟨(R u91 Z1598 91),Z5416,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2482 u108 108),(R (R Z7152 u44 44) u108 108),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3214,(R (R Z7734 u44 44) u108 108),Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3443,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1006,Z4668,Z1006,Z1006⟩,⟨(R Z1868 u108 108),(R (R Z6810 u21 21) u85 85),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2677,(R (R Z7418 u21 21) u85 85),Z2677,Z2677⟩⟩,⟨⟨(R u74 Z498 74),Z3707,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u120 Z1236 120),(R (R Z4840 u8 8) u72 72),(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨(R (R Z2143 u10 10) u44 44),(R (R Z6946 u21 21) u85 85),(R (R Z2143 u10 10) u44 44),(R (R Z2143 u10 10) u44 44)⟩,⟨(R u120 Z2895 120),Z7545,(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨(R u74 Z698 74),Z3879,(R u74 Z698 74),(R u74 Z698 74)⟩,⟨Z1507,Z5135,Z1507,Z1507⟩,⟨Z2382,Z7054,Z2382,Z2382⟩,⟨(R u57 Z3112 57),(R (R Z7628 u21 21) u85 85),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R Z801 u8 8),Z4164,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1640,Z5736,Z1640,Z1640⟩,⟨Z2544,Z7301,Z2544,Z2544⟩,⟨(R Z3260 u123 123),(R (R Z7779 u44 44) u108 108),(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩⟩,⟨⟨⟨Z175,Z3530,Z175,Z175⟩,⟨Z1028,(R (R Z4754 u8 8) u72 72),Z1028,Z1028⟩,⟨(R u101 Z1903 101),Z6837,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u37 Z2703 37),Z7448,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u91 Z544 91),Z3756,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R (R Z4866 u8 8) u36 36) u72 72),(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨(R (R Z2217 u108 108) u123 123),(R (R Z6965 u21 21) u85 85),(R (R Z2217 u108 108) u123 123),(R (R Z2217 u108 108) u123 123)⟩,⟨(R u120 Z2911 120),(R (R Z7574 u21 21) u85 85),(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨(R u74 Z715 74),(R (R Z3988 u8 8) u72 72),(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1532,Z5163,Z1532,Z1532⟩,⟨Z2420,Z7081,Z2420,Z2420⟩,⟨Z3173,(R (R Z7668 u44 44) u108 108),Z3173,Z3173⟩⟩,⟨⟨(R Z827 u72 72),Z4288,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1658,Z5846,Z1658,Z1658⟩,⟨Z2570,(R (R (R (R Z7325 u21 21) u44 44) u85 85) u108 108),Z2570,Z2570⟩,⟨(R Z3290 u56 56),(R (R Z7819 u44 44) u108 108),(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32015 ok32015)
