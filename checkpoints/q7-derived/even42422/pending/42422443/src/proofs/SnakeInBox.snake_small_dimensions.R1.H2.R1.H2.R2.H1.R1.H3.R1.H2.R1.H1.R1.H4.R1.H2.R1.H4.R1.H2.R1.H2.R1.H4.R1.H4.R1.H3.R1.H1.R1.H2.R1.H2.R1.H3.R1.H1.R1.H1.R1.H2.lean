import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s17340 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8486367060699206123566) (lf 57349) (lf 57349)) (node (lf 1564839) (lf 13288128572) (lf 1564839) (lf 1564839)) (lf 15906668716) (lf 837755301926486044)) (node (node (lf 7822230220957885309074) (lf 15973376110) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 17114325167) (lf 70926621024345) (lf 1035935128356700206)) (node (node (lf 1302559) (lf 1062942977795899404) (lf 1302559) (lf 1302559)) (lf 53332287348761) (lf 70926889590849) (lf 1144030862913814612)) (node (node (lf 1342104577880981547) (lf 130851816718356) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 15504023779) (lf 3547567) (lf 963853889584152600))) (node (node (node (lf 1597579) (lf 1117010363385905238) (lf 1597579) (lf 1597579)) (node (lf 12416622761) (lf 122060286967896) (lf 12416622761) (lf 12416622761)) (lf 70926084202601) (lf 774706006654812190)) (node (node (lf 48929945329673) (lf 262152) (lf 48929945329673) (lf 48929945329673)) (lf 1035945575395639430) (lf 8389615675) (lf 1116991672963498036)) (node (node (lf 35736342749209) (lf 999920069864292364) (lf 35736342749209) (lf 35736342749209)) (lf 14832853203) (lf 141304157634752) (lf 9329049696)) (node (node (lf 59926403915789) (lf 108861986488346) (lf 59926403915789) (lf 59926403915789)) (lf 1099008066820260004) (lf 3424613) (lf 8486258964412544385052))) (node (node (node (lf 13355901063) (lf 1466382) (lf 13355901063) (lf 13355901063)) (node (lf 1126004372998078618) (lf 130857722298476) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 1859795) (lf 963877533915988008)) (node (node (lf 1270046982769180699) (lf 114700) (lf 1270046982769180699) (lf 1270046982769180699)) (lf 1744981) (lf 141304224719085) (lf 1135014320964337722)) (node (node (lf 29140078370853) (lf 15570108430) (lf 29140078370853) (lf 29140078370853)) (lf 139103053717661) (lf 3244303) (lf 1117019164512288870)) (node (node (lf 1433773) (lf 491552) (lf 1433773) (lf 1433773)) (lf 9076870068535266394278) (lf 3187075) (lf 9150449837458353291292))) (node (node (node (lf 14161191059) (lf 16577511494) (lf 14161191059) (lf 14161191059)) (lf 68723839311917) (lf 16712114389) (lf 878307491996762156)) (node (node (lf 18143888187405) (lf 1071941381091704844) (lf 18143888187405) (lf 18143888187405)) (lf 52232641470535) (lf 9445881521099734106334) (lf 1135012668542779456)) (node (node (lf 8412526040113757855876) (lf 1062930883167911956) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 140202699579551) (lf 3309861) (lf 5829873772398985314328)) (node (node (lf 93091568025198314593337380) (lf 118758262374436) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 15638257893) (lf 954870333587488792) (lf 1116979577060327454)))) (node (node (node (node (lf 286727) (lf 864790090944610356) (lf 286727) (lf 286727)) (node (lf 2023575) (lf 15570108476) (lf 2023575) (lf 2023575)) (lf 69826572574823) (lf 954870333855924252)) (node (node (lf 1237015) (lf 2147581960) (lf 1237015) (lf 1237015)) (lf 17248559295) (lf 113643749955258445145505848) (lf 1144021519413788718)) (node (node (lf 52229017165839) (lf 14496235532) (lf 52229017165839) (lf 52229017165839)) (lf 66526426865689) (lf 70926621089889) (lf 1026938375871692886)) (node (node (lf 6862972516324592599178) (lf 8707863083279293595668) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 64328745951333) (lf 3293511) (lf 1116976278525444120))) (node (node (node (lf 7158066364012550996100) (lf 1135043453861691488) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12953526425) (lf 140751984918616) (lf 12953526425) (lf 12953526425)) (lf 1657395039200706664) (lf 954849991749959710)) (node (node (lf 84628054252196339615170568) (lf 972870983906312200) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 15571026118) (lf 17114816731) (lf 1144021519816441908)) (node (node (lf 53328528777241) (lf 10334978062) (lf 53328528777241) (lf 53328528777241)) (lf 16846151899) (lf 3547567) (lf 138547794247776)) (node (node (lf 130303739125925) (lf 127553684439066) (lf 130303739125925) (lf 130303739125925)) (lf 57731273482311) (lf 3309935) (lf 6862963500321660567580))) (node (node (node (lf 1188972292462395396) (lf 12013748250) (lf 1188972292462395396) (lf 1188972292462395396)) (lf 35738222026797) (lf 2007157) (lf 1035935127954047016)) (node (node (lf 8043618172539877081226) (lf 9932275724) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 119311307530389) (lf 1153060609606975724) (lf 954870336271843392)) (node (node (lf 88255274414894044026257412) (lf 999917870841004046) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 1135028616763703452) (lf 3195157) (lf 136348770959472)) (node (node (lf 1417385) (lf 14496235552) (lf 1417385) (lf 1417385)) (lf 1908841) (lf 3441021) (lf 1134992876326617116))) (node (node (node (lf 46731190542357) (lf 16577658968) (lf 46731190542357) (lf 46731190542357)) (lf 8523358271) (lf 16980549813) (lf 1026927928967725100)) (node (node (lf 51129505521677) (lf 108856349032460) (lf 51129505521677) (lf 51129505521677)) (lf 122610110882003) (lf 2105473) (lf 963886881576763476)) (node (node (lf 15503515811) (lf 8707601874500905631764) (lf 15503515811) (lf 15503515811)) (lf 1144036915530088606) (lf 3162411) (lf 711652310450946072)) (node (node (lf 1098979476296319140) (lf 129753378816036) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 16712016101) (lf 107212585041944) (lf 6862999537914772619308)))) (node (node (node (node (lf 1204357) (lf 9150539929242110165056) (lf 1204357) (lf 1204357)) (node (lf 3825639465) (lf 118760544075846) (lf 3825639465) (lf 3825639465)) (lf 1648386740367253606) (lf 1035935127148740636)) (node (node (lf 10671562903) (lf 122052099014664) (lf 10671562903) (lf 10671562903)) (lf 1728707) (lf 136905641107641) (lf 954870335466537012)) (node (node (lf 122056462254230) (lf 15838576652) (lf 122056462254230) (lf 122056462254230)) (lf 16711885015) (lf 141304359002361) (lf 1117010364661170262)) (node (node (lf 1417261) (lf 972862187813208090) (lf 1417261) (lf 1417261)) (lf 130307497681061) (lf 3490133) (lf 6641539521041959993372))) (node (node (node (lf 1409392645) (lf 12012601356) (lf 1409392645) (lf 1409392645)) (node (lf 1531963) (lf 130856648556636) (lf 1531963) (lf 1531963)) (lf 111830139851395718072385586) (lf 1116979578335592478)) (node (node (lf 101165338640532) (lf 14496235528) (lf 101165338640532) (lf 101165338640532)) (lf 893021) (lf 68727329366077) (lf 102263910301754)) (node (node (lf 10625756950164884652056) (lf 11006148622) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 9224371956933029675162) (lf 3227913) (lf 1035953271707844708)) (node (node (lf 61026049810447) (lf 8191246166121964421146) (lf 61026049810447) (lf 61026049810447)) (lf 61029808365639) (lf 3359091) (lf 9297933718055750565916))) (node (node (node (lf 1400971) (lf 12013830180) (lf 1400971) (lf 1400971)) (lf 33539064504349) (lf 8389566565) (lf 1116999921246863400)) (node (node (lf 33537319477275) (lf 1071938082556772364) (lf 33537319477275) (lf 33537319477275)) (lf 134705007206549) (lf 2089087) (lf 107215269396544)) (node (node (lf 125905424130181) (lf 8117261028144852451348) (lf 125905424130181) (lf 125905424130181)) (lf 53332690001951) (lf 3490073) (lf 139647305891952)) (node (node (lf 434227) (lf 15838576672) (lf 434227) (lf 434227)) (lf 66528037642343) (lf 3473791) (lf 1134992876326748188))) (node (node (node (lf 83418980732527781374738436) (lf 14899634270) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 12953575611) (lf 991351) (lf 1116999921515298860)) (node (node (lf 51131384569877) (lf 129749620097036) (lf 51131384569877) (lf 51131384569877)) (lf 9076798002144061571222) (lf 70927023808625) (lf 1035944471856726100)) (node (node (lf 57727112241161) (lf 9932603412) (lf 57727112241161) (lf 57727112241161)) (lf 53332690018337) (lf 3391797) (lf 810731502253277208)) (node (node (lf 1515699) (lf 108863060230186) (lf 1515699) (lf 1515699)) (lf 1117020816129425576) (lf 107212585173016) (lf 864785692898099244)))) (node (node (node (node (lf 1204359) (lf 1135012667535917120) (lf 1204359) (lf 1204359)) (node (lf 4362543129) (lf 129755660517446) (lf 4362543129) (lf 4362543129)) (lf 16040902830) (lf 1116999920441557020)) (node (node (lf 14429708439) (lf 81367887151112) (lf 14429708439) (lf 14429708439)) (lf 179227241013254) (lf 9445854497302812229816) (lf 1026927929504596020)) (node (node (lf 999903581552459926) (lf 999907975236206604) (lf 999903581552459926) (lf 999903581552459926)) (lf 136903762026649) (lf 141304291885304) (lf 1144031966183538774)) (node (node (lf 33538124898317) (lf 93468823470106) (lf 33538124898317) (lf 33538124898317)) (lf 134706081079461) (lf 3318163) (lf 711654509474201628))) (node (node (node (lf 11007066245) (lf 1466380) (lf 11007066245) (lf 11007066245)) (node (lf 94905178124558541550665754) (lf 130856782774366) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 2007219) (lf 878300894658461736)) (node (node (lf 1269787) (lf 15838576648) (lf 1269787) (lf 1269787)) (lf 14430150867) (lf 114852675792889672658288700) (lf 107214866874426)) (node (node (lf 11476967587) (lf 13288128526) (lf 11476967587) (lf 11476967587)) (lf 68725987057693) (lf 3244301) (lf 1135032459752079460)) (node (node (lf 16040583343) (lf 11006148640) (lf 16040583343) (lf 16040583343)) (lf 131407277777095) (lf 3424633) (lf 7084387479601361141788))) (node (node (node (lf 148437157003279) (lf 1466428) (lf 148437157003279) (lf 148437157003279)) (lf 35738221977645) (lf 7852564533) (lf 878297596391964716)) (node (node (lf 51129237069845) (lf 972862187813158924) (lf 51129237069845) (lf 51129237069845)) (lf 1098999269653364884) (lf 141304358985951) (lf 105562445316160)) (node (node (lf 8412526040113757855906) (lf 9445426601454356086804) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 1576329145255452702) (lf 3293467) (lf 1144050654123114616)) (node (node (lf 1466531) (lf 93469494558756) (lf 1466531) (lf 1466531)) (lf 62129454227497) (lf 878294296514854936) (lf 7822284265248361283614))) (node (node (node (lf 117110136316053) (lf 16577790056) (lf 117110136316053) (lf 117110136316053)) (lf 12819325103) (lf 2040055) (lf 878304193596047406)) (node (node (lf 120956816408724) (lf 972867685371379724) (lf 120956816408724) (lf 120956816408724)) (lf 53332287348821) (lf 70927023743041) (lf 1117009265149542484)) (node (node (lf 12416524453) (lf 120956211920916) (lf 12416524453) (lf 12416524453)) (lf 70925010280481) (lf 3359031) (lf 9150449835259330035736)) (node (node (lf 2023609) (lf 127554758180906) (lf 2023609) (lf 2023609)) (lf 68727060930605) (lf 1135014318682636312) (lf 1116987273641721900))))) (node (node (node (node (node (lf 155653) (lf 9150620984139798331438) (lf 155653) (lf 155653)) (node (lf 1564823) (lf 14496235580) (lf 1564823) (lf 1564823)) (lf 16913375404) (lf 878304192388087836)) (node (node (lf 7822230218758660702340) (lf 16577839214) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 17114325151) (lf 113643749955258445950943288) (lf 107214061568046)) (node (node (lf 18144022454287) (lf 491532) (lf 18144022454287) (lf 18144022454287)) (lf 66526426882073) (lf 70926889525345) (lf 1144030866671910996)) (node (node (lf 1342104577746755618) (lf 140747421515796) (lf 1342104577746755618) (lf 1342104577746755618)) (lf 15369789603) (lf 3162439) (lf 9150548914451132366872))) (node (node (node (lf 1335443) (lf 136347495825504) (lf 1335443) (lf 1335443)) (node (lf 12416622745) (lf 127557845188696) (lf 12416622745) (lf 12416622745)) (lf 70926084186217) (lf 810734803673841694)) (node (node (lf 31338296188937) (lf 118753161641992) (lf 31338296188937) (lf 31338296188937)) (lf 1777863) (lf 17114833147) (lf 1116999922052169780)) (node (node (lf 53328528793625) (lf 1071978764487606284) (lf 53328528793625) (lf 53328528793625)) (lf 16846135515) (lf 3318163) (lf 13087146080)) (node (node (lf 59927477723149) (lf 118757591285786) (lf 59927477723149) (lf 59927477723149)) (lf 1099008067021611172) (lf 3359079) (lf 756690506821730332))) (node (node (node (lf 13356032135) (lf 2023438) (lf 13356032135) (lf 13356032135)) (node (lf 1126002723126591642) (lf 140753327095916) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 1859763) (lf 92368305651752)) (node (node (lf 8043492070650799079562) (lf 693635708220506124) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 51133264076821) (lf 141304224719069) (lf 1144016569262653498)) (node (node (lf 55528357437477) (lf 15838576654) (lf 55528357437477) (lf 55528357437477)) (lf 138553297944788) (lf 3260687) (lf 1135033559263707238)) (node (node (lf 12953444521) (lf 120952453562400) (lf 12953444521) (lf 12953444521)) (lf 9076843046387410583718) (lf 3219847) (lf 9298023790048298139676))) (node (node (node (lf 14161240211) (lf 14496235571) (lf 14161240211) (lf 14161240211)) (lf 33538661785629) (lf 16712114357) (lf 954870334929666092)) (node (node (lf 33537319477269) (lf 1153006175592333324) (lf 33537319477269) (lf 33537319477269)) (lf 52232641372183) (lf 9445881521099734106302) (lf 1135014321366990912)) (node (node (lf 3154452519) (lf 90169885884436) (lf 3154452519) (lf 3154452519)) (lf 139652943790294) (lf 3375401) (lf 7084252369413516525592)) (node (node (lf 93091568025198314593337364) (lf 120957285662756) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 16712016103) (lf 963853892469833752) (lf 774711501327269928)))) (node (node (node (node (lf 286739) (lf 954862083492184116) (lf 286739) (lf 286739)) (node (lf 9076653869361316282518) (lf 15838576700) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 62129856897071) (lf 963856091493089308)) (node (node (lf 2080579607) (lf 98312) (lf 2080579607) (lf 2080579607)) (lf 17248559289) (lf 141303956283625) (lf 878304193998700596)) (node (node (lf 52228882915343) (lf 14764703756) (lf 52228882915343) (lf 52228882915343)) (lf 66526963769369) (lf 70926621089857) (lf 1035945575126450262)) (node (node (lf 783720904639398026) (lf 8707908119275567382548) (lf 783720904639398026) (lf 783720904639398026)) (lf 59930430971941) (lf 3342663) (lf 1026904285441196056))) (node (node (node (lf 872488965) (lf 1144050653250650224) (lf 872488965) (lf 872488965)) (node (lf 16711688377) (lf 122060555403356) (lf 16711688377) (lf 16711688377)) (lf 958563) (lf 963877533244899358)) (node (node (lf 84628054252200188107210760) (lf 491528) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 1794243) (lf 17114816699) (lf 864793392365174842)) (node (node (lf 53330676293661) (lf 972862187813158926) (lf 53330676293661) (lf 53330676293661)) (lf 14967070875) (lf 3383707) (lf 138551552344160)) (node (node (lf 15906218149) (lf 129752707727386) (lf 15906218149) (lf 15906218149)) (lf 61029942616135) (lf 3441009) (lf 7084324429206577840156))) (node (node (node (lf 1188972293469052934) (lf 16577151002) (lf 1188972293469052934) (lf 1188972293469052934)) (lf 35738222026781) (lf 8389599349) (lf 92368305782824)) (node (node (lf 1286173) (lf 972858889278226444) (lf 1286173) (lf 1286173)) (lf 121510330785941) (lf 1153060609606975708) (lf 963875882702389312)) (node (node (lf 99517413531813) (lf 693635708623208468) (lf 99517413531813) (lf 99517413531813)) (lf 138553297895580) (lf 3227925) (lf 136352529055856)) (node (node (lf 1581229) (lf 14764703776) (lf 1581229) (lf 1581229)) (lf 62129454243941) (lf 3539325) (lf 1035913683719208988))) (node (node (node (lf 46732801155093) (lf 14764703795) (lf 46732801155093) (lf 46732801155093)) (lf 8523341883) (lf 16443547861) (lf 1035935128222482476)) (node (node (lf 51131384602653) (lf 118753161641996) (lf 51131384602653) (lf 51131384602653)) (lf 122609976631495) (lf 70927023841393) (lf 116557561462868)) (node (node (lf 15503581351) (lf 93468420816916) (lf 15503581351) (lf 15503581351)) (lf 53332690051161) (lf 3195179) (lf 756688306724732952)) (node (node (lf 1098979476296319124) (lf 130852890460196) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 136904835899561) (lf 1026927927625547800) (lf 7084360466799689891884)))) (node (node (node (node (lf 1335429) (lf 1026926274868412480) (lf 1335429) (lf 1335429)) (node (lf 3825639449) (lf 120959567364166) (lf 3825639449) (lf 3825639449)) (lf 1648386740367253550) (lf 85771236016156)) (node (node (lf 14429659287) (lf 127550328242184) (lf 14429659287) (lf 14429659287)) (lf 1859779) (lf 141303956185305) (lf 963877534721294388)) (node (node (lf 999903581552459926) (lf 15972810764) (lf 999903581552459926) (lf 999903581552459926)) (lf 14564384921) (lf 141304359002305) (lf 1117010368419266646)) (node (node (lf 33538124898341) (lf 990876586591125530) (lf 33538124898341) (lf 33538124898341)) (lf 134706081112293) (lf 3359063) (lf 7084261378811794538524))) (node (node (node (lf 2483134469) (lf 135799618306060) (lf 2483134469) (lf 2483134469)) (node (lf 33539064422427) (lf 140752253354076) (lf 33539064422427) (lf 33539064422427)) (lf 2056437) (lf 1144021518340046878)) (node (node (lf 118757524684948) (lf 14764703752) (lf 118757524684948) (lf 118757524684948)) (lf 761869) (lf 68726792364093) (lf 107214866743354)) (node (node (lf 10625756967207516225564) (lf 1153011673150554126) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 1810525) (lf 3260681) (lf 125353654616164)) (node (node (lf 61026049777679) (lf 8191327230915257237530) (lf 61026049777679) (lf 61026049777679)) (lf 61029808136231) (lf 3391859) (lf 6862999529118679597084))) (node (node (node (lf 1206988891270258692) (lf 16577232932) (lf 1206988891270258692) (lf 1206988891270258692)) (lf 68723570860085) (lf 8389566549) (lf 1134999474403246120)) (node (node (lf 51129505521691) (lf 84664543035404) (lf 51129505521691) (lf 51129505521691)) (lf 1098999269854716114) (lf 70927023726687) (lf 1026926277485690944)) (node (node (lf 125906229502117) (lf 8559982885914686996500) (lf 125906229502117) (lf 125906229502117)) (lf 69825498701855) (lf 3162395) (lf 139651063988336)) (node (node (lf 483379) (lf 15972810784) (lf 483379) (lf 483379)) (lf 62129454243881) (lf 702645114081869848) (lf 9298275991627431346204))) (node (node (node (lf 99516071190675) (lf 16577708126) (lf 99516071190675) (lf 99516071190675)) (lf 12953575599) (lf 1040503) (lf 1135014320024813612)) (node (node (lf 51131384569869) (lf 90163980304396) (lf 51131384569869) (lf 51131384569869)) (lf 9076770979996205891734) (lf 70927023808609) (lf 1035944475614822484)) (node (node (lf 57727112224777) (lf 1062930883168141332) (lf 57727112224777) (lf 57727112224777)) (lf 70925010329633) (lf 3473717) (lf 837753100017549336)) (node (node (lf 1564857) (lf 118758665027626) (lf 1564857) (lf 1564857)) (lf 1941613) (lf 1116976279800709144) (lf 954857685445673004)))) (node (node (node (node (lf 1597575) (lf 963886874932985940) (lf 1597575) (lf 1597575)) (node (lf 3825541145) (lf 130855172161606) (lf 3825541145) (lf 3825541145)) (lf 17047609518) (lf 1134992877333479452)) (node (node (lf 1253401) (lf 9932275720) (lf 1253401) (lf 1253401)) (lf 15503909063) (lf 9187586568371679461560) (lf 1035935128759353396)) (node (node (lf 18144022470681) (lf 999917870841004044) (lf 18144022470681) (lf 18144022470681)) (lf 16711884953) (lf 1157564759124410560) (lf 125353654517856)) (node (node (lf 59927477723179) (lf 7969759136447480545306) (lf 59927477723179) (lf 59927477723179)) (lf 1099008067021611234) (lf 3342687) (lf 711654510547943452))) (node (node (node (lf 1006706695) (lf 2023436) (lf 1006706695) (lf 1006706695)) (node (lf 105015911211163) (lf 129757942218856) (lf 105015911211163) (lf 105015911211163)) (lf 2056419) (lf 878304193193394216)) (node (node (lf 32437673631771) (lf 15972810760) (lf 32437673631771) (lf 32437673631771)) (lf 14698586323) (lf 141304224768237) (lf 1116994971498381370)) (node (node (lf 15235113123) (lf 14496235534) (lf 15235113123) (lf 15235113123)) (lf 68725718556701) (lf 3293453) (lf 1135032463510175844)) (node (node (lf 1071961176664260774) (lf 11408850976) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 131407143526599) (lf 3449251) (lf 9297996768450533867548))) (node (node (node (lf 1215997190170861574) (lf 2023484) (lf 1215997190170861574) (lf 1215997190170861574)) (lf 35738221977629) (lf 7852433461) (lf 878300894926897196)) (node (node (lf 33537051025421) (lf 990876586591076364) (lf 33537051025421) (lf 33537051025421)) (lf 1098999269854716052) (lf 141304358887647) (lf 107215269527616)) (node (node (lf 8412490009117514285188) (lf 81367887249428) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1576329145188270110) (lf 3178785) (lf 1144050657881211000)) (node (node (lf 1466515) (lf 11006345252) (lf 1466515) (lf 1466515)) (lf 66527500738601) (lf 878300893584719896) (lf 864777996316704798))) (node (node (node (lf 117110136348821) (lf 15839158380) (lf 117110136348821) (lf 117110136348821)) (lf 12819325087) (lf 2089207) (lf 878307492130979886)) (node (node (lf 14765236378) (lf 999889283538255884) (lf 14765236378) (lf 14765236378)) (lf 66526426882133) (lf 70927023611969) (lf 1117009268907638868)) (node (node (lf 15637749925) (lf 122055723565076) (lf 15637749925) (lf 15637749925)) (lf 12987084341976450695256) (lf 3408183) (lf 7896161310237346398232)) (node (node (lf 1564851) (lf 129753781469226) (lf 1564851) (lf 1564851)) (lf 68726792429613) (lf 711654512359882780) (lf 1135001672419639340))))) (node (node (node (node (node (lf 286725) (lf 9371981913024715604014) (lf 286725) (lf 286725)) (node (lf 2023615) (lf 14764703804) (lf 2023615) (lf 2023615)) (lf 138554371768492) (lf 878307490923020316)) (node (node (lf 7822230220957683957892) (lf 17181335680) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1581121) (lf 113643749955258445950812216) (lf 1116999921649516590)) (node (node (lf 52229017165851) (lf 120952453562380) (lf 52229017165851) (lf 52229017165851)) (lf 66526963769429) (lf 70926889525313) (lf 117657073090646)) (node (node (lf 1342104577880973346) (lf 8560280123490093989908) (lf 1342104577880973346) (lf 1342104577880973346)) (lf 15504007331) (lf 3211591) (lf 1026904284635856920))) (node (node (node (lf 1597587) (lf 138546787516512) (lf 1597587) (lf 1597587)) (node (lf 16711622837) (lf 129756868477016) (lf 16711622837) (lf 16711622837)) (lf 1657395039200723052) (lf 837756401438113822)) (node (node (lf 48930482233353) (lf 11006148616) (lf 48930482233353) (lf 48930482233353)) (lf 1908935) (lf 16980599003) (lf 1135006071473012788)) (node (node (lf 53330676293663) (lf 1044916484389896206) (lf 53330676293663) (lf 53330676293663)) (lf 14832853147) (lf 3416479) (lf 136348770959456)) (node (node (lf 11611234469) (lf 120956614574106) (lf 11611234469) (lf 11611234469)) (lf 1892455) (lf 3424615) (lf 9150341751067296202780))) (node (node (node (lf 108862792450183) (lf 12013699092) (lf 108862792450183) (lf 108862792450183)) (node (lf 9224227823600260169882) (lf 140753461313646) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 1728691) (lf 107213658783784)) (node (node (lf 8043618172539944263818) (lf 81366008102924) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 12544308438262711230546) (lf 141304224653533) (lf 1144021520219095098)) (node (node (lf 55528894308389) (lf 15972810766) (lf 55528894308389) (lf 55528894308389)) (lf 121510666338460) (lf 3293455) (lf 1135033563021803622)) (node (node (lf 1433769) (lf 122052099407904) (lf 1433769) (lf 1433769)) (lf 9076870068535266164902) (lf 3375485) (lf 85769423945756))) (node (node (node (lf 1220629) (lf 14496981080) (lf 1220629) (lf 1220629)) (lf 68723570810925) (lf 16980549861) (lf 94567328907308)) (node (node (lf 51129505521685) (lf 4026793996) (lf 51129505521685) (lf 51129505521685)) (lf 103367511432038939215151126) (lf 9445881521099733975230) (lf 1144019867797536832)) (node (node (lf 6912548903) (lf 8117306064141126238228) (lf 6912548903) (lf 6912548903)) (lf 122610177982622) (lf 3457321) (lf 7822122132363240767512)) (node (node (lf 93091568007182266614972436) (lf 122056797306916) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 136904835915945) (lf 963877532842246168) (lf 864783493874843688)))) (node (node (node (node (lf 1106053) (lf 1116991671688233012) (lf 1106053) (lf 1106053)) (node (lf 1515577) (lf 15972810812) (lf 1515577) (lf 1515577)) (lf 69826572574767) (lf 85771235885084)) (node (node (lf 5838675991) (lf 108856348868616) (lf 5838675991) (lf 5838675991)) (lf 140750441922744) (lf 141303956283609) (lf 864790093830291508)) (node (node (lf 122608365592731) (lf 14898937868) (lf 122608365592731) (lf 122608365592731)) (lf 12691900407449987481624) (lf 70926620958785) (lf 117657073221718)) (node (node (lf 837764100167843978) (lf 84666422132762) (lf 837764100167843978) (lf 837764100167843978)) (lf 13134604257418583777378) (lf 3375445) (lf 1116976278525575192))) (node (node (node (lf 1409359877) (lf 1466376) (lf 1409359877) (lf 1409359877)) (node (lf 16711622825) (lf 127558113624156) (lf 16711622825) (lf 16711622825)) (lf 1007699) (lf 86870747512862)) (node (node (lf 119307280507029) (lf 118753161871368) (lf 119307280507029) (lf 119307280507029)) (lf 1794187) (lf 1144052860663316666) (lf 878307492936286266)) (node (node (lf 53330676293657) (lf 262158) (lf 53330676293657) (lf 53330676293657)) (lf 14698569883) (lf 3178761) (lf 139647305891936)) (node (node (lf 129753983303844) (lf 130852219371546) (lf 129753983303844) (lf 129753983303844)) (lf 61029942616103) (lf 3457393) (lf 7822194192156302082076))) (node (node (node (lf 1188972293469052932) (lf 1466400) (lf 1188972293469052932) (lf 1188972293469052932)) (lf 68723839311931) (lf 8121131093) (lf 107213658914856)) (node (node (lf 18143888236565) (lf 990873288056143884) (lf 18143888236565) (lf 18143888236565)) (lf 134705007239381) (lf 1153060609606910172) (lf 963877535526600768)) (node (node (lf 125905692598437) (lf 693635710502256660) (lf 125905692598437) (lf 125905692598437)) (lf 1826911) (lf 3375385) (lf 138547794247792)) (node (node (lf 1581225) (lf 14898937888) (lf 1581225) (lf 1581225)) (lf 66527500755045) (lf 3359103) (lf 9150620974244193681436))) (node (node (node (lf 46732801187861) (lf 14765416540) (lf 46732801187861) (lf 46732801187861)) (lf 4228243487) (lf 16443547829) (lf 94567329038380)) (node (node (lf 33537050976269) (lf 120952453333004) (lf 33537050976269) (lf 33537050976269)) (lf 122609976533143) (lf 70927023841377) (lf 116561319559252)) (node (node (lf 8486285992611741450374) (lf 8117333085738890510356) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 70925010329693) (lf 3309867) (lf 774702705234247704)) (node (node (lf 1098977826827436180) (lf 140748495257636) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 15638241449) (lf 1035935126880305176) (lf 810742497369554988)))) (node (node (node (node (lf 1597573) (lf 105560633245760) (lf 1597573) (lf 1597573)) (node (lf 8120639541) (lf 122059079008326) (lf 8120639541) (lf 8120639541)) (lf 140203773452463) (lf 107212853608476)) (node (node (lf 10671546515) (lf 140746078388232) (lf 10671546515) (lf 10671546515)) (lf 1630279) (lf 9445854497302812360920) (lf 98965375418420)) (node (node (lf 122058542669978) (lf 17180917772) (lf 122058542669978) (lf 122058542669978)) (lf 16711885013) (lf 141304358969537) (lf 1135024763170685014)) (node (node (lf 24741897609229) (lf 999883785980084250) (lf 24741897609229) (lf 24741897609229)) (lf 130307766132901) (lf 3277145) (lf 7822131141761518780444))) (node (node (node (lf 2483200005) (lf 98416625664012) (lf 2483200005) (lf 2483200005)) (node (lf 34638576050203) (lf 127558247841886) (lf 34638576050203) (lf 34638576050203)) (lf 2007267) (lf 878296496611885096)) (node (node (lf 118759605084310) (lf 14898937864) (lf 118759605084310) (lf 118759605084310)) (lf 892941) (lf 114852675792889672658419804) (lf 1035935129162006586)) (node (node (lf 10625756967207516209176) (lf 11408850958) (lf 10625756967207516209176) (lf 10625756967207516209176)) (lf 68725987057749) (lf 3178765) (lf 125357412712548)) (node (node (lf 12819226795) (lf 8191345245313766752282) (lf 12819226795) (lf 12819226795)) (lf 108203214782563847118798886) (lf 3252619) (lf 7084360458003596869660))) (node (node (node (lf 148436083138566) (lf 12013879338) (lf 148436083138566) (lf 148436083138566)) (lf 33539064438813) (lf 8389566517) (lf 1135014319756378152)) (node (node (lf 15944730714125) (lf 84666422083596) (lf 15944730714125) (lf 15944730714125)) (lf 990910679573217428) (lf 115457138711704186634747966) (lf 1026927930309902400)) (node (node (lf 125906229436549) (lf 8707556838504631844884) (lf 125906229436549) (lf 125906229436549)) (lf 69825364418591) (lf 3195163) (lf 1135043454868357240)) (node (node (lf 1482931) (lf 17180917792) (lf 1482931) (lf 1482931)) (lf 66527500754985) (lf 878287699444989976) (lf 7084360459103108497438))) (node (node (node (lf 99516339658901) (lf 15570108467) (lf 99516339658901) (lf 99516339658901)) (lf 12953575583) (lf 974951) (lf 1144021519279570988)) (node (node (lf 121506572230805) (lf 11006148620) (lf 121506572230805) (lf 121506572230805)) (lf 9076798001593970114710) (lf 70927023808577) (lf 116557561593940)) (node (node (lf 10920940896786378440740) (lf 108861583835156) (lf 10920940896786378440740) (lf 10920940896786378440740)) (lf 53332555800609) (lf 3506485) (lf 7822284261949826400280)) (node (node (lf 1515687) (lf 120957688315946) (lf 1515687) (lf 1515687)) (lf 68727060930661) (lf 1116999920173121560) (lf 9298113870836938735660)))) (node (node (node (node (lf 1204363) (lf 9150548947436481200212) (lf 1204363) (lf 1204363)) (node (lf 8120639529) (lf 140750776959046) (lf 8120639529) (lf 8120639529)) (lf 62129856946281) (lf 1135014318951071772)) (node (node (lf 18143619751945) (lf 10334978056) (lf 18143619751945) (lf 18143619751945)) (lf 14430036103) (lf 9445854497302006923448) (lf 98965375549492)) (node (node (lf 35736342749213) (lf 1044953867785797644) (lf 35736342749213) (lf 35736342749213)) (lf 1117012018962530456) (lf 141304291885248) (lf 125357412614240)) (node (node (lf 59926403964941) (lf 10335256602) (lf 59926403964941) (lf 59926403964941)) (lf 1062977070778040484) (lf 3473761) (lf 9150296715071022415900))) (node (node (node (lf 4764803079) (lf 135804450734092) (lf 4764803079) (lf 4764803079)) (node (lf 855786745484361882) (lf 130857453863016) (lf 855786745484361882) (lf 855786745484361882)) (lf 2056403) (lf 864783496760524840)) (node (node (lf 10404224882845128286226) (lf 17180917768) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 14698602707) (lf 141304224768221) (lf 1116999922454822970)) (node (node (lf 8338730055520019054755) (lf 14764703758) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 139103053766869) (lf 3162383) (lf 1144039662764933220)) (node (node (lf 11745468585) (lf 972870983906312224) (lf 11745468585) (lf 11745468585)) (lf 131407143297191) (lf 3473785) (lf 864776896805077020))) (node (node (node (lf 1812111379) (lf 13288128563) (lf 1812111379) (lf 1812111379)) (lf 68723839311925) (lf 16980582645) (lf 837764098019508268)) (node (node (lf 51129237069837) (lf 999883785980035084) (lf 51129237069837) (lf 51129237069837)) (lf 1761367) (lf 140204578824415) (lf 1116998270033264704)) (node (node (lf 8412526037914533249156) (lf 9932374036) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 140202699612375) (lf 3211553) (lf 1144052853146370172)) (node (node (lf 1482805) (lf 990882084149493796) (lf 1482805) (lf 1482805)) (lf 66528037642281) (lf 837753102903230488) (lf 9298023791147809767454))) (node (node (node (lf 6641530511650192507012) (lf 16577822828) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 17114325179) (lf 2023655) (lf 954858787842981934)) (node (node (lf 120956816408724) (lf 11408850956) (lf 120956816408724) (lf 120956816408724)) (lf 48934106603545) (lf 70926889590897) (lf 1135023663659057236)) (node (node (lf 32438747504683) (lf 127553281785876) (lf 32438747504683) (lf 32438747504683)) (lf 1859683) (lf 3359035) (lf 954846690329395224)) (node (node (lf 1466535) (lf 130853293113386) (lf 1466535) (lf 1466535)) (lf 139104127590573) (lf 810733704162213916) (lf 1144008871808598060))))) (node (node (node (node (node (lf 155655) (lf 7084387492795500675124) (lf 155655) (lf 155655)) (node (lf 2023591) (lf 14898937916) (lf 2023591) (lf 2023591)) (lf 1957999) (lf 954848892238331932)) (node (node (lf 7822230220957885309060) (lf 17181892736) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 70922862567457) (lf 113643491687329514818043960) (lf 1135014320159031342)) (node (node (lf 34636831121423) (lf 13288128524) (lf 34636831121423) (lf 34636831121423)) (lf 53332287332377) (lf 70926889394241) (lf 117660831187030)) (node (node (lf 102816082665643) (lf 8560289130689348747284) (lf 102816082665643) (lf 102816082665643)) (lf 1876069) (lf 3227975) (lf 83570400690200))) (node (node (node (lf 1597603) (lf 139646433362016) (lf 1597603) (lf 1597603)) (node (lf 12953526441) (lf 130856380121176) (lf 12953526441) (lf 12953526441)) (lf 1657395039200723048) (lf 864777999202385950)) (node (node (lf 84628054252200188107210772) (lf 11408850952) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 1908953) (lf 16980598971) (lf 1135014320561684532)) (node (node (lf 35736342732825) (lf 1153002877057400846) (lf 35736342732825) (lf 35736342732825)) (lf 14967070931) (lf 3514795) (lf 136352529055840)) (node (node (lf 15906218155) (lf 122056126218266) (lf 15906218155) (lf 15906218155)) (lf 61029942616163) (lf 3285391) (lf 6641602571436743295004))) (node (node (node (lf 1188963496369373188) (lf 16577101844) (lf 1188963496369373188) (lf 1188963496369373188)) (lf 35738222026805) (lf 9224480056518695862450) (lf 1026927928699289640)) (node (node (lf 8043618171440365453450) (lf 81367887151116) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 102762974726248130400632852) (lf 139104664527069) (lf 954868683447631936)) (node (node (lf 55528894341157) (lf 17180917774) (lf 55528894341157) (lf 55528894341157)) (lf 138553297944732) (lf 3326223) (lf 1144040762276560998)) (node (node (lf 1581231) (lf 13288128544) (lf 1581231) (lf 1581231)) (lf 9076870067985174806694) (lf 3416479) (lf 1116978477548699676))) (node (node (node (lf 29139004497941) (lf 14496489560) (lf 29139004497941) (lf 29139004497941)) (lf 4362592315) (lf 16980549845) (lf 107213927219244)) (node (node (lf 33537319477261) (lf 262156) (lf 33537319477261) (lf 33537319477261)) (lf 103367511405016791359471638) (lf 9445881518900173848766) (lf 1144021520621748288)) (node (node (lf 15503532199) (lf 8560027921910960783380) (lf 15503532199) (lf 15503532199)) (lf 139652943790238) (lf 3522857) (lf 702645111196188696)) (node (node (lf 101716973625493) (lf 127554355527716) (lf 101716973625493) (lf 101716973625493)) (lf 15638257833) (lf 83572212629528) (lf 783720899605282860)))) (node (node (node (node (lf 1138821) (lf 954868680561950784) (lf 1138821) (lf 1138821)) (node (lf 4362543157) (lf 17180917820) (lf 4362543157) (lf 4362543157)) (lf 69826438291503) (lf 107212853477404)) (node (node (lf 10268893331) (lf 118753161478152) (lf 10268893331) (lf 10268893331)) (lf 1630403) (lf 136905641238745) (lf 878307492533633076)) (node (node (lf 104464276209814) (lf 15570108428) (lf 104464276209814) (lf 104464276209814)) (lf 119311441764505) (lf 70926084087873) (lf 117660831318102)) (node (node (lf 837765199679471754) (lf 10335027226) (lf 837765199679471754) (lf 837765199679471754)) (lf 130307766132963) (lf 3391829) (lf 1143997876692451352))) (node (node (node (lf 2483101701) (lf 2023432) (lf 2483101701) (lf 2483101701)) (node (lf 16711622809) (lf 129757136912476) (lf 16711622809) (lf 16711622809)) (lf 1007667) (lf 107212987695134)) (node (node (lf 119309428007061) (lf 13288128520) (lf 119309428007061) (lf 119309428007061)) (lf 14631321738) (lf 70926889492573) (lf 954865384912748602)) (node (node (lf 10625612834976808796184) (lf 118753161641998) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 16846119067) (lf 3211529) (lf 139651063988320)) (node (node (lf 1433647) (lf 140747824168986) (lf 1433647) (lf 1433647)) (lf 57731273252903) (lf 3482023) (lf 774704904257503260))) (node (node (node (lf 1269899) (lf 2023456) (lf 1269899) (lf 1269899)) (lf 33539064504365) (lf 8121131061) (lf 1116985075893731368)) (node (node (lf 18143888236557) (lf 1062930883167813644) (lf 18143888236557) (lf 18143888236557)) (lf 121510599237781) (lf 1153060609204256988) (lf 105562445185088)) (node (node (lf 125906229469349) (lf 84672327663636) (lf 125906229469349) (lf 125906229469349)) (lf 69825498701911) (lf 3408153) (lf 138551552344176)) (node (node (lf 105564794618024) (lf 15570108448) (lf 105564794618024) (lf 105564794618024)) (lf 57731273498665) (lf 3383707) (lf 1116978477548830748))) (node (node (node (lf 83417800140907063963435012) (lf 16577691740) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 8523341871) (lf 16443416757) (lf 107213927350316)) (node (node (lf 51129237020685) (lf 127550328406028) (lf 51129237020685) (lf 51129237020685)) (lf 9076798002144061571270) (lf 70927023841345) (lf 1026937276360065108)) (node (node (lf 1384489) (lf 8560054943508725055508) (lf 1384489) (lf 1384489)) (lf 53332690051105) (lf 3375413) (lf 783709904489005080)) (node (node (lf 93696104730989123072213014) (lf 11408998442) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 16712016041) (lf 83572212760600) (lf 7084387488397454164012)))) (node (node (node (node (lf 1138823) (lf 1116998268757999680) (lf 1138823) (lf 1138823)) (node (lf 4362543145) (lf 127556637229126) (lf 4362543145) (lf 4362543145)) (lf 17047609574) (lf 1116978478823964700)) (node (node (lf 10671546503) (lf 114696) (lf 10671546503) (lf 10671546503)) (lf 179226167271430) (lf 9445854497302812360888) (lf 107214464090164)) (node (node (lf 122058542669974) (lf 972886377069330444) (lf 122058542669974) (lf 122058542669974)) (lf 14564368537) (lf 141304224751809) (lf 1135024766928781398)) (node (node (lf 59926403964965) (lf 738675005310926874) (lf 59926403964965) (lf 59926403964965)) (lf 134705812644005) (lf 3277151) (lf 7895918118056491204636))) (node (node (node (lf 11074183301) (lf 16576380940) (lf 11074183301) (lf 11074183301)) (node (lf 67623924883483) (lf 129757271130206) (lf 67623924883483) (lf 67623924883483)) (lf 2007251) (lf 878297596123529256)) (node (node (lf 118759605084308) (lf 15570108424) (lf 118759605084308) (lf 118759605084308)) (lf 5839167571) (lf 114852675792889672658419772) (lf 102263910432826)) (node (node (lf 2885984291) (lf 491534) (lf 2885984291) (lf 2885984291)) (lf 53332555767837) (lf 3195149) (lf 1117018065000661092)) (node (node (lf 16040452267) (lf 8781650062872800903194) (lf 16040452267) (lf 16040452267)) (lf 131407277777123) (lf 3408249) (lf 9297969746852769595420))) (node (node (node (lf 148437156880390) (lf 16577282090) (lf 148437156880390) (lf 148437156880390)) (lf 68723570860077) (lf 7852564565) (lf 1144021519011135528)) (node (node (lf 33537051025429) (lf 10334978060) (lf 33537051025429) (lf 33537051025429)) (lf 1098997070630109332) (lf 141304358985967) (lf 1035935129564659776)) (node (node (lf 6641602578041397330052) (lf 8781343814799604269076) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1576312652513853470) (lf 3277083) (lf 1135043458626453624)) (node (node (lf 1532083) (lf 999917870841004064) (lf 1532083) (lf 1532083)) (lf 66528037642341) (lf 711652313336627224) (lf 7084387480700872769566))) (node (node (node (lf 99516071190661) (lf 15570722920) (lf 99516071190661) (lf 99516071190661)) (lf 17114341567) (lf 974935) (lf 878300895061114926)) (node (node (lf 10537353364) (lf 891802890870751244) (lf 10537353364) (lf 10537353364)) (lf 1777753) (lf 70927023743073) (lf 116561319690324)) (node (node (lf 11342766245) (lf 118757188632596) (lf 11342766245) (lf 11342766245)) (lf 70925010313249) (lf 3522869) (lf 864774697781821464)) (node (node (lf 1515671) (lf 122057199960106) (lf 1515671) (lf 1515671)) (lf 62129722662957) (lf 1134990678310223896) (lf 1026915279752134700)))) (node (node (node (node (lf 1335435) (lf 1117009263874277460) (lf 1335435) (lf 1335435)) (node (lf 12953526453) (lf 120960775323736) (lf 12953526453) (lf 12953526453)) (lf 70926084202605) (lf 1144021518205829148)) (node (node (lf 48930482233365) (lf 972862187813158920) (lf 48930482233365) (lf 48930482233365)) (lf 15503777927) (lf 2056315) (lf 107214464221236)) (node (node (lf 53328528793629) (lf 1153040260453302284) (lf 53328528793629) (lf 53328528793629)) (lf 14967087323) (lf 141304291852480) (lf 126456924258400)) (node (node (lf 33538124849165) (lf 990876586591354906) (lf 33538124849165) (lf 33538124849165)) (lf 1099005867797004452) (lf 3514795) (lf 9297870667660967264284))) (node (node (node (lf 4764852231) (lf 122057803939852) (lf 4764852231) (lf 4764852231)) (node (lf 1126004372998078634) (lf 140753058660456) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 2056371) (lf 878307491728326696)) (node (node (lf 1270031589472165906) (lf 999920069864292360) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 8043744303020015894674) (lf 139105067180253) (lf 1135009370007896122)) (node (node (lf 1351717) (lf 14898937870) (lf 1351717) (lf 1351717)) (lf 139103053766813) (lf 3211535) (lf 126456924340326)) (node (node (lf 12953444525) (lf 999892582073188384) (lf 12953444525) (lf 12953444525)) (lf 9076870068535266394310) (lf 3539321) (lf 864776897878818844))) (node (node (node (lf 10403094675) (lf 13289021510) (lf 10403094675) (lf 10403094675)) (lf 35738221912093) (lf 16712114405) (lf 878304193461829676)) (node (node (lf 51131384569883) (lf 1062934181702746124) (lf 51131384569883) (lf 51131384569883)) (lf 52232775721031) (lf 140203773386943) (lf 1116999922857476160)) (node (node (lf 8412526040113556504708) (lf 990873288056242196) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 140202699612319) (lf 3277089) (lf 1144052856904466556)) (node (node (lf 33538661720085) (lf 108862657576996) (lf 33538661720085) (lf 33538661720085)) (lf 136904835916005) (lf 864774700667502616) (lf 86868935573534))) (node (node (node (lf 7822122132367603810436) (lf 15972810803) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12819226783) (lf 2023639) (lf 1026927929101942830)) (node (node (lf 14765236372) (lf 972870983906312204) (lf 14765236372) (lf 14765236372)) (lf 66526963769431) (lf 70926889590881) (lf 1135023667417153620)) (node (node (lf 1342097980676988962) (lf 129752305074196) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 6913040483) (lf 3350935) (lf 9150539907251877609496)) (node (node (lf 1466519) (lf 140748897910826) (lf 1466519) (lf 1466519)) (lf 16913375460) (lf 878300893853155356) (lf 864786792409727022))))))
set_option maxRecDepth 524288 in
private def p17340 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x4441a786bb0c62094408f89c4811f11ec04743c58eaa1c942818748846f029c08c86a1009e007400786f9078a013c07c861700da08dc17243c581f6021208cc0a7009e0f1430b84ed01fa13b4053811903aa0ab41a1846903d6087c1b644ed814e0f1430b811900ea17cc27682ad00a2013c1a182430d760db439282ad00a2013c10f828d04ee09d43ac83670c620d4c09189c5132a08cc4df44ed814e0f1427686168a4b11a426544ed809e03ea1e2c0a702321be4156804f01961c941a28337078a264c46d80e7133d0f161e280cf01b6270a1e2c8ed01a224121bec0e1019a236a172c04f05c90db6541874885cf29fc54042e594fe2542122c04f11da257c06a8992847b0ab41a24237866e1c9211ac7550a0a1d220b8c2710479046605387490e4a11bc0ea850309ee2a0c3aa8759043e128c0f582cf0995029e15380a701521a5423c8119092e08ac361868c8233117435285030d3902a623c8463044a125a053c01f03ba003c1538479014e125c22f815d08c2117431e80a902321bf428186f482330a9c31e86cb08f2029c24b844908be1174230801f03ba003c0ae80a902321ce4281873282330ab41a182f70636051410881dd003a003c04181190bee140c2f7411983a211dc046806b03ca25942b7836d0a560f12054c00f03ba0074375871b028a0c6c04185e700d6258a053c63d03ba1b2c23b82dd08f20a9c156804f003a003c17b81f103e607dc1158491045e0c5404180a9014e1b1c36785df08b601ac04681190d5608dc372817109461394087836482e31b1c22d86cf055a014402783430dc20cd44c2895112da08d40b8423788ee0b7415684d1069e09ac1b18171130d0466028804f048a129c25586e109da1b92053c2dd0042007415682bf001e077404181f703e607c423b864f011a029c37582b708b601ac11b843b02321ac42538a790e5213bc396411988b608440e88477009e099c123817103c624944a9856f0a56164c172834d02160464316423784220744028804f048a111c358837d04ce091c0b881e312de254c2b78237015714ac2d88430814f02340fb81f503e607c4108847705ba0144027812d0a1e13ec05582e7048a1bd4096808d08ee116c03580a70aa21534272852b069a0f162c982e485cf023423b843b0a4a0f0c15b806b052a029c1738a750a9902ae27d8021003a0ab415f8211015610ec292845b00d60f1453c86528a4b1c342518700878b141c096821103a2116c03580a70aa21534251852b0e861afc2bc81650a4902ae27d82ad04220144027824501560d9427289668157013c08740a98d960b740108315045e08ac31e821108f20a9c00b82f70da60a8438a864f03ea07cc0f8821103a211dc028804f011a02a437583c50cfa1c3427d80ab0e021534251852b048a15e4357852584ce07ba054c08d03a211dc028804f056e116c03580a90a9a153c29585250b2615c42c782e503c60b1c123836d07461ac238ac4770d8e1b3c2ef82b708b601ac04680a90a9a153c29585250b26163c172836d058d1b4e18a822f092208ac31e821103ba074436582a7003e003c17b871502ba1d7436385df0da6116c035808d028a02a40f285c70a9d1d7600e800f03ba020c327808d0eb9259e380845b00d615423aec75d0dd61c8438d806b07b205144b3475d84220744096850f01561bd4399854f08b601ac0a285250ae2079238ac01f001e0e041cf839b02ae0ff4543874d14f61b62378c3810785171e2e385708cfb07dc0f9804f0242043c31443c582ca058c378867d078a105437a84f90e0105c610881d102e605c452d81e48e0b14ac2bc81ee8d970a9c23c8705092e08ac18886ca8b47173c2d1470d8dfa141c36347058622117438a87050a061c32365c6cb0e0a143c38646c38a1e1a72329c50709f61544253875c8aa3074427d812d0d86029c123855103c6149c2ba464f8bce143c2f7463d854e193c325864308f2143c281863d0ca608ac545c45d092d16762ce85ad8b5e16b2047c2770946023c2724a8981d2252a047c2ad009e008400f8017001e0d94047810e950f2a1c28785030dc12a1e36785050e512a1625184ca95071b7428787249503252c07488c294ff29f446280d3119929f606e80cf12bd29ee283872094f3075c23d84ab088d07a60ea81e894ef0ad445c4a758b9e164a539c4a309c51e0e02881390315133e15c82d6899b0c940614435899e10cc266424383ae129c12143a383ae08f21cec4790f0502de1ce8435074502ce05b81f701651e0e116846109351276235839a85b711e4116849c85ab0b5421b82da8eff08b424d408f8122023c1b282ad00511df63be877f0f060be43c44a7180f20b5a3c0c22f09391df63bd878105f61df23bdc2ff060a1dea537c45f09290bc604c836105060bc421e84e48ad317042b44a6d836e1062535c10314d300fc02a456d805e05cc02445238a4615b2533c027003e0aba2b0c5990ac12996526817e8ad7170c2b54a638076015a526ca4d0ad5298619582ae94bf00f40244a5d88ba12622d9c5c70b65160e2e0858294b707bc2b78a598b9e15e252bc03f00ad29560d5840094a714d4528c5c10a79154e2e08552949f1554526c5c30a7d0b9615b82e4949709f42558240949308a405a4a4788f61054408c16b078d0f060b383c08ef31de44088307102d) (q (ReplayFast.packedGroup 6 0xa236cca5100a9155e2ab854300a91b4e02e80be8d9f299402d46cb8a5a160c14b463d836205fa2ebc3ab053116ee02f80c287730ee420c45b5807601522d3c10b0ade001c02a41e38056078a2d0c051055d135606a8a7c890b11bc538447586161dea1dac475076911c62388484891311c4244448388e2120a243c471090d078623984d483a307440f041e583a207922cfc1d70bad1606028863c8acf16042b3457f8b7616822a3c57f0a8d16462cf85908b2b169c2ca45878b6a161a363c04f01b1149e23e85268d8711ec53942e7845a0b9a35fc47d0de10bc623d82f08d6f11e43c046b188f229ba357c4790efd031602780c4818f013c06340c9809e03220c6c05103190626028818885430a3c15044e188f61382271c47b09c508fe0eb823e831701440c540c3809e030a15fc291057d126e23c849a892f11e424b449588f21252273c47b09cd126623c849883d707540f543c388fa0f0a355c47d10210f1e23e83c6877f11f41df43c188fa0f0209ec1d902790bbe23f82ee85eb11fc17a408f89d2023a00fc4e9003d1a960d487828b2f169c2cb45c3834a1e0a2d7c4d3105516a619185c28b3316642d4421b806e056a0c7c051031d078e2d780470436078a350c02d0142011a2d9c465099115ee02881b7031510c601e85ae83df00f4327416183de10c42d9857a82b3058400981588b870c8422345598a4615622aac5c30aa91a7601180828d2b0b2c223468d8d1a239446a80d312091a3634680cf01d2267a346c9c301ba263229bc5c30a6d19f614882ae8cdb075c5254665863e0d12329c4a909c909060eb827b0481193e05280468c97192c07380d101d6236a325c64b01e6037c469464b91da036c4c945a583ae0902179c47f05e515262dd85a4809b0294000404b8b861522000c04d0002012a321c0911491152e2da854a8c7b0a4c1574627892614622fbc31f068d177e26d841a8baf129c11f45cf855e173614984468b8304e40ab455f8b4e157a2c9c31f0b2516e618f8366899b013c02f84cc86d311fc23d83688b6311fc23d83628b5f00ac02445578b4e155a2c9c4db06cd163e0ed81d90051139623d84e48ae3015429ec047046b14f42e0852c815b15c405682348a630ab41a3452b8b6a14c2294c47914b90c4e13a851c847308e436785290bcd08e611c852b0bbd08e6096831283a7074c11c457d809e15e60fb81f3021d15de2e785cc8ae302b436e456f821602fa2b2c03f053201542a8c5870b6a15022a7c055000e02fa2a6c5cf0af914ae09285d68a530484096862c8a4f059c1e1452592ba2324067894e89e7033c4ab44ed871e111a1e2c11102290df623c822d15150b9e23c83eb092d0a0623c8a8a811f007c047822788f208b422e83ef092d084614084188233084439081190e91084654182110a121b3a047c01f05ce023c00f837d0422142411386ce85cf007c39087490a1a0df436c8227844e13b2108c50b0a1a1c82047c749039a2a0a00fc08f05ce023c10884f30a12007c11484ed0ea1084600f808f04220f1411484ed84ee0a32108c211011d078e0ba81ef14b2158a0b8c0f111b504ae2948576822b07440f140bb88f6128c27040a78b5e159200fc08f022a007c33281cb0421007e047850909e6192c3a8808f014e04ac0478509022a02ec027801f001e128c3368171086a13b426580fd0d6e0ff4234861302ba1ccc34e8251028a149208ac08f022a0b9a1b6c5bb0b71029e05384fd0a121ca208ac2f7011e02ec0c881150a1213fc279836c8a4b013c4ee899701ba23ca276c01d001e128c265846708d2020a1b6c7510e9a10d42518401046f1194265411582e21ac4321804f01f6183412a872109e213f41ee872d0e52045425185250d2902ee047801d001e02ec1b68083046e087c146827706fb0df41e2c72d09e21c821bec50909e61d421b6c0bb055a0d1402780f68627048c31342cd88d204a20f6c1d503d902ee04782cf059a02ea173c211025704ac047417180a2013c0eb817085cb128c26442458aca16bc2de412983aa087c0f540bb855a014402780f7068e090c05d82450a121a742f781290c25091602780f70d2a179c30686b100ce094412288c7019e253205dc04f00a2090c07b81d503d607cc0fb821f021e04ac2f3860d0d621b3c3168127049602ec4c641298252019c122c04f118a252c06d895a846f04ac108c6cf0a161c82095c5090233143436c4115843a11c40e8844f0282121c0f081118b8e16da056c0ad0e52140436740ad89fe143437040a78e9a13fc390408f809e046404780ad014e044416780f68223013c00e800f010603da053c08f015a0ab402780a701ee02be1678342814f029c056872502321a84028804f01ee090c05786bb0222091c36e828d04ee1d2427b87588223029c02780ad0c7a0464350808f01ee01941a086f908b60ccc10881d105ee078c2ba85270b220b1c15b83130e2102b60478119015a007400782cf010902b60538617009e02b43928129023e04ac2f986310dba024413a810e81b304441018114815b029c30b895d009e263c06a88e6811f029c027808f01f2185c0568725046e091407780d911a508de027837706f902b602782e705c9023e02780fb014e046411b83c50d420ab4028804f003a003c30b807d061e02b4392871106da023c1b187590486) (ReplayFast.packedGroup 6 0x61e0c382790b3d24960e881110f951a360db85c28c97192c346407988de01e44924949843a120a497c4550229074622781d09203087c467c46903d1204e28b822b0a5115f62be809101692046048810e901f117424a480d84f2106a405c1091365202623784ce900f0acc50f47ff88c61ffa13ac27505191b1e363823883d708940f547ff844a126a3fcc22508c607a23fbc4e5082d04a6237807b02511fc606d80e713211fbe3f7892f020a25223f7c10b0206275a2cdc28f05221faa1abc59b06ad1fb61598a2e8fcf274406789aa8fcb134c20947e3888e0a4c4cf46d3905616d22ccc0cd0da5104e2098056831308ec0c44589807e175a2a2c9fb1222066450544138a8a1664209441187560a642c4859908211d6601787588f4f162c2a380568f130e041df459b8b36151c02a4785856624423bcc18b13f51dd63bf837309a604243b8c5430b2e0d6236ec03d14be1b742eb476f8206252c099476d87320e44223476b82121b62375c1a90dd51ca601f8a510b061ca402b475194a600fc4b7858a8d97039c029469d8b06294401f8a4b00aa0b7452e4299807a0a622d2c13903110c3e1ca840480c70cac1758063057d098e18f898c80830c7c2d0402380822042009c0230026131c45c802d144a27444a1803b12a61d444d5852d064a29442c185b50efe040451b836505460b7414b8a1883cb02441b24023898e282c009826308d2131c233846508ba1dac01181cb039a05640f28065061e077c4f4430f85ee202c406830901661dc2011c2f700ca02cc3bc80231012203c035877683cb0de44e8415f863e0d8a089c0db0aa5004e263891108ba119423384c708d2098c0898013141627441bc897f050e03d451289ab0546286445c802b007a057c04d831d05ba0a9c51d86cb08621d640b787a713d1057e065815f143222e4015803d008d057e299855f025e040c4a1402386160c143ba4013898e282c22e846508ce131c234826302260c3c3b5844903ca004c0e581c90382202440b880f10261f943ff821306121db2009c45d08ca119c263846904c6044c187876b08920794219876f0026233c0cf896902b205ec0e6898b102e204c1eb8814802703d40af89e9033e064c48080130046071c2d28188804720240a388128027008c009808282bf00dc34e815e8edf1fc43f687f90fe61fdc0e381cd04260c243f387e30edb058c1ed8145090f05d4122c245090d1dae14389d083cb1e143c4877103ca1ddc285878683cb08540e581c7039a1db43b7876b0282058c1ed81e4861f0c3c07a897e861f026c50580cb13a226ac14381350ab622e418789428227098c23484c708ce130c0898345063e0c9450589d1146e26ac3f7828706e604143de879904ea08a22b9c14113d107960ba857303c9044e040834512c225cc143831f064a26244aa837301a204143de879904ea044c0fb828c8fdf039c488422984520a323f5c09305e51eae10181f301691e9e01b808300460572131c4c70986290a12fc10b0b69096e076819f00a5095612f826304aa201a128c25b04961e9c12387aa8497096c12582510fd51fa60d584028db300ec36c804884b71ea43f4825b0fdd14f601d853d00ad169e1f1841687170e2c48745538aa629442d3438f871e16a24b3c53700a51c1601d803f111915de1dd82a088e7130c217c46b069509be2bb847304de270c21787048f97113c4b345c587aa1f2a2a6c54d0b8929ce23e847b082d208601d8048903f0ad4464481d87c60c5424d456f949e15ba3bec77d08ea206e40d830105fa207a40dc81d060e208223ac30908ea0c0c40d4a7187c21afa537c2b514490ede1db85a894cb0ad451d4a5d82020d9252dc03f053109ee063827b01852966269835894a70b7c525c03f052d277601e8296861f29444a642b985720c3c17949c5894a0aba4e1c26f03c1169613885a488e30c1423849bf894613924cfc31f055d265e253818c92cb069409c832506461e0c0c681b50b4915ce05385728b7725942dd427b84f6167a4cac02d0ea11b6636c852c932711e41f8498d898a0d0a4c3ca5114d125b6236896c930b0ca4157496f8a8e1dfa4b6c15303d1234e05288d292cf085424144e38362295a05fc103007e017405f44ab895609f4271496584f6031a367c1b10d9d257e084836f118d255e01e802d0bae1b743a84953805a00ec3a8852d14a21e024a6c1030b69252e415805891a700ec4694925844607aa482c2e302c123ce07a805f018d23b60f7803d05be1b2a472c31f0685155e13e84ab047d02fe2ab80be91b706c43928a4d00b1235614782ae91a704241b888c78efe2316098882b8abe150a408c04304151e0608180548eff042402a42e985d20afa3bdc139034a056a3aec04f14c11d660b98a5e8eab029401d80468ea30274023474d88c6089424c45af890216ba3a4c07d00fe1d0e23781e883db11b40f6473980ba03542b7473382760e7a396c4c508051ca614c81af074a1062392c1950c7b04dc31e421b843607aa390c299010f154452b4081810e0044040471b86460c942d2471587fe19f626384bf0b5219f4223471182160152386c4c507fd1c0629a80528dfb294c02944ed872613b237cc51109951bd60d88a628de30e5420046eb82720632372c2790b491b8623384ca8dbb160c296409789b60d8a04ac095012e))) (q (q (ReplayFast.packedGroup 6 0x1fa240ac823104a140440a40d581aa03b44ce411580da0452461c32d0ed90f1610a83c490430a4c148839707c225442234805897613042e6480387561b5a372c373151d058e0b18ab08b97265c20145918ade097a11ac235104115d62aa80c089730c9c15742bd857a1db2216c6eb02721b942538402846b08d402b4049807a252c02440c5851a09d413880c484370894231821b0ff10c6618a8954858f11841178319093107ae23181ea8257114c08a8575025616442e582c7085a12e2400c0bb08051fee1ff81ab073d1fd60e585208da720e4159886c82631b4c09847f3862a1482221c44303fa0f0c20c47e79002201427a8802887b1c9452686f485eb0d84141809909ca10f417a47d392fe244407089d08f5f0a441a382d88f4b1ebc3e387a50f891ebe3d787d30a061f3a3d7c5090f5d1f4620183a0867711b41d0433984ee1392074c0e911ce2b0446440e981d225e407089ca81d303a44ad407780ee0ce43e887fa86730cec19c87f28fa30cdc3fa47cd855a0d223e4c3dd1291121e4b68402877b121c505404380860ef23d7c4ff0fa11e9627e87a489ab039c06d898e868b0aac1a244878fce1352122c163090d03be0b18ab1043a113412240d781ae281448180ef12e11ea63d78a2c8f4b1f4c28487c88f4706640d189fa8f4308cc0cc87a88b8b1e942e287a107a21e8a2e2c3dd0b891e963d287cf07a61f321edc38707b623b226ac8df01a223c20b8c903033623f206bc4d501ae230c06f88cc81af035c0b844d581da13521edc3db07ae1932476c6510e960f6439b47b186760ce437647af8566243a3d6c1cb043501de3d787b1066a1eb2039c07700e5207608185531589206e136852c90170ad4505449580a206a437581390802100c1cc8391132e129c2e68447065a0aba11dc03f0475088624a86b108ba0ffa0a5c14b0441110624e844105ad1fbe1c0839e8ba31fbc4c8880b12550e0e14782a8827b0e0c09e45ab888210ec1984549931e08cc4dd44278866109a1f2c3e50a4d078620481e0884f10ec1d041e183c2109c2d685d086db102c21385ab0a920db41da842b09051ce60a289e68a9b106c20b816b078512de01588ec889f1ce4527825e83a7128425b854d03a5088611088ce80e3027403843c5889e0f143e5447588ea206a2ddc05f0b750c3e0d5830e8123024440e4acf813a20c24a8c4d7082d1c8601f84db0477106c20b81af074a1c82086c10d04762542329c4170422194a566c2310dd52a2609c899692bf00ac54445998b3214fa41ac907007e2302072c0e512bd20c608485708f730b3c3bbc32501ea0d123b1c32b009e235220ac35d08290e16015805282d305a41c283c2888b0f743e54251888a10e4169424b84a2092c3b187b304921ed23b1c259049e1ee2256c2b3140907662308498829309dc13884ac81030b3c04041239062040c41a411f83b2075c0c6411b823e048c08d87bc823f1ddc08f8762806b00d40a4483f816a01f241ac10103ae076c418883502120324195883e930f261c29a4acb82022542564c1d903ae2b1e0d3818c8f871f0c12987b880ff01fc1118084958b156c0984ac388da111a560c0e512152afe3868a9d071f0e4c1c74abd804e0aba55dc02f0c9d101626284048baf00f42eb46dd805e05cc36e4ab98016061255bc2b5156b0ac44854ab3856a222a558c21d02e92abe1588a1e955b0ac44f14aab856a244a2ccc5550b312aa615a8a1893672a2c0d589b293b312044114197832e068647a819d13b1065e0d0819711f92a9e15a8908954b0ad44874aa38cb605143344aa1834606844ed4a9f953e067c0cc89d8953f276c0ca89ee8293077c0a44a538336294a2acc55901790956149825492c312fc2638960953b0b3c4c64a9b88d60b4c220839e953300ec4ca4a9782f205dc1054189836a06220ddc1f50375265e4cb86e4952b235415441bb83e606ea549c28f009e2a4619282ae951f042c52c4a8d84ee106a545c1d503b2055a44cc0e101ce226252bca570816296a544c0a50ae12a1e06580c69507160c29a4a538466060c00580bc890f0874243402380460bb41504571807615c2136c31f0d39079e0f3802283c70a6c3be408b88f211ec28f4055807614d429c8a510a56015402b808b008d06ce2a0858714a5022e045826d0366078a0b0c26702c12a0623283a0825f11e418e40e3820a04ba038c0e300e104be068812e859309dc2734061859201823f1c4bd09861f8a1dec3bd05410ae6068823313ad018603082b894ff08cc0604415882a0a8253ec2b702c129ee0ea81d902b929d618b8342936707540ec843908860e6c0ae4951865626ca479c32511e504ce143813289ab1354544895094bb03fc4d980fa92b703cc077895a9497069c20049d7820a0302372c18d0dca062a186c4810619270e00a802702ad26ce02f80c8932710cc21d839e931711f44c9425588020e7c2328402849709541254925842a2492365c02b0d9511d604d847488e31134238481d84fe045a378c1ab0de1074610a81d085d3118440e42b9864e0ba2049c09305710b9e22f82e68437086c0ac4989898a0d1a4c2c46d07350846108841692e701444c244cd81ea1332039c073005125be01d877e92d316042234961855e173614885cc92ab118424a494b8e5214b21abc10906de0d5a463c109118d) (ReplayFast.packedGroup 6 0x1a5c20b84a30ff51a5e14989c3073e1002140c281092e117c1ff444383e210e424b41bd94e6110c1d2841914da105c2ab86c107a60f441e587370ca21af40de81c3080619c434b86de8d83110c1d28a6d082e155c20c8a730e961ae41e683d50e6a19340de81c3080619bc36d86978cf6092442c444394e604dc1218293051e110c39f852707860f6c0fe816b0df61cd2221c13705260a3c34b81d503ae07c40fd81fd10b2110c1e1828d03820af435a469794e6090c149828f0d82149c1e183db02d61a5c39b86fb8cf613fa360ca73082e1bec201867b08011a5e12184fd07ba191c32a867b8526008433e84a3046d19e653988828c330eac210873e8c0b19340a2869e82930aac1158149051914060e580ad815a1d3c3a585010db513fe27f87270e5613f439145858c3a185427e861889ff13fc3a785090ead13fe28184ff0e9512b6277875309ea1d2a1bbc69709f61aa209bc6f104860ddc09b81d503ae07c40fd8439087e213442c883910a22b24443828d050e2154356868f0c0a08cc12981df10921b8c42280f509950dde378847908f620ec417885310b629cc0cf8883030e069c42b843d1085061e33a866f09e219c209bc243095a240c09b8403054e242447381cb050e0de43684137895a240c37888f504860a4c010867d1216061c2c288fd032619e409b83770cdd19e625682430526008433e890b12060a4425184ed08020dde47381cb050e0ddc3684585804e2b1a09bc9030de223d412188fd0326161437888f5026e240c0c9888b051e241c01e82ab004a19ec48981c1118206c43678679020208cc06488d68cf7070420d44ef8cf613e4285875a830f0a4c148828f094e1734276845d0802292c0c388fd0aae167c20d820104e2230448983c703621f9c34184090d1112b6378824305260a3c3dd81a7095a155c27783fd030e129c2cf841b0b9a080422e83c70c7f07241f844ef89de1b04277863f09d6072c373463f89de072c37144ef89de13e4282875e89df1d4c277874e895b1bc43dd82430c7e12b43a781cb0db6141c39144ad8c7e1bc43dd8243055600844b08833095a1b060e586da895b0a1c256463f8de21eec12182ab00421b044ac89610c7e221412181cb12b71b7c28486d08cf71b9c27886de8c7f0ff437882430ff21174542895b0382072c0e4841b0daa1b9c33d868f0c7e10340a289ea92b713e414386a90e7a276c0a281c90cad25661ff824307d2072c056c0ad110b143c2858726815b0aac05685030dc51b0637887bb034e064412182ab004a0a3c44283ff138222844e388870d820324080892d130e0e12360c9c10a921b0427e83e90d79221e15580250196031c26a4885855600844b0883281bb03744ce483d856627d2419c2b313951eee12180270522100420184ed094e128c0c68a9f0cde161633a84f70ccd090e14980210b0a090c4428887122a290c201867d12b117161e9866a8b5315542b58a528b0b161448a85c50b52283c0c889d5117a251c52286cb0a6a29442c18a568da70f2414987bb0c920f641ee87310da61d022c2c833122a16a45078191128e296c4ea88bd0b0a20de29b86ca90670e943e1c1c1083114f6015853c8f770a4c1e883d30796194436986468f430f441e986508df710643a081bd07ba1922369c45f11e117162d48a0f0322072c36d89d5122a251c45e86cb0a6a294453481250e4516a61478a1c894b1cd432383dd0e6d0e4616185e0857b0af4330824f0d1d0af612482470cb50aee15d865b0d4e095c34542bb8576197c13286c08577093c129867284870ad448a41558dda1bec0a8c291051e0c2c17f85e10fd61ba207ec465073503c616f836b0e0d02c63e1824704ba1eea056c0ad0da20aba03dc34300f60d1a008c037002203fc4ad80fd0a2e1e842d48011006e0544058847d107a20cc41b80f10b8902c64ad80fd0a2e0e5400887a11072003c00a82af057a16a425d86d3006e05441c8876d094a0aec06b85c501620a8c059877d121103f61fe80110f4220e40078015055e256c0aa80370116129424a80fd0486092c48147a18566004401b8979002200dc00a800f07fa21b44378a0501da0abc24a84a5048627d407e87a1134926461598a2a92db0acc5184969856622ca4adc4650022005400789c5099525661598a32918728cc1598914894b1294461478982d61afc20b45a980220e543d44319856628b215fc3290ed902c61e1816b0f110046008846507fa0e540078015006e05544ac82bf001a0e4415782bd0b520cf423e820903f20a8415480b106390afe25f84c507220e542328479063208843b685a906220afa4acc4c5152207ec0f881d7051a03dc4b446d382aa005400783fd12b2256c54886d292b7075c01b895b098a144c07e8969849621624adc1fb0946005400784e5133e1b4a4acc4a308f6055401b8015001e0e441fe84650eda0abc19689590b52132a4acc4c50a2603f4336824b140a24be1598902925708041e18210857b11fc25282bc91e30e7c0d5839a91db15e413a48e38946117428884c88dc30d04370406d80d601b2220c46b0881237e1ee88cd82822492412c01d001e01f2109c95901aa238a036c213125d01a603680690bb5149629280d511ce033446b416b882e05ac20d45cf92e625a20b4c16907860a4c01442cb85960b442e74823898a)) (q (ReplayFast.packedGroup 6 0x5ac0b48416830f0fa40c34111815a13a408883c307f21a7c492874a8787196c492867082230fcc05684e905260f2424e811107f219ac0e8c3d10ce1044634f87230e961bdc10a81d1022211c219dc29306750e46149829103aa2b0a1bbc66104ba196a1b3c3670e960d9c39f83cd0e690d9e1eb83cb07a21cda13ac3eb04e9059e0b383e7078505460aa815106120c1c393415185ee17a40a885f485cb0d9c2f282e50bc10d9e1b382e506021bb21b3c707060e1ba21a8c33706a20bf4383830b0e250d462f485f505fe179219bc2ab05220a3c17782f301320d9a17ec30306021c9a172c2fd05f217a20d0c1a10f410b1e18d838284eb0a4c0c3845f029a100c1cd40e984ea19cc074866e84eb0fec1fc83f70e7509ce1a88718845b102c3a3422788121a020fbc4b31459076639a83d30e61061e149818680e300b4038402383fe008a0aac2f702a905461828150822b116c08a41c3852212e20b1c3dd02c501560158054804707dc011419d85260a3c1f241478f52191c31c81470c6905f618a81d88293042c4c74069829a02da033c0690d22019c2f04137866e1caa056c1c3048613d405681c30cf6090a062c293130902b60e18137048602b447186c10a1e13e439740ad82fa02b4062813704860a4c01380150292057422f86d3073505260a482ab00f607aa0bec243038605bc113819c815b05f43fc817d0386031409b8243015a090c23482e5095905f60be8697038505f6116817d044f070c12182270c8905f6116845d02fa070c09b824304e610fc264427388ba11e42e688e3094e0ddc0a289db048e1acc27d86c4845b070c0d0c243033b06740d081c282fb070c09b8243045a0a4c0be8a810e3a143439b417d82fa1c742878734845b070c121822d0e76141439a422d818a04dc121817d0159070e062813704861b6c3d086d109ee142437388e30dbd052606281370292070c21a86e28387090c06286fa829305240d0c2430a0e14143914143852605040a186a706761cea0bec29302f905260a48243033b1d3c287872a82fb117c1d04149826e10d2062c0c5033a04dc1498027051e072c33781c703161a0c0e6864d0292087c146820104ee09c406387530d720f1c0be873e829319bc0a4869f028206844f440c5818a08b40e58137033a0a4c013828f04e605c40c5818d0af6070c35584a70b660fc2139c7e7048508b6062819d054e204a062c0c5033a1fec153874c818b067409b8243018a09cc20f8275039608b213ac027032205c40a4857b1542244a139ca0b039608b40a489e9033e24420cbc19713f624440ca89e8829305ec4e140c784e62a32062c0c504560674153849903b210cc22f88e5067204dc1218027002a072c0e381cd0316055c25281970ce613ac33a40c5833a03141f181c708310316062822b08f2067409b82430292031c24785cd10f6107c44040c7826e090c00a802503b2020c06389d1145e25fc512809f0721031e20f8a31144e26044e984af013e17e2062c0c5063602ca062c2c705560d0c062822b018d03a61fa8668818f0aac07d80f5051a09d41388a5c818b031c06287fa818f090c0638015004a03a404282c709fd03a60748242818f090c00a802500fa031c06280e98a4a1874281860e818b08ac15580c4818f04dc12182ab05260a4401285850a4a03a43e980c70692072c11683f707f21cec3ab846b09e229e43af422d8ce619c427e866e833b072c0e681370526009c14781c7031606740b886350cb214041df85c504591406149828f0a021064401828c833b19bc0b8c54502e206743d189ee87f71cd41fd874e894b270c48889fb13d21ea40ca863487b70f6c252480383ea0f0a3fdc4ff04851f9e33885090ccd1eee15989e28f532a8c0a081430d311e8637182430df71b6c28186d08da70fa405644ad850a12b2361c46705a50bee17d87068d831d4c27d87228c8b1914287864c8cf719ec3a54697848613be44284ef0e9519ee28787268ca30a0c361461992b61b6a1ebc74107ae1cc2280c293051e24aa1eac7a107aa1d2a1e7c3cb079e193227ac50b09df1434391449188f6128c2e64443866a183a1bec28f10c20eac44142e78eae098436f41bd851e28041d58a0c830f117c1cf4137826e06f4221828f05260efc121802105ce061c200871507fe12443d484ef0e6a0f341e7874b06fa1932277c3cb0da60f441be8736892304dc0de8443030e10041ff824305ce00841498715051e0efc39f87310f521b4c1eb837d0e81110e1478293077e090c0f881fb109a216442f887711020a341438802830f090c09b81bd0886100c12a82e705221db433d8495030d0b9e1478293077e218443c86191105061e09b8243088609540c38027002a02a41738156830f090c09b81bd0886100c253828f05260efc0c3849109de140427a875b0a121cba27ac4f109ea1af40e1817d0d0914063a084f10e8d13d627884090ca20f4c51e4491848604dc0de8443030e100c253828f05260efc3a5873f0ea61ae427a86db02fa071c341417d82fa103c4fe4443852623c41fe845f0a010f561ea864c845b28f44fc81b1128106f609b8243051e29cc11681bd10ee110c37d8788888704dc11681bd10ee29cc14980210e2a1ea2140c2930b9a128c3fd8402845b29cc149828f01520884221828103ea08b424883c30b9a) (ReplayFast.packedGroup 6 0x13a43e585bd014e04fc1ee406987da01a2044c0ef07e6047c1d282ab052602241f680fd016e031424e813f029a0d0c338867302220f440fb408981de0fcc0ee8089038e07040b1c265091e090a044c0ef07e607741bb813f08ca0f541d284190112054c0e5816502c618dc2058aaa82cb0e9420c86df0d461a142058679141a22042e68247094e1af20b1c165015a13a455885630ace168c2df84450f9219dc215840b07690226013801b074a05b407783f303ba0ddc09f811f015a13a4338863504ca19640e7821d02ca123c205816305120a2c33a86790ac6082c044826e83bb0f5408f80ad09d214840e381cb0ce218d432c821d02ca0db20a8c2ab002a00941a3807d093204dc0a881a3945a0a9c50f40ef81de03a43fa80ac81df05d40d181dd10ee21e408f874b0cde07040e581c90d06090c32684a3083e111c37b82fb04c203ba0eec11f074a18fc33741bd88d2124412141a387e606f4204840b02ea0e94013801503ba07040e581c90cfe1a240d183f10c6e128c22384870ced07760ba811f074a19d432c847b0946071422383f106a506f60ba83f3074a02b433c81bd147a05ac26b8419088e07140e08352837b0e940ba81dd07e219e4153825502aa06f451340498056012212ac0ad0522119c27782d284a321dc11fc2a710ca09440aa41dd90ee22041f881bd838a10620d1c08b015905ee51d817b07e1047e08f8175032210041d2814103460fc20bdca0b037a05ec4f441bd8322009c0c989fb038a062a0d1c17b0322009c0e2818b032d05d61d28366828328ec50481a3121d047e0c88175080605d40de816f032202b400a82910976047c1ea8a8b072a21e43b6411f86fa02b425d81910522095408f84ed091e07e4539888310a6233c0a0840f08121aa20bac17503ba06440de816f04ca0e943a5823f091e105c3ad82718812283211fc355141507760ee8191037a05bc132843f015a05d43a5823f05ce0d5443e8821038e29042058684847f06440ba874b037a05bc0ee89c304ca0e94013848f082e1d6c2048883148214041c84175832206f40b7843f03ba0e5c4e1813f04ca13fc0b280ad09d208740ba85630ace168c2df8489090610ac226844b076a08fc24782710dee1024381427185ee01e41a8423f83220a4c01382910e9e10243af8a79031a05c20eec19109fe06f4149802706ee109c1d0833b089210a40ee82bb04e208fc0e3818a885313dc21484ea89ef06441aa85730d4510a605684e911be252435385bd0b5a10a2275c0ad09d21d2c466869e84cb0a4c00a843915160e820dec191052600540de84eb0a0e099421c88770fa20fb4545426589d6141c05684fb09d6141c326865507f2282c32685070caa0fe443e8191087e02b4149829104ca095c31c863b08da0cec53c882109ee195a283c191074a009c00a80fd06ee11941f68a8b0c9a123c20b86570812220c52085cd141a1406253819b031a27f2275c1bd032202b420184eb07da21dc43c880489d70644201837d002a13ac545811e89d719341d280ad091e201420b84eb0cad047e0c8811f10a2064c42a437d815a216442d8804837b064427f814f879202b4149829107aa100c12a8465029e06f4539816b100a144c53c82bd10b106f6056837d037a20140eb81cd057913fe1e48191015a03f421f84fb839a1482278c2ab066e0d8a1a2c2ab068e13c41a244f9855629721abc4bd155d08b616f8356844f08b4341822d044e1a2227bc409148113d605684d70c4e05aa278c0ad0522119c16c84ef897a173225cc4b90bf113ae204888287b31d142058686879f0fbc15442f389b20bcc0ff85cc84d30a4c148826904ce1d4c53c86b883b307641e7873f07b219221eec64d07ba1cfa1f5c1410d35068629081a086af00fc1ab4129855604a41a383ea80d7182403385d500d617fa0a1c6730286195225cc5f107ea17aa221c277045614541464353938602dc1a9413788861bfc09b861c88871ec422186088967072c20144af87d20ffa0f5c4af03d507660ec8646895f08ac0138015004a020c23183e50ff20e6c0e687ac895b0a4c14783670a4e0f6a0aac291051e0bec0aa81510e4e0be43f5871281fb0a4c07e41e18c3e180c30a81e10c2109ae1f786ae83c309ac0f0439b85260fa41cd44a583ae129c23841b7839e0af413c86ab036e167a238c47908ba173215ec2bd0d5a11c4345437785262a02130c6050e69096615584d906c5077612c86e303ba1a3a12cc2610d4e0964339426184c20dda21fc0b7018a270a1aac4a50ead0d4e0a389e6848710fc28f824284e70d4c39782730c650d4e1a9862f069e18aa1a9c35306aa1c1a223c2930522111a252c74b07f219c20eec1dd04ca0dda24cc2ab08d61eba247c4650921121e0ae873888530fe4214416785260a3c0b3444783aa11a4223447184b2197a097c47f025d11be251845d0df1116e1a7870e887f13bc30c42fb85ee05440aa859b060a0bea21ac2910d85107e2338490881f1a7c0a0866e881b0a4c147816b077d08b6206822d0ea51036206840f0e7d081e10381fd10090fee38f82ff0e150fae148846f05a50f9e37f83f50ded054e0a9833a87cb121c1ff43dd82ca2ac212ec74f0d3e097436d43d787aa192439f83dd0e810f361e181450d3e0fd435343c38caa0fd4326416b802a008400d8025051e)))) (q (q (q (ReplayFast.packedGroup 6 0x22c0e4801b015a14440b5840d050a01f40ec80a7947a02360e08226811702b400d847909262194402847106ae2892042c07d003612940568027010a0fbc249821b057a280a042c0ad003601f42008511081a05ac0428a3b148207640e28226810b006c056851102d6103403e8027002a022c0ad81c5044e021451e866f0cd60f2c334408b803602b4288816b00fa10042528027031a1fe40cb82bd0cde283420e8a0880fb006c22e84a508f202b41cd84bb06fa0ff422382bc80d701ac0ea801b08f2118c2e680ad051e01f41f4849307c60ffc508886310ce289402380e9144e01b40458a2109b213c2045c291051e0d34177808a80db01b40e083d88117075400d847908c6173424f873f04d21c3c1d983b105c22412036c3f500da1cc2044c7230e560fd438e407d83aa006c23c84630b9a127c14280ad05560a4c148828f0ffe0c5418883430a3a096427a8a79077e01f423b8089142e21d451e8a2d146a0b84171808b0e3e1acc1d983b102c1022e1b789ce8113006c18a831100fa11dc149828f077e0aac1a180891462286c43f8a3905c20b8c045836f13a5022e38f86b3075e0ea40b0408980360c54188807d08ee0a4c14783bf05560d0c18d808907560e9c1d6885d142a284c04586b30bd21bb4133808d14f9022e147836f138d022615583430e8a1c7c37986b5066a0934502407d85260a3c1df82ab06861c5c37487070e160cd45098a2d075628c2035c06b003611e40568027002a0fa41f7849309160f8c1ff815d10ca28944f085cd01d209841e680470e62289c036c40b038219fa035c01b051e0aa418a831b00d3019c012801501060aac1a180fe80cf009400a808305560d0c033404792a202b200dc01b00d6068200dc06b00d2011c1be801b0dae01b40ea81d70d36091c35a406d808e006c38f8069015a13041558805092211fc2d887470e160d3c439401b80d202b42628207002a008400d8025051e11f40b4823f100901ae03480ad051e01ac10384c500da11f40b38a71100a0f6c128406d815a01ac2898069098a07340e383d7044e094433c880480d712cc034406780ce04dc4bc4069808e01a403583c900da0fb40b3873f0cd61cc41fb817a80db01ac034804700da0f84132873f0c9219ac03e83f90e8a123c04281c700d201b4132804700d60f84335873f0c9201f41fc81630e89021620b80270316089c4fe819b141901f61f0866b015a009c147887d143201f44108a41128600fc52d858b0a8e015c27181af0ef101f619d83eb13d101b60358069015a009c00a83f102b601b407489e9028e01f428c821f13d2050c1558293004e0a3c523818b13f6282c3a181930686198c042866680fb01a4036806b07e202b4149828f00fa146a036c069002a009c0ad806b07e20a4c147808900da28644f48147119e07d41e3823b128501b60348015004e056c045890100d9022e034806b13160054013815b015a051c428808b0b9a12f4556408b80d20054013815b028e276c03583f105260a3c2248467036e01ac1e48069004e071c0c581970ce218d432c82fb048902260568293051e144c03eca47039d01ae03480ad05260a3c044843f07b601ac03e887906a603a41df840d09ae111a044c069008e0aac149828f0a4e1cfc335871f00fa03f424e874506861bcc1fc8085866a28ba03ec04700d219ac256814080d302b414980150042006c012828f00d211f403e83bf081a05a426b81fd0b9a072c290848f09862adc035407d80d20f8405682a702ce11f40138015052200940e5806d0a42057403b815504aa119c21a81ff03e20b5c1a080b50e9101de5538a2480d3011c056874100d201f4153807710ca07240e583f10486123c290407d954a28ea034c36700d20f5a03bc71f05220a3c1fd830b0fd617b2036c1d5015a06f4290406b895a28ea023c07d00da01dc51d806b008e02b4153852102520554512407d80d602b402383e5043e1482035c04703aa0e94056806b010a20140fc8879119e0e5403e840080d7011c0ea8469092201b408f83a500ee105c51d8a4100d6054c03ec14b07e101ae33784090ce9011e023806b074a02b404284c509820944402849114e6220c04581c7044d01ae077804780da244445c806d00ee28ec08f806b01960a3c50c803d00560e1429a85390b0614ac02389dd054e0bf45124077823e0f240ba83d5016e05340e8866e80d701b408f82ab00d602241e4817500fa021407e80b707aa0d240a68077145d02160ba814f03920f5203ec0ad05560a4c148849d08d60b6426287ae80d702b41558015004a021403e831700d621ec43e8a2504aa0d1c2908a2f0c86274406183751356034c307406b815a0aac148806b13120b4a044c06d015a029c08a8845108e25fc402811101110456036811510f621f41a28785145d045605682910222019c03582d90e1a131424c406b88ce11ac1ff406780ce01aa088c2a7016503be05680c589661482053c06d015a0a3c51d887710f220140538345055228b418b8136814f01b451d8877015a21e4402808982a20ffa036c0ef07e6047c05684e905560a4c044874b0cde054c34f821500d20f543e585b70b8e029c1bb83a10e9e11ac37b80c500da0f1408a85f100ca18540598a7501fd03160e5825c814f0e941f980ef01121d2c08f866f02a601a41ea869f015a) (ReplayFast.packedGroup 6 0x5661598a1280f70d0c03d8808815302a416d8158820b041449f89cd0206269a082c141125a0414494416785da07920b2c327057d05160b281450f9e14343df41458a1e05120b2c7c70f8a142c3de41638aae20341d14161902a0584414850b10310586282850309fa205a058c0b10f661edc12687b482bb174c30b83030c15056e141827f083505563b0879506121e720a9c1b9083609dc0e74151807608d2072c09d007603920a7c10901ce04ca0a6c55d0ab61554528854e8297117c24d414993260494272878882670dcc099414780da154c0018700828b14243e0414383b607540ff81f1107d05060848148827f11cc19082d6826f00fc0d98710825300c407086fd0efd029e4c985ab066210dc1cf4029809e017c0144067814e019c265412584021afc10841218d1a24d208fc101020613344d5411d89ba08ea08dc1a90801045e35288fc822b024404788e482230c940104095812a045a07fc05d00d903f653581030b3101b601f806c81e305cc36c40ef838e147a074c3290111037e1048205021e0da2064ca4b071e008201ac00b0069030e0d38402802b00542e74095802a0252056c01514c101ce00a80728083005402040ab802a163a053c0151389024600a899e811b00544b9408b802a1d72044c015055d00a600a8028810b08c411988f3131d01f60c9863c80db15bc388406b8ab2060a034c31f012d019e21b8330808f046c0928121023a1d9a013c0f5064a017c13d8346804b06940ac4021802a168200dc18b0f061cca00ac0150892006c056802107e60e6c03380270a2e0094042808b081a05ac02387350e7a1cc42048a3d03920762023c067004e009400d80ad0a2e0214045816b081a008400a8389014d009e00a8449003600841f9839b05560a44023831505ae0b4c034807b004d01a600a8449003600841f9839b008e019c228845509621cd439e8699044a0ba420b82710e61019e00a8449003600841f9839b015a0aac14885150a22011c3f982d705a601ec013845108aa1a62023c015008e1cec22b86fe808f0054229806a804f005439d84590d4d008600a8449003611e40568021004e011c18a831b0622019c12c85cd03aa01a2033c01b015a011c249806700420054224847910e20a0451b404780360084013801508920a4c0238a3707fe100c1f488f0808f005422480c3003611e4056804704b221942e6406b88a21bba033c0670042009c00a8449003602b428e84f1045628dc257849a80cf0084013801b015a0aac188851d06c612cc51b4027803611e405682ab0a22009c188836310e2201451b4027804a02b400d851109e22882010c01b015a009c01085110b4e05aa010c027002a112400d847900ce0ffc43d802109ea1732033c0150892006c0c387e90735009e00d8479015a019c5208881100a009c1ff406780ce006c0568517004a02142888293051e022c1df808c80cf009c00a801b015a0a4c14783ff1432008418a849314760efc1d5874508a61bca010c28f14320d3400a829105de289416f80210e2d009e00a84490036061c1cd87e9003602b428b807c80431144384401580420bdc0368025003602b405583e909160ffc0618047002a009c0358a370122009404482f705220c0417c84b9090a0f9c033406b803602ac010802507d20ffc147806b05be28640448371138d01ae056801b0156122c23c802107d20bdc0618047002a173424f83e307920094274870f0e2e1c1c384870b06d60fd41bf84b5071a15fc2e4401585ee01b400a828f03aa217c53d887110a20b7c035404785ee030c00d8479015a096402385cc8187006c23c80ad05220a3c17782f3066d02ae01082f7070501b600d828f079d009e012801b08f202b40138015051e0fa424583ff02ba173412c806d13d2277c4f282df01231c3c38b83f50e1101b6056801b0916009c00a83e902ba00941ff82930522051c0e581ad0a3a070453c818e80d71a4c38481450c81019e38e82f90ddd011e01282f70036009c00a81d503fe07c421c849b04d60fa40ae83ff10a221ec1e680890e120c0405a84b8804b0bdc00d80ad002a144428b845d00fa09ac02383e3082e00940ea888114f6089c42881c1028d009600d804707c60f2417b80ad0a220cdc27884a508f213a4155802508e2095424f84bd05ca019c113809104e6032451589a7140e037c27c81e080cf02b400d8511008e0f8c20b82f7066e13c41478a31143603c451c404785ee02b400d8511066e117423c80c309360b940f882548043006c056806b0042144428b807d0dce1b6c36a808b081a05ac36b8409079628f2010c06b003611e4056802107d2124c24583e307fe219451285cd01d2011c513806d0db6145404484f1066e1d4c22d8a208043006c1558015004a030c0108383062a0d0c0f5808301fe019a010c2ab00422a5403586e3003611e405682ab05260a441478315091a0c441a186c90da2147436682b7066a29e423b82c5142621b44358a2d0d5a16342e684a1015613d41d483bf0dad030e163801a80d7006c142806b041a085c10c820f0186044407e80ef033a0b1c13a840301d217c42f585ed079628ea077c0ef0035044600d80ad07d20fbc24983ff0c8e0f0c51240fd80360724077c5d90c720c6c3ff40c380361174042808b09360c6c2ec814b0bb501ae0358285010a)) (q (ReplayFast.packedGroup 6 0x1ac40d6402980ae00a2069c0bf00ae0014000801501a6229c455802700d70664035889c81a720b4417849514ed032605f8057000a000400a8407019222dc15288af114e00fc3a884e3056a22d42a088b9063e161c0d58395061e0a5c20282dd0351032602b8005000222dc0198a76817f00044b48057800200540528057010b06c429e405780ae00540528001005615c40818999010a028602783250111021602b883d0001015e0028001002a029429e81af0b8500ce1ca811a800b000400a800500662a7c02b843d0dea276c41b853e80af00ac02b89ee800b00cc0028085002a0294000802b0ae2010408240858222001202bc6cb031214e2002c057010a000400287ed034e292c20185cb08ca1cca02bc015006602140008057014200144c8808d017d015e052886f00ae212a05fc0a5145e015c4d54085800200cc00a80a1010a0cac01040a18566234c0738a04810b2644000405786ea034a019c0570002005401988a5000200540148407008206340d38801117a22d4455837909a6067c3fe405f81c202fa02bc969000100ce45288a70066236c39281950202040c291889d0a76133444c8052806b0de424087e0805329dc00040158002228401a8029002a015c4dd86f5036214fc2b589c10332060415980851395015e426884f092900a600088a1002a00d402b89bb036200a202bc6a5035e00a6050895c802b04340004005856a0006064813911ea1bc4064883911160bdc00a88e7107602941ba80d311ae04e447a81ab030e00ec07680570a82161c295853f0ad6243c3aa86a10002175c00288c902de241c02f802911fa06141188a870261061e196832f0eda1002098c0a511a604c4565890c8273222c47380c9007600bc09c8187037106262958754830f20ec052808d039104e601782f7002a02941ba80d311ae243c41886dd121a1d8c48340d381a6061a014c037034a04e42e080290312079a0d6c8b7117a06b445a408d959202320bcc0db14fd008e101802282a306bc0a84035806a20cc47341778d3a271a046c051149602340e184ec82db0acc091c2b5145d0286050853c81930bdc00a82b1122100d601a88e7109a228442789b9087a26ec15a80c913a100d601a89cf11ce228401589b9087a05cc4dd86d9008205b2037c101099a050201ac95d11ce22844dc843d13762704050819f024614ec29c85610a9600d41c38a4b021900d601a806e824700cc12d406f806601ba086c2b513a101f61b8881c802b242c473807d002a230205ec3790842276200ac0150de202f400a81ab080e208c400810d123e247448d842106e6134c413410d8356048c06f810c824722444498407100202a40d68894817b00540208123111e23fc01d81b100ae14fc2a085550ad614ac54c88cb1406009c46c81030466034405e41238082222c086c03b01da23f402b853f0a8215ac2958755153200144648185004e240c11988d6802b0054460409586f20c32012c4d1020216e200ac909002a222c03d8025121a235c46980d1120501ee01d81bd14a225bc4864025809e0c9455e8094802b074415281d11072101c4458015021a00ec487891111fa10740d8841300ae13442a085b90a560404327800502e21b3a00ac1d1111600ec18f8407037a29442da80570202048c0d781b10b720d9417682eb11fa0c7c2d881a50b4a0054255827d09862a5c472807b08820092086c037063e16c40d2808d016e16040bc8177078207640da810d0b4a090433685b883b3008c10541d1921207440ebc90703ab1d4448641d18e0a0104483826d0a5a222c32788fd000a06c4271853f0ad605c40bf41cd8e0a06f41368906837b14b44458995119105ee08481cc816f06940bd407d91ce230405b81bd11f201f40e882a512390746447802f02e607443b5891a83a300ec02088ff036208d203ec88f11f2245c0e8891b12de14fc2b581d500fa23fa0eac96f0a86165c084818d123e0dcc52c41d1808223fc271853f0ad601f603e8a02839b040c46e41bd911606f40e688f4837b00ec02088f5005e06e63aa852d14a2015c0d888fc80d7034403540b7918202dc0dc41758bde05d43c741b9921206f40dc888b039b029401781c9906224320dcc1b911ed06f60de80b7854a242444588f5005e029405b85710202040c488838b121e235c20e84cd01661e2a0dec9090e0a0c7c47a81bd0d3a241a0dec52d1576222a0dcc75111f506de2c4855109c506ce33285f708ce133c0d4c1a906c905ee2c0817a8177134c05d41ad884216ba0d4c65106c5068635289ba833b01044f9419b835e177a0cbc29b06c5064e20a808881bf1bac352802104f21c6a035c233000f040c2ba853f000e1e02004c31f01be01a42c984db05da0bac08787e30625001e004800700d502f655c80bc831f036c44e418d898a030a0c5c0d102061e042d4853e830f040c462894c8307119c267417b8ef626142e04121828216d208bc121126103b60d781b1022d01be0ef80ed00dd03ce14d841681bb037450280db1349037607980dc82d7239c26a89c081eb24b449b80d1125102562668325009e00dc07a85bb012901160ff81fd008a02aa05dc4e9104e0b2405d816b02c104ce084896f105604ca0bac4e1095202220b6c101099a0412033c067011105ae27384e103e610cc24b4169835210b2054c6b10151) (ReplayFast.packedGroup 6 0x12fc0b1807509be01e4178829b05da011452480b50232088c507807b00fb040c4d7407b8c461894127862080f30d942bb810f102207fc34a877c80eb105c14d815e80e30224007801d08061fa40e0841907020f841cf82a908da11ac14d80830afa0d92034c2b31349019e054806703ae01a445a8751115d01a6052802b00ae20c44d34067854a002400a80a905ee01c4034806700ea10041ff81cb038212fc19f841b11aa13943d586c680eb01a417b8079097e0d0419f8a6711aa0074007807501061b1c10f80c7051901d61fe87ab00ea139420d8417038a055c01a407985ee01a411084030fd207044c9841b083213941dd829b0f5623c4168877c80cf01a4539806708020ffc52a81c1097e131c20d841909ca0eec0fd81f30f561c540f4882480cf01a4110807b00a20ab411e8163068e0ff403386c7023201e41258a0e80f701a453980890ca60eec03d867d006a00dc0a1407b88060d2c16888f080e302a406c80d30c9603ec3cc837106ea26d445f8057124101a6262870d0e5a072c0e085210832117c1dd88f080cf031c1468229043e2092023c7990f3a0bfc3cb4015815203dc05482f700120054023806701ae00040598981013e0262033c31f019206ca023c0a9002a002400080d900e2011c17b80c9000201c403d8a4500ce0de43cc406780d213ca023c2f701ae0b543ca8095130100d623287ee805f0d743be40158152005406b80f900120bdc0178011006a02cc03380970a52204c2bc80470ec201f43c9409788060ffc1ef87c280cf0bdc0048015015203e406b82d5005e00d4059877d008a0f8420081cb0382011c20d836102a9011620b841906ba0d840e38239011100d617b8009005e004400a82d5044202cc3be82a905360a7420b841906c2071c11c81928023177c26d841700220f8c077401189b600d426084170bbe29cc15481c503820eec14d8401073e025c00889b302c900d620b83ff0a3a14641f0822b029500be00a82f705aa0024054802f006a011405980bf0802072c3638066808b002417b8015044202a406c80d701f20bdc05980a6806b00241ff80bf00120bdc00a802f0152036416a80d701f208843d28044805f0024017840105ee02cc01a80a901b2005416a80d701f2072c0e0841b08de011c0aa402f817e00ba053c0d302a900d60178015001202a420183ff072a07b406180a702c600d205fc2f7016602a400a80d701f203b201ac0a901ae03e40e58035016202fc50340ed8152036417b82d507d204140aa40a783820ee2017c01505ee0b5405380a901b2035c07c82f70166034c0aa87610f2a204c183802e81a7040c084817b056626d2053c4e90152036400a82f705aa035c07c8009008b0ffc1f987e9018607b405381630112180430d86070bf617f42298103020e094c0e940398f1204944df401585ee02cc00480a900720c7c04880f70192199400a83650af223b40be811902ba283c068821280730bdc00480a901ee032406982a501661bc401c80ed097e131c022810108021b1c19c81bf0835040600484bf07fa0fb41f081530fed01165398089008a0edc32940ed8012034c3788039015203dc15283ff0a6229cc0448045071d034e17b80d3055103a63f4814907fd034e00482f7015203dc06482210166034c25f80e901da0bdc05986c681db0ce40e3841a81d30224329833d03c5034e054800901ee0bdc20183ff01a6005c3e6846b099e15dc47840d380120ffc054840305ee03dc06480890ca60eec21788f081931c342628347027e0d2a054c08b01520324159890d01d6234c159888a819302a40278089064a022c515890b01ce02fe46988b2815324bc0278089064a281203dc00100f6234204cc2f705aa1d9404ac2c3146101f604d812d005d01ee0008069013e238403e892280e3040c08489b680d3038406688e0806b0acc486822d120d00be3b487db024e1e6200ac665030617da004c009002a0004489402980d2164c04c815b021d002e1bc816080130054488800b017e00540148839111600ec0528009121a20c401788f50d1a23f401380708013222c052883b05ee0c7c152890f00f6235c08180090f56059c08780b50b2608bc01a8914801320ec03d88d7063e008447e8163120608cc2ee877300120de448a407b809e02a2014c01503ae005438280bf00160c7c53980211072241c47e811d005201c646b80638316240a005c0151222005417b80b3017e002c025c88b1192254c46b400b8192241c152807b064a00840278a731072222c46488fd121e240c0b8803b014a2a640de852f0a6615a4025859500160b0403188e50fc624541bc84230f0d002e0528071012a002c48a819b02fd01ee03d888a81930a540e681d4817f02fc00a8910817f005455a40a981d200a202bc10312bd005600a8103056a257c45c401585ee005402b82a880b306641c2405782da0ad454989aa80530c9402782cb0eed00560b682b5054a22e450c802b096e07bc40d8a36800b0acc473400185ee034c05980c9079202fc02b80050002005444d809f0052229c0d882b5117206ac0768059117a02a424084210f19016618f81ab11360384018840504c60e6426783650202016429f853700a6066445540ed8356101c17b8823100202a40d6402981920f2405f8057000a101c17b80290dd6292c020818d0956))) (q (q (ReplayFast.packedGroup 6 0x159200bc00312d9004e00089f31446288451481b108421f92008c001144d000e00c80030002005c01680130022201c15282211452022c4d18041012227cc0b18a03023208cc0cc81cb0cb900b600180011212201c00180011392242451081090142268c0678553029a14d400c8003000222c45018385029e06443968a28803300040018076802f000c0008013002e00bc50880030002272401f80030002268c08182b30f02287c29f80410aaa280c0bc89f2802f000c00089c9002e004c001802f003200b400080030ba229a42a1855f144a28844d180cf028e06443968a03029e28a2017c013014200b6001801d8002201a00cc0011421005e15a8012802b0004484401380022424001c2a300060054153801310ee217c416804902de05cc42880371365004e0018017115e00ac1538a17002600544e3801900c2022c4d08009020603c44ef4019802e271c00188af0056004c153801502b22854050806f0031005e01f8013054e000c00a801700c21ca429a852d0e42002400e831912d215b43dd401d80820b3c332801d153e032c1c288bc802f005c0018969007e0a9c39485350a5a0c642b682b3139628144f186cb0d1a06644fa401780260a9c05081050aca0e9420c81c10802100c39680388027000c0b68017000602840148aa90006005416788e5023a132415a8012802f000c0b6800301420414554856514d20e9429f8a6d0a6e05c415a88b9077a0e12001c02d00060a8c153801500c220e44878835120e222c004872911ea14b42b6400391ce243408489030006242c1b780eb002e036407d8798802f00b4473890d0006242c1b78109107229cc02782a70112017400b888b09a21dc44b74003805a240c473890d021220e405082a711ae222c068859100060062016c88b007600b447a82a3120e1ca429682a70ada243a016c8e712221a3447e802d11ae222c01d8062805b24440508ab4803b0b3c08a40098fd2002400e401992de150c2cb80d9002a01940008333059e20c404d80a300320c84191801d002e1344336835906b604b41b982dd063a1fe422180810faa1f643eb833f0fba094c095401d94e61db452a401985460b3c4c680af011200e436381cb0801005e20d8417038200d200ac001002e0054045801912ee268c00089531391006600e8019002a022c0008525005a00bc1598978805f000400c8015003a022c2928017005a20cc4a98068805b022c1a683f3080e0ccc04880f70bee184c306808f084a16741bd401d802a022c02588e6802b005c000801512ee288400e844f13460284403401d8002242400ac017003a00ac00a897b12ba25bc08482b30a8225e4295858701420a9c15180d90a4a25f44ba80f714be0a641e9879a802b007400a8833002e26440158ace802b005c00e802b0032028415382a300ae273400a89ce803b232400b801d002e00b405082a300ae00bc4e64017800222c44508017054622bc045889d01fa226a00bc0011162226c00b896901420a8c44e80d5115e03fc45a4017802e011e15188ae802f005c01f823b116a228445984d10efe04241b78770802f0284023889d116a005c450405d8356061a02bcacf1532254c4a589b0806b100401a8402808f0a8c446404381d200e452a40198032010c4bf8001144a27441518a1912962a62021c81f056a000448480430032239c55b831f0546241c022c69d0a5a2a62021c81f056a0064486802f805a2b3c4734023945625bc4e5401d921a239c072890a80332acc45c401780ba0334036400f800229ba005c0011161002621d84a30a9900160a8801a8003000400480048003000400489ca80030004004800b13a50036089870080170034050800f063e002c00489cf1142008415281770a6a0ad44e886f1153e05ac1c2400d801e0c7c00483c90042028417b8029001a0244110816313aa270424085490d75003e004800f0142263c00489cd026e271a007c2a5001e0bdc154400f8012273c00580091526003c45089cd002b00ac4c7814102421b6429f81730aaa05ac4e089b90182037c2a4400f80120432006c009021a002e47380098152002400089ad1226015c45d400980ce003418f800900160ffc20080a905ee004407d81cb0382106c325835f06ba11bc0a2807d008d0036004800b07fe1004033801501520bdc044801d001e00440e58a550382106c20c84df09ba005c15283e3023226bc081800d05ea08e4316863101260c14314401785ee0224008800f003a0aa4110829b001b0d940228579102211d43708748801700240338a7305ee005c18f83270652002c1c983e107d213b4169841703fe07c405a802e8017005c03382f70552002c1ae80f28017002417b82a90152019c0088221002e0c9c18f82ad14e60054005846505a61df43d588110086106401182a1035e02d400c800d00fe032c461837900e2040c3b787df0a161f82038c9a50566235a021c2ad006a0a7c01b80ab02c9002e02182f70442100c3f480c30396070454d813d001610640b180fb0c96283c3be829f00e602c200bc00905ee02a403380110112005c1f083e90832071c08c88bd135e015c48a404586ca20442f385f305fe178a00bc01705ee00240338011002a01c4154804509ba08da022c197082d005e00482f7055202a4033801104420054038846507fa022400b802114e6) (ReplayFast.packedGroup 6 0x2f401040498086006c022801900060094009802b054a0c7c2d8800700160124046802d03de0094027c52f0a6e008c025c1990d95012600c82a70019011e295804c808b0ad401240438566009201fc2a7003100ee41180428053022c0144039901e255447240018002045a01bc00101e900d600088428067000442040318002249a017c001125100b60008934804f0004498402580022302011c001126d00860008946803b00044a2401b8002225a00cc0011281005e0008932802b000415a8942802700044964011800224fa006c0011275002e0008938800f00044a14005880e0d341b980ba800724f4000c00d000a243400582a7002e004c003800100060014445890f002200540128564802f001400b800a801b002c00680068027004c002890a800f000c00340178546241a00ac41d0821004e15880008023244c1d5890e800300040028910800f00144894001800a00040018912800300140008909000e001415382a3120e00140db890e801b0014151800d002225bc2a085870026175c4834013800a0a9c4874011800a239a006c0051115001e003800511f9001e52581a70186119400381690b9604ec00582a7073d001e003800b800a0052003c005054e243c00282a30e0a0a9c0038051015a030c5258465034e006c0d7800b0212016c2a085870b12241a005c0050e0a224448c87a70bad001e0618a4b08ca069c002800111d60a8c44488e9054e23bc00381af0035001e04385d6800b0acc00680070026004400282a700160a8c00b831f153a02bc048808f13fe28740db8a3e802f001c151800d054e002c4fa8a2d036e284a006c00500a202b40208069002e0014020800d0566001402089ca801b001c006800b129a150415182b30b0e00d200bc005008200e2009c00d0022001c00282a70016005c1518845108e25d44be86dd036e258c4b58a4b02ca0082006c017113625a4003800500821ee445388ab00d62282003c01d000a0004020800d11520284456889f031e0664119800711450036006853f0a6e001400b8001002625dc0208a03004e1fc402c4013800a010400089f2801b0014020800b0dea0284006401180020ad4512816d002e002c15a897f13a20a9c151811f14ca006450c400d8002266c4a689bc8017000c15a800b002e00141598981148228c4167831f153a2394522808f0111002e0018010800b0ad400280230016003400989aa804700c4005c00d0016001401680170566008c4d388491096253c4d282a3133a263c26a8121134204cc2a089af0b0e2afc2eb89a88047005c159800b004625ec4bc897112ba005c4b780e70a7e04cc29b89830d9606443964023800a0acc005802d0f72272c011853f0a8214dc2c3802f140a1b2c0cc82a3107a056401985d7063100be00287b90016008c29f85371396278c0178a0480630ad400b897e80271ee43f6400d801600c400280130076202c01582b304be14fc29b81230aaa042c06d82b5001e05e400680c113d227ec0c88231006e25942d282a7038a02da01dc00b0062097c2a085870a7e155429b82b30216001400980b9005a0a8c01d85d7007e03744e58a050182003c15c823113c61bac4fa403f807e0a9c4e7403f84be150c2cb855f0a7e155429b80cf070a1b940c8803f0e5a283a01fc0cf070a06444eb8231059e003c15c824901c6026c097803f13da214455f89e6807f1bac39689fe807728044e380db001e0ae44eb89df159a27c201ac5d7142500c600580310a6a29442da80b9020900c650380db017200ac15a800f00a628dc4f2819902d227da009c0b90016005c06c897b017203dc00b897104be14fc2aa810b0056036c00680c104ae093c124879f0f220b343c9400f833e036c1c2400b8016011c002400b94ee003c2a185970a7e15540058005005a22d445089690f72227445586e5057222f40c688a6801f00fc45a877f1141002e00b889a800b002c007802d000a0f24000886710c6004c4f08033140627cc025819900aa1b2a009c001087a27cc00e8013033e280a009c1a71442101c0c68a291002134c3fe837313910016000802d000a27844328869007600c424a801280630004016800513c2208c40340058002288c015843d02e627cc52581a701861194002402d8002000c5138003056628c40168003006200d43dc8a39135a097c29f8537141a0ad406d8a41070a06440cf8403151227aa01ac02d00060acc0188a31147227f43dc89ad04be042c29f855502f22832018c017130100be0cf86ca805b000c45d4017802e00bc018802d159e002a016c0011162000c000801d144e28840ce802f036200b200bc2a3002d00be00b80010546272200bc02f002e0112017c017006a273c024802f0bae162c2a38a63035e06dc36e8017021a06844dc4035802e0a9c01a404b854e2722024c0171141011600189d2806b00044e4402f938e005e001802f006a22ec001805f135a005c192803f01c202740228a390252231c15a819106e629043968a44806b00bc02f803f006a22740278969009202b445a404982521dd415a8191117a1cb445c4035805e00d44ab803980020acc0d14035805e255c018800115322b3c296826d146a0a9c510402f8006286c457809d005e02144f8402f8566284c0018a1b00760ad450c8041031a28543ba8a1c805b027429e40198756)) (q (ReplayFast.packedGroup 4 0x3400284b70025001600380010036001401286f1004e000c006803500560044009808d011607bc016802f0a5e06540678966800f0004001829505510006000800b054a0062000c009003a001c00f80a10792009400a802f00260084011803706f20a1c00d80a5026a157429b804b001e000200ac0050e1a131439681cb0382148420c845f070223c2004c01f080e001400b800a800f000c0064005802a0092001c04300060a9c0228009003a001c01c8004800f006c1518019000e131400587e90dba009a002c009003a006400980210022108400240098012001a00fc0430005005e023802480130bdc151803f0036002c0068013004600cc01280e7007602440148041001214bc29b804b0059002601e8025079210c44ca875902de007c00b803100c2002201dc02500560f2401d804900a6067c01340498a7214ac3ac8026808f0a9400d801d0072004c00882a3001a01240238018809300640c68823005a009c0b9804f0099011e05282a30042134c21080bd0d6e05d201cc0250086000c020801b003a012401c8013005a002c01185d71506012a01cc0130546003402482b5003a006c1e482a30056001c0208039098a098c2fb80cb00a20e74230849b051606ec0e781910356014c013853902e6011a028c4c5018900e61e482a30072) (ReplayFast.packedGroup 0 0x400d80250006)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17340 : (runProg 6 (evenMask 217) (s17340,get4 s17340 0) p17340).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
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
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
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
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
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
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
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
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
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
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [24] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [58] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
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
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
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
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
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
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  intro h8 h34 h38 h72 h88 h94 h98 h103 h104 h112 h117 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u104 (R u88 (R u72 Z389 72) 88) 104)
  have u70 := (R u104 (R u88 (R u72 Z395 72) 88) 104)
  have u68 := (R u104 (R u88 (R u72 Z398 72) 88) 104)
  have u80 := (R u104 (R u88 (R u72 Z399 72) 88) 104)
  have u24 := (R u88 Z1201 88)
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
  have u40 := (R u104 Z2011 104)
  have u100 := (R (R (R u104 (R (R Z2058 u102 102) u103 103) 104) u112 112) u120 120)
  have u57 := Z2912
  have u121 := Z2913
  have u36 := (R u100 Z1818 100)
  have good : Claims4 f s17340 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5537,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u91 Z1387 91),(R (R (R Z7688 u34 34) u94 94) u98 98),(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R (R (R Z2802 u102 102) u117 117) u120 120),Z4142⟩,⟨⟨Z508,(R (R Z6562 u34 34) u98 98),Z508,Z508⟩,(R u91 Z1597 91),Z3069,Z4404⟩,⟨⟨Z724,(R Z6968 u70 70),Z724,Z724⟩,Z2230,Z3277,Z4618⟩,⟨⟨(R (R Z1066 u5 5) u53 53),(R (R Z7255 u34 34) u98 98),(R (R Z1066 u5 5) u53 53),(R (R Z1066 u5 5) u53 53)⟩,(R u121 Z2516 121),Z3620,(R Z5029 u112 112)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5820 u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u91 Z1422 91),(R (R Z7749 u34 34) u98 98),(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2864,Z4194⟩,⟨⟨Z580,(R (R (R (R Z6783 u34 34) u68 68) u80 80) u98 98),Z580,Z580⟩,(R Z1817 u103 103),(R u57 Z3112 57),Z4458⟩,⟨⟨Z783,(R Z7022 u70 70),Z783,Z783⟩,(R u101 Z2307 101),(R (R Z3316 u112 112) u120 120),(R (R Z4658 u112 112) u120 120)⟩,⟨⟨Z1114,(R (R Z7353 u34 34) u98 98),Z1114,Z1114⟩,(R Z2592 u98 98),Z3778,Z5083⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z6130 u34 34) u71 71) u98 98),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1496 u94 94),(R (R Z7766 u34 34) u98 98),(R Z1496 u94 94),(R Z1496 u94 94)⟩,(R u121 Z2942 121),Z4284⟩,⟨⟨(R (R Z642 u5 5) u45 45),(R (R (R (R Z6891 u34 34) u70 70) u71 71) u98 98),(R (R Z642 u5 5) u45 45),(R (R Z642 u5 5) u45 45)⟩,Z2117,Z3195,Z4508⟩,⟨⟨Z894,(R (R (R Z7133 u34 34) u71 71) u98 98),Z894,Z894⟩,Z2374,Z3385,Z4700⟩,⟨⟨(R u88 (R u72 Z1230 72) 88),(R (R (R (R Z7434 u34 34) u80 80) u94 94) u98 98),(R u88 (R u72 Z1230 72) 88),(R u88 (R u72 Z1230 72) 88)⟩,Z2642,Z3866,Z5145⟩⟩,⟨⟨⟨(R u65 Z441 65),(R (R Z6536 u34 34) u98 98),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1515,(R u121 Z2975 121),Z4328⟩,⟨⟨Z682,(R Z6930 u70 70),Z682,Z682⟩,Z2181,Z3258,Z4546⟩,⟨⟨Z935,(R Z7199 u80 80),Z935,Z935⟩,Z2427,Z3495,Z4904⟩,⟨⟨Z1329,(R (R Z7524 u34 34) u98 98),Z1329,Z1329⟩,(R u100 Z2676 100),Z4088,(R Z5295 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z5601 u112 112),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u91 Z1392 91),(R (R (R Z7693 u34 34) u94 94) u98 98),(R u91 Z1392 91),(R u91 Z1392 91)⟩,Z2811,Z4156⟩,⟨⟨Z512,(R (R (R Z6716 u68 68) u70 70) u80 80),Z512,Z512⟩,(R u88 Z1641 88),Z3077,Z4420⟩,⟨⟨Z733,(R (R (R Z6994 u34 34) u70 70) u98 98),Z733,Z733⟩,Z2239,Z3281,Z4628⟩,⟨⟨Z1089,Z7284,Z1089,Z1089⟩,Z2552,Z3649,(R Z5039 u112 112)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5850 u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u91 Z1426 91),(R (R Z7753 u34 34) u98 98),(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R (R Z2885 u24 24) u40 40),Z4218⟩,⟨⟨Z589,(R Z6811 u68 68),Z589,Z589⟩,(R u100 (R (R Z1868 u68 68) u98 98) 100),(R u121 Z3143 121),Z4468⟩,⟨⟨Z790,(R (R (R Z7058 u34 34) u71 71) u98 98),Z790,Z790⟩,(R u101 Z2316 101),Z3339,(R Z4666 u112 112)⟩,⟨⟨Z1128,(R (R Z7358 u34 34) u98 98),Z1128,Z1128⟩,Z2597,Z3824,Z5090⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R (R Z6254 u34 34) u98 98),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,Z1502,Z2946,Z4296⟩,⟨⟨Z670,(R (R (R Z6907 u34 34) u70 70) u98 98),Z670,Z670⟩,Z2147,(R Z3206 u94 94),Z4520⟩,⟨⟨Z908,(R Z7153 u71 71),Z908,Z908⟩,(R Z2380 u102 102),Z3413,(R Z4710 u120 120)⟩,⟨⟨(R u88 (R u72 Z1239 72) 88),(R (R (R Z7446 u34 34) u80 80) u98 98),(R u88 (R u72 Z1239 72) 88),(R u88 (R u72 Z1239 72) 88)⟩,Z2647,Z3876,(R Z5176 u112 112)⟩⟩,⟨⟨⟨Z472,(R (R Z6544 u34 34) u98 98),Z472,Z472⟩,(R u27 Z1560 27),(R u121 Z2979 121),Z4348⟩,⟨⟨Z686,(R (R Z6937 u70 70) u80 80),Z686,Z686⟩,Z2197,Z3264,Z4592⟩,⟨⟨(R u91 Z977 91),Z7212,(R u91 Z977 91),(R u91 Z977 91)⟩,(R Z2434 u103 103),Z3517,(R Z4930 u112 112)⟩,⟨⟨(R Z1355 u94 94),(R (R Z7528 u34 34) u98 98),(R Z1355 u94 94),(R Z1355 u94 94)⟩,(R u100 Z2687 100),(R Z4096 u112 112),Z5431⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5722,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u27 Z1396 27),(R (R Z7734 u34 34) u98 98),(R u27 Z1396 27),(R u27 Z1396 27)⟩,(R (R Z2827 u39 39) u53 53),Z4172⟩,⟨⟨(R u91 Z544 91),(R (R Z6726 u68 68) u70 70),(R u91 Z544 91),(R u91 Z544 91)⟩,(R u101 (R u65 Z1703 65) 101),Z3094,Z4436⟩,⟨⟨(R (R Z772 u71 71) u80 80),(R (R (R Z6998 u34 34) u70 70) u98 98),(R (R Z772 u71 71) u80 80),(R (R Z772 u71 71) u80 80)⟩,(R u100 Z2257 100),Z3291,Z4638⟩,⟨⟨Z1095,(R Z7300 u80 80),Z1095,Z1095⟩,Z2574,Z3713,Z5060⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z6030 u70 70) u71 71),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1447,(R (R Z7757 u34 34) u98 98),Z1447,Z1447⟩,(R u57 Z2929 57),Z4242⟩,⟨⟨(R (R Z612 u68 68) u80 80),(R (R (R Z6841 u34 34) u68 68) u98 98),(R (R Z612 u68 68) u80 80),(R (R Z612 u68 68) u80 80)⟩,(R u38 (R u37 Z1913 37) 38),Z3176,(R Z4486 u112 112)⟩,⟨⟨(R Z799 u8 8),(R (R (R Z7085 u34 34) u71 71) u98 98),(R Z799 u8 8),(R Z799 u8 8)⟩,Z2325,Z3353,Z4676⟩,⟨⟨Z1164,Z7365,Z1164,Z1164⟩,Z2606,Z3833,Z5100⟩⟩,⟨⟨⟨(R u101 (R u65 Z239 65) 101),(R (R Z6362 u34 34) u98 98),(R u101 (R u65 Z239 65) 101),(R u101 (R u65 Z239 65) 101)⟩,Z1506,(R u57 Z2951 57),Z4304⟩,⟨⟨Z674,(R Z6915 u70 70),Z674,Z674⟩,Z2162,Z3211,(R Z4528 u112 112)⟩,⟨⟨Z925,Z7182,Z925,Z925⟩,Z2389,Z3437,(R Z4718 u120 120)⟩,⟨⟨(R u57 (R u27 Z1258 27) 57),(R (R (R Z7450 u34 34) u80 80) u98 98),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,Z2652,Z3884,(R Z5188 u120 120)⟩⟩,⟨⟨⟨Z481,(R (R Z6550 u34 34) u98 98),Z481,Z481⟩,(R u91 Z1580 91),(R u57 (R u27 Z3003 27) 57),Z4360⟩,⟨⟨Z690,(R (R Z6943 u70 70) u80 80),Z690,Z690⟩,Z2219,Z3269,Z4602⟩,⟨⟨Z999,(R (R (R Z7238 u34 34) u94 94) u98 98),Z999,Z999⟩,Z2442,Z3564,(R Z4984 u112 112)⟩,⟨⟨(R u91 Z1378 91),(R (R Z7588 u34 34) u98 98),(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R Z2695 u120 120),(R Z4108 u120 120),(R Z5457 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5736 u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u27 Z1400 27),(R (R Z7738 u34 34) u98 98),(R u27 Z1400 27),(R u27 Z1400 27)⟩,(R (R (R Z2855 u103 103) u117 117) u120 120),Z4180⟩,⟨⟨(R u91 Z557 91),(R (R Z6753 u68 68) u94 94),(R u91 Z557 91),(R u91 Z557 91)⟩,(R (R (R Z1788 u33 33) u36 36) u39 39),Z3101,Z4448⟩,⟨⟨(R Z776 u71 71),(R Z7004 u70 70),(R Z776 u71 71),(R Z776 u71 71)⟩,Z2265,(R (R Z3311 u112 112) u120 120),Z4648⟩,⟨⟨Z1103,(R (R Z7322 u34 34) u98 98),Z1103,Z1103⟩,Z2585,Z3756,(R Z5066 u112 112)⟩⟩,⟨⟨⟨(R (R (R Z87 u68 68) u70 70) u98 98),(R (R (R Z6062 u34 34) u70 70) u98 98),(R (R (R Z87 u68 68) u70 70) u98 98),(R (R (R Z87 u68 68) u70 70) u98 98)⟩,⟨Z1470,(R (R Z7761 u34 34) u98 98),Z1470,Z1470⟩,(R u121 Z2934 121),Z4264⟩,⟨⟨Z618,(R (R (R Z6845 u34 34) u68 68) u98 98),Z618,Z618⟩,(R u121 Z2093 121),Z3181,(R Z4500 u120 120)⟩,⟨⟨(R u65 Z862 65),(R (R (R Z7128 u34 34) u71 71) u98 98),(R u65 Z862 65),(R u65 Z862 65)⟩,Z2345,Z3375,Z4686⟩,⟨⟨(R u88 Z1183 88),(R (R (R Z7401 u34 34) u80 80) u98 98),(R u88 Z1183 88),(R u88 Z1183 88)⟩,Z2626,Z3860,Z5127⟩⟩,⟨⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),(R (R (R Z6494 u34 34) u94 94) u98 98),(R (R (R Z324 u5 5) u8 8) u39 39),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,Z1511,(R u57 Z2955 57),Z4316⟩,⟨⟨Z678,(R Z6925 u70 70),Z678,Z678⟩,(R Z2168 u98 98),Z3240,(R Z4538 u120 120)⟩,⟨⟨Z931,Z7187,Z931,Z931⟩,(R (R Z2406 u39 39) u45 45),Z3447,Z4726⟩,⟨⟨(R u121 (R u91 Z1295 91) 121),(R (R Z7491 u34 34) u98 98),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,Z2660,Z4060,Z5259⟩⟩,⟨⟨⟨Z501,(R (R Z6556 u34 34) u98 98),Z501,Z501⟩,(R u91 Z1590 91),(R u121 (R u91 Z3029 91) 121),Z4376⟩,⟨⟨(R (R Z719 u70 70) u80 80),(R Z6952 u70 70),(R (R Z719 u70 70) u80 80),(R (R Z719 u70 70) u80 80)⟩,Z2224,Z3273,Z4610⟩,⟨⟨(R u88 Z1026 88),(R (R Z7251 u34 34) u98 98),(R u88 Z1026 88),(R u88 Z1026 88)⟩,Z2454,Z3572,Z5009⟩,⟨⟨(R u91 Z1382 91),(R (R Z7593 u34 34) u98 98),(R u91 Z1382 91),(R u91 Z1382 91)⟩,Z2768,Z4116,(R Z5491 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5578,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u91 Z1388 91),(R (R (R Z7690 u34 34) u94 94) u98 98),(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R (R (R Z2803 u102 102) u117 117) u120 120),Z4144⟩,⟨⟨Z509,(R (R Z6564 u34 34) u98 98),Z509,Z509⟩,(R u91 Z1598 91),Z3074,(R Z4408 u120 120)⟩,⟨⟨Z726,(R (R (R (R Z6982 u34 34) u70 70) u94 94) u98 98),Z726,Z726⟩,Z2233,Z3278,Z4620⟩,⟨⟨(R (R Z1067 u5 5) u53 53),(R (R Z7256 u34 34) u98 98),(R (R Z1067 u5 5) u53 53),(R (R Z1067 u5 5) u53 53)⟩,(R u121 Z2523 121),Z3642,Z5033⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5847 u112 112) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z1423 91),(R (R Z7750 u34 34) u98 98),(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2870,Z4202⟩,⟨⟨Z582,(R (R Z6786 u68 68) u80 80),Z582,Z582⟩,(R u104 (R u100 Z1849 100) 104),(R u121 Z3132 121),Z4460⟩,⟨⟨Z784,(R Z7029 u70 70),Z784,Z784⟩,(R u101 Z2310 101),Z3326,(R (R Z4660 u112 112) u120 120)⟩,⟨⟨Z1115,(R (R Z7355 u34 34) u98 98),Z1115,Z1115⟩,(R Z2593 u98 98),Z3784,(R Z5084 u120 120)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z6132 u34 34) u71 71) u98 98),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1498 u94 94),(R (R Z7767 u34 34) u98 98),(R Z1498 u94 94),(R Z1498 u94 94)⟩,(R u121 Z2943 121),(R Z4286 u112 112)⟩,⟨⟨Z666,(R Z6901 u70 70),Z666,Z666⟩,Z2130,Z3196,Z4510⟩,⟨⟨Z896,(R (R (R Z7134 u34 34) u71 71) u98 98),Z896,Z896⟩,(R (R Z2376 u102 102) u112 112),Z3386,Z4702⟩,⟨⟨(R u88 Z1232 88),(R (R Z7438 u80 80) u94 94),(R u88 Z1232 88),(R u88 Z1232 88)⟩,Z2644,Z3868,Z5146⟩⟩,⟨⟨⟨(R u65 Z450 65),(R (R Z6541 u34 34) u98 98),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1517,(R u121 Z2976 121),Z4336⟩,⟨⟨Z683,(R Z6931 u70 70),Z683,Z683⟩,Z2188,Z3259,Z4548⟩,⟨⟨(R u27 Z941 27),(R (R Z7205 u34 34) u98 98),(R u27 Z941 27),(R u27 Z941 27)⟩,(R (R Z2429 u103 103) u112 112),Z3508,Z4910⟩,⟨⟨Z1330,(R (R Z7525 u34 34) u98 98),Z1330,Z1330⟩,(R u100 Z2681 100),Z4090,(R Z5320 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5618 u112 112),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u91 Z1393 91),(R (R (R Z7694 u34 34) u94 94) u98 98),(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2813,Z4158⟩,⟨⟨(R u27 Z518 27),(R (R (R (R Z6721 u34 34) u68 68) u70 70) u98 98),(R u27 Z518 27),(R u27 Z518 27)⟩,(R u88 Z1650 88),Z3089,Z4424⟩,⟨⟨Z739,(R (R (R Z6995 u34 34) u70 70) u98 98),Z739,Z739⟩,Z2242,Z3282,Z4632⟩,⟨⟨(R Z1091 u117 117),Z7287,(R Z1091 u117 117),(R Z1091 u117 117)⟩,Z2554,Z3651,(R Z5043 u120 120)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5870 u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u91 Z1427 91),(R (R Z7754 u34 34) u98 98),(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R u57 Z2916 57),Z4224⟩,⟨⟨Z590,(R (R (R (R Z6829 u34 34) u68 68) u94 94) u98 98),Z590,Z590⟩,(R u101 Z1898 101),(R u121 Z3144 121),Z4470⟩,⟨⟨Z793,(R Z7061 u71 71),Z793,Z793⟩,(R u101 Z2317 101),Z3341,(R Z4668 u112 112)⟩,⟨⟨(R u88 Z1134 88),(R (R Z7359 u34 34) u98 98),(R u88 Z1134 88),(R u88 Z1134 88)⟩,Z2600,Z3828,Z5091⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),(R (R Z6256 u34 34) u98 98),(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,Z1503,(R u57 Z2947 57),(R Z4298 u120 120)⟩,⟨⟨Z671,(R Z6910 u70 70),Z671,Z671⟩,Z2150,(R Z3207 u94 94),Z4522⟩,⟨⟨Z920,(R Z7173 u80 80),Z920,Z920⟩,(R (R Z2381 u102 102) u112 112),Z3415,(R Z4712 u120 120)⟩,⟨⟨(R u88 (R u72 Z1241 72) 88),(R (R (R Z7447 u34 34) u80 80) u98 98),(R u88 (R u72 Z1241 72) 88),(R u88 (R u72 Z1241 72) 88)⟩,Z2648,Z3879,(R Z5183 u120 120)⟩⟩,⟨⟨⟨Z475,(R (R Z6545 u34 34) u98 98),Z475,Z475⟩,(R u27 Z1566 27),(R u121 Z2980 121),Z4352⟩,⟨⟨Z687,(R (R Z6939 u70 70) u80 80),Z687,Z687⟩,Z2207,Z3266,(R Z4594 u112 112)⟩,⟨⟨(R u91 Z980 91),(R (R Z7217 u34 34) u98 98),(R u91 Z980 91),(R u91 Z980 91)⟩,Z2436,Z3519,(R Z4945 u112 112)⟩,⟨⟨(R Z1356 u94 94),(R (R Z7529 u34 34) u98 98),(R Z1356 u94 94),(R Z1356 u94 94)⟩,Z2688,Z4100,Z5432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5732 u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u27 Z1397 27),(R (R Z7735 u34 34) u98 98),(R u27 Z1397 27),(R u27 Z1397 27)⟩,(R (R Z2830 u39 39) u53 53),(R Z4174 u120 120)⟩,⟨⟨(R u91 Z548 91),(R (R Z6727 u68 68) u70 70),(R u91 Z548 91),(R u91 Z548 91)⟩,(R u101 (R u65 Z1704 65) 101),Z3095,Z4440⟩,⟨⟨(R Z773 u80 80),(R (R (R Z6999 u34 34) u70 70) u98 98),(R Z773 u80 80),(R Z773 u80 80)⟩,(R u100 Z2258 100),Z3294,Z4640⟩,⟨⟨Z1100,(R Z7301 u80 80),Z1100,Z1100⟩,Z2578,Z3716,Z5062⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z6036 u70 70),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1455,(R (R Z7758 u34 34) u98 98),Z1455,Z1455⟩,(R u121 Z2931 121),Z4252⟩,⟨⟨(R (R Z613 u68 68) u80 80),(R (R (R Z6842 u34 34) u68 68) u98 98),(R (R Z613 u68 68) u80 80),(R (R Z613 u68 68) u80 80)⟩,(R u38 (R u37 Z1914 37) 38),Z3178,(R Z4488 u112 112)⟩,⟨⟨(R Z801 u8 8),(R Z7094 u71 71),(R Z801 u8 8),(R Z801 u8 8)⟩,Z2329,Z3355,(R Z4678 u120 120)⟩,⟨⟨Z1167,Z7378,Z1167,Z1167⟩,Z2613,Z3835,Z5115⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u8 8),(R (R Z6364 u34 34) u98 98),(R (R Z268 u5 5) u8 8),(R (R Z268 u5 5) u8 8)⟩,Z1507,(R u57 Z2952 57),Z4306⟩,⟨⟨Z675,(R (R Z6917 u70 70) u80 80),Z675,Z675⟩,(R Z2164 u98 98),Z3219,Z4530⟩,⟨⟨Z927,Z7184,Z927,Z927⟩,Z2392,Z3441,(R Z4720 u120 120)⟩,⟨⟨(R u57 (R u27 Z1267 27) 57),(R (R (R Z7451 u34 34) u80 80) u98 98),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,Z2654,Z4050,Z5190⟩⟩,⟨⟨⟨Z488,(R (R Z6552 u34 34) u98 98),Z488,Z488⟩,(R u91 Z1584 91),(R u57 (R u27 Z3012 27) 57),Z4364⟩,⟨⟨Z691,(R (R Z6948 u70 70) u94 94),Z691,Z691⟩,Z2220,Z3270,Z4604⟩,⟨⟨Z1005,(R Z7245 u94 94),Z1005,Z1005⟩,Z2445,Z3568,(R Z4995 u112 112)⟩,⟨⟨(R u91 Z1379 91),(R (R Z7590 u34 34) u98 98),(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2753,Z4110,(R Z5474 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5789 u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u27 Z1402 27),(R (R Z7739 u34 34) u98 98),(R u27 Z1402 27),(R u27 Z1402 27)⟩,(R (R (R Z2856 u103 103) u117 117) u120 120),Z4182⟩,⟨⟨Z565,(R (R (R Z6754 u34 34) u68 68) u98 98),Z565,Z565⟩,(R u100 Z1799 100),Z3102,Z4452⟩,⟨⟨Z778,(R Z7017 u70 70),Z778,Z778⟩,(R u100 Z2269 100),(R Z3312 u120 120),(R Z4650 u112 112)⟩,⟨⟨Z1104,Z7325,Z1104,Z1104⟩,(R Z2588 u98 98),Z3757,(R Z5069 u120 120)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z6064 u34 34) u70 70) u98 98),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1487,(R (R Z7763 u34 34) u98 98),Z1487,Z1487⟩,(R u121 Z2939 121),Z4268⟩,⟨⟨Z621,(R (R (R Z6846 u34 34) u68 68) u98 98),Z621,Z621⟩,(R u121 Z2096 121),Z3186,Z4502⟩,⟨⟨(R u65 Z875 65),(R (R (R Z7130 u34 34) u71 71) u98 98),(R u65 Z875 65),(R u65 Z875 65)⟩,Z2348,Z3378,Z4688⟩,⟨⟨(R Z1200 u71 71),(R (R (R Z7413 u34 34) u80 80) u98 98),(R Z1200 u71 71),(R Z1200 u71 71)⟩,Z2632,Z3861,Z5136⟩⟩,⟨⟨⟨(R (R Z326 u5 5) u39 39),(R (R (R Z6496 u34 34) u94 94) u98 98),(R (R Z326 u5 5) u39 39),(R (R Z326 u5 5) u39 39)⟩,Z1512,(R u57 Z2956 57),Z4320⟩,⟨⟨Z679,(R Z6926 u70 70),Z679,Z679⟩,(R Z2169 u98 98),Z3245,(R Z4540 u120 120)⟩,⟨⟨Z932,(R (R Z7191 u80 80) u94 94),Z932,Z932⟩,(R (R Z2408 u39 39) u45 45),Z3469,Z4728⟩,⟨⟨(R u121 (R u91 Z1296 91) 121),(R (R (R Z7512 u34 34) u94 94) u98 98),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,Z2662,Z4072,(R Z5261 u112 112)⟩⟩,⟨⟨⟨Z504,(R (R Z6558 u34 34) u98 98),Z504,Z504⟩,(R u91 Z1591 91),(R u121 (R u91 Z3038 91) 121),Z4380⟩,⟨⟨(R (R (R Z721 u70 70) u80 80) u94 94),(R Z6954 u70 70),(R (R (R Z721 u70 70) u80 80) u94 94),(R (R (R Z721 u70 70) u80 80) u94 94)⟩,Z2226,Z3274,Z4612⟩,⟨⟨(R u88 Z1028 88),(R (R Z7252 u34 34) u98 98),(R u88 Z1028 88),(R u88 Z1028 88)⟩,(R Z2456 u40 40),Z3574,Z5021⟩,⟨⟨(R u91 Z1383 91),(R (R Z7594 u34 34) u98 98),(R u91 Z1383 91),(R u91 Z1383 91)⟩,Z2771,Z4122,(R Z5492 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5580,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u91 Z1389 91),(R (R (R Z7691 u34 34) u94 94) u98 98),(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R (R Z2805 u102 102) u120 120),Z4148⟩,⟨⟨Z510,(R (R Z6566 u34 34) u98 98),Z510,Z510⟩,Z1606,Z3075,Z4412⟩,⟨⟨Z728,(R (R Z6986 u70 70) u94 94),Z728,Z728⟩,Z2235,Z3279,(R Z4622 u112 112)⟩,⟨⟨(R (R Z1068 u5 5) u53 53),Z7279,(R (R Z1068 u5 5) u53 53),(R (R Z1068 u5 5) u53 53)⟩,(R u121 Z2529 121),Z3644,(R Z5036 u112 112)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5848 u112 112) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z1424 91),(R (R Z7751 u34 34) u98 98),(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R (R Z2883 u24 24) u40 40),Z4206⟩,⟨⟨Z583,(R (R (R Z6796 u34 34) u68 68) u98 98),Z583,Z583⟩,(R u104 (R u100 Z1850 100) 104),(R u121 Z3137 121),Z4462⟩,⟨⟨Z787,(R Z7049 u71 71),Z787,Z787⟩,(R u101 Z2311 101),Z3331,(R Z4662 u112 112)⟩,⟨⟨(R u88 Z1122 88),(R (R Z7356 u34 34) u98 98),(R u88 Z1122 88),(R u88 Z1122 88)⟩,Z2594,Z3787,Z5085⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u71 71),(R (R Z6194 u34 34) u98 98),(R (R Z139 u68 68) u71 71),(R (R Z139 u68 68) u71 71)⟩,⟨Z1499,(R (R Z7768 u34 34) u98 98),Z1499,Z1499⟩,(R u121 Z2944 121),(R Z4288 u112 112)⟩,⟨⟨Z668,(R (R Z6902 u70 70) u80 80),Z668,Z668⟩,(R Z2138 u34 34),Z3198,Z4512⟩,⟨⟨Z898,(R (R (R Z7135 u34 34) u71 71) u98 98),Z898,Z898⟩,(R (R Z2377 u102 102) u112 112),Z3388,Z4704⟩,⟨⟨(R u88 (R u72 Z1233 72) 88),(R (R Z7439 u80 80) u94 94),(R u88 (R u72 Z1233 72) 88),(R u88 (R u72 Z1233 72) 88)⟩,Z2645,Z3873,(R (R Z5174 u112 112) u120 120)⟩⟩,⟨⟨⟨Z459,(R (R Z6542 u34 34) u98 98),Z459,Z459⟩,Z1518,(R u121 Z2977 121),(R Z4342 u112 112)⟩,⟨⟨Z684,(R (R (R Z6935 u70 70) u80 80) u94 94),Z684,Z684⟩,Z2193,Z3260,Z4550⟩,⟨⟨(R u27 Z945 27),Z7209,(R u27 Z945 27),(R u27 Z945 27)⟩,(R (R Z2430 u103 103) u112 112),Z3512,Z4912⟩,⟨⟨Z1331,(R (R Z7526 u34 34) u98 98),Z1331,Z1331⟩,Z2682,Z4092,(R Z5366 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5635 u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1394,(R (R (R Z7695 u34 34) u94 94) u98 98),Z1394,Z1394⟩,Z2815,(R Z4162 u112 112)⟩,⟨⟨(R u27 Z522 27),(R (R Z6722 u68 68) u70 70),(R u27 Z522 27),(R u27 Z522 27)⟩,(R (R Z1655 u80 80) u94 94),Z3090,Z4426⟩,⟨⟨Z766,(R (R (R Z6996 u34 34) u70 70) u98 98),Z766,Z766⟩,(R Z2249 u36 36),Z3283,(R Z4634 u120 120)⟩,⟨⟨(R Z1093 u117 117),(R (R Z7296 u80 80) u94 94),(R Z1093 u117 117),(R Z1093 u117 117)⟩,(R Z2562 u34 34),Z3707,(R Z5051 u120 120)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z5990 u34 34) u68 68) u98 98),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u91 Z1429 91),(R (R Z7755 u34 34) u98 98),(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R u57 Z2924 57),(R Z4226 u112 112)⟩,⟨⟨Z595,(R (R Z6832 u68 68) u94 94),Z595,Z595⟩,(R u101 Z1902 101),(R Z3155 u117 117),Z4472⟩,⟨⟨Z796,(R (R (R (R Z7072 u34 34) u71 71) u80 80) u98 98),Z796,Z796⟩,(R u101 Z2320 101),Z3351,(R Z4670 u112 112)⟩,⟨⟨(R (R Z1146 u70 70) u94 94),(R (R Z7360 u34 34) u98 98),(R (R Z1146 u70 70) u94 94),(R (R Z1146 u70 70) u94 94)⟩,Z2601,Z3829,Z5093⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R (R (R Z6310 u34 34) u80 80) u98 98),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,Z1504,(R u57 Z2949 57),(R Z4300 u120 120)⟩,⟨⟨Z672,(R Z6911 u70 70),Z672,Z672⟩,Z2155,(R Z3208 u94 94),Z4524⟩,⟨⟨Z922,(R Z7177 u94 94),Z922,Z922⟩,Z2382,Z3432,(R Z4714 u120 120)⟩,⟨⟨(R u88 (R u72 Z1244 72) 88),(R (R (R Z7448 u34 34) u80 80) u98 98),(R u88 (R u72 Z1244 72) 88),(R u88 (R u72 Z1244 72) 88)⟩,Z2649,Z3880,Z5184⟩⟩,⟨⟨⟨Z478,(R (R Z6546 u34 34) u98 98),Z478,Z478⟩,(R u27 Z1570 27),(R u121 Z2981 121),(R Z4354 u120 120)⟩,⟨⟨Z688,(R (R Z6940 u70 70) u80 80),Z688,Z688⟩,Z2214,Z3267,(R Z4596 u112 112)⟩,⟨⟨Z985,Z7221,Z985,Z985⟩,Z2438,Z3524,(R Z4959 u112 112)⟩,⟨⟨(R Z1358 u94 94),(R (R Z7530 u34 34) u98 98),(R Z1358 u94 94),(R Z1358 u94 94)⟩,(R u100 Z2689 100),Z4104,(R Z5436 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5734 u112 112) u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u27 Z1398 27),(R (R Z7736 u34 34) u98 98),(R u27 Z1398 27),(R u27 Z1398 27)⟩,Z2850,(R Z4176 u120 120)⟩,⟨⟨(R u91 Z550 91),(R (R Z6730 u68 68) u70 70),(R u91 Z550 91),(R u91 Z550 91)⟩,Z1765,Z3099,(R Z4442 u112 112)⟩,⟨⟨(R (R Z774 u71 71) u80 80),(R (R (R Z7000 u34 34) u70 70) u98 98),(R (R Z774 u71 71) u80 80),(R (R Z774 u71 71) u80 80)⟩,(R u100 Z2263 100),Z3297,Z4642⟩,⟨⟨Z1101,(R Z7302 u80 80),Z1101,Z1101⟩,Z2580,Z3729,Z5064⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z6038 u70 70),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1461,(R (R Z7759 u34 34) u98 98),Z1461,Z1461⟩,(R u121 Z2932 121),Z4256⟩,⟨⟨(R (R Z616 u68 68) u80 80),(R (R (R Z6843 u34 34) u68 68) u98 98),(R (R Z616 u68 68) u80 80),(R (R Z616 u68 68) u80 80)⟩,(R u38 (R u37 Z1915 37) 38),Z3179,Z4496⟩,⟨⟨(R Z803 u8 8),(R (R (R Z7097 u34 34) u71 71) u98 98),(R Z803 u8 8),(R Z803 u8 8)⟩,Z2341,Z3372,(R Z4680 u120 120)⟩,⟨⟨(R u88 Z1176 88),Z7383,(R u88 Z1176 88),(R u88 Z1176 88)⟩,Z2616,Z3854,Z5116⟩⟩,⟨⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),(R (R Z6410 u34 34) u98 98),(R (R (R Z322 u5 5) u8 8) u39 39),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,Z1508,(R u57 Z2953 57),Z4308⟩,⟨⟨Z676,(R (R Z6921 u70 70) u94 94),Z676,Z676⟩,(R Z2165 u98 98),Z3233,Z4532⟩,⟨⟨Z929,Z7185,Z929,Z929⟩,Z2401,Z3443,Z4722⟩,⟨⟨(R u121 (R u91 Z1284 91) 121),(R (R (R Z7452 u34 34) u80 80) u98 98),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,Z2656,Z4052,Z5236⟩⟩,⟨⟨⟨Z497,(R (R Z6553 u34 34) u98 98),Z497,Z497⟩,(R u91 Z1585 91),(R u57 (R u27 Z3014 27) 57),Z4368⟩,⟨⟨Z704,(R (R (R Z6949 u34 34) u70 70) u98 98),Z704,Z704⟩,Z2222,Z3271,(R Z4606 u120 120)⟩,⟨⟨(R Z1011 u24 24),(R (R Z7248 u34 34) u98 98),(R Z1011 u24 24),(R Z1011 u24 24)⟩,Z2448,Z3569,Z5003⟩,⟨⟨(R u91 Z1380 91),(R (R Z7591 u34 34) u98 98),(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2764,Z4112,Z5479⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5793,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u27 Z1403 27),(R (R Z7740 u34 34) u98 98),(R u27 Z1403 27),(R u27 Z1403 27)⟩,Z2860,Z4184⟩,⟨⟨Z576,(R (R (R Z6769 u34 34) u68 68) u98 98),Z576,Z576⟩,(R u100 Z1800 100),Z3103,(R Z4454 u120 120)⟩,⟨⟨Z780,(R Z7018 u70 70),Z780,Z780⟩,(R Z2272 u112 112),(R (R Z3314 u112 112) u120 120),(R Z4652 u112 112)⟩,⟨⟨Z1105,(R (R (R Z7343 u34 34) u94 94) u98 98),Z1105,Z1105⟩,(R Z2590 u98 98),Z3761,Z5070⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z6080 u70 70),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1494 u94 94),(R (R Z7764 u34 34) u98 98),(R Z1494 u94 94),(R Z1494 u94 94)⟩,(R u121 Z2940 121),Z4270⟩,⟨⟨(R Z639 u5 5),(R (R (R Z6847 u34 34) u68 68) u98 98),(R Z639 u5 5),(R Z639 u5 5)⟩,(R u121 Z2102 121),Z3187,Z4504⟩,⟨⟨Z878,(R (R (R Z7131 u34 34) u71 71) u98 98),Z878,Z878⟩,Z2361,Z3382,Z4692⟩,⟨⟨(R u88 Z1228 88),(R Z7416 u80 80),(R u88 Z1228 88),(R u88 Z1228 88)⟩,Z2639,Z3862,(R Z5141 u112 112)⟩⟩,⟨⟨⟨(R u1 Z411 1),(R (R Z6533 u34 34) u98 98),(R u1 Z411 1),(R u1 Z411 1)⟩,Z1513,(R u121 Z2973 121),Z4322⟩,⟨⟨Z680,(R Z6927 u70 70),Z680,Z680⟩,Z2170,Z3251,Z4542⟩,⟨⟨Z933,(R (R (R Z7192 u34 34) u80 80) u98 98),Z933,Z933⟩,Z2420,Z3470,Z4730⟩,⟨⟨Z1307,(R Z7516 u94 94),Z1307,Z1307⟩,Z2665,Z4074,Z5266⟩⟩,⟨⟨⟨Z506,(R (R Z6560 u34 34) u98 98),Z506,Z506⟩,(R u91 Z1592 91),(R u121 (R u91 Z3040 91) 121),Z4386⟩,⟨⟨(R (R Z722 u70 70) u94 94),(R (R (R Z6961 u34 34) u70 70) u98 98),(R (R Z722 u70 70) u94 94),(R (R Z722 u70 70) u94 94)⟩,Z2227,Z3275,Z4614⟩,⟨⟨Z1044,(R (R Z7253 u34 34) u98 98),Z1044,Z1044⟩,Z2488,Z3589,(R Z5022 u112 112)⟩,⟨⟨(R u91 Z1384 91),(R (R Z7595 u34 34) u98 98),(R u91 Z1384 91),(R u91 Z1384 91)⟩,Z2797,Z4138,(R Z5493 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z5587,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z1391 91),(R (R (R Z7692 u34 34) u94 94) u98 98),(R u91 Z1391 91),(R u91 Z1391 91)⟩,Z2806,Z4154⟩,⟨⟨Z511,(R (R Z6568 u34 34) u98 98),Z511,Z511⟩,Z1622,Z3076,Z4416⟩,⟨⟨Z732,(R (R (R Z6992 u34 34) u70 70) u98 98),Z732,Z732⟩,Z2236,Z3280,(R Z4624 u112 112)⟩,⟨⟨Z1070,Z7283,Z1070,Z1070⟩,Z2541,Z3645,(R (R Z5038 u112 112) u120 120)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5849 u112 112) u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u91 Z1425 91),(R (R Z7752 u34 34) u98 98),(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R (R Z2884 u24 24) u40 40),Z4210⟩,⟨⟨Z588,(R (R (R Z6808 u34 34) u68 68) u98 98),Z588,Z588⟩,(R u104 (R u100 Z1861 100) 104),(R u121 Z3138 121),Z4464⟩,⟨⟨Z789,(R Z7052 u71 71),Z789,Z789⟩,(R u101 Z2313 101),Z3337,(R Z4664 u112 112)⟩,⟨⟨(R u88 Z1125 88),(R (R Z7357 u34 34) u98 98),(R u88 Z1125 88),(R u88 Z1125 88)⟩,Z2595,Z3823,Z5089⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R (R Z6196 u34 34) u98 98),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,Z1501,(R u121 Z2945 121),Z4292⟩,⟨⟨Z669,(R (R Z6906 u70 70) u94 94),Z669,Z669⟩,Z2140,Z3201,Z4518⟩,⟨⟨Z901,(R (R (R Z7136 u34 34) u71 71) u98 98),Z901,Z901⟩,(R (R Z2379 u102 102) u112 112),Z3390,Z4708⟩,⟨⟨(R u88 (R u72 Z1235 72) 88),(R (R (R Z7444 u34 34) u80 80) u98 98),(R u88 (R u72 Z1235 72) 88),(R u88 (R u72 Z1235 72) 88)⟩,Z2646,Z3875,(R Z5175 u112 112)⟩⟩,⟨⟨⟨Z471,(R (R Z6543 u34 34) u98 98),Z471,Z471⟩,(R u27 Z1554 27),(R u121 Z2978 121),(R Z4344 u112 112)⟩,⟨⟨Z685,(R (R (R (R Z6936 u34 34) u70 70) u80 80) u98 98),Z685,Z685⟩,Z2194,Z3262,Z4552⟩,⟨⟨(R u91 Z971 91),Z7211,(R u91 Z971 91),(R u91 Z971 91)⟩,(R (R Z2432 u103 103) u112 112),Z3515,(R Z4914 u112 112)⟩,⟨⟨Z1347,(R (R Z7527 u34 34) u98 98),Z1347,Z1347⟩,(R u100 Z2683 100),(R Z4094 u112 112),(R Z5424 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5718 u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u27 Z1395 27),(R (R (R Z7696 u34 34) u94 94) u98 98),(R u27 Z1395 27),(R u27 Z1395 27)⟩,Z2824,(R Z4164 u112 112)⟩,⟨⟨(R u91 Z541 91),(R (R Z6724 u68 68) u70 70),(R u91 Z541 91),(R u91 Z541 91)⟩,(R u101 (R u65 Z1698 65) 101),Z3092,Z4428⟩,⟨⟨(R (R Z771 u71 71) u80 80),(R (R (R Z6997 u34 34) u70 70) u98 98),(R (R Z771 u71 71) u80 80),(R (R Z771 u71 71) u80 80)⟩,Z2253,Z3284,(R Z4636 u120 120)⟩,⟨⟨(R Z1094 u117 117),(R (R (R Z7297 u34 34) u80 80) u98 98),(R Z1094 u117 117),(R Z1094 u117 117)⟩,Z2568,Z3708,(R Z5053 u120 120)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z5992 u34 34) u68 68) u98 98),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u91 Z1430 91),(R (R Z7756 u34 34) u98 98),(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R u57 Z2925 57),(R Z4228 u112 112)⟩,⟨⟨Z607,(R (R (R Z6839 u34 34) u68 68) u98 98),Z607,Z607⟩,(R (R (R (R u101 Z1904 101) u102 102) u103 103) u117 117),Z3172,Z4478⟩,⟨⟨(R Z798 u8 8),(R (R Z7075 u71 71) u80 80),(R Z798 u8 8),(R Z798 u8 8)⟩,(R u101 Z2322 101),Z3352,(R Z4672 u112 112)⟩,⟨⟨Z1148,(R (R Z7361 u34 34) u98 98),Z1148,Z1148⟩,Z2604,Z3830,(R Z5095 u112 112)⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),(R (R (R Z6312 u34 34) u80 80) u98 98),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,Z1505,(R u57 Z2950 57),Z4302⟩,⟨⟨Z673,(R Z6914 u70 70),Z673,Z673⟩,Z2156,(R Z3210 u94 94),(R Z4526 u112 112)⟩,⟨⟨Z924,(R (R Z7178 u34 34) u98 98),Z924,Z924⟩,Z2388,Z3433,(R Z4716 u120 120)⟩,⟨⟨(R (R u88 Z1249 88) u120 120),(R (R (R Z7449 u34 34) u80 80) u98 98),(R (R u88 Z1249 88) u120 120),(R (R u88 Z1249 88) u120 120)⟩,Z2651,Z3881,(R Z5187 u120 120)⟩⟩,⟨⟨⟨Z480,(R (R Z6548 u34 34) u98 98),Z480,Z480⟩,(R u27 Z1571 27),(R u121 Z2982 121),(R Z4356 u120 120)⟩,⟨⟨Z689,(R (R Z6942 u70 70) u80 80),Z689,Z689⟩,Z2217,Z3268,Z4600⟩,⟨⟨Z989,Z7223,Z989,Z989⟩,Z2439,Z3563,(R Z4972 u112 112)⟩,⟨⟨(R u27 Z1377 27),(R (R (R Z7578 u34 34) u94 94) u98 98),(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R u100 Z2693 100),(R Z4106 u120 120),Z5443⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5735 u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u27 Z1399 27),(R (R Z7737 u34 34) u98 98),(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R (R (R Z2853 u103 103) u117 117) u120 120),Z4178⟩,⟨⟨(R u91 Z555 91),(R (R (R (R Z6738 u34 34) u68 68) u71 71) u98 98),(R u91 Z555 91),(R u91 Z555 91)⟩,(R (R (R Z1787 u33 33) u36 36) u39 39),Z3100,(R Z4444 u112 112)⟩,⟨⟨(R (R Z775 u71 71) u80 80),(R Z7002 u70 70),(R (R Z775 u71 71) u80 80),(R (R Z775 u71 71) u80 80)⟩,(R u100 Z2264 100),Z3303,Z4644⟩,⟨⟨Z1102,(R Z7309 u94 94),Z1102,Z1102⟩,Z2582,Z3754,Z5065⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z6060 u70 70) u94 94),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1467,(R (R Z7760 u34 34) u98 98),Z1467,Z1467⟩,(R u121 Z2933 121),Z4260⟩,⟨⟨(R (R Z617 u68 68) u80 80),(R (R (R Z6844 u34 34) u68 68) u98 98),(R (R Z617 u68 68) u80 80),(R (R Z617 u68 68) u80 80)⟩,(R u57 Z2067 57),Z3180,(R Z4498 u120 120)⟩,⟨⟨(R u1 Z836 1),(R (R (R (R Z7118 u34 34) u71 71) u94 94) u98 98),(R u1 Z836 1),(R u1 Z836 1)⟩,Z2342,Z3373,Z4684⟩,⟨⟨(R u88 Z1178 88),Z7390,(R u88 Z1178 88),(R u88 Z1178 88)⟩,Z2621,Z3859,Z5125⟩⟩,⟨⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),(R (R Z6412 u34 34) u98 98),(R (R (R Z323 u5 5) u8 8) u39 39),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,Z1509,(R u57 Z2954 57),Z4312⟩,⟨⟨Z677,(R (R (R Z6922 u34 34) u70 70) u98 98),Z677,Z677⟩,(R Z2167 u98 98),Z3239,Z4536⟩,⟨⟨Z930,Z7186,Z930,Z930⟩,(R (R Z2404 u39 39) u45 45),Z3446,Z4724⟩,⟨⟨(R u121 (R u91 Z1293 91) 121),(R Z7469 u80 80),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,Z2658,Z4054,Z5247⟩⟩,⟨⟨⟨Z499,(R (R Z6554 u34 34) u98 98),Z499,Z499⟩,(R u91 Z1586 91),(R u57 (R u27 Z3015 27) 57),Z4372⟩,⟨⟨(R (R (R Z718 u70 70) u80 80) u94 94),(R Z6950 u70 70),(R (R (R Z718 u70 70) u80 80) u94 94),(R (R (R Z718 u70 70) u80 80) u94 94)⟩,Z2223,Z3272,(R Z4608 u120 120)⟩,⟨⟨(R u88 Z1016 88),(R (R Z7250 u34 34) u98 98),(R u88 Z1016 88),(R u88 Z1016 88)⟩,Z2451,Z3570,(R Z5005 u112 112)⟩,⟨⟨(R u91 Z1381 91),(R (R Z7592 u34 34) u98 98),(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2766,Z4114,(R Z5488 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5799 u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u91 Z1421 91),(R (R Z7748 u34 34) u98 98),(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2861,Z4188⟩,⟨⟨Z578,(R Z6772 u68 68),Z578,Z578⟩,(R u100 Z1801 100),Z3105,(R Z4456 u120 120)⟩,⟨⟨Z781,(R Z7021 u70 70),Z781,Z781⟩,(R u101 Z2304 101),(R (R Z3315 u112 112) u120 120),(R Z4656 u112 112)⟩,⟨⟨Z1112,(R Z7347 u94 94),Z1112,Z1112⟩,(R Z2591 u98 98),Z3763,Z5071⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z6082 u70 70),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1495 u94 94),(R (R Z7765 u34 34) u98 98),(R Z1495 u94 94),(R Z1495 u94 94)⟩,(R u121 Z2941 121),Z4272⟩,⟨⟨(R (R Z640 u5 5) u45 45),(R Z6869 u68 68),(R (R Z640 u5 5) u45 45),(R (R Z640 u5 5) u45 45)⟩,Z2112,Z3192,Z4506⟩,⟨⟨Z883,(R (R (R Z7132 u34 34) u71 71) u98 98),Z883,Z883⟩,Z2365,Z3384,(R Z4696 u120 120)⟩,⟨⟨(R u88 Z1229 88),(R Z7418 u80 80),(R u88 Z1229 88),(R u88 Z1229 88)⟩,Z2641,Z3864,(R Z5144 u120 120)⟩⟩,⟨⟨⟨(R u65 Z437 65),(R (R Z6534 u34 34) u98 98),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1514,(R u121 Z2974 121),Z4324⟩,⟨⟨Z681,(R Z6929 u70 70),Z681,Z681⟩,Z2175,Z3257,Z4544⟩,⟨⟨Z934,(R Z7196 u80 80),Z934,Z934⟩,Z2424,Z3472,Z4732⟩,⟨⟨Z1324,(R (R Z7522 u34 34) u98 98),Z1324,Z1324⟩,Z2675,Z4078,(R (R Z5294 u112 112) u120 120)⟩⟩,⟨⟨⟨Z507,(R (R Z6561 u34 34) u98 98),Z507,Z507⟩,(R u91 Z1596 91),(R u121 (R u91 Z3041 91) 121),Z4400⟩,⟨⟨(R (R (R Z723 u70 70) u80 80) u94 94),(R Z6964 u70 70),(R (R (R Z723 u70 70) u80 80) u94 94),(R (R (R Z723 u70 70) u80 80) u94 94)⟩,Z2229,Z3276,Z4616⟩,⟨⟨(R (R Z1065 u5 5) u53 53),(R (R Z7254 u34 34) u98 98),(R (R Z1065 u5 5) u53 53),(R (R Z1065 u5 5) u53 53)⟩,(R u57 Z2490 57),Z3613,Z5026⟩,⟨⟨(R u91 Z1385 91),(R (R Z7596 u34 34) u98 98),(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R (R (R Z2800 u102 102) u117 117) u120 120),Z4140,(R Z5535 u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17340 ok17340)
