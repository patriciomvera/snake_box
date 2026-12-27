import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s27500 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326221) (lf 57349) (lf 57349)) (node (lf 53330676293661) (lf 9150395794262824747036) (lf 53330676293661) (lf 53330676293661)) (node (lf 1581121) (lf 9372081032898448162936) (lf 1581121) (lf 1581121)) (node (lf 57731273498697) (lf 122058944790596) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 11611119757) (lf 3178821) (lf 11611119757) (lf 11611119757)) (node (lf 11745419399) (lf 9150422816960100646942) (lf 11745419399) (lf 11745419399)) (node (lf 876635) (lf 1146892) (lf 876635) (lf 876635)) (node (lf 1957999) (lf 120959567364166) (lf 1957999) (lf 1957999))) (node (node (lf 1237015) (lf 3408249) (lf 1237015) (lf 1237015)) (node (lf 11363716799950764670996) (lf 8265105209906579554348) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 118211661586583) (lf 84672327663636) (lf 118211661586583) (lf 118211661586583)) (lf 7852433461)) (node (node (lf 51129505521677) (lf 9297996766251510611992) (lf 51129505521677) (lf 51129505521677)) (node (lf 35738222026781) (lf 9298239979323086733370) (lf 35738222026781) (lf 35738222026781)) (node (lf 70925010214945) (lf 8117414153830718210074) (lf 70925010214945) (lf 70925010214945)) (lf 141304358887647))) (node (node (node (lf 872488965) (lf 3162395) (lf 872488965) (lf 872488965)) (node (lf 15100813465) (lf 9298023790048298139676) (lf 15100813465) (lf 15100813465)) (node (lf 1153027620231151800) (lf 120955406614536) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 132506789404901) (lf 1802332) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 10805682313) (lf 3260753) (lf 10805682313) (lf 10805682313)) (node (lf 128104447385737) (lf 8264952085320225423400) (lf 128104447385737) (lf 128104447385737)) (node (lf 5436465167) (lf 114358605185036) (lf 5436465167) (lf 5436465167)) (node (lf 1144046262788341934) (lf 130856648556636) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 31338296188937) (lf 1135030259721961539) (lf 31338296188937) (lf 31338296188937)) (node (lf 1396149973103722518) (lf 8412553062806469427246) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 1810525) (lf 108861583835156) (lf 1810525) (lf 1810525)) (lf 1693419988130267192)) (node (node (lf 103914654638229) (lf 9298194924635115274264) (lf 103914654638229) (lf 103914654638229)) (node (lf 68723570745373) (lf 9298185939426093072448) (lf 68723570745373) (lf 68723570745373)) (node (lf 7181475939) (lf 90170691190816) (lf 7181475939) (lf 7181475939)) (lf 70927023808625))) (node (node (node (lf 13221798021) (lf 3309861) (lf 13221798021) (lf 13221798021)) (node (lf 55528894341157) (lf 8412724189696705167388) (lf 55528894341157) (lf 55528894341157)) (node (lf 1630279) (lf 5682263784414951669772) (lf 1630279) (lf 1630279)) (node (lf 8855486620552901755048) (lf 130857722298476) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 10403111059) (lf 3342685) (lf 10403111059) (lf 10403111059)) (node (lf 1417261) (lf 8855446054063609479208) (lf 1417261) (lf 1417261)) (node (lf 1974481) (lf 6051198666989325418510) (lf 1974481) (lf 1974481)) (lf 132507192107217)) (node (node (lf 828750302635278472) (lf 6420178589958019465240) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 3825541145) (lf 7822284277342989189172) (lf 3825541145) (lf 3825541145)) (node (lf 15101305045) (lf 114359142055956) (lf 15101305045) (lf 15101305045)) (lf 8255135803)) (node (node (lf 34636696870927) (lf 7379454319987958022172) (lf 34636696870927) (lf 34636696870927)) (node (lf 106115557073053) (lf 8855464086054305038408) (lf 106115557073053) (lf 106115557073053)) (node (lf 128108474425541) (lf 114359947362336) (lf 128108474425541) (lf 128108474425541)) (lf 116061638510497148659695712))) (node (node (node (lf 13356032135) (lf 3359031) (lf 13356032135) (lf 13356032135)) (node (lf 6641602578041397330052) (lf 9298275991627431346204) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 57729796874311) (lf 8117261023746805940236) (lf 57729796874311) (lf 57729796874311)) (node (lf 68727060930661) (lf 9445669822222513602628) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 117108257235091) (lf 3539303) (lf 117108257235091) (lf 117108257235091)) (node (lf 4228243471) (lf 6862999537914772619308) (lf 4228243471) (lf 4228243471)) (node (lf 121510330785941) (lf 114358739402766) (lf 121510330785941) (lf 121510330785941)) (lf 2007267)) (node (node (lf 102265185853586) (lf 6862972505321892069400) (lf 102265185853586) (lf 102265185853586)) (node (lf 4094124059) (lf 9298023806540972556346) (lf 4094124059) (lf 4094124059)) (node (lf 140202699579551) (lf 8560009910810986151962) (lf 140202699579551) (lf 140202699579551)) (lf 141304224719085)) (node (node (lf 87421577519247) (lf 9371720694350722990108) (lf 87421577519247) (lf 87421577519247)) (node (lf 4362592287) (lf 9298185957018279116896) (lf 4362592287) (lf 4362592287)) (node (lf 61029808365639) (lf 120957285662756) (lf 61029808365639) (lf 61029808365639)) (lf 9482761497348356702400)))) (node (node (node (node (lf 155655) (lf 3260687) (lf 155655) (lf 155655)) (node (lf 106113677910173) (lf 7822257242551085383708) (lf 106113677910173) (lf 106113677910173)) (node (lf 96718788228421268288241696) (lf 9445363544462503018504) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 66527500755017) (lf 1622086) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1216014782356905990) (lf 3293509) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 1384489) (lf 8855337962174994251806) (lf 1384489) (lf 1384489)) (node (lf 1941713) (lf 129751768203276) (lf 1941713) (lf 1941713)) (node (lf 61030076833839) (lf 122059750096976) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 10671562903) (lf 3506553) (lf 10671562903) (lf 10671562903)) (node (lf 134702591025317) (lf 9298167914032467279916) (lf 134702591025317) (lf 134702591025317)) (node (lf 118211594469526) (lf 8117261028144852451348) (lf 118211594469526) (lf 118211594469526)) (lf 16712114357)) (node (node (lf 51131384569877) (lf 8855301930079440338968) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723570860085) (lf 8855337980866691924032) (lf 68723570860085) (lf 68723570860085)) (node (lf 123710025212065) (lf 108861986488346) (lf 123710025212065) (lf 123710025212065)) (lf 140204578824383))) (node (node (node (lf 1409392645) (lf 3375389) (lf 1409392645) (lf 1409392645)) (node (lf 1335331) (lf 8412616103305648078876) (lf 1335331) (lf 1335331)) (node (lf 565315) (lf 8560136001704948105224) (lf 565315) (lf 565315)) (node (lf 136904835915977) (lf 1949806) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 87970460827784) (lf 3391829) (lf 87970460827784) (lf 87970460827784)) (node (lf 1044928033423917192) (lf 9150422822457658785832) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 7449862223) (lf 9445669791436188024844) (lf 7449862223) (lf 7449862223)) (node (lf 70926084202605) (lf 140752387571806) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 10330428900450345598984) (lf 6641530511643681980440) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1564839) (lf 8855337970971087274030) (lf 1564839) (lf 1564839)) (node (lf 68725718605909) (lf 122055723565076) (lf 68725718605909) (lf 68725718605909)) (lf 141303956185273)) (node (node (lf 103914386137229) (lf 9372062965723380514840) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115557187765) (lf 9298276011418640646208) (lf 106115557187765) (lf 106115557187765)) (node (lf 126459139874978) (lf 114359947362336) (lf 126459139874978) (lf 126459139874978)) (lf 70927023743041))) (node (node (node (lf 4764803079) (lf 3522857) (lf 4764803079) (lf 4764803079)) (node (lf 125905424130211) (lf 9298167905236374257692) (lf 125905424130211) (lf 125905424130211)) (node (lf 98531217785703672605851654) (lf 7231790286609372577804) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7449976939) (lf 114361826410556) (lf 7449976939) (lf 7449976939))) (node (node (lf 1220629) (lf 3440993) (lf 1220629) (lf 1220629)) (node (lf 7315365933) (lf 8486529186987256873000) (lf 7315365933) (lf 7315365933)) (node (lf 5839167571) (lf 84671925010446) (lf 5839167571) (lf 5839167571)) (lf 141303419347177)) (node (node (lf 32437673631771) (lf 7822131139562495524888) (lf 32437673631771) (lf 32437673631771)) (node (lf 12416622761) (lf 7822320306140008218676) (lf 12416622761) (lf 12416622761)) (node (lf 69825498701915) (lf 9445669795834234535956) (lf 69825498701915) (lf 69825498701915)) (lf 139654890217658)) (node (node (lf 86440483642843358226989070) (lf 8486258964412544385052) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 139100905971885) (lf 9150666034429723279432) (lf 139100905971885) (lf 139100905971885)) (node (lf 130307766132901) (lf 120957017227296) (lf 130307766132901) (lf 130307766132901)) (lf 141304359002305))) (node (node (node (lf 9740205152082650513412) (lf 3359035) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 8412526040113556504708) (lf 8264898036627138740254) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535120437257) (lf 9445426597056309575692) (lf 44535120437257) (lf 44535120437257)) (node (lf 13429788193594314407980) (lf 130855037943876) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 99516339658901) (lf 3285391) (lf 99516339658901) (lf 99516339658901)) (node (lf 61027123585039) (lf 9297969755648862617644) (lf 61027123585039) (lf 61027123585039)) (node (lf 134704470204565) (lf 127552879132686) (lf 134704470204565) (lf 134704470204565)) (lf 1859795)) (node (node (lf 33537319477275) (lf 6862999526919656341528) (lf 33537319477275) (lf 33537319477275)) (node (lf 105016045559963) (lf 8412670162993851039802) (lf 105016045559963) (lf 105016045559963)) (node (lf 1144037465621446814) (lf 8707601877799440515098) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 139104664527037)) (node (node (lf 122608365592719) (lf 8264925057125391384604) (lf 122608365592719) (lf 122608365592719)) (node (lf 8523341855) (lf 9298240000213807661152) (lf 8523341855) (lf 8523341855)) (node (lf 128108608643271) (lf 107763145932836) (lf 128108608643271) (lf 128108608643271)) (lf 3318163)))) (node (node (node (node (lf 9518817198302440767492) (lf 3227925) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 12953329823) (lf 8486340029205837201436) (lf 12953329823) (lf 12953329823)) (node (lf 106115691421857) (lf 81372987424776) (lf 106115691421857) (lf 106115691421857)) (node (lf 62129454227497) (lf 129755660517446) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 11745353871) (lf 3227975) (lf 11745353871) (lf 11745353871)) (node (lf 57728185999369) (lf 8412724190796216795166) (lf 57728185999369) (lf 57728185999369)) (node (lf 1613965) (lf 103363488743436) (lf 1613965) (lf 1613965)) (node (lf 110621361578709332299202606) (lf 8560280156475442823248) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 10671546503) (lf 3391869) (lf 10671546503) (lf 10671546503)) (node (lf 846777897163456660) (lf 9372026947921477763116) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 6241869907) (lf 6936696429023057936404) (lf 6241869907) (lf 6241869907)) (lf 16443547861)) (node (node (lf 85837127663781805736230924) (lf 9371846792941266337816) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 35738221977629) (lf 8265096213702441074752) (lf 35738221977629) (lf 35738221977629)) (node (lf 141302345474209) (lf 122056126218266) (lf 141302345474209) (lf 141302345474209)) (lf 1153061709118423230))) (node (node (node (lf 4630814725) (lf 3359007) (lf 4630814725) (lf 4630814725)) (node (lf 11208532131) (lf 9298059818845317169180) (lf 11208532131) (lf 11208532131)) (node (lf 11953940565910847266882) (lf 114358336749576) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 132506789388489) (lf 129757136912476) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 114359947853960) (lf 3408215) (lf 114359947853960) (lf 114359947853960)) (node (lf 3154485283) (lf 9298023796645367906344) (lf 3154485283) (lf 3154485283)) (node (lf 62128917192783) (lf 130851279847436) (lf 62128917192783) (lf 62128917192783)) (node (lf 70926084186217) (lf 9445777921807710224476) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 88520954929289) (lf 7822122132363240767512) (lf 88520954929289) (lf 88520954929289)) (node (lf 1515577) (lf 7084387492795500675124) (lf 1515577) (lf 1515577)) (node (lf 53332555767837) (lf 7231970434992514236436) (lf 53332555767837) (lf 53332555767837)) (lf 136905574121656)) (node (node (lf 8117414155484147122316) (lf 7895918118056491204636) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 103916399665325) (lf 9298113886230101524552) (lf 103916399665325) (lf 103916399665325)) (node (lf 59930430971973) (lf 130852622024736) (lf 59930430971973) (lf 59930430971973)) (lf 70926889590849))) (node (node (node (lf 9597689991) (lf 3326251) (lf 9597689991) (lf 9597689991)) (node (lf 99517413531813) (lf 9150611967044938924060) (lf 99517413531813) (lf 99517413531813)) (node (lf 126458200129735) (lf 8559955859918876213260) (lf 126458200129735) (lf 126458200129735)) (node (lf 7449960547) (lf 129754989428796) (lf 7449960547) (lf 7449960547))) (node (node (lf 29139004497941) (lf 3391845) (lf 29139004497941) (lf 29139004497941)) (node (lf 59927477723149) (lf 9150620980841263448104) (lf 59927477723149) (lf 59927477723149)) (node (lf 1744981) (lf 87970459942926) (lf 1744981) (lf 1744981)) (lf 1153054011731804368)) (node (node (lf 10404369013426501156891) (lf 6862945483724127797272) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 12953526425) (lf 9371846808334429126708) (lf 12953526425) (lf 12953526425)) (node (lf 69825364418591) (lf 8560280123490093989908) (lf 69825364418591) (lf 69825364418591)) (lf 70926889361469)) (node (node (lf 88521357615247) (lf 6862963500321660567580) (lf 88521357615247) (lf 88521357615247)) (node (lf 9298023808194401697964) (lf 9372062992111659581512) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 134706081079461) (lf 140748226822176) (lf 134706081079461) (lf 134706081079461)) (lf 141304224751841))) (node (node (node (lf 13490135177) (lf 3309885) (lf 13490135177) (lf 13490135177)) (node (lf 6912598055) (lf 8264925058224903012382) (lf 6912598055) (lf 6912598055)) (node (lf 110514274869385) (lf 8117288045344570212364) (lf 110514274869385) (lf 110514274869385)) (node (lf 16175177957) (lf 8707854102468317904964) (lf 16175177957) (lf 16175177957))) (node (node (lf 117110136348821) (lf 3482023) (lf 117110136348821) (lf 117110136348821)) (node (lf 104465350049934) (lf 8265006130714777223212) (lf 104465350049934) (lf 104465350049934)) (node (lf 1098995421161226388) (lf 107761669537806) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 8121131109)) (node (node (lf 51129237069845) (lf 9150395792063801491480) (lf 51129237069845) (lf 51129237069845)) (node (lf 104466222637210) (lf 9150548933142830039098) (lf 104466222637210) (lf 104466222637210)) (node (lf 70925010329693) (lf 114359544709146) (lf 70925010329693) (lf 70925010329693)) (lf 9335178535360133824700)) (node (node (lf 8191210140077751713934) (lf 6862999529118679597084) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17114341567) (lf 9372081019704308629600) (lf 17114341567) (lf 17114341567)) (node (lf 131407143526599) (lf 129753378816036) (lf 131407143526599) (lf 131407143526599)) (lf 3211529)))) (node (node (node (node (lf 1204359) (lf 3408153) (lf 1204359) (lf 1204359)) (node (lf 123705863938201) (lf 7379562406379015110684) (lf 123705863938201) (lf 123705863938201)) (node (lf 141300197728441) (lf 90169080578056) (lf 141300197728441) (lf 141300197728441)) (node (lf 66528037642313) (lf 122059750096976) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 14026924173) (lf 3342667) (lf 14026924173) (lf 14026924173)) (node (lf 128104447402149) (lf 9298239963929923944478) (lf 128104447402149) (lf 128104447402149)) (node (lf 1062970472298741900) (lf 107761535320076) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 140203773452463) (lf 9445777915210640457808) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1253401) (lf 3359103) (lf 1253401) (lf 1253401)) (node (lf 516153) (lf 6862999539014284247086) (lf 516153) (lf 516153)) (node (lf 6376087579) (lf 90169885884436) (lf 6376087579) (lf 6376087579)) (lf 2039929)) (node (node (lf 86322065875085) (lf 8855446045267516456984) (lf 86322065875085) (lf 86322065875085)) (node (lf 68723839311901) (lf 8855446067257749012544) (lf 68723839311901) (lf 68723839311901)) (node (lf 9445746397716005126304) (lf 9445723842328297963546) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 70927023841401))) (node (node (node (lf 10000375941) (lf 3211553) (lf 10000375941) (lf 10000375941)) (node (lf 55528088969251) (lf 9150539909450900865052) (lf 55528088969251) (lf 55528088969251)) (node (lf 14295834821) (lf 127552476479496) (lf 14295834821) (lf 14295834821)) (node (lf 132506789159081) (lf 130856782774366) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 10109185061857406386195) (lf 3539287) (lf 10109185061857406386195) (lf 10109185061857406386195)) (node (lf 1342104577880981538) (lf 9150485872852442087464) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 1513271053890756686) (lf 9445723834631716569100) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 13577380161132323242088)) (node (node (lf 101715631349897) (lf 8855139800492854706200) (lf 101715631349897) (lf 101715631349897)) (node (lf 8120639541) (lf 8486340042399976734772) (lf 8120639541) (lf 8120639541)) (node (lf 12839366271999406669852) (lf 8117450179329202356244) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 8389615723)) (node (node (lf 52229017165851) (lf 9371657643955939688476) (lf 52229017165851) (lf 52229017165851)) (node (lf 139100906021021) (lf 8855446071655795523656) (lf 139100906021021) (lf 139100906021021)) (node (lf 59930162274341) (lf 7674728328156437577760) (lf 59930162274341) (lf 59930162274341)) (lf 70926621089889))) (node (node (node (lf 10134610055) (lf 3424565) (lf 10134610055) (lf 10134610055)) (node (lf 125905424130181) (lf 9298194926834138529820) (lf 125905424130181) (lf 125905424130181)) (node (lf 1646665) (lf 6936669403027247153164) (lf 1646665) (lf 1646665)) (node (lf 62129722712165) (lf 114362363281476) (lf 62129722712165) (lf 62129722712165))) (node (node (lf 46732801187861) (lf 3408231) (lf 46732801187861) (lf 46732801187861)) (node (lf 129754989961356) (lf 9298275998224501112872) (lf 129754989961356) (lf 129754989961356)) (node (lf 51132995510293) (lf 8117306060842591354894) (lf 51132995510293) (lf 51132995510293)) (lf 1007699)) (node (node (lf 837756402579759250) (lf 9297915701458217795608) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 16711622809) (lf 9298167918430513791028) (lf 16711622809) (lf 16711622809)) (node (lf 105785658228184424395685918) (lf 87971265249306) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 114852675792889672658288700)) (node (node (lf 122606352326807) (lf 8264916049926136627228) (lf 122606352326807) (lf 122606352326807)) (node (lf 9298023808193998979228) (lf 9150593983432754987092) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 9003074085041039229092) (lf 9445732852826087604256) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 9482770506747171700928))) (node (node (node (lf 147336437276676) (lf 3440961) (lf 147336437276676) (lf 147336437276676)) (node (lf 11342766215) (lf 9150395795362336374814) (lf 11342766215) (lf 11342766215)) (node (lf 936859236700815496) (lf 90169349013516) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16980484325) (lf 8781650085962545086532) (lf 16980484325) (lf 16980484325))) (node (node (lf 7822230220957885309074) (lf 3506547) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1482805) (lf 9371810775139363586092) (lf 1482805) (lf 1482805)) (node (lf 1540282755446358038) (lf 127552879132686) (lf 1540282755446358038) (lf 1540282755446358038)) (lf 8389566549)) (node (node (lf 18143888187405) (lf 8264979098121896673304) (lf 18143888187405) (lf 18143888187405)) (node (lf 137451705688218) (lf 9298167921729048674362) (lf 137451705688218) (lf 137451705688218)) (node (lf 70925010329633) (lf 127553684439066) (lf 70925010329633) (lf 70925010329633)) (lf 69826438225983)) (node (node (lf 35736342749209) (lf 8264952078723155656732) (lf 35736342749209) (lf 35736342749209)) (node (lf 12819226783) (lf 9150666050922397696102) (lf 12819226783) (lf 12819226783)) (node (lf 1071983720075411622) (lf 108864805060676) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3195149))))) (node (node (node (node (node (lf 155653) (lf 3162383) (lf 155653) (lf 155653)) (node (lf 53330676293657) (lf 9297969746852769595420) (lf 53330676293657) (lf 53330676293657)) (node (lf 70922862567457) (lf 5460866824533992112136) (lf 70922862567457) (lf 70922862567457)) (node (lf 57731273498665) (lf 127556503011396) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1417357) (lf 3195205) (lf 1417357) (lf 1417357)) (node (lf 15503581351) (lf 9297996769550045495326) (lf 15503581351) (lf 15503581351)) (node (lf 1486246157188972610) (lf 120955675049996) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 62129856929895) (lf 122059079008326) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 2080579607) (lf 3424633) (lf 2080579607) (lf 2080579607)) (node (lf 103916265447589) (lf 9371909854331165917228) (lf 103916265447589) (lf 103916265447589)) (node (lf 122609976533143) (lf 6936669407425293664276) (lf 122609976533143) (lf 122609976533143)) (lf 16980582645)) (node (node (lf 51131384602653) (lf 7379562404179991855128) (lf 51131384602653) (lf 51131384602653)) (node (lf 68723839311931) (lf 9372026955618059157562) (lf 68723839311931) (lf 68723839311931)) (node (lf 12987084341976450695200) (lf 107762474844186) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 141304358887615))) (node (node (node (lf 1409359877) (lf 3195163) (lf 1409359877) (lf 1409359877)) (node (lf 123708011454617) (lf 9371810766343270563868) (lf 123708011454617) (lf 123708011454617)) (node (lf 1153027620231151776) (lf 122054918258696) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 136904835916005) (lf 1818718) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 14026907785) (lf 3293521) (lf 14026907785) (lf 14026907785)) (node (lf 128105521160329) (lf 7896044225443127574568) (lf 128105521160329) (lf 128105521160329)) (node (lf 6375989319) (lf 8117504218126684389388) (lf 6375989319) (lf 6375989319)) (node (lf 139654017630382) (lf 140752253354076) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 84626873552489231146975240) (lf 5829873772398985314328) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1564857) (lf 8486340039101441851438) (lf 1564857) (lf 1564857)) (node (lf 53332555817045) (lf 114359142055956) (lf 53332555817045) (lf 53332555817045)) (lf 1693423836756508728)) (node (node (lf 121506840682645) (lf 9150666008041444212760) (lf 121506840682645) (lf 121506840682645)) (node (lf 95509714830349899919622172) (lf 9150666030031676768320) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 7181492323) (lf 90170691190816) (lf 7181492323) (lf 7181492323)) (lf 70927023808609))) (node (node (node (lf 1105927) (lf 3375401) (lf 1105927) (lf 1105927)) (node (lf 88255274378863047984037892) (lf 8486511165991677591580) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 56630687899719) (lf 5903624713299868942348) (lf 56630687899719) (lf 56630687899719)) (node (lf 9150634525732254580904) (lf 107764756545596) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 14161207443) (lf 3162463) (lf 14161207443) (lf 14161207443)) (node (lf 3020201997) (lf 9150593959243499175976) (lf 3020201997) (lf 3020201997)) (node (lf 15101206729) (lf 81373390077966) (lf 15101206729) (lf 15101206729)) (lf 141303419363561)) (node (node (lf 828750302635262088) (lf 6641539518842936737816) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 8120639529) (lf 8265006135112823734324) (lf 8120639529) (lf 8120639529)) (node (lf 139103053717661) (lf 8117504222524730900500) (lf 139103053717661) (lf 139103053717661)) (lf 17114833147)) (node (node (lf 52228882915343) (lf 7822176177757792567324) (lf 52228882915343) (lf 52228882915343)) (node (lf 139101174472877) (lf 9150611991234194735176) (lf 139101174472877) (lf 139101174472877)) (node (lf 128108474425509) (lf 8117504229121800667168) (lf 128108474425509) (lf 128108474425509)) (lf 116061638510497148122693696))) (node (node (node (lf 1122313) (lf 3408183) (lf 1122313) (lf 1122313)) (node (lf 8412526040113757855906) (lf 9372062967922403770396) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 44535120453641) (lf 8191048000041778364428) (lf 44535120453641) (lf 44535120453641)) (node (lf 62129722662957) (lf 120959433146436) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 99516339626131) (lf 3195245) (lf 99516339626131) (lf 99516339626131)) (node (lf 7449600047) (lf 7084360466799689891884) (lf 7449600047) (lf 7449600047)) (node (lf 117112149942421) (lf 1163278) (lf 117112149942421) (lf 117112149942421)) (lf 2007251)) (node (node (lf 1286173) (lf 8264925054926368129048) (lf 1286173) (lf 1286173)) (node (lf 4228341787) (lf 8855337977568157040698) (lf 4228341787) (lf 4228341787)) (node (lf 139653010940118) (lf 9445453626350655242266) (lf 139653010940118) (lf 139653010940118)) (lf 141304224719037)) (node (node (lf 105014032031887) (lf 6641611578635998052380) (lf 105014032031887) (lf 105014032031887)) (node (lf 4228341807) (lf 8855473106447699329120) (lf 4228341807) (lf 4228341807)) (node (lf 13208364209916567371814) (lf 122056797306916) (lf 13208364209916567371814) (lf 13208364209916567371814)) (lf 3162371)))) (node (node (node (node (lf 286727) (lf 3326223) (lf 286727) (lf 286727)) (node (lf 123705863954589) (lf 7896044218846057807900) (lf 123705863954589) (lf 123705863954589)) (node (lf 11806492703664705601568) (lf 78074452492296) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 66527500754985) (lf 120959567364166) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1216014783430647814) (lf 3342661) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 22542605918217) (lf 9371846796239801221150) (lf 22542605918217) (lf 22542605918217)) (node (lf 1712269) (lf 130851279847436) (lf 1712269) (lf 1712269)) (node (lf 110621361578709332567834702) (lf 127557308317776) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 14429659287) (lf 3539321) (lf 14429659287) (lf 14429659287)) (node (lf 103915996881045) (lf 9371954890327439704108) (lf 103915996881045) (lf 103915996881045)) (node (lf 122060220711062) (lf 8707556838504631844884) (lf 122060220711062) (lf 122060220711062)) (lf 16980549861)) (node (node (lf 51131384569869) (lf 9298023787849274884120) (lf 51131384569869) (lf 51131384569869)) (node (lf 33539064438813) (lf 9150485886046581620800) (lf 33539064438813) (lf 33539064438813)) (node (lf 141302345490641) (lf 8117504225823265783834) (lf 141302345490641) (lf 141302345490641)) (lf 140203773386943))) (node (node (node (lf 2483134469) (lf 3391773) (lf 2483134469) (lf 2483134469)) (node (lf 303139) (lf 8486403079600620503068) (lf 303139) (lf 303139)) (node (lf 581699) (lf 107761266884616) (lf 581699) (lf 581699)) (node (lf 136904835915945) (lf 2097280) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 114358739894408) (lf 3473749) (lf 114358739894408) (lf 114358739894408)) (node (lf 8560118005452542083208) (lf 9297996775047603634216) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 6375989263) (lf 120955675049996) (lf 6375989263) (lf 6375989263)) (node (lf 62129856946257) (lf 129757942218856) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10330428900450345582600) (lf 6862891440528599253016) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1564823) (lf 9371846805035894243374) (lf 1564823) (lf 1564823)) (node (lf 51133398294557) (lf 127553281785876) (lf 51133398294557) (lf 51133398294557)) (lf 140754200461544)) (node (node (lf 121508719730837) (lf 6641539521041959993372) (lf 121508719730837) (lf 121508719730837)) (node (lf 106115557187757) (lf 9372062987713613070400) (lf 106115557187757) (lf 106115557187757)) (node (lf 1876069) (lf 1310752) (lf 1876069) (lf 1876069)) (lf 70927023611969))) (node (node (node (lf 1543626759) (lf 3162411) (lf 1543626759) (lf 1543626759)) (node (lf 99517413499043) (lf 9371954881531346681884) (lf 99517413499043) (lf 99517413499043)) (node (lf 98531217821735768159698950) (lf 7674512144379207122956) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7315742819) (lf 120958896275516) (lf 7315742819) (lf 7315742819))) (node (node (lf 15944596496403) (lf 3490145) (lf 15944596496403) (lf 15944596496403)) (node (lf 7315234829) (lf 8855464068462118993960) (lf 7315234829) (lf 7315234829)) (node (lf 14430150867) (lf 6936669404126758780942) (lf 14430150867) (lf 14430150867)) (lf 141303419314385)) (node (node (lf 50031738724379) (lf 8264852997332330070040) (lf 50031738724379) (lf 50031738724379)) (node (lf 12416622745) (lf 8265042163909842763828) (lf 12416622745) (lf 12416622745)) (node (lf 69825498701911) (lf 120956211920916) (lf 69825498701911) (lf 69825498701911)) (lf 2072701)) (node (node (lf 86441664369572614550798358) (lf 8855193845887406506012) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 139100905971869) (lf 9298239987019668127816) (lf 139100905971869) (lf 139100905971869)) (node (lf 134705812644037) (lf 122056528871456) (lf 134705812644037) (lf 134705812644037)) (lf 141304358969537))) (node (node (node (lf 9740205152083657170950) (lf 3391803) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 8412526040113757855876) (lf 7895981169550786134046) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 57729259970569) (lf 87970325725196) (lf 57729259970569) (lf 57729259970569)) (node (lf 13429788191944845590572) (lf 140750642741316) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 117108525703317) (lf 3309935) (lf 117108525703317) (lf 117108525703317)) (node (lf 11142328850567594819598) (lf 7084387488397454164012) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1098999269653364932) (lf 129751902421006) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 137455329886418)) (node (node (lf 51129505521691) (lf 7084360455804573614104) (lf 51129505521691) (lf 51129505521691)) (node (lf 138001528627387) (lf 8486457139288823463994) (lf 138001528627387) (lf 138001528627387)) (node (lf 139652943757470) (lf 103364428267546) (lf 139652943757470) (lf 139652943757470)) (lf 9445872513900345131228)) (node (node (lf 7010483411371519295630) (lf 8412499009715336232988) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 12953575611) (lf 9372026976508780085344) (lf 12953575611) (lf 12953575611)) (node (lf 131407277777095) (lf 8707745998485074772004) (lf 131407277777095) (lf 131407277777095)) (lf 3514795)))) (node (node (node (node (lf 1106053) (lf 3277077) (lf 1106053) (lf 1106053)) (node (lf 15100813471) (lf 8855274910680699322396) (lf 15100813471) (lf 15100813471)) (node (lf 141300197744829) (lf 7231817306008113594376) (lf 141300197744829) (lf 141300197744829)) (node (lf 66527500738633) (lf 130855172161606) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 95668115988614) (lf 3162443) (lf 95668115988614) (lf 95668115988614)) (node (lf 10920940896786378440740) (lf 8486511167091189219358) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 1941725) (lf 8117414146134136815628) (lf 1941725) (lf 1941725)) (node (lf 140203907735783) (lf 9445723872015111913552) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 14429708439) (lf 3416479) (lf 14429708439) (lf 14429708439)) (node (lf 1098981675520925860) (lf 9298276000423524368428) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 8255152219) (lf 87970862596116) (lf 8255152219) (lf 8255152219)) (lf 16443547829)) (node (node (lf 88521223397525) (lf 8265096191712208519192) (lf 88521223397525) (lf 88521223397525)) (node (lf 68723839311925) (lf 9298113881832055013440) (lf 68723839311925) (lf 68723839311925)) (node (lf 1153045214564942032) (lf 127553684439066) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 1153061708313116862))) (node (node (node (lf 10000343173) (lf 3408159) (lf 10000343173) (lf 10000343173)) (node (lf 15235063971) (lf 9371846795140289593372) (lf 15235063971) (lf 15235063971)) (node (lf 11953868501719538221060) (lf 8117504215927661133832) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 136904835899561) (lf 130856648556636) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1812111379) (lf 3424599) (lf 1812111379) (lf 1812111379)) (node (lf 3959808045) (lf 8265042157312772997160) (lf 3959808045) (lf 3959808045)) (node (lf 12396716473473078771784) (lf 140746884644876) (lf 12396716473473078771784) (lf 12396716473473078771784)) (lf 62129722695761)) (node (node (lf 88520954912905) (lf 7895909108658213191704) (lf 88520954912905) (lf 88520954912905)) (node (lf 4362543157) (lf 7822257255745224917044) (lf 4362543157) (lf 4362543157)) (node (lf 68725987057693) (lf 8117414150532183326740) (lf 68725987057693) (lf 68725987057693)) (lf 140754200363192)) (node (node (lf 8117414157133615890572) (lf 8264852999531353325596) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 103916399665309) (lf 9371900862525073948744) (lf 103916399665309) (lf 103916399665309)) (node (lf 59930430971941) (lf 140748226822176) (lf 59930430971941) (lf 59930430971941)) (lf 70926889525345))) (node (node (node (lf 10134560903) (lf 3440943) (lf 10134560903) (lf 10134560903)) (node (lf 95119098552453) (lf 9298185919634883772444) (lf 95119098552453) (lf 95119098552453)) (node (lf 117661167575174) (lf 9445399575458545303564) (lf 117661167575174) (lf 117661167575174)) (node (lf 8255299691) (lf 140750105870396) (lf 8255299691) (lf 8255299691))) (node (node (lf 46731190542357) (lf 3457381) (lf 46731190542357) (lf 46731190542357)) (node (lf 103915460010125) (lf 9150666016837537234984) (lf 103915460010125) (lf 103915460010125)) (node (lf 51132995625029) (lf 90169483231246) (lf 51132995625029) (lf 51132995625029)) (lf 1153054011597586640)) (node (node (lf 10404369013426366930962) (lf 8264898033328603856920) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 16711688377) (lf 8265096207105371308084) (lf 16711688377) (lf 16711688377)) (node (lf 105785658228184424664186958) (lf 9445723839029763080212) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 68726792364093)) (node (node (lf 105014166282395) (lf 7084324429206577840156) (lf 105014166282395) (lf 105014166282395)) (node (lf 9298023808194401697948) (lf 9372081006510169096264) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 130307497435301) (lf 8191345248612301635616) (lf 130307497435301) (lf 130307497435301)) (lf 141304224751809))) (node (node (node (lf 13490266249) (lf 3350935) (lf 13490266249) (lf 13490266249)) (node (lf 6912532487) (lf 6862999530218191224862) (lf 6912532487) (lf 6912532487)) (node (lf 128107132035271) (lf 8191075021639542636556) (lf 128107132035271) (lf 128107132035271)) (node (lf 16980517101) (lf 9445723865418042146884) (lf 16980517101) (lf 16980517101))) (node (node (lf 117110136283269) (lf 3359091) (lf 117110136283269) (lf 117110136283269)) (node (lf 130854635823270) (lf 8855301941074556616748) (lf 130854635823270) (lf 130854635823270)) (node (lf 9003002017000365523092) (lf 8117450176030667472910) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 8121131093)) (node (node (lf 33537051025421) (lf 9297969744653746339864) (lf 33537051025421) (lf 33537051025421)) (node (lf 137451705696443) (lf 8486511182484352008250) (lf 137451705696443) (lf 137451705696443)) (node (lf 53332690051105) (lf 1261594) (lf 53332690051105) (lf 53332690051105)) (lf 9445872510601273245884)) (node (node (lf 1318945) (lf 7084360458003596869660) (lf 1318945) (lf 1318945)) (node (lf 12819325103) (lf 8855473108646722584676) (lf 12819325103) (lf 12819325103)) (node (lf 131407143297191) (lf 1540156) (lf 131407143297191) (lf 131407143297191)) (lf 3227913)))) (node (node (node (node (lf 1335431) (lf 3424537) (lf 1335431) (lf 1335431)) (node (lf 12953329821) (lf 7822284264148849655836) (lf 12953329821) (lf 12953329821)) (node (lf 141300197728417) (lf 7231862342004387381256) (lf 141300197728417) (lf 141300197728417)) (node (lf 66528037642281) (lf 127557308317776) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 10805698697) (lf 3178833) (lf 10805698697) (lf 10805698697)) (node (lf 128104447402121) (lf 9372026940224896368670) (lf 128104447402121) (lf 128104447402121)) (node (lf 5436465223) (lf 8117450174931155845132) (lf 5436465223) (lf 5436465223)) (node (lf 139654084813030) (lf 122060555403356) (lf 139654084813030) (lf 139654084813030))) (node (node (lf 13745439023113) (lf 3383707) (lf 13745439023113) (lf 13745439023113)) (node (lf 466967) (lf 8264952088618760306734) (lf 466967) (lf 466967)) (node (lf 6107586587) (lf 7231862348601457147924) (lf 6107586587) (lf 6107586587)) (lf 1693423836756607080)) (node (node (lf 103914386186389) (lf 9150593950447406153752) (lf 103914386186389) (lf 103914386186389)) (node (lf 33538661785629) (lf 9150593972437638709312) (lf 33538661785629) (lf 33538661785629)) (node (lf 1153045214564843680) (lf 8560289133987883630618) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 70927023841393))) (node (node (node (lf 11074117765) (lf 3277089) (lf 11074117765) (lf 11074117765)) (node (lf 29140078370853) (lf 9298113862040845713436) (lf 29140078370853) (lf 29140078370853)) (node (lf 125908377215173) (lf 9445777875628221857800) (lf 125908377215173) (lf 125908377215173)) (node (lf 136904835670185) (lf 129757942218856) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 10134659219) (lf 3490139) (lf 10134659219) (lf 10134659219)) (node (lf 1342130966160048162) (lf 9298059825442386935848) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 1513271053890756680) (lf 8560289126291302236172) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 13577380161132323209296)) (node (node (lf 720660063086346376) (lf 9150287705672744402968) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 4362543145) (lf 8855274923874838855732) (lf 4362543145) (lf 4362543145)) (node (lf 12839492374438441861148) (lf 8560172037099036901396) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 8389615707)) (node (node (lf 18144022421519) (lf 6420223628153316507676) (lf 18144022421519) (lf 18144022421519)) (node (lf 106115557138605) (lf 9150593976835685220424) (lf 106115557138605) (lf 106115557138605)) (node (lf 107598678076773038304280612) (lf 107762877497376) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 70926621089857))) (node (node (node (lf 11208351879) (lf 3473717) (lf 11208351879) (lf 11208351879)) (node (lf 99517413499013) (lf 9150666010240467468316) (lf 99517413499013) (lf 99517413499013)) (node (lf 44535120453701) (lf 7231817308207136849932) (lf 44535120453701) (lf 44535120453701)) (node (lf 68727060930667) (lf 8117504248913009967172) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 83418980732527781374738436) (lf 3424615) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1062952877763625100) (lf 9372062974519473537064) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 12544308438262509879364) (lf 103363622961166) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 811091)) (node (node (lf 86871888846994) (lf 8264916047727113371672) (lf 86871888846994) (lf 86871888846994)) (node (lf 9150449853405299277976) (lf 9298276004821570879540) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 140202833862871) (lf 6936696432321592819738) (lf 140202833862871) (lf 140202833862871)) (lf 141304224768237)) (node (node (lf 105014166282383) (lf 8855211860285916020764) (lf 105014166282383) (lf 105014166282383)) (node (lf 1564735) (lf 9298167936022699835476) (lf 1564735) (lf 1564735)) (node (lf 9003056068993060733092) (lf 107763145932836) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 9482770506747171569856))) (node (node (node (lf 147337511018500) (lf 3506497) (lf 147337511018500) (lf 147337511018500)) (node (lf 15503532199) (lf 7379535385880762466334) (lf 15503532199) (lf 15503532199)) (node (lf 1044949476249731208) (lf 107761535320076) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 15906676909) (lf 9445732872617296904260) (lf 15906676909) (lf 15906676909))) (node (node (lf 7822230218758660702340) (lf 3539315) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11363716799950966136868) (lf 8265042159511796252716) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 1540282755446259734) (lf 129751902421006) (lf 1540282755446259734) (lf 1540282755446259734)) (lf 8389566517)) (node (node (lf 33537319477269) (lf 8412553050711841521688) (lf 33537319477269) (lf 33537319477269)) (node (lf 1548349) (lf 9371954898024021098554) (lf 1548349) (lf 1548349)) (node (lf 70925010313297) (lf 129752707727386) (lf 70925010313297) (lf 70925010313297)) (lf 14093889002893577273406)) (node (node (lf 53328528793625) (lf 8412526031313100505116) (lf 53328528793625) (lf 53328528793625)) (node (lf 17114325167) (lf 9298276037806919712880) (lf 17114325167) (lf 17114325167)) (node (lf 1908841) (lf 114362363281476) (lf 1908841) (lf 1908841)) (lf 3244301))))) (node (node (node (node (node (lf 286725) (lf 3211535) (lf 286725) (lf 286725)) (node (lf 10625756967207516225564) (lf 7084387479601361141788) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 11806208975238779568160) (lf 5682227753418909384712) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 66528037642343) (lf 129755526299716) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1171471) (lf 3227973) (lf 1171471) (lf 1171471)) (node (lf 15503515783) (lf 7379562407478526738462) (lf 15503515783) (lf 15503515783)) (node (lf 1712325) (lf 122055186694156) (lf 1712325) (lf 1712325)) (node (lf 69826572574827) (lf 129755660517446) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 5838675991) (lf 3449251) (lf 5838675991) (lf 5838675991)) (node (lf 103916265447573) (lf 8855446056262632734764) (lf 103916265447573) (lf 103916265447573)) (node (lf 122060220809414) (lf 7231817312605183361044) (lf 122060220809414) (lf 122060220809414)) (lf 16712114405)) (node (node (lf 33537050976269) (lf 7822284261949826400280) (lf 33537050976269) (lf 33537050976269)) (node (lf 33539064504365) (lf 9298276008120105762874) (lf 33539064504365) (lf 33539064504365)) (node (lf 12987084341976316379168) (lf 8117450182627737239578) (lf 12987084341976316379168) (lf 12987084341976316379168)) (lf 141304358756543))) (node (node (node (lf 2483101701) (lf 3277083) (lf 2483101701) (lf 2483101701)) (node (lf 15101075617) (lf 7822320292945868685340) (lf 15101075617) (lf 15101075617)) (node (lf 1153027620231119008) (lf 129751499767816) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 128108608659625) (lf 1900648) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 14027071629) (lf 3342673) (lf 14027071629) (lf 14027071629)) (node (lf 828755251310133384) (lf 8264979106917989695528) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 7449731143) (lf 8191291194421656813580) (lf 7449731143) (lf 7449731143)) (node (lf 1974385) (lf 127558247841886) (lf 1974385) (lf 1974385))) (node (node (lf 10330320810210796666888) (lf 6198808653873847435288) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1515687) (lf 9150422825756193669166) (lf 1515687) (lf 1515687)) (node (lf 68725987057755) (lf 1212436) (lf 68725987057755) (lf 68725987057755)) (lf 141303956283625)) (node (node (lf 103914654638221) (lf 9298239960631389061144) (lf 103914654638221) (lf 103914654638221)) (node (lf 95509714816837451367415836) (lf 9298239982621621616704) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 15504023779) (lf 107762877497376) (lf 15504023779) (lf 15504023779)) (lf 70927023808577))) (node (node (node (lf 1006706695) (lf 3408169) (lf 1006706695) (lf 1006706695)) (node (lf 95119098552483) (lf 8855446047466539712540) (lf 95119098552483) (lf 95119098552483)) (node (lf 98531217821735768226848834) (lf 81373255860236) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 9150666052579047833768) (lf 8560172059089269456956) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 14161240211) (lf 3318163) (lf 14161240211) (lf 14161240211)) (node (lf 7315234853) (lf 9298167911833444024360) (lf 7315234853) (lf 7315234853)) (node (lf 16174948553) (lf 6936642382528994508814) (lf 16174948553) (lf 16174948553)) (lf 132507192074449)) (node (node (lf 1269787) (lf 6862900447727854010392) (lf 1269787) (lf 1269787)) (node (lf 8120639513) (lf 8855301945472603127860) (lf 8120639513) (lf 8120639513)) (node (lf 1135030266232471708) (lf 8191291198819703324692) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 16980598971)) (node (node (lf 52228882882575) (lf 8264898035527627112476) (lf 52228882882575) (lf 52228882882575)) (node (lf 139101174472861) (lf 9371972920119112007752) (lf 139101174472861) (lf 139101174472861)) (node (lf 130307497681061) (lf 8191291205416773091360) (lf 130307497681061) (lf 130307497681061)) (lf 141304359002361))) (node (node (node (lf 40134926082057) (lf 3424567) (lf 40134926082057) (lf 40134926082057)) (node (lf 8412490009117514285188) (lf 9372080982320913285148) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 57729259986953) (lf 8559982881516640485388) (lf 57729259986953) (lf 57729259986953)) (node (lf 13429788193594314408036) (lf 127556503011396) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 117108525670547) (lf 3244397) (lf 117108525670547) (lf 117108525670547)) (node (lf 7449468943) (lf 8264952087519248678956) (lf 7449468943) (lf 7449468943)) (node (lf 121510330671253) (lf 120955809267726) (lf 121510330671253) (lf 121510330671253)) (lf 2056419)) (node (node (lf 18143888236565) (lf 9150368770466037219352) (lf 18143888236565) (lf 18143888236565)) (node (lf 8254873627) (lf 9371846811632964010042) (lf 8254873627) (lf 8254873627)) (node (lf 123160269340830) (lf 90170288537626) (lf 123160269340830) (lf 123160269340830)) (lf 141304224653501)) (node (node (lf 122606218076303) (lf 6862972507520915324956) (lf 122606218076303) (lf 122606218076303)) (node (lf 4228341791) (lf 9298194964217533874272) (lf 4228341791) (lf 4228341791)) (node (lf 13208364209916567142438) (lf 129753378816036) (lf 13208364209916567142438) (lf 13208364209916567142438)) (lf 3195139)))) (node (node (node (node (lf 286739) (lf 3391763) (lf 286739) (lf 286739)) (node (lf 10805829785) (lf 8264979100320919928860) (lf 10805829785) (lf 10805829785)) (node (lf 11806492703664705568800) (lf 7231763262812585050120) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 66528037642341) (lf 122059079008326) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1216014783430770703) (lf 3162439) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 31338833158153) (lf 8265096195010743402526) (lf 31338833158153) (lf 31338833158153)) (node (lf 1810629) (lf 140746884644876) (lf 1810629) (lf 1810629)) (node (lf 110620845065368920025317422) (lf 140751448047696) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10671546515) (lf 3187075) (lf 10671546515) (lf 10671546515)) (node (lf 134702859460773) (lf 9150666019036560490540) (lf 134702859460773) (lf 134702859460773)) (node (lf 999917328870719638) (lf 9445426601454356086804) (lf 999917328870719638) (lf 999917328870719638)) (lf 16980549845)) (node (node (lf 85837127663781805736280084) (lf 8265042148516679974936) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 68723570860077) (lf 9298059838636526469184) (lf 68723570860077) (lf 68723570860077)) (node (lf 123710025113761) (lf 9445669799132769419290) (lf 123710025113761) (lf 123710025113761)) (lf 1153061709118554334))) (node (node (node (lf 4630618117) (lf 3440925) (lf 4630618117) (lf 4630618117)) (node (lf 319523) (lf 8855337961075482624028) (lf 319523) (lf 319523)) (node (lf 1613893) (lf 8781532959386884407304) (lf 1613893) (lf 1613893)) (node (lf 128108608430249) (lf 122060555403356) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 114359947870348) (lf 3490133) (lf 114359947870348) (lf 114359947870348)) (node (lf 1044936279962468488) (lf 8265006128515753967656) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 7449731087) (lf 122055186694156) (lf 7449731087) (lf 7449731087)) (node (lf 62129856913489) (lf 140753058660456) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 88520954929301) (lf 7084252369413516525592) (lf 88520954929301) (lf 88520954929301)) (node (lf 1368215) (lf 8855446057362144362542) (lf 1368215) (lf 1368215)) (node (lf 68725718605853) (lf 129752305074196) (lf 68725718605853) (lf 68725718605853)) (lf 1153058410180968632)) (node (node (lf 8117288054694580748428) (lf 6862900449926877265948) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 106115557187741) (lf 9372081002112122585152) (lf 106115557187741) (lf 106115557187741)) (node (lf 59930162520133) (lf 120957017227296) (lf 59930162520133) (lf 59930162520133)) (lf 70926889590897))) (node (node (node (lf 4764852231) (lf 3195179) (lf 4764852231) (lf 4764852231)) (node (lf 125905692565667) (lf 8486529180390187106332) (lf 125905692565667) (lf 125905692565667)) (node (lf 127008023060679) (lf 81373255860236) (lf 127008023060679) (lf 127008023060679)) (node (lf 8255283307) (lf 122058407919676) (lf 8255283307) (lf 8255283307))) (node (node (lf 46730922074131) (lf 3514795) (lf 46730922074131) (lf 46730922074131)) (node (lf 33538124849165) (lf 9150611973642008690728) (lf 33538124849165) (lf 33538124849165)) (node (lf 14430134419) (lf 84671925010446) (lf 14430134419) (lf 14430134419)) (lf 1085498367919587536)) (node (node (lf 10404224882845128286226) (lf 8486213926217247342616) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 16711622837) (lf 8855337974269622157364) (lf 16711622837) (lf 16711622837)) (node (lf 53332690001951) (lf 127553281785876) (lf 53332690001951) (lf 53332690001951)) (lf 70926889492573)) (node (node (lf 86441664369572614550765582) (lf 9150341751067296202780) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 139100905906333) (lf 9372026963314640552008) (lf 139100905906333) (lf 139100905906333)) (node (lf 134705812644005) (lf 127554087092256) (lf 134705812644005) (lf 134705812644005)) (lf 141304358904001))) (node (node (node (lf 9740205152083657170948) (lf 3440955) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 3154452519) (lf 8264916051025648255006) (lf 3154452519) (lf 3154452519)) (node (lf 57729796874249) (lf 6936696424625011425292) (lf 57729796874249) (lf 57729796874249)) (node (lf 13429788193594314358828) (lf 8191345268403510935620) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 117108257235077) (lf 3342703) (lf 117108257235077) (lf 117108257235077)) (node (lf 131403384938639) (lf 8855274919476792344620) (lf 131403384938639) (lf 131403384938639)) (node (lf 990909030104334484) (lf 130851414065166) (lf 990909030104334484) (lf 990909030104334484)) (lf 2007157)) (node (node (lf 15944730714125) (lf 7379508360984463310872) (lf 15944730714125) (lf 15944730714125)) (node (lf 138001394393243) (lf 8265105217603160948794) (lf 138001394393243) (lf 138001394393243)) (node (lf 1843297) (lf 107762474844186) (lf 1843297) (lf 1843297)) (lf 9445872513900345000124)) (node (node (lf 8191210140627843104918) (lf 8486285986010308657180) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12953575599) (lf 9298276029010826690656) (lf 12953575599) (lf 12953575599)) (node (lf 131407277777063) (lf 120957285662756) (lf 131407277777063) (lf 131407277777063)) (lf 3547567)))) (node (node (node (node (lf 1204357) (lf 3326229) (lf 1204357) (lf 1204357)) (node (lf 123708011454623) (lf 9150422815860589019164) (lf 123708011454623) (lf 123708011454623)) (node (lf 141300197744801) (lf 84671522357256) (lf 141300197744801) (lf 141300197744801)) (node (lf 66527500738601) (lf 1704016) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 9597722761) (lf 3195211) (lf 9597722761) (lf 9597722761)) (node (lf 89464347826474012186542088) (lf 8855446048566051340318) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 1810573) (lf 8560136003903971360780) (lf 1810573) (lf 1810573)) (node (lf 132507192058031) (lf 8560289163674697580624) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14429642887) (lf 3441021) (lf 14429642887) (lf 14429642887)) (node (lf 1098981675520925844) (lf 9372062976718496792620) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 6241869851) (lf 8117288049742616723476) (lf 6241869851) (lf 6241869851)) (lf 16443416757)) (node (node (lf 103914654638235) (lf 8412724187497681911832) (lf 103914654638235) (lf 103914654638235)) (node (lf 35738221912093) (lf 8412724209487914467392) (lf 35738221912093) (lf 35738221912093)) (node (lf 1013431976714698912) (lf 8191345245313766752282) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 1148555359906676926))) (node (node (node (lf 11074084997) (lf 3440927) (lf 11074084997) (lf 11074084997)) (node (lf 124255955353763) (lf 8265096193911231774748) (lf 124255955353763) (lf 124255955353763)) (node (lf 11953940559313576148996) (lf 120955406614536) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 136905372803273) (lf 127558247841886) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 5570207763) (lf 3473751) (lf 5570207763) (lf 5570207763)) (node (lf 7181033517) (lf 8412616109902717845544) (lf 7181033517) (lf 7181033517)) (node (lf 1513262256791076936) (lf 8191345237617185357836) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 70926084186193)) (node (node (lf 101715631349909) (lf 8264843990133075312664) (lf 101715631349909) (lf 101715631349909)) (node (lf 3825639465) (lf 7896044232040197341236) (lf 3825639465) (lf 3825639465)) (node (lf 68725718556701) (lf 8560136008302017871892) (lf 68725718556701) (lf 68725718556701)) (lf 2056315)) (node (node (lf 1302559) (lf 8412426952121298173980) (lf 1302559) (lf 1302559)) (node (lf 139100906021045) (lf 9371909869724328706120) (lf 139100906021045) (lf 139100906021045)) (node (lf 57731139018789) (lf 8117414157129253093408) (lf 57731139018789) (lf 57731139018789)) (lf 70926889525313))) (node (node (node (lf 11208302727) (lf 3375413) (lf 11208302727) (lf 11208302727)) (node (lf 99517145063557) (lf 8855473069064303984668) (lf 99517145063557) (lf 99517145063557)) (node (lf 126457260597382) (lf 5903651734897633214476) (lf 126457260597382) (lf 126457260597382)) (node (lf 909419) (lf 8560280145480326545468) (lf 909419) (lf 909419))) (node (node (lf 29138736029701) (lf 3539301) (lf 29138736029701) (lf 29138736029701)) (node (lf 130304812884133) (lf 9298239969427482083368) (lf 130304812884133) (lf 130304812884133)) (node (lf 46734814781461) (lf 7231862345302922264590) (lf 46734814781461) (lf 46734814781461)) (lf 958547)) (node (node (lf 102815008792731) (lf 8855193843688383250456) (lf 102815008792731) (lf 102815008792731)) (node (lf 12416524441) (lf 8486511179185817124916) (lf 12416524441) (lf 12416524441)) (node (lf 105784551419033653416149022) (lf 9445732846229017837588) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 114852675792889672658419804)) (node (node (lf 122606352326811) (lf 7379472334386467536924) (lf 122606352326811) (lf 122606352326811)) (node (lf 9298023808194401632412) (lf 8486511196778003169364) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 134705543946405) (lf 8560280130087163756576) (lf 134705543946405) (lf 134705543946405)) (lf 141303956250817))) (node (node (node (lf 7379454317793297612932) (lf 3375425) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11342766243) (lf 7379508364282998194206) (lf 11342766243) (lf 11342766243)) (node (lf 128106595147913) (lf 8560009903114404757516) (lf 128106595147913) (lf 128106595147913)) (node (lf 139104396091565) (lf 8560289157077627813956) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 6641530511650192507012) (lf 3391859) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 130853629116558) (lf 9150449846254446313516) (lf 130853629116558) (lf 130853629116558)) (node (lf 1098999269653250196) (lf 120955809267726) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 8121131061)) (node (node (lf 51129237069837) (lf 7379535382582227583000) (lf 51129237069837) (lf 51129237069837)) (node (lf 1126004373065261210) (lf 8855446063959214129210) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 70925010329681) (lf 120956614574106) (lf 70925010329681) (lf 70925010329681)) (lf 2089087)) (node (node (lf 18144022470681) (lf 7379508363183486566428) (lf 18144022470681) (lf 18144022470681)) (node (lf 12819325087) (lf 9150621013826612281444) (lf 12819325087) (lf 12819325087)) (node (lf 1071984270166999206) (lf 127555966140476) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3326217)))) (node (node (node (node (lf 1335443) (lf 3490073) (lf 1335443) (lf 1335443)) (node (lf 15100813469) (lf 8265006121918684200988) (lf 15100813469) (lf 15100813469)) (node (lf 141300197695649) (lf 107761266884616) (lf 141300197695649) (lf 141300197695649)) (node (lf 62129453998121) (lf 129756331606096) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 14026924169) (lf 3211601) (lf 14026924169) (lf 14026924169)) (node (lf 101716168319113) (lf 6862972514117985091624) (lf 101716168319113) (lf 101716168319113)) (node (lf 6376005711) (lf 8560172032700990390284) (lf 6376005711) (lf 6376005711)) (node (lf 131957436235950) (lf 127558113624156) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 18143619768329) (lf 3309953) (lf 18143619768329) (lf 18143619768329)) (node (lf 516135) (lf 7822257252446690033710) (lf 516135) (lf 516135)) (node (lf 8255135771) (lf 8707601874500905631764) (lf 8255135771) (lf 8255135771)) (lf 13872528070710125199416)) (node (node (lf 121506572230805) (lf 9298167903037351002136) (lf 121506572230805) (lf 121506572230805)) (node (lf 68723570810925) (lf 9298167925027583557696) (lf 68723570810925) (lf 68723570810925)) (node (lf 1153045214430625952) (lf 9445732849527552720922) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 70927023841377))) (node (node (node (lf 11074183301) (lf 3326241) (lf 11074183301) (lf 11074183301)) (node (lf 55528357437477) (lf 8265105201110486532124) (lf 55528357437477) (lf 55528357437477)) (node (lf 15369674949) (lf 78074720927756) (lf 15369674949) (lf 15369674949)) (node (lf 9150666052579048063176) (lf 130857453863016) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 10403094675) (lf 3195229) (lf 10403094675) (lf 10403094675)) (node (lf 1342130966965370924) (lf 9371846801737359360040) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 1712329) (lf 9445732841830971326476) (lf 1712329) (lf 1712329)) (lf 132507192107241)) (node (node (lf 828750302635278484) (lf 9297861658262689251352) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 4362543129) (lf 9150422829054728552500) (lf 4362543129) (lf 4362543129)) (node (lf 12839492372788973043740) (lf 8707745989688981749780) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 8389615675)) (node (node (lf 52229017165839) (lf 6641584557038233780252) (lf 52229017165839) (lf 52229017165839)) (node (lf 106115557138589) (lf 9298167929425630068808) (lf 106115557138589) (lf 106115557138589)) (node (lf 107598678058756990325784612) (lf 8117450185926272122912) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 70926620958785))) (node (node (node (lf 13355835527) (lf 3506485) (lf 13355835527) (lf 13355835527)) (node (lf 125906229502117) (lf 9298239962830412316700) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729259987013) (lf 7674539165976971395084) (lf 57729259987013) (lf 57729259987013)) (node (lf 68726792478821) (lf 8191291225207982391364) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 83418980840616371454885892) (lf 3457383) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1433647) (lf 9372080988917983051816) (lf 1433647) (lf 1433647)) (node (lf 12544308438262509879316) (lf 107761669537806) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 1666398940121808978)) (node (node (lf 102265185861787) (lf 8855211858086892765208) (lf 102265185861787) (lf 102265185861787)) (node (lf 1531963) (lf 8265006138411358617658) (lf 1531963) (lf 1531963)) (node (lf 123710025162911) (lf 87971265249306) (lf 123710025162911) (lf 123710025162911)) (lf 141304224768189)) (node (node (lf 122606352326799) (lf 9150359765465805717532) (lf 122606352326799) (lf 122606352326799)) (node (lf 4362592315) (lf 8855464099248444571744) (lf 4362592315) (lf 4362592315)) (node (lf 1892455) (lf 108862657576996) (lf 1892455) (lf 1892455)) (lf 9482770506746634698944))) (node (node (node (lf 147337511141389) (lf 3522881) (lf 147337511141389) (lf 147337511141389)) (node (lf 11745419427) (lf 8264979101420431556638) (lf 11745419427) (lf 11745419427)) (node (lf 745551) (lf 108861046964236) (lf 745551) (lf 745551)) (node (lf 16980484269) (lf 9445777908613570691140) (lf 16980484269) (lf 16980484269))) (node (node (lf 7822230220957683957892) (lf 3252619) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11363716799950966136852) (lf 8855337969871575646252) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 122609976631495) (lf 8707854072781503954958) (lf 122609976631495) (lf 122609976631495)) (lf 7852564565)) (node (node (lf 51129505521685) (lf 8486340027006813945880) (lf 51129505521685) (lf 51129505521685)) (node (lf 35738222026805) (lf 9150611983537613340730) (lf 35738222026805) (lf 35738222026805)) (node (lf 53332555735073) (lf 130852219371546) (lf 53332555735073) (lf 53332555735073)) (lf 141304358985967)) (node (node (lf 53330676293663) (lf 8486313007608072929308) (lf 53330676293663) (lf 53330676293663)) (node (lf 17114325151) (lf 9372063014101892137072) (lf 17114325151) (lf 17114325151)) (node (lf 62129454243941) (lf 1605700) (lf 62129454243941) (lf 62129454243941)) (lf 3260685))))) (node (node (node (node (node (lf 548869) (lf 3244303) (lf 548869) (lf 548869)) (node (lf 10805829789) (lf 7379535384781250838556) (lf 10805829789) (lf 10805829789)) (node (lf 11806492703664705601592) (lf 76974940848136) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 62129454243881) (lf 130855037943876) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1215997190170861574) (lf 3260741) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 8486285992611741450374) (lf 8265042151815214858270) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1810641) (lf 127552744914956) (lf 1810641) (lf 1810641)) (node (lf 62129856897071) (lf 120960238452816) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 5838725143) (lf 3473785) (lf 5838725143) (lf 5838725143)) (node (lf 101716973625493) (lf 9150593961442522431532) (lf 101716973625493) (lf 101716973625493)) (node (lf 122060220809366) (lf 84672327663636) (lf 122060220809366) (lf 122060220809366)) (lf 16712114389)) (node (node (lf 51129237020685) (lf 8265006119719660945432) (lf 51129237020685) (lf 51129237020685)) (node (lf 33539064504349) (lf 8265042170506912530496) (lf 33539064504349) (lf 33539064504349)) (node (lf 141302345490653) (lf 8707745992987516633114) (lf 141302345490653) (lf 141302345490653)) (lf 140204578824415))) (node (node (node (lf 4630585349) (lf 3326235) (lf 4630585349) (lf 4630585349)) (node (lf 8265006124671624773784) (lf 8265042150715703230492) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 1153027620096901280) (lf 7231970428395444469768) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 132506789404841) (lf 1933420) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 14027071625) (lf 3375445) (lf 14027071625) (lf 14027071625)) (node (lf 1044936279962468516) (lf 8486340035802906968104) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 5302181903) (lf 8560226075896518934540) (lf 5302181903) (lf 5302181903)) (node (lf 62129856946281) (lf 129757271130206) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10330428900450345598996) (lf 6420169582758764707864) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1515671) (lf 8265006131814288850990) (lf 1515671) (lf 1515671)) (node (lf 53332555816989) (lf 120956211920916) (lf 53332555816989) (lf 53332555816989)) (lf 136905641238713)) (node (node (lf 121508719763613) (lf 9298275989428408090648) (lf 121508719763613) (lf 121508719763613)) (node (lf 95509714830349899516968988) (lf 9372026958916594040896) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 15504007331) (lf 108862389141536) (lf 15504007331) (lf 15504007331)) (lf 70927023743073))) (node (node (node (lf 1543577607) (lf 3457321) (lf 1543577607) (lf 1543577607)) (node (lf 99517145063587) (lf 9150593952646429409308) (lf 99517145063587) (lf 99517145063587)) (node (lf 98530627489893313900199942) (lf 6936642381429482881036) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9150666052578913616040) (lf 8781532987974186729532) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 945840594210685075) (lf 3375457) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 4094009357) (lf 9371954888128416448552) (lf 4094009357) (lf 4094009357)) (node (lf 16175079633) (lf 8707529813608332689422) (lf 16175079633) (lf 16175079633)) (lf 141303419363537)) (node (node (lf 17044376608787) (lf 7379409281792660979736) (lf 17044376608787) (lf 17044376608787)) (node (lf 12953526453) (lf 9298023803242437673012) (lf 12953526453) (lf 12953526453)) (node (lf 1826911) (lf 8560226080294565445652) (lf 1826911) (lf 1826911)) (lf 17114816699)) (node (node (lf 52231030431759) (lf 8412471988117571960860) (lf 52231030431759) (lf 52231030431759)) (node (lf 103915996946589) (lf 9371981927318366765128) (lf 103915996946589) (lf 103915996946589)) (node (lf 125909316706469) (lf 9445669802431304302624) (lf 125909316706469) (lf 125909316706469)) (lf 141304359002337))) (node (node (node (lf 9740205143286557491204) (lf 3522871) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 8412526037914533249156) (lf 6862945487022662680606) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 57729796874309) (lf 8707556834106585333772) (lf 57729796874309) (lf 57729796874309)) (node (lf 13429734148749317144620) (lf 129755526299716) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 117110136283283) (lf 3309933) (lf 117110136283283) (lf 117110136283283)) (node (lf 61026049777679) (lf 8855247897879028072492) (lf 61026049777679) (lf 61026049777679)) (node (lf 134705007206549) (lf 122055320911886) (lf 134705007206549) (lf 134705007206549)) (lf 2056403)) (node (node (lf 18143888236557) (lf 9297942723055982067736) (lf 18143888236557) (lf 18143888236557)) (node (lf 11585104751533025091610) (lf 8265096210403906191418) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 139653010940062) (lf 90170288537626) (lf 139653010940062) (lf 139653010940062)) (lf 141304224522429)) (node (node (lf 122606218043535) (lf 7379481341585722294300) (lf 122606218043535) (lf 122606218043535)) (node (lf 4228243487) (lf 9150666047623862812768) (lf 4228243487) (lf 4228243487)) (node (lf 131407277777123) (lf 130852890460196) (lf 131407277777123) (lf 131407277777123)) (lf 3252619)))) (node (node (node (node (lf 548883) (lf 3490067) (lf 548883) (lf 548883)) (node (lf 106113677910169) (lf 8412553052910864777244) (lf 106113677910169) (lf 106113677910169)) (node (lf 11806492703664571351072) (lf 6051198663690790535176) (lf 11806492703664571351072) (lf 11806492703664571351072)) (node (lf 62129454227529) (lf 127556637229126) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 10671480967) (lf 3211591) (lf 10671480967) (lf 10671480967)) (node (lf 57727112224777) (lf 8265105202209998159902) (lf 57727112224777) (lf 57727112224777)) (node (lf 1941701) (lf 7231970430594467725324) (lf 1941701) (lf 1941701)) (node (lf 110621361578709332567638062) (lf 8191345275000580702288) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 14429642899) (lf 3219847) (lf 14429642899) (lf 14429642899)) (node (lf 134702322458773) (lf 9298239971626505338924) (lf 134702322458773) (lf 134702322458773)) (node (lf 6376104027) (lf 87970862596116) (lf 6376104027) (lf 6376104027)) (lf 16980549813)) (node (node (lf 85837127663781805736280076) (lf 8855337958876459368472) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 35738221977645) (lf 9371846814931498893376) (lf 35738221977645) (lf 35738221977645)) (node (lf 141302345490593) (lf 120956614574106) (lf 141302345490593) (lf 141302345490593)) (lf 1153061709118554302))) (node (node (node (lf 4630683653) (lf 3490077) (lf 4630683653) (lf 4630683653)) (node (lf 811043) (lf 9150485866255372320796) (lf 811043) (lf 811043)) (node (lf 55531042054213) (lf 9445615746041636225032) (lf 55531042054213) (lf 55531042054213)) (node (lf 136905372803301) (lf 127558113624156) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 114359947870344) (lf 3359063) (lf 114359947870344) (lf 114359947870344)) (node (lf 1044936279962452104) (lf 8855301938875533361192) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1712209) (lf 127552744914956) (lf 1712209) (lf 1712209)) (node (lf 70926084202577) (lf 9445732885811436437596) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 84122774184073) (lf 7379400274593406222360) (lf 84122774184073) (lf 84122774184073)) (node (lf 104465954029718) (lf 9150593962542034059310) (lf 104465954029718) (lf 104465954029718)) (node (lf 68725987057749) (lf 130851816718356) (lf 68725987057749) (lf 68725987057749)) (lf 140754200461496)) (node (node (lf 8117414157133615939724) (lf 7379409283991684235292) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 139101174472891) (lf 8265096218100487585864) (lf 139101174472891) (lf 139101174472891)) (node (lf 55531981545509) (lf 122056528871456) (lf 55531981545509) (lf 55531981545509)) (lf 70926889590881))) (node (node (node (lf 4764917767) (lf 3309867) (lf 4764917767) (lf 4764917767)) (node (lf 125906229436579) (lf 8855464061865049227292) (lf 125906229436579) (lf 125906229436579)) (node (lf 127008023044231) (lf 8117234002149041668108) (lf 127008023044231) (lf 127008023044231)) (node (lf 893035) (lf 127555966140476) (lf 893035) (lf 893035))) (node (node (lf 46731190509587) (lf 3375461) (lf 46731190509587) (lf 46731190509587)) (node (lf 59926403915789) (lf 8855473075661373751336) (lf 59926403915789) (lf 59926403915789)) (node (lf 117661972979858) (lf 8117261024846317568014) (lf 117661972979858) (lf 117661972979858)) (lf 1153054011731837136)) (node (node (lf 10404368998033204142098) (lf 9150296712871999160344) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12953526441) (lf 9298059832039456702516) (lf 12953526441) (lf 12953526441)) (node (lf 69825498701855) (lf 140747421515796) (lf 69825498701855) (lf 69825498701855)) (lf 70926889492541)) (node (node (lf 88521357615255) (lf 6641602571436743295004) (lf 88521357615255) (lf 88521357615255)) (node (lf 7084401006900703232156) (lf 9298276015816687157320) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 128108474179749) (lf 129753110380576) (lf 128108474179749) (lf 128108474179749)) (lf 141304224751857))) (node (node (node (lf 11342651529) (lf 3506491) (lf 11342651529) (lf 11342651529)) (node (lf 6912548903) (lf 9371720695450234617886) (lf 6912548903) (lf 6912548903)) (node (lf 128106595147973) (lf 7674566187574735667212) (lf 128106595147973) (lf 128106595147973)) (node (lf 139104396091621) (lf 8560280149878373056580) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 117110136316053) (lf 3441009) (lf 117110136316053) (lf 117110136316053)) (node (lf 131404458745999) (lf 9297996777246626889772) (lf 131404458745999) (lf 131404458745999)) (node (lf 1098999269653364884) (lf 8117414147233648443406) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 8389599349)) (node (node (lf 33537051025429) (lf 8264952076524132401176) (lf 33537051025429) (lf 33537051025429)) (node (lf 138001528610971) (lf 8486466146488078221370) (lf 138001528610971) (lf 138001528610971)) (node (lf 53332690051153) (lf 108861986488346) (lf 53332690051153) (lf 53332690051153)) (lf 9445872513899808129212)) (node (node (lf 8191210140627843072142) (lf 9150368772665060474908) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12953575583) (lf 9372063005305799114848) (lf 12953575583) (lf 12953575583)) (node (lf 128108608413863) (lf 127554355527716) (lf 128108608413863) (lf 128108608413863)) (lf 3383707)))) (node (node (node (node (lf 1335429) (lf 3375385) (lf 1335429) (lf 1335429)) (node (lf 10805813401) (lf 9297996768450533867548) (lf 10805813401) (lf 10805813401)) (node (lf 106115557171361) (lf 9445426594857286320136) (lf 106115557171361) (lf 106115557171361)) (node (lf 57731139051561) (lf 120960238452816) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 10805698701) (lf 3260747) (lf 10805698701) (lf 10805698701)) (node (lf 92919941079177) (lf 9298167906335885885470) (lf 92919941079177) (lf 92919941079177)) (node (lf 1941645) (lf 7674728317161321299980) (lf 1941645) (lf 1941645)) (node (lf 140203907735727) (lf 9445732879214366670928) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 7895918115861830975622) (lf 3539325) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1098979476296204436) (lf 9372080991117006307372) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 8255168603) (lf 8560009907512451268628) (lf 8255168603) (lf 8255168603)) (lf 9298276040562678857908)) (node (node (lf 121506840682651) (lf 8486511163792654336024) (lf 121506840682651) (lf 121506840682651)) (node (lf 68723839311917) (lf 8486511185782886891584) (lf 68723839311917) (lf 68723839311917)) (node (lf 1153045214564941984) (lf 8560280126788628873242) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 2105473))) (node (node (node (lf 13221568645) (lf 3490079) (lf 13221568645) (lf 13221568645)) (node (lf 1351717) (lf 8412670146501176623132) (lf 1351717) (lf 1351717)) (node (lf 11953940565910645915652) (lf 122054918258696) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 136905372803241) (lf 129757271130206) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1812127763) (lf 3490135) (lf 1812127763) (lf 1812127763)) (node (lf 7181033507) (lf 8855337967672552390696) (lf 7181033507) (lf 7181033507)) (node (lf 1513271052884099144) (lf 8560280119092047478796) (lf 1513271052884099144) (lf 1513271052884099144)) (lf 70926084153425)) (node (node (lf 101715094446217) (lf 8486204919017992585240) (lf 101715094446217) (lf 101715094446217)) (node (lf 3825639449) (lf 8264979113515059462196) (lf 3825639449) (lf 3825639449)) (node (lf 12839492374438441861204) (lf 107762072190996) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 8523849851)) (node (node (lf 18144022454287) (lf 9150296715071022415900) (lf 18144022454287) (lf 18144022454287)) (node (lf 139100906021037) (lf 8412724213885960978504) (lf 139100906021037) (lf 139100906021037)) (node (lf 64328745918533) (lf 8560136014899087638560) (lf 64328745918533) (lf 64328745918533)) (lf 70926889394241))) (node (node (node (lf 13355786375) (lf 3391797) (lf 13355786375) (lf 13355786375)) (node (lf 125906229469349) (lf 9150620974244193681436) (lf 125906229469349) (lf 125906229469349)) (node (lf 126458200121478) (lf 84671790792716) (lf 126458200121478) (lf 126458200121478)) (node (lf 1941613) (lf 108864805060676) (lf 1941613) (lf 1941613))) (node (node (lf 46732801155093) (lf 3359079) (lf 46732801155093) (lf 46732801155093)) (node (lf 129753983254668) (lf 9372026945722454507560) (lf 129753983254668) (lf 129753983254668)) (node (lf 64327672045637) (lf 90169483231246) (lf 64327672045637) (lf 64327672045637)) (lf 1007715)) (node (node (lf 102814874558611) (lf 9150341748868272947224) (lf 102814874558611) (lf 102814874558611)) (node (lf 16711622825) (lf 9150593965840568942644) (lf 16711622825) (lf 16711622825)) (node (lf 105785658228184424664121374) (lf 9445777882225291624468) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 114852675792889672658419772)) (node (node (lf 88521357582479) (lf 7822194192156302082076) (lf 88521357582479) (lf 88521357582479)) (node (lf 9298010295745849426076) (lf 8855446078252865290324) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 9003074085041039229124) (lf 9445723845626832846880) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 9482770506747171700960))) (node (node (node (lf 1155085) (lf 3408193) (lf 1155085) (lf 1155085)) (node (lf 11745435815) (lf 8264952079822667284510) (lf 11745435815) (lf 11745435815)) (node (lf 128106595131529) (lf 9445453618654073847820) (lf 128106595131529) (lf 128106595131529)) (node (lf 16175177901) (lf 8707863109667572662340) (lf 16175177901) (lf 16175177901))) (node (node (lf 7822122132367603810436) (lf 3473779) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 130854635823246) (lf 9298023798844391161900) (lf 130854635823246) (lf 130854635823246)) (node (lf 1761367) (lf 122055320911886) (lf 1761367) (lf 1761367)) (lf 8389566565)) (node (node (lf 51131384569883) (lf 7822257240352062128152) (lf 51131384569883) (lf 51131384569883)) (node (lf 137451571470490) (lf 9150593969139103825978) (lf 137451571470490) (lf 137451571470490)) (node (lf 53332689952801) (lf 122056126218266) (lf 53332689952801) (lf 53332689952801)) (lf 70927023726687)) (node (node (lf 53328528793629) (lf 7822230220953321111580) (lf 53328528793629) (lf 53328528793629)) (node (lf 17114325179) (lf 9150666049822886068324) (lf 17114325179) (lf 17114325179)) (node (lf 1044962122311188646) (lf 130854501072956) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3178765)))) (node (node (node (node (lf 89070240841860) (lf 3522841) (lf 89070240841860) (lf 89070240841860)) (node (lf 12953329817) (lf 9150449837458353291292) (lf 12953329817) (lf 12953329817)) (node (lf 869299194305118368) (lf 1114120) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 66527500509225) (lf 130855843250256) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 14027071631) (lf 3244369) (lf 14027071631) (lf 14027071631)) (node (lf 128105521160357) (lf 6862999535715749363752) (lf 128105521160357) (lf 128105521160357)) (node (lf 7449747535) (lf 9445615748240659480588) (lf 7449747535) (lf 7449747535)) (node (lf 139654084812974) (lf 129757136912476) (lf 139654084812974) (lf 139654084812974))) (node (node (lf 18143619751945) (lf 1080987063388209219) (lf 18143619751945) (lf 18143619751945)) (node (lf 516119) (lf 8264979110216524578862) (lf 516119) (lf 516119)) (node (lf 104576584825608357357961242) (lf 107762072190996) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 1693423836756607032)) (node (node (lf 103914386186381) (lf 9371954879332323426328) (lf 103914386186381) (lf 103914386186381)) (node (lf 68723570810909) (lf 9371954901322555981888) (lf 68723570810909) (lf 68723570810909)) (node (lf 6913040483) (lf 9445777885523826507802) (lf 6913040483) (lf 6913040483)) (lf 70927023841345))) (node (node (node (lf 13221666949) (lf 3227941) (lf 13221666949) (lf 13221666949)) (node (lf 55528894308389) (lf 9371909845535072895004) (lf 55528894308389) (lf 55528894308389)) (node (lf 1026937276696404100) (lf 78074720927756) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 9150666052579048063144) (lf 140753058660456) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 14161191059) (lf 3277149) (lf 14161191059) (lf 14161191059)) (node (lf 1342130966965354530) (lf 8265096200508301541416) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 1843409) (lf 9445777877827245113356) (lf 1843409) (lf 1843409)) (lf 141303419363565)) (node (node (lf 828746454143238280) (lf 6198817661073102192664) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 8120705081) (lf 9297996781644673400884) (lf 8120705081) (lf 8120705081)) (node (lf 12839492374438441811996) (lf 9445615752638705991700) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 8255266875)) (node (node (lf 17044242358287) (lf 6862945485923151052828) (lf 17044242358287) (lf 17044242358287)) (node (lf 139101174472885) (lf 9371954905720602493000) (lf 139101174472885) (lf 139101174472885)) (node (lf 107598678076773038304034852) (lf 8191237162221244547104) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 70926084087873))) (node (node (node (lf 13355901063) (lf 3522869) (lf 13355901063) (lf 13355901063)) (node (lf 125906229436549) (lf 9372026939125384740892) (lf 125906229436549) (lf 125906229436549)) (node (lf 40136939708425) (lf 84671790792716) (lf 40136939708425) (lf 40136939708425)) (node (lf 68726792478765) (lf 8560226106682844512324) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 99516071190675) (lf 3506535) (lf 99516071190675) (lf 99516071190675)) (node (lf 3154436111) (lf 8855220876281263800364) (lf 3154436111) (lf 3154436111)) (node (lf 12544308434414017740820) (lf 108861181181966) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 2056437)) (node (node (lf 102265051635858) (lf 9150359763266782461976) (lf 102265051635858) (lf 102265051635858)) (node (lf 34638710399003) (lf 8855301948771138011194) (lf 34638710399003) (lf 34638710399003)) (node (lf 140202833862815) (lf 8117288053041151606810) (lf 140202833862815) (lf 140202833862815)) (lf 139105067180221)) (node (node (lf 122608365609119) (lf 9297933718055750565916) (lf 122608365609119) (lf 122608365609119)) (node (lf 4362592303) (lf 9150612004428334268512) (lf 4362592303) (lf 4362592303)) (node (lf 61029942616135) (lf 1343524) (lf 61029942616135) (lf 61029942616135)) (lf 9482770504547611443392))) (node (node (node (lf 1206988891270258692) (lf 3547567) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 15503515811) (lf 8486340030305348829214) (lf 15503515811) (lf 15503515811)) (node (lf 876623) (lf 114358605185036) (lf 876623) (lf 876623)) (node (lf 1135039063399366828) (lf 8781713136357328388164) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 7822230220957885309060) (lf 3375481) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 11363716797751741415444) (lf 9371846803936382615596) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 122609976631447) (lf 5903651739295679725588) (lf 122609976631447) (lf 122609976631447)) (lf 7852564533)) (node (node (lf 33537319477261) (lf 9150422813661565763608) (lf 33537319477261) (lf 33537319477261)) (node (lf 35738222026797) (lf 9150620990736868098106) (lf 35738222026797) (lf 35738222026797)) (node (lf 70925010313249) (lf 7231970438291049119770) (lf 70925010313249) (lf 70925010313249)) (lf 141304358985951)) (node (node (lf 53328528777241) (lf 8855247889082935050268) (lf 53328528777241) (lf 53328528777241)) (node (lf 9371810785588751483038) (lf 9372081028500401651824) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 66527500755045) (lf 120959433146436) (lf 66527500755045) (lf 66527500755045)) (lf 3293453))))))
set_option maxRecDepth 524288 in
private def p27500 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x324a6adcd5b02ce06046c04d5b9b6a05d46ad48e98fe21fe648787f8917f22fc474888698c7365465a817718c536560b9818b1b2940d60e88ff495bb1d4c3344ad995b22b143d18adca0671e0c177869e98ab0fd41ba416998aa05fc0b4818318c13156819818b02ee3152819cc7102e6357a818c57f0a7540be19282f2a05b18c413348db920a236a812c013204940ae0a9800d057d23d647a86dca05300e40cc80bd01f9409e00d8264a04b006c1304837919a20da811c02d0b623b92810c7870dd5238e7fe889c80db238c487889c80d701b4000806aa03f0cac20f501d8fba1f5c1a9841e902323f4408501b8166054a464c90311912086410890d110122ce48288b2a03309dc179501786b20cba41ec873107940560ee8fe8a027046407b4fe98b1e3fa2808c78b0acd403e363900d8f021a7a3b8c7030ee1402e3a28372a0130d4420f50078ae214ea802c34f0841400e09b832e900321cc400500182e601f27ffc6c30efa1a7a41dc8e910753ff648788bc9ff7024c02880b09ff31e042c385669fef060c29d4ff5817a056a7f9c02100f53fc623f8fdc9fdf0a7403a4fed8cee19cc1ec47278e4e1baa7f5c02100d1209647488249b7715f46dd4fe98f02159a7f3c03700e93f963ae87630dd53f8e02b847108a93f8611b82d69fbf1b0c2f5869a9fbb3f5c03d4fdb8ea60b440c586691d9201f27ecc415083a0cba7ebcec90cd13f567e080929fa710641974fd19d3615f46e54fcf8bd611bc22a4fcd8af639aa7e5c1dd0ac93f2645288c1096a11f429c4f75805a3dd27e3cec308a93f16151813700e93f0e014817900f13f060eb81db065d3efe1378eb49f7b15f425d4fbb9d92199a473c8c511cd3ee6020843e9f6f043c2834f3387ee3cca7dac0bd003d3ece1ab82ac9f6303a47d7c34b06293eb66358fab82ea36b27d4c327064607c244cc89909053e9e441889c9f4b00b47d1c07b1f4312d47cfc80110e622927cec3f506e13e6e1a6872e8fe723f43f94f99921e238a7cbcc811f2b0b2c7134f939e6a0bf27c8c3591dbd3e3e31b8f809f1b0fc43e684249f1706dc6b94f8986a610927c1cf8318ae3e1e0c08d749f0b05241b34f8382ce05ac6414919923624627c0c3570e593dfe28c81c3029d3df619584249ef7086c2114883921e220a7bccecd0fed3dd67ba80788c7718ec27a4f77899614227bac4331ee72004439888a900f224447e88069ee3230c486889a90fb21f443f891690b3241442c4f6f81ae0bf2434c91b10d13db61fc82f09a0b05d46824f6b9e6e0bf243bc87708093da67a482fc9ecf0d5c79748f381a223cc17e4f658c661cb27b1c3ef08493d2e19c8f4a9ec30fec34e4f578de63b1439088af9eae22ba76bc29306423b5c4214f5f831634d242fc18918c11fb63f6885e9ebb1d0c3c648a9922622a27adc3bf068e3d6638783149eaf246c47f484791e2211a43cc87912072414481412982523d563f589089ea718c47a8c4c50da53d3e390884711e2241a7a6c34706293d2e39082fb1e93215c4804f4782e23152372c6e50ed5340e68181751a653d16387876c9e871fb443e4f4187e2109279fc5a50bad3cf61f583709e7722d446ec8f111b93ce6384834d0e5923ce79b81268fdf1fbc47986dc9e6f215c40c4f3590ee215e48988569e671d1c3c848618fde218419048d79236235a798c12706423b5c40b481b9036241443c4f2f8e061cb267fc18119fd3cb63a186ea9e57045c197481d82ea059c68a47eb8fd62072794c7470dd53c9e16182c519113b063a38ec098f337941658c789e4b08f41494f2391ae246c4214f218596193c3344f1f923622ba17bc7430f1d0bd617a832905ed3c76085813e9e3708c4143481391d2204a78cc4cb09e11dce0e981cf065d1dbe3b986df0edd3c5e3a283769e2b042c789c4cb0a0d3c463828efa90eb0f7c213c40d06423b5c43a41438dbe1b9c277413b82860c9c09d4423884e0c8c2114f0f86ae1c1c3984f0d973e2fac3dd8bee9e172e8c5fd879f17f93c2638885d69e0f0fc43c84f0586aa0ab2781c7830fbd2396472888591fa2212780c34f055a0ca4210485386a61cca175c2eb0642214c482886489eb0d5c39944ed89da1b8c27a4eff8dbe1b9c2754efd82160502157c10d1d850aa61548325055d3bee1ab87309df30d643994ef786b21cc277ac2830b4a17d2779c7050e553bc6089856107fa141c37387909dc31194770484b921a212a777c4290b62009c21a4eed8b62199a775c7fd1dd323a445f4ee7885216e421a484f885216e401884348fd31fa44274ee5886a1f9e3f3888490832314420484d921e2132765cecb109920fe015883f00f53b8e3a9866a9dc301240344edf8e061cba152c35705493b761a884249db713e436e88b11db3244c47a47e78fce1fec03d488d921a223276bc91b10c13b56425890d0fed3b4e026808a9da31fdc401c90d10053b3e098832e9d9b24344104ecb921e2012764c8e7118a1ffa41fc2430ff623f441f4ec78b66199a465c8cd11953b1626484f89d8709ec1974ec187ee0de275fc3f70e8e0dd212cc24904b2007a5fcc3e103fa1032568cebf17f218445684ebf8bfa180c569462d84f617d22fbc27b0c5a11342fb4ebd842e06ca75dc33304820e3c17d4eb98216141a75bc33306fa101a75ac59f0bc53ace1228253003d) (q (ReplayFast.packedGroup 6 0x450a8a2c04900f21fdc3fd888d0fe6450e2248607207d4506333913f9d9201ea89ec02111f244ee7cf807aa2731454431513783ba159a770c6031dc13fbe09b8feea26b12ac0de808ca26717bc197513190064482897c01900e944b64058898a25707947fa511f8e26447a894c0bb065d43c616e90f0a24f1d141ba42eb87c60baa85ac4a521694496433890aa247193c4075121809a129c0445013804e10cc8098066a06f144c288802708be111c0338105206d404e2689012a06f10cc21a84470892135c2cf8eda89cf139c81b511f84ba0c4a88ec64f10c5446e32782baa1ab057c86a815aa233136484d9117917e421a88ac74d0afe14fa889c3390e3944461728ed2a21f0cb4179510d81b6002403343f78e8e0fdc3c7510b87ea057a84dc02f213513be26584eea2131e042b551078b9e099a2d3c27f0b4e08d2151c13d00e90a6e14d82a2a20b1fe47e151038e161762880c4a9101d42ee85d807ea1ff0fcc1b950fd85de024c1fe86a2a1f70bb4177832ea1f3079c87bc1e9065d421e2b99086a1eb0674879c0bd02bd43c60da8092a1df02fc876c4fd099d43ae127801e91d305e44748364a077195415d405980b2016c19745df894a177a28ec1e32075146e28d851d09ba43a64568892915713242cf84dd0b76234445550e784de3c8c7df48b1899213e426e88a91161202628a81b71012053a872c01b04cd3b5632782cb057e3b5403e50e38a02133a870c12f065d437e030832ea1bb12ac0de8088a1b70fd41b950d9809a129c0db816721af02247688078a1ab0fd480550d3851e3b82868c2cb11e9433e0228066a19b00b42d88ed9a17601e21b2c11f00cd0d8e1b183651db1432e2f58640a1933dcc82c4f9b8e123e6a863c34f054d431625581c30119430e05e80f52183091c00f50bf81ea1c5407b50bd8e8a315285dcf73086942e640290b78ff201ea85ac65510c542ce14480689f8b1af47e250b1817e133a403c01d04c903fe22488071da503e607f801501f142be0e88092a15b167c13785e30dfa42ae46c88bb0b7542a601e8265003a03da853c3f3201523a64748078a14b061c26c8f74a147220c3f9823d847a3fca850c45d2139427e3b086ea920b1ffc3fb87e91006241284ec5b50869426e26c8432a1331fe403e509786920c5284ac7f700fd424e3f087df0e861e52848c2070125423e1fb87470f2921962dd88d110c942363e2876ca1173b5415d50898a2a054a843c50f0a713b3e09c8ecea10b140c08b5083911642064008078a0ff16d42358434847b00b422f903f047a10d283ec70d0ed941ee3f482baa0f31e042b15077816605c40a74111821a044400f482590060222404c8251012022283ac65d0a7941ce11582ba88a317ac228507191021454407506f9e2a114a836c2bb10a22262835c7810bd60b7435045c38466170a834c78b065d419e0c98ff4a0cb1b9c284506389ee112a830c231003d417e27186eaa0bb061c014807e9e97120429d45d583263d2a2e3c5c70baa1baa82cc4d9086d412e38286230b4a1762823c7810fb923ae01e88eaa08b172c34650239d9a1454811814ea06b3b3428a81532047003c407501b8a2a406a2efc5df08913f3e01080789f8b17ac34e4fb7808a02222f3c12d026a0cba2e1c5c30bce16a27bfc05d01253d2e05e80f69dcb01c42294eb78ace24763a383f706e5246e0e18f7f122700240444911803a03d2487c5eb08a9243602e8fce920b022c00582ba91fb00b477248fb8936412a47cc49b208d23de24d904491eb10a481148f18dea3d2a469c42920b123360198fc4903b05b440e4433885210ca21bc429086d10c62148430886b10a421a444b8856112a222c42b088911262158448888f10ac223487f87ba3ada439c1932069212643f8848903f21fc40f4321920a0c82428c87310a1209e4398826902b21cc40a480b90e6202a431c90f10c5004648780108a3f233428f40b9919a02e245bc8cd116d22b646688ac905f233441748d191e2234a462c91311e91f9648987e49187244c48848bb92262342435c91310d520ae489882a9063246c4184897918a2472438c8c510e1224647e8890901f243440747e3921a1f8a44ac90d11851b7647d86dc912723e436e486591ee1b7228fc8bb0a3d120e44b848290c72254241480f9126120a190c8650641203643183208173203c05c47e5901a02e2008c7e500211f8e3f1801091cb10a423585b1004e2392769c4a71da53d962668fb69e230d5c7b24eef88d63bba75dc6ff1d7518ce3198f1091d70cbc09a830701e9172e46288ea8b8317042e586ea8d1f1ddc347505b8b123f2a828c04d08561fc4402888f00ce01a4044808b088e04141f3826d20a1416601682cf0b723b9282ac05320a9415e2ee8640a0ab015419750538c921a3a828cfeb00ce3b5e1a08ed6a09f16242b24f239e460a4a472c43511ca199a826c45b005a412425b504b8042412a3fac8730fe9412e8229049913a1fe403c504788c212da822c463096d410e23e90418ea614ea81fc0491fd53b6619086dd1db2218a81ec29f065d09ae16c826384d6005c131503b83c20cba45ec8bd121e20e410242a385460cba433c32110fe219a3b8c7dd0ee21f7a411c90f104540e600e80fa8c8b191c32285a50bf140de27086ea9b2b00d4150826a9ab7356c6368c5902d6) (ReplayFast.packedGroup 6 0x14ea8a7d14f0965012e02581bb0111491e85f84eb01ed409e0099026a1a70094869524580ae1152921c4a1008a12dc920d14900d148fe3f482bea47b03040e7815aa4770d2418852398616098291bc05d121d48d60cd912aa467068420d83d8a4630a5c1188260a45f02ec09780faa45b05d40a7522b9dd601f2914c5d10b8a1baa913d1950c951a46451889b0b9622542ab8553036a13dc049845705ba177434852258426024a911c56f2443127425c48b1893622c290fc037087d48763a986491fad442e24f909b1f4e442a90dc3e510cd486611888ea9dc3009c44e889b113e220c44687f31dc210d290bc49f0d5612e28cec4a723392196324865310c9485623391c12395484e132826304660c3437552118a2a05ac0a7520f830615cc287904080db01b4333520d804e11a4219520b805a10ca8cec88d100601348ce808909ee46ba116c22d1d6948260248448a40f172433f4ef58c423bd2840c53b21022302902c4fd018a133a901c7650cfd45ce8d4807c85d70bac15f431b866e45ca095c1071d890496095831b0249480619c871ea1bf017c86f51ff805201e47cf91baa3fb246c3fb51fb92161c828fcc6b7097547de0b9891aa3eb01142509153a2a6019a8f9c04908be019a8f8c4a5088d47be00e801701f540e601e903904d13e867a782929437132426e496b86e6057a450c8a1096924b650d892d01a625aa5a0cfa100f125ae0688b40925b24b44b580d9130947b60b39074a3d7017422951e988d212d28f3c01321c947967a482fea1b7057c86d815aa3c700f407d91e1803a099a8efc63905514776253919c943724b44f980d71435476e25084b4a3b306ac07c51d78de61c7a577c34502060c82076c0ed01c2007a570c39507360e2c59849d395c22b8c4e7837d13a52b8e5708381070e2b8a575c5eb0d3a0bc402e850708ad2b864e88ae107222baa574d1d715ee2ba41be8aeea3af475c575838915c5475e1c1839315c124660778918a3ab11a40138066a3a700b403d51d18942022a8e7c1a70ece151248dcecd100612ac48d51cd8ff2227425b51cb8b62119c21a4ed9805a3b628e4c10f003d246638a8316918f2464463487584da21d28e3c033007202aa8e2ca5313f60e2450751c3894212da8e0cfa7096d2ad601784328c1f183c55a51138dea444a8dfc7ed122d29563058a54a37b00b43f38432a377126c25b51b9808a01a28dbc05f08a944a601e80f4987b10a40c28f7491fb10a447e4bc399d230f447a8cdc9783118c61c48e588d22392314c6290e61185e01e912901ed183e5e086170c3a183c566461797822b4c30b8bf69783186430f861315952ade82a8074956b2ad455b8bc10c2a2f2255bc6110c362f0a55acab71572183455a51b58c92127c40751b38976199c22c85ab087d46c60da84f70ab146be0da8564a35b05d428a814ea357061c32591a99dd614e28d3d19308b6469644e88832135468e287849d10c54686026844898ab1d1462a519f805a4552476c80111d93f5e7eb807e832f065c0ad519d809a111a80dc1d50ac9037680d80dd071214f283bc51520ed466e45f853ca33310cc8cbc8bf0a7146567cf84b8a327116c8a6464d8c9e0afa325c029030e01e20e0c049088d06fe01384290a2a227444d889f1106218c40187f30866192c326808900ce01a426b84d3118a06fc0e0834104da20328c8cfa70865463e0ba9075805a01e240cc429005a13640c380790fee1fec3fe880f110a3ba483a84368f1b1e4c3c683230dbe1cba38dc6f10e3517d614185f48dab041419b8127102e206478f885709f21b5417e427d803e09f4197518d92163d0c5fc518b8026006c13451898136307a8c3c47500ae243a8c2c45b096918ce3198f0f087d3bee3ef87dd0e063bea8c1c02b0b6645028c0c42908d223f28bfc6f50e4145f637c833d07263dba8bdc6f3024e3d5438f51798d261e4a8bbc3e1081145d61e58fb0a2e7035c0934c5582aa31528b8c49d096645be7b88552a2db1ec419f871f10f21022472ceef11ca221423f889f096d45ae25084b71016022a8b4c7430f21401e2879006a1cf070c28c912d01113b9e3fd87f9110a3b9c8738434a2cf00ac167807aa2cb127c35684b6a2c7202c76951618ade12ca8afc89111ed45760c0904922991e561fe8794a21715ec35784b28d731ae447782bb91b622cc2f186db09f108b61168271057508be115822f045a2112873c0490fe2223c033806908920d0487350378092143c81b48e9847e0bec149885b908e216a45dd10b1fe9211614988450b7522c602488e9004e10a43f8888f113a019c22384b5023a15dc0ff80791eea1fec45888850dfa10d2291c5230865211645d88448b0f161c83c436580460d9282fc4e920bd456e0cc8ff4a2b3455c7cf914ca2af00848aac18100f1454e8a484b4829721343fc864f0596218c03e807b0296001415f448389063ba429b5151832607547fa4825904a226a405c80b1149453e407889aa29b15f425a514b8d66009486988f922931fd445247e580221f9440651478c9e1acc024849b11f2227444d889f1f3222343f986671dc33b8422451458936451447d483f851e0b0c41f5143809223a601088e89083402c0b042438ffe1fdc420888d0892181c2fe8242a27b126c010913d216e450a448c891113d450e02487f1111e))) (q (q (ReplayFast.packedGroup 6 0x1e1c3a45343a686099a9a0c03b05a64d029a1c01d01f94d060d4830b267f03f499ec01d04d1033606687e2a677066487950ab8b3e42ac2f151d991ba241a46cc8c511b23efa1aad2f7016106ae0d5830b086610d426885ab23b203f41aa91e0a63304dc98c50f7a1f6024c2f690f6a67314548da510f8656443a99bc88911ce19b299ac89d11064cce4278ddea663213488d532f8182007a996c5b91bbd383624d849d1c194cae0179214862309441a483c706214ca656093278c2a2f9a992c033025e02ec07b5323853a0a5c19753218b564c7298fc19b02bd4c76132826706160b6245bc8b71d894c6e084832ea6330c1c8945317825e02ec08b50538eea414a839c64f058a41ca7d3cfa7109d4c5635986ab1c7938fe35986b51c7d4c4e3598e24a62315dc7e8513388ea23348998454a61f0fcc17952ff806a0a7497f530d803a09828ecc30b23b14c2e0f4930985de3dfa983c51502d614e2982c0bd0076007c8ad82310a394c0e28a924b236a226a980c2d3247140f614c903ca047492c811889a9e3703040b045ed8bda3c6a97cd2f91c294bfe18382608aab06e428c855490d70d9c435880ca5fb02f40cd9128a5f34bdc97c52fb8b9a1baa97cc469183d4bde04a8c80a5eb00d416b4d5f986211a461cc467187133fe2bf84030409207640e8cff02f2061c6af4cff903a33fc68450eb84be43aa403c015100d4bce0d992c3035d4bc6016817525da4bbe775807ea5db14540ba853aa5d70794049801902c134560e8815c9a2334540c581871a2134566da81851a29465e26c9197213548fe26584eaa0ef00b40b98361247e01fa410d09b104241da7b9cf7321354ba60168dd9a27612da6eac56f0af6376268bcdd5030e345a81dc22b20754b9e0c09086a5cb127c35684b2a5c712940e052e18936012477052dfa5524a0296ec49d25b714644074c319d1611ac61851018a1e195488052d98ff61fcc3fb888d094640fc3019208821b043408491289d5f15dc2c08eaea5af116c25b52d588b646ea969c06301614b4605e819b007a0c2c07e52218aee4882967c433259b3e9c25d52cb913a488a964d19500f14b1e23d8454a58b0c0c13152c3817a0582882d10509754b06089832ea57f0f440aa83d8a57b1d948b452bb8b6a4a9a347c4a90d1d4ae6016845b255246ea95bd28511354ad621a92b39f4e4a32928c1090279491e2d5874b0cfd48761858262a327043c923503582ee40d2873c2d1243921d619d88749ef312ac873480982d6202227dc6f509f52b8e0ba8f7890fb1ec443e4ae195c22b8a8c1c49b232545160109144a2f70d148bd513d859e460a7a4c3391e9142862c79250978311845e0500185a24002232c4652279421601890a0a0ff009483f405f80be4212852c429214941660179058a4ef17f493b522f806648ba918c0352461468625391a08c531c1c31451cf8b22473a8bfc33922fd4ac60ea8fe89f7f180c7df52af83d20fec0494919869624628bac70f22e93dde0858f769e231c1478852ad8caa0afa955c4b725533e9c21a523f8ffe195491f52a788ce10d47d39164a54b119c8b245298a521992951c50f0aa941b6161906ca53700f494d52a189a23d82923c10b0a02491a94fc5e701e9430e01980bd0266064c03a80f50692430c1534f61806604cc2ea462d9ec21a6a312c5a50c4a18b291cc03d2471432601690c90c9548563599214a53b15ec25c529b861649fc2f39128a533173c7dc4f7588523dd20cec19d1fe94a5e02491d4a52b46948a651198936118c904505d82fa44620acc19506d2074c0ac4f739ee64172949d24b1f3e4932948d23d065d4a3e22d884ea51b12742b784b4a5031274940528b8a1e14ea41fc22b0b6a20fa886c199017a404a40ac57d08d2009c26c811f02fa3f243fa8815221944ae0cc912aa5131c1c3955287893e1aac25b52858856143c251880e914314e424e8ee911414a0e84d8126a50315dc25a526589424532900c50f2201429e35988f8915f0edc85344fb820a480445784fa8a83150421c84ec9e9349947a49112a4ff0184830527d821604f293dc73d0eb1356e37f82fc82d305a46ad412b8a9a04aa93cc71501de3eba93bc2710d0e3ad293ac6f10c2a49ce1a1871ca4e30d148eb526f8686186c391526d820a049a7b5c86910a9048e0688f6b024521de42b8876a4d73f8417d526984da0a4a933c6fb05f921f619f86ef07061cf4204887d0ead18de31b84f4a4cb1bd417d43138e1e0c4a425c6f524010af61f9837885730fcc34f415390963b3415e82b9090200340a952638e3e49863ac88c3120148b645184b8a2db1bbc8b64f798a2a48b47bc807ca20b441444e4e518596394292fc30b035936460de8d90862f0d243898257062d49761638df2a4b737f492cc4671c49495e2358e24921f11cc4874fab8e123eaa92ac2d51bbd494e1a683149f570d343984f879bda3eac6ae4ded82ce3e1a689cded02ce05b46894ded9a0e05e46ae4dcb85863e8a67bc2c31bd933466e58cd1037233da6e5c1c3036e372a62fc17118bd49463c281df0acd493e1e08422a49b060403e5163806a0c0c14e8260829f458c47c40b7816e040c0a7524b8afa12e2920c04908c6490447b524986960c427f7c0351fdd08d611a801e8d23017445186910b961204345503586c2195481a48e391c6) (ReplayFast.packedGroup 6 0x5e47e187ff0fee1fec3fc88e71022221444e91cb1c4a013c22c846908b6307c7048051006a0a848c3807508aa38a408c85dd0d56127c32491b50a92147c05a404f805a38546d58fc30ff622148e58e250ff222743fb888d02f201dc8de88fd1ee64a0437e84d50b5a388471180b122c238a402882a1230e382424d913b096a1ad42b68e2b20f23fe427b81e703ca111c22290f71ae6002c139804f06620d8c76a40819c2a010c01684290102026c60f8469230201ec3fb851b1c461274974865910e64b746b9451b808600b470a80810136307c03d87ff0fd211a43fb91810b5a16dc8de80c9085207748a88d730a3643d4327911b101e0b7424d8f7f1c11020601e8e15008600b4214807b0ffe1fec3fc85cb110a22748e58e2501021164234845b183e382402882a11fde461c03a84551c5204bc2ee85ef0d56127c3249217065e1524345856d1c461dd40f485668103010c0168e151b5601ec3fd88852396389403b91611c52020498e8e0881033854021802d00f61fe444e92811c46458471487fb110a472c712913b23061ad471080811c554706355849f23814586355849f1bb143d6016807b0ff61fcc8b044e7817a43d4968881906da139a2c4c05d03ba4c2c97c82ed0b114586005822922c14d362ee8642a51715cc945534786c2054a9a0c2771f654c768c380b0810300f401684350b5601dc7fc81e703d240f498e801b01013aae14e8ec29be33aac2da8df08a37145428d53358836065411352df81764d328b0c03d00ee23f496f8fea949f117c81f40cd819a019a463c51d1efd2066119801e8a2f194c28b880e8ef7185452745498c921aac03d87ff0fee1fe42e591b5113a1a2c2a484b88d0b1a142a940b5805a199c05a86688e771dec46385828a3f12e440c84810a4a19a206dc49f22c102d637b873b085e16b406d80b50166147a89dd13b237542b60169214a147227444f90a321594cce0d3854490cb194443253218c4e1b32982c0bf09d516262f585c30b12140c27e85670f0e1a5c37585cd0e4d4be60ee8092a5bf0a2499052db8d2e1a6431f40438086025c64051618c921a3245fceff06f114e684d88bf0a7143b6081917a8a73145426c81710a7141ae18380f8a053447444e928ca02715ec25d48b99172207c9414fd585de3f52393c32f207a1c9c31f4f238ea605dc29d4efd8092009c03481c108924a5c08290ec9db712748b0419783a2065a706c3ed084137de1f682f28087010c70a4df58c9248026d9c4cb1d7203d26d0c429111a40dc4074d6b803a44a23c9c649094a203a1aac649094a218a135c4d709a63b6a035c30b035200ec07c80fd023200740358289260106ae1f88792810343dc18381ab04d5010e97b92f906aa02040218d0f893e38a2021ce270102010c6874d21a382213a687d3351a41010e71380810852343c0218daf1b621aac32484951b5a20562b784b323462272021ce270102343c01d8c1f004e10a46d9889d1136227c24a8ffd11061fcc906843509a216ac40a93471ad6368405e81992052404c18380432609368669391011a5135ae3248da1268237d499c8d77241e35aa6face2d25b635d240ace331c7220549078d2f268237da6d9d281096e1aac71c4da19a524b6c6804d0f892a36846d88dad0d56343c25b4da789ee0702687c429113a226c44193392136343a6d0cc1f0852368444d93471c523884692933926a136868a684b70d5638ca690c4b70aab1aac714451f8a3e224a040cdab1c4e307c0408555004e388c99692de8aab389c60f80811a42017401d84951b4210b42149311269e47a427b864f113a226c9a38883112a48342688e230aaa468c6ba8d2703323bf26d0c49d1c4534866d58e0d0d0236846d38027242a2274441884f1a4237726d0c681046e36846d3d2811c4536867068027242a34847044d598a1e4472690c027113a220c21a889f0fe6226c446804924124a5c03488899f7e09bc0908f228103307c71380811a4236ac24a934b2666222444287e9113e12ec35286b30d6a377c7128e2b20d641ca690cd211b4e368424d884f11022214446889f038213dc24d88f723d21ad42b690791b6534866ef884f110a227c24a934b1ab247a2040cc1f1c4e34846d5805d085a4d3c2819353092a4d2c04084bb0d4a1acc35a8e251c5617ac3c0869a810301749858027113a220c6fa920d086a4d1c81e84d10b5643dc01d80811a494d4e24a934b23d222749a38429223a3884692851526a344ac6b9534b8afa38829a3c8151c4137d60138ffd11064834777843509a238bc2d5857d102a34ac9a093471be9348660f8e271b561a0424a8d591c4234848a64d5989363822687cd0f22563562690c89f0fe64d4444e8547085244749a58d211c1614548958d6ea697193c013889d110610d4906889f0fe6226c446884d242a4d2c0e09209252e198c082822d9d8a3cec1165351902a047c94b8e0a91cb1acc47241b9837214642ab534f88a6115c2f5847aa5c317cc22b50ad8092126c013889d1136227c9708883111a1fcc9068435241242b40344081860e099c131801d010203f29a6c0bd03d94d2e013889d110610d4906889f0fe6226c446849b24824a5c0e09209023a43b67628f3b1f7d3bf67b280fd01ee0d2c77e50e9a1da1baa50dc4c921d2286a9a4c6490cd14d1e0c19042a68b)) (q (ReplayFast.packedGroup 6 0x2ffa9e0c7990f462e729dfcdfd1c42136469253bd8f421ea457a5083805a420c21b480190024552066c02301994eee351869d0f021b4a8c4c0430155244e979815c9047208c40189129d9349347649188a77300b42148515101e1fdc9d1529d8d6a4a729dbc1e50acd411e2c79046a76b3b2492653b382ea3f3a9d8c05101254ebe03e87ff0ffa239c7748f4b9e9619aa8fdc103243647ea277c70709dd49f63ea862f0e5945de0fc9176a0c3088c1a8927c95c30bec42d829485ff0cdc06b82fe940b18bc77948d98b3e23624b5c4ed017a4c6401a905512d604bc830832e92d713b405e8eff010225aa4e9c9d315c228144f8837f13e528161c7838514094e969d289f8a75b4eb49d78b9b0f522fba9d7c7a70f7e2eaa9d6c7bb0f721e845cf53ab807a0c2c1344c599926311c0b88c589d1b4eac751856f1d194eae2b893a98aea3a1a754cea91d124e9e2bd8e9aa74b0e141cd8a0c827f0cb409f5331a66220126a8c2cb09a9345e6a88d1718e935469d28cb702f235429d2c17d03023142872c03521ca01d2997c03504ca0d249919055265d4e8e0ba8078a057133408780c690a31c1c3974827904e2144815515fa2be44629d0c3f107d61d220a5c7f90b5a001c0a5513d8d6600ac167913d08fe37629cfc05d08a94e76397863ea737202c8884243848644ea9ccc4af01554e5e25780aca72b3fec0565393895e02c294ac57d005e4a5426c847d2331365616a85c91b29469e24d91a6a6df118c9b7436588c60d929c8c02108da1acc6ec538f9ffa12842be816b0a2a492c431865b0a754e3644d9216a26344c43fb4b4180522d029c5ca21071228129c4c05101594e1e0a080f4846b01748f584551eca17bc11a5385859e459c764851aa6f711a49bd53838ff2229a61ccc391855408e0b59022a7031fdc8cf537f8b56134421f531f817a0db498f5045830641123c2c7e10fba1ca43c2832e91fb0b4447e48a7859601f226fc7ef114e137a9bed37d1d1121ee41b887a9d2f3a4c2b98e96a6fb15cc743537b88da39922e6c5cd1e314de67d291bd0a623b629bbc7f70b59368e1618da2a6eb4ce444d537388b630aa9b8c0bd035d40fe010830b007a012481f80670512046491cc91124714dbe02488f722920d929b6c45b08c630aa9b5c1e5012540de943889d1136227c441888d0fe640dc88e5369913a227c3fc88830fe63f3c90680d3252d4d9e1ae8160a6cb160435784b8a287117c8a1536383ca4b0a8c2c0bd263d02d628a816b01691d3e3a79184a1eb1d3487a536186860a4a822c7530a7d16ce1c48e5289671954822406d858a193c2d986b300da12ca95dc2c300f541b632a822b20d93dc62c084b88bbf46ec44885de8ab33dc42ac52ad84564ab28e0c0312575213e8e0884ea67f05b46c0531d87b24afc0d64d039a0605cc0c58d08a32b4c748c150a382c2056c0ca83729d5f15f47574e8f8afe3a3a2edca1d14921e7c52544e1a32a01ea15fc4e1017e03da0a8c30b007a428a0a6c71109d61ba42ed400d829a05440068481057d48460228364a30b100c1d148df84c6201c46f413f864a04fa489c1b712264842851c435086616ac268933e875b0eb40b04bd797b21eb45eb42818936461213ec27d05020cba6d0c01d02b508f624d91e9093600b444e889b113e1fe444187f3047a428c21a84331b421bf42698864a6bf0b0c66052ef82ea246a3b9c77302b5401e016818b25de401a40fc81f024d401e3a890069dfb46ec24d91191dfa1a0c6d050578b56415a8edc02d00f61fec44284350ff222743fb888d100646f4408935523b5135632a84d4a6bb2ee43da8b86a6b702f40c980f4a6b3402c33f535788ea114a9aad2fd02554b3696684348a4f149c40742b5856a203a9a9c4ff0ac93cee0de9120827b0d6409e412ba34247748908ed304e23ad479d812aa6a30fc434f50b7805a42da9a7c19b1fe9135601684d4a6930de41e8419d833a06d48905337a4ca4c767cf919ea5fb3b4c34391a0845b129c02691a123ba444402590dd04594b760af80c50dd5472e944835aa32349fc28e405b80b617b26c5c18b02e6362a47ec74f11f93e861a18fa0a3131d3447e47138e263eba8c0c70b0ed545067b98e9ca27f1ac47765071a0e2426a87bd0df0a06115a87ac6490d521992873c1851ca93d7e7af8d50a197143c29b50958b7216c46f74ee786163b9a46fc3b502bd005e00e801701f922de45b88de811b12848e1880b0119416e0c2818b1aa540c623990ca9dcf35ac91c49058b724cdc42748fd8d524d22472c18500fd175626885d4902312846ec468ba27e3bb22dbc2cb23a516b6165807a8b13193c776451f8c921aac334451b8c921aac33344d5895a11161728363920a01ea139d191096d079e805891d0fb9065e0c590e682a70d840b981532129021e16e81b5010d02d63a6903081030c2c97e404f8b6a3b62021ce27008600b470a804f1bbe16e41679181183e234c233845b1c4a38248c38e290d5619248a0404f80860b2c70a80430102349402780b508d2462205ac043010234940278e15005a10b42148f731c4202d460f88e5230201ec8de91611c4a1fdc3fd8e29111a1fcc0f38e23093a4ba477386591c124b7402e934f1ae63d940cb41e79c52151c82d85891c12126c77e40b580860204692809b009f385401684291b56) (ReplayFast.packedGroup 6 0x3b2e287856f210136a698893c71759326e02e92c6992b0b948b5484984de2b821a1c6ef06861e64424890b24e52c0676591d08cc711a401380450942198c25b916b2292490c44d826d0682200c5808089191b210c62dc3e7020621824e0c57b0afe36e230fcc21180e061c608461d887613b230cc619139a28bc30e8a5a8c33187c4e086191395187e30f861b145931666d78da91b591f9e1658c7a886f00b43f38436959735dc0b68d28948b31645238acb1489316662c8a610f66296a62cc7b9192922a61f68424903b33dc64147cb87e21f2c2124165903a22a46308c4f02ca31c2624cc5b193605c46244c41991a1d346444bb1806a3162564c74d0afe2c2238dc71b159123262178bda915322a47a38c42915305f40b58c408e371c6c29a853117791c6e5d88533175d16f602180ac8b0b1c6c464858489b7241c48088d1115216f436d84daa7bf1284995514989424522974c0431c09316614b8c589aa7354c0ba817118a5354e65c816d1aa531366268c5f98be32aa39dc15d2055153e23492e887d31cdc2a783e90e753e161f28f84a6c323242c14603a6c2180c5285361a6c2271c2ff89c8a6c3182c30a8a4ca67f28d43798a4693bb2854530838d13b90d0e1a1826d05294b863d7879d14c536a62b9856f1b5129065238a410c2a27126e4d1451b913e860fb81491ab93d3e02180ae9d5337cc0c5817718ad318e6318e4c9d1b394c72685751c91054e1638152841f083c72ac3ef03d936de7468ea89b2f1e8c5324d0380c24b8264ac7af14b92b2e3d68aca91b7236c2f14c6598ca32540bb8cb698b308c4132485f90be31646818187267d316642f8c589ac309b47d04d3584da4d841a186f31e9d30c60b9818b1b2d1116256864908892fde69a8c95030e39524ebc9d714120e3451d4bf59872397c568cc3918612b2e53087b914912b265128a310a5e289a52acd6118ea36dc1b082c713a118165648a55139218144e54a558c362952564c9cd14b6181c52b4ac7826611ea51fca070c12284242fca3f10be31040bb8c4e90bf05bc42f4a3f830a340a51ec799158d26e62bd8e4a8c07295c30189cc93632b245688bf715962fd22a6c2d10ea64eba2a5c54b0a9a28f42a88a4a8a9b153c2a68a3e8a9726cc4d8854b13714e8e70386ab1bf54e3e2268508a5b31a1c855427584f209d28d7c46111f222448ee4edb82ea4e8a460c50f0ade136484d8881110e22149428ee9113e14dc32d8eda9003200446050dd8d2a3dfa85cc803235e0222768ced121b922e601690b921b9202696c8ed88d071a0c90446e98936009c22f804905021ba444e889b113e220c44687f30866070403484d3020a0d0445c84f8801f12840db88090112003c402880311364e3a7a5c4a111022214401888d113e364689091dd0a9a12d22efc6ad0bbd109e12884269ab71bc438f427584ea007a1c3c38701a2356a66dccdb01023322668c4d9235533366688d5d1b2233325f9cb5906fa2e72567c3530e612b367fe8f991e952b2e3038acc95932b245f98acb0bfe2b3a5f9c6150c162fca564c61b0c0a1834564450b9eca007c22781150a1505060318140904712844119264a78712dc0dfc1bf22d54e8e24d802d274631e67ba8ed9209a1fe463c93c2a7bb44844058280a78722741404eb7a5864d3c75b538583b2077c991507f82ce41fa8f6c001242946d68da938ca0ff246c3fb91ec9e4f061c5a04f2580921ba26b1c5b9270931e63fb888d10064f4c9aa4b3185de024a581d1b90fe2220c83f48ef91b623ba580c26d1e49109e1a48312881f0d846b1433b867609bc213440b86920cba18cc40f0632102a1cdcb01070a0e741cd8a1696032c044f883a1167d2c061c6838b14052b4e1ce838d166121e62038879222529be3d287a915a529b67938c7894d729ac5808a6d0aa22c2a535cb0314d6152c5374b038a9a153c58153c186fe0e5c1c78b3e9e174eb45ffd3111e162ffc5d35281a502202c86e5221a1ba202c910537b80ba4be40585317806e11c402b80749a6706040bc8d329ca30b1c72853118eea4f0a93ec7a5278145de19e917698734dec61c405b8532016a818c6c5206117b614c85eca28b07cc9884dd58afa375243ec3dd10f942d623691448b8b10ac85a45a98b8a16a245dc35324f91c0605e88ba85ff1c0417f405380a64c5a9edc707247d41462539050a537068494d4fc7a1be3f1a348c4a90d213b862358ee0a28f11b48a348b1a32a22c29aed35d17794f6605e88bb12d54f5e01b85cf054210fc13192791fcd04ae401888d025546ce0da915a904b1284022882523d103fe02687810d3e1a6c16e85dd01fd036e35580daa267015c899479388561e4a8b9d1730ffe1fe426888e7113a46ca9ead1511afd4f4e3fb87fb111a22148d085fd0869476e22d91daa7a300b422d913aa0df11c402b82a10b9e3f9c837921e90472274411889a8b5308cc2f885a8a45b20d40e55149896e45248674525913a149490b515391ce48b2374c49b08c6454a2ecc6e90bb1440e31682f09deb1a5477a444585961112337c66f22054f3e0898160a36f46dc78953cd9ada38040e18cdca7971a5c1fd878ea79332641658e66a78f2ffc78593c597fe4f129e1d3c71e162ffc9e153c78f421ea43cd8ba8a78b1ed46004bff8f761e945ff53c38f421e645d24bff8f62)))) (q (q (ReplayFast.packedGroup 6 0xd4c21d8f6907820eac1bd8661167a25fc50a80d10bfe1e442a3855f0ac22ddc5b881ff0da917fe7b4837b07e21f340fa8211084a0cc41a9866107562cf41e18b850df610ec4bf83c1142a034417e885511ae0d3c554832728062dfc0fb86810f0e3efc0f781ed0982020c33b8b7d011e057c0588f53002a01d20fbc7cd280107d67b483c307820eac1bd83f10f9a19840fa81f70bfe2cf45408a15170a0cdc068926710aa1824592890328062dfa304c7cd0d2e50022ffc1f707e21f3421d8f6907860f041d5837b0cc20d4c7c682250bfe182437686df0e0e1c149e5878f0a8a03e434086390eb227c459f8b37166614cc0698d4a8eb30d4c7c682251ed20f041d5837b0eb2214c468885510ba235c3f58eb504e22c7c3f68b1c91a30cdc17e8f6f01a22822429c7cd0bf6214a3acc33716d22c847b78271281918e6383854514e629f44d68a830a6603446a546098f9a0d4c39745ff86a61f341f8872f0dda1b7c383878f0d262dcc59c8a7f16d60cdc7b78f370fd907de7b483ab07e21f3421d866103ea25fc1e083c306a63e3411281f7130224ac4bc853312d2151407c897701b2352a0fbc35310a107d61f887cd08763da41e183c107560dec33081f50f224f2c3c785470d021a4c2ff81f3044a1d644b4892b130225844be897906721ebc29982710c1225d426e895103ee182c31c46098c124d84889475986f60d143ac84dd11a228fc4f88a11135a49c44f248d1868a1d540818a7314fe29ec30488d08eab0d144798b3f166e1bbc3d7853326c21c7a2ffc3f10f9a10ec0fa878f0d264f2c7b483c307820eac1bd8661084a0cc41a787550bfe1d663ac8a9f14e62cfc58c8b39166e040c377826d07ce182c3d7871da24a1c723acc759142e28444d68a0d137e2794a02860b0f5e316c47f91128eb31bd406882fd10aa1d645538a67153a240e1388c5a8eb31bd406882fd10aa0e7c53f8b2304da316a3aac6930d0225a4495898112c225f44a8826d0c1617fc4bc81f70f5e18e636b911323b2178a2ffc4c701064e5221dc21f1db907d67b483ab07e21f3433081f506720d144b441f58f9a07d426382250b3a166c24987870d9d0e7e37a80d10c161d520fac7351ed20f0c1e083ab06f60fc43e68661087610941a7940303ea07dc4958a11135a07ec1cf41f78bfe25144be81f7155517fe0ff91c883eb0fc43e68f6907560f0421d842528060d3c5068a7d12f22dcc0fa8f5488773da41bd83ab07820f0c1f887cd0cc207cc21d8b37141a29f4a05897889bb01cc31c91df05aa3d4221dc1f306f6502493087350dbe1b9c8e4896913021bd43d7853309ba1d644bb891510b2240c9339113019218242ff84f112ea10ec4bd540d98b62152a04c1f30e6a0deca0491c924a626028e4d1c915062cfca05c10311e71bd44795409a80628421cfc7350e323da41e183c107560dec1f887cd0cc20e7c7aa8aab24c3285c929c7af1c552aae555895112d2260430586f50f5e14cc930871c9557040c5558b3f23931ebc29991c89eab3da41e083ab07e21f343308b37141a2a944bc80d10c16040c7aa439f873e299a555c0d124a63d543d7860b1555501e0818366a80b09bc13889baa437040c90d54038d26500626086770d9d49c61389270a7ff04a43905271820645fc7aa88ff01a2316c4f24f55a2fe3d54093439f94e62a044d689451506182c1cf88d09ed3020c33b82d891a31bd406887559ed245fa330c347077610822dfc7ad0c1a1984938917b120e240446888c30b7616fc36b84d90ea94ff634d82830d3d311e0be8183188d4fee01582cd00f54fe635e869a841f04241074fbb9f76459a58bc2c91be5273e1c489ce95eb2bd458b52338eca0c2c16a9232a7ef077411353f58616005c40944e1894213826c7cbe717d21ec45cc43d38dd60dac1e94bf18d261f6a5f7c41b208d05b60b68d72973f2fbc5f887b1173d341e0b681871b1d2c4e6a581751a0d2bde3b286c90cfd2bd65898af70f322bd2589c7a50f3e2c4a58bcb1715f21ec458a4887868e0d3c13346678c9e0b14333481385aa4eaa06ec4810cc902ce059851509b2426c44088871d9a204c77480dca7e7126c231914ca4930ca419182ac906f03a4924436787ca0d9c0e5883710dd4fc61bc83d28dbb1bdc39c85a10db9446e2508089101649926dac027009201a43039118960316042bd8db4914315bc28788a086c7192425082cb05ca0d8c00280011602446a9f7c56f244d155e2ab82dd0eea1a7a9f6c05708ea01d22efc4610bbd4fae25780aea7d3018c9c94efd88d24a344468efca7cf448440590a6a7cb1cf47c253e388b62204442919d113e15b414053e189fa115a531d3e114c61eac52353e18f4a1ef452553c780c217cc22a4add8c9e0b2456e51f98af647e28ccc02d02ea14548cc53438ebe1baa98dc4e301ed49ce2ca859d24c71afc806452f8a5e07ec3ce83e8a4a703440938f5510951376299839f01b213723e2c7c522d147261a286ef24c5449e1a9872c9e330c2c01e9342922f0fe498d431b8df60e4c17d42ff85fe3cdc18d47098e12494a456c1551f39045608a91c88fdb040c0fd831a8db31c1c78c43b98772449a13cc2791d65137637c82fd10ba1fb4456891709ba1b643ac524388da45928e8c0f701f60c2c0d7489988be4822252c655094a22627a3c2c309a9) (q (ReplayFast.packedGroup 6 0x1b5c46d883484f3253c31b893e847f25040c7896683ef26844a6818f8e7a06360a48366824f0f8c13888610319034e06883f10f9a19847b483c1078603540f781f5082e089421d81f70d261a5c04180d30dc61bb436f87910aca049c02c823f127a249c49b84c107c609c40558677277617ec0c791871276142419c87af02021c7211fc69700b2020c11f827905fb130405542798d2e1a4c0538677277508fe19b869700b2159437686e301061a4c34081f30bf61b140c780ab00c6461c284810127fe295c4f789b704e2240c90d881711c21fb475a8a390e22294202cc0590125063e36286bd01061a5c383862f0c6a151424c843f243e004c97c80aa824f1a5c3498681135624a450189e313fa09c42608677277617ec093921b24a623845008eb50c5e27ea093c3450682280431b89bc81a70fc43e686611ed20f041e180d503de07dc04186970d261a04068843b031e19dc26086d30bf6034c4d589291406278c4fe8127068a0d045008f8f1379049e138921b11c23ad44fd925311762802069c7cd0da617ec34b869307e210ec7b483c307820dec0698a5913da24dc19b925314ae22ec7c78635149a2724515826d00ca0e7a069cf6907820f0c06987cd0da63c1c37386970d261a040f780d507e210ec1bd8fe10bf6049c493892307c609c411f8339066a24ec7c78924847f0bec42a88d710c2179408081070882143449941278bf60cdc17d885510ae235c4808721024e09c44818eb5136e22ec4da41278bf627bc45d8f8f0c6a049a0c7c1ef03ea07dc04186970d2608943c38565047e132c375867705ae170c0c7423f83de07d411281f70aca1e1c34b869307e21f343308f6907560f041e1815d082e10ec2a280f9205619dc0c786c5010612640e486eb09fe0cbc16b8041046209e488341c98b860b5a0c7c4c12775049e19b89eb1376279c4f6823f00ca2122069c6ff0df61bd452988bb14c103461f887cd0cc23da41bd83c1078603540f781f5082e08940f9843b01a224d44d98a4913f2182419b86fb13d2034c06480d7024e28d20c6c85524d5049e4f48851148e03643c8878f0d26130433b8a43277609c42fd91fa81b31b9c36f8143091a13c2069c33707ca040c069885510ae20c44818a4322f2151c0e682df101903467b481f5082e08940f981ef07e21f3421d83c307820dec33080d1019203e406c894b14ee2a5c304833701a621743f5926d151e132c0938101065e14240308f7f031a2a1c22a8ec3024a0194534418d81f2132c2848061098a13749c791c712220a1a06cc3f10f9a10ec3308f690782034407c84d1019207d411281f301aa0f0c1bd83e5029203644ce8b591242040c0c7882d106a21b40c681c903963e14255850f0e7e120a0c7c33710b20bf41c386f517c228145f640d981aa05241f887cd087619847b483c101a203e406481f5044a0dec9f2886d10b203644b786fb24ce0c0419c84fb1335036642c80d50e7a0f941f887cd0cc23da4064837b03ea105c11281f302060d9c2a38f0722f206ac36f869701a62d5458d827115de1cbc5ab40d3866e499a068c1f5044a03547b483c306f60fc43e6866101a603640c7843d16a62f6c19b80d10df64f947b582fc831f035406c814907e21f347b4837b07560f041e181ef03ea057411281f3087626749f2886f105e19dc0c7816d1a1a06343a68d0a831f020c0c78443010619dc63344fb8e0e22ec7c78995047e254a21ec0d501b205247b483ab078207bc0ae8d010f9a0fc43308f6906f60f041e180d503ea08940f783ab02ba036421e8103029207cc0b680d116b21cf49f2836710de151c4178f07031e1b9c36f84f3091e020c63384438e9a31a221ec14903e61484692816d01a2063c5ac882910d24f9206cc0d307e21f343308f6906f60f0c06a81ef03ea089421d894b14ee2a5c546833701a2499c42a88d70c1229c41f180d9090e020c33b848d05ae1b3c36986810d2617ec549827110c23ad40828a910b9a2a3a06cc4ed02861e3c3408693091e130421e8a930da62a4413885fb1d69034e1f887cd0cc23da41d583c1078603540f781f502ba089421d84d10a8a03644a58a9701a614d469340d98292110c4b7899d01b214d4684444381a634020ffc149280d07d604181ef098218249ca41ef842207bc2608083015907be0fb86970d2608441f887cd084a0d3c193843b1ed20f041d58661011e07bc3c8856125d6115c26080830cee1b4c05885bd25ea01d4221863108ee07d400e80f503fd110e1a786a500ea1164318847703ea007407a8e59193234dc8ff8e56873f1bfc11f8ae083ff344c64c41f5910e0b5a0f7c787073e07b206ac5ff03ea08441f887cd084a0d3c198832708763da41e183c107560dec33080d503fe07bc0f6808f073f057c00a801d0982020c33b80b10da60b5c816807483ff1e1c0fb40d58f221e3c2af85610d2603544b4895112fa182c04186771fc223c206ac54701aa27c459b8b3503fe04143aa40d58d261bd406a839f01a207fc17e8aa516e6215c305890122fd0e7e3498547142e284450689bf14161ebc260860b09f63d2433b8443047e1b4c5038631141d0356349854705821a941cf8a171422283450587af09821b5427d8dc701060354221913b18ed0e7e37a80d105fa21743f5926d15460e7c5b745ff87e21f340fa8211084a) (ReplayFast.packedGroup 6 0xa04224c89108911d6610e85948eaf09dc34e47559c6238bc3538e328e8b345c76c8cb718ea329c2c18c508e7f0c9c80f466f81ae19ba391c07305591c867248fa519210c6e37d831b237e1d5a38fcf3522f9191619283490c891c7643b8eba8b7b12bc2de471188b6382237ac34f1e811bce3a1870321191bc630a8d348ddf3c7c76246ed9bfa4cb471346d78086335a36ac5b50b7238ea35dc04319d9088e1118edc8d0f00b485d466f8dea0ce2330c0432746381231cc2e519c118de193832d05590ce619c91e51095052606b81488c6b117c458425b8176096a318c02723e5129621584a48c5f015c229460b872e2b4a2c2c7a90b09182601684348bff0d6478e45fd86a61f2a02dc2ed00b50c5e3818316847b116c11e45ed8042414207fc4a701fd1796355930288bb11749e945d7864e43da2e6c49b2099169623b93d68b0b1a949e2458382fa4a522afc49f26c9145e254851686ab10ac1aa454f830633fa2a2c2c720ed049619a81248a870fac1a383a9084114d6110859c8a67100c6f9450d87da4d420c8c191189114161fe82f689ff381c1728cdc86370ccc18d44fb84360f5a278c9c11cb616046de44dd86c2360a26dc49b25ae12660248ee0890706f486b44518cb64a12006c3610019110e1a788a8887b200c44692fc884f013445c440d866621e20b7c45b094e00b463c9074816705bc01780b288131c2c2eb4407851e11ac581425b825e017a125c24b04b6007a1f2d14526f90f8e1938f7c87bb015c9ab43c78d6a1abc72043c1a7160df41c98a16877706540ea815c87731df43a443b58702436a1d8c0f9260a03d21cfc03d06160b540d09238873317246574387804e11a495a4381818a48a21b3c1cf1e350d169d289d8866f35242b88d4484771adc71541919a0e341469c417b847606440bf818302f6313a18fcca71d22351c8648e5e863b11b46da88f68633466c82c43178fa6449a189cc3915a23962188c31106262c2c3d08b0686271e9c3dc8b1486232c3458887a316090c0659880aa85fb3eac78780fa85f73b447e142ab88de114214acd0718bd09e62a1907c8483087c804423b9a220644621818918e107de622817d1905072697f801d263104a6377916d0e3e0c7c0944191832234cc6238c9283233444636415586a20fb448b832f021615aa0a4cf930631049637d823b05f6216c934412384e24b62084cc8d052503662fe80d881e72f445c7833f02122d440798907108e048c1a5812515fe05541bd911f178a05245e98399070628cc5b280e91f620c4441b86df157a08dc30a926921fe2caa0a4c34b06f6447c5e2833f22ea07dc1898a33157a08dc1c08615029105560928aff02122d44091834b17a203cc4858f431212232c480882b120e211c5c78bbf0f7a0cfc0aa870f22ea07dc1e48a33157a394c93c911f06260c5410087df17662f1411b80c908121a9437985310c2a161426d8191063a160c14a849d0a9d05560928aff17a204245a880f31202230c5c78bbf0f7a2f4c3ed86ef1ca60ec41e38b65146614cc93d412582462f440848b5101e6242c7a18b8f177e1ef419f812503921f6c729815514660ecc5b283dd080d07260929175039104961cb839517a645d4519412397a204245a880f312163d0c5c78bbf0f7a0cfc092812315fe09045fc8a8a82472efc5c78bd10f7a38ac5df8b8f1322080c5e8810916a203cc4858f430f7a0cfc3ed840d07be0f740914125977e2e3c4c8820317a204245a880f312163d0c3de831881e72e3c5df87bd067e475c5d982fd1322080c38f87230dde1bc42fd8bd3178a09e455e83170692095c06480e701e60c4c13a837b0556018c092881b063109e619f871f0de22f143778bd30e4617ec38a926f0c162f345e38ef50b4a2cac337887504ba041457f8bb509960acc13c86ea85fb2e3c19f8bbf0f7a475c5d9927906022af417e8aff24ea2f1419f871f0e4649bc377860b179a2f4c5e383b51dea2d941598b2a86032e3c19f87bd23ae2ecc07783171ab62f12084cbd1177e2e3c3de884b17a22e3c5df83010f7a242c7a18109039328cc0aac201063104264858f4317a20cdc4c883010f7a0cfc0e48bf90632101c43f8b2b151607cc1ed8b650212055404881ea866f0c043de884b0406242c7a1831886031ef419f837b07220e4c1be8a3317a62d9462a8a8b231a212a17ed1d724ea2ecc5e2825d123109061cb824117a509e63a28b6484830dfc1ca8b65146608fe0aa83f5077107de1e4842683eb094491d41ef8c1a09047a441c987be101a0c7c61b04763d220c6c3470776107a0a4d26902472d944578b2a81b31a1c93b88ef0d7503568e6807c81a3437c22b40838c123da40fa81ef0106105c06882fd07e20162068c7cd03ea029c06886770da5034e684816d18c103460fa80a107e23da405380d301a21f3406a81ef044a10ec1f887cd0cc20dec1e181f3082e048c20b83c307e21f3433b80d8824f31340b68b1281b3415436791870392036419785ed05ad036609386e70f0e36dc282933300a60362093c79126a61baa091c5fb00c61b8c37686df0f221e3c2a386810d261af48c3856525ea14240808123024e05240c6834527fd06364a1818f12e505265ad818f14f1049e31b8635156d048e09383370245049e0fb823f07c6049c1388339066a09e40a4818d0396))) (q (q (ReplayFast.packedGroup 6 0x48424886570afa10ac25782eb0dae485c02184c911351b5e32b84af0086025461642eb8cae10ac25793f311360bac02184c9a2023802175d3f3113e1fcc44d888d113a220c2be8237093610ac42a8d591cf109ae2e2889c82431244257849725d101ae0138463093649041378740808306ec0358c871b5609ac2be8121037601ac24d842b05d601042e78cb10d56179490b88a30b964fa46038c5708ee014415081e5243e01d49d88f770ad60b7482942eb8cae12bc0218c7a84d706ec0358caa824306ec035812102d7123c64441219b5606ec0358cab024231ec0dd806b195612bc0218c871b56469c6228dab234e460c44e8cb102d6226c24d803d180e014481a8c5703ca4d8c05e93b1003e08c4987416b988a126c2158c91246a0c2c6ca816b180904862be8237024231ea0b5c655227101ae0b5849100d6195c2578043099101ae024849102d6195c6d584af04d615f49f9889d113e3ff43f9836500d60bac28a85e18086347c8958d6c80d74fcc024889f0fe60d942488657095e010c69b8657095e010c9f9889f0fe622747fe857d08c6124489585e100d613449838d6c8bc3126c2158d7f0bca391a135c4910cae12bc0218dfe81bb1d4c06e82ea82d709ac6d5816b0afa125c2488e7082d705ac3c944c9812a30720b5c49b085636ac25784630092125c24884b51cfe39c444e889b113e19847fe888d0fe6457c0e083650bc234f48958d8702d61322135c4af0dad0486140889f0fe6226c446889d1106116c013826b241a10d426b8120837706ec640486388c6307a3eacdfd0f4f123c7134793812a307a377c4911bf91b5e24b80428a67009c37792408a27025467841bb892a06ea223c5331c550b8e2468dfc84d70124231849b004e0a043d38f25113a226c08f8883111a483421a84470dfa22aa0ddc643190212447138dab1c420b8c1358513037637f2289c5131bd116be431924a8a270134007857d234e4f740da8d6722b63462135c26b012a33742dc879284d712bc36b8de8837709ac026857d08b61e4c018918327ba1e9c940889d113606ec4418803111a10cc76991dd116e49da135c49b2496226c401804b1da6223402692210afa10ac22d879300621e9c96791dd0b5e09c4762826b116a144c46e87d5229d215e2be8deb08b6469c9ee8823036a215a448c49b08b63482171c2e3015f12bc04280ae9113126c215850f225a3cea42bcd1d22b635a2171cdab1c420b8c60f42eb8ea63fda171ce271bbe118c9f9889f0fe601240128067023a01a4145828d113a213421582eb10d61aac171485588b601240138f25223201a444484348fab194c2f147cf802a44ba3c9c45b230600c495446f9891e37f2321c497190114ee44f87f308b610b402480272166215a26fc11f1e49132628a9139260e14ec32986f90992137a090c45b00923c9488c80690242167c13788448bf3119c84e42438056118424d822b0586090c03d45259d964a1432d922286ab1ad42bd92c885d31924355804d093610ac943886b22d6205444e889b05d20d54401888d0a224484223810710aa072a1e9c69f0122159a077c6490d5600ac16791671fba1fdc3fc85250f2503b623b8037054201d42e7921f01d6233407684e909c604bc07782310466098c2fc82d90c82190c36787d50f9e0f4c19748878f02165243fc4af21f23fea1d6c3ad02b521e66ea8dd690ef0b549034875818648a2437c8830c110b36166868690db1acc763486ba6ea4a1a405d11110164a1a434d3e3251d14e622d853890c722747cc8adc904f1b0c07f47cd8d7e03fa252c1c30f990d8632a851506c2209c252446585861192344c025113a226c44f88830fe610d4219806904720332173c0250936118c215889d1136200c446843d1da6448488c81c124820b9c34482e9020e0a34431920110d1168e01280490936118c215889d1136227c401888d0fe63b4c8909119038201a413883e7020e0a341908867106a23842f185a310c6468c28a81ca90d30c8428a922c90c315bc793485d80460b7a084d15f04e2118c92091490682042242dd0f900b12166327849b08c610ac47b8815113a1ba4291c8830a46447242bc02708c6018c257889d1136220c4468435223211e482b4855906a22cc27c481f804e126c231911105be201440f91e88b77009c2dd45178a2e286a3a0d2ab04e61bf485542eb84560b1432782eb20e50b8e4268f99058a40ec95685c515ba0b8c3a0886a90a7126c231842b206d207e44185230b8916ee24d92d50932126c23192d524824aac139915f1136227c37e84d90b3e22343f985bb038218c446a81050682207a377c49b08c64b54955827322be226c44f86fd0b3e09bc44687f30b7642ac9718631119e0414377485183164102425c6b5202521263d78aba908f1d6c84f42df808a128444d889f10061fcc04580892372433c17082df02063b5a17bc3fb0d320bda41bc1c3095605d486b4235a73e17a411a4831a44e11f48d5482f8f2e165a416ce011057010c673455fa092157a19ac3350c2223a2142c62b1f0109fe13f8285003d09f61fd827c8893126c22488f8905337b47d68d5c80ab0154143481b97e21f82406c47123d50a3e71a828f1bc51fb61c9831a8fd7106c3f047db82fe0b4403e47d389fe036a241c18109051f362b793dc8f97010c67d47a78936) (ReplayFast.packedGroup 6 0x4ac0508c1882570b240954407a5623802164c0a10591048e2488122820f200c446810682471ba409180ff0936125c7028d2d1c62390401384d92136442c1398f4b00d1048e09186e90922125c70284071bc9048e24886e90d0207cc07f849b092e38146968e310246426c25b84b5251a15ec034453b98320b1632782c510d914e666991c119d9101e013840689bf4ba467544c9892a05c2252c6b30992308221ec2bb183905c60b886ee87cf1acc3568e408577008c2be84de834b15f46d54171834a05c403b8441001e126c426802f242a0baa0d2c49b00ee11040b8800f1b56453424c91a701fe06946088095198506968d380ff104634020b8c171034a35d432b84af00860aec67a4319a77e09ca15dc84d01fe10b429c93bf27c62ad20b8c1a50cae126c215817110d206940f980ff0576126c0139215085621ac32b84af008634bc6958cc3094a14ec69442bb81fe02846084171805e426c26c888504e6227c94681710631041e8908ed3234247741f38271020e072c15d8834863312bc0218cc927c635da0b8c4d90a2a41c40b8865b0cb20c6218ec657095e010c66141a5834a0baa034c881111a4464013804911161fd4034826f23aa126c0e08105110a227c18e843d0d71222607f8cc288f32014447889d26aa4b520d2c6e900c610b407f84af088222242768479112e13640b880b3144a06946f9489781fe3492444c4971af521a607f8d008dd3028437445399c42349429c856f1c45213607f8d4a8dd3125c61246d7a34a4a32326c64f1ef10b269478f4b10d2308a07fc49500ee110416480ff08c2003c0508bc081ff124442686e901fe1b5c24880c9093610ac66e84971c0a1acc853889d1c0a12bc3278815227219323e5c7cb1bb521566ed90d318391b5e37482c900ee110436b800e8dd31ba4710484d81fe37fa3f8cff51af51ba6374849701fe124424d842b1c0a429c9f3889d036a193c89c915b1ad91f2e60e914b1c091f068428f4b0f8103fe07f8e208f8342149f18e2c81ff1fc407f849b085602846d5914d113a220c3e087ca904f06a4185806f01f11f2e41384af092e1f2a413c04d0fe2125c07f849b085602846d5914d2236208c44e81b51106456c3e08d7a8fe303fc03b84410f87028400747c18d6614a62d884311f3214a207fc49701fe1f0461084db0d6638c23e0c2c91c5e03fe3748497095e010c07f87c109b61acc67547c1895e10b42234617a0d6185a07fc6e9092e126c02685df0f82136c24c86a50d661adc9468e4101fe38da3e0c49b0856309435990a70b6222747cc8883086214a6327852922391ba61648e248daf025c67c45e188c612449b94123804e227444d85a31106200c44685bb241a10d476991a109ae048a2e1c7cd1c550b2624b8e2700ee11042fd800f01420b222d7c6570b4b12bc1b045238f16077c2b542c989224db41648e210922307c2918dfc8a77151c374857b104e38aa291c49b004e013403b84410bf6003c0f980c908562164352853b0502148c3f88805111e475403491211da646841a0826f02060b8479844479816010c60e43618086338a19fd2b7251903fe07f8e2a859301dc22085fb04d7003c04b8ce28257028460e4109804e0124231849b096e45ac95582730212226c09593dc845b05dc1b041bb808637f2020c48f05b21692007c1bb0082003c640419f85aa48720ccc4471439012e02592c2815f06ec020800f2725012e9a7891c801f38846d586d703320134007804b1af212442be8e030b5e46cc9ee404b815e124402591831bf9012e248804b02fb116c6fe404b9136200c89081b50936012c44e888d1146225c7fe864f111215f4248804d001e477427b819f1ada38048ad8d1f0ad605f43ba87811c561ad43a691150f821f0c19f8f56833f226c44691dd09ee200c89081b5113a21347fe864f111215f4026800f234e067c6f9875303060b24822822d1599067e15085c305a617840cf815d02b60db413545e185a634046bb8053061606a491881c920d215aa1b2c6990fb109ae06292fb100d0666248819908b6144c9b641999c4236ac36b83650a2610ac24d914d113a193c89c884d012a469c6648cc304d62c5c0cc43659c4236ac24d914d113e1fcc44e857d0dae195c3408237085612bc32791392346215460e8cdd1c0201241b285e090ab227c3f9889b111a227444184af008621546054793895e3d3a326c5e11c01066601d8199017a4cec98c870106ba41543268229003d1b5e24884971b56048417586d708b6399a36bc497009a446c41181b51af6456c69691a71c09048609085e5892e33ea175c4971d3d05ae0218e70808306ec6d5804102d60bac61f8cab196215f42f245af9c06469c69542eb9b56124417544c9a6de349a175c2eb099215f42d785e5a736485a2d7c2eb099239a48d38d2f0afa4f740da804d001e456c6be44c985d63a84731845b10150bae67a8ced27d633748d38cc3093610ac2f286ab199209ac2d78df284d706649ec92d082d70104135816b008209ac6d58cab187e322c63d939b230509ae2488e211b56125c73391a708b615f467593dd104635ec8d98d2c808306ec2158dab00820bac264857d04d6322c90b889b22023212135c1bb00820bac0b58dab099206ec02082eb1962321463d850f04d6460a264c1bb008232ac175cdab1c42)) (q (ReplayFast.packedGroup 6 0x9ae1358529839636aa135cdfd04d602ba292c0af232a00b4034849b0b9a4ae4139816302f205fc2d584d11a4e4fd46f94513801e4e5a284c04b0ad5132616a82e8894b15bc86544658a2a3c8a228c58f0ac9112e0ca836d02b9112600a91e0887b2554039898e80d301a4057407b89362014447889d1b2101a66ef806908ca01ea121ce4d198a4544665407b80d2090c24d806908c200ac03d915d1b56072c60f42e1863a307203dc2e1091e01ea170c06908c244f4713407b80d20b84249807a85c301a4230802b227a10f495d407b85c201ea21ec7fb110a4214733440785d20c867a585ab0c110ba635f92028487013412142e78ade3e8a170c4610b4501ee03482c300f50b2671991951c0d01ee24d8461005601ec7d187fb110a421460e8dff19ba15f408342bf87fa2cc205bc0b725050aee7678f2a856f116c24d87f70ff622343f988852412293c94b920b0c1209bc1a0859f0dfa2112148c18109361fdc3fe87f9250a3ba444e928b0cb6492a034c069015d048e215812280d301a46ef41a39ec23592034c06903460a4424982c308b646f48e987f70ff61fe43f98885113a18247108efd183d0a4603482910586476a148c1a300d2072c6d5849304d7465471041cb8136338a0d1c06908b6234c216800f095e137c53691da82e3161c7fc81a3057e07642844069801e01a464040efa3464b2a034c06901de38a20b5d34b096a22743fc91551c4103be6ef82e30faa03bc710412b8926389a091c80f111a1a0a090c75b0fb104262be8181259101a605780691bfa377c246802b093610ac7108109183e026c2478dab1c4e06048aa87ff0fee1fe43f4889d0a4a388c115864f1daa41cc407835d05ba14549758d72821304243d3411ba02a38aa084c49b08c645646d5802b059e37647d186b50ade38ac80a8e2280d301a46714107813636aa07fc6b51ee103367cf928c80d30b8c7108e25015e01a46fe848f1c4e013424d8ddf22ce1fdc3fc8803111a2274045912105ba06d471180cd0d861e0435085dd20c615aa066d29d1c5501a605780691bfa15bc287804d091e377c713802b22ce0b3c06588370fee1ff42708d251ae6200c9428ee90cb63cec29b92a11b55032e2b7850f093600a40c3864b244e420422887f6815f003c6404089a69a112a034c4af001e0214055400f892a003a011c16b19f9003e710802300ee1104135800f011201a46d5858301990226007849105d1003e011849100ee126c215844100d236ac0078461214e1acc44e88830a52144c853889b111a200c35984610bf6195c25780851e76053c8d082dd0bba13fc9dd8e0080d30284011c49101fe01dc24d8441004636ac057857d08c212d4034858309323042034c43d01fe347a011c06900460482034c49126da008c24880ff0936125c0448e051a5a426c26c802f1e9609cc61286b700d102260918171092e05140f98023092208dc07f8d2d1c0a3094095909b103e4a341734023892201dc24d8441004636ac05780890cae03fc3c98d1e81130aec9958c1c8047124424d81f30bc205c40838145012e008c444932b19b9008e853889f0fe6227435980ff093610ac026916b02124cac60e8023094a019c04482b101960042084c6b31822136c68f41078922048c0b88097020e22240848cdd19da214c605410983e6195c2578cdd181600bc42c88c10d6a20ac9588e2a820f025c0a281f3046e126c02681090236072c27f88c121361364017888104e61aac08341cb828a07cc340812b10964a3471581072562220484d8e0082572274441909b10ba307208dc4af011645ac40288030d6a220c44d8e2b21364a3420393a2821303fc164849b01fe013408d82dd046e1a046088d1f0212193c35286b5067e38ac8068d288237022c8b588030d561ad444d8e2b1a5e4a3409540cd81fe125c696408980460134230849b085612dc0a784492482452444d889f05c209c4148811b10061fcc1908089106a072c4508815056e0332252c023228d0c7604d8cf085d7143c2b788e3244509ae23087c28247048c03b844108c2003c050826a858b1dfc2e0426b90c6048a095d2b11a51048e091826b19ca0254135812b0246339404b8dab05d603fc252426b8922048c135831d058a02846d580950936453444e8883210a3372162c31d09360b1404b8dab229a227444f88830fe6421442a42c5858a179218ec0ff09360c740508dab229a2274441809519aa426c660431d81fe126c66980971b56453418e82bb234e306a18ecc0f0932346a162c0ff0936195c3e5932b063909ae13584c900ee110400780970922048c07f85e5095e195c66e8cc31122426c42786b5110a1aec715889f25624a34416426b80ee110400780970246334a095c12300ee1104135412380ee1104091800f025612446d582c50a76168e3e08dfe8a7711040918dab00ee003c09584911bc20b1624d914d113a220c162908505d3125c70242c5892e215a095c0770882048c007812b00ee1104091800f214e22747cc82c51bc104ae6d5857d093601b46ef4123824604ac853889d1f320ba4050853a85d3429c24d914b093212446ed42e7820e2202095c12b0246168c71081f305d238a4173928685d30ba46f345a38256048c7108681099207cc6ef85a310964a3471592b11c4504ae248812a8593202c697412b8246) (ReplayFast.packedGroup 6 0x336a076c06901aa00440058657001e11040be81cb008312bc0769389008103b624685cf1b564d2c23b921f09d20a8401a84af061643948f38267025e04dc07080eb01da206411880ad056a417c19790fb10fe1e245988fff0b2a083c715872f02e1035671282b102de004400580af0936118435990ad01aa37cc168818b025606de2468e20825704ac6ff40d582de002c35980af235e13dc853889d27ce126c85682b102c6021400880d5026601a4215830b010203e40db84e5045906de0da8d6d279a05d48278dfe82df0ac406a849b015e018c00581b71be6062c0b7848d0a5105be32b816e836f004406a8133001601a4057849b08560c2c0d0808101f20ac40db84e508f21acc853889d045b3e64790911d029614b46ba41b78cae018c0b7c4af06aa42b417040d59b5605bc6f9829101a905be00580af05d21f6a06acdab01aa00440578069001e05bc0c0848d00f300d4414807919c905be6d580d5091a002c9898dab2696002c057849b063a12e206ac00b015e114406a8df30fb605fc3fc816f113a429c70140d588a2002c1168e0327ce03541e581b5036e058c00c815b1ad911460058657015e126c2578355214e42b444e8cdd0ff201441e587db1be50f2e005849b015e42b40088069006a03540c081671bfe139c6b640d58016126c05790ad0d66118400787e701a90d56701804319d10cfe03a87cf204e032c16c40ff8316390a065c30b034244a203cc051017a206415a4011815e004403c848d0a1102260bc8d4a80f3004400580af00d2126c158848d08ee0a842e7921f01fe013419f8d25005201e43fb888d0112388405780290936013486b81b501960d5471184511c550cfe07f8291810a144a07fc1cb0562004403485cf08ee487c150848d001602bc24d8dab114e1fe444e80ff1c564d2c25c92170d4a38846718e290c8e0a44028872909de388c7f3925122110ac600582b1015e0c769c1889c85d31fe444e82b1a14e3892044c4f709de0222008cdfd002208b600580af093642b416591da8023004418e822d002202bc6d581791a6d08b6057817d02de37f20becdfd002316bc005ce270926123c1e58011001605f403485c90542067c057822d056237fc164c18b1be50ac603485c90542067c2fd80af1be6062c0bf8dab058e026c8ed8ce4845b01a42e482a1033e02bc24d82b11bfe37cc32a82c7067e01f41168e010ff235b444e9151229a36aa158c0690b920a840cf80af02de0ba2005c00b08b60b22005c3cb015e01a422e800b1bfe06040ba818b1b560ac46b6400b879601a4057800b08f338bc0c08175031636ac1588d78801702bc016816307960044034849b0d5a177c95382730a4a002c2d584d11b5611e49fa8f611be615146ba445d80221174701845d015e05bc83a87f91c5e33a444e9183020d0f2e24983ca8a53026c67243cb879602bc284cd25030e388223cc49b08c2459444e86ad0bbe0004139852b0b890f2e24783ca88bb02bc23085df22ca000482443cb879637f2203ce2b0b922bda1e5c0af08b64efc7ba42c988c23992008c7a700210ad698f905f25a109c635b8e2484cb062c71042439ebe061c8734229831633bc0ba8242833b0684409830b026635aa0b8ca63143900460088e26828f04cc0b8401189260042067c181030e05d46d58d3d22a2361a008c0111bf901ee0c5818702ea39349ea8d30802302bc257845b0022010c7188ceb056a4cdc6d54011815e00b422d806900f60a842fd8035046e126c21585c9033a01340b791db02c60b04403826504520044401888d0fc63b4c89091a105ba09c40da81470bba1d04352815b0d3a35f2008c0af23b605bc026802d08b601a421588811136482c30482810a6211e400882c7019e37cc0cf8d26833b02bc0ce8ced0592041a0cec07b033a0ba66f9852908b602bc24d82c726963e920cec0690542172435e845b015e0b546ca887715ee067c1e58e2b11be06746d5809b04d733948528cc2833b116c057800f093607cc8ca858110522d04693412b815e126c8dd80d5113605cc401819d1ad901ee095807a829f12bc24984de80f7053c702814f0a1236ac1358e03015e01a42308e071bfe0ba468f84070d6e38ac3e692331c0237cc03d818b058e4262203c06908c20ba468f8085015e126c8dd91af113613dc4019121080e37cc0c582c701a9101e0da8053026602041cf93cd26460c863c5856a85d302bc24d81870c962d043fb856d0ade4674700414f8a1236ac135814f056b02bc0b7845b00d238c476d90a5031635ec1588d2c829f02bc0b7845b00d20ad40a78e331db642940c58d7d056234ba15ac0af02de116c0348e2f1db642940c58d791a560ac66f981330101053e15a80af005a116c0a786b708ba38ac8e987cd05820b1c71684071be5053e057816f02c600b422d804d00d2126c21591bb029e4f4495c8273113a0ac416385ab09a200446f993f5019e349a15ac2e91c561adc15a42e980d202bc0b7818b1be60b5422d90a50f9a48cc17483211a510ad6057816f08b600b424d842b2376053c9e88273113614ac15a4509815e0b24135853b1c0637fc057804d08c24a0424d88230afa499488d8181113606d45a0888d23ba13dc68f8d6d0a12380229dc0af232a38c405791951c5e02bc026845b2502465429d86b70b8638b229dc45b0a49))))) (q (q (q (ReplayFast.packedGroup 6 0x624695404f809e3852145c05d215e02c211cc7b7155d07163a8854f080606d49b383a2809f124c02741c39f3e4eca027cddf1c42013c055804f183e0714287856f093a0ad4640802b0472070c7124239893a01742f5923727f2115c22c877509ee45bc25a41c5809e307c11c82b5038a15f42bd8e23051617ac9fc87811c550a2e6e681dd1fd23ab20e2c2b5190208e4027828b26f60b740e28e2485170ad4640823905160b7475281c5a46e11640e2428b809e3dfc7e280b10426081c0e882a9051e366c0ba89c48473013c60f8c81107e1be20e2c02b04560b0c7f98fa3038a1ffa0e3c4f70aa5071623f907a804b041c01241c388da372a083c1c30ade2092012c46908520094022856f251a209444e889f0d1207140e388830fe6483421a91b909a60a3414582390fc9013e70a8ddf009e02540678493020e1be40188e09230e320418e881d23a61fec44285f91d390c7601891550ff622142fc8e24820f041c027c497009d0ba600490d685c300c417042e780663ed2170c467256617e2027c04f0159054626c815121910666211859b0331013e050804e859b3a4474c90071d29013e70a8493009d08b626e8e42809f013c64082b5091e08b437c42c99af238d40ba91fd231d08b68c3822d1c4238946ef84670b6a3b64132c1751ae508b68c3822d04ca3a7423393bf103a46f2132ce2508ce4294692422d832a00cc099906726b63d8405e90bf03a6073c182923f0453340c197404f99020ad42478229045a0b248c38cf9009e119c66c8ccf19de16d40b982cc809f09948c38cf908ce013c66b42c9891e0ad46408cf1045b461c6fe822d19ee474c3fd88851d3a00b42fc8de0845b12847128ddf08ce0b0c2da937884530ad464086f90592461c67a8cf908ce08b40648f6109a2482c442889f1eea4a34114422d88ce08b4852935e845b3dcc660822d19890b268c382e1059233dc74e802d08ce08ec40842c985923892170d2b11c4212848c38057059237bc75282c30ade143c7d28cd108b235349e390c28593119c8528d251ec213448de82c31bbd0ade98b82a7064e141a15ac0cf1c110ac62b8850f232d0a4e44e8ffd09490a466fd8c7f050235c2116c18b04590a06016815284cb062c0ba8cca847b0444197422d8b6a1a1a0e5c41b0b25070635f876517dd061e16a92c482fb210433f416f9ec2064c83381d312d50546923853e829f05dc62e41238efa1f5a082c02911c903fe0ef901081db15c465440d5923a1a7a067c00b1c2902be1e08a1f1e7227ca03cc1e103c62ec428e9323258901ae3e3916880d3440c34e406797ce130c5e44041807a03ec9b886168047272c4e3860d1399003e1f38e3a8017003c0db800b08c6126c05780210856019c011804080cf1e9c00740238596193c2d68fa30a4e1fda007cdfd015e002c2318069046e126c00790ad00ce16bc007c00f029e008a005c00b183d019e8ed85ed0cc621ba011c023001f0214005800f2731010605780210092118c0348237093642d47e788fb0fee1fec3fc888d0fe622740e092091fd6019c946826f06820414149884311ae3c7c27c86db0a22048c2f140238082398c02080af004603fc0208e63015e01ac231849b1f9e1fe444e84b50ada1fdc0209159251a36ac231849b111a070427b8cdd1f963802035c041001630aa020c041004602bc0358df319ca06140bf81731a4e36ac4398d7480d70b2405740418b5e02bc83a800b00d208dc02080ed1869010600580d5183d008e6fe80230cae002c05784af08b6010c2238ce5214a035403c8cc280470104011806b1bfe058c00580af001e126c0c081751b560544231802102de033c73b93c905cd05be23180af00d2126c16a9233207e1fcc44f8fcd096905466068873182501ae6ff80af030e347a011c04102c6002c0578069095e116c016806b00f2008c16a815111161fd481f8c2080f302bc016845b02c6002c034849b232a05d403c8dab0582054444588850fea227c81f928d182a454461b406b8082058c0578069095e05bc01182d502fa01ac35281cb0cfe1d941078d2719ca05e40b68dab11be48f468a83692079083e71586b71c5d072e22d80af00d216ac2e486091102222c44687f51b6a38ba035c049015e00b422d8069046e126c21584b704e64ae48af84db11364da437e806b0b3e2234299851723e105f6005800f0c3d05be22d80af095e42940b78043198d05be0348237015e4654005845b214a126c03c8c110b760b040be85310af6482c203816e82fb02bc24d8281093208f20b7c45b1102222c44687f51b6a34aa03cd1bd0a623e92020cdfd00164db425780af00d2003c7ba90751db213443fc85ab008236ac03c81a127ea462203cc00b00f23084057907500d208dc076d0b5056d035622d80af20ea1fdc3fc889d0ff622143f98ed91dfa3dd203cc0af08b6429483a87f70ff222743fd88850fe63b647ba800b1dfa3042020d1950c6a3082008cf09002d002e0578069001e12bc00880d5054201e404280ed091a11dc00580ad02661f3c06582651be5002e00880ed01aa11dc03485cf0542002c32b8035001e11040208133067d04ae16082d11dce37ca076c07901aa17ec00580af0596476c6fe407980d20044057800f01da05f424680790266026c0958ce480f336ac0c0817f00f237ca095c18b02ea) (q (ReplayFast.packedGroup 6 0xdf45c4459b8d32326a140cd8d1cc20a0465445238476083c21e8d79190e380c3a8857b25e110f66cf8c3b1cfa32fc0138152871f081c00b42cda7fa0bc434f4293871e0dfc59d422d802e081c05841ff994e0b3472f407b8fc21df484f40559f66479c2cd4017809e16a400b830f00aa0fe49848617091e0a4c05e80bf01ce037c37587350f121a7c16e83ed07e602b40f982271f560484291828904a201cc11685f3025e08ec2c9854703fe119c731807b193107fe57e8b8916c62a2421e839503fd08b60f980c90d3a08b4148c2911c9108b63508467047608b450946a1a4b2380a34ec9af125e28bc512858721d9148e31687cf089a148c2c94293809e005c30b8057091e01541fc9309060e00f40ad90c11f5602b4099807501ee116426886090d3a318c32d812f093a0fe4113856d0b2612d43c187d9113a226c34f874b1106200c16e82930d4233cc8628d848d43482c641469d80461a263438ca71eea397a343c6871eea39d44508e6e8d0f32ec4508cb6859338bc6438e03059233a230bc05509330fe4088d309015501560278017060e0c3c2d48055017602fc19786eb1a064ff43c38f6480ab005c027803d060e123c30b811100aa04cc55b845921be05bc04d8fab061e03dc2688eff247e340c22b82bb11d60bc40ec821104261a7c3c8881b0e961264631812f052638822f9cc651862393a24cc0231c363a944508e9c825f053c7244111860e437c187803d048e4c8c0979325017604442dd4055815a013c00b848f0c2e0c1c24c801d01760cbc87d93230be6015224cc04f002e0c1c20f848f21be00f400f824b24fe14c4123867f0932024485e90f902d249cc7d5802314aa0f94341c54f1be51966197861f88f64f1a30bc017009e0c1c05880ab0bc7013c2d980bb065e43ec2f9869c8b6700f493f8fc10a610c0631b86170559005e027803d0602178c24780170cb216cc2f14017807a492400b45e3891e013c07a80b10bc618dc0f983011c9200f432b85af26b644a407c814f003200742cd837104d2186c33e85e48bc7013c01e8267091e16bc6b540f5891e03d4991852d80ae00f42f140f5807a099c00e823101ea4c64870401784c6479c13382c1002e11ec268859b0c1e329c72f8bf523790c06027803d091e14b41fc861f060219660999129003a099c03986588cb7105470693508cb304cc07c935b00ae07cc316865708a64f6c77f85690a1611443c5869f21420fb428883299ca605dc2f2430186460ca415691e70601187e29685b387f20c8c194832b009e16cc02b8b31015918261fc878b0a650fe61fe83f90d3d16ce01e82ad04ce00749c3452d891e14b4027803d0b5e4d6c89480f906e2006400e80bb017e099c991859b0c3618240558f7f0c3e11ec22a84530d3230e42b485b30a2218d60bb8e528b67161c50389f50b6628c230fc5a31e26100a304c59b0c11186e802841d1fb2185e76187568c1307cc32b804f0b5202ac10882130122077434f85f90fc217b46318df302ee15d46c78ea9041d05de3048177197118260c581731b3117e63868f2c8bdb1f845228e530bcb0f0450089f3140621f44f8452d891e013c01e852d0162015c99185e38176464c097810d022d14b6027803d04ce0074118803d0bca178c29645e5821a0cbc2f1d3190161170e72d85c31cba1d442b88b088bc332a47498d49219239820c2c185194606246254185831606146a1414f9b16053c65145df8362058c724821b040e08740b084f903ce03b419b8e5b1cba15c473043379db20cdc619846b1d210cde86483368b5f2b1c2d745cd8b8239622e2ced90862328c652911718dd03b665180ed1949170e1638c968b833b6465045bba47e045a2cdd3db080511762cd845d08ce309a1cdc39b13be273c4e845afa78e179a2d1c7810b1e1f7a2cfc47b0b0d0ac66288cbb196e0ac464e459b88ba30a22c3ca2d14321eec5174585843608749d68bb88ad31c3491f4553a75a3c345f387a5173105de0bb8c688047008c2a9861b0ef5154e52d861114a1153e50689d906fe28722a2ce4d1ca615d40b8453b803a19e49a290e88a671a6c226856a8a6300f493f852d865e437c8c9845300a611ea295d05b18a6062465c452989ba2ba43058b47070a2d82293d23f08a5145e28b8ed91cf639cc69f849d10c114962368467185d145e65e8c9f1972302401392b48a2728c44ea8397143114469888da917fe16143d68baa8a1339ac6a78cb321923a8a27cc4f90a122d641c78b9c89df13bc2ba856f1ce63b6465c44ef89de32d476c8e6c8a130e741cb8b4289f32b94584839315e113be2bd8d55197a432473d44e993ea0e7451844e5a1aa19fa26dd1ef245e400a252c3cb09a23bfc2288161036a1374102c4a5093a228425a889d114a220c41e8431040a36f2252c4a509b6081226ec40127822ba226dc839107a220c7e484311cd912966398ed91b7d126e96090df08a5126605e83070e02435486f90eb0cfd11e6757887888c705ec0d98a4488bb11a42368e4488b7357c730404f892e013a149c293251900c601885b508ce4b32228c91d05720dca223c6bf20664072220ce2b0af63882203c1df0f1615a2030c06100d1100e23d845287cf4c2c2f9869510b50f2e7e8856f1b910cfe34a8c9a863b01a419685071a050aa67228e6f031234ea147ce2f1be6) (ReplayFast.packedGroup 6 0xc3c2d4822504263fd433b8bb10b26096c075832f09d61bac3c490a900e637cc0a78e2b15ea078e1638c8718f6119c63f417183c6393a0a7c5130c6a2bd41d08395171903ae27e84570d2615aa073c48f0156017402780e5060e012c00b803d01d6053c073927f1faa16ca0a7c04b002e03940b88873009e017435f8f39060e0c3c352803d0b5203dc20190a9017602fc27b92491e02102c87d86eb06e2089c9e3937b0e9206d422c8775025e3a34116814f13ba38ac3de87af144108b60b48e2a825f12ec2a7812f045a318a25dce491c9a08b625d849d0ab105c602e804f060e092c05d80bf21f6100c9bd850681d7017419f922481d336dc11640e581d605c4074832b009e00f402580e502664d6c02b80170d7e01cc7bd8207043a491422986950d260ffc1bb85670dce141a2a2c1210a89103e7548e2081d7013c01e804b01ca04cc00b9129003a03aa133c4671bfe062c64c41e388ce390a0ccd2e11b2e29820b8c171009d03ee2bd8cab1eea398a07ace491ca626e409040e9809e00f402580e502664d6c24780170d7e03d41b880fb053a4c8c210922f00ae01cc103821d248a114c12d869327b615a477f80e91b6e048472940fb81ea04cc01e826723c64a247bd8207043a08c41ad80fb04b60cba0b8c281002d039602580e5002e02ac02e9091021b1a5408641698aea4e9a088c05f0b2504362478c9a81cb0394088804f007a012c00b80eb007a0074118929e81cb012c07281db01550396027810d007a012c00b80e501d719dc13440e5803a4862025c0b100ae012c07281af015a078c59840e58096005c35f80eb0b0a3ce41fa90f302d20ff4072930b015903962ce84231b6e0e140b88199081e2832025c04f002e1afc0758f39060e108c01e80e5035e038c93f86730b3a02b428e804b0a63159c143cdb7025338ac090cb9f24fa2fb43cf8b9a81cb02c400b86bf01d63ce40278307091e0394056939521f602ec29840e5809e123c09081690d7e0dc418380ad02520a5c072412981220c1c02b8129003a02ec96f832f07ce0a1a094c59d01220c1c02b8063084600f493f824b09364b04197885b00e2115c9928db7126a1a4c77f907d0a9e05c45238199143a292419e812882430c1c01e80bd24fe0cbc4b5932481d703ac0908585a61202b22a2c4f91ca504860758545024206ba2a2c0eb0162005c1b9804f007a1afc090816907ea0ff424784230cae02b4039806f261647ac89480f90b324f6c00e82690cea0e141e085e5045a27cc1018928870b15147244373809e0a0633b82628243078c05640eb809e00f40588057091e03d40d780bd05ce49fc26d80eb1dfe0dcc97940fb891e098c77f8db70cea0dcc1168df281d7005c02780b1007a03d40d780bd24fe19dc131829d01cb01cc24d40558242427c3ec4017809e0154072805707f22cc43168323091e005c01e85a9015a04cc32d8193043a03ac18780e301e243041c280751f56113420390b10dd61e243ad869f1b6e0b74164828115824c9c5ee40eb802e015402b80e507f22cc4056821d065603ac039845301f6132c808850681f7015402b80eb00e6114c00b80e507f22cc4056821d0266013c01e80fb0a4740447b2428184764eb41408e48887b1a84745438f9d1609e6756857b1d3903ae00b805500ae03941fc8b31015a0874191865b0266013c316848f007a01d48f1844d1dfe18a420384511be63c0c074cdb704f208b2072c05500ae013c00b803d01ca0c1c07180e921820e1403a900b01d6026c10382fda4fe091602b8069089a0aea075c03d035e02b48c8816081cb03ac027805501ca026c09980170436091412d9323007a099c8f1823105e20cbc93191ca848b005c072821d0436013c01e8055013604cc02b848f0b52091414b807305e2114c34f8f65264603ec17e85011dfe01ec3c84245802e0394027803d00aa026c0c9813300ae123c0b1807504c6478c22c82c109a23854122807d1eea1fdc7008d6d12363372122ccad1142320a075c38f01cb013c01e805500ae005c0d780bd05ce49fc26d80eb115a03943838f0f0e62098c1a980ad012219f40f292731be608b41e58e14845b08b45f98b78845b08b41c9838916b908b659b8383168503ae0d780bd091e3bfc228816081cb005c0d7804f007a22b40da8055017a49fc02b82e709b603ac268848f02c602b404881e126c614749918fef06b6116493984010d1238541e58205265218443068ac280ab126402a40c986de114202ac04f002e0324247822d00aa0c3c18380e301e203a486f830101ca06bc7d58244870b092c33f424583e6013c2d480ab043a4244201824b21f6140433f81010a061bac23d87430eb6183c6db8bf517762ebc2c2917b131903960b0824b26b10156027848f007a02c42d7829101ca3ecc02a91e281cb013c01e80170162064c1b8848f0b5e08b42f980e504890a4619282310602099a122c04f0156086c10e805d2122007c16e8c9b0d321f7c1c2824505210e1664d869905ba01741ad90fb0b7611ec386860f0a220a4e21e8e5285230a443ef8df30a46185c1498b45070a2d7a30bd3ad047610f2291c52315ce2bb41be8af28be7013c01e80170162064c24785af01f6478c81c801905820c041a78371009e16a4055909108060b742cd869b0bee0a4410e87df187237cc2918b4d16c6))) (q (q (ReplayFast.packedGroup 6 0x39e7518cb31a9e42947354069815e066404d804f0cfe015c00b80c90612013c33f80af006a015c0cc809b01920ae400b885f025e0b0424780750892116493f8069089a039c11282110aca36dc0f840c9806a48f406a844926460fe4064815c81ab056c0af927f1eda03520ccc12f0cfe0b040578057009e00d4247801702f606cc05681990e120944011807508b2094c2ce846283330634211804f0332078615c80e6831b0fe4984412f809e02bc00b818d036606c410d8207043a1f843ee87090f0624743be90a306ce04ba0c6c04f0cfe0b04057803500ae123c00b81e1031a10541128211083a092c38482510fae01d448e845902ba217c0118d4d1cca4504657424b8422026c02b824b05fa0c2675980732056114a17ec057006a01d422482fc849748f40ad861b089106360f0804f0cfe0b04057803500ae123c00b817b015a1cfc819841f264606341a980750332008c22c81db0572111c3c081f107963a2a0f8ca4913f228341c4830883c3013c33f80af091e005c0f0809b208e07c438482510fb21f8448e821302ba217c01182c883e3005c05781e1208e026c027867f0582123c125885f0572012c7248e4d061e1f74113878303e23ea4196849b08b20c242b78e4a861f39242b6817106110ae648e82b906e10c267248e4d093a12d444e87f900fa1c84647424ba08e48f412587dd0f062474991844902bd092e91e821302ba056c7b284510892340c1b7829d065d078633f8057009e00d40bd80ad03c21c2412887e103b601d20f0d0330f2e013c33f82370cae06641b8804b1c9207840ed84470f020f2c5248a1d13f2283439e87ec83c3015c87291eb20563aca0edc59524e61e0404885328333066448e869f0d3602440ad844901823aaa0ccc15d02be0784097d323089102be24780b1015602bc35f805d04960664075812e83330d1c1088e0d1efd04be00b8709016202ac05781ff0d7e089c0da81dd03b6074442f8f9d0cee38ac0b48791025e1b7c84b41698332176a097ce2b0d4a01743ba8693273e115c301845909ee04bc0b48e1a849702c405580af00ba03ac05880ab015e07fc00b824b04220cfc7bf424b844e074442f8f9d01cd07fe02e810d2449035e247847a815f013c055805d0162005c2d4867f091e0b0405787090496094406b830f065206c47bd90910182055c06290fb06121bac3a493450d324e7c4d8845904a607fc148cd8f05222fb43dd8b9c83ff3a340b481fe86531c240788a4510be074468a8543044d0c3e38487e10fae086c108891d0e76100a06bc05d043a0894109922501ae03c4288891d0d320574815845681e3394c29580231cfa30ec74c846904a5035e02e92250b361f62057c48f0156017405880f1015e3dec103821d2122035c9a08e2b0b363c2a148c7b50f661eb45cd40d780ba2cc400b81b102c6123c027844902c2428c48e86df0d364edc39580d684a7355c73e8cbf1ee63ac207ac0f5169d04a62928e7d08d230ea07acb5114ea2d2c5a4852f12d9035e2888403089a183c6db8bf50d12355c4c680d7169502be078848f009e02ac058801701ea02bc1088f011efe112416e8e0d02b60d4c42f8023148a0a4a057c0ab016207cc32b822703a2217c7ce85ed0e3238ac6f983c1015e27fc3da8a0281eb03c4247867f009e02ac02e80b103e6005c32b82250426489459880f51d664d04094837120560ca422b86990a2104a6247804f03e608dc68a80c5123a114428886df1ca613cc29582910252094c37d892d0672287a148ca0314762984337893c84a70e4c094c9ff125227ec4d589f714021bdc08185be81eb11240ad885f06e211ec6f983c1238a0c3c4ff89bd0c222fd2078c04f015601740588017206603c40d8821b040e087484887e103ce4d04224816081e302c405590152066123c33f804f002e03c407a863704a60a4430d8fb30fc103d602780170156123c81980b1202a03c43cb81f301ea08447bf844902b6217c276847b273e1a64094430f9462281c1c489f4825311ec189871b146226bc51383e9146503d605590330162089c0f381d110be039a078c0ab01620894109847b23d63d940ad885f06e2039e6f9804b878227c4501838313e5005e02580170266123c23d93c70bce04cc072c0ab041a4c2200bc0170ce6005c35f80e51e72013c187804b007a16a407380e301e2064c7bd8207043a123c07a80570496007c123807508b204a487790210acd04a66db81290d4a1dd4349891d08ae13dc1a18e2b09760e345ce837f16f10e361c6839716b912ee5848b070f622bc21c5caa5155a2b0c43e8ac48687392472691710a1e14646c040f581560174075c33f2121039e00b86bf01ca3ce40278307061e012c2d480e701d612ec5d8851301ea13ac1139011084103d6027830700ae2ec42898063061e1afc01e85a9046e03d41138f3d084238341f893a10dd602fc07b801f0996091c6db825b18c629ac1a1838b1be505de56c8a3d158503d6027830700ae144c04d8063061e1afc01e85a9046e08447b6814f1f3a1d2437580bf003e091c6db80f5024205dc12d4513817a1dca0a7c057029d13ae7ce81df03b24d1419786eb09fa340a25dc677002d0d0e5bd8a7d0aa22db212dc9c51492291c5258a41068627a20a7c6931de2115a075c04f002e039c02b804b091e1afc0728f39060e) (ReplayFast.packedGroup 6 0x5c07880b10156035c42f82b90cf2066206bc5d103a2345433c923d02b6247406b8015003a04f43848f4d021d04f61308357069e043e28887d91c550436055818d009e02c400b85d10ba600f42f185af060e0ec2078c67b002d039e815840281cb1e645f540d788a21d1c1b793fd065d03263e482cc815f0fe415740699f66012e3f087d70412247478d8fd880474f1c24d4017802e013c0258023015e01bc034867504c60d2c7ac4069809601a400b8023015e015c03884530a6a4914349804f00de0324106813905020c5437185671d7103260258069002e008c05780711df214d492286931d7a05ec21181691c5502be05880ab041a04347bf402380d2005c0258ebd009e0324057848f00de01c40f1885f1f22008c06b821f02723d6413182c1087a07d206bc04b015e01bc02780c900ae01c4229810b278e02b40c6832f0696039a057c0c900d2005c0258ebd016202ac072821f041a402c7bf82dd05da3c1468a8ef910be008c06b848f015d0326034801700963af424780c900ae01bc03893c708a614d4078820d0272026c7678ef92022183c7b28773059103c6038853500de3be430784631d59032633f82c1091e01a400b804b1d7a02c40558221041a3dfc1768f051df211ec078860f148a090c5fb40698096005c02786bf019201a43b08faf021e01bc073410f80d2013c05880ab041a3dfc1768f0501cd01a635f810f00ae01c492293c708a6042c03480b2821f02c40558221041a01747bf87dd0fc21a642ff845681831afc02785a901810326120821f206602b2059c7dd0fc21e0c80b406982161afc1109061027a0d94939404b809619cc00b8069036206cc103804b009e032401a809b016619f414e8f5904d2007417e40b3809e005c0d880b31eb219f4191880702f9032600b80690366081c0d8804b009e02ac145818d05da402c0648637081619f40be801526790326027867d100e0582059c0e7009d01a6025867300d2012c00b804f01663d9c125829d00e6043c05680c90cb61082064c04f002e0a747ac848f019237cc0c2817104ce090e1218c51031232da0b8c251051d03260278017053a3d642478f670cfa032478b89d31c92394c0b88586821f015c0398453248a013c14e8f59052e026c0c68ec32582108c0bd900b0a06043c0888db722d23acc1a283848497012c03480b31ece005c05880ab24923c04805825310be19f424783010692274c729824b0b3d094e924900b1a29094611d8b4d07222e22125c45d1c9107d62c38a2d145228bc3068252816701a40258017009e16a43b0875b03ea015c14e8073052e3d6492284530182217c815824b015a02cc37983170fa21a7c7b6822681671d6c027845100ae114c14b848f0ec21e5c2d48eb30dd614047ec89d31c9205c4059424b853a063437585011d8507d6025879700d2005c02785a92492402c060885f0cfa123c1808349069e274c724845d06ae11ec059c9f5145a275451481ef145d01a60258673002e013c034848f00ae00d403a84590096078c42f81f50e1202ca0fac04f01ce012a059c0231b26353474e8e4f016639920f1c67d100e1392073c67d04c503063b0875b08a24b72034c04b002e013c05880ab031a402c68a885f091e19f413187091eb6008c0348f450e861a7c16e80910526030422c8533056249744ed93bd13c1030642f8023015f0a4c5fa858680d3008c00b85a317ea4efc344404b802e013c057805700d21afc02581b303623dec103821d01820a7403992450d2a1a4c33b856703c61ccc07341e3806a091c997801f02ae0ffa073cdb70a89030600b804f01821c2414040c1802e06c435f804f0cee201c0b0891d0a61012e057804f002e012c38480c101ce053e02b8035048e01cc229902b003d039e00b885f091e13b49df8e25146e28e430a89c28183012c03486bf0182092c21140c1802e012c38480690d7e02bc24780c103ea0d240398315248a1c543498e2b15ea039c6f983a1072a2e845d48b8d1726184c21782a881cf039c6f9839714c21e9453240e7944628843cc8a1e8183005c025870900d21afc0578e2b0182039c113817b272a1a5c0b440e7829e04840b48db703aa05ea060c6bf009e1674109815b0cee201a025c0af00ae013c00b80e710be012c06080731e7a114c8158eb303330e6c6f940c1809e0a04034404b802e039c42f80af0182013c03486bf00ae123c1b9829d00e60a5c92284530d2a1a4c815804b044e044499183ff06ee1b7c1428e2b1d6637cc57a81e309d1012e1098f9d0936012c0ef8e531d1a176a073c0af0182013c0348373053a01cc14b80e7025f074c24d40e7806a19dc6d082688183013c05780690d7e005c211817b015a03041b9829d00e6491434a869307ce4e542cc8f9d009639247298b010bb50306056804f06e60a7403982970a3a43749224069815e015c0278035091e005c33f812f0332026c03481b11ef6081c10e82fd01821c24128807501ce0a446db8565089a26c41c740e788b2039a060c1b10182015c22480732646148c229430f8f721efc5d44309979e1ee45e542fda4fe058448e84510d3e0dbc1784069833204bc027867f015e015c01a848f002e01a4384825100ea0bf442f80231c490bf638481f1049708442a1815c83e311640f8822702ba164c48e853283e3084c0ea8db70522)) (q (ReplayFast.packedGroup 6 0x492415680d104ea40ac0ca80b081d3409c96340d7803e1afc2c980d681cf056494840d7803e1afc06080d59e720a1a069cd5318d205b468640c987ea4c22060c01f0ce2123c027801705aa098c060834f0c3e0ab2060c497018202c2063d2490c6e0ab476182770d45030600b804f05aa0f6400f86712316123c24b80eb015501a60908041818e15c42bd8e18803f006c247804f002e0b5433f80410606093c12f806907520ef428690df003e03040628425080640ac108815c818f4ea471640c1a7fa1d2443a832e80d3013c00b82d50cfe010412f824f060616ac00d848f092e01a406080c58efa1e0c91490df003e030c26682288183005c02782d5092e123c00d867f0b56010418180691e663ce41ea81630b2616ac189813d1b6e0a42034d3fd0d3e02c40348fab0fb101a679c851100d2058c6a983d50bc20fcc197923d0322034c60b83871b390106027801705aa19fc2d5801b091e125c02080e724920c041ec83d106ae058c0348f3301da08743f040698fb201a2057d14518b1010624b80b1009e005c16a8015003619fc2e8848f06f60104208841708361cb40578f3309f502be9fe832f015e08541118110815f0c4c23d90df0046114c2768db71e3a03d45598bbf15f62eec5dc8bbd0f36063a020c017009e0b541ec819507a20104760821d0fb9010600b804f092e006c247804080d31444071404185aa0f6410e82d507b2058c33f85ab0081012e5c38bbd16964d7418d40419b6e3bcc14880e28037125c00b801b034202c200dc04f002e0c2c16a801b07ae0f641f580410ce2067c9d58637069e08c419740418036123c020401b802e013c185848f05aa1da433c93ab003a006a020c017009e0c2c16a867f07b2174407380d6802f125c00b8671015e013c00b85d1159e01040278017009617440578f4d0a1a0904060809b0422031442f82250436031c33d867900d20e6c5228e52818f013c00b8041009602bc2868241018217447a6809b0422107406382970e4602fa063c057006a01d433d9231002a0912062c0350cf602fc03980d4818302bc28682410082013c00b85d11e9a012c02b80350ba616ac2d4817b0366108c39f841f015a19ec14e835304c201d422c861d01820dc429d859503da3dfc06287c90d3611342a58e22818b06cc0bd839b0fae1a6430287451c89030602780ad01820ed40ed8122815f01040258017015e0324338804f00ae1c242e985ab0b52031c0d8821d21d619e41c08157018a4d146db82910a11031e027825700ae00d438980750c3a174418a8323064e097438485d321d603c4086885f018e1b9c3b6837501d1043602785d30cf207c2078c04f0ba60c8c19385a9018a217c06386e706ea19e4074cdf3277e275a062c0c507021df402a40c9802e19c40208017015e1c2408680f0815f005c33880410096013c00b85d1019202bc75e8ef700de01c4110820d278e043c33d80150cf23b3c0ad9011057203a2087c7df0f063b3a057c04b0192026c0208057009e00d400b80af0362081c10e867b01aa01cc12c84530a4602fa06ac01505f902be02780570cf6035414e807304b2491422980bf099a02bc815922906de057206ac04f006a005433c80d510be0782064c0410096013c00b85d10ba616ac0bd81b3015a063406480bf1dee01bc30c831f021a16743508279144d043633c80ec8193010400b80c91de603c62ce867908c638aa064c0170cf2010402580170c3a01cc056818d009e06cc0bd80350ba216a433d826103b6079c34185290a760f2c72440bf80ae00d403a8453049204549914041817e012c0278017008219c402b8035049e3ed4183850d0572108420f810d01360322020c0bf0096013c01a80170ba2174c02086bf08463dec0b04041817e012c02b804f002e17442e985ab0a1a090407881631ef6086c20f81af015a0c947f7835305ce02f40ed804108b2093433c87d70f0237cc25285cc81e300d41d840bf802e19c400b804f0096015c0788035049e3ed415c8679060e43ac05f80bb24524d143a48f650f1208a2078c0170ce203c40b4801702e2064c10e810f0cf2005c15c85291c92394c77989b90521043e00b867902d205c410e819301e21f7475f810e82e3013c02580f1246205a402b80170ba606bc05682e7031a136c33c8eff08a2043a074c0e91be505a600b8671002e012c02785d10ba619ec91881c9009e14b401a832f031a02b40b0c133076103b63f088870fb1012e00b86710095035e00a801b807a03f423d9129278e3c14130801b0a4d012e06b80ed009504f628b85e0822f140408b40ed843602c2071c5e10252145a034c91d0599012e07880d702c6013c00b85d30b5602c4055821d00ba424417680e3036219e4034870921d6012c0ab8381268a1d2434c939f08b237cc09e85e10522170c19b80ec827b13bc148851680d3005c055804f01c6035c0d88679031a01740589091043a081c07885d30b5637cc27c806902ae24740f38567045a177a034c4f905da05841b384dd15d2005487d860b06ae01a45d2830f1c55038e055805d01ae005c027813d01c643aa09ec0d70162064c15c80f1002e19e4087c5291be5005600a930c821b143418390df084243ac05f83b92451039e924834f0601035e078804f002e174c05880ab00ba043406b810f01ce43aa087c10d009e) (ReplayFast.packedGroup 6 0x6c00a801701360b545d882f1016619cc95e869e8167006c027801705aa005404d8bb105e213246db859304c63ce40cf8187014207cc24782370cae02cc79980bf871613b405f93bf17b62f6443e8b66817f2e545cd8b910de22c9a059c057009e00d45d8804b1b6e164c4038063046e01a435180d3089a096c10382ba803f03c400f80eb1d1e3712025c057278e3b3c03a4015809e174400d80170ce219e40258015016649cc2ce878127fa030c39880ed0a1a055405f853321f23db2061c04b0036005402780170ce219e4059859d0f020b541938323060610640768359017e14cc0ed81228167174416a85a903823bcc02982250166095c10e83d88167015c01a821d0442084c1ec83d500ea14cc8758f290c12156c061822880a70a74181841702720d6a00ac01b0096013c00b8053002a19c424b804f015a0f4c3c3922909fa340c87c8564802b013c00b801b0096014c01a80570cf219c424b85d10b56123c16a85a9064a0c8c14e916306060054059841906a201d422c80ad018a0f4c3c3922906f213f429d83d70aca13440b1809101ca03a47358ed9196503a607d85c109e1039633880e91c56125c2d585cd092e1adc10783991c0646646bc40c784e23852062c1e5075902ce1e883d90166136c0cd88be81670f641e884ed263a06b42b392051e51014e0e080ff021a3bcc3c3922909fa340c2b28ecf022e0764991832f082e0d6a025c0170096014c0e5859480a7013c2e880c700361cc4338804b0a1a100401a8679092e16ac24780b3084a1f5c062877d003a08c41279229065e140431784cf08b21344276852d00a6058c0da80e5079617141f28db881cb08142e28db91cb6397445e908681af37046a08e871cb2417474440b3809e1744063801700361cc4338804b0a1a19e4247841b1b6e087c0598073017d02ce1cf841b0165031e338804b0cf2125c02785ab0036015c01a848f002e0b5414e916306060d4c20c841706a216646db807508b203cc77391ef02c6134477f8f071c56031c5f380e517d1031e06b80c681e736dc2cc86790ce202ce71584ed277e2f5c5ed404b809e006c01a86790ce21744247801700961cc405985930b2a1f6491980c50efa1e0c276801d046248a4871832e8167013c2e8804b0e6219c433c87e11b6e0a44715407180e6114a025c679009e005c16a830307b21d64027801b002e19e416a830307b2058c1e8829d06620c8c1928327006a015c33884970b56123c1bd804b0f2e1f74059874700ea0de422c8195257e020407980ad1efe13b434c8071277e031e2e28dfa80e30f2c06381108097013c00d801705aa19e418183d1053a19c424b85ab091e0dec11b86571e6636dc779829106b604dc038804a82232e6454a8ac113322f8c1f0810303f20cea079c5ab0e8a3992063c0c701e6181c5628a691542254c55f86fb03f20522079c99717aa2d545f28a930e3e45da063caad0c0e2e5a025c5e100963ab42338e6a8097012c07987371779006e0278017027a132408880c702ae006a063c04f002e04f4264811102c2006e2ce804f0b52005c16a813d092e006c08880c702d207fc05541698cfe1da49a140c785aa13f468182ad033e031a0b0c04f002e04f426481110b3a013c00b830302c23fb410e811082c304f4027801705aa0c0c8c5848f003616a433f87690ebe1bac27e8402827b013c2e98111003619c433c81610a1a05a409e816c82d3005c0888417083216720b0c671009e19e42e981110036058409e816902db437c201416987f20c8209ec04f0ba6156c27e813d0d3e48a41f9934482c3125c05880170cf2013c16a830307b20f4433885d10ba6044400d85a90382065410c820b03423bcc23d835b09da05842b584531e52006426741618ab640ac34d844f04b1055e1a7818682474afc0f54111892e02c424b801b0222048c055413d8a061962094cf3909ea098a091d1370d2e4dea088c04f002e044400d848f05aa16a433f87690ebe1bac27e8d030aca101c0ec832f0606462c2014111892e044405841178606093c12f823c8223013c00b801b021a1e2c3c3922909fa340c2b281d9065e105c00b804f003604343c58787245213f4681856503b20cbc181901b0cf20b549a4410f8f660c3a086c67127fa159c34f91371ed900be013802f005a300a07acad90f3a1ebc56d40f188f23a5c6e340eb8af215c46e1401f8b0237542ba8dd28037013c00b82d5003e1d7c33c86730eca006c1df8f0704c64ff41a782ac8037005c00f87650ce6125c00d849922d103a65ba8b0505662cb2071cb0713362f7c5cd8b57067a1c7206bc6b70d0d006e00f80170eca164c00d40c7900e409c267854108a5006e24b801b0161030679c8f8104c5006e00b801f0ce61d9400d8f2f1b6e154c715401b803e19e4027801705aa0c0c8c5867327fa061c78287651ece16a424b801b0d361a7c247837b0156024411381631b6e154c07180c1018e17dc20140c796962eec57d81ef17710306094845a803f123c027801705aa007c35f867101820c0c06b80c70d260fc478380e901a21b9c31b8506818f007c02780170182035c1d486bf06060c34338849705aa16a40638749100e409c37580b1082210ec05582111efe045c87d40d7803e1afc0608017009e0c0c338801b091e125c16a80d70d263ccc1ea80e904aa)))) (q (q (ReplayFast.packedGroup 6 0x5220afc00b1c11052664081491c29055e2308e08829337cc0a48e2082ab1a9c0cb4117893a1acc08b405b9c46385464091890596474c3ff88e7093a42b4016800b08523824712918708ea38a46b1805b0a36377c2ee85ab054219020a8c6ab09c105261658148829f38bc8c38e328293143c2b7810c827b1d4c1754137923e46d201ac0352646012a073c4ff01cd04a68fb87f72001049616b8ec107a9048e15093ec822f47b491040ef8fbe424c1fe8226800f001c07740eb88e2015c01b80ea822b132c3174017802e1f72088cf651b6603f2086c18b021903ae2298fe31eca09fc08884cb01d6487a088ceb9056d04369158850820316443b387ea81d71b8c2ec405988de173c7dc80eb00b247aa07dc47701e64c5c07d8f1507b903ee01b843f20963f8a079c05708ee18ac22a40f1894242b2076cf15243d03ae23785eb236e0aaa02cc5cf1f72132c28383270656075c887805881d341bc11a40e785ea2b7a065c133019503961128510801b0b1c00640d7804e035a071c02d0abd035e23492aa81ab06048cf8eeb02a1034e45483ed205d034602e8777093a15d444d80d10d22225416e85dd1efe46c422b40c99c46032470a40d180ba1abc2ba84a90eee228c44d86910b9622542ee868f08ae12040e340c98926031c35785750eee1e5c00a859301922fac2008f5d0f1a0a42067c4691f4903265f581ab1731031e00a8e2881832abc5378ad6803b1c0c00e80c0818b2c343d28af281874eb42a980c30f7a1eac5fe40c38aa64eb45d387a3174502fe38180c081672ee45c387a9177d00be017827280f72e245e487a5179901d63578e2880e72f245e68799179501c63dd8bba801f4c54007406f8dfe0cd2035c34d0c8901a61ce812480bf122400a405b893a1522029c03d23a1013e2d88662803f195c536401d9f363b7c14f8262802b033c00a8e0880371ee45c54015809e005400d85eb27f21d0c35e862d0b9216a400e85d70f0240f431f8f9b0e06479c9f086ea803b1af42f5862d27f217247e285a922d201ac3e287c925b601ec14f903d0a02034200dc0150d7a013c2e485eb27f218b424b91870b52006c2eb87810f0e40f431f8f9b23ce115c27e872700b602aa00dc0150d7a013c2e492070bd64fe43168497230e16a400d877d015617ac02e805b08ae3d94759863f0e521c9419785010dd5006e2f5862d0f221b9c36f831d0bd618b402e805b08ae2bac7b283271d664e7200bc50d05990056249804f002e006c00a84c9003a007c2ce805302ae10941f883ef0acd014e0278053053a0b545d8805700de01cc197850308a5014e02782d51762061c403849700ae02b498590f9065e017c2818ee4803f013c00b801500a6125c0ab84c9003a007c2cc801b00c622a4034807107de4e52034c15709920b5411b8263033e201c79c8f5b07520ef424b867f02be3e340b2825a80a7005c00a801d003601a4029806f80e649140378673031a125c056406f809e0b5433f8695009e0b5424b80ad272a01e406483d124be0f52029c04f002e0b540348015100e067c02984c9003a007c2cc801b00ae00d4247807508a6115c22c84ed00dd01d60278035033e0c8c19580570546015c226849721fa02b2034c017002a007400d806900e3013c16a805726460a742d48073248a114c011850102d21a5424b939480d3013c00b82d5003600545d88057030e0cbc034810b1dc901a6027801b091e005400b819f006a0b542768bb100ae061c197880700a6132400e801f0b3201d422c806908ae01be06b806f0ebe133c909406f892e19fc06286a51ba2353c8828cb280d300540278017033e0b5413180530992007400f8599003600d42d481130a0205a4909875f092e4e5434b80690e923ab41d9836d02ca2902029c04f002e0b5400a84c902510076027801b002e0b5400a84c9091e16a40ce801d09da04a4029806f00e21e2c0ef80b30dd613f42b540b38ebe0dac9a2407185aa2ec402b8ecf065e0764281805f08a601cc403401d809e005c00d80b3003a10449918071017e065491e407180ae00d4123811500e102fe00e80b3009e006c00a801705aa123c0ce8bb1082213246db859326460404050823709da3b3c0f9821b024e24d451a82ff13f100760278017002a13242c9801c80df0c343b48716803b013c00b801b002a02cc00e819d099236dc037401d85aa065400e8247265e0da40e9815c803b065401a82d504d20f3c00e836902b6073c991406f809e005400b84c91c5602cc027801b029e02cc00d806f0036013c00b82d5002a015c04d80b301860a7405081f3091e0dec2d48073248a114c06287690ebe1bac2808fc70ce60f6c07180bf0592031c3098bdc818b19fc34981208187013c0598017002a132427a40bf976e2d2c5c383330e3a2bea059c04f003600d402b809b002e0b540508015176213242478237030e098c0cf88071e72164c6db84ed016610441d483bd00960bc40af82110576113409389c5267e291c3018d6113d102ce0278015002e0b54403818700362ec4059819501cd02ce027801b091e005400b819f09da132416a82631e720c34403809b014216a405980bf0ebe19cc375862d099e113430782c8817f02cc027848f002a005c0cf84c91b6e164c16a82631e7207cc11b865701863ccc1fd80be8187164c06a40b3809e) (q (ReplayFast.packedGroup 6 0x3ee0798df3005a000c3528ce9058e496440840f39c3633846f980030d4a0b1c26a91d31c3e1ffc00a88e70b123872078c00300d61a9470a80f101f637cc8e784d1005a01dc0798467237a09cc53684a1002a14e2079cdef01e60b0c00a86d5086d03ee00186a5058e00b407d8467102223d429c801519d503ee6f780f327f600543ff8e3b0daa239c33340f180061a9470a802d00ee03c407984670a7220448e184a1103a227413992ab214a1fe426885b51a32463c0d140f399d237bc7a38e3c81e3385400a925b1c4a039c66988d309bd039e0788e2680eb00cc23a8627248900ce019813327d901ae36980150da1000e073848f01ce124c0508c811c2a039c001801500ea37f400180e7002a026c03587971c2a11047108ce31c52128432a9227277234940b78d7280d7320470a80e70006005403a8dfd00061e5c0738e150882026c00a8ddf1c42338c71491c109423894913806b1a49039e71380a101ce1234079408d811a2fa2079c00301e61d3471040f39c2a000c640809b0f2e110435a8ce30942454c79040e9806e03ca073c0a11c4e37f464080431c2a338c00580f11c1235440b8408d844a2e92001c0a11c56000c2478e1500060054074809b02be0234640849324b638a471286ad22ca22743fc888319c6039c9df920b1a3e192c6ff40e7a2a2496c8e1889d0ff237f4710918f1ae502362c781608007389c0018e1501d23204715809b19c6057c073814f0119039e04d8ce300b7016c046c3631c51016e0af809b0d02338c6928dfd27be05c2027c5ef05363b3c98b400f83aa4cd2001c00f091a388470a80e9001e38ac0278e270266163c20d81a1044e077c0ec81b522a2026c0bd800b19be35bc63e84a10596000a027ce2701d238540078e2b22a23aa40998c81001637cc3a982cb00fa1ffc473851f1c12051c714400f81d238ac2c781331c2a026c09181a10836089c0ec81df0016016c0278c891c0a33ac7188e11005a12843b391cf2266411c268925b001e09ca027cc81013604cc2c781a10836089c0ef81d9036a013c899925b01ce33746ff8e030ece1acc82384ff0119039e04d913324b604cc46980fb1786334c991812a809f0b2c027405b9c4e1484099858f0342106c11381df03b200cc04d815f02d244cc3f085a324b61d2c3b1931507620c2c1e48a6d00b6039a091ce27030a03a470a8e2b1902026c1658ce3009e37f407dc133006603c471281710246358c6ef404f8016013c6fc8e0b005a03ec8b08e12830b389c0748e1522a23aa404d815f190237cc3a982cb00fa1ffc473851f1bfa05c40788ce282fb105c208832e82f7015c23893172266114c2b08efa800705d4571800305d1058623a83dd02c249120b4c0330266089c0ec91331f5603e438383b082c3140c27e85e90bde3f644238784829f163c2388147278e03fc7674147a30e1e0402b858f08e24c5c22993c71df6140c7ec41178836454418593f081e703cc31940fb8066051a074c0a10056123c640809b0056124c70a802b01d2388c6fe80151c4238a4671850f0ade057c6688d25006604cc0918f471bbd01ae710802d259201ac13240e99c4638ac70a802b1bfa0054016849d24b638947108e290d5a47042b790a51bbe4b24692816f2466103a035c1330066419c7b0935b03a6073c268829b04e64fb422c806b156d0166898807c8077309470e856f093a137c7028025020e11a48f480271bca35ec44e91f50076220c08c909b241a1754696402b9c4e00ac248802b029e06ec71180e9056a14842ca8e151b5637f4671856f0a1e03ec02c81171c5238948c38c1e81d300ac24880e8820311b471240e99c4600ac0748e150202053e24a8e20822319346b941019bfa307c07dc4690852143c24e902881d30284015406d80da376a02dcddf1c4a1acc482404f8e2237f2015cc81005602c4711805b1c2a00ac02780ad02be1234238803701d24c4c6d580071c4101663558136809f016424e800b015a010c0288da51bf2013c25c8007113a37fc3fc8fc322ce347c6ed803309ce03be0a58d6c80b315dc6d5404f80861acc0b48660800f06042bb849d25264b24175865f000d00ae640802b009e02ac02182e2809f0ad40158e151c46013c71080ab0ade127407d890d00b238a40778dde81f70b2c0b040efa42e3e7c8b3404f9c4206ec6fe856f093a00b460f8ce308d2033c02792b48057388c70a805b1c563204015848d0b22106c3b387dd0202473c0af809b00ae1c1c26881a701de1b6422983dd08b23eac1ec82c1237a37f2077c0330266089c1fe80ef2266044c1ee40ef9f561cc49ad8fa88057053c015815f1c4203bc8c385550ade127407d40ef81d60444077931302a315bc24e9223244e22740a58d00822315bc24e931501f7489c69240ef832a015c23884531eca056491e80348057026c20d81330342057c088906f230e03ec077817b02fa38cc2b68ce51bc20b3c015815082fb15bc6718d731c524bbc9c6417b8266068420d80ef04264d3a088c05708e200dc075830b0222114a0a7c14f1bfa3884287856f19a234920a7c15f1bfa04cc019849d215a05ec717814f0246358c6f0417b893a42b4214850f0ade46d40b8ce25230e38a20a4c46f00b208d202dce2300b605220b6cdab183e047e08f8d2482d3461c70141619c4a4e4460f414985c6) (ReplayFast.packedGroup 6 0x23401f804b273e47ac2858f6501620bbc2d38091253600d444e906701c102c602e8f7f2122075c10680fa811b12bc00a8035009f22743fc8c810042192c2d68d2c8097007c4868101095e005402582ef05da179c0489067006a227407081a1009e02ec01990fa809f00fc0d0843901ed012e00f890d020212bc00a805d05163dfc84881d7041a03ec6818fc10066038444e8035806a4a3404d8e3680670c1421c80f88053322c0688c84803f124425780b1003e11bc8f584f7273e177402e8521012e00a4247804b1c5200cc97c82dd1902049c7138fcf11da036a019ce290a4200cc16e804f114603ac2e5829501b634b2019cf7f036a013c44e889b0ff22254073803315963212025c01f091e00a4290809708de4e7c2f785e90bba47ac02e8085095e00fc072837b034203c42a392f903ba140c27e82dd01d205f40258e2b08820f1c06f889d114603ac7fe85cb01e603fc046853705ee13442b3843f0442188c31280f9018201ec1e4806512ba4a6453640ff9c561d3462081751af503ce23e84810a2a1a346be40f1807e0522072c48f0052148404b846f23d64e7c2f785e90bba01742578ea901ca4be40ee850309fa0b7407480eb009638ac22083c701bd012e2c78fd900961e142fc856681d7227445187f90b963f3c64580db191103a62f486cf0b1e012c82f877f0acd0396070889d009d03867548df30ff23ff47e78c8518ae32242b784648053025c237939f0bde47ac02e81d1215e123c0148df3032a03a498783ba805338a464080291c4d037e68784b8809f01ac01ad2231c45007e2489393012e148401a80e501d60404078810500ba4be425786570d9a4c5402780df1c561d34425889d1f32193c07f86690cca0b0400f85ab243902360f98be9011a2a6411083e1134a040c19e81cd10f6101206fc1a1007e163c20d93f7026a04b407f80f30ec61d7477b82bd0fbe09f407080df079e0b5c2e38f1881e7106c2c781a10fba1dfc1fd8117024903c66f98c811c5203cc71240eb8cae12bc366802b0af61e5c98a852102023894714859325ca034448f889b267235da072c4af006a195c366805d0a42074485780eb22a238940788df30776112c07f930f064a04fc141800f1c560fdc39993b71362460407240f181e2311469780f380420552075c1d100ba42bc25786570d9a4c54290802b0f2e15ec3a680f30ede065407585f5021b1b8437240f38f2e164c5f4403581e6123c6448e411c7600d46bd41059c4a38a4921889d0ff2039c14a8d012766311207fd249203103ee01f8f652636141a079c14503a2123c6448e411c76490c44e87f91f9e192c0b187f11a59003e2c7800e81e3062407387f91c52227492140eb80ba115c074cf6502b5039e7e78c808197005471340a189224e6204dc4af0d4a1ad4015406b895e1a941e3802a809f138c877404b807e11bc21f90ef058a159a01ac1c3248500ce24e856f254500a632486ab1fb5008e3a9904309623fc2001c003009e0ad2001c0f10066000c0508e15000601ac01980290d4a0054011848d056a015c04d847108a600d47b2804b019603a467584a101cd03a671081511c45039e7188d2d27de38da025c47100ae114c7b280cb006e04540734023806600a4001806b002a008c70a800b1c1e38446ee81572279008e7f185f10d2611c402b8453083600dc075858f09fa159c7f280ff0046206c1ab804a81cf0564025402981360ad402780f30051013e019848f230e013a014c033000600a4050c48f0d9900a6001806b00660ad40508df30d4a00547f18693005203ec0748035020a039c640410588e2015c2298f65278e045498b8139042e1dca07dcfe30d2611c49e380a100ae37cc35290c301f604340738c8319123214754813c81cf37cc0738ce51c6235d40948e2c81cf39446f98ea900fa1ffc3fc88e7113a488c56e8e368053005401982b508e202846f9803700061a9470b8e1d18fe1d4c165818b01ce348c01481051fae1ffc3fe848111ce3ba4336937f0a79039e6f98033056a028463f80151c3a33840018fe30d2611c49e3806b00ae430c6b881291c32043407d404f806611c401b80030d9a1b3c073931702623f8c310804f087e0f748508f14822b0a74238805708a63d949e38037025e096421f81150286141c19590a281d33f8c02b847108a64f1c8c380a1006e03ac16d858f2562140c2b381b121423f64025840b01d2274c85e881a821b015c23881331fce4e147f440fb88e2015c0998fe701d24f1c8c390c31fc6028407582db218e0a9c2c7856710360d2410390bd13a503ce246803281cf189c7f1403588e2015c2298503214200d203acfdb09020432019c09b1bfa028401984931902039c0198e1500061b2422086a502be01d49df8e211062349202dc51502ea46a48c740339902338c70a80e702be461c7148e271ac6377c150803300b5039e07380f181423202073cdfd01e603c4001806b1c4a03ec23380e7092648cc135800300d648cc249802d0d4a128418c40e781e203cc71280fb00061a9409180e70596137a07dc00300d61a9467080fb002a124c9198e1f1c2e348c25686392192192c852860109661ffa07dc02d00061a9470e864f05961a2a079c0f31be600b400186a501f6119c0958015058e20446ec849f19d904ae728812388ce00b440888f509bd))) (q (q (ReplayFast.packedGroup 6 0xa40af847523d613dc007849f2696001c0128e21003f10a48cf801f0fed0096008804b001e00ac016849f0049001e00780090062012c9a58011005600b4014815f08ea4e7c2f785e923d601442578003093e002c00a8e230a0613f400388cd226643e49578f7f1bee4c3c9b18f8701c64b2471586a500aa1c94375875b0e91001e711800f001200c4025934b002200ac016802902be11d49cf85ef095e000c0288077093e002c00a8007277e3884692810900b619543528d7301aa4dac0f2930f05ba244c01f9254805300a424f80070096496c015800f002200b40b5403199c6002c24b8036805300bc005402582123882008c6430015003e249800b9c4e12bc015804319c6002c04280770069002e02584af0052003c00580432696057c671800908ea015c22a85dd0bf605c490b88a30b960b9406d400b808e002c0048007012a31ea005c4af0012000c0208007001637e402b918708ea115470385dd242e228c2e587d2801f00ac012804b0062320492c8e250afa12bc0048003000e1acc2d88fbd113a3ff47cc888301ba10c46f9800f09a2209c008403180523882012c0250052496425780090006001c01c80311bde36ac1aa84a1007500c6025857d0d6600c46ef404b895e00240018daa807338bc359803900623782012c029004a001c92d80071c0600240238095000e33c4257800900060104250800700d9011e0038e628083001c6dd403b9f4e4532014c495005100ae0038dfc805300ac2de80259932001e00384af019606dc0af8009005212bc00180070d0205c46d586b3004900e6257800900064d2c6d6402980124bdc0144037810a00d62578009000602b2003c48d000e057a014c02b0051001e01580070f4d00ae00484af000500a6257849101590096165924d0ff222742be84b908fa11fc012400789224e5c32b800908e212bc04a939f0bba00dc035804b006a02bc25c802b005200e471c8e33000e36c201cc009095e02bc25c889d0ff2459c32b802b0f2e166445185cb1f32192406888fd0d1a04dc6d78e2d1bc637cc16e8515249a43d47bf8d77058216ac03c40379a1e002404a8e29006e36b4641934b242e22743fc87db1f8637cc6939235029635d201bc6ab0c920024238939f0bba025402b81a5242e227445187f90b961a3416e93b126d606d401b8f87114d00de635902318ad00d60048471273e203402b84af0d9a4c8431080ed1fcd00960048037249a06048b9401185a64c040d4830b04660044131401f912a143c34292008013307c0048495095e007c0129188805f12bc063402589260026004801f095e00bc7a7400f9b56160c69240099c4200d4004801f004e11a421684af005e010c007803b0136485425b80d7113a227c2dc88830fe6009416f8040804b11a42d280450072009201dc01f085a12bc01d8e36804b011c216800f004e11a46bd8d77242a0092023c045085a003c23481071c6e026c9e1404199ce1b5c6614035803e00bc020803502bd010625780430942338a01ac035095e010c0138469085a338c7138041277e483413988810d6a200c7158fb7036a3fa2020c027242a3894022846922a235cc0208e2b0d6a06fc42540418f023f7a01ac4af008638a4671804f1c4d00be24b80098012007c6408e2108d212bc01780431b564cdc671402f895e00542348dab1a1e4562007c4af09421274416400999023884017801f004e11a4216800f1be6002401a889d0ff2220c9d98433086a35cc26893bf25a21bb2004c01f005e12bc0048e2b00820054064804b0d4a057c8f48e231c520344055402f99020024220801f1c4212bc01784a11a1e00541b0402f88d242948f4889d1a4a1fe48a893b31ae5002603d801f001212bc00a804b190200bc0238e208097127c24e8e38808f11a485280271c4634942b792b52466033c2d58ddf05822bdc1708e24805f37cc2348e21001f062c83a80cd1c450026640807b00121d9420d858f2732002c2578015003e11a421680471c1638cc9bd849f00964efc6938f75005e0a54352901b001e17fc3f0404b85ba48cc0258de0808f00249cc84af00f6005400f8469214a343c0af937b05ba12bc00a84291c5234948a892331ae6377c28a906c801337cc2a39399010a12bc03d801503e6007c234808d190242940c590751eea3b647148d250fee1fe437e84d3093e4544766889d1ae64a949dc86510ca621943f788c5102e20cc04b8009008e46b4844835f0399025e28a90750ff622143f987f71d9a11a47f591d5051a02da046cdf32732002c00f8469085a12bc6418e0b26f602348a893bf187a349a046c2dd1be6009c0a98d7480f7007c2579188807300e48864025a51a009416f404f808a11a43558c948097195401fc2c30456422c8e9401f9bfa123400f8e2080674cc404540239eca4f3c283401f983e057c6fe80a109224e4c04b801f121a04042578015007e008c712811b009e47e2011c05d25f20bb416e81dd2616243408084af002a45442f380230342012c281803321f605f49cf830527ee1a5434c80f90b1e4a24715807b047638fc71d404b88ae1a642b54023820237cc754804b113a32047e78e510fee008c98993471af5008e7e787fd1dd2008425b80231c4d00ce02e92f90a0643ec176930b0bce0684019404b8ff23aa4073403f803e243408084af002a) (ReplayFast.packedGroup 6 0x2b604b804900a902ae0318097009101c63df80708153016c3f08e2a80c718ac13d835700c5029e4c580651561029605287b511922f82052c98700ca2ab2051c209249d0226042808880c7018c156401f8952007a01bc181006d02260208912809b02140ae403d808236ac00484890146001c23580090066012402e8c81009a059c0bf818102f235cc6f98e211a4a00f4273400583ee00140444047801232040c08046814700240198c81000e11ac866807a814300240248097012b11cc712403980920174004890f00c6001c01c8df080a3001c6d88e411bce16e4028408b9c42001c69288211ae501360038e2711a6377a024c08b00820114036804b014238247108dab0092001c22f80270852455c0c087f70ff61ff47ba8ed9111a22543f98ee909a6135c52786310682047404a84a30ae60134942928b1132168432e87390dba09bc46c822f1126219c3bc87e3037202e204ac00722ae1fec3f98631149e117c0c08ed91eea1344711828922ae1ff477487ff10e204642d58181000e10b471386ed23c60be41858df305961d4c1d283a706ba080c04a84651ae502860458d24813f38848ab8daa8117382400780071902450c021401188e6022a000c011000100360068000813b231c000409b87a6000204cc2bf0001025e9cf8000812b4d8c0004093a1f20002048d1eb0001023e7bf8000811b4abc000408ba46e0002043c093000102160f2800080fb07a40004077811e000203ac0910001017602e800080a3379c6458e33059e06040284025990638c40128de080e7239c87a8e2680cf048403387af0f461ef45d6406780ce1eac3db8c0080cf2ea43ce8baa80c301cc0308bd30f422f3a030c79b0f5a2f4202dc291021e016c3db87af1745016e0878ba50f7a2fea02cc949132607f44c2405788263f4a02ac001013a307a026c46b004245540c08808805f00bc033404b89120022021c0411b55005626180148083000404f8008807729745d2924f161d00de9268eeb251500d6031813a80670264000403193062e1c0fd8a84805f13142638bba805b066c07c4029927228b403289ca802f200497340158aba114a006c15321e20032008c1e51d6d00060008ce2801f122c0044007800e37f2000c00909160004640400385a24ed432482d11dc5000600480790002000c7144007890a0022001c009090a37f403080030012001c053806d010a307c01b8054800f0024036802d010a001c0078e250c9e0b2c2d885ad0ffe239c776913f0cd61a94715874b0f02162c00b400f801201b40168429090e388c2558010800f01b403b8003010a00d2001cdfd00c238240268003001e001c00a80091ae6016c60f8e2308be163402040038006001a00ac0611c1237f40078007008a00b4253842b00624544008ce231c42143c01d400f8012003c003c00900da001c0088e091b5600540434011800e01b470480111b55005601690d91ae500467c5807c800f017c7138dab1c1201b40188009090e001c731802f1c861d4c1688e4300da00c400484871cc6060400a80bd00be016492681b50ffe1ff4961887110760d7401483a31cd610040194007890e00c4016802f009a129c6f9817f05a2004486b87ff0fee1ff40da88711006223477492c301160d7402b8e210ea60e8c0fe854d00ea14fc003842f234100be9a781b50596016200ac009005e00542448dce802b00bc0368009090e012c72b8e851d063a0400a804280970024043802d0912012a043c4891ccd012e02684a71d4e120c74f402f9b5602140178ccd00da01f40258e5680fb129c89088050ff216dc077402f805e36aa02cc0592242060440290b71cc500be0368009090e00bc6f9817f05a201f43fb87fd10063ba471181bd241e4484740402f80620024243806d005e38240c0804d094e195c03b934f036a016486b802d279100be7318e9b005e3a0203dc00900f31224713406d801201ae2458c8080c3017c713405b8852044202bc17f0e9d010e9c088951006010a028c74d0afe4eba018c05f0061012e741907f1b1100c66fe8e271a4a00c4025805100ab389423590d080a30024007804b00623894777846b11161fd49088daa809701440258031010a00dc704845f090e429471040518062012c03b80632311012e004800f001200c4245804a809f0114710404b80c602140544045890e0022018cc1f1bfa00c46924043895606f42b9850f0aae44d2018c0090062029c6d54031808a382402180091c4e012c0268fc30ffa3ba43fb880302f2121c71084d9222a00c4715404b809a0bec71140438086002201cc5ab00724252022cc1f1bfa00240538e270012461c02280470a4234947128dab277e05e42d89082808f121c71040458012307c021c0a319010106253804505963fcc0a587f72172223c6d3403f8c9e0b2c7ee403ba2464dda01cc473278e17ac3629031054a18f201bc6c50bd601844874035a30e02a2019c4870d8e1e042c590790ace1dc408990648063162c3c0900f010e159a017c2cb084d0016290818103ed000625682e5088a0b2c00280010065007e2b9801e8057018c0b6400d82e6003200ac6c1002900a60c181c4804b192416786a91f75000e053800280230b4403f400b80161592003c00701b1003e0528c80801714142b140099c2a001e005802f0022012c01580310012)) (q (ReplayFast.packedGroup 6 0x160228043001e001200cc03f008a015435880491c5e004400c401d808a012c0058079004a005400d84bd098212fc3a1803100aa12141e683c9001e1e5c024804300a6024401d93db1f2203e40028029003215fc50e87a9149500660228e310d5238ca005c025001600ac03c400b808a012c00980150f2e002c387876b003e1d0c016801d004a012c3cb80190d9e00c625f84c10185002e009802d231600543cb800b007200c47ae40398096007c03c8055002600b4131879700b600ec024400b8096007c03c8013005a098c01c80150f2e12fc260805b0136159c00580bf06ae01f414c92c0807301e4009802d231600943cb80150e860234015878e806302648b4402d8012011402580150f2e1c2c3b5801f0e8601442428409097a016c31180ac804b012c3cb801500260f141df83c3075e00240208025005a00e438584bf0982007c0ae8567062201847889025006100e68c582630886021a016c045008200541e183bf0096004c3cb87430dea02da012c0450012010400a83c3077e012c3cb80131ec6029c1a7801f04c61c2c3b5874300b5004e01280090026012c0228033004600543a58049007a029401c80111bde38ec7178c87059e4eba009c02500be004c004803305ad004e02280090066004c40e804101620604640401380260094004802b80a6006a00cc09d15f22c543dd8b10802701140b18009006601040128015077e00b40b2806300c21c3407c83510056006400980fc80c7017c0124061808a1e5c02080150ed61d0c260805b0a1a3e22016c02500be00b202dc4bf09820c42016c015075e058c0268009004a00b4011402b80821e5c0154051808a00543cb810c80573d8c4548086804b01040118071091201140198051004a01ac0218e271f2a3b22012c045004a001a00ac0410f2e00ac00a834f1ec6008c22180ba805700ac004403b80c618ec04b402b80aa005425f84c1097a02ac02d40158082008c0388015007600ac03084c100b5018602287970b3a165c03080488057019c28884c700e1005603c801500460124047802b097a1e5c04b869901a50186261855b012100ae0228079002a008c015804900d6001c032803b0ace130c03092571c42027c008864700961ffc71485ab00e501962608078805701e4244802a805f01ac03c402b8056008c03c802d808a00cc024803d0086004471d8c871c5e38d400f874d006d00ae00a80230f2e0124069808e804b378471885b900490056011802b0092002403b8015008a20ba015c7971ec60d441a3803b005600f40418065005a02a405783090f661ebc5e4402d8f2e3d8c1a38351007a020c0168065177a00f40048095009100b602287971ec60d1c1a8803d0106019403a842306f6022c5ab8bbb165e01a41368b07014601c40078a47090a00bc0248043000a01bc2398f83005a02040a68bde81171eb43cb8f63068e0d4401e808300ca02a40578bb8810701d4045899d12c625bc4cd80690f321eb44ad899f01062662045c0750116269c3dc89a501531304004408b8f661e743d789a312ca26a44b8808300d2257a015c7971ec60d4401d802b12b2254c3d78956805700ec054802b011602be00784bd25a5022e01d8ab910922aca015c79707de0f8c211808b010a3ccc8c2802a811711640f68561011500ee01d8008814f0d4c7b140a5808a01540248043002215fc717403b80760154024803d015d014e02a80070092004492b403b808201542428489097a12fc01d80c5014e02e400d80070092024404b8053014a1c143118f3e8173010402a87970171029e01d804100aa1e5c05380b981a60d4c7b180ba814f1ecc3df84bd0082015400d80c9014d00ee25f84c1008200ec56080bd15aa17f411c403b898212f425f804100aa00ec5dc80650192266201dc489098212f425f801f0182010402a803b0f6e032405c403b8066122416c801f098201043cb80c700762e940b183531ec60eac0ae8a991f422e02063c03309120b6425e84c1008201543cb879d018e006c03289890193014c04540c786a617f47b1924f07562a6c0ae8a5f1f422e0a060c04101822c3c58287b70f3a2bcc2fe8b108183010c06080451c662b2472040c5808a015424293db011503063548e26817b2b5c56a879d158102ee0478048817326945e5806515a902de8c08262816735cc9688d248163368c63540a981ea05da04ed3bd0189024e2f48096811702440244079804601c600792d280630f8c0698e55010d008e02a8008803f003c7cb401b808612fc25e84c100aa010400d8bb9171207f41018201007a2a244c78a2d00ea2ca402483df0122014c5e480a90f7a08fc8ba8b63169a0df4206401b80f212fc25e84c100aa010402480910046007c01880530fbe006c715405382160d640a0401f808200cc02a84c1090e12f425f80230092025c0488007091212140da807502261a7c0388e2b0fbe4f6c00f8c830eaa234c2f787291bc20274049814101163d94029401f80aa00f47148e2500aa012425e8007012213dc04b85ef0e5201ac049801f1c4501c635480b30afe38ca011c4bd00aa0124048803d008201c4089856107fa07b405785610f2a423c3738022815f00447124071897a01540248097011e0a0c1fd869905e500c60388031128e07f44c64071823200c410181f9150d006e038801b170d) (ReplayFast.packedGroup 4 0x23009201ec027805d000e0014021803d0852009c007806d233e06043ff87f70fd221c47668e250142002c00485ef012238a46fa8e23000637cc165875300020d74008800d1ae50046022808880130044004400180020e8a005c4730011000e004850300ae0052000c04303e601e4022803300aa0014009804303e610046408007008e00f40248e21013e10a4712847300961fdc3fe8011012e02447138ee91c5217bc6fa8e230b1600540058df30e96006c001842f0a7a14540008d72802b11cc04b85ef0122024c27e8fe50015004e022803300aa0014242804303e6100427680350026162c692811f190205e400a8059126202140d64015808a12149df4013808a01542428007006632049df804f004e010c00b8e22800b0014715400b8d96162c2818784800b011400a80050f2e012c3b740058082011402580131c62004c002800b0582012c03c8055005e008403f87fd1dd2010c00a83b7079a1d2c2bf803725da35ec0268e3680270114002800b0582012c009807900aa00bc010807f0ffa3ba402180150f2e00743b5870d0032445405a800709b202ca00cc04b00f201540178021002a1d2c00c4005808a012c009800f008600543cb801d0ed61c3400292d11f05))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27500 : (runProg 6 (evenMask 217) (s27500,get4 s27500 0) p27500).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1055 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 50, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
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
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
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
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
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
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6465 := (m.poolC false [23, 43] [24] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6467 := (m.poolC false [23, 43] [58] 0 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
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
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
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
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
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
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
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
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h8 h21 h24 h38 h44 h72 h85 h88 h102 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u103 := (R u102 (R u101 Z1889 101) 102)
  have u97 := (R u102 (R u101 Z1890 101) 102)
  have u109 := (R u102 (R u101 Z1891 101) 102)
  have u117 := (R u102 (R u101 Z1892 101) 102)
  have u69 := (R u102 (R u101 Z1893 101) 102)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6465 u24 24) u44 44) u88 88) u108 108)
  have u89 := (R (R (R (R Z6466 u24 24) u44 44) u88 88) u108 108)
  have u59 := (R (R (R (R Z6467 u24 24) u44 44) u88 88) u108 108)
  have u123 := (R (R (R (R Z6468 u24 24) u44 44) u88 88) u108 108)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s27500 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3380,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z793,Z5124,Z793,Z793⟩,⟨Z1606,Z5872,Z1606,Z1606⟩,⟨Z2650,(R (R Z7647 u24 24) u88 88),Z2650,Z2650⟩⟩,⟨⟨(R u72 Z287 72),Z3632,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u91 Z979 91),Z5255,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1885 37),(R (R (R (R Z6975 u24 24) u44 44) u88 88) u108 108),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2806,(R (R Z7776 u44 44) u108 108),Z2806,Z2806⟩⟩,⟨⟨Z512,Z3859,Z512,Z512⟩,⟨(R Z1332 u25 25),Z5481,(R Z1332 u25 25),(R Z1332 u25 25)⟩,⟨Z2211,(R (R Z7176 u24 24) u88 88),Z2211,Z2211⟩,(R u57 Z2956 57)⟩,⟨⟨Z686,Z5000,Z686,Z686⟩,⟨Z1503,Z5703,Z1503,Z1503⟩,⟨Z2455,Z7347,Z2455,Z2455⟩,Z3245⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3441,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u72 Z821 72),Z5146,(R u72 Z821 72),(R u72 Z821 72)⟩,⟨(R Z1654 u88 88),(R (R Z6823 u24 24) u88 88),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2674,(R (R (R (R Z7667 u24 24) u44 44) u88 88) u108 108),Z2674,Z2674⟩⟩,⟨⟨(R u72 Z390 72),Z3692,(R u72 Z390 72),(R u72 Z390 72)⟩,⟨Z1031,Z5345,Z1031,Z1031⟩,⟨(R u37 Z1962 37),(R (R Z7009 u44 44) u108 108),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R Z2857 u103 103),(R (R Z7821 u44 44) u108 108),(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨Z582,Z4667,Z582,Z582⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z5526,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨Z2329,(R (R Z7229 u24 24) u88 88),Z2329,Z2329⟩,(R (R Z3076 u44 44) u59 59)⟩,⟨⟨Z709,Z5049,Z709,Z709⟩,⟨Z1520,Z5741,Z1520,Z1520⟩,⟨(R u57 Z2493 57),(R (R Z7399 u24 24) u88 88),(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3269⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3495,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z901,Z5172,Z901,Z901⟩,⟨Z1765,Z6901,Z1765,Z1765⟩,⟨Z2696,(R (R Z7685 u24 24) u88 88),Z2696,Z2696⟩⟩,⟨⟨(R u65 Z443 65),Z3749,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1095,Z5399,Z1095,Z1095⟩,⟨(R u102 (R u72 Z2053 72) 102),Z7039,(R u102 (R u72 Z2053 72) 102),(R u102 (R u72 Z2053 72) 102)⟩,Z2888⟩,⟨⟨(R Z616 u108 108),Z4923,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u27 Z1402 27),Z5599,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u102 Z2366 102),(R (R Z7265 u44 44) u108 108),(R u102 Z2366 102),(R u102 Z2366 102)⟩,(R u57 Z3124 57)⟩,⟨⟨Z738,Z5078,Z738,Z738⟩,⟨Z1540,Z5775,Z1540,Z1540⟩,⟨Z2570,(R (R Z7461 u44 44) u108 108),Z2570,Z2570⟩,Z3285⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3572,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z930,Z5190,Z930,Z930⟩,⟨Z1824,Z6926,Z1824,Z1824⟩,⟨Z2764,Z7747,Z2764,Z2764⟩⟩,⟨⟨Z489,Z3792,Z489,Z489⟩,⟨(R u21 Z1162 21),Z5431,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨Z2150,(R (R Z7110 u24 24) u88 88),Z2150,Z2150⟩,(R u121 Z2932 121)⟩,⟨⟨(R (R Z670 u69 69) u109 109),Z4967,(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,⟨(R u21 Z1455 21),Z5661,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2427,Z7303,Z2427,Z2427⟩,Z3195⟩,⟨⟨Z761,Z5101,Z761,Z761⟩,⟨(R u27 Z1559 27),Z5841,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2606,(R (R Z7506 u24 24) u88 88),Z2606,Z2606⟩,Z3316⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3386,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z806,Z5129,Z806,Z806⟩,⟨Z1629,Z6730,Z1629,Z1629⟩,⟨Z2655,(R (R (R (R Z7653 u24 24) u44 44) u88 88) u108 108),Z2655,Z2655⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3639,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨Z989,Z5273,Z989,Z989⟩,⟨(R u102 (R u101 Z1934 101) 102),(R (R Z6979 u24 24) u88 88),(R u102 (R u101 Z1934 101) 102),(R u102 (R u101 Z1934 101) 102)⟩,⟨Z2819,(R (R Z7798 u44 44) u108 108),Z2819,Z2819⟩⟩,⟨⟨(R u91 Z544 91),Z3863,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1348,Z5492,Z1348,Z1348⟩,⟨(R (R Z2220 u108 108) u123 123),Z7182,(R (R Z2220 u108 108) u123 123),(R (R Z2220 u108 108) u123 123)⟩,(R u121 Z2976 121)⟩,⟨⟨Z690,Z5008,Z690,Z690⟩,⟨Z1507,Z5713,Z1507,Z1507⟩,⟨Z2465,(R (R Z7363 u44 44) u108 108),Z2465,Z2465⟩,Z3252⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3451,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z830,Z5151,Z830,Z830⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6835,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2681,(R (R (R (R Z7671 u24 24) u44 44) u88 88) u108 108),Z2681,Z2681⟩⟩,⟨⟨(R (R u72 Z400 72) u88 88),Z3708,(R (R u72 Z400 72) u88 88),(R (R u72 Z400 72) u88 88)⟩,⟨(R Z1038 u88 88),Z5360,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u37 Z1972 37),Z7015,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2861,(R (R Z7826 u44 44) u108 108),Z2861,Z2861⟩⟩,⟨⟨(R Z590 u44 44),Z4908,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u91 Z1387 91),Z5547,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2335,(R (R Z7233 u24 24) u88 88),Z2335,Z2335⟩,Z3096⟩,⟨⟨Z714,Z5055,Z714,Z714⟩,⟨Z1527,Z5750,Z1527,Z1527⟩,⟨(R (R Z2537 u97 97) u117 117),(R (R Z7426 u24 24) u88 88),(R (R Z2537 u97 97) u117 117),(R (R Z2537 u97 97) u117 117)⟩,Z3273⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3515,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z913,Z5176,Z913,Z913⟩,⟨Z1788,Z6907,Z1788,Z1788⟩,⟨(R u37 Z2703 37),(R (R Z7705 u44 44) u108 108),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z459,Z3760,Z459,Z459⟩,⟨(R u21 Z1104 21),Z5403,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u57 Z2067 57),(R (R Z7056 u24 24) u88 88),(R u57 Z2067 57),(R u57 Z2067 57)⟩,Z2896⟩,⟨⟨Z621,Z4928,Z621,Z621⟩,⟨(R u91 Z1422 91),Z5608,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2385,Z7271,Z2385,Z2385⟩,(R (R Z3155 u109 109) u117 117)⟩,⟨⟨Z745,Z5083,Z745,Z745⟩,⟨Z1544,Z5783,Z1544,Z1544⟩,⟨Z2580,(R (R Z7468 u44 44) u108 108),Z2580,Z2580⟩,Z3294⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3589,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z934,Z5201,Z934,Z934⟩,⟨Z1831,Z6931,Z1831,Z1831⟩,⟨(R Z2777 u38 38),(R (R Z7752 u44 44) u108 108),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z497,Z3823,Z497,Z497⟩,⟨Z1168,Z5441,Z1168,Z1168⟩,⟨Z2163,(R (R Z7114 u24 24) u88 88),Z2163,Z2163⟩,(R u121 Z2942 121)⟩,⟨⟨Z674,Z4979,Z674,Z674⟩,⟨Z1476,Z5674,Z1476,Z1476⟩,⟨(R Z2433 u103 103),Z7317,(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3202⟩,⟨⟨Z770,Z5108,Z770,Z770⟩,⟨(R u27 Z1572 27),Z5848,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2623,(R (R Z7524 u44 44) u108 108),Z2623,Z2623⟩,Z3326⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3415,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u72 Z811 72),Z5133,(R u72 Z811 72),(R u72 Z811 72)⟩,⟨Z1635,(R (R Z6752 u24 24) u88 88),Z1635,Z1635⟩,⟨Z2660,(R (R Z7657 u24 24) u88 88),Z2660,Z2660⟩⟩,⟨⟨(R u72 Z334 72),Z3645,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1009,Z5292,Z1009,Z1009⟩,⟨(R u102 (R u101 Z1938 101) 102),(R (R Z6985 u44 44) u108 108),(R u102 (R u101 Z1938 101) 102),(R u102 (R u101 Z1938 101) 102)⟩,⟨Z2831,Z7804,Z2831,Z2831⟩⟩,⟨⟨(R u91 Z555 91),Z3874,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R Z1354 u89 89),Z5505,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨(R u37 Z2281 37),Z7191,(R u37 Z2281 37),(R u37 Z2281 37)⟩,(R u121 Z2980 121)⟩,⟨⟨Z697,Z5020,Z697,Z697⟩,⟨Z1512,Z5718,Z1512,Z1512⟩,⟨Z2477,(R (R Z7378 u44 44) u108 108),Z2477,Z2477⟩,(R Z3260 u123 123)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3460,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u65 Z859 65),Z5155,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R Z1733 u38 38),(R (R Z6856 u44 44) u108 108),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2685,(R (R Z7675 u24 24) u88 88),Z2685,Z2685⟩⟩,⟨⟨(R (R u72 Z405 72) u88 88),Z3718,(R (R u72 Z405 72) u88 88),(R (R u72 Z405 72) u88 88)⟩,⟨(R u21 Z1043 21),Z5371,(R u21 Z1043 21),(R u21 Z1043 21)⟩,⟨Z2019,(R (R Z7020 u44 44) u108 108),Z2019,Z2019⟩,⟨Z2870,Z7839,Z2870,Z2870⟩⟩,⟨⟨Z596,Z4912,Z596,Z596⟩,⟨Z1394,Z5587,Z1394,Z1394⟩,⟨Z2342,Z7238,Z2342,Z2342⟩,(R (R Z3102 u108 108) u123 123)⟩,⟨⟨Z722,Z5065,Z722,Z722⟩,⟨Z1531,Z5759,Z1531,Z1531⟩,⟨Z2553,(R (R Z7432 u24 24) u88 88),Z2553,Z2553⟩,Z3277⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3525,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z920,Z5180,Z920,Z920⟩,⟨(R (R Z1812 u97 97) u103 103),Z6913,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u37 Z2712 37),(R (R Z7715 u44 44) u108 108),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z471,Z3776,Z471,Z471⟩,⟨Z1115,Z5409,Z1115,Z1115⟩,⟨Z2117,(R (R Z7075 u44 44) u108 108),Z2117,Z2117⟩,(R Z2910 u88 88)⟩,⟨⟨(R Z642 u5 5),Z4940,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u91 Z1426 91),Z5616,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2401,Z7279,Z2401,Z2401⟩,Z3174⟩,⟨⟨Z752,Z5090,Z752,Z752⟩,⟨Z1548,Z5787,Z1548,Z1548⟩,⟨Z2585,(R (R Z7473 u44 44) u108 108),Z2585,Z2585⟩,Z3302⟩⟩,⟨⟨⟨(R u72 Z185 72),Z3603,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u27 Z954 27),Z5228,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1848,Z6940,Z1848,Z1848⟩,⟨(R u102 Z2791 102),Z7756,(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨Z504,Z3830,Z504,Z504⟩,⟨(R (R Z1195 u85 85) u88 88),Z5457,(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R Z2167 u108 108),(R (R Z7130 u44 44) u108 108),(R Z2167 u108 108),(R Z2167 u108 108)⟩,(R u57 Z2948 57)⟩,⟨⟨Z678,Z4988,Z678,Z678⟩,⟨(R (R Z1494 u85 85) u89 89),Z5684,(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,⟨Z2438,(R (R Z7335 u24 24) u88 88),Z2438,Z2438⟩,Z3209⟩,⟨⟨Z776,Z5115,Z776,Z776⟩,⟨(R u91 Z1586 91),Z5852,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2632,(R (R Z7549 u44 44) u108 108),Z2632,Z2632⟩,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3433,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z816,Z5138,Z816,Z816⟩,⟨Z1645,(R (R Z6794 u24 24) u88 88),Z1645,Z1645⟩,⟨Z2664,(R (R Z7662 u24 24) u88 88),Z2664,Z2664⟩⟩,⟨⟨(R u72 Z383 72),Z3670,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1019,Z5308,Z1019,Z1019⟩,⟨(R u102 Z1957 102),(R (R Z6994 u44 44) u108 108),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2850,Z7814,Z2850,Z2850⟩⟩,⟨⟨Z565,Z3880,Z565,Z565⟩,⟨(R u27 Z1363 27),Z5509,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u37 Z2291 37),(R (R Z7203 u24 24) u88 88),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3052⟩,⟨⟨Z702,Z5038,Z702,Z702⟩,⟨Z1516,Z5734,Z1516,Z1516⟩,⟨Z2485,Z7387,Z2485,Z2485⟩,Z3265⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3470,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z887,Z5162,Z887,Z887⟩,⟨(R u102 Z1749 102),(R (R Z6865 u44 44) u108 108),(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨Z2692,(R (R Z7680 u24 24) u88 88),Z2692,Z2692⟩⟩,⟨⟨(R Z429 u25 25),Z3724,(R Z429 u25 25),(R Z429 u25 25)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z5379,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R (R Z2035 u8 8) u38 38),Z7026,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,(R Z2881 u24 24)⟩,⟨⟨Z608,Z4917,Z608,Z608⟩,⟨(R u27 Z1398 27),Z5593,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2351 u38 38),Z7251,(R Z2351 u38 38),(R Z2351 u38 38)⟩,(R u57 Z3110 57)⟩,⟨⟨Z728,Z5072,Z728,Z728⟩,⟨Z1536,Z5770,Z1536,Z1536⟩,⟨Z2560,Z7445,Z2560,Z2560⟩,Z3281⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3566,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z925,Z5185,Z925,Z925⟩,⟨Z1818,Z6921,Z1818,Z1818⟩,⟨Z2754,(R (R Z7741 u44 44) u108 108),Z2754,Z2754⟩⟩,⟨⟨Z478,Z3786,Z478,Z478⟩,⟨(R (R Z1145 u85 85) u88 88),Z5415,(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨Z2135,Z7089,Z2135,Z2135⟩,(R u57 Z2924 57)⟩,⟨⟨(R Z665 u69 69),Z4950,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1430 91),Z5636,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2407,(R (R Z7295 u24 24) u88 88),Z2407,Z2407⟩,Z3181⟩,⟨⟨Z757,Z5095,Z757,Z757⟩,⟨Z1552,Z5799,Z1552,Z1552⟩,⟨Z2589,Z7482,Z2589,Z2589⟩,Z3312⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3616,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u91 Z970 91),Z5244,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R Z1866 u108 108),(R (R Z6947 u24 24) u88 88),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u102 Z2796 102),Z7761,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨Z508,Z3840,Z508,Z508⟩,⟨Z1307,Z5463,Z1307,Z1307⟩,⟨(R (R Z2193 u44 44) u59 59),(R (R Z7154 u44 44) u108 108),(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩,(R u57 Z2952 57)⟩,⟨⟨Z682,Z4995,Z682,Z682⟩,⟨(R (R Z1499 u85 85) u89 89),Z5691,(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,⟨Z2445,(R (R Z7339 u24 24) u88 88),Z2445,Z2445⟩,Z3231⟩,⟨⟨Z783,Z5120,Z783,Z783⟩,⟨(R u91 Z1596 91),Z5863,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2646 u123 123),(R (R Z7643 u24 24) u88 88),(R Z2646 u123 123),(R Z2646 u123 123)⟩,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3382,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z796,Z5125,Z796,Z796⟩,⟨Z1622,Z6714,Z1622,Z1622⟩,⟨Z2651,(R (R Z7648 u24 24) u88 88),Z2651,Z2651⟩⟩,⟨⟨(R u102 (R u72 Z289 72) 102),Z3633,(R u102 (R u72 Z289 72) 102),(R u102 (R u72 Z289 72) 102)⟩,⟨(R u91 Z980 91),Z5256,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R Z6976 u24 24) u88 88),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2807,(R (R Z7777 u44 44) u108 108),Z2807,Z2807⟩⟩,⟨⟨(R u27 Z518 27),Z3860,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1344,Z5487,Z1344,Z1344⟩,⟨Z2214,Z7177,Z2214,Z2214⟩,(R u121 Z2973 121)⟩,⟨⟨Z687,Z5002,Z687,Z687⟩,⟨Z1504,Z5704,Z1504,Z1504⟩,⟨(R Z2458 u44 44),(R (R Z7355 u44 44) u108 108),(R Z2458 u44 44),(R Z2458 u44 44)⟩,Z3246⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3443,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z822,Z5147,Z822,Z822⟩,⟨(R Z1656 u88 88),(R (R Z6824 u24 24) u88 88),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2675,(R (R (R (R Z7668 u24 24) u44 44) u88 88) u108 108),Z2675,Z2675⟩⟩,⟨⟨(R u72 Z392 72),Z3694,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1035,Z5355,Z1035,Z1035⟩,⟨(R u37 Z1969 37),Z7010,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R (R Z2858 u103 103) u117 117),(R (R Z7822 u44 44) u108 108),(R (R Z2858 u103 103) u117 117),(R (R Z2858 u103 103) u117 117)⟩⟩,⟨⟨Z586,Z4904,Z586,Z586⟩,⟨(R u91 Z1379 91),Z5527,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2330,(R (R Z7230 u24 24) u88 88),Z2330,Z2330⟩,(R (R Z3077 u44 44) u59 59)⟩,⟨⟨Z710,Z5051,Z710,Z710⟩,⟨Z1524,Z5747,Z1524,Z1524⟩,⟨(R u57 Z2499 57),(R (R Z7404 u44 44) u108 108),(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3270⟩⟩,⟨⟨⟨Z88,Z3508,Z88,Z88⟩,⟨Z906,Z5173,Z906,Z906⟩,⟨Z1773,Z6902,Z1773,Z1773⟩,⟨Z2697,(R (R Z7690 u44 44) u108 108),Z2697,Z2697⟩⟩,⟨⟨(R u65 Z447 65),Z3750,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u21 Z1101 21),Z5400,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u72 Z2055 72),(R (R Z7041 u24 24) u88 88),(R u72 Z2055 72),(R u72 Z2055 72)⟩,Z2890⟩,⟨⟨(R Z617 u108 108),Z4924,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u27 Z1403 27),Z5601,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2374,Z7266,Z2374,Z2374⟩,(R u121 Z3132 121)⟩,⟨⟨Z739,Z5079,Z739,Z739⟩,⟨Z1541,Z5776,Z1541,Z1541⟩,⟨Z2571,Z7462,Z2571,Z2571⟩,Z3288⟩⟩,⟨⟨⟨Z141,Z3574,Z141,Z141⟩,⟨Z931,Z5191,Z931,Z931⟩,⟨Z1825,Z6927,Z1825,Z1825⟩,⟨Z2766,(R (R Z7748 u44 44) u108 108),Z2766,Z2766⟩⟩,⟨⟨Z491,Z3811,Z491,Z491⟩,⟨(R u21 Z1163 21),Z5432,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨Z2152,(R (R (R (R Z7111 u24 24) u44 44) u88 88) u108 108),Z2152,Z2152⟩,(R u121 Z2933 121)⟩,⟨⟨Z671,Z4972,Z671,Z671⟩,⟨(R u21 Z1461 21),Z5668,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R (R Z2429 u103 103) u109 109),Z7306,(R (R Z2429 u103 103) u109 109),(R (R Z2429 u103 103) u109 109)⟩,Z3197⟩,⟨⟨Z764,Z5102,Z764,Z764⟩,⟨(R u27 Z1564 27),Z5843,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2616 u59 59),(R (R Z7507 u24 24) u88 88),(R Z2616 u59 59),(R Z2616 u59 59)⟩,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3390,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z807,Z5130,Z807,Z807⟩,⟨(R Z1630 u24 24),(R (R Z6736 u24 24) u88 88),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2656,(R (R Z7654 u24 24) u88 88),Z2656,Z2656⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3641,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨Z992,Z5276,Z992,Z992⟩,⟨(R u102 (R u101 Z1935 101) 102),(R (R Z6980 u24 24) u88 88),(R u102 (R u101 Z1935 101) 102),(R u102 (R u101 Z1935 101) 102)⟩,⟨Z2827,(R (R Z7799 u44 44) u108 108),Z2827,Z2827⟩⟩,⟨⟨(R u91 Z548 91),Z3864,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1350,Z5493,Z1350,Z1350⟩,⟨(R (R Z2221 u108 108) u123 123),Z7185,(R (R Z2221 u108 108) u123 123),(R (R Z2221 u108 108) u123 123)⟩,(R u121 Z2977 121)⟩,⟨⟨Z691,Z5010,Z691,Z691⟩,⟨Z1508,Z5714,Z1508,Z1508⟩,⟨Z2469,Z7371,Z2469,Z2469⟩,Z3257⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3452,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u21 (R u1 Z836 1) 21),Z5152,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z6841 u44 44) u108 108),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2682,(R (R (R (R Z7672 u24 24) u44 44) u88 88) u108 108),Z2682,Z2682⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z3712,(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨Z1039,Z5361,Z1039,Z1039⟩,⟨(R u37 Z1973 37),(R (R Z7016 u44 44) u108 108),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2862,(R (R Z7827 u44 44) u108 108),Z2862,Z2862⟩⟩,⟨⟨(R Z591 u44 44),Z4909,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u91 Z1388 91),Z5550,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2336,(R (R Z7234 u24 24) u88 88),Z2336,Z2336⟩,(R (R Z3099 u108 108) u123 123)⟩,⟨⟨Z716,Z5060,Z716,Z716⟩,⟨Z1528,Z5751,Z1528,Z1528⟩,⟨Z2541,(R (R (R (R Z7427 u24 24) u44 44) u88 88) u108 108),Z2541,Z2541⟩,Z3274⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3517,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z914,Z5177,Z914,Z914⟩,⟨Z1791,Z6909,Z1791,Z1791⟩,⟨(R u37 Z2706 37),(R (R Z7712 u44 44) u108 108),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨Z460,Z3762,Z460,Z460⟩,⟨(R u21 Z1105 21),Z5404,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u121 Z2093 121),Z7057,(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z2902⟩,⟨⟨Z628,Z4930,Z628,Z628⟩,⟨(R u91 Z1423 91),Z5610,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2388,(R (R Z7272 u44 44) u108 108),Z2388,Z2388⟩,Z3158⟩,⟨⟨Z747,Z5084,Z747,Z747⟩,⟨Z1545,Z5784,Z1545,Z1545⟩,⟨Z2581,(R (R Z7469 u44 44) u108 108),Z2581,Z2581⟩,Z3297⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3591,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z935,Z5214,Z935,Z935⟩,⟨Z1834,(R (R Z6934 u24 24) u88 88),Z1834,Z1834⟩,⟨(R Z2778 u38 38),(R (R Z7753 u44 44) u108 108),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z498,Z3824,Z498,Z498⟩,⟨(R Z1173 u24 24),Z5443,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R Z2164 u108 108),(R (R Z7115 u24 24) u88 88),(R Z2164 u108 108),(R Z2164 u108 108)⟩,(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩,⟨⟨Z675,Z4980,Z675,Z675⟩,⟨Z1477,Z5675,Z1477,Z1477⟩,⟨(R (R Z2434 u103 103) u109 109),(R (R Z7332 u24 24) u88 88),(R (R Z2434 u103 103) u109 109),(R (R Z2434 u103 103) u109 109)⟩,Z3205⟩,⟨⟨Z771,Z5109,Z771,Z771⟩,⟨(R u91 Z1580 91),Z5849,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2626,Z7528,Z2626,Z2626⟩,Z3337⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3417,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u72 Z812 72),Z5134,(R u72 Z812 72),(R u72 Z812 72)⟩,⟨Z1636,Z6769,Z1636,Z1636⟩,⟨Z2661,(R (R Z7658 u24 24) u88 88),Z2661,Z2661⟩⟩,⟨⟨(R (R Z352 u69 69) u103 103),Z3661,(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨(R Z1011 u24 24),Z5293,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R u102 (R u101 Z1939 101) 102),Z6986,(R u102 (R u101 Z1939 101) 102),(R u102 (R u101 Z1939 101) 102)⟩,⟨Z2837,Z7807,Z2837,Z2837⟩⟩,⟨⟨(R u91 Z557 91),Z3875,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1355 u89 89),Z5506,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u37 Z2284 37),(R (R Z7195 u44 44) u108 108),(R u37 Z2284 37),(R u37 Z2284 37)⟩,(R u121 Z2981 121)⟩,⟨⟨Z698,Z5022,Z698,Z698⟩,⟨Z1513,Z5723,Z1513,Z1513⟩,⟨(R Z2482 u108 108),(R (R Z7379 u44 44) u108 108),(R Z2482 u108 108),(R Z2482 u108 108)⟩,(R Z3262 u123 123)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3462,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u65 Z866 65),Z5156,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R Z1734 u38 38),Z6857,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2688,(R (R Z7676 u24 24) u88 88),Z2688,Z2688⟩⟩,⟨⟨(R u1 Z411 1),Z3719,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u21 Z1044 21),Z5375,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R Z2032 u38 38),(R (R Z7021 u44 44) u108 108),(R Z2032 u38 38),(R Z2032 u38 38)⟩,Z2871⟩,⟨⟨Z602,Z4913,Z602,Z602⟩,⟨(R u27 Z1395 27),Z5589,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2345,Z7242,Z2345,Z2345⟩,(R (R Z3103 u108 108) u123 123)⟩,⟨⟨Z723,Z5066,Z723,Z723⟩,⟨Z1532,Z5760,Z1532,Z1532⟩,⟨Z2554,(R (R Z7433 u24 24) u88 88),Z2554,Z2554⟩,Z3278⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3539,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z921,Z5181,Z921,Z921⟩,⟨(R (R Z1813 u97 97) u103 103),Z6916,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u37 Z2714 37),(R (R Z7717 u44 44) u108 108),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z472,Z3780,Z472,Z472⟩,⟨Z1138,Z5412,Z1138,Z1138⟩,⟨Z2122,(R (R Z7083 u24 24) u88 88),Z2122,Z2122⟩,(R Z2911 u88 88)⟩,⟨⟨(R Z643 u5 5),Z4945,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u91 Z1427 91),Z5618,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2403,Z7282,Z2403,Z2403⟩,Z3178⟩,⟨⟨Z753,Z5091,Z753,Z753⟩,⟨Z1549,Z5788,Z1549,Z1549⟩,⟨Z2586,Z7474,Z2586,Z2586⟩,Z3303⟩⟩,⟨⟨⟨(R u72 Z186 72),Z3613,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u27 Z956 27),Z5235,(R u27 Z956 27),(R u27 Z956 27)⟩,⟨Z1850,Z6941,Z1850,Z1850⟩,⟨(R u102 Z2793 102),Z7758,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨Z505,Z3833,Z505,Z505⟩,⟨(R (R Z1196 u85 85) u88 88),Z5460,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨Z2168,Z7131,Z2168,Z2168⟩,(R u57 Z2949 57)⟩,⟨⟨Z679,Z4989,Z679,Z679⟩,⟨(R (R Z1495 u85 85) u89 89),Z5688,(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,⟨Z2439,(R (R (R (R Z7336 u24 24) u44 44) u88 88) u108 108),Z2439,Z2439⟩,Z3210⟩,⟨⟨Z777,Z5116,Z777,Z777⟩,⟨(R u91 Z1590 91),Z5853,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2639,(R (R (R (R Z7636 u24 24) u44 44) u88 88) u108 108),Z2639,Z2639⟩,Z3353⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3434,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u72 Z817 72),Z5139,(R u72 Z817 72),(R u72 Z817 72)⟩,⟨Z1648,Z6796,Z1648,Z1648⟩,⟨Z2665,(R (R Z7663 u24 24) u88 88),Z2665,Z2665⟩⟩,⟨⟨(R u72 Z384 72),Z3689,(R u72 Z384 72),(R u72 Z384 72)⟩,⟨Z1025,Z5309,Z1025,Z1025⟩,⟨(R u37 Z1959 37),Z6995,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R (R Z2853 u103 103) u117 117),(R (R Z7818 u44 44) u108 108),(R (R Z2853 u103 103) u117 117),(R (R Z2853 u103 103) u117 117)⟩⟩,⟨⟨Z567,Z3881,Z567,Z567⟩,⟨(R u27 Z1365 27),Z5514,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u37 Z2294 37),Z7205,(R u37 Z2294 37),(R u37 Z2294 37)⟩,(R (R Z3073 u44 44) u59 59)⟩,⟨⟨Z703,Z5039,Z703,Z703⟩,⟨Z1517,Z5735,Z1517,Z1517⟩,⟨(R Z2486 u108 108),Z7388,(R Z2486 u108 108),(R Z2486 u108 108)⟩,Z3266⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3472,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z894,Z5163,Z894,Z894⟩,⟨Z1752,Z6880,Z1752,Z1752⟩,⟨Z2693,(R (R Z7682 u24 24) u88 88),Z2693,Z2693⟩⟩,⟨⟨(R u65 Z434 65),Z3739,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z5380,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R (R Z2037 u8 8) u38 38),Z7027,(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,(R Z2884 u24 24)⟩,⟨⟨(R Z613 u108 108),Z4918,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u27 Z1399 27),Z5594,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2353 u38 38),Z7253,(R Z2353 u38 38),(R Z2353 u38 38)⟩,(R u57 Z3111 57)⟩,⟨⟨Z729,Z5074,Z729,Z729⟩,⟨Z1537,Z5771,Z1537,Z1537⟩,⟨Z2563,(R (R Z7446 u44 44) u108 108),Z2563,Z2563⟩,Z3282⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3568,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z926,Z5187,Z926,Z926⟩,⟨Z1819,Z6922,Z1819,Z1819⟩,⟨Z2755,Z7742,Z2755,Z2755⟩⟩,⟨⟨Z481,Z3787,Z481,Z481⟩,⟨(R Z1147 u88 88),Z5416,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z2138 u44 44),(R (R Z7107 u24 24) u88 88),(R Z2138 u44 44),(R Z2138 u44 44)⟩,(R u57 Z2926 57)⟩,⟨⟨(R (R Z666 u69 69) u109 109),Z4959,(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,⟨Z1446,Z5650,Z1446,Z1446⟩,⟨Z2414,Z7296,Z2414,Z2414⟩,Z3186⟩,⟨⟨Z758,Z5098,Z758,Z758⟩,⟨Z1553,Z5800,Z1553,Z1553⟩,⟨Z2591,(R (R Z7502 u24 24) u88 88),Z2591,Z2591⟩,Z3313⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3618,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u91 Z971 91),Z5248,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1870 u108 108),(R (R Z6972 u24 24) u88 88),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u102 Z2798 102),Z7762,(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨Z509,Z3841,Z509,Z509⟩,⟨(R Z1329 u25 25),Z5466,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R (R Z2195 u44 44) u59 59),(R (R Z7155 u44 44) u108 108),(R (R Z2195 u44 44) u59 59),(R (R Z2195 u44 44) u59 59)⟩,(R u57 Z2953 57)⟩,⟨⟨Z683,Z4996,Z683,Z683⟩,⟨Z1500,Z5692,Z1500,Z1500⟩,⟨Z2449,(R (R Z7340 u24 24) u88 88),Z2449,Z2449⟩,(R Z3234 u59 59)⟩,⟨⟨Z784,Z5121,Z784,Z784⟩,⟨(R u91 Z1597 91),Z5869,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2647,(R (R Z7644 u24 24) u88 88),Z2647,Z2647⟩,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3384,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z801 u8 8),Z5127,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R Z1627 u24 24),Z6715,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2652,(R (R Z7649 u24 24) u88 88),Z2652,Z2652⟩⟩,⟨⟨Z300,Z3635,Z300,Z300⟩,⟨(R u91 Z982 91),Z5258,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u102 (R u101 Z1932 101) 102),(R (R Z6977 u24 24) u88 88),(R u102 (R u101 Z1932 101) 102),(R u102 (R u101 Z1932 101) 102)⟩,⟨Z2808,(R (R Z7779 u44 44) u108 108),Z2808,Z2808⟩⟩,⟨⟨(R u27 Z522 27),Z3861,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1345,Z5490,Z1345,Z1345⟩,⟨(R (R Z2217 u108 108) u123 123),Z7178,(R (R Z2217 u108 108) u123 123),(R (R Z2217 u108 108) u123 123)⟩,(R u121 Z2974 121)⟩,⟨⟨Z688,Z5003,Z688,Z688⟩,⟨Z1505,Z5705,Z1505,Z1505⟩,⟨(R Z2461 u44 44),Z7356,(R Z2461 u44 44),(R Z2461 u44 44)⟩,Z3247⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3446,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u72 Z823 72),Z5148,(R u72 Z823 72),(R u72 Z823 72)⟩,⟨(R Z1657 u88 88),(R (R Z6826 u24 24) u88 88),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2677,(R (R (R (R Z7669 u24 24) u44 44) u88 88) u108 108),Z2677,Z2677⟩⟩,⟨⟨(R u72 Z394 72),Z3696,(R u72 Z394 72),(R u72 Z394 72)⟩,⟨(R Z1036 u88 88),Z5356,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u37 Z1970 37),Z7011,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2859,(R (R Z7823 u44 44) u108 108),Z2859,Z2859⟩⟩,⟨⟨(R Z587 u44 44),Z4905,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u91 Z1380 91),Z5529,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2332,(R (R (R (R Z7231 u24 24) u44 44) u88 88) u108 108),Z2332,Z2332⟩,Z3089⟩,⟨⟨Z711,Z5052,Z711,Z711⟩,⟨Z1525,Z5748,Z1525,Z1525⟩,⟨(R u121 Z2516 121),(R (R Z7424 u24 24) u88 88),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3271⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3509,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z910,Z5174,Z910,Z910⟩,⟨Z1786,(R (R Z6905 u24 24) u88 88),Z1786,Z1786⟩,⟨Z2698,Z7693,Z2698,Z2698⟩⟩,⟨⟨(R u65 Z450 65),Z3756,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u21 Z1102 21),Z5401,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u72 Z2056 72),Z7042,(R u72 Z2056 72),(R u72 Z2056 72)⟩,Z2891⟩,⟨⟨Z618,Z4925,Z618,Z618⟩,⟨(R u27 Z1404 27),Z5604,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2378 u109 109),Z7267,(R Z2378 u109 109),(R Z2378 u109 109)⟩,(R u121 Z3138 121)⟩,⟨⟨Z742,Z5081,Z742,Z742⟩,⟨Z1542,Z5778,Z1542,Z1542⟩,⟨Z2574,Z7463,Z2574,Z2574⟩,Z3291⟩⟩,⟨⟨⟨Z161,Z3575,Z161,Z161⟩,⟨Z932,Z5192,Z932,Z932⟩,⟨Z1828,Z6928,Z1828,Z1828⟩,⟨(R Z2774 u38 38),(R (R Z7750 u44 44) u108 108),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z492,Z3813,Z492,Z492⟩,⟨(R u21 Z1164 21),Z5436,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2161,(R (R Z7112 u24 24) u88 88),Z2161,Z2161⟩,(R u121 Z2939 121)⟩,⟨⟨Z672,Z4976,Z672,Z672⟩,⟨(R u21 Z1467 21),Z5671,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨(R (R Z2430 u103 103) u109 109),(R (R Z7308 u24 24) u88 88),(R (R Z2430 u103 103) u109 109),(R (R Z2430 u103 103) u109 109)⟩,Z3199⟩,⟨⟨Z765,Z5103,Z765,Z765⟩,⟨(R u27 Z1565 27),Z5845,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2619 u59 59),(R (R Z7509 u24 24) u88 88),(R Z2619 u59 59),(R Z2619 u59 59)⟩,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3403,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u72 Z808 72),Z5131,(R u72 Z808 72),(R u72 Z808 72)⟩,⟨(R Z1631 u24 24),Z6738,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2658,(R (R Z7655 u24 24) u88 88),Z2658,Z2658⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3642,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z1003,Z5278,Z1003,Z1003⟩,⟨(R u102 (R u101 Z1936 101) 102),(R (R Z6981 u24 24) u88 88),(R u102 (R u101 Z1936 101) 102),(R u102 (R u101 Z1936 101) 102)⟩,⟨Z2829,(R (R Z7802 u44 44) u108 108),Z2829,Z2829⟩⟩,⟨⟨(R u91 Z550 91),Z3866,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1351,Z5503,Z1351,Z1351⟩,⟨(R Z2222 u123 123),Z7187,(R Z2222 u123 123),(R Z2222 u123 123)⟩,(R u121 Z2978 121)⟩,⟨⟨Z694,Z5014,Z694,Z694⟩,⟨Z1509,Z5715,Z1509,Z1509⟩,⟨Z2470,Z7376,Z2470,Z2470⟩,(R Z3258 u123 123)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3454,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u21 (R u1 Z842 1) 21),Z5153,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1712,Z6846,Z1712,Z1712⟩,⟨Z2683,(R (R Z7673 u24 24) u88 88),Z2683,Z2683⟩⟩,⟨⟨(R (R u72 Z403 72) u88 88),Z3713,(R (R u72 Z403 72) u88 88),(R (R u72 Z403 72) u88 88)⟩,⟨(R Z1040 u88 88),Z5366,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u37 Z1974 37),(R (R Z7017 u44 44) u108 108),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2865,(R (R Z7829 u44 44) u108 108),Z2865,Z2865⟩⟩,⟨⟨Z592,Z4910,Z592,Z592⟩,⟨(R u91 Z1390 91),Z5568,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2339,(R (R Z7235 u24 24) u88 88),Z2339,Z2339⟩,(R Z3100 u123 123)⟩,⟨⟨Z719,Z5061,Z719,Z719⟩,⟨Z1529,Z5752,Z1529,Z1529⟩,⟨Z2547,(R (R Z7428 u24 24) u88 88),Z2547,Z2547⟩,Z3275⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3519,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z916,Z5178,Z916,Z916⟩,⟨Z1799,(R (R Z6910 u44 44) u108 108),Z1799,Z1799⟩,⟨(R u37 Z2708 37),(R (R Z7713 u44 44) u108 108),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z463,Z3763,Z463,Z463⟩,⟨Z1112,Z5405,Z1112,Z1112⟩,⟨(R u121 Z2106 121),(R (R Z7061 u44 44) u108 108),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R Z2908 u88 88)⟩,⟨⟨(R Z639 u5 5),Z4932,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u91 Z1424 91),Z5613,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2389,(R (R Z7274 u44 44) u108 108),Z2389,Z2389⟩,Z3172⟩,⟨⟨Z749,Z5085,Z749,Z749⟩,⟨Z1546,Z5785,Z1546,Z1546⟩,⟨Z2582,(R (R Z7470 u44 44) u108 108),Z2582,Z2582⟩,Z3299⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3593,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u27 Z941 27),Z5215,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1837,Z6935,Z1837,Z1837⟩,⟨(R Z2779 u38 38),Z7754,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z500,Z3825,Z500,Z500⟩,⟨Z1193,Z5450,Z1193,Z1193⟩,⟨(R Z2165 u108 108),(R (R Z7116 u24 24) u88 88),(R Z2165 u108 108),(R Z2165 u108 108)⟩,Z2946⟩,⟨⟨Z676,Z4981,Z676,Z676⟩,⟨Z1483,Z5680,Z1483,Z1483⟩,⟨Z2435,(R (R Z7333 u24 24) u88 88),Z2435,Z2435⟩,Z3207⟩,⟨⟨Z773,Z5110,Z773,Z773⟩,⟨(R u91 Z1584 91),Z5850,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2627,(R (R Z7546 u44 44) u108 108),Z2627,Z2627⟩,Z3339⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3420,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z813,Z5135,Z813,Z813⟩,⟨Z1642,(R (R Z6772 u44 44) u108 108),Z1642,Z1642⟩,⟨Z2662,(R (R (R (R Z7660 u24 24) u44 44) u88 88) u108 108),Z2662,Z2662⟩⟩,⟨⟨(R u72 Z380 72),Z3663,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1013,Z5294,Z1013,Z1013⟩,⟨(R u102 (R u101 Z1940 101) 102),Z6988,(R u102 (R u101 Z1940 101) 102),(R u102 (R u101 Z1940 101) 102)⟩,⟨Z2839,Z7808,Z2839,Z2839⟩⟩,⟨⟨(R u91 Z558 91),Z3876,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R Z1356 u89 89),Z5507,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨(R u37 Z2285 37),Z7196,(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u121 Z2982 121)⟩,⟨⟨Z700,Z5036,Z700,Z700⟩,⟨Z1514,Z5732,Z1514,Z1514⟩,⟨(R Z2483 u108 108),Z7383,(R Z2483 u108 108),(R Z2483 u108 108)⟩,(R Z3263 u123 123)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3463,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z878 u85 85) u89 89),Z5158,(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,⟨(R Z1735 u38 38),(R (R Z6863 u44 44) u108 108),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2690,(R (R Z7678 u24 24) u88 88),Z2690,Z2690⟩⟩,⟨⟨(R u1 Z415 1),Z3721,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u21 Z1046 21),Z5376,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R (R Z2033 u8 8) u38 38),Z7022,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,Z2873⟩,⟨⟨Z603,Z4914,Z603,Z603⟩,⟨(R u27 Z1396 27),Z5590,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2348,Z7244,Z2348,Z2348⟩,Z3105⟩,⟨⟨Z724,Z5067,Z724,Z724⟩,⟨Z1533,Z5767,Z1533,Z1533⟩,⟨Z2557,Z7438,Z2557,Z2557⟩,Z3279⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3563,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z923,Z5183,Z923,Z923⟩,⟨(R (R Z1814 u97 97) u103 103),Z6917,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z7719,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨Z473,Z3783,Z473,Z473⟩,⟨Z1139,Z5413,Z1139,Z1139⟩,⟨Z2126,Z7085,Z2126,Z2126⟩,(R u57 Z2917 57)⟩,⟨⟨Z647,Z4948,Z647,Z647⟩,⟨(R u91 Z1428 91),Z5633,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2404,Z7286,Z2404,Z2404⟩,Z3179⟩,⟨⟨Z754,Z5092,Z754,Z754⟩,⟨Z1550,Z5797,Z1550,Z1550⟩,⟨Z2587,Z7475,Z2587,Z2587⟩,Z3308⟩⟩,⟨⟨⟨Z191,Z3614,Z191,Z191⟩,⟨(R u91 Z964 91),Z5237,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1854,Z6942,Z1854,Z1854⟩,⟨Z2794,Z7759,Z2794,Z2794⟩⟩,⟨⟨Z506,Z3835,Z506,Z506⟩,⟨(R (R Z1197 u85 85) u88 88),Z5461,(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨(R Z2169 u108 108),(R (R Z7152 u44 44) u108 108),(R Z2169 u108 108),(R Z2169 u108 108)⟩,(R u57 Z2950 57)⟩,⟨⟨Z680,Z4992,Z680,Z680⟩,⟨(R Z1496 u89 89),Z5689,(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨Z2443,(R (R Z7337 u24 24) u88 88),Z2443,Z2443⟩,Z3211⟩,⟨⟨Z778,Z5117,Z778,Z778⟩,⟨(R u91 Z1591 91),Z5854,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2642 u123 123),(R (R Z7639 u24 24) u88 88),(R Z2642 u123 123),(R Z2642 u123 123)⟩,Z3359⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3437,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u72 Z818 72),Z5141,(R u72 Z818 72),(R u72 Z818 72)⟩,⟨Z1651,(R (R Z6819 u24 24) u88 88),Z1651,Z1651⟩,⟨Z2666,(R (R Z7664 u24 24) u88 88),Z2666,Z2666⟩⟩,⟨⟨(R u72 Z386 72),Z3690,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1029,Z5328,Z1029,Z1029⟩,⟨(R u37 Z1960 37),Z6997,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R (R Z2855 u103 103) u117 117),(R (R Z7819 u44 44) u108 108),(R (R Z2855 u103 103) u117 117),(R (R Z2855 u103 103) u117 117)⟩⟩,⟨⟨Z570,Z3891,Z570,Z570⟩,⟨(R u27 Z1371 27),Z5523,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u37 Z2296 37),Z7212,(R u37 Z2296 37),(R u37 Z2296 37)⟩,(R Z3074 u59 59)⟩,⟨⟨Z704,Z5040,Z704,Z704⟩,⟨Z1518,Z5736,Z1518,Z1518⟩,⟨(R Z2487 u108 108),Z7391,(R Z2487 u108 108),(R Z2487 u108 108)⟩,Z3267⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3475,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z896,Z5165,Z896,Z896⟩,⟨(R u102 Z1755 102),(R (R Z6889 u24 24) u88 88),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2694,(R (R Z7683 u24 24) u88 88),Z2694,Z2694⟩⟩,⟨⟨(R u65 Z437 65),Z3743,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z5381,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u102 (R u72 Z2050 72) 102),Z7030,(R u102 (R u72 Z2050 72) 102),(R u102 (R u72 Z2050 72) 102)⟩,Z2886⟩,⟨⟨(R Z614 u108 108),Z4919,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u27 Z1400 27),Z5595,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2354 u38 38),Z7254,(R Z2354 u38 38),(R Z2354 u38 38)⟩,(R u57 Z3112 57)⟩,⟨⟨Z733,Z5075,Z733,Z733⟩,⟨Z1538,Z5772,Z1538,Z1538⟩,⟨Z2565,Z7447,Z2565,Z2565⟩,Z3283⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3569,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z927,Z5188,Z927,Z927⟩,⟨Z1821,Z6924,Z1821,Z1821⟩,⟨Z2758,Z7743,Z2758,Z2758⟩⟩,⟨⟨Z484,Z3789,Z484,Z484⟩,⟨Z1148,Z5417,Z1148,Z1148⟩,⟨(R Z2140 u44 44),(R (R Z7108 u24 24) u88 88),(R Z2140 u44 44),(R Z2140 u44 44)⟩,(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩,⟨⟨(R (R Z668 u69 69) u109 109),Z4962,(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,⟨Z1447,Z5656,Z1447,Z1447⟩,⟨Z2415,(R (R Z7300 u44 44) u108 108),Z2415,Z2415⟩,Z3188⟩,⟨⟨Z759,Z5099,Z759,Z759⟩,⟨(R u27 Z1554 27),Z5839,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2594,(R (R Z7503 u24 24) u88 88),Z2594,Z2594⟩,Z3314⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3619,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u91 Z973 91),Z5251,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 Z1879 37),(R (R Z6973 u24 24) u88 88),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u102 Z2799 102),Z7765,(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨Z510,Z3854,Z510,Z510⟩,⟨(R Z1330 u25 25),Z5469,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨Z2207,Z7160,Z2207,Z2207⟩,(R u57 Z2954 57)⟩,⟨⟨Z684,Z4997,Z684,Z684⟩,⟨Z1501,Z5695,Z1501,Z1501⟩,⟨Z2450,(R (R Z7341 u24 24) u88 88),Z2450,Z2450⟩,Z3239⟩,⟨⟨Z787,Z5122,Z787,Z787⟩,⟨(R u91 Z1598 91),Z5870,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2648,(R (R (R (R Z7645 u24 24) u44 44) u88 88) u108 108),Z2648,Z2648⟩,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3385,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u72 Z805 72),Z5128,(R u72 Z805 72),(R u72 Z805 72)⟩,⟨(R Z1628 u24 24),(R (R Z6719 u24 24) u88 88),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2654,(R (R Z7650 u24 24) u88 88),Z2654,Z2654⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3637,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨Z985,Z5270,Z985,Z985⟩,⟨(R u102 (R u101 Z1933 101) 102),(R (R Z6978 u24 24) u88 88),(R u102 (R u101 Z1933 101) 102),(R u102 (R u101 Z1933 101) 102)⟩,⟨Z2813,(R (R Z7797 u44 44) u108 108),Z2813,Z2813⟩⟩,⟨⟨(R u27 Z531 27),Z3862,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1347,Z5491,Z1347,Z1347⟩,⟨(R (R Z2219 u108 108) u123 123),(R (R Z7181 u44 44) u108 108),(R (R Z2219 u108 108) u123 123),(R (R Z2219 u108 108) u123 123)⟩,(R u121 Z2975 121)⟩,⟨⟨Z689,Z5005,Z689,Z689⟩,⟨Z1506,Z5710,Z1506,Z1506⟩,⟨Z2464,Z7359,Z2464,Z2464⟩,Z3251⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3449,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z826,Z5150,Z826,Z826⟩,⟨(R Z1658 u88 88),Z6829,(R Z1658 u88 88),(R Z1658 u88 88)⟩,⟨Z2680,(R (R (R (R Z7670 u24 24) u44 44) u88 88) u108 108),Z2680,Z2680⟩⟩,⟨⟨(R u72 Z397 72),Z3707,(R u72 Z397 72),(R u72 Z397 72)⟩,⟨(R Z1037 u88 88),Z5358,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u37 Z1971 37),Z7012,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2860,(R (R Z7824 u44 44) u108 108),Z2860,Z2860⟩⟩,⟨⟨(R Z588 u44 44),Z4907,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u91 Z1381 91),Z5535,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2333,(R (R Z7232 u24 24) u88 88),Z2333,Z2333⟩,Z3093⟩,⟨⟨Z713,Z5054,Z713,Z713⟩,⟨Z1526,Z5749,Z1526,Z1526⟩,⟨(R u121 Z2529 121),(R (R Z7425 u24 24) u88 88),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3272⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3512,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z911,Z5175,Z911,Z911⟩,⟨Z1787,Z6906,Z1787,Z1787⟩,⟨Z2699,Z7695,Z2699,Z2699⟩⟩,⟨⟨(R Z455 u89 89),Z3758,(R Z455 u89 89),(R Z455 u89 89)⟩,⟨(R u21 Z1103 21),Z5402,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u72 Z2057 72),Z7050,(R u72 Z2057 72),(R u72 Z2057 72)⟩,Z2893⟩,⟨⟨Z619,Z4927,Z619,Z619⟩,⟨(R u91 Z1421 91),Z5606,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2382,Z7268,Z2382,Z2382⟩,(R u121 Z3144 121)⟩,⟨⟨Z744,Z5082,Z744,Z744⟩,⟨Z1543,Z5782,Z1543,Z1543⟩,⟨Z2577,Z7467,Z2577,Z2577⟩,Z3293⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3579,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z933,Z5196,Z933,Z933⟩,⟨Z1830,Z6929,Z1830,Z1830⟩,⟨(R Z2776 u38 38),(R (R Z7751 u44 44) u108 108),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z495,Z3816,Z495,Z495⟩,⟨Z1167,Z5439,Z1167,Z1167⟩,⟨Z2162,(R (R Z7113 u24 24) u88 88),Z2162,Z2162⟩,(R u121 Z2940 121)⟩,⟨⟨Z673,Z4977,Z673,Z673⟩,⟨(R Z1470 u25 25),Z5673,(R Z1470 u25 25),(R Z1470 u25 25)⟩,⟨(R (R Z2432 u103 103) u109 109),(R (R Z7313 u44 44) u108 108),(R (R Z2432 u103 103) u109 109),(R (R Z2432 u103 103) u109 109)⟩,Z3200⟩,⟨⟨Z768,Z5105,Z768,Z768⟩,⟨(R u27 Z1570 27),Z5847,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2621,(R (R Z7510 u24 24) u88 88),Z2621,Z2621⟩,Z3322⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3408,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z809,Z5132,Z809,Z809⟩,⟨(R Z1632 u24 24),Z6750,(R Z1632 u24 24),(R Z1632 u24 24)⟩,⟨Z2659,(R (R Z7656 u24 24) u88 88),Z2659,Z2659⟩⟩,⟨⟨(R u72 Z331 72),Z3644,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1005,Z5285,Z1005,Z1005⟩,⟨(R u102 (R u101 Z1937 101) 102),Z6982,(R u102 (R u101 Z1937 101) 102),(R u102 (R u101 Z1937 101) 102)⟩,⟨Z2830,Z7803,Z2830,Z2830⟩⟩,⟨⟨(R u91 Z554 91),Z3868,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1353,Z5504,Z1353,Z1353⟩,⟨(R u37 Z2278 37),(R (R Z7190 u24 24) u88 88),(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u121 Z2979 121)⟩,⟨⟨Z695,Z5017,Z695,Z695⟩,⟨Z1511,Z5716,Z1511,Z1511⟩,⟨Z2471,(R (R Z7377 u44 44) u108 108),Z2471,Z2471⟩,(R Z3259 u123 123)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3456,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u21 (R u1 Z849 1) 21),Z5154,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1726,Z6847,Z1726,Z1726⟩,⟨Z2684,(R (R Z7674 u24 24) u88 88),Z2684,Z2684⟩⟩,⟨⟨(R (R u72 Z404 72) u88 88),Z3716,(R (R u72 Z404 72) u88 88),(R (R u72 Z404 72) u88 88)⟩,⟨(R Z1041 u88 88),Z5369,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z2011,(R (R Z7018 u44 44) u108 108),Z2011,Z2011⟩,⟨Z2867,Z7836,Z2867,Z2867⟩⟩,⟨⟨Z593,Z4911,Z593,Z593⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z5569,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨Z2341,(R (R Z7236 u24 24) u88 88),Z2341,Z2341⟩,(R (R Z3101 u108 108) u123 123)⟩,⟨⟨Z721,Z5063,Z721,Z721⟩,⟨Z1530,Z5754,Z1530,Z1530⟩,⟨Z2551,(R (R Z7429 u24 24) u88 88),Z2551,Z2551⟩,Z3276⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3524,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z918,Z5179,Z918,Z918⟩,⟨Z1811,Z6911,Z1811,Z1811⟩,⟨(R u37 (R u21 Z2710 21) 37),(R (R Z7714 u44 44) u108 108),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨Z466,Z3775,Z466,Z466⟩,⟨Z1114,Z5408,Z1114,Z1114⟩,⟨(R (R Z2112 u97 97) u109 109),Z7062,(R (R Z2112 u97 97) u109 109),(R (R Z2112 u97 97) u109 109)⟩,(R Z2909 u88 88)⟩,⟨⟨(R Z640 u5 5),Z4934,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u91 Z1425 91),Z5615,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2392,(R (R Z7277 u44 44) u108 108),Z2392,Z2392⟩,Z3173⟩,⟨⟨Z751,Z5089,Z751,Z751⟩,⟨Z1547,Z5786,Z1547,Z1547⟩,⟨Z2583,(R (R Z7471 u44 44) u108 108),Z2583,Z2583⟩,Z3301⟩⟩,⟨⟨⟨(R u72 Z184 72),Z3595,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R u27 Z945 27),Z5221,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1847,Z6938,Z1847,Z1847⟩,⟨Z2790,Z7755,Z2790,Z2790⟩⟩,⟨⟨Z501,Z3828,Z501,Z501⟩,⟨Z1194,Z5452,Z1194,Z1194⟩,⟨(R Z2166 u108 108),Z7122,(R Z2166 u108 108),(R Z2166 u108 108)⟩,(R u57 Z2947 57)⟩,⟨⟨Z677,Z4984,Z677,Z677⟩,⟨Z1489,Z5682,Z1489,Z1489⟩,⟨Z2437,(R (R Z7334 u24 24) u88 88),Z2437,Z2437⟩,Z3208⟩,⟨⟨Z775,Z5112,Z775,Z775⟩,⟨(R u91 Z1585 91),Z5851,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2630,(R (R Z7548 u44 44) u108 108),Z2630,Z2630⟩,Z3341⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3432,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u72 Z814 72),Z5136,(R u72 Z814 72),(R u72 Z814 72)⟩,⟨Z1644,Z6778,Z1644,Z1644⟩,⟨Z2663,(R (R Z7661 u24 24) u88 88),Z2663,Z2663⟩⟩,⟨⟨(R u72 Z381 72),Z3666,(R u72 Z381 72),(R u72 Z381 72)⟩,⟨Z1018,Z5296,Z1018,Z1018⟩,⟨(R u102 (R u101 Z1941 101) 102),Z6993,(R u102 (R u101 Z1941 101) 102),(R u102 (R u101 Z1941 101) 102)⟩,⟨Z2841,Z7811,Z2841,Z2841⟩⟩,⟨⟨Z560,Z3879,Z560,Z560⟩,⟨(R Z1357 u89 89),Z5508,(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨(R u37 Z2290 37),Z7198,(R u37 Z2290 37),(R u37 Z2290 37)⟩,Z2998⟩,⟨⟨Z701,Z5037,Z701,Z701⟩,⟨Z1515,Z5733,Z1515,Z1515⟩,⟨(R Z2484 u108 108),Z7384,(R Z2484 u108 108),(R Z2484 u108 108)⟩,Z3264⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3465,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z883,Z5159,Z883,Z883⟩,⟨(R Z1737 u38 38),(R (R Z6864 u44 44) u108 108),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2691,(R (R Z7679 u24 24) u88 88),Z2691,Z2691⟩⟩,⟨⟨(R u1 Z417 1),Z3722,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u21 Z1055 21),Z5378,(R u21 Z1055 21),(R u21 Z1055 21)⟩,⟨(R (R Z2034 u8 8) u38 38),Z7023,(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,Z2876⟩,⟨⟨Z605,Z4916,Z605,Z605⟩,⟨(R u27 Z1397 27),Z5591,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2350 u38 38),(R (R Z7250 u44 44) u108 108),(R Z2350 u38 38),(R Z2350 u38 38)⟩,(R u57 Z3106 57)⟩,⟨⟨Z726,Z5070,Z726,Z726⟩,⟨Z1535,Z5768,Z1535,Z1535⟩,⟨Z2558,Z7440,Z2558,Z2558⟩,Z3280⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3564,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z924,Z5184,Z924,Z924⟩,⟨(R (R Z1817 u97 97) u103 103),(R (R Z6920 u24 24) u88 88),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨Z2753,(R (R Z7734 u44 44) u108 108),Z2753,Z2753⟩⟩,⟨⟨Z475,Z3784,Z475,Z475⟩,⟨(R (R Z1144 u85 85) u88 88),Z5414,(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨Z2134,(R (R Z7088 u44 44) u108 108),Z2134,Z2134⟩,(R u57 Z2923 57)⟩,⟨⟨Z650,Z4949,Z650,Z650⟩,⟨(R u91 Z1429 91),Z5635,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2406,Z7289,Z2406,Z2406⟩,Z3180⟩,⟨⟨Z755,Z5093,Z755,Z755⟩,⟨Z1551,Z5798,Z1551,Z1551⟩,⟨Z2588,Z7478,Z2588,Z2588⟩,Z3311⟩⟩,⟨⟨⟨Z247,Z3615,Z247,Z247⟩,⟨(R u91 Z967 91),Z5240,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1860,Z6945,Z1860,Z1860⟩,⟨(R u102 Z2795 102),Z7760,(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨Z507,Z3839,Z507,Z507⟩,⟨(R (R Z1198 u85 85) u88 88),Z5462,(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨Z2170,(R (R Z7153 u44 44) u108 108),Z2170,Z2170⟩,(R u57 Z2951 57)⟩,⟨⟨Z681,Z4993,Z681,Z681⟩,⟨(R (R Z1498 u85 85) u89 89),Z5690,(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,⟨Z2444,(R (R Z7338 u24 24) u88 88),Z2444,Z2444⟩,Z3219⟩,⟨⟨Z781,Z5118,Z781,Z781⟩,⟨(R u91 Z1592 91),Z5857,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2644 u123 123),(R (R Z7641 u24 24) u88 88),(R Z2644 u123 123),(R Z2644 u123 123)⟩,Z3372⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3439,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨(R u72 Z820 72),Z5145,(R u72 Z820 72),(R u72 Z820 72)⟩,⟨(R Z1653 u88 88),(R (R (R (R Z6822 u24 24) u44 44) u88 88) u108 108),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2667,(R (R Z7665 u24 24) u88 88),Z2667,Z2667⟩⟩,⟨⟨(R u72 Z388 72),Z3691,(R u72 Z388 72),(R u72 Z388 72)⟩,⟨Z1030,Z5340,Z1030,Z1030⟩,⟨(R u37 Z1961 37),Z7000,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R (R Z2856 u103 103) u117 117),(R (R Z7820 u44 44) u108 108),(R (R Z2856 u103 103) u117 117),(R (R Z2856 u103 103) u117 117)⟩⟩,⟨⟨Z576,Z4659,Z576,Z576⟩,⟨(R u27 Z1372 27),Z5525,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2299,(R (R Z7228 u24 24) u88 88),Z2299,Z2299⟩,(R (R Z3075 u44 44) u59 59)⟩,⟨⟨Z705,Z5041,Z705,Z705⟩,⟨Z1519,Z5737,Z1519,Z1519⟩,⟨(R u57 Z2490 57),Z7394,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3268⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3491,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z898,Z5171,Z898,Z898⟩,⟨(R Z1762 u97 97),(R (R Z6894 u44 44) u108 108),(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨Z2695,(R (R Z7684 u24 24) u88 88),Z2695,Z2695⟩⟩,⟨⟨(R u65 Z441 65),Z3746,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z5383,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u102 (R u72 Z2052 72) 102),Z7033,(R u102 (R u72 Z2052 72) 102),(R u102 (R u72 Z2052 72) 102)⟩,Z2887⟩,⟨⟨(R Z615 u108 108),Z4921,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u27 Z1401 27),Z5596,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2355 u38 38),Z7256,(R Z2355 u38 38),(R Z2355 u38 38)⟩,(R u57 Z3123 57)⟩,⟨⟨Z735,Z5076,Z735,Z735⟩,⟨Z1539,Z5773,Z1539,Z1539⟩,⟨Z2567,Z7448,Z2567,Z2567⟩,Z3284⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3570,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z929,Z5189,Z929,Z929⟩,⟨Z1822,(R (R Z6925 u44 44) u108 108),Z1822,Z1822⟩,⟨Z2762,Z7744,Z2762,Z2762⟩⟩,⟨⟨Z488,Z3791,Z488,Z488⟩,⟨(R u21 Z1160 21),Z5427,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R Z2141 u44 44),(R (R Z7109 u24 24) u88 88),(R Z2141 u44 44),(R Z2141 u44 44)⟩,(R u121 Z2931 121)⟩,⟨⟨(R (R Z669 u69 69) u109 109),Z4963,(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,⟨Z1450,Z5659,Z1450,Z1450⟩,⟨Z2418,Z7301,Z2418,Z2418⟩,Z3193⟩,⟨⟨Z760,Z5100,Z760,Z760⟩,⟨(R u27 Z1558 27),Z5840,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2600,(R (R (R (R Z7505 u24 24) u44 44) u88 88) u108 108),Z2600,Z2600⟩,Z3315⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),Z3620,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R u91 Z977 91),Z5253,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1880 37),(R (R Z6974 u24 24) u88 88),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R Z2801 u117 117),Z7766,(R Z2801 u117 117),(R Z2801 u117 117)⟩⟩,⟨⟨Z511,Z3858,Z511,Z511⟩,⟨(R Z1331 u25 25),Z5472,(R Z1331 u25 25),(R Z1331 u25 25)⟩,⟨Z2209,Z7173,Z2209,Z2209⟩,(R u57 Z2955 57)⟩,⟨⟨Z685,Z4999,Z685,Z685⟩,⟨Z1502,Z5699,Z1502,Z1502⟩,⟨Z2451,Z7343,Z2451,Z2451⟩,Z3240⟩,⟨⟨Z790,Z5123,Z790,Z790⟩,⟨Z1603,Z5871,Z1603,Z1603⟩,⟨Z2649,(R (R Z7646 u24 24) u88 88),Z2649,Z2649⟩,Z3378⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27500 ok27500)
