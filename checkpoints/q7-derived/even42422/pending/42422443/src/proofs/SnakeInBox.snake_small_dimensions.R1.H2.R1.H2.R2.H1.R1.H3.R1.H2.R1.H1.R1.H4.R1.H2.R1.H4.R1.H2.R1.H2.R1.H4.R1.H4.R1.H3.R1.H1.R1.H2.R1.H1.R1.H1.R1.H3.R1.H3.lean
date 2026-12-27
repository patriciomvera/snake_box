import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s29594 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 70926621089889) (lf 57349) (lf 57349)) (node (lf 123708011454617) (lf 963857191004717086) (lf 123708011454617) (lf 123708011454617)) (node (lf 12953428125) (lf 9150548940839411433544) (lf 12953428125) (lf 12953428125)) (node (lf 130307766132901) (lf 10738073632) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 756688309476966532) (lf 3227941) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 101716168319113) (lf 1135014320561684532) (lf 101716168319113) (lf 101716168319113)) (node (lf 1035945575462789314) (lf 15973376110) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16040960235) (lf 8707908134668730171440) (lf 16040960235) (lf 16040960235))) (node (node (lf 2080579607) (lf 3375461) (lf 2080579607) (lf 2080579607)) (node (lf 61026049777679) (lf 1135024763170685014) (lf 61026049777679) (lf 61026049777679)) (node (lf 119311441649815) (lf 8191048000041778364428) (lf 119311441649815) (lf 119311441649815)) (lf 958547)) (node (node (lf 10537361557) (lf 14228217940) (lf 10537361557) (lf 10537361557)) (node (lf 9002839869819446395028) (lf 136350985551916) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123159933780124) (lf 8191048004439824875540) (lf 123159933780124) (lf 123159933780124)) (lf 9445854497302006923448))) (node (node (node (lf 1335435) (lf 1157564759124410592) (lf 1335435) (lf 1335435)) (node (lf 29140078370853) (lf 1035935127954047016) (lf 29140078370853) (lf 29140078370853)) (node (lf 4362592287) (lf 1035953266137808996) (lf 4362592287) (lf 4362592287)) (node (lf 131407277777063) (lf 96768029491236) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 94567463469188) (lf 3309873) (lf 94567463469188) (lf 94567463469188)) (node (lf 1342104577880981547) (lf 963877535526600768) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 128107668906183) (lf 6051198663690790535176) (lf 128107668906183) (lf 128107668906183)) (node (lf 130307900350637) (lf 127557845188696) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 48929945329673) (lf 3285391) (lf 48929945329673) (lf 48929945329673)) (node (lf 131404458745999) (lf 1117018065000661092) (lf 131404458745999) (lf 131404458745999)) (node (lf 53332287332425) (lf 8560081960708442816524) (lf 53332287332425) (lf 53332287332425)) (lf 2007157)) (node (node (lf 18144022454287) (lf 17046790270) (lf 18144022454287) (lf 18144022454287)) (node (lf 1368215) (lf 14362214486) (lf 1368215) (lf 1368215)) (node (lf 122610245099679) (lf 8560054943508725055508) (lf 122610245099679) (lf 122610245099679)) (lf 14020102025499227619436))) (node (node (node (lf 10000375941) (lf 3211529) (lf 10000375941) (lf 10000375941)) (node (lf 8412526037914533249156) (lf 1116987274916986924) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 17114325167) (lf 135799081926668) (lf 17114325167) (lf 17114325167)) (node (lf 66527500755017) (lf 8707655929791062081578) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 10134659219) (lf 3440961) (lf 10134659219) (lf 10134659219)) (node (lf 59926403964965) (lf 963880280748900424) (lf 59926403964965) (lf 59926403964965)) (node (lf 663565) (lf 8707628889501600137224) (lf 663565) (lf 663565)) (node (lf 1648386740300070958) (lf 9445777909713082318918) (lf 1648386740300070958) (lf 1648386740300070958))) (node (node (lf 119307280490633) (lf 3187075) (lf 119307280490633) (lf 119307280490633)) (node (lf 91882494649641645491191848) (lf 1135043458626453624) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 119311441666201) (lf 5903624714399380570126) (lf 119311441666201) (lf 119311441666201)) (lf 16980549845)) (node (node (lf 122606218076303) (lf 83572212760600) (lf 122606218076303) (lf 122606218076303)) (node (lf 12416622745) (lf 6346436651858344083484) (lf 12416622745) (lf 12416622745)) (node (lf 70925010280481) (lf 999880487445594132) (lf 70925010280481) (lf 70925010280481)) (lf 115457138711704186634747966))) (node (node (node (lf 10134610055) (lf 3178773) (lf 10134610055) (lf 10134610055)) (node (lf 57727649128485) (lf 1144021519413788718) (lf 57727649128485) (lf 57727649128485)) (node (lf 12953460897) (lf 12013928496) (lf 12953460897) (lf 12953460897)) (node (lf 136904835916005) (lf 122057602613296) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 117108257235091) (lf 3490133) (lf 117108257235091) (lf 117108257235091)) (node (lf 11879686309) (lf 116557561593940) (lf 11879686309) (lf 11879686309)) (node (lf 12544308436063486623764) (lf 999873890375827464) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 70926084202577)) (node (node (lf 87421711769747) (lf 10604339230) (lf 87421711769747) (lf 87421711769747)) (node (lf 483379) (lf 94568603549726) (lf 483379) (lf 483379)) (node (lf 9150593986187708924056) (lf 8191147080333092323342) (lf 9150593986187708924056) (lf 9150593986187708924056)) (lf 113643749955258445950943320)) (node (node (lf 35736342732825) (lf 900805696709787676) (lf 35736342732825) (lf 35736342732825)) (node (lf 16845856939) (lf 1035920280788975656) (lf 16845856939) (lf 16845856939)) (node (lf 15504023779) (lf 108861986488346) (lf 15504023779) (lf 15504023779)) (lf 70927023841401)))) (node (node (node (node (lf 286739) (lf 116061638510497148122693696) (lf 286739) (lf 286739)) (node (lf 1008911880453079196) (lf 107212987826206) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 16980025517) (lf 9150611991234194735176) (lf 16980025517) (lf 16980025517)) (node (lf 1062977070778040484) (lf 129753110380576) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 900812294652502150) (lf 3457321) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 128105521225897) (lf 900822189384204346) (lf 128105521225897) (lf 128105521225897)) (node (lf 1035945575395639430) (lf 129754385449040) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040943843) (lf 122059079008326) (lf 16040943843) (lf 16040943843))) (node (node (lf 10671562903) (lf 3359079) (lf 10671562903) (lf 10671562903)) (node (lf 131403519221931) (lf 1026943873429831776) (lf 131403519221931) (lf 131403519221931)) (node (lf 9076798002144061571270) (lf 90169349013516) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 2007267)) (node (node (lf 1286299) (lf 15033524320) (lf 1286299) (lf 1286299)) (node (lf 93696104730989123072213014) (lf 12885819456) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1826911) (lf 6272613642368306118676) (lf 1826911) (lf 1826911)) (lf 8523833403))) (node (node (node (lf 1597603) (lf 1157564758855778496) (lf 1597603) (lf 1597603)) (node (lf 88253503491431971867082756) (lf 1134999474403246120) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8523341883) (lf 1135043453861691504) (lf 8523341883) (lf 8523341883)) (node (lf 9076870068535266394310) (lf 11006509092) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1215997190170861574) (lf 3506485) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 129204361732267) (lf 1026927930309902400) (lf 129204361732267) (lf 129204361732267)) (node (lf 127557845983430) (lf 8559955857719852957704) (lf 127557845983430) (lf 127557845983430)) (node (lf 138554371817644) (lf 129757271130206) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 84628054252200188107210760) (lf 3457393) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 8781505959783715651726) (lf 126456924340326) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 66526963769369) (lf 9395896332) (lf 66526963769369) (lf 66526963769369)) (lf 8121131061)) (node (node (lf 17044242358287) (lf 810731505138958360) (lf 17044242358287) (lf 17044242358287)) (node (lf 1515577) (lf 15435956326) (lf 1515577) (lf 1515577)) (node (lf 1144037465621479582) (lf 8191147083631627206676) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 16980599021))) (node (node (node (lf 1105927) (lf 3326217) (lf 1105927) (lf 1105927)) (node (lf 3154452519) (lf 1144021519279570988) (lf 3154452519) (lf 3154452519)) (node (lf 70922862583841) (lf 16577101844) (lf 70922862583841) (lf 70922862583841)) (node (lf 62129454227529) (lf 122057199960106) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 14161207443) (lf 3211591) (lf 14161207443) (lf 14161207443)) (node (lf 59926672416781) (lf 1035937874786959432) (lf 59926672416781) (lf 59926672416781)) (node (lf 1513271053890756680) (lf 108860778528776) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 139654017663206) (lf 1071984262045827152) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 119309428007049) (lf 3416479) (lf 119309428007049) (lf 119309428007049)) (node (lf 11216124835161333661736) (lf 85772107743256) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 123709622493337) (lf 6493947546356924235790) (lf 123709622493337) (lf 123709622493337)) (lf 16443416757)) (node (node (lf 8191075032088930599054) (lf 1134990678310223896) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 16711688377) (lf 6420241642551826022428) (lf 16711688377) (lf 16711688377)) (node (lf 17248821471) (lf 8560289130689348747284) (lf 17248821471) (lf 17248821471)) (lf 141304358985919))) (node (node (node (lf 13356032135) (lf 3375385) (lf 13356032135) (lf 13356032135)) (node (lf 89464347826477860678582308) (lf 954862086377865268) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 141300197695665) (lf 1466448) (lf 141300197695665) (lf 141300197695665)) (node (lf 136904835915945) (lf 140749300564016) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 99516339658901) (lf 3490135) (lf 99516339658901) (lf 99516339658901)) (node (lf 15906250925) (lf 1135023663659057236) (lf 15906250925) (lf 15906250925)) (node (lf 16443449557) (lf 8707836055084459556872) (lf 16443449557) (lf 16443449557)) (lf 62129722695761)) (node (node (lf 8043618171440365453450) (lf 11543863340) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1466515) (lf 94569274638376) (lf 1466515) (lf 1466515)) (node (lf 1794203) (lf 127552879132686) (lf 1794203) (lf 1794203)) (lf 113643749955258445145505848)) (node (node (lf 10625612834976808796184) (lf 1008913529384468508) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 12953542837) (lf 8486511174787770613804) (lf 12953542837) (lf 12953542837)) (node (lf 15504007331) (lf 129752707727386) (lf 15504007331) (lf 15504007331)) (lf 70927023808625)))) (node (node (node (node (lf 1204357) (lf 141304359002305) (lf 1204357) (lf 1204357)) (node (lf 2885984291) (lf 1144001176099864606) (lf 2885984291) (lf 2885984291)) (node (lf 1135012671697354924) (lf 1008922872280514644) (lf 1135012671697354924) (lf 1135012671697354924)) (node (lf 1892455) (lf 1044923081460154400) (lf 1892455) (lf 1892455))) (node (node (lf 1269899) (lf 3260715) (lf 1269899) (lf 1269899)) (node (lf 8560118009301034123428) (lf 102263910432826) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 44535120453641) (lf 6493884492663606050824) (lf 44535120453641) (lf 44535120453641)) (node (lf 16846250155) (lf 140750776959046) (lf 16846250155) (lf 16846250155))) (node (node (lf 14429642899) (lf 3178857) (lf 14429642899) (lf 14429642899)) (node (lf 131404458762415) (lf 1117015865977405536) (lf 131404458762415) (lf 131404458762415)) (node (lf 9076798001593970114710) (lf 8707601870102859120652) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2023603)) (node (node (lf 10805813389) (lf 15436177510) (lf 10805813389) (lf 10805813389)) (node (lf 1515671) (lf 123158724870216) (lf 1515671) (lf 1515671)) (node (lf 69825364418591) (lf 8781370836397368541204) (lf 69825364418591) (lf 69825364418591)) (lf 16980598971))) (node (node (node (lf 1409359877) (lf 3219847) (lf 1409359877) (lf 1409359877)) (node (lf 125906229436579) (lf 878300894926897196) (lf 125906229436579) (lf 125906229436579)) (node (lf 12953575611) (lf 12013600776) (lf 12953575611) (lf 12953575611)) (node (lf 9076870067985174806694) (lf 129753378816036) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1215997190170861574) (lf 3473719) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 8633913991695816810634) (lf 107215269527616) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 127557845983368) (lf 720650712538939400) (lf 127557845983368) (lf 127557845983368)) (node (lf 69826572574823) (lf 140753058660456) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 119307280507029) (lf 3252619) (lf 119307280507029) (lf 119307280507029)) (node (lf 26941189365801) (lf 1144040758518464614) (lf 26941189365801) (lf 26941189365801)) (node (lf 123709622509781) (lf 129751768203276) (lf 123709622509781) (lf 123709622509781)) (lf 7852564565)) (node (node (lf 105014166282395) (lf 900803497686532120) (lf 105014166282395) (lf 105014166282395)) (node (lf 8120639541) (lf 139654620758136) (lf 8120639541) (lf 8120639541)) (node (lf 53332690018385) (lf 9932767252) (lf 53332690018385) (lf 53332690018385)) (lf 17249050861))) (node (node (node (lf 4764803079) (lf 3260685) (lf 4764803079) (lf 4764803079)) (node (lf 15503532199) (lf 963865987097739310) (lf 15503532199) (lf 15503532199)) (node (lf 11806492703664302850080) (lf 16577151002) (lf 11806492703664302850080) (lf 11806492703664302850080)) (node (lf 57731139051561) (lf 891806190077001770) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 29139004497941) (lf 3342663) (lf 29139004497941) (lf 29139004497941)) (node (lf 97318390292621) (lf 1135017070347386952) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698586323) (lf 127552476479496) (lf 14698586323) (lf 14698586323)) (node (lf 1144045712696983726) (lf 8781713156148537688168) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 7969822186296669536392) (lf 3383707) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 106114751766697) (lf 109961363914776) (lf 106114751766697) (lf 106114751766697)) (node (lf 136904298930377) (lf 7969714093854136991758) (lf 136904298930377) (lf 136904298930377)) (lf 974951)) (node (node (lf 8191210140077751713934) (lf 711654512359882780) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1531963) (lf 1008893185466564638) (lf 1531963) (lf 1531963)) (node (lf 141302345490593) (lf 8560009910810986151962) (lf 141302345490593) (lf 141302345490593)) (lf 140204578824415))) (node (node (node (lf 9740061028098481635332) (lf 3195163) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 89464347826477860678565896) (lf 1026927929504596020) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1630403) (lf 16577658968) (lf 1630403) (lf 1630403)) (node (lf 128108474212521) (lf 999895880608383024) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 117110136316053) (lf 3211615) (lf 117110136316053) (lf 117110136316053)) (node (lf 130303739076749) (lf 1008923973604081750) (lf 130303739076749) (lf 130303739076749)) (node (lf 1761367) (lf 78074720927756) (lf 1761367) (lf 1761367)) (lf 62129722499121)) (node (node (lf 18143888236557) (lf 12080734260) (lf 18143888236557) (lf 18143888236557)) (node (lf 11363716797751741530132) (lf 117659019165736) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 14698569883) (lf 891790796914212878) (lf 14698569883) (lf 14698569883)) (lf 141303956185305)) (node (node (lf 10625756967207516209176) (lf 1116978478823964700) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 12550840493) (lf 1008911877164236864) (lf 12550840493) (lf 12550840493)) (node (lf 59930430971941) (lf 8191327230915257237530) (lf 59930430971941) (lf 59930430971941)) (lf 70927023743041)))) (node (node (node (node (lf 1204359) (lf 141304224751841) (lf 1204359) (lf 1204359)) (node (lf 11476983971) (lf 810740301231980584) (lf 11476983971) (lf 11476983971)) (node (lf 1135012671294636188) (lf 1135030259722092640) (lf 1135012671294636188) (lf 1135012671294636188)) (node (lf 108203214782563847118569510) (lf 6494019616045590200356) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 1206988891270258692) (lf 3178801) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 8560118009301034107016) (lf 900827140743299136) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 57730333810761) (lf 78074452492296) (lf 57730333810761) (lf 57730333810761)) (node (lf 68727060930605) (lf 15838576720) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 7895918115861830975622) (lf 3162479) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 105015105904783) (lf 1144037463741677664) (lf 105015105904783) (lf 105015105904783)) (node (lf 66526426882133) (lf 7969759128750899150860) (lf 66526426882133) (lf 66526426882133)) (lf 1859795)) (node (node (lf 10537312397) (lf 16644137080) (lf 10537312397) (lf 10537312397)) (node (lf 1466519) (lf 138551887888456) (lf 1466519) (lf 1466519)) (node (lf 12913288357932668993566) (lf 8560027921910960783380) (lf 12913288357932668993566) (lf 12913288357932668993566)) (lf 16846250171))) (node (node (node (lf 2483200005) (lf 3514795) (lf 2483200005) (lf 2483200005)) (node (lf 125906229436549) (lf 1008913530458210348) (lf 125906229436549) (lf 125906229436549)) (node (lf 12819325103) (lf 12013633548) (lf 12819325103) (lf 12819325103)) (node (lf 57731273498697) (lf 96768432144426) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 95668115988618) (lf 3440955) (lf 95668115988618) (lf 95668115988618)) (node (lf 26941055131685) (lf 1135014321366990912) (lf 26941055131685) (lf 26941055131685)) (node (lf 1794187) (lf 8560027915313891016712) (lf 1794187) (lf 1794187)) (node (lf 1648386740367253606) (lf 1044943972181082182) (lf 1648386740367253606) (lf 1648386740367253606))) (node (node (lf 88520954912905) (lf 3449251) (lf 88520954912905) (lf 88520954912905)) (node (lf 62125695672361) (lf 138551552344176) (lf 62125695672361) (lf 62125695672361)) (node (lf 123709622509769) (lf 1044912086343876620) (lf 123709622509769) (lf 123709622509769)) (lf 16712114405)) (node (node (lf 105014166282383) (lf 1008889888743620632) (lf 105014166282383) (lf 105014166282383)) (node (lf 8120639529) (lf 8265042148516679974936) (lf 8120639529) (lf 8120639529)) (node (lf 53332689952801) (lf 129752305074196) (lf 53332689952801) (lf 53332689952801)) (lf 2072821))) (node (node (node (lf 9597689991) (lf 3244303) (lf 9597689991) (lf 9597689991)) (node (lf 15503581351) (lf 107214061568046) (lf 15503581351) (lf 15503581351)) (node (lf 141300197744801) (lf 16577232932) (lf 141300197744801) (lf 141300197744801)) (node (lf 66527500509225) (lf 8707836073776157229098) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 83418980732527781374738436) (lf 3260753) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 130303739125925) (lf 1008922874092453972) (lf 130303739125925) (lf 130303739125925)) (node (lf 8043744303020015894674) (lf 891787498379329544) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 62129856946225)) (node (node (lf 32437673631771) (lf 10201686040) (lf 32437673631771) (lf 32437673631771)) (node (lf 105564995961004) (lf 86871887822876) (lf 105564995961004) (lf 105564995961004)) (node (lf 8265118743802991411352) (lf 765690007347609614) (lf 8265118743802991411352) (lf 8265118743802991411352)) (lf 2023655)) (node (node (lf 53328528793629) (lf 878296495806578716) (lf 53328528793629) (lf 53328528793629)) (node (lf 11585104751532957909018) (lf 8486403086197690269736) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 141302345441441) (lf 792718202181648410) (lf 141302345441441) (lf 141302345441441)) (lf 9445881521099733975230))) (node (node (node (lf 9740205152083657170950) (lf 3178785) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 128104447402121) (lf 107214464221236) (lf 128104447402121) (lf 128104447402121)) (node (lf 56630687899719) (lf 15838576691) (lf 56630687899719) (lf 56630687899719)) (node (lf 1049465172316979368) (lf 8707836077074692112432) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 7822230218758660702340) (lf 3318163) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 26941189349391) (lf 117657073221718) (lf 26941189349391) (lf 26941189349391)) (node (lf 122610110882003) (lf 8191020978444014092300) (lf 122610110882003) (lf 122610110882003)) (lf 70926083956785)) (node (node (lf 88521223397517) (lf 12886040640) (lf 88521223397517) (lf 88521223397517)) (node (lf 101716973625493) (lf 98967589650476) (lf 101716973625493) (lf 101716973625493)) (node (lf 15101239453) (lf 5903651739295679725588) (lf 15101239453) (lf 15101239453)) (lf 9445854497302812360920)) (node (node (lf 123708011454623) (lf 810734803673841694) (lf 123708011454623) (lf 123708011454623)) (node (lf 16980074669) (lf 9298276011418640646208) (lf 16980074669) (lf 16980074669)) (node (lf 130307766132963) (lf 765699902952259616) (lf 130307766132963) (lf 130307766132963)) (lf 70926889590849))))) (node (node (node (node (node (lf 286725) (lf 70926621089857) (lf 286725) (lf 286725)) (node (lf 864779649745649816) (lf 1008893187278503966) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 16980123821) (lf 1008916275210747976) (lf 16980123821) (lf 16980123821)) (node (lf 134705812644005) (lf 118757993938976) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 900803497552822404) (lf 3309861) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 128105521160357) (lf 1144013270727770164) (lf 128105521160357) (lf 128105521160357)) (node (lf 963880284776317062) (lf 16577839214) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15906726115) (lf 8781695110963702595632) (lf 15906726115) (lf 15906726115))) (node (node (lf 5838675991) (lf 3391845) (lf 5838675991) (lf 5838675991)) (node (lf 61027123585039) (lf 1135024766928781398) (lf 61027123585039) (lf 61027123585039)) (node (lf 122609976631495) (lf 87970325725196) (lf 122609976631495) (lf 122609976631495)) (lf 111830139851395718072385586)) (node (node (lf 10537361557) (lf 14228676692) (lf 10537361557) (lf 10537361557)) (node (lf 466983) (lf 105564793733166) (lf 466983) (lf 466983)) (node (lf 138553499271324) (lf 8559982885914686996500) (lf 138553499271324) (lf 138553499271324)) (lf 2056315))) (node (node (node (lf 1597579) (lf 1157564759124410560) (lf 1597579) (lf 1597579)) (node (lf 55528357437477) (lf 92368305782824) (lf 55528357437477) (lf 55528357437477)) (node (lf 8523358271) (lf 9150621013826612281444) (lf 8523358271) (lf 8523358271)) (node (lf 128108608413863) (lf 792723699739787300) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 94568470126730) (lf 3375413) (lf 94568470126730) (lf 94568470126730)) (node (lf 1342104577746755618) (lf 1008911878976176192) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 119310502125705) (lf 81372987424776) (lf 119310502125705) (lf 119310502125705)) (node (lf 139104127590573) (lf 129756868477016) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 48930482233353) (lf 3309935) (lf 48930482233353) (lf 48930482233353)) (node (lf 7010555477762724118670) (lf 1135032463510175844) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 66526426865737) (lf 8707655913298387664908) (lf 66526426865737) (lf 66526426865737)) (lf 8389599349)) (node (node (lf 52229017165851) (lf 17047249022) (lf 52229017165851) (lf 52229017165851)) (node (lf 2023591) (lf 15033303136) (lf 2023591) (lf 2023591)) (node (lf 140202699579551) (lf 96766955749396) (lf 140202699579551) (lf 140202699579551)) (lf 1711438235534573684))) (node (node (node (lf 11074117765) (lf 3227913) (lf 11074117765) (lf 11074117765)) (node (lf 8412526040113556504708) (lf 1116999921515298860) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 17114325151) (lf 1112518859728715788) (lf 17114325151) (lf 17114325151)) (node (lf 66527500754985) (lf 108863060230186) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 10403094675) (lf 3522881) (lf 10403094675) (lf 10403094675)) (node (lf 59926403964941) (lf 1008916277022687304) (lf 59926403964941) (lf 59926403964941)) (node (lf 892941) (lf 96766150443016) (lf 892941) (lf 892941)) (node (lf 131407411994799) (lf 1044953867785797712) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 101715631349897) (lf 3219847) (lf 101715631349897) (lf 101715631349897)) (node (lf 11216124826914795126824) (lf 1144050654123114616) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 136903762043033) (lf 81373390077966) (lf 136903762043033) (lf 136903762043033)) (lf 16980549813)) (node (node (lf 122606218043535) (lf 107212585173016) (lf 122606218043535) (lf 122606218043535)) (node (lf 16711622837) (lf 7379454319987958022172) (lf 16711622837) (lf 16711622837)) (node (lf 70925010214945) (lf 1044916484390387732) (lf 70925010214945) (lf 70925010214945)) (lf 115457138711704186634616894))) (node (node (node (lf 11208351879) (lf 3195157) (lf 11208351879) (lf 11208351879)) (node (lf 31338833158153) (lf 864790093830291508) (lf 31338833158153) (lf 31338833158153)) (node (lf 17248559281) (lf 16577331248) (lf 17248559281) (lf 17248559281)) (node (lf 128108608659657) (lf 127555160834096) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 99516339626131) (lf 3539285) (lf 99516339626131) (lf 99516339626131)) (node (lf 97318390243469) (lf 116561319690324) (lf 97318390243469) (lf 97318390243469)) (node (lf 14564368595) (lf 1044909887320621064) (lf 14564368595) (lf 14564368595)) (lf 70926084202545)) (node (node (lf 6862900449933387776138) (lf 13087522846) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1482931) (lf 109961766567966) (lf 1482931) (lf 1482931)) (node (lf 1827035) (lf 9530114062) (lf 1827035) (lf 1827035)) (lf 113643749955258445950943288)) (node (node (lf 53328528777241) (lf 954848892238331932) (lf 53328528777241) (lf 53328528777241)) (node (lf 16845856923) (lf 9150620980841263448104) (lf 16845856923) (lf 16845856923)) (node (lf 15772459235) (lf 10335420442) (lf 15772459235) (lf 15772459235)) (lf 70927023841393)))) (node (node (node (node (lf 1161947396767268868) (lf 116061638510494949099438144) (lf 1161947396767268868) (lf 1161947396767268868)) (node (lf 1008911880453079192) (lf 1116979578335592478) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 16980025501) (lf 1035937872975020104) (lf 16980025501) (lf 16980025501)) (node (lf 1099005867797004452) (lf 130852622024736) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 900812294652502148) (lf 3162411) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 128104984289417) (lf 954865384912748602) (lf 128104984289417) (lf 128104984289417)) (node (lf 1646665) (lf 1112519965682810988) (lf 1646665) (lf 1646665)) (node (lf 16846282987) (lf 127556637229126) (lf 16846282987) (lf 16846282987))) (node (node (lf 10268893319) (lf 3408231) (lf 10268893319) (lf 10268893319)) (node (lf 97318524477583) (lf 123154631360608) (lf 97318524477583) (lf 97318524477583)) (node (lf 9076798002144061571222) (lf 738667310071709708) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 2007219)) (node (node (lf 88521223348365) (lf 15033983072) (lf 88521223348365) (lf 88521223348365)) (node (lf 1515699) (lf 138551351017536) (lf 1515699) (lf 1515699)) (node (lf 69825498701911) (lf 87970862596116) (lf 69825498701911) (lf 69825498701911)) (lf 17114833147))) (node (node (node (lf 7158066364012550996100) (lf 1157563659344150720) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88255274378863047984037892) (lf 1135014319756378152) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4228243487) (lf 1144050653250650224) (lf 4228243487) (lf 4228243487)) (node (lf 9076870068535266394278) (lf 118758262374436) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 148436083138566) (lf 3522869) (lf 148436083138566) (lf 148436083138566)) (node (lf 129205167038635) (lf 1035933476740448320) (lf 129205167038635) (lf 129205167038635)) (node (lf 118760746303624) (lf 8707529810309797806088) (lf 118760746303624) (lf 118760746303624)) (node (lf 1135037413930598572) (lf 130856782774366) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 84628054252200188107194376) (lf 3482023) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 8781505959783715618958) (lf 1117019160754192486) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 66526426767385) (lf 118756651761676) (lf 66526426767385) (lf 66526426767385)) (lf 8389566565)) (node (node (lf 52228882915343) (lf 837753102903230488) (lf 52228882915343) (lf 52228882915343)) (node (lf 4362543157) (lf 16643981424) (lf 4362543157) (lf 4362543157)) (node (lf 1144037465621446814) (lf 8560081965106489327636) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 2072827))) (node (node (node (lf 1006706695) (lf 3178765) (lf 1006706695) (lf 1006706695)) (node (lf 6912548903) (lf 878304193596047406) (lf 6912548903) (lf 6912548903)) (node (lf 70922862534705) (lf 98416223453204) (lf 70922862534705) (lf 70922862534705)) (node (lf 62129454227497) (lf 127554758180906) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 14161240211) (lf 3227975) (lf 14161240211) (lf 14161240211)) (node (lf 59926403915789) (lf 109960491827272) (lf 59926403915789) (lf 59926403915789)) (node (lf 1728595) (lf 9127460872) (lf 1728595) (lf 1728595)) (node (lf 131407344877742) (lf 1153049056546455632) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 6789122479188201341064) (lf 3473789) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 97318524526761) (lf 92369177608216) (lf 97318524526761) (lf 97318524526761)) (node (lf 136903762026697) (lf 84671925010446) (lf 136903762026697) (lf 136903762026697)) (lf 9298276040562678857908)) (node (node (lf 8191210140627843104918) (lf 1135014318682636312) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12416524441) (lf 7379472334386467536924) (lf 12416524441) (lf 12416524441)) (node (lf 15101321377) (lf 8781650059574266019860) (lf 15101321377) (lf 15101321377)) (lf 141304358887647))) (node (node (node (lf 7305658333200028598407) (lf 3408153) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 89464347790445215167578120) (lf 963869285632622644) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 141300197695649) (lf 974928) (lf 141300197695649) (lf 141300197695649)) (node (lf 128108608430249) (lf 891809488611885104) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 117108525703317) (lf 3227993) (lf 117108525703317) (lf 117108525703317)) (node (lf 130304007577741) (lf 1135023667417153620) (lf 130304007577741) (lf 130304007577741)) (node (lf 14564368533) (lf 8781713103371979554824) (lf 14564368533) (lf 14564368533)) (lf 62129722695729)) (node (node (lf 8043618172539877081226) (lf 13087637548) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1482805) (lf 95668786282536) (lf 1482805) (lf 1482805)) (node (lf 14967070931) (lf 129751902421006) (lf 14967070931) (lf 14967070931)) (lf 141303956283625)) (node (node (lf 10625756950164884652056) (lf 1026906486276390940) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 12953542829) (lf 1144008871808729132) (lf 12953542829) (lf 12953542829)) (node (lf 8634112179769926238370) (lf 130852219371546) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 70927023808609)))) (node (node (node (node (lf 1335429) (lf 141304358969569) (lf 1335429) (lf 1335429)) (node (lf 11208532131) (lf 774711504212951080) (lf 11208532131) (lf 11208532131)) (node (lf 1135012671697354908) (lf 1008923971792142422) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 61029942616135) (lf 1071944679627030560) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1400971) (lf 3309867) (lf 1400971) (lf 1400971)) (node (lf 8560081976655523119240) (lf 107214866874426) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 57730333745223) (lf 76974940848136) (lf 57730333745223) (lf 57730333745223)) (node (lf 1941613) (lf 14496235600) (lf 1941613) (lf 1941613))) (node (node (lf 10671546503) (lf 3228009) (lf 10671546503) (lf 10671546503)) (node (lf 131403519221903) (lf 1135030260728823904) (lf 131403519221903) (lf 131403519221903)) (node (lf 1777753) (lf 6494019602851450667020) (lf 1777753) (lf 1777753)) (lf 2056419)) (node (node (lf 10805813389) (lf 15436636262) (lf 10805813389) (lf 10805813389)) (node (lf 2023609) (lf 126457259802696) (lf 2023609) (lf 2023609)) (node (lf 1576329145255452758) (lf 6493992585651732906004) (lf 1576329145255452758) (lf 1576329145255452758)) (lf 17114816747))) (node (node (node (lf 2483101701) (lf 3227907) (lf 2483101701) (lf 2483101701)) (node (lf 99517413531813) (lf 864785695783780396) (lf 99517413531813) (lf 99517413531813)) (node (lf 12953575599) (lf 16577003528) (lf 12953575599) (lf 12953575599)) (node (lf 1908841) (lf 130852890460196) (lf 1908841) (lf 1908841))) (node (node (lf 783713206178758790) (lf 3506487) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 8633913990596238000266) (lf 1116998270033264704) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1794243) (lf 6272631650169745866760) (lf 1794243) (lf 1794243)) (node (lf 62129856897071) (lf 130857722298476) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 88520954929289) (lf 3375481) (lf 88520954929289) (lf 88520954929289)) (node (lf 35737416622121) (lf 136348770959472) (lf 35737416622121) (lf 35737416622121)) (node (lf 119311441764553) (lf 130851279847436) (lf 119311441764553) (lf 119311441764553)) (lf 7852564533)) (node (node (lf 122606352326811) (lf 900827138058944536) (lf 122606352326811) (lf 122606352326811)) (node (lf 4362543145) (lf 139654889193596) (lf 4362543145) (lf 4362543145)) (node (lf 70925010329689) (lf 118757188632596) (lf 70925010329689) (lf 70925010329689)) (lf 2105597))) (node (node (node (lf 1543626759) (lf 3293453) (lf 1543626759) (lf 1543626759)) (node (lf 11745419427) (lf 1035923581135798318) (lf 11745419427) (lf 11745419427)) (node (lf 12953575585) (lf 135800021450778) (lf 12953575585) (lf 12953575585)) (node (lf 66528037642313) (lf 999892582073499690) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 46731190542357) (lf 3178833) (lf 46731190542357) (lf 46731190542357)) (node (lf 130304007577771) (lf 1144024265844047944) (lf 130304007577771) (lf 130304007577771)) (node (lf 14295916691) (lf 129751499767816) (lf 14295916691) (lf 14295916691)) (lf 62129856946281)) (node (node (lf 7969822190145161576584) (lf 3441023) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 864788446912544936) (lf 123155503644696) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 123709622395033) (lf 90169483231246) (lf 123709622395033) (lf 123709622395033)) (lf 974935)) (node (node (lf 1318945) (lf 878288799225069596) (lf 1318945) (lf 1318945)) (node (lf 34638576050203) (lf 774711502401011752) (lf 34638576050203) (lf 34638576050203)) (node (lf 17248821465) (lf 93468823470106) (lf 17248821465) (lf 17248821465)) (lf 140203773386943))) (node (node (node (lf 9740205143286557491204) (lf 3244315) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 92919941079177) (lf 1035926879670681652) (lf 92919941079177) (lf 92919941079177)) (node (lf 1728707) (lf 16577708126) (lf 1728707) (lf 1728707)) (node (lf 136904835670185) (lf 1044931877553176624) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 6641530511650192507012) (lf 3244383) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 15906218125) (lf 1026938372113596502) (lf 15906218125) (lf 15906218125)) (node (lf 52232775721031) (lf 8707502790911056789516) (lf 52232775721031) (lf 52232775721031)) (lf 70926084153425)) (node (node (lf 15944730714125) (lf 13087703092) (lf 15944730714125) (lf 15944730714125)) (node (lf 93091568007182266614972436) (lf 123156577386536) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 16846119067) (lf 8560181040999756775438) (lf 16846119067) (lf 16846119067)) (lf 141303956185273)) (node (node (lf 88521357631641) (lf 1116999920441557020) (lf 88521357631641) (lf 88521357631641)) (node (lf 12550840477) (lf 9150593972437638709312) (lf 12550840477) (lf 12550840477)) (node (lf 64328745918501) (lf 90170691190816) (lf 64328745918501) (lf 64328745918501)) (lf 70927023611969)))) (node (node (node (node (lf 1335431) (lf 141304224751809) (lf 1335431) (lf 1335431)) (node (lf 15235113123) (lf 864783496760524840) (lf 15235113123) (lf 15235113123)) (node (lf 1564735) (lf 1144037459111051360) (lf 1564735) (lf 1564735)) (node (lf 131407277777123) (lf 93469494558756) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 95118293049477) (lf 3211569) (lf 95118293049477) (lf 95118293049477)) (node (lf 1400875) (lf 954868683447631936) (lf 1400875) (lf 1400875)) (node (lf 48933703852041) (lf 639585919246123016) (lf 48933703852041) (lf 48933703852041)) (node (lf 8389501029) (lf 15972810832) (lf 8389501029) (lf 8389501029))) (node (node (lf 1253401) (lf 3211631) (lf 1253401) (lf 1253401)) (node (lf 131404458746027) (lf 125353654616164) (lf 131404458746027) (lf 131404458746027)) (node (lf 48934106603545) (lf 8191120057635816423436) (lf 48934106603545) (lf 48934106603545)) (lf 1859763)) (node (node (lf 1286293) (lf 16644595832) (lf 1286293) (lf 1286293)) (node (lf 1564839) (lf 139651399532616) (lf 1564839) (lf 1564839)) (node (lf 140202833862871) (lf 6494019607249497178132) (lf 140202833862871) (lf 140202833862871)) (lf 16846119099))) (node (node (node (lf 9463472261) (lf 3547567) (lf 9463472261) (lf 9463472261)) (node (lf 6641602578041397330052) (lf 1026927928967725100) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12819325087) (lf 9396215820) (lf 12819325087) (lf 12819325087)) (node (lf 66528037642343) (lf 792726998274670634) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 783713206178758790) (lf 3522875) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 26941055131661) (lf 1144019867797536832) (lf 26941055131661) (lf 26941055131661)) (node (lf 1925259) (lf 8707601867903835865096) (lf 1925259) (lf 1925259)) (node (lf 1648379043718676526) (lf 1062958370958999622) (lf 1648379043718676526) (lf 1648379043718676526))) (node (node (lf 101715631349909) (lf 3473785) (lf 101715631349909) (lf 101715631349909)) (node (lf 62126769446957) (lf 139647305891952) (lf 62126769446957) (lf 62126769446957)) (node (lf 136904298930391) (lf 1152998479011381260) (lf 136904298930391) (lf 136904298930391)) (lf 16712114389)) (node (node (lf 122606352326799) (lf 1026904287253135384) (lf 122606352326799) (lf 122606352326799)) (node (lf 8120639513) (lf 900803495874592792) (lf 8120639513) (lf 8120639513)) (node (lf 70925010329633) (lf 130851816718356) (lf 70925010329633) (lf 70925010329633)) (lf 2072813))) (node (node (node (lf 10134560903) (lf 3260687) (lf 10134560903) (lf 10134560903)) (node (lf 1384489) (lf 1116999921649516590) (lf 1384489) (lf 1384489)) (node (lf 12953526449) (lf 12013879338) (lf 12953526449) (lf 12953526449)) (node (lf 108807751488355205487820872) (lf 108863462883376) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 83418980840616371454885892) (lf 3293521) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 11611234445) (lf 1026937272601968724) (lf 11611234445) (lf 11611234445)) (node (lf 1744981) (lf 7969885227341442498568) (lf 1744981) (lf 1744981)) (lf 70926084202601)) (node (node (lf 1270031589472165906) (lf 13087473688) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 105564995961000) (lf 94568469331996) (lf 105564995961000) (lf 105564995961000)) (node (lf 9150593986187843240088) (lf 96766553096206) (lf 9150593986187843240088) (lf 9150593986187843240088)) (lf 2023639)) (node (node (lf 35736342749209) (lf 878297595318222876) (lf 35736342749209) (lf 35736342749209)) (node (lf 12819325099) (lf 900812291967615016) (lf 12819325099) (lf 12819325099)) (node (lf 1153045214564909216) (lf 8191147086930162090010) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 9445881518900173848766))) (node (node (node (lf 9740205152083657170948) (lf 3277089) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 101716705222821) (lf 1116991672963498036) (lf 101716705222821) (lf 101716705222821)) (node (lf 1468229559387750471) (lf 15839158380) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 9150634525732254580904) (lf 8781623053369664536624) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 7822230220957683957892) (lf 3342687) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 61026184060971) (lf 117660831318102) (lf 61026184060971) (lf 61026184060971)) (node (lf 119311441748167) (lf 8781316788803793485836) (lf 119311441748167) (lf 119311441748167)) (lf 111225898279995991999184976)) (node (node (lf 10805813403) (lf 13087801408) (lf 10805813403) (lf 10805813403)) (node (lf 12148056213) (lf 105564659515436) (lf 12148056213) (lf 12148056213)) (node (lf 16980385949) (lf 6493947549655459119124) (lf 16980385949) (lf 16980385949)) (lf 9445854497302812360888)) (node (node (lf 106113677893785) (lf 864777999202385950) (lf 106113677893785) (lf 106113677893785)) (node (lf 12953493677) (lf 954873079682203720) (lf 12953493677) (lf 12953493677)) (node (lf 128108474425509) (lf 96767761055776) (lf 128108474425509) (lf 128108474425509)) (lf 70926889525345))))) (node (node (node (node (node (lf 155655) (lf 70926620958785) (lf 155655) (lf 155655)) (node (lf 1008894837821505688) (lf 1035914785042776094) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 16980123805) (lf 8486529204579442917448) (lf 16980123805) (lf 16980123805)) (node (lf 134706081079461) (lf 122056528871456) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 900812293645844612) (lf 3375401) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 128104447385737) (lf 1144021519816441908) (lf 128104447385737) (lf 128104447385737)) (node (lf 1035937878814244998) (lf 108863664291910) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16846266603) (lf 13288210502) (lf 16846266603) (lf 16846266603))) (node (node (lf 5838725143) (lf 3457381) (lf 5838725143) (lf 5838725143)) (node (lf 105015240155307) (lf 1144031962425442390) (lf 105015240155307) (lf 105015240155307)) (node (lf 118211661586583) (lf 6272631652368769122316) (lf 118211661586583) (lf 118211661586583)) (lf 2023669)) (node (node (lf 10537361549) (lf 14362435670) (lf 10537361549) (lf 10537361549)) (node (lf 516135) (lf 11677859886) (lf 516135) (lf 516135)) (node (lf 138553096568988) (lf 8781343814799604269076) (lf 138553096568988) (lf 138553096568988)) (lf 8523849851))) (node (node (node (lf 1335443) (lf 9482770506747171569856) (lf 1335443) (lf 1335443)) (node (lf 55528894308389) (lf 107213658914856) (lf 55528894308389) (lf 55528894308389)) (node (lf 4228341807) (lf 1117018059967430756) (lf 4228341807) (lf 4228341807)) (node (lf 131407143526599) (lf 8707655926492527198244) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 774704907278172292) (lf 3391797) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1342104577880973346) (lf 1008913531800387648) (lf 1342104577880973346) (lf 1342104577880973346)) (node (lf 128106595147913) (lf 666607517010395144) (lf 128106595147913) (lf 128106595147913)) (node (lf 138554371817700) (lf 130856380121176) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 84628054252200188107210772) (lf 3342703) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 8781505959783715651750) (lf 1144039659006836836) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 48933972287513) (lf 8781442889593360089100) (lf 48933972287513) (lf 48933972287513)) (lf 8121131109)) (node (node (lf 18144022421519) (lf 756688309610414104) (lf 18144022421519) (lf 18144022421519)) (node (lf 2023575) (lf 136354475212896) (lf 2023575) (lf 2023575)) (node (lf 1144037465621479638) (lf 7305703368091958116372) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 17249050875))) (node (node (node (lf 11074183301) (lf 3260681) (lf 11074183301) (lf 11074183301)) (node (lf 8412526040113757855876) (lf 1135001673426501676) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1581121) (lf 16577052686) (lf 1581121) (lf 1581121)) (node (lf 57731273269289) (lf 11409162282) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 14161191059) (lf 3547567) (lf 14161191059) (lf 14161191059)) (node (lf 26941055082509) (lf 1008916280780783688) (lf 26941055082509) (lf 26941055082509)) (node (lf 7584096337) (lf 792708306576998408) (lf 7584096337) (lf 7584096337)) (node (lf 140203773485231) (lf 1044957166320730192) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 119307817394313) (lf 3375485) (lf 119307817394313) (lf 119307817394313)) (node (lf 11216124835161333678124) (lf 1144050657881211000) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 123709622493385) (lf 8559955861018387841038) (lf 123709622493385) (lf 123709622493385)) (lf 16443547861)) (node (node (lf 122608365592719) (lf 1116976279800709144) (lf 122608365592719) (lf 122608365592719)) (node (lf 12953526441) (lf 8412471988117571960860) (lf 12953526441) (lf 12953526441)) (node (lf 12987084341976450662480) (lf 1071938082557263892) (lf 12987084341976450662480) (lf 12987084341976450662480)) (lf 141304358985967))) (node (node (node (lf 13355835527) (lf 3227925) (lf 13355835527) (lf 13355835527)) (node (lf 57727112224777) (lf 878307492533633076) (lf 57727112224777) (lf 57727112224777)) (node (lf 17248559265) (lf 13289021510) (lf 17248559265) (lf 17248559265)) (node (lf 128108608659625) (lf 129754184122416) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 117108525670547) (lf 3359063) (lf 117108525670547) (lf 117108525670547)) (node (lf 130304007577765) (lf 1117009265149542484) (lf 130304007577765) (lf 130304007577765)) (node (lf 119311307530389) (lf 1062924286098538504) (lf 119311307530389) (lf 119311307530389)) (lf 62129856716849)) (node (node (lf 8043492070650799079562) (lf 11275427880) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1532083) (lf 123155906297886) (lf 1532083) (lf 1532083)) (node (lf 1794259) (lf 118756785979406) (lf 1794259) (lf 1794259)) (lf 113643749955258445950812216)) (node (node (lf 53330676293661) (lf 963856091493089308) (lf 53330676293661) (lf 53330676293661)) (node (lf 138001260044443) (lf 1116985074618597416) (lf 138001260044443) (lf 138001260044443)) (node (lf 15369789603) (lf 122056126218266) (lf 15369789603) (lf 15369789603)) (lf 70927023841377)))) (node (node (node (node (lf 1106053) (lf 141304359002361) (lf 1106053) (lf 1106053)) (node (lf 1008911880453062808) (lf 1116999920575774750) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 16979959965) (lf 9150620998433449492552) (lf 16979959965) (lf 16979959965)) (node (lf 1099008066820260004) (lf 8560181050895361425440) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 1155211) (lf 3195179) (lf 1155211) (lf 1155211)) (node (lf 128105521160329) (lf 963872584167505978) (lf 128105521160329) (lf 128105521160329)) (node (lf 48933703852103) (lf 5460866824533992112136) (lf 48933703852103) (lf 48933703852103)) (node (lf 16040943787) (lf 129755660517446) (lf 16040943787) (lf 16040943787))) (node (node (lf 14429659287) (lf 3424615) (lf 14429659287) (lf 14429659287)) (node (lf 131403519221927) (lf 123158389456992) (lf 131403519221927) (lf 131403519221927)) (node (lf 9076770979996205891734) (lf 7969732107153134878732) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 2056439)) (node (node (lf 10805813397) (lf 15301959780) (lf 10805813397) (lf 10805813397)) (node (lf 1564857) (lf 139650862661696) (lf 1564857) (lf 1564857)) (node (lf 53332690001951) (lf 720657309608706068) (lf 53332690001951) (lf 53332690001951)) (lf 16980599019))) (node (node (node (lf 1089541) (lf 3162371) (lf 1089541) (lf 1089541)) (node (lf 88255274414891845003001860) (lf 1144021519011135528) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8523341871) (lf 1144052852273938544) (lf 8523341871) (lf 8523341871)) (node (lf 9076843046387410583718) (lf 122056797306916) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 148437156880390) (lf 3359031) (lf 148437156880390) (lf 148437156880390)) (node (lf 6862972516324592599178) (lf 1035935129564659776) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 127556839325832) (lf 84671522357256) (lf 127556839325832) (lf 127556839325832)) (node (lf 138554371768492) (lf 129757942218856) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 88520954929301) (lf 3359091) (lf 88520954929301) (lf 88520954929301)) (node (lf 8781505959233624260750) (lf 1117019164512288870) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 103971162662587912732344344) (lf 122055186694156) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 8389566549)) (node (node (lf 88521357615255) (lf 864774700667502616) (lf 88521357615255) (lf 88521357615255)) (node (lf 3825639465) (lf 16912449648) (lf 3825639465) (lf 3825639465)) (node (lf 1144036915530088606) (lf 8707655917696434176020) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 17249050869))) (node (node (node (lf 1543577607) (lf 3195149) (lf 1543577607) (lf 1543577607)) (node (lf 6912598055) (lf 878307492130979886) (lf 6912598055) (lf 6912598055)) (node (lf 70922862469153) (lf 135799618797588) (lf 70922862469153) (lf 70922862469153)) (node (lf 66527500738633) (lf 129753781469226) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 7748434236364146507923) (lf 3260743) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11068532859376786292748) (lf 109964249923656) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 5839167571) (lf 118756383326216) (lf 5839167571) (lf 5839167571)) (node (lf 139654017663150) (lf 1071986461069115472) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 7969714099905612644488) (lf 3539325) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 106114751783085) (lf 94568200896536) (lf 106114751783085) (lf 106114751783085)) (node (lf 119311307448473) (lf 7969687072256372719630) (lf 119311307448473) (lf 119311307448473)) (lf 991351)) (node (node (lf 8191210140627843104910) (lf 1143997877564981272) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 16711622825) (lf 774704905331245084) (lf 16711622825) (lf 16711622825)) (node (lf 141302345490649) (lf 87971265249306) (lf 141302345490649) (lf 141302345490649)) (lf 141304358887615))) (node (node (node (lf 1122313) (lf 3490073) (lf 1122313) (lf 1122313)) (node (lf 89464347826474012186542088) (lf 1008905281906409524) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 141300197630113) (lf 2023504) (lf 141300197630113) (lf 141300197630113)) (node (lf 136904835899593) (lf 8560181059691454447664) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 99516071190661) (lf 3277145) (lf 99516071190661) (lf 99516071190661)) (node (lf 11611185293) (lf 1144030862913814612) (lf 11611185293) (lf 11611185293)) (node (lf 16443416725) (lf 5682236762817187397644) (lf 16443416725) (lf 16443416725)) (lf 70926084186193)) (node (node (lf 1286173) (lf 11678081070) (lf 1286173) (lf 1286173)) (node (lf 31339638464533) (lf 105564391079976) (lf 31339638464533) (lf 31339638464533)) (node (lf 16846151899) (lf 130851414065166) (lf 16846151899) (lf 16846151899)) (lf 136905641238745)) (node (node (lf 10625756967207516225564) (lf 85771236016156) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 12953542813) (lf 900815590502498350) (lf 12953542813) (lf 12953542813)) (node (lf 1876069) (lf 8560181047596826542106) (lf 1876069) (lf 1876069)) (lf 70927023808577)))) (node (node (node (node (lf 1597573) (lf 141304358969537) (lf 1597573) (lf 1597573)) (node (lf 11476967587) (lf 878296496611885096) (lf 11476967587) (lf 11476967587)) (node (lf 1135012671697289372) (lf 1035951067114553440) (lf 1135012671697289372) (lf 1135012671697289372)) (node (lf 61029808365639) (lf 1153009474127659040) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 1155085) (lf 3326251) (lf 1155085) (lf 1155085)) (node (lf 8560118005452542083208) (lf 1116994971498381370) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 48933166964745) (lf 8559919828922833928200) (lf 48933166964745) (lf 48933166964745)) (node (lf 68727060930661) (lf 14898937936) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 14429708439) (lf 3309929) (lf 14429708439) (lf 14429708439)) (node (lf 96218744414351) (lf 1135030264486920288) (lf 96218744414351) (lf 96218744414351)) (node (lf 53332287348821) (lf 93467883945996) (lf 53332287348821) (lf 53332287348821)) (lf 2056403)) (node (node (lf 1319069) (lf 1138800) (lf 1319069) (lf 1319069)) (node (lf 1564851) (lf 13422690376) (lf 1564851) (lf 1564851)) (node (lf 1576312652513853470) (lf 90169885884436) (lf 1576312652513853470) (lf 1576312652513853470)) (lf 17114816731))) (node (node (node (lf 1409392645) (lf 3318163) (lf 1409392645) (lf 1409392645)) (node (lf 125905692598437) (lf 878307491996762156) (lf 125905692598437) (lf 125905692598437)) (node (lf 12953575583) (lf 135798813491208) (lf 12953575583) (lf 12953575583)) (node (lf 62129454243941) (lf 972867685371740196) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 86871016292486) (lf 3522871) (lf 86871016292486) (lf 86871016292486)) (node (lf 8633913991695749628042) (lf 1116999922857476160) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1925315) (lf 90169080578056) (lf 1925315) (lf 1925315)) (node (lf 69826572574767) (lf 140753327095916) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 119307817394327) (lf 3408249) (lf 119307817394327) (lf 119307817394327)) (node (lf 62125695688745) (lf 136352529055856) (lf 62125695688745) (lf 62125695688745)) (node (lf 136903762043093) (lf 140746884644876) (lf 136903762043093) (lf 136903762043093)) (lf 7852433461)) (node (node (lf 88521357582479) (lf 954846693215076376) (lf 88521357582479) (lf 88521357582479)) (node (lf 4362543129) (lf 6346382606463792283672) (lf 4362543129) (lf 4362543129)) (node (lf 53332690018337) (lf 122055723565076) (lf 53332690018337) (lf 53332690018337)) (lf 16980549869))) (node (node (node (lf 4764852231) (lf 3162383) (lf 4764852231) (lf 4764852231)) (node (lf 15503515811) (lf 1035935128356700206) (lf 15503515811) (lf 15503515811)) (node (lf 106115691323553) (lf 16577200160) (lf 106115691323553) (lf 106115691323553)) (node (lf 66528037642281) (lf 1044928579018293290) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 46732801155093) (lf 3211601) (lf 46732801155093) (lf 46732801155093)) (node (lf 11611234469) (lf 1144024269602144328) (lf 11611234469) (lf 11611234469)) (node (lf 14698602707) (lf 130851011411976) (lf 14698602707) (lf 14698602707)) (lf 70926084202605)) (node (node (lf 7969822190145161560200) (lf 3539327) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 864788446912544936) (lf 10201464856) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 136904298930329) (lf 738668409583337486) (lf 136904298930329) (lf 136904298930329)) (lf 2040055)) (node (node (lf 18144022470681) (lf 756690508633669660) (lf 18144022470681) (lf 18144022470681)) (node (lf 67623924883483) (lf 7379481348182792060968) (lf 67623924883483) (lf 67623924883483)) (node (lf 15101272225) (lf 765696604417376282) (lf 15101272225) (lf 15101272225)) (lf 9445881521099734106334))) (node (node (node (lf 9740205152082650513412) (lf 3277083) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 97318121824393) (lf 1035935128759353396) (lf 97318121824393) (lf 97318121824393)) (node (lf 1859779) (lf 15570722920) (lf 1859779) (lf 1859779)) (node (lf 1117020816129425608) (lf 1062946276331094064) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 7822122132367603810436) (lf 3277151) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 8707655931444491223180) (lf 1035945571368353878) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 103367511432038939215151126) (lf 5903624713299868942348) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 70926084153393)) (node (node (lf 18143888187405) (lf 12483387450) (lf 18143888187405) (lf 18143888187405)) (node (lf 12416622757) (lf 11275206696) (lf 12416622757) (lf 12416622757)) (node (lf 16980336853) (lf 1044913185855504398) (lf 16980336853) (lf 16980336853)) (lf 141303956054201)) (node (node (lf 123705863954589) (lf 1135014318951071772) (lf 123705863954589) (lf 123705863954589)) (node (lf 16980074677) (lf 9298167925027583557696) (lf 16980074677) (lf 16980074677)) (node (lf 13134604257418583777378) (lf 738678305187987488) (lf 13134604257418583777378) (lf 13134604257418583777378)) (lf 70926889590897)))) (node (node (node (node (lf 1597575) (lf 141304224555201) (lf 1597575) (lf 1597575)) (node (lf 8338730055520019054755) (lf 878307491728326696) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4362592315) (lf 9298276029010826690656) (lf 4362592315) (lf 4362592315)) (node (lf 128108608643271) (lf 765702101975515172) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 774704907278172292) (lf 3244337) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 32438747504683) (lf 954870336271843392) (lf 32438747504683) (lf 32438747504683)) (node (lf 57729796874249) (lf 5682263782215928414216) (lf 57729796874249) (lf 57729796874249)) (node (lf 68726792429613) (lf 17180917840) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 18143619751945) (lf 3244399) (lf 18143619751945) (lf 18143619751945)) (node (lf 131403384971407) (lf 125357412712548) (lf 131403384971407) (lf 131403384971407)) (node (lf 66526963769431) (lf 8707628891700623392780) (lf 66526963769431) (lf 66526963769431)) (lf 1728691)) (node (node (lf 1286285) (lf 16912572540) (lf 1286285) (lf 1286285)) (node (lf 1564823) (lf 123159664394326) (lf 1564823) (lf 1564823)) (node (lf 123710025162911) (lf 93468420816916) (lf 123710025162911) (lf 123710025162911)) (lf 9372081034554964132026))) (node (node (node (lf 10000343173) (lf 3383707) (lf 10000343173) (lf 10000343173)) (node (lf 8412526040113757855906) (lf 94567329038380) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 17114325179) (lf 16577036300) (lf 17114325179) (lf 17114325179)) (node (lf 62129454243913) (lf 7969786166841337839658) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1204243) (lf 3350935) (lf 1204243) (lf 1204243)) (node (lf 59926672416811) (lf 1144021520621748288) (lf 59926672416811) (lf 59926672416811)) (node (lf 128657491771530) (lf 93467615510536) (lf 128657491771530) (lf 128657491771530)) (node (lf 1648386740367253550) (lf 1071965570347958342) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 119307817394325) (lf 3506553) (lf 119307817394325) (lf 119307817394325)) (node (lf 62126769446953) (lf 139651063988336) (lf 62126769446953) (lf 62126769446953)) (node (lf 123709622509721) (lf 9445705820233207054348) (lf 123709622509721) (lf 123709622509721)) (lf 16712114357)) (node (node (lf 122608365609119) (lf 1035911486507892760) (lf 122608365609119) (lf 122608365609119)) (node (lf 12953526453) (lf 1008889886931681304) (lf 12953526453) (lf 12953526453)) (node (lf 70925010280529) (lf 891794095449096212) (lf 70925010280529) (lf 70925010280529)) (lf 2089087))) (node (node (node (lf 11208302727) (lf 3293455) (lf 11208302727) (lf 11208302727)) (node (lf 57727112241161) (lf 1135014320159031342) (lf 57727112241161) (lf 57727112241161)) (node (lf 12953526433) (lf 16577282090) (lf 12953526433) (lf 12953526433)) (node (lf 108807456308923179341512744) (lf 11811815472) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 86321931657363) (lf 3342673) (lf 86321931657363) (lf 86321931657363)) (node (lf 15906218155) (lf 1035944471856726100) (lf 15906218155) (lf 15906218155)) (node (lf 1531287650886656082) (lf 8560181037701221892104) (lf 1531287650886656082) (lf 1531287650886656082)) (lf 62129856913489)) (node (node (lf 1270046982769180699) (lf 10470121500) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 105564995944616) (lf 109961632350236) (lf 105564995944616) (lf 105564995944616)) (node (lf 9150562459341049888920) (lf 792711605111881742) (lf 9150562459341049888920) (lf 9150562459341049888920)) (lf 2039929)) (node (node (lf 53328528793625) (lf 810733704162213916) (lf 53328528793625) (lf 53328528793625)) (node (lf 16845889723) (lf 9150485872852442087464) (lf 16845889723) (lf 16845889723)) (node (lf 1859683) (lf 8560081968405024210970) (lf 1859683) (lf 1859683)) (lf 9408965512754617893054))) (node (node (node (lf 110512261111941) (lf 3326241) (lf 110512261111941) (lf 110512261111941)) (node (lf 97318121808009) (lf 1116999922052169780) (lf 97318121808009) (lf 97318121808009)) (node (lf 1468220762355195910) (lf 15838666860) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 1117020816129196200) (lf 8560289146082511536176) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 7822230220957885309060) (lf 3490145) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 61026184060943) (lf 1117010364661170262) (lf 61026184060943) (lf 61026184060943)) (node (lf 122610110881991) (lf 5903651734897633214476) (lf 122610110881991) (lf 122610110881991)) (lf 111225898279995991999184944)) (node (node (lf 10805813403) (lf 13422911560) (lf 10805813403) (lf 10805813403)) (node (lf 16443154597) (lf 109962706092076) (lf 16443154597) (lf 16443154597)) (node (lf 16980287645) (lf 84672327663636) (lf 16980287645) (lf 16980287645)) (lf 9445854497302812229816)) (node (node (lf 123705863938201) (lf 900806796221415454) (lf 123705863938201) (lf 123705863938201)) (node (lf 12953493661) (lf 8486466154184659615816) (lf 12953493661) (lf 12953493661)) (node (lf 130307497681061) (lf 8707655924293503942688) (lf 130307497681061) (lf 130307497681061)) (lf 70926889525313))))) (node (node (node (node (node (lf 286727) (lf 70926084087873) (lf 286727) (lf 286727)) (node (lf 8265006124671624773784) (lf 86870747643934) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 12148121757) (lf 1026930673720262728) (lf 12148121757) (lf 12148121757)) (node (lf 1099008067021611234) (lf 127554087092256) (lf 1099008067021611234) (lf 1099008067021611234))) (node (node (lf 7379454317793297612932) (lf 3408169) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 101716705222793) (lf 864793392365174842) (lf 101716705222793) (lf 101716705222793)) (node (lf 8486466154191170060422) (lf 1112516664597741638) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906726059) (lf 118760544075846) (lf 15906726059) (lf 15906726059))) (node (node (lf 10268893331) (lf 3539301) (lf 10268893331) (lf 10268893331)) (node (lf 97318524510351) (lf 1026943869671735392) (lf 97318524510351) (lf 97318524510351)) (node (lf 122609976533143) (lf 6493992581253686394892) (lf 122609976533143) (lf 122609976533143)) (lf 2056437)) (node (node (lf 10537361549) (lf 14362894422) (lf 10537361549) (lf 10537361549)) (node (lf 319511) (lf 109964048269376) (lf 319511) (lf 319511)) (node (lf 138553499222172) (lf 6051252713483388846100) (lf 138553499222172) (lf 138553499222172)) (lf 8389615675))) (node (node (node (lf 1597587) (lf 1157564759124213952) (lf 1597587) (lf 1597587)) (node (lf 55528894341157) (lf 1116999921246863400) (lf 55528894341157) (lf 55528894341157)) (node (lf 4228341791) (lf 1117019159479058534) (lf 4228341791) (lf 4228341791)) (node (lf 131407143297191) (lf 108862657576996) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1171471) (lf 3473717) (lf 1171471) (lf 1171471)) (node (lf 102816082665643) (lf 1026926277485690944) (lf 102816082665643) (lf 102816082665643)) (node (lf 128107668906121) (lf 8191020976244990836744) (lf 128107668906121) (lf 128107668906121)) (node (lf 130307833233580) (lf 127558247841886) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 84628054252196339615170568) (lf 3441009) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 8781442908838841073806) (lf 126453166243942) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 66526426865689) (lf 108861046964236) (lf 66526426865689) (lf 66526426865689)) (lf 8121131093)) (node (node (lf 52229017165839) (lf 774702708119928856) (lf 52229017165839) (lf 52229017165839)) (node (lf 9076653869361316282518) (lf 139653010145376) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1008928926708973726) (lf 792714903646765076) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 16980599021))) (node (node (node (lf 738671712145571973) (lf 3293449) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 1368103) (lf 1135014320024813612) (lf 1368103) (lf 1368103)) (node (lf 70922862583857) (lf 12013699092) (lf 70922862583857) (lf 70922862583857)) (node (lf 66528037642341) (lf 118758665027626) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 10403111059) (lf 3162439) (lf 10403111059) (lf 10403111059)) (node (lf 59926672416805) (lf 1026930675532202056) (lf 59926672416805) (lf 59926672416805)) (node (lf 62128917192777) (lf 8707655911099364409352) (lf 62128917192777) (lf 62128917192777)) (node (lf 140203773452463) (lf 1062977062656868432) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 119309428072601) (lf 3391869) (lf 119309428072601) (lf 119309428072601)) (node (lf 11216124835161333678120) (lf 1144052856904466556) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 136904298930389) (lf 8781316789903305113614) (lf 136904298930389) (lf 136904298930389)) (lf 16443547829)) (node (node (lf 7010483411371519295630) (lf 1116999920173121560) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 12953526425) (lf 8486258964412544385052) (lf 12953526425) (lf 12953526425)) (node (lf 15101321433) (lf 1153002877057892372) (lf 15101321433) (lf 15101321433)) (lf 141304358985951))) (node (node (node (lf 13355901063) (lf 3277077) (lf 13355901063) (lf 13355901063)) (node (lf 57727649128457) (lf 900818890849321012) (lf 57727649128457) (lf 57727649128457)) (node (lf 106115288670369) (lf 16577511494) (lf 106115288670369) (lf 106115288670369)) (node (lf 136904835915977) (lf 130853695766576) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 86321931657349) (lf 3424599) (lf 86321931657349) (lf 86321931657349)) (node (lf 11879686285) (lf 1117009268907638868) (lf 11879686285) (lf 11879686285)) (node (lf 14295916693) (lf 1152996279988125704) (lf 14295916693) (lf 14295916693)) (lf 70926084186217)) (node (node (lf 8043618172539944263818) (lf 13087604776) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1466531) (lf 10604118046) (lf 1466531) (lf 1466531)) (node (lf 2056411) (lf 122055320911886) (lf 2056411) (lf 2056411)) (lf 113643491687329514818043960)) (node (node (lf 53330676293657) (lf 1008892087766876188) (lf 53330676293657) (lf 53330676293657)) (node (lf 9224227823600260169882) (lf 8486403088396713525292) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15772475619) (lf 127553684439066) (lf 15772475619) (lf 15772475619)) (lf 70927023841345)))) (node (node (node (node (lf 1138821) (lf 141304359002337) (lf 1138821) (lf 1138821)) (node (lf 1335331) (lf 1134993976845107230) (lf 1335331) (lf 1335331)) (node (lf 864793395117523100) (lf 1117002666804641864) (lf 864793395117523100) (lf 864793395117523100)) (node (lf 1099008067021611172) (lf 999887084515360800) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 1171595) (lf 3244331) (lf 1171595) (lf 1171595)) (node (lf 6789194545579406164104) (lf 1008908580441292858) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 57729796874311) (lf 6051162634893771505672) (lf 57729796874311) (lf 57729796874311)) (node (lf 15772442795) (lf 130855172161606) (lf 15772442795) (lf 15772442795))) (node (node (lf 10671546515) (lf 3539303) (lf 10671546515) (lf 10671546515)) (node (lf 105015240155279) (lf 1117015862219309152) (lf 105015240155279) (lf 105015240155279)) (node (lf 9076798002144061472918) (lf 8191093036038052151308) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 2023635)) (node (node (lf 10805813397) (lf 15302418532) (lf 10805813397) (lf 10805813397)) (node (lf 1515687) (lf 117661166649416) (lf 1515687) (lf 1515687)) (node (lf 69825498701855) (lf 8191075026037589147668) (lf 69825498701855) (lf 69825498701855)) (lf 16980599003))) (node (node (node (lf 872488965) (lf 3195139) (lf 872488965) (lf 872488965)) (node (lf 125905424130211) (lf 810742500255236140) (lf 125905424130211) (lf 125905424130211)) (node (lf 8523341855) (lf 666607519627640840) (lf 8523341855) (lf 8523341855)) (node (lf 9076870068535266164902) (lf 127554355527716) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 148437157003279) (lf 3408183) (lf 148437157003279) (lf 148437157003279)) (node (lf 8633859947400709554314) (lf 105562445316160) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1044953874296258696) (lf 87970057289736) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1957999) (lf 130857453863016) (lf 1957999) (lf 1957999))) (node (node (lf 84122774184073) (lf 3391859) (lf 84122774184073) (lf 84122774184073)) (node (lf 1450033) (lf 1135033563021803622) (lf 1450033) (lf 1450033)) (node (lf 103972048137830297584074776) (lf 127552744914956) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 8389566517)) (node (node (lf 88521357615247) (lf 878307490654584856) (lf 88521357615247) (lf 88521357615247)) (node (lf 3825639449) (lf 17046683760) (lf 3825639449) (lf 3825639449)) (node (lf 1843297) (lf 108861583835156) (lf 1843297) (lf 1843297)) (lf 17249050861))) (node (node (node (lf 2617319431) (lf 3244301) (lf 2617319431) (lf 2617319431)) (node (lf 11745435815) (lf 954858787842981934) (lf 11745435815) (lf 11745435815)) (node (lf 11806492703664705568816) (lf 12013748250) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 66527500738601) (lf 130853293113386) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1220629) (lf 3293511) (lf 1220629) (lf 1220629)) (node (lf 11879686315) (lf 1117002668079775816) (lf 11879686315) (lf 11879686315)) (node (lf 14430150867) (lf 122054918258696) (lf 14430150867) (lf 14430150867)) (node (lf 139654017630382) (lf 1153052355081388112) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 7969822190145161576596) (lf 3359103) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 106114751783081) (lf 95667712540696) (lf 106114751783081) (lf 106114751783081)) (node (lf 136903762026649) (lf 87970459942926) (lf 136903762026649) (lf 136903762026649)) (lf 1040503)) (node (node (lf 8191210140627843072142) (lf 1144021517937393688) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 16711622809) (lf 7896107269240841109532) (lf 16711622809) (lf 16711622809)) (node (lf 123710025179297) (lf 7969714100451206758426) (lf 123710025179297) (lf 123710025179297)) (lf 141304358756543))) (node (node (node (lf 40134926082057) (lf 3162395) (lf 40134926082057) (lf 40134926082057)) (node (lf 89464347826477860678582280) (lf 1026919680415924276) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 9445602264933327044768) (lf 14496981080) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 136904835899561) (lf 972874282441506864) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 117108257235077) (lf 3162463) (lf 117108257235077) (lf 117108257235077)) (node (lf 15906218149) (lf 1144030866671910996) (lf 15906218149) (lf 15906218149)) (node (lf 1098997070630109332) (lf 6493893502061884063756) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 70926084186161)) (node (node (lf 18143888236565) (lf 13087653934) (lf 18143888236565) (lf 18143888236565)) (node (lf 11363716797751741530148) (lf 109962437656616) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 14967070875) (lf 140747018862606) (lf 14967070875) (lf 14967070875)) (lf 136905641107641)) (node (node (lf 10625756967207516225560) (lf 107212853608476) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 16980123835) (lf 1008908578629353530) (lf 16980123835) (lf 16980123835)) (node (lf 59930162520101) (lf 1044919782925271066) (lf 59930162520101) (lf 59930162520101)) (lf 70927023743073)))) (node (node (node (node (lf 1138823) (lf 141304358772929) (lf 1138823) (lf 1138823)) (node (lf 15235063971) (lf 878297596123529256) (lf 15235063971) (lf 15235063971)) (node (lf 1135009372759752860) (lf 1117015860944175200) (lf 1135009372759752860) (lf 1135009372759752860)) (node (lf 108203214782563847118798886) (lf 8191327234213792120864) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 3020136461) (lf 3457325) (lf 3020136461) (lf 3020136461)) (node (lf 8560118009301034123400) (lf 900825487919087680) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 57729259986953) (lf 5460875831733246869512) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129722662957) (lf 15570108496) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 14429642887) (lf 3195245) (lf 14429642887) (lf 14429642887)) (node (lf 131403384971431) (lf 1144037459983581280) (lf 131403384971431) (lf 131403384971431)) (node (lf 48934106603593) (lf 765688907835981836) (lf 48934106603593) (lf 48934106603593)) (lf 2056371)) (node (node (lf 10537312397) (lf 1597552) (lf 10537312397) (lf 10537312397)) (node (lf 1466535) (lf 136352864600136) (lf 1466535) (lf 1466535)) (node (lf 1576329145255452702) (lf 738671708118220820) (lf 1576329145255452702) (lf 1576329145255452702)) (lf 17114816699))) (node (node (node (lf 2483134469) (lf 3416479) (lf 2483134469) (lf 2483134469)) (node (lf 125906229469349) (lf 1008900883859898412) (lf 125906229469349) (lf 125906229469349)) (node (lf 17114341567) (lf 9395658764) (lf 17114341567) (lf 17114341567)) (node (lf 66527500755045) (lf 1062939679261327396) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 95667109314694) (lf 3359035) (lf 95667109314694) (lf 95667109314694)) (node (lf 1417261) (lf 1135012668542779456) (lf 1417261) (lf 1417261)) (node (lf 1925339) (lf 738665111048454152) (lf 1925339) (lf 1925339)) (node (lf 69826438291503) (lf 972886377069412422) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 119307280507017) (lf 3424633) (lf 119307280507017) (lf 119307280507017)) (node (lf 62126769446959) (lf 138547794247792) (lf 62126769446959) (lf 62126769446959)) (node (lf 119311441764505) (lf 972854491232206860) (lf 119311441764505) (lf 119311441764505)) (lf 16980582645)) (node (node (lf 122606352326807) (lf 963853892469833752) (lf 122606352326807) (lf 122606352326807)) (node (lf 8120705081) (lf 8412471985918548705304) (lf 8120705081) (lf 8120705081)) (node (lf 70925010329681) (lf 127553281785876) (lf 70925010329681) (lf 70925010329681)) (lf 16980549869))) (node (node (node (lf 4765048839) (lf 3211535) (lf 4765048839) (lf 4765048839)) (node (lf 11745419399) (lf 95666840666158) (lf 11745419399) (lf 11745419399)) (node (lf 141300197744817) (lf 12013830180) (lf 141300197744817) (lf 141300197744817)) (node (lf 62129453998121) (lf 1062942977796210730) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 46732801187861) (lf 3244369) (lf 46732801187861) (lf 46732801187861)) (node (lf 95119232770189) (lf 963886877818667092) (lf 95119232770189) (lf 95119232770189)) (node (lf 14430134419) (lf 140746616209416) (lf 14430134419) (lf 14430134419)) (lf 62129856946257)) (node (node (lf 1269787) (lf 3309953) (lf 1269787) (lf 1269787)) (node (lf 97318457409704) (lf 139648178307096) (lf 97318457409704) (lf 97318457409704)) (node (lf 136903761928345) (lf 93468018163726) (lf 136903761928345) (lf 136903761928345)) (lf 2089207)) (node (node (lf 35736342749213) (lf 774704907143184412) (lf 35736342749213) (lf 35736342749213)) (node (lf 11585104751532957909034) (lf 8412616109902717845544) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 17248821409) (lf 96767358402586) (lf 17248821409) (lf 17248821409)) (lf 9445881521099734106302))) (node (node (node (lf 79791760605869319544422404) (lf 3326235) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 128104984289447) (lf 98965375549492) (lf 128104984289447) (lf 128104984289447)) (node (lf 1630279) (lf 16577790056) (lf 1630279) (lf 1630279)) (node (lf 1117020816129425576) (lf 1071953475720052784) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 7822230220957885309074) (lf 3293535) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1433647) (lf 1035945575126450262) (lf 1433647) (lf 1433647)) (node (lf 103367511405016791359471638) (lf 81373255860236) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 62129454063665)) (node (node (lf 88521223397525) (lf 13087752250) (lf 88521223397525) (lf 88521223397525)) (node (lf 12416622741) (lf 95669054717996) (lf 12416622741) (lf 12416622741)) (node (lf 16980386005) (lf 8191327224318187470862) (lf 16980386005) (lf 16980386005)) (lf 136904835801273)) (node (node (lf 106113677910169) (lf 1144000076588236828) (lf 106113677910169) (lf 106113677910169)) (node (lf 12550774941) (lf 1116998268758130752) (lf 12550774941) (lf 12550774941)) (node (lf 107598678076773038304280612) (lf 93469226123296) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 70926889590881)))) (node (node (node (node (lf 1204363) (lf 141303956119745) (lf 1204363) (lf 1204363)) (node (lf 1351717) (lf 1008898684836642856) (lf 1351717) (lf 1351717)) (node (lf 4362592303) (lf 9372063005305799114848) (lf 4362592303) (lf 4362592303)) (node (lf 131407277777095) (lf 8707628904894762926116) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 85771370446980) (lf 3260721) (lf 85771370446980) (lf 85771370446980)) (node (lf 1342097980676988962) (lf 963875882702389312) (lf 1342097980676988962) (lf 1342097980676988962)) (node (lf 57730333745161) (lf 5903624711100845686792) (lf 57730333745161) (lf 57730333745161)) (node (lf 13429788193594314358828) (lf 122060286967896) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 48930482233365) (lf 3260783) (lf 48930482233365) (lf 48930482233365)) (node (lf 131403384938639) (lf 1117018061242564708) (lf 131403384938639) (lf 131403384938639)) (node (lf 66526426882073) (lf 96766418878476) (lf 66526426882073) (lf 66526426882073)) (lf 9224480056518695862450)) (node (node (lf 1302559) (lf 16913031292) (lf 1302559) (lf 1302559)) (node (lf 2023615) (lf 125358687682646) (lf 2023615) (lf 2023615)) (node (lf 140202833862815) (lf 765693305882492948) (lf 140202833862815) (lf 140202833862815)) (lf 2072701))) (node (node (node (lf 11074084997) (lf 3178761) (lf 11074084997) (lf 11074084997)) (node (lf 8412490009117514285188) (lf 107213927350316) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12819226783) (lf 98415686582284) (lf 12819226783) (lf 12819226783)) (node (lf 62129454243881) (lf 8560081977201117233194) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1812111379) (lf 3375425) (lf 1812111379) (lf 1812111379)) (node (lf 24741897609229) (lf 954873081494143048) (lf 24741897609229) (lf 24741897609229)) (node (lf 893009) (lf 765686708812726280) (lf 893009) (lf 893009)) (node (lf 13503584177088541540398) (lf 1153030364848586822) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 101715094446217) (lf 3539321) (lf 101715094446217) (lf 101715094446217)) (node (lf 11215908654132681343016) (lf 1135043454868357240) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 136903762043081) (lf 5682263785514463297550) (lf 136903762043081) (lf 136903762043081)) (lf 16980549861)) (node (node (lf 87421577519247) (lf 1035935126880305176) (lf 87421577519247) (lf 87421577519247)) (node (lf 12416622761) (lf 9371954879332323426328) (lf 12416622761) (lf 12416622761)) (node (lf 53332287299617) (lf 972858889278717972) (lf 53332287299617) (lf 53332287299617)) (lf 70927023726687))) (node (node (node (lf 13355786375) (lf 3326223) (lf 13355786375) (lf 13355786375)) (node (lf 26940786647049) (lf 1144009972192886830) (lf 26940786647049) (lf 26940786647049)) (node (lf 17248559289) (lf 135801095192618) (lf 17248559289) (lf 17248559289)) (node (lf 108807751488355205487591464) (lf 118759067680816) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 99516071190675) (lf 3391829) (lf 99516071190675) (lf 99516071190675)) (node (lf 130303739125901) (lf 1035944475614822484) (lf 130303739125901) (lf 130303739125901)) (node (lf 12544308436063486623764) (lf 972852292208951304) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 62129856913457)) (node (node (lf 1270046982769172498) (lf 13087506460) (lf 1270046982769172498) (lf 1270046982769172498)) (node (lf 434227) (lf 136349911810076) (lf 434227) (lf 434227)) (node (lf 9150593986187843141784) (lf 7969786151448175050766) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 70926621024345)) (node (node (lf 53330676293663) (lf 864776899690758172) (lf 53330676293663) (lf 53330676293663)) (node (lf 12550758555) (lf 1026913081534218280) (lf 12550758555) (lf 12550758555)) (node (lf 6913040483) (lf 8707655920994969059354) (lf 6913040483) (lf 6913040483)) (lf 2105473))) (node (node (node (lf 110512261243017) (lf 3195173) (lf 110512261243017) (lf 110512261243017)) (node (lf 128104984289445) (lf 1135006071473012788) (lf 128104984289445) (lf 128104984289445)) (node (lf 1468229558448218118) (lf 16577822828) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 1117020815994978472) (lf 8781650074967428808752) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 1237015) (lf 3514795) (lf 1237015) (lf 1237015)) (node (lf 61026049810447) (lf 1117010368419266646) (lf 61026049810447) (lf 61026049810447)) (node (lf 122610110881943) (lf 84671790792716) (lf 122610110881943) (lf 122610110881943)) (lf 111225898279994892218925104)) (node (node (lf 86322065875085) (lf 13423370312) (lf 86322065875085) (lf 86322065875085)) (node (lf 16443154581) (lf 11543642156) (lf 16443154581) (lf 16443154581)) (node (lf 138553499271380) (lf 693635711844433940) (lf 138553499271380) (lf 138553499271380)) (lf 9187586568371679461560)) (node (node (lf 123708011454621) (lf 954849991749959710) (lf 123708011454621) (lf 123708011454621)) (node (lf 16980123829) (lf 963880278936961096) (lf 16980123829) (lf 16980123829)) (node (lf 134706081112293) (lf 108862389141536) (lf 134706081112293) (lf 134706081112293)) (lf 70926889394241))))))
set_option maxRecDepth 524288 in
private def p29594 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2c12194c4ff12ca2bd406a801f001e0f0c1e780f90792005c29f808706522a5c0378ca90cae2aba194c00f002e0f3c29f80870a7613fc4b289ab15ea035439a801f078603e41d48391071e0e343aa8091011e008c28983290e2618b448a81d114ae2b0c64b8a02935726ac00f800f07860f3c07c8391071a024404789c903a22812194c53b15ea035439a83a90a260ca452b8a91962e1fc45854a5786be079c092886d06e220e44544329871a0e2c049809107ce003c00b83cf0a7e021c29d83c30ede1d544b284ff00421f5c3ec86c709f21c7c2f082410652201c5488a570492183a57ac3cf079226b44db853b159326e440389c09357007c00783c3079e03e41e4838d0716024c048824b1eea183c4d58a8d871a0e2c0498091151a0f9c3cb8791160a1f9c5804a05802e003c4de8af5140a035429f80871592325e0378c969393007c00783c3079e03e400b89c9137a2bd406a853f010e2b24544c06f1945272600f800f07860f3c07c83c9071a0e2c049809104963dd43078f6f135714ec54489ab13921e441f34a8981aa2a227b7c391071a0e2c25c80930122023c54683e70f2e16942d685cf038d2a261e7838d0716024c0488017001e14fc29d80871ede2b0c54487f307ce1e5c5694f75879e0f2400b800f153e26b429f80d5010e2a5c7b7c06f0c8a32a2307c73506be0f3c3b783c9075210741c488ad107a228c1b8836f01aa087c1108225136e269c4dd853b13921a8c3074c9f8e6e1dea27fc4ff12c924a64958928993b10dc3c58f5d0fb113fe4ca84ff1332327464f4f51900e1fbc55d4c9f92f21fc44d04c9d993a15544d087ef131132767a8895913421fbc3f18989133a151c2a8897d00de101459fc98112b2007c007895d01ea327c06985cf03f2325c4b044ff932a12e459f8c9d09fe26644c4854b0ff62674202858089ff3dbc64e8b3f132a26243fd8f511eea00840078959133a25f41ff840300de25c411d8969044232da0dbc01f002e13fc0db4f75898e25f20dbc1b702313d4600b800f1ea13dbe59f8c9d086e1d5c4ca89990a863d743ec878b13121fec4ce4f5d8972024404780230042005c00785a71e6607dc0e34c9d9eea3272653c7470701327600b800f1ea22cfc2e3808f194e10dc04881cd13321ddc29d8c9d08de3dbc2008356994f173c0fc81ff1332327600f800f0a8e154407a895912fa26044b0895d00de034c64b4b3f967e17547ae4c978122023c64b8ca7035632727bac55513313d7e2538145010d3d767ba8994865326e45838a6d158608941944b3f932a3dd47af89951eba2cfc3bb85550a76171c7b7c4410eae1f6438b8f6e967f11043ab899515661ff459f878b1eef171c3ec4f5f932a0d6c7ba8f5d933215547af855112f225f419e8f5d19853dd64bc880713113dce7b988070ff62ada7b9caa30ffa2c4a7b8cab3100e2c3a7b7c091011e007c00b84410fb607341868119074d327e0698c8d8122023464e8c9f02e232327b6c7ff16153dae41c886c9ed3168c0e84f6786ca1d5c3cb871e9ecb024c0468d291d320b0c7224f63812602342488d271d1a0b0c7214f61872a1c7a1c0c36307013d7e00b800f1ea927264dc89c90ffe26b27aec06f12b13d6e0a080869c4b024c0468e251a273d6472082cb1a253d6615f82c11a451096212829d1eaf1e1c1ebc36107ad3896049808d1c33389468382c31c313d5625380849ea701bc4be4f51894e021a442c90912a222127a7c7f3155d3d364a888e499671e2c3eb4c8f811a324c0498c8f05960afc6604c8f812602346478cb3058632ea194c06f19690c9e193839b06513d2e3438f469e93175409e818f04193d1e0498215055d219e49088669e8b133c2774f438ad205927a0c75b021a133c2854f2f8eaa1ce479a4c298eaa3cba304c75904aa17a431541558c121c24307414d82aa0e440a64295871a0e6c14a4bf797ee30a43f38c2a9e7f205c21b87d888d3010c792418b83160234020809e88af11a422b83a6922b13f42414835906a2452050c08d05e2010c0504f3d8082066404f448588e2121279dc7551e730f343c04f3796862c3c3f98ab285330944317429385260e3c14c4f35879a1dfa799c109020e169c25c802a9e630f3c3c04f2f879e1dfa796c08f016d3cae39c87789e53023c05a80b7010a020c08a843f07963b9a793c4971e0d3c9604680a0911b250444548319062223414f4f2385c60282790c1a11e3f01540554f1d8066099403a4893906a224a78dc6810979220e47c88829e3315ac38f4f178d021a9a78acee9053d3c4e4a1888c9e23012c0564f0f80aa3c3617e80ac9e1702b4774cee911193c262b784bc9e0f014403a4f0585f60a7a781c7370ef93c061458084925f252449748c79282231a77fc389114625444564efd88660cb277dc27d01093be6445894110953bde02a80ac9deb0a1404240e788861e2c0734ef385ca1a9a778c84b1ddf250442a413382660e9a776c94110dd3bae4388ee99286215a440c931110123f647f88fc901f133427a40e78eae167c40787d881bb0374073802a9dcf1d6412883a683f70f1c0fd814e9dcb1d5c3638ee384b218c2607c6350c72303a770c2510c553b7e2a08ed89dbb18d42ef85f69db70eac1af822706dd3b66086850a9daf0a2413b83a69dab0eac2274ed38bbe185a3b0c74d0ec1) (q (ReplayFast.packedGroup 6 0x26964d58a1e925b0ce44008a1e8c9f144c511864f13fe29da327c6330c9e055458d457d84de1d9c0f1c889125624ea0f0c093011a008400788a30afa1eec0f089a5143e275440281e314360ffc2018a19142608ec0688d8719ea0afc6c441e1925a28a44d38a6d137228dc4f380d108062a8c0f08d8a934f0ee43f58805148a100c4eb89a7145e078c0688d8a948b02440478a6314662aec4d689df06be1ca41fc80d103c62a1c1b88d79114a056441b89fb10d6110c0e380ff024928a61ff8409140b28cc4028a36925b24b41ff89eb1546200c58549eb900226ee4028aae925b0adc010800f047624b44d5ca6d13fe18cc3278155160d24b64008a77044227fc319864f02aa27ac4dd81e301a2361a451c4b90b0626ac200892d140a0ff44514a05943e1fdc51448a3940a228c4ff4a0594da1fdc53f49ff87721d341af8729044227263b3836f136b108c49a49ab93562c4c3fc8aa293571fdc4028ab6925b28dc3fb8a449147195459b87f716151f9622181c6839b10d40e341c983920e740e646518eae32721b9c44306e5183e41d88c289ff12e4205857e86e7024404781151ed10ca64cc84ff06e60ca44b286510e6a29b43aa87e50ef60f243078a628fcb1cdc53f87fb14ed194639a84f10046005c00785550aa2021c24189a914ce01bc5448a730f22194453747918eaa1ce4560838f0ef519463288cd08e6b1d5439e83c30ef50dce3aa896509fe008400f8017001e0dac1b9877b0e721cec12087910aaa154407c8087136a1cd44dd8ae9158d1cd611287350ede26c23c8c4ff0eaa0dcc3bd87370e762a323b7c0d51b291cd63288e2e8bbb28140924421929221aa1b9c965075a0dac194875309e21d5427f84b90122023c00f800f0a260e2c1c6839107921dbc1e784210aa2152c07c83730bba2a6c55189ad0e6a03540818791150e1f9455d8a8d0f161f642c485a7101e071c47281d3107a21a409247e58ea613c425c87bd0b1610a42d2825d1b911e46049809107ce1e443cb8ab70fca2aea2eec4f10046007c25c84d9001e0dac07c8391071a0e2c3a98ac9020626ac56c84cd0e6a03542ee871311462a3c3c88f6716261f9c58b48a38e6a0eb41af87530122023c20e825d06e235146c188a3107a239440785890356074450145dd875a0d7c049809107ce1c7c54785dd083a09741b88da11b06228c1ea883d125a1c0a4d5c3ad100e2b8408189aa915b12e44e44373865213c401184210a9615441e783c912ca0eb43aa84ff002e144c1b9848914ae22b456449c9832a1602456c38f071a0e2c1d6835f0ea6024c048810313fe2b644e48a4f14a21fcc0948aed10d21e2c41e83e7115a2a2c20e838894af2a6c4d689ff899a1cd406a8103024e21ac325c83711be137a1b9c4210a9615441e7876f079225941d6836b06be0ca427f8021001e144c4ff82410c962a6c4d68aa70e6a03540818225024e0dcc502c42310d5192e00f800f06d603e45648103140a2b645858b0701aa192c1128d98940b0eb41af81e7100e04a45708b1b10d61cd406a8225106e22941b949ff8042003c2f0860b0c0e08ec3518f73166e3db455749ab8e6a035452b4421879e0f2419484f10eaa259427f8023002e003c04384830842151c4d589ff00de2a2403780170046120c1c78a04958317843164a05940a195c6684a0586d600840078b270c5a17841208b1b044a2812544c64508f233724ffca971586201c56549ab959226b2210c32909e2005c00783cf010e0f244b2836b0eaa13fc00f80f90ab210844ac442392922292210c02309e2005c241838f071a0eb41af87530a26040c4d58abf153601bc4e48a4f025221a441e88ad0712108c20e842115da2a2c4ff859f14d71e5c3ec4a4f87220e34048808f03a6076c0e389fe9393092c1248add149e18bc3638ae10fe22bb24d5c0d5151225f212ec3ad06be099412e8eff06e50ca63aa896509fe007c00b800f13921dec1e783c30652151c29d855101f22b5c53589b71582021c574432989fe1d544e4877b07920ca429f89aa865313fc3aa89c90ef60ca41e783c912ca005c007808715b614d44d54adb8eaa1dec1e183cf003e003c07c8adb14da2b644dc8ae915852b6e3aa877b079e15641e183c907220e34048808f151a2b6c53189a90fe604045418f6913f12b6e007801f0eaa1dec1e183cf01f20f2456d8a9b135a2a5c574c0d515112b6e007801f0eaa1dec1e183cf01f20e441c68091011e201c3f98af502022b6c4ff8f6915d924264a8890895b7040406a8adb15122b4a56dc78b0fb2168c5034a8d897215fa528cae90ffe2a6a4e4c4b90e6e1cec39e89c914a229aa4e4c73b0e6e12e44e48a518a7615fa4dac9b515b62afc112806f140b194465c49c98e6e259458089c915e21fec57c49c98e722bcc112873b15ae008439e800f0482007c00b85550aa203e44db8087158203540378ca086530f2419485350a8e26ae54f8af1100e2be2194c9ab07920ca456b8a9b0a762b644038ae093570f0c1e48a6314d614ec536860f900e29da194c01f001e0f0c1e780f90792259400b85130e6a0ca457a80d50c1e14fc0438f53185d183e1af83a907220e34048808f153e0dc4452883710d604940e981db038e2802194c3c9071e0e344b284ff0126023c4d58329153e2a34307824914a20cb43638af90fe2) (ReplayFast.packedGroup 6 0x26d40e6483d8b8e15142a985d50af628122e7c75510d90ca609480ff10060ca43ab878b107a21b42e785450aa6171c3ec844314161d5c43689c515ca007c00785d50af627c407a89ec8b9f1d5c41e886d0b9e09442ea85cf159e192c54a878b0eae008c00f8017001e26e4505886b122a120c3ec84f50a6214f427d83950c4a2b944e2871f03b61d0c53d80f901aa2802435c09115822c7c324857b13e2075c0ac8dd08b9f21a42e7859b0b3e21aa436c3cd193d21ae00b84850122023c5678b2b15fa282c31e84791c1a37b40d08d72907b20f4332886a907b20f4335886b8b8e21a63c58757097621a241ec4bb0972008c010801f09fe19a43dc8577107917762ee81cc907b1e2c3ab84b90122023c011801f0b8e1f6441c844309b2282c29e89c503b617546a78dcd0356381241cc78b0eae1f6427a83950c361c7a27fc78b0eae17ac33a87370a8e14ec26c871f072a3dda194c7f1100604a407f84bb002e144c5a18755079a1cdc3bd86730cd215542a3853b044e18cc56984850d922cc44e68aed160a2c943a885df0e62133423c810309ee3a3c47286d5107a24042fa412982520ca400b80ff025220e41e687550e6e1dec3398669090a008c25d8021044e17ac049808f10d61b2c220824f064609fc145834b0d4e265443684ff146e201c519486d952e201c56144ff991e3d8c7b2412981fe0f14094873f044e22ac599886d09fd22ae07f83c502521cfc113886d09fe22aa436c73f0976024c0478757086e32cc43686cb0cca17843dd860690db093c1a78322844f1d54337877a8253265407f81290c66100c1ff83ef0a26089c49b899910022a3c5368b0706c21ca443649379482200451b422781fe04a425d84030d4e0ffc339800f0042090c4b8898d12d225f411386971312131c71b4129878a2654094892d8eaa327a094c129133122ae5a187ef161d229627e85a69147138c38f486d844e1d341d889c890d71e2c3eb8f610f1612e427a88a30fad21a63ec84f510771104365483990722c2c4dd8b3290733dc441c8801154520e640188051615103641c8f3686530ca45488aa286533d447a78b3a825320044c440ff865203fc4f5883a81ff03fc194883b1002269409485131446100c1ff8a3d13fe1032328c74d0e4e203c3b389e711c903fe194883b100a1fac40089a5025203fc5578a231676287c2a08650907704a44c44839925a24da327ca8301ae2bb2094c0ff0652154c094857b0c9e0ff44eb464f8a2625c44b2897d13ae196420089ff12d1192e21e89aa86e320ec45541cd86be0dc2094c12901fe14f42a98549039a0ca227ac7570f161f520e6c513130a07344b2425d83ae25e20e6c97d13020ee426687270e9a19640e641e18122023450081e119f205c46c041e18122023c0d381a31a7d07363b3864b126904ae4a488de825325742ea85c7012204a409581751b9904ae048808f0392023467e8d0119da069c4b04129811a05bc0b98d0281ff270407f89a0824f193c09340ff865203fc3f0899c81ff25640f08a1b080a2704194874d0a260eec07f83ff0252074c0fc89710e5225944ae89a112c20344217810104ba049432787668253286c09483ff03c21014048808f12ba171c0e4897101a220e44b041299436101400f800f01e60ffc50d40ff9436007c007840501fe0ffc07940ff83c2286c2898329077613d409584050122023c1ff8129024e03fc0808869039a2742434c091011e005c0078c8d0b8e021c0e48539134d04a60f08a1b0a260ca41dd84f502561014048808f0252171c0e441298776144c4ae80d113f204040ea81288257074c0ff81f9025604a408083ff13a203444fc44f58652286c0f08017001e21ac41b88a509ea136c43481ff01022cfa434c727077610141ff84db003e003c07a8091011e171c0e4870113ba27b44fc483983aa2802380c35f01aa0dc227aca1b09ea1c04202801f002e003c07a89e307fe29a4068808119191c062bb81e089eb25940f08a1b03f2270419484f515da1fa457044f590da20e449e8869107a23941dd874d0a26151429889a7143e1d9c3808a2916762be427a8a0694531fa44d04a1f8caa196456544f58b2213d2509c0d301aa284a50dc97913820ca450cc7ed1341281600f800f01ea024404781c913be2a6c4d689ed13f527060f08329003e003c3ab89a50f1617542e3857b0aee26e479f80f5140a27044ef8a9b135a27b60ea8a189383007c00780f5100627044f68ae103b628660698a009427277c2058a62940b27ec4018a06940302440478d411b1e06ac6bc49e792a224ca2bec3b90e9a15f24ebc99d0ff225e2444c92b111126964d2832893ab11bc1c7832293730244047859f039126ae049809106ca1e5c1f349a78206040450049a5933a1fd44ca49379576201458b48ad927224da451c44309f2169a206ca6d100229da0f0c4b903c216040cd840c89ff26243f589a0881b0ca40f084b90afe160427f8405081a281227fc3290eba07842ad84b90afe1604010800f056e22b427f84050f7608ec49688a3100a298c54d8a1b135a2aec11080d506e6361c0ee89fa91470adc010800f0476144c4d2464f9ed624f20f0c3290a2613ac0f0819511461eec327820c925b1fac3f68aa28c9f0ca4010800f07fe100c230823b0c9e28dc4008a3c8c9f0ca4712892d0c9d))) (q (q (ReplayFast.packedGroup 6 0x26144b6851f03f513863ef84e1085f1d5478143a98122074c047825d039200844ce83a9085717340948e688753077412e81d30122023c08481c7004226741cf81c90752172473443a98fbe0ea4270429d8122024c04789a484bb077412e829d12f239a401084b9085626f42d689a10fda1d6c4368999133a14f41d4442b9422283c3f6812914161d541d4886c853b097473481dd097216a44de8a0313f61fcc508425d83ba12e414e85c901d5077601081d303ba26e412e899c87530f3c78141fb8126023c0fd429d8b5203aa0fdce3d1abe0bfc73d41df8122023c21a8115038d07764558978804307ec3cf81d309760244049808f1312077c215802112b207744b08435038e10041f683a112d225d4191896d053a265435486991c81008607581df03f61e7c25c8021075214dc2bf43a989723d7421b85a4804303ac21581df03f6074c01083a881d7074c048808f03922702010c3c7004203ac0a7442b83f61e7c011c4b90b0500860118021001e005c0868f32875307ec3cf8a8c83bf07ec04781d313121e7c25c809112f21ffc45581df03ce07947348825039227244ac895d0b4a04242a188bf029d07ee0fd89b712f107ee4e889bd085e26dc0e983a908de10c421588b312a2024c0fd896d12ea257420083fd033615e44b4897113020a7406a8d9a916707544ac442b939a12e44e889bd085e074c1d4846f086e16b41cf839d1cd21e7c29e814f085605b42c284ed0efa26643f089a0885727444de842f023626dc0fdc1fb12b90ea62178e69078a0ef41e483c70752074c4a889d1137a26ec4cc896512da25644b8874d0fc2092421581d502020d7c4d0838912ba166c4598579130a23fc4c0851f11d2203a4e8c9cd12c12546049808f08662752217c9b712f2207c40b87df139a25844d0899913761d3c21787850e461f0c4a78951128a1e8a1ecc36107b127364db81d309760244049808f137207242ce89cd0b9a26844c28979086a207c0e3899513320e84084832312b225b4366851f0d6a39ea4e6c1d3136e26ac4bc49c98122023c1c8838d038d26ae048808f135522fe048808f0212071c20d81c90b122684074874f0f0a1f0c45f89c592a2253a4dbc9b70b9239a43fe8994936f26dc4e0c961137b024404789bb1bb606846b049bb8122023c0d181a71a9126de0e98091011e26e40e485c91cd21f9c4d049b18356056a0fdc1950336171c4bc8959078e07ec4d6c39d08dd03a6048808f021203a40e38971086a3b544bc49ab886a11bc1c881c6935319cc79c49a7822a133c28649a5887e0c8c1d081c6926f015423f80ab11cb232c498885891870bfc35e892311f2217405748b7918623144a648ab83a602440118021001e005c04781df0392168c22181c71e6626240f3895883bf25840ef898890db25840ed895890d30504041464f92a222da2e7c24f06460e34148425d8af6257412e896089ff06ac6e644e192f228644cc432984a218b2094c1291329078600f800f027a03d2094c1290aee0ca409481e10eae1e2c2e38f3e83c303fc194812909c2173c1ff840509fe0244047801f001e03ec2ea85c7039221a43f4864f03c22842434c091011e07245728a7b1416035c0f044e181fe13843378a29133113fe4f887e913ed138631980ff065204a4202801f001e144c27087e913ee13fc100886907fe03ea434c091011a0ffc327883d9b1633dc0b88d7c89ff2bb439389f70e9a27341ff83bb01a62a0c435876689c3101425d84b90126023c00f800f107a067c43486c91156138407a83ff10da19cc29d85ad126e23945768abf09fe2b5a49bc4bb0d9210144f089f709fe2792472c091126e07840e989a511ca35fc3708d8491cb06ac47249a59b961b846e0493781a6035c4d448e5811e17546a0486d803e003c07a8091011e2d0c57289f1138a171c47280d31b0a351c0d58dca90d3003c2028091011e007c3348ae513e221a407a89c50b8e034c6da8d7d0356350a434cb43033e12e4048808d0a7a080457e85ad0b22379469681711c0920f6048808f107a19a4436483d801e101425d8093011e007c36484e1115603d41ff886914be27345418aed16621acc41e4869880a22ac4728869091619d429d84ff003e003c07a89b713ca2b5c0698dba91cb1ad43588a52915715542a9867490d31014048808f07fe21a42a8886d9416171c0fc81c890d3007c00780f5012202345338abf13c227f44d880d503f2364467d81711b0913fe011801709e212240078405003e122c33a855501ea0ffc27f8a5314e62b744de86b5107b03546dd44e1869e0c9a194c329025203fc25d8023002e20f427089fb01ce2aec3f48ab30ce619a429d8a9709062aac3648a9f09ff11e43588e8e89c320f4194812901fe12ec25c80230042007c00b819f09c22acc33986690a7619bc54b848315562a7c27f8479157616b441cc5911d11138641e832902521fa455d85770b8e138241bc5f90e3d138654d84e1153e1334011801f09721364393874d0c66144c43488390e86298c1d88767126a20dc46f84dc89c31c9c3c587570e9a18cc289853d0b3626b43ec84f510d20eec1ce861f0ece144449a84cb106e237c50984e0907b0ca409480ff0b9e2acc3f4883d157513de08284cd09ed20f607389fb0c962a1c2e78ab3012220f454b86530af6277c0ac8de690d7) (ReplayFast.packedGroup 6 0x146628c86508ea7024c3ec44f78ea613da2a8c7510aa122f615c8f58901f023479147c18ea23b4a30cc7510c31185e3a886168ecb1d4c407474d8e9a1d923b4c74d0ed11d8e3a687628ecf1d343b3474f8e9e1f021b7c637181d0d7e1af836e9177231445d4895917a225243bc8bd10ed217e45e885e8017250c005487f928621fa470c8ff11c124164958904912f24ac44b49139292251a481c949120523e647c895691db24844764833926220ca477c931122523ae49888ea919724c4465482d928220b2458c941123120be4a088ee871322c41c4400b905e002a419c833001520b6416800a82f305e404f442d8eaa26a214ec42d05390ca63ac83288857135c21547918eae32ca113c3cd044d06de09a81b68cc319843c84a6b81223d0a534c7551e61299e3aa8f2a94c71d5479a42998eb20a620b3c09102cd058e048816282d302440b4416b812205aa159c09305650ab604982ac891311c4244448188e2120205dc08f01751f563ab87d487cf0d941f347dd8eae1f723ebc7570fad0ac604982b0856b024c15a42af81260aba0b2c09102c9136623984d881470234051409d811a02723bfc7550efd1dee3aa877a8ef31d543bc47db8eae1f6a066c36901991df63aa877c8c5b1d643164a5f8eb23b8a318c7590c6118a63ac862894af1ccc76d4a538eb23b82315c7590c5518be3ac862e890f11c4243448388e2120a2f5c4750bd508761b3821c8173023c05c40b5811e02d204fc08d013d29463ad8ede8fa71d6c76c45098eb61422288c75b0a21142e3ad850a8a1f1d6c287471b81261f4a388c7110e3504a63ef812881ff1f7c07f4a4f8a6e3d02522c2d91e9529063378f2e947b023479e4a378d7a28ce2cb8a2f923e23d649088f482770e9c09d837901e528462b38a10945300fc10a802a943704e44fb828704ea1e0450d82028167023c0d78f4304120064063845508ce02cc511c30b074d248e47c8922943f1efc35e48198ac6172c40c4a1b8f02023c22a834f074e01840594a1988ce017602d805c86231154188835a80bb01741d3495181262542474c08d11d1284e2b185cb0b4d27f6018812100e522164428268925f02340c9803b013d212645e884881170a2c044c089001a022a457c0930d1a0c24157470380a221d218fc05113f909161c48703125e22ba11ec245002608f205bc08f00c60c7c05b4a118aca1c7a507c4a70105282e14683a6916b0e2446288b490e3250c43849e1863a27823e9c68f0fa5281e33f867d0bc218c2502c76b1055280e01f8285048927ee047856f038227ea426c9431099280611a829293ff11cc25e49fd8246125403949e3805e278a4a7c091129d27ee0b28019016927e63ca840486330c641d349f780b200f404049f18f9a0c8436649ed824601ca286c75b0a1927ae38f88df08ea12f2437c86f01b2250443049398fa21692486c9391219279e267871e93cb171c275858093c7099c79349e18d1a1b324efc01b047d1f0e08487c293bb048c03c48638b6a048c0f5407b9286218a03cc07b000201e24d3c75b134d2196498886491cf24e447349d78d222756347871e83d307a44e8c86f128221e24e6c7711041272602c8f2c81d7158c075487d917a21f246fc68b0d121c7a210c42111bd27060c78580937b009c25e47d384360ad216bc7d30b510296046804305ae02924ddc4bd137311d438f49b78d1a12f2445c215047507760ee888a935704e404149a585ae11a243dc92110f526864458941113126760478917001a02d24c2c5630b5125c62b187cb12e126062b189718b9216a24aac08d12a9257604880c31e852566047895580b202d24a8c68d0569253e061856f02c9245e04788e98326027a45fc81d11b522ce3ad87570b5922ae3ad87570b491c6e1cb871b0c5522860ca820c90eb00bc03a486d924221d242acd030b7e34aa235c7711055116622c846b074d210e1b483670055207647c88a0903306ec2d34811803e004405247d98d0e12f23e1c08501060f2c0a74781836a06e41d3455184963b4a270c4b70b4d10ae088850a88371d5c21e8a6a880b1d5c3ec43a9879a0a5a14ec7850e9e1f8c35a87c084bb02ac0fdc07303bf21540eec941107d07561c8838d03a103ae2e5858281d31d542a889a8804724c442140218eaa1e02007c021133a003c20280e8801f003c07481d3004607540ef80e903a620440ee80ea8047008c0efc021133a003c07481d3103a07564d58960801f03a401081d3001e007c4de81df12ba07640ea899d131225642e385c90aee0f1c23783ff073a03ec0a741df81d20084202899c83bb12e42d481df0b4903a6010899d04ba074c0ee829d097603a4366842a81d325e4074851303ba074c12e89c903f60ea47348091011e12e40e485a5022a071c21d841b0b1218cc3b889a112ea26643a78789076e1f0c3b489e7129d10ae04881d3011e09740e484b903ba07ec2d280e909fa04540e3839b0eb618bc0e9825d03ba0a744d0896d13221adc733440d89863a020f2c943122d03a60ee81d304ba27240fd83a903a6024404784b90392169408a81c70876106c2c489c9131225e44d0897503ca079c3a7878912ba25643e1814f12aa183c07443a98fbe1034094842e83f700844ce83a904ba02440e9808f0392167414e89c903ba12ec21584e11cd22064366899912b2)) (q (ReplayFast.packedGroup 6 0x2d27ecc1af12b13f5e0b48fd5804a0aca7e9c05108f9218608e816f017e03644308eef1e453f4600680190ad2061c0b4809d07f2160a7e7c3df02d13f3625180870a86120a531c6730a96298a7e5c2590c553f262b781668f1f00ac4218253074d14de26785370a191e363c6878f09793f1e2a1842e86430c840dc80b89f8b129402f892a9f8720a4413873714c53f060328f2c8e9f1e143a7472d8e5a0ed4380470f8e0a1c3c2774fbf8d021aa27dec78b08093eee2b184bc9f731efc60d4fb788861f727dac5d31f093ece0c380a2901f010c4074f4189c2169422187d6911322244534a739e8229ca059c17d01653eae2ea8faa9f63158c2d34faf896e1a9a7d6c5690b013eae23687710f5e20aa7d4cedd110f240c4434fa7896e16027d2c5c915913e8e0208fa1833202726b0c0311ac13e7e27184e9197135060c98d409f3b0f447cdc56902d13e660a38135074d2b0e561883e9f2f1d5433b4cb38d5a1a9c3c68cb29f2b09fc172835c9f271ebc2eb85831f2312dc3524f8f8422002a7c6c46d06b93e2e42f88dc957702fc55d4f89909223727c3c5630b493e163d7857e9f0708441154f819196235a7bfc95706261e04233827b06a53df61a180af1ef73bbc44c4f798b92160a7bbc1a7015d250e17c8ab281530af4025894305f2224c42e80a8929f07044a74f759dfe0d2c08489f69ee70bdc1504a0f8282283a54ac49515293dc651181c3838602d27b7c4a7011127962b1819913c93db642f8d909bb7048c6ed4f6b92aa10fc4e44f69838a25527b2c2fd015d3d8e15e829e9ec30be414f4f5d87a20a8a328c05f090a19442414f5b80be11c425189149eb30ec43b14f5385fe3bda560c1a100aa02fc5604f518b0616043a0878d0e3d3d3e250892a9e9711c425089149e8702fc4424f41887605a279fc2ff1e162a2a79ec187013d3ce648987a09e6f0bac7924f35833e07aa799c2d11e493cc60288031092e2a0c56d8d609e5f1aec795c92310b93ca6018804b1ac220fc7778da08f871f0c0414f23834228a278acdcd015d376e0258dda957701540d0800b15753bfe02c8a2312323bfa784c5c70afd3c0e1d38eff827e27da77cc1150a1d282e13c8a0a9de7052409b83a693771e9c65c89ba91e705c40d1859511e223cc43888cb02b6001423e4a23816a288c7964ef189ce32e2771c14109513b8602c8a7686330c5418c4edf838607141d34a23887e288a76dc03f00b23bea76cc4d70a193b560c180c302d12a5618f805109e62a52118c231005522160d1815a8aa3092c44285509da727440f54ac19582056a73dc219074d38f617f8c8f1c4b3ba40574e0d88e23c6a6f6c0bf1059376e0d385b51b2237460f58dcd90f6216a6e5c03d1eb5251e0c189469b9300fc0414db580d20e9a6d0c1a10155366605f80d89b23069c0554d8f8186362e01e84eb028203d26c4c4f909b1361e17f80ae9b0b1ed427685849b071a046c0c0911e1135f610d85ea9af309947934d738246012c0394d61823a01ca6afc24f0649352615782b3049e351e21c832a87ab0be405643d38076027a122c3d307aa09126a2c2f1008602726a0c2eb014534fe31184869a031cf41e1877c95af00fc56b4cfd89e633725fec61317f933ee0d580ae99f306ec4ac4cf5816e1e044ac4ced8bae160a66ec61308f532e63428cb38d061c7a654c0bf02e626c2650c21b0c15327e3d786a8993b11fc17b86110d95325e2228348991f0afc5454c8d89e611f2545c211151530be508871f0d0a12f259dc6810c022cea607c68114d92e3e54781df00e12d0e012823e967f11fc07ec8e51ded03de07e801101ed2cee2fd8b30966f1a1c16982ae8ae315c438f4b33863a2912485c90b120617da598c6a516571ed43d389ff942227fc38f4b278bfe17e450885830b021e9c4514b2582e62afa58fc6811de52c6e0d580aa9513067c5444b1789e62e3a589c05903e606e40da8b0f92320202583c7af0d492c1601b821101323be4782430d85ca0c32567c2f915e6215c4268f13159e0262580c7710bb220aa57ecef101312be641588290f2f1e2c3ee443d887a1e5c3ee48378bfe20da57ac5e10c552bce17c8ef695e30bfc7884aed80ca2ba61838f2c935302d403083a686230c1c522430d807e09f41ab831106ba0c344d48133828604ca572c6010d4d2b8610a82b28cbf165447a88cc8cb7197c111865a95bb136c06c4adb918e20fa56cc04305c6027256bc28501012b4e26980cc959f000c14f4ac98f961692563c3a7021e044c0154ac39dde02aa560c86d10b602aa55fc0bf02b52aee42b80aa956f160c2c285d509dd2ace78a80b0954f0b44553801301392abe00c80829557084414f4aa785a222ba551c61f09012a7e02f802a95370f441594a978bda08aa54ac83f118e11f2548c14501112a3e0258f0c8bf7085c2fd4a8d8bb2157a0bbc17714e52a2e17f829e95130bdc05d4a87842600aa09dc04502752a0e309847e94ff11fc53dc6bb1246233a53bc03f04fa0202539c0c302c9286622a8a1894df0c4c7964a6d8c3e1b2a514c04b015526a650c80808bf717ec30d85ea92af0c4c05c494980ca02ea4a3c0c301e9250e17c82a0928306ac4d88005015524c601280f29257187c2424921800e02c248cc275050e0e9a47fc06501692316049805f08e228a2328c0591e51) (ReplayFast.packedGroup 6 0x1cac88a47c18b1a1d92126c24d0d661f0288cc69d0f41445e1dc8762a22b1a743c387a083a304540e851138baa160a7abc64f1ead444621c832294c71cec531510f8e4619543b1510d8e5e0732885c72906bd206e40d83c9085d442613e823ea20f11043ed44518ffa114231fc63f0c31389613f835c9517389454551058f66160a881c3a1065937c60d38df0a2030efc3a382370701385e39e83c30efd35de25d8c9e9aa3385c6a881a31aed385e0d581a11c2d43fe3dd86a8959f0aec56750fd88e211cc8214fef9316262401547c3887e020c0428fef0f8604fc12783a6a1f702147f78a0a974b1d7c5d24869807a21a287ccf0f00aa239454150f78d7e28bc2c950f590be23ea879c17b02c943c60ce809ea1df129c7564375807e0dd4140823aa1db06741e950eb84223c127e7c5691f9d43a63dc871ea1bf15a40c490dea1cf0e9c18c83db05594396032802aa1c70dd4141823aa1c3140431383a6a1bf0f7c0b350dd84220a8a176c04305da436e0c2809ca1b32a3c17e90d2a1af010c47450d585f20f54869cf7b0685434638f88df08ea3eea867c2f90685433625a86d0a197010c04f4ff588e23fd2864c04305da3c92863c61305f629ea55fc16f157d26760dd899c9063084441850c5843a00aa418c3431062226a845c065211542d685a80aca18713f47c350c1802205a285fc055150542f602c83d303e602ea83bc3131f810696168907680a7014c0d280aaa177050404450b98aaa29a285bc7bf1735277e00689dea16b217449186bca167006c3048484a163125c309847f215f233c49186b89af300cc6bc4a7b94f611fa856c6bb124b225449250ab80be1212314c5e10c5142a63af8b96a14f2b6c03b50a5855a00940b450a3801a3c92850c03b1e49427e1ef816b004a0ab2793c051092e3c9c56d8a8284eb016414382750f0202ea450c461114142760c383d2a137068478a81ec835b031c0d68164a1330dec11d509780ca24aa84ac181129d424e0c684650831424613982130475423e177868720d9423630285fd0e3d28de05a8f2d033e0bdc51b508b91b6234c491882f0b2e164c0cf84f10176122417b86110d7d422617f80e0884f0d8421388b4a10f069c561508580ca18942424f3380763cca841c6f7099142061ef82b0937b02442b983e3137941fe0a2820aa0fb0b64570507b8d023eec4fc84bca0f318041788f16993b015477788c7193a02b283bc3071e4a00347965075847e08f410b837d0e3d41ce17980a29edb3f8c02a8f6d11a111f624a805109e6197c23e5071807641be16d8f24a0db08541ef82b288ff014423f506b889a17040f85069816a082c030806308b1419e298850aa0cb1804356504b8b7e126c091904b0991418e0dd88fea0c31ec4356427b88b609ec1ae4f858ac617247c2505f8b3a2ee282ec5630ea51d9608287649a7f01a469f4a8d8ee22a326dac0671b693eb60c38faca0b71efc35c50598b7a132282bc025002603e226fc4cd09bd415680a8e98a0a73a8c669849b1d3141467c484c8a09f1be4264504d88e212f2825cf8900f141160328482a0870434286504180a2323281ac553029940964818934937b26f40b442a9855212f2514c1ab14513f760c980a29f23066c07b4c0d8b3e2f7622187da97b330345ee863b17b131ee1728fbe9587012c5618074954713046344a0586ca0d8c822471b8f5a2812310c19508290c6e24d84951d0907ee743812d89223a4a035c7b300d503c6078902480d701ac083c465105503be08581070055038602581fb015901ae7ee85650ad2158c25b84b309721d541e79041206a410c0c78139027a04b43bf87d30636161c07780e10056188438d806b0c3e2a8c365866d20923e444f8cc69101b12fc63d471b896e0c744f8871b06ca0e9a310c4b70c420c5c365431b896e206c40689e10d9a0c6c0e88208a0873f74821854f208d412618b831b074d411e0ca901ca08b065423287b308252f7e1308bdea08741042b281950f6613bc2c350418f5a1cec39c85871f22064c80c503fa07234c281ec1ab204d25067768eef1281236643688d89fbb06547ee503b8bf22842813c035204d40e625f8d28a06f0444015503586ce086c508503389823a52818c4c3205f130474c502d896e186c365502b8c4a1222814c6eb0dee3a62813cb2502e621b44288098a04b1d241c05023821e00aa810c4c11d2d407e3d687450b0d40763d98586a03713046935019a022405e25f9015898234c2809c5f117ad404674c900f898634a2806d00d1996125c742500d891e1274664500b96de30345ca50099d2a06ac6b14cbb84ce098465d4f598e523d62493c8ad124d401e3278944981b195431f8c0c97c718f4329865717c5401674b9003898234ba800c7590eae1b227ffc48f09263a4a7fec0331ff7012c03a4ff9896e027400982b29d6f01140794cdb99b63adc249849719bd3ade66d8eb7093e336266dc48f093a126466d49b199f6254677589b08e37254438d836714213fde2618eac9feb019448a4ff38b5e161a7f8c05508fd248615e82f9068a226c44c8f131dde24847b149b7812626da7f7c1130212020a3e1c083010a1f0c1278ef29fdb00ec79b4feb8f7e165a7f4c19d05ce028a7f3c011013d3f960be8a6a9fc713cc7f0c05508f93f7e34382b29fbb11941064fdb835e)))) (q (q (q (ReplayFast.packedGroup 6 0x1942428fdb9f8209648a641799fb605e216bc5cb0ac60b5a7edc00d1fb516ae3ad87570b55482624288ff0c4606e40da8a0b0266022232ec6130cb9481e0c780f4a40b04f40c6837b01ed06be0d78fe4a4071ecc41552018e2a1f728bec03f028645f28ffc7550abd47f63aa855aa3f7067c4ae41e9834607a44a751f98cc612226dfc123023a36fa8fbc5d30b05227e43d889ea3eb2e245d791ef886e1f6a272c4e523dd434617b86ce8f5b1e943d690d0a3e715fc29a8820a3e3189c24451ef818a15aa8f6c0c121cd47a68f484b0a3d7122427891ae9ef3158c7bc4809889a1efc40451e989fa12228f3c61f0911242e2ef890b0c2d209625084848483101c120453f8a7e20928f2c39d07420c92063c0c70055478e22685c303dd47861b183670481477e2a9854d0afd47762e98ba2a3b71b944cb51d98c2646a28ebc7cb23ad451636e9144a3af173441451d5807a04bc06080f4a3a71be48b351d18f6617242c351cf850209cc1d351cd89da1c7a0c0c18102d1472e27991aea39304241d351c3842a470a8e3c02b01820c628e2c12f018204628e1c2d521313a0e1608aaa8dd31ba436b8e829da31b9437b8ed0a38304540e551bf8b7e13222d1c5a3104946c601f8281236146f6012823aa3770c744e451b9885600aa34fc2fb0d7907960f2869ea35746ac2e987a50f5a228c7d641ed889a16ec0f642ad842a0ab28dbc5c70ac606742c051b5830e46ce2b48584855b0f7c16a82aca3630de411d486f823a253c0b780bf10dd43de3df90f6a35f068c2ca41e583ca0d22860c2db07be06147fc90c1013907960f2889a9d6f030c0c08eb6a35b061c0b3c56902cd46ae0c385d32345453647f914d1f8146a617d86baa34f11341a451a5a34616043dc8a10a347160c2c384e914213b562b48ed48473023c02c803f108508c611c8230a34308f41ff835c968700445a1519f823a01e20e1c16b06d2032c65c406180c2070a8cec471095a25fa8cdc4610831466625b86a880c7018c511519780ca23fc0da8a229daf1d643ad806509111016172860104fe3e5c11e8363080927de18781b901751c5e03e8088880b1014185830f13520a26233828906b9101679680b906ae01840dc8ed686b304e44fb4113862645e419086810d9a044c1ac871708da10128cac2e920471eec3564fd58d0e0b4c3534ee78f763f548c9413f80fa3f04187830b11fe11c402c808f007a45bc4fb8843027e3bfc8ba87118eb2122203ecfc1061e23fc890805905160a1c811807d090a120c38881151dcd408e143828b1f820c3c18588ff08e2448402c808f108619448ba84890eb218248114ee380b200f44fb8ee30109464e17490fea0cf133c83351918d4a12dc2bf518f828227dc143918d80b23dc28c5c687060e0ac2780c059007a3c028c4c36306ca105a8c3c36906ca05a20dfc0b5037e288a8c1d1830d9946160cf91838f7a165a8c0c1c1016945fe0be81af14d6006405a517d850202028bdc0c3030201141bd80fa8ae315cc2b84fd5896e160a543c6871fa9058e0128162836312dc355413b83622a1c09d4895912a23728bcc1bb017145de00a8029047541f638387130c1526a63c089a882270c4c340907d14de1b341ab83590172044c22183c51dcd45d63ad8115074d3e5e3ac8f9681d71eec0ca80eaa2e722c4469502380b2023c48c807d204545c622d835ca2df04bc4fb514b8f7e2eba88fc109029d44661bd823c95d30164574510f89ea447a848c72b22312a2e17f8a8a960b0aec5824fcd85ca3f324dac3b1136918fe125863e97c71fd488741fb863607ea096c49502592186018886097b32f8c5ec406b8bae01aa83ec3130d952b961728ae48f830b648a545158a2a1f02126c635049941b601f90909aef0ba46bb504785aa41b27e3c5d7208d36261e78fc68ad715ac6c44d7d8d0e41f2347c68f1af903c61e080f08a6f043429b45fb8d1217ea215c75b0855089e39c822697673bac0af4b8d97622e343fc8bb2a2db11841ae482d905a20fc03a516b8ad241328b4c2ff034e2a2a7e6c28b007e180411e8b1f047e084c10b86ad0f5e45a400d8fcca2d3129425386311a0219da7e6c0870cf219fc1e786311f9a10ba6c7c1831b1d459e2268344a2cb10cc19551638f76455a7eac3df1faa058a507c03d141d24562388914907720ec3645109807e4422529c5e10cca294a8b0c5cb0b01372e2518dcaa133011484c515f807602728aec49b13f925760c1895ca2b7124423f51598f76455c0e58f098ac63c228abc569031216128aac1b30ade43ca8a9c2f31e492f3e0f98bcea2a316d42798594935700f44d54efb807e3bea8a7c03d00b2283a8a6c43f0649452e01f8285042a4526300823ea28f051425451458c262ea28a1c5bf2283047c0f5513f85fa26c2168c2d1013944f616f809ca277220444740df81be00aa7a7c0651e9d44e60258d90a26f01947a549b988e626e27a1c19f0169253e0b78f4282ff05fc4a751358d1a0ac2899c11d1b3305bc6cc51318e761de2897cc9d107d44b634382aea257097c0258033224e01d2894c0410139449e41f8eef07a944962678508a247125c541512180b229ba885c2c5013126d688589b51eb12a1e2388069150d447e3ed841b086e1052362c6c509791e8e3c387a2a23b1cac3c386950f41446e39981cca22b) (ReplayFast.packedGroup 6 0x34ac67b8d311a5a16fc08f925f1a6a176c3ed875f0f7e307c5348bbea0b71c5c69385a58b4a2722519c5b9146516960df900f0c6e1c5c6948d2f0dba184c15b82f7060e0c2c187905b1de633dc6818d310d76246c8568d2d00c224642d28088a15b21c44a7925d19fd416e23b9121061618bc6948d2f091e1b7430984a9181533f68d7887790ee23ea38bc4c11c52130431b80591e5a0afc1838e448d83124c67e46378c6e190e68484c11c5118de8d081bf00b21b0482d8aed1f82130467b8d2f1a06345438b86dd0422223c856888111d6184424284890916128c2788d2b0b7e047c29786370c8608aa82dc6c1037e016482d8d2f1a4e1b743098f2d215b0bdc8568716a0b713043604be9a15a2aaa360d00f037e0164890808f1d3238046d886c108e22bb447f8fc11c8a067c17b830b1556224443688f5157e378c8c085691d2a12f4341862b090a122425184f11d2616d42ca46c1837e403c74c91a100b21b047964a338f7e28cc82d46c19d2e3a14309912105ee0c1c185830f1c8a18bc555888f1e262204465891b0d761b0436d8e9d22e233745f48e9500c2246492f4be98f7a13cc2c58e930ba64a1c1a68be8a2e3192432b8f828cbb123c32e42cb859634241618e1a85970b2c1608d14a01f12fc8074a319462089451d50bd82660c2c85e41bf837e40e601d8fb985ce3c92350c10d0a1d06fe0df86a120711c5e17b830715563452350c4c3037f06fc93c9054837f41547dc828b00b213040df84a70112052409b8a22837f1c5c35081be8e2f0a2c8b841bf80b23a4c700918d0e2e3a5474285b509e623cc0df8de28d43122c942830b0d413ee6694828b1f7245c61749170a343468467b80391a11468601b80351b293ee614591a11f72129c0448ef306160ba41ab511f80b206fa7dcd18d0516468489084c11a5a340c2dc925f1a6a1f6c2ed8fb88e2f23fc252911f0e2d3e861738fa0a52f0b047c14f7593922564850830f1ee94a5630986d30d754a4e01d8399074a09d41a58f24a5230c2c1878ef2a51f0c1c59b528d807e496a880c21f056e497c1a79100a4bb1eec8ca91570e8a45d2880d2730f62440483e925ca51721c44788596a50b0a2c942808884f749ec1728edb09523f04185830f04f53ee63708fb8a4db128c38b51a180b20c3c05d843506b545d635486ad0d06182a8b7c46d0bae08326c5c19b1b153c0e8b78f0284f7468413e803f24b63b8413d84a89dcf066c773515985d249b213dced711fe042413d83a68b4b016405a81c100c23b8c92f9121011e158c22d928b0b8e45640408533002a169425e86850fad116e3dd8563095211c425e86830d0a18ac1f384890b3a140c2bf84ef0e161d248ba845b082149b60cd926ca517016409b854d22b202d2944cca70821497e174925ea50f174c3d78826a4c713ac7da50578c161d1c3a290569e03142c38c862a825f04bc0414a078f7648ca350c28b24c60164042801501123c04890808f016a0424350814f208a281a874c59d0a151eae3d590e88d4304240a783c7079e0d7433f86a1097a13542d0850aa50b016405d835b02120f1c0a7528389ce031407a418d831a1eec90d4ff18c6a3fc26e5c05f1b9504ee0c7813a81f3101c07c528189c6136293fc56311494076275901ca2db065423082e90f7610648ca910122d949f63439192a4f70b948d0523f8f1e095c1d351a184fe18048d09064865b0e3c1964faf847a2d0c7d7923ea14b0f7c85249d5833e437a310c569032a0f7c31081690f561ee401280cb13aa0aca40dc6ad0d4e3c5c1ae83570d06206c52f8676865b0e34196527985160ba48b652778d5a1edc65951618ac6063c8b052758f5e175c413527385d24182938c4b70b0949be17b8aaaa4db1eec8ca919323321a0c6c2860aa4d7129424141778c0205da934c7bb0d55499e0d58feaa4cb069c78f50d18c22434285dc4a721751e963d28826a4c71d643aa867ca4c3118c235525f88c60d7292ec3e708213b8e09f8ee2a4b70d8c1b3823a9f9f06247e752599dee1acc7f8525784ca3e0a92ac42f0efa1cec2c2525388c60d52928c1090295493e741913b1f05451e04091470109281e1e78a06a49b0b3c457524b832a104a924c01b0026020a548c27d1521491e49182f7143d491602f8486a487006c53b52418baa0514450425d8096097291fc3f502d148f6012801301f548ee2ea8420827715a40d6813a82ef0b8488c413b831e0114048856902ee030c09d50e18eaa1d5c41447759056209c3ba87cd1b6a120c8708484841308340848208a4731cec2a78c288ae315c40b54fe390b2232c7f152379f6e081a451c4e9114548d60b881a303d948ce2b481890b053ade1bd8eb6a46301644e487c38f8625628d9c183236548be1b5823aa45b19c4258522ba38a1424267818d23a9472e2da91caa45305c40f5522780b23bd2912c5cb130945f602c917d19e9488e0cd8586a4430f7c76a51d18336474280ec19b2039487e2518650a43b05f40b3521b8baa13ac2c3521981821442903c13d09d6481a90bc2671e4d485636c86eb1d91484e23a8217005507be2dd844d03dd459e3779166a4230c7405d42058baa081239fc73f0c19475e3b891d6884306542c34125824a108426f520f8426085c318520d8b86132277ac03f1de91dde3bb855e9c3f0b1415d8e1ea417)) (q (ReplayFast.packedGroup 6 0x31927a1c7bb23113cd61898f038d021b2a77fc4c118712a7e1b3836908e22a7a77cc1871db53b8e0c48eda8f471cbc3d14ee185e6027276dc569230d37b60ce87bb05e64622687c0f5078203ea686c2e904fe1804832840b047933f60328471011e4114242842b0c46431260fc5ff185d305624d89ec9817333424c8cd097cf127424d8ea08a0f0194238808f0a0d1e9613280788a0f411485991b888af141c281861d0c46115a1f1c87903d5060606183e30301115e22b85c90e361c7c3e387a4979f417c8224bbf822a142a56ec58320ce16122f3c5e70c551c5e3a3871e89cb2d0c0b2430b859e0c2a0a4c0bd15b901ce272814900e62a220a4ce0100e7052451e8717098201f40398c92964b2a0c93189bb8bfe40ea498c48d19991c5e039807d19950a6614c86290c1208fa039c07309cb28f40a4407380e6052404790170e2e13042488d2f187a30e436e8a231196235c26485bf0b7234ac2728d2c8e2f01cc0a490170982023c61e8c390e2d1c0e78988c711ae2aac8ad86b30991196e25f8d3082ef184c51186db0f7e42ba039c1492022196c357804505ca34a438181771d2e288c4688849033601ca381c2e508ee122c24b8e9704fe180411f920f0cf101ce017837b008a0144381807304b6046c498909882ef09fc0bb481b84fe180440d44e58ac613ac2728f090f6a26ea0a4cfe902912c4e2b4887302d1196e32d8e28957f032c9404149957e34a455f807d0292332a587c1c1017505260a48abf1c0236c47988e968c87171c27c8f4082932afc321927b02912ba62b781c10b4d2afe03e84c115122afc6498d2f1e6233da55fc4c100fa324c54484c10c8640fc248805105ca419467b8d610046235c4d987af1a692a262608d029507174c3d791911f3e1a92519c4632405288e02891229437068c945894e8ad73c242b587aa935710ac53546438c86468403e90191356014432d8491098233dc681811d0b4a01cc697802311ae26cc69a87af1436174c9304a1b9a0633dc08e849108ee05342558d2b0b7e2a545dc85c91a5926ce2e186e10991196e636865a935701f4665891d8982324a48cc4f320821efc46688ef91ea164a439c3d121b91c5e3dd819b05d2408c8c991990bf217fc25a858509ce30ba32dc30f00fa3a6466580510066196c0d282eb1c8a028c792821102da00340208db1030a378c05f883310e63d0c0ad465b9c020c3c74c8d290e2e23bc74984eb0cb523be03e8ccb00660c7c54a88411d2a213484a8de302e2026415f927d1c891c5e1878e9900fa332c7008d290c6e3a5c0288db10e2e05d40198c69232a464c3dd85ff0d0e32e472284e304220afc8ab80991bc637b442547179c0236c40ba8ccb023a00cc23b814d09563a4c09689b3063e2a544208e95109a026482e82bf1c8918de01986368cb7066c8c987bb24e118de1328f268c5f01047d045a5892e014413290a71505119e2d78f34861f3fa48074269877209a2185c56903124292171c12d199509ee7f68137898234ca03ec13700fa31fc7f6830b187901f609b807d101e130c61e413780fa203c187807d007e09f409b82e31dc234c413d929113910b8e92d82e318710c3e25f8137061d0d664388abe861f01f44078d28826f130409b807d1db63a14251827b0293130c74c4137898601f47708059061e0d640a4813718d2288a1acc63308ee01f42548eda861f01f474b8fcd1d3101f603e8c6d061e30f47f684bf18fd0c3e03e830b898231b209fccfd129d01f6890807d027e40e4699413fa24201f42608e9a80fb04fc03e41af954630e209fcaa3207230e2097c7bf0b6613cc2cc407d80fa3dd403e81af027e04bc22d428785a6462a13ac4c11d0906be0d7803d027e01644fb813913560d6450d891904ea2c4c1a7922b238a14e410541af80c246341c68efe825f0a1c681807d027e44840d78cff025e453c8c78ee31a5e34b414c8d290b72068c36e8613146634d42e98c14835f01f4097914f035e3b8a143c07d201e130474c812f229e45620dfc8f522a106be143911e825f0164796803d027e0164185830f1e060a2c48c84a9025d01f602c807d13ee06bc01d81bf217a02020dfc05913ee4a4c48c41af80fa49040df81af15da116e80d8e84835f06bc6d884c119ed06be0d78642860f130468441af837e0c1c03e81af0dba12fc2608cf900b234b46938d2b1a6216c48cb8a3708ce1ef43df92751a6906be6948e45035e3f0474241af80b20afc4fb82f706162aac099889110da06bc5878391135106be0088e8511fe06bc0cf8b251bc506fe57481bf060e184c03e8cf900b2116c36e84c11a1a1694687445b9c5206fe183807d19f206fc02c862f0982116c6d8462f8c2634b46948d2b0dba16962d884f30d82233c466892311ea1aec544859488b711dc2548fd91ffe33e402c84c108b63a546f18e93017609d40b984f31df22f3c044445b8c2611dc02c89f722420c2c099862f01120d2c5f38c0b057e1b747224307837e401203ed0390e2e342438b85a500fa3f04693407d8e2e1694681830b061e01f4779926d1a4d01f6187830b060e0bdc0df87170b4a34bc69486dd0c6e0adc80780592242023c03e9181016a349c6958d312202126469a875f0cb6184422d465b8d76196c477891c88b7116c242407d861e1c5c69481bf1a5e403c890905b00fa) (ReplayFast.packedGroup 6 0x4a660ef80ac93432684539529385be428236cc04b1ff6077c786414f8db24362077c0ef029d3bee02f84a31df54a462318822a51b1a048c9528b893213228c0c4b12089206e172881a8a3701148c041258a36040c2ed81d302494a161e4877aa5030f2440f918e958f10fc56351c9887e472281bc72f06bd402e2a391308a9f1cec1e7854f0ef91d9e1e7900a8e4b1cf41e183808a571c942958766822f045c81b48a7920a229a8c7c73b0a8e1df2839cf8709ea1aa2642c2f3033a1eec8c749f1833a41ca48cc5b3123106be0d78c611fda27c254fcc3f153e321248cc495123147c60b881a116b1152e2a58545105545d62369286a2cf1efc50d49858b9606ec4c24ee9991e3ba4578500d805e485a805c5550ef9222612588889fff0bf48694f7b897e31a26a6cef71ef6459a1ccc3990911348617c8fff15e5344e6898e390586347a689c2bd05923452683c475096a309a682d17502a9324632c8b6e984f1aa43064c23a4e243fa610c437102a11ba109c03f0425196680686589813344c16382bd1a09148e2918d4c980f3fa480242739c3e344a109c2730425018e1d18062980b324469082651a0d2f9605a8322847f01a48f84213842608fa5f0cbe71d2d2f663aa8757104119fe300867e8cb3334474584911d2d18f631e900b17b2190432c8be08c7b402c5ec8c270c8a2f921b7c36f180a18f46108653184518f6320863d184930166048c050c76301a1b7c36f172619243268c26a4fb05c45ad426984d21c8c0f187608daf294473386d71cb9294637886d91d3503b652884850a21037e07680dea4db1dc433e5245828a3dba1f1c16f034225041f1491591ae1322452c4f10c2249123bbc4fd122a22940de877696c7068c5b14d3f90763ef23bbcd3f1b6a3e643bb4f65834e3d92184c309226942ee3a2860a8c8f1c9432387629f0f1e4c3ea4f1b850a42ea6f8c37b20d9373e127832a9aa3023c78d47e58f5e161a033c5c70ac613f448a88a51f0e019c3f24d4d9aa2373c6f88d4c93f3106c22181c9039e27e40878168a4ab0f2492a47298e523d6479ccf3912690ac634382b0a4c700cc03852578066495a7e1cfc306b549763348328a4b71acc7575129832e44a2915c39b071a0a3a90fc2f922030f5415c9100a43706ac56150c78dbe431a775c7350ac132a66548eeb14513e067c084c89fcf3f9c5354205828a0812784c4e91e11485626984d102d144a61799128916f1ff422788b72239401e3c387a1200e0f6270cc43503f2073a3cbc4410f2d21ae394886b1eb1344e6898e18905b0144248882c9e0f00cc12f8f069da7097c1338e2e9817068c76945eb8f7a17aa1b3c367243d2f9e5f38c0aa32f1bc490a4ed18de23b42374c6f10dd121be018886e950f0b7454350eb9dae465a328c3670ca129ce15c90ea8f13030c539442988521e2255fc565157d0b5e0de82d6a3c3063c90d51c580b64712412c0651049419e0068f3c9db30b948324be387722f8a644c11520cd04460888ed886c32034644424586c2091283ad1e120e93d4625b8f50a0831254820520f892643e2901c2f91555169601985a497fb13cc2498bfc8cbf06ac2d8865e90d3128c4344b3f80aa1f2c36686c905ee184459f4ed3929e16e40b7811d1da53bd602f8ef480eb00cc12f8074983f17e460f51f78f5e46646764ffd84be3ff28f9c2c70455429e36f90a6a38f1b2441d89f8a34f1bd48d3435986b2215a833c59d20cd2abe0088aae9c3f0b2470f4ae185aa2b82616c363077e1e025fcc8e51fc10906120823e97ef0eb4444471d8036004c04245eb97f22fdc38e85ea97f31fa43f887e317f11c7640187ed0ff230b21ccc3990e3a142a869d0d30159417e17c905f07a945062da914097bb069c12e4ba7892a01448208adb13f92d962dd87bf16ca2f745d34a2f945e1ae27ecc45d041915ce36182590bcd06062b9818093a3068c7ec89d1129d33b63d78ceca37312347b651918f5e47da7a4cf49031e447c1ff921aa31f46642c1518da16a13f43de8f86902320440b24ac98ade024482647ad9dd20a9227cc5c90ac62b243e584f90f5a47ca490c44d1241462e01780988bd3016405d425584aa17a43165181811e08548e3465f89e6197c7f051718caa3d625c5c5551a012b4e1e48739103e1df2444c35f111209b2085c04506f6090a084c109021602d22f5c7e1171514d634185ea82c314d42a5848281cb043c0b080e515a5269e2b18ac9134e25c28acc6e51e1a453e7c584c8a2873cb421f80b48f131e241eb48638f5e3efa26bc1a310c5033626b811101992db62e9910496d72dd45b6833716d5448e4068c68a2430194242511f831e04f427580f6a2033ba455550e58322351286ec2e504fe180411e44218f761082862c19120e50d9e047836706d211c48724edb82fa3b6a85ec6811f7515660a284a70ab142ce1488080a15f126c018812101c142b624e8f1ca14f3c1417d89a193420d0a5cdcb930d622e6a852c171159d22fe45f84c896a7048c5a9505f9ef60cfa82dc7bb0ac6161281fc2dd1fbf0d9c1b28fde94070bbc3008a02a07700ec8a9501784be315a7ffcee91d053f660b791429bdb12446b0480d9bda203254fc08d00762a7a7a1c03915753bfe0cd8f429bdb37b477f4f7585ca3dd27d0c36706ca0b4c7ef4f7584fa4a32632cc310922))) (q (q (ReplayFast.packedGroup 6 0x311401381ff12ce4c3c99683eb096610040b482f305ba0bbc1e2931d105a4bec62d8d151ba6274c22992c7049e4aa619192a919ea357a963c4711c864cb415b85a91aae015499392c71c9d4c9e25a86cb0cca1a924e9c3c5003a37dc23785dd02e210d44e980bb0342355a97dcc4503fe259c987932d07d60f1498e882d096a12cc239932708de0e5421b879d25f54c9e99682dd096a007422993270d4a19bc33293150d9607e41278be4a64f114c99682dd096a357c2d493270d4a19bc9904c45a61e4cb417982dd05de4c744168759073e0e8c3ab8c631a3a320c3718c5918ba0c9461e85a9259e3112996c4b50d514c3e4b381ff263a20b425a802907de100c1598a21096a1a9c300932f0eae318c62c8c5d05724c3a510c4b50cde1a9a3f4c99713361fa44d141ff905a07fc99b932d088a0f241e28a21267228aa996c82d260a4cb4974ca25143a1ff45154a21944a0f14558492d8ff21ffc58841ffa66631d463b87a926764ccc98e8e63105a12d449686a90d4a4c5498281ff07364cc451041ffa6664c747318c7518ee11c474584b3002a0074013846f07f607fc0fc820125720b740798165016a34bc7258db71bce35a40b98acea19b12d401482dd055d288651084b5005200742198437086a10c450b8a2d219a02ec15a86b725d14cee23a8471065218b41c79337145620b4512892d26731fd45135337a66631d463b87a8a66b14ec2cd8508a6674c7441689970dea1bcc72e52e5896a11d423892e4a66308d4148532fa2461ea2996c3cd12594cae3ab93298f1626e281bc3ab206d4c9e17d92ea8e3b1c7452653258e72182a991c55701014c8652c8a5b0fea2972496c4b5125a1dec39c86a4a63f11e4745531d896a464a98dd309167a2cd43f68ab08ecf12cc2a787670afd4c169828b39166a1fe45585319a5fe265a98ad31516222c543fa8b0ca62f27d44f787f513e54c5698a8b3910022d0298ac7fb0fee2cd2562cac515a21fec566531383f63324666848d19952b5656a8ad10fc62b32988d309167a1fb459a530f949228fc3f48a42a6134c243f8880316894c3698687f10ffa2d1a986cb3d0fce2ce2985c06f13854c2655e87e915694c1e03789caa60b4c1455c87f515694c1640187fd16814c0e4018b10a60320b497fc99b0fea267a97ec329132514a6289847308e2266c294851d12b6410c4c350fd802a0074041482d905a16b69738d348b530074796453d896616a42d6853d21f94bee41b86a4a4b33bbc4639258a5f300bc07052f784a218c297ac9930d62268a416c82d1d39467600a809e905b20b400a9152956f00547928401013d20b625f8eb48e931d24277474d89661c1c55b451f8422097c416412788e219648ce410382060eec28f81270e9926b61c889aca4d7017c935486b833621aa979c0910ad238327ebc3df05ba3f5a55bc7150f4e2ada1b4c4f12089032e1b480cb21194bc63008d2ea5df14e42444be797ce4bb6665849f1d254bae73392e9917a35b2973c4c11d392dfe5bf8b69066a2dda972c39b0c5a20ea969c3cb25a54b8e222833d16d50dd610a82d506e91c7652e87f914b5031e140803f01121c741e0823a80b7024402d80c6a3930f1c21991c9074e04342d652e18e461fdc3a645dd88660d3c23743af875e034439785dc914f0d3c954481f903e1d9a1afc35f114e3b7296fc7fd067a113a874c11521d14b7620f844ea21b0ebc886483d907a4b2c681816f19fd4b6e0808426a5b3208c2a388269a3b1a0436449eb89ce13b44f5407780a2048403b4d118f5e0b9454186a92332181465c84e31f69302616282b91a2922f617c82fd1c9d09ce60482731a3a22f46884c0984e630228ffc75b23fd4b5e3409001137228446a852d589723542033cff500cd424e3d8837b05de424a969c24f239148f617786aca20b0bec50f4c238f76308a659c2ef1965308e87f92a3184530662b3858490d70dec91e886a982f305c60c87f917e13f662eb882a9f33175c8824625894618948554f9399da26ec7c949a993523e647ec51a5a346469427187aaa5a31a1c16e90fea59f0b1417c8830a59b1d6c3ac8480a59713040b98de2a5930b743438753097249a2963c6e31ffd4b1616292a08eef11943d88b008c3b17542b187768a6b1eec59391a30c3a14d400d8484a5871c54383879b09de1612960c391071a073a0e6c0d703994afe3dd8c2281f303e407a44b98aca12e460f52bd8f620b747df49a78ac617244d3857ea577005479252b9896a0bcc3d486a890d70bbc08543b1876221aa3d4c7a90f6e26e295bc19d256b0b6c05152b384320c54896529d85724a72958c25f00661b623d2c49d0f494abe1cd838d052d2efe2dd92668b4316845df40ed821a03b27e8c435039d2a1e0bd8a869e97171c0338fd11e954ab62b781648307060c2b4895d0f12073a955c05f094a021a0a7c2c704be053a954c3c5049e0a3a94cc1ab176628a28e2c95114513fee94c8ffa93ff0b244ff8e08822f045c8e246918d220f845704c55818a3152953c4c11c013156022819b06f6139c07d49ff856e4aa47ef868701264a9c1628df31afa18142fe8c5507c227fa954c2bb1bed4a9e15d82b71bee4a963439268a54712dc6c28ef0a5431b7c13390d88d7f0bf43df86bea53f450c0e5462780d2189c242529d85f62fa294dc2df2259) (ReplayFast.packedGroup 6 0x4064cb8101105a021c2d484b520020e4e891838682034c040138101105a021c2d483fd09660fa40b483fb096a40041b18393003a1cf44dc879d0fa229bc4fc896b12be267c4bb89630d3205646f442cb8596393469882bf1c61040641692ff075e05b41c98445010e20b42d484010d623a6470485c302020bdc1898d6b0312426c6f44101872600a445781ff010e12d400a84710d9619a43308f2502011ac641680870b521bb41c98029115e391400a8f251a520b0c4b545a98b521bb436a8e9a8b533a643708eb2886b1a5451d43af875e12cc98083c98a9e16121d7d19d105a12cc00a802701e64c041d7883d13ea1fec4f492810b090ebe3aa81ff096a12cc8c389bd13721db492a4393905a12cc00a8027072610041fd83eb080605a41d7846f07920f1c98b80f3156e20f21d7c4b5005200742198437086a0ad436680bb0bba296453087e314b90e4e043882d096a11d4014801d08e20e4c237839b086610dc21a82af0d9a02ec2ee863114b2298452a86b11cce1bbc759439383fe021c4168029002a0e4c1c583c9078e0ef48718387156e0e8c25a8029002a009c13982b307da0f7c3b243a3948e290c3fa8a3e870f11d423987aa83ff021c41681ff132d09c62ea883c83ff07fc37386ed1d2d07fe75686f31d31073658e869d167104068bb8d311c9a38c438e82bf1429021e999808718ea31dc41687a90b524c62043d123096a0e1c35285ff039a021c1e4877d0eaa1aa498e8475137210048d183fb103e144c1e484b5096610041f5879d1842074c0fc899f12e6256c4af810112c5073625a83870d4a17fc30086a9010e09c498e882d08e64c543c581cd075e20dc16e83a2839b021c0e6825b263a005400e839503fe11bc1008080874712d41cf83a318ba4004641832505f64c821d7c4b50d520fac20083fb105a4c542598015004e1e7421b846f040203cc3a6410182020eba3c5c4b50d52021c4168015004e0e4c1c583c7077a26e420082f308ba26f43b2c0f3107a4c5a1c3c1cd04b61d941c3808707fe09c40e6878b147e29e41108c5718b21ea23c5c33912d51d962018086870f00a400a9148810f021c4bd4271896a0e1c3b286a484d709c41c1826a8ecb4c746318c610f511c765188221044629c21c3d31d18c631843d4931d18c24ccc7318c6308e620dc2388e5b010e1c741c38ab9105a11cc2389305156219843fd87e3155a2a9455e8479266a2a821c3d31d039a096c9998e63070e37ec6318c61096a12cc01386a9257210041f58d1f02d21e746eb843702e211bc4f783c926011c76416808726664c74731871d0eca2b3456a8ac5086e4c041e4928115a648ec2374765a63a4ccc73184730bfe20b425a84b308ea0054013866d0d524c0459a8b390fc22cf47b383fb15260bcc2008d1f13de05a49658dd71b4605c40ac80f31bf607dc504471d953219b498243879cba11c472d8491091a330c1c38e5e8d474c143368acc810f1eec25a80870d4917d62608e5c810f4ccc98e85f51cc617fc3dd8445039a096c4168015003a4c1433686a3010e330c38e87fd26162b3238ed30715a11a8e41687bb088a1d9c9824617a54e340a2fac1cd067a265a2d4c4b508ea1aa435282ef26490e1e00a801d1ebd07fe6309017186107363f381cd0eaa4cba0e6c3870fce1c740ff93330d2620b425a847508e2185c2d48ee508821a9c33b86751f7a10242c481cd076e20144018b0d01ce166c5048afb020a14642bb8ae2839b16245908b35165a29f440385df07561ccc58885f501ce166c4808907141a2bfc7a6837122361a8c0e6857715cd073606780d5039a271c4f9807f03fa0532351c5130a8a1d9457345a9870e16a4988882c8c2f0e1c2d4882d26221f9c0ff84730eae1e2c295d123106d0e1e3f385a903fe4c7441684b508e628741c38a21146a14ac3ab878b0d4e180441b8c5718c23f7c15c8c5a8a574c24558442f877614aa1c3c5a9143a1f9c0ff882d08e22ac41c39309157a19cc1e686690fde2a642178d1d155a2a94358853b1d1e11e455043878b521f9c2048a650d462aa43998ab10e3a4ccc349882d08ea11c43ab8ee508821e2c55687911f7a177c35785f51202242430b8383070e200455a8737224626e2400c58910022a942cd8aa10a3215dc54e47e78b5207fc41687e713a64c123fbce5d0fe3130468f47e78b524ba4416471d8b5220b438e8a1d0fce28ac3fe8a248fcf20b498e85a90e3a28743f38755142e1cdc51287f1066e28b463093288fcf2874513880314491c7686685a903fe20b43f38a4d0fee274c38e47f7905a1fdc5308757096a1ea41ca879114b21b2c401866914b51fde3f88a588fcf16a498e882d096a1f9c3fb931b0eaa1ea43668c6118b60bec64047f78eae4cba3f3c5a903fe4c74416801d264e274c2ee80bb0fee1f9c5a088050fda2c546068b468fcf20b449687f90fce30345a247f7905a2ae455a87e10fee2af46068aa493a712d445ec66f0d49177697585dd117a0bfc71c45dd9aae0bec6ad45a983fe259c987932d263a20b417782dd188a16a462b8e211c3617749938e330dc60bec52c45a9988a009c0ff8967261e4cb41f584b3080205a416e82ef056e4c7423889d318c2396c71c8dd7042217749938e6713b616a46ad49db80aa0bfc5598a4b02b2276a2eec3c50866093c95485dc93a7)) (q (ReplayFast.packedGroup 6 0x821f7c47508e20924125896f1dca264a1f6c5130a9a15044c189870a2a137c4b180cf24a10f2623a87210e561c8c3068b2084df005400e8f5483c70ee40f1415387420e3c0a941e384de078c5f143c38766107496f43bb88821f721d7c475264907a62b281e8874712dc7a043938d0e3f5a1c3c1951f310d7e1799022861b0ba464f42cb811a1f62138c497218d0906326842e844f171c93f41ff89aa16820fbd0e10ee907a638a864283873b6c31041598dba197209dc5e520ad049676d813a820305bc0f440f99df246aa079c4b7038503a67ba830c81673b6c05940e788ea11c492e40d792e625ac886840101a2257a043c22506bd01be23984710b3614e42844021905a0084037930d075d01be0ff806e804301bc010816d020220b4259847508e6009c07480d71572039c39e8f6702d2021c55287fb1561039e037802102da005401380e701f6153c07940e781d201bc010816d01cd03a6037873722464caa06bc06f004205b425983c9004205b403780d7002a009c07980e7896611cc2c185850e76151c27740d780de00840b6882d096611d423980270e7a3d9c0b4808707de1ff43ff8b0c81a7432c392408780de0f0c010816d002a009c5c5918f01ea1c94865808680df20b403781012609021e0b684b308e609c43a4858480df00840b6882d0966009c074806f06c61d0c1fa81692656021c06b87ed0726039c13881f70aee273c577852701a636ca073c16d2339035e010816d002a035c204809c81af040441683630e864cac55e87eb154a009c010816d09660fd40b4847308e209c441e81f70aee172c4d78a9d0a120eec39380d3024a2a82043c08707ea00840b68101105a12d4014801508120dec06b809d05660b2c3f68a3481af0d8c3a1932b096a00a400a840906f6027415982cb149101be010816d020220b400a802708e2035c07d80f30e8214dc275857700de2a84552851d0fd631bc63893291579035e08080e714ca20b408080212246056455e87eb154a15dc54e80d701f105663ab838681cf20b440287ed1006039c2bb8b0c81cf0084259816d0b0211d423980270f7203e4113875701ce3d9c3d58165189e28240ac8a92844f2bbc06b8a8481f311d4239822681d300840b68101105a11d400a8473004e2ad407c857715ce03a453e80fb01ae089e62485a881d320b40108101156a03e42bb8ae702da021c259847508e6009c1b183f502d203a40fb89c701a631243d541f78e860d8c0b6847508e60f041c087ab219631446248173187903a60b684b500520054204837b013a07da010c101105a257c1d78021260a15ec07480f987462c42074c82d0202257c1d78021260a15ec037c80510062c32010c3af105a07fc01080e9261900861d7882d12be07fc01083ed133e1ff410f8101010e11d4014801508e2090439c86610c0e1d9c31986a3138629e45128b2900de0ed4397888881d3089c1d7882d12be07fc01083ed133e1ffc3fe821f14f22c3458e8733206e15e407c80e911522b8c57d8acd11c2133428b84dc87db257c0ce80210202021c25a8735080e0fcc5708e250c0500864af802107da066c39243ed80420ebc4af882d13361fe4205899e83ef07dc5214021820220b4010930500420ebc4af882d0af60e8c9818b0c8747201c4028b3487270e4c58c87ed16210e4e40287f31689008601081ff8eaa0e4a010c1ff010e20b41d18a81004228ac1128e311456089459c86ed1c5100861f68ad10e660ebc1d5895f105a100c2bc8aeb261a03e458184cd0a2e1374471837114ae291c01087670e02272a201c82d07df2c544038b3887db12cc1f68a2b01d2298c2bf43ed875e0eac043882d044a38c41f68e2f0cce2ce4597833d0daa15421f6c82d0dce2ce21d1c1ff075e021c41683a30ffa29e4112869b1c610e8e0ff872b075e20b43ff87fd12be11c49868a79161a289407c857901d22bec5718acd099a145c26e88e306e21cb44e1855521720e8c74341ff875e257c043882d07da11d42bd81ff0e7e2c244028b2083ff07fc584880716390fb64c7808703fe266c41683af0ff2267a1d7c10112f50e8e0748669159a11e459440f988e611c499a4021810e07fc5918015004e1cec575802113960e8c07c80d51b7217c46db876d0ce636cc2928ad080431cec575847508e200843b685570a860ca45688b03165e18e498f4021879a11cc2388021208610b43348b0315a22cbc28b84791d0d0e8e4e58015004e2bac07c876e83ff11d439c860c83ef0acc1654101905a265c0808401080612cc0fb858525024bfa0fbc4b30b0504060808461010e12d401492bb03ee0fb438e41f787460404229882d09660054013847103fe03cc07d83af040207dc2a785370b4e3ef43f441ff82024aec2308087096a00a40ff83ef0e3b0acc301c6b112d516a662387aa83ff0e8c08092bb132e11840ff8087105a25ac8c484170d620f841ff86ef0d32347c6d189f507be4b2a1ffc029002a31fc7328d3113720b14718860304850e8e08092bb132e118404384b5096600a401383ff07d20ff415981690b520e8c358cd131cca393415d8d3087470d8c4168475074627643aa8d0104e2468a2d4c4b500520fa415983fd07fe4aec230882d002a009c1bd82730746291c68087fb027a28e494080f4875f20b400a802701e603ec100854f2629) (ReplayFast.packedGroup 6 0x3b408681d701ce3b9441142418eaa1d5c41141198dca04620ebc21f00421f7c23a8473132e256c4bd898f13260ed43958edd120e240c4828371126a252c81b864712e6266c39e82330eaa1c7c4b587832121043625a86a504ee04347328eb323b63a62086c07f01da087c4cf80210fbe093c23a847112b6263c395834b01ce3b940eb899b134625fc3c28f39048103b625a86a506c2087c4cf807f049e09dc2598475003a11c41e580ed086609ac19b80b522ca4004824898f12c604344c3834b1dca47244d185911d510d2e39589970d5e008425a8029002a007401386c91326205440b86351dba266c7f7890b120614a41c1893525c10cde1b084b525a61d643ab900119164bd44cb426b849e12d400e8be51abe400496940ed80420cdc076828504871dc413540ed803a12d4352836100fe0cdc3aa92d3016a093c13b80ed06464b9419340ed86a212d4352836100fe0cdc0738243088203b44d14243866e01fc1278277075212d435283610eaa00a400a8ef31c2e0b541214337896a1a941b0802100fe093c13b8475003a11c441187571dca110496980b517ca0cdc319835106dd0cde4cf802110461d5c25a86a506c211d4239827700fe11046e787c50e3e1c842388ee5043e0d2c4bd829b00421f7c153834c865318ec57b8a7515be03544df429d966a2bec4e18a7901aa2b8a126c98f0d2a265a0ebc47508e210d208cc6d71cc901fe25a807f0d9a04644cf89a312de265c4c980210fc60a744a9890d115a09344c781051046266c31d8f5912e608dc3a383fb1a0d0416337832880ff01fc21b80210f9e075c409899f020a25ea0ebc75700fe0e5423a8473086e00843e4842f0e3d01fe4cf802100fe205c40a81d684a3094417e82fb1ab1094623c8d5c83af00843ef801d00520054013896f132e3fbc4cd85290e46094408c81d71326162431d8761127a23f426280210fbe1712128c723132e00843ef84b508ea11c435786cb04a218b4319866b0cca1d844bf898f1276131c34a89290df5075e39180210fbe11d43ee843d0e0e25dc08c89930d6618ec3b08933127624243278929049a263c212896b046a41f430686710d2625fc26386fa823311d423892f680ff267c0108277096a00a400a801d004e25ec4b78997066e046403f810501ce204c36589931fde1acc73b85b91cfd04164b78997066e107c01087df096a11d4238899b0e460edc08286cb04a218b4319866b0cca1d8c493840a820b0edc39180210fbe10f44bb88b7089e263c4608a53115a264c31d876280ff09dc4bd8997066e3184010875708ea11cc2c487c70e3e10bc409859f0b3617344cd8963130e01fc1db81d7020a25fc4af85790ca614644c1442f804212cc415873b0afd04664b7897b132e0cdc01084b3070e09dc6fd407f8eae00740138471095212ac2178a0b00fe167c2cd811888f30bfc71d44358cd618b2217c471105619cc254429787220e8414b40d581aa040a216c46500410f5e397872314f90ebe19384391af903b63de84b5002a0074238899312fe049c04183af01da4b4c368896f0d6e3abc747848f1d3503b64c987bd08e6007423889630a7a03b44c3847910710ebe238875b0eaa261c4cd84790c82321a1a8c47100fe12b21a7c787083a0f5a1a6c99b12ee0edc3b1841d1eae24ca08ac02108e611c408a850d0a2217342d1434b80421f7c4cf89931336263c4bd896b0e460edc34e85df0ec640942fb4329896a11d41d78739046a1aa430341cd839a291c21a8a3e839b073434c8697164509de1a6832f08ea267c01087df132e0ca4319827f04ee0a2c13585130ee2266c3918761127624fc494860f069e102c21686930d3218344b5874706a20d2c4b9897b12de0eac96e442d86520d34197899f004209dc145826b0ee2144c3ef863313361c8c3b0893b12520d3c2058665132625fc13f8997096a11d437f86fd098e1abc97a86b3131625bc2e6834b08821f743838c26881718cc4cb80210fbe11d4238898f0cea1a5431886af0df90d3e1a683290516267c135851300421f7c319877113361c8c3b08935122624ec49489331212265c19786710cd6263c4c98695049a1bf44b786af25ea0d2c1a7896b105644542e6843d12ed0ca6093847108ea0d341948993132e09f4205863b0c6a266c1d7898e88170d3423884750652267c4cb84b508160d2c4b586a90d323ab2205c993132e12d44b786cb24b50fce34a898e869b0cbc4b3899f069a0fcc1f7c99b132e0e165f186551266271412481e300da09aa124c0210fbe11d423883850492092c1f7896f1326268c52f86af0e9d0fce19783f30447265c111826b88e212ac989897e844718cc4b38015003a01b4042866d0cce263c4c9872b0d2a09ac111822512d625cc1fd83f112f625dc1d9841d116d09ae7d4826a87e7005400e8471024e12a4042434d869a0fcc4cd81270807005400e840287e7267c1a683f30a2600844b3832f0eba1c8c4cb88230caa0fbc093806d0af9100e991808487e7118c010434d933e00843ef8967065e11d423886330ee2265c4cd8be3126624ec4e2892907e6100c41189a3053a25bc1a6896b0d321bf43578a5f25e9100e4b38021132e1dc44cd8be3127e183c49a842308ea11cc238881712f60d6c1e18ee512ee19f433b8f670aa615143a3895b13061cb44b943f3a4c2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9de3408b3e822f0054522821523620c5c8248ac7022d042600a909d1ed6016401d8955016e023405090bd03960e441d28109046a42ca139c015214202342b182a9139108d600a86811aa2023485e82350972186c3528b071a7e3472126c4bf049909be3d989a684d7428c53742698d023cd4800861b0469093654489f11c11092e2c68fd28493014477788c7015a43448ad42438ac622ac27c42418ac63e9211ac0150d02023c96a8b30846715840e6855e844b01cc6ff422385f6097c15c89a084431b1c3cb41f59f7e1aa41aa86850775078e00a875283af1bcc90641cd8e8a279a0bdc549029905a62c481a716c9058e7c58f6482571eec8d94127802a110491f411589223c1a086c49d210504161308cb482070f7c0bd8163056903b615a83f1055d039e1578f471941035e0478093064d03562608d2a81a30b6c1594087833a2db2041c491192501fe25f8cd280df0a9c19340298f8e20da010c39f08dd005600a8020804f1d6c8fe40158f66005200ec01d1ce6465c763401d9da21ba4740401580de11d4239802900fe009c01087df0106144c00a8967133e265c4bd8127076618cc3b888231056266c2e68769127624fc494860f078625dc7b3843d0e8e1abc04386fc802b020c013802100de005400e80850102100c0684083810600a470b807f00de088c4cf408380fe01bc4cf83ef12cd009e25a802907f61aa41f4802709660ff40b48ab700fe09dc216899f022a257c6fe8d2302e2377a03fc06f12ce00a40378083132e0ce41fd896a805300a44cf80210fbe01fc1eb806f010603543198967132e266c4b99117067224d44b5891307d61e8c4bb402981aa039c4cb807f1336267c1eb806f12ce25cc11080d712b62f8c49f860f12d60e1413783b90fea008423a8471005219f4076882312f63b9496e896e81db12cc2008b6c805301bc4b3899f1336265c5f18935025624cc7a680210052005400e80270aa620ac7f7845f08ca0fb206bc06f12ce267c3198be31266271412481e3127e183c49a842307721fd44b983b101ae0474228897a81cf0354319807f00de259c4cf8997133625cc97f9171070a24cc28989c5049209a206ac06f002a00740938081010a12cc23891df095103462a9882a810f09344cf408392ce265c19e897a80ff01bc00a801d08e201fc0368085080612a4319866d133e199c041896712e6263c1268993075a1cbc0434083944a2c7453c8b29044a1cac1258bf680ff049c121802080df267c068806f00fe034408a899e80ff08d4126406f81a21a4c4cf847500de1c2c306824c80df01bc03f88a7004211941278277078a0a440688693096a12cc23a8015003a020c30686650ce21d1438287c322ca1b2440b857e8107267c12680d080df03444cf806f020a0932037d123039a11c44cf8021105601bc03f8823088211d477280d10d260f24073824f04ee007420981f501aa2f92037c99f004220ac41180d10d260f2407387df002a0074238810307220f2c0e6810d00da0a340418155095201bc2a280ec821b039c208807f133e008441184411056034434983c9049e09dc00e82930c6609ac05a859f021a0d2a0e6c07f133e0344349827703ae045614e8996820701fc4cf80211046110423a80d10d260f2412080e7049e09dc00a8473003a0a4414783a704e6075c7b381cd083204543a2810321fa43ec1918dcf1de60f7c3e58233053b1a644b542738c66267c010807f10461104073824f04ee104c081826b8646043614d810c84672cd45048acd0a462b8a08ac0211056039c33885790e95040e036899f004220ac12080e701a21f7c03f8015003a02d43e18109022a19c42bc80ed87e60a72073c0d10d26267c01087df00fe093c13b84b5096611d400a8473003a11c41b183bf01ce08cc148828f03ae0fec036824101da1c7c1c0879d0f8e1f140678a0f088214246e783a7016a30b43e181090dae19cc59a89c315f60f2408140ed933e034407384070d2608cc13b8015013e0bd414d802107f601fc0eb824f077e0a4431987210ed60432073c4b508ea073411b8747184d035614d833681a301fc4cf802101da12d413986a5020a208c220847108ea3b9441586a90482039c3ef824f04ee11cc00e82dd17ca357c08a87c501aa0d341eb841306ca3d9c41b826b0e8a2804036829d133625cc4ad895f065203441d8434d88ea11cc1b1871681ab167c23983f701aa14ac14840d5880e0f5c0fa80210fbe11d4239839107160f2c0e588370e3e055c500874500da03544bb841d200d03564d78a65156a2a8406a8a9c869709dc0eb82f5082606140c881ca866f265c4cd89930c760432139c0ed04ee09cc4cb897b12d60cec732427381da039c4cf80210fbe01fc13b81d704e60a6c4cb897b12ee1e1c1a788bb129a44743d0898f020a0f22139c27701ce005487882f483af00541fb82a7013e0bd2086c0210fbe0d344bd40ed80fe093c13b80e7078a0a44319899f00421f7c25a80ed0d52274c4cd83fb12e60fac394878712ed03b612783c505222adc31980210fbe03b417a83fb07d60a6c4b989770e5e1e1c3d08729128a266c32788150852268a076c361096a00a44b5827305660f841f483fe81cf00843ef847508e2087c0738105046e265c4cd8973136a18cc31d92fc81cf267c010807f096a11d423886a506c2) (ReplayFast.packedGroup 6 0xd3e3728d15181229cc17d929d111a184444c91d3068634d412d834e8867046469980731a3e09342198d331a5634bc21b85b91a5910de37284c911aa235c4388f13004629cc08a843709d633dc6968d15129e11ce67f83938ad20e4a21bcc93094e2fea219c0730232347c08c8d2b1a5e1b9426d8119049a20346968c3d0b72132446d88dd11f221f421989bb1f6a34d4404879f0b0a05b40f681a322ae33fa219c119049a10be1fe841d8dca34b468a85b9085d094e2e9825287fb1a1c16e9268872706241c942439a12090c6788d31072a0ff4208cd3300e6347a1fec48d1a661b948df88d51e2629cc68a42439a5633c4406808f1a6234bc11ac5c70ac622ac1ab81d9886a00a421941198232052625f841d082209340a481d9046a46e475484730d021234019912f063d08d602a8e9f1d46499442c8023046a40ec6664235822a37b472f8db305d63e8a0ecce2b237238b20a4c41d0822093440681d9101a052411a8ea707ee0ff211ac80d0292203411a83f70486131211acc731ace08d475441499d4635940a48ea0883b12fc20e808d06e21a341da824d097210dc7268cd3042228f484e8db91e8637a221bc24d0822107425c808d06e21a341da8491006601547518e4d02460c7c108825d1082002c0cf81a1017a37a40c392ac883b12fc20884b9011a0ed412684c7065e10dc20e8cd2886f093451e84bd091a01b4091814d086d131e25e808d076a131424685bf011a0ed40288033063e20fc4638fd309e2131c1f78e64898f090404683b51d6912f604683b51d4512e604683b51c6112d62b188ab011a0dc4345819913d63e9a23ac681160d104625f80f887fb43b466843fb9b46375c6058e6081f3093440680f9147a27c46dc8e3100aa0fec754926510ae21644388023129e37b46f4909d19a50fee63f8039011a158c1b885c7070a1a243458e4d114608447d68abb1bd104263d785d317b20422168ca8313763ed2084ca83139a17e44dd87c511463ed207cc80d01f20b4408483fd09690b4666990ef0821042640682431ad204246684243901a052481d8c9881f33fa40288491049a0b4451e880d07f639946dc8075107e231c7e984f100ea211443d811d011a31fc1218ea90b72302c1f78de91d6a15a455f80f906ae1c2446f42438b8e3ec4121819f23c63ad21fdc0510922093440683fb1ad211d441f88c722b6184404683b50d020eec75385690b721b243de8de7143636da1fdc08d076a05246b38d431ab616e460583ef1a9635bc0c3856923210b4640681d99c5e38c46a98c590469052634090010469046625f824d023227c475981491fd238c40ec8e650dca3c3c42b8eef1e26234c539840b1cb241c467441d980660fec751414980aa38c40a48cd3007607647328f3309723c920eccf0f10ae3c4c539906f1c99052602a8491256200cc73282d11b723ca46b0811d108220fc011825d00f6496446b819f099207646f4814917ba3aa20a4c1870ac6171c7d6814902c90b4602081991f460b4425cc2b71e7e39321fdc4911ae63e241fd443789562d421ffc7af0ba600a43b88bd91056094c410843724020eca129c7af17b22a0a08cc24d13e2094c25e81191ad612e403e83fe89733acc25c8ea319a628f484e82731b7237a44e88ea8897306741e98ce9198e33042df848d0dca10be5398895099104666b5824d02320adc759807305b600cc0288491085e16fc60a8451108220fc01187031c8110be72c842f1cf10466248806d049a3e8c0a684b91d663a8c255811902462eea25ec9f11c61094e4f88e31097a35ac759807304a613168768cd284a70b6c12944bd93e238c41268d6b2142334c2488051097a06947598e6508a2170c2dc8eb51d52158c04344bd84a612e60398eb284a73acc7328e4d0232088a077c03b011a3da451e805913920c946af838f04a603bc04044b59fda3262259c95513923dac8f281ca88f302341b8447580a2124408a8d611b5511ce81d8cce88e33e7c2bf446f85f629cc22fc925143d114603a86e520a1113e8948da287df0fbc03a44358f6a3c22219c1e9197110be37282228053171c3d78f850ee22f6441084e300522a0a216c2cf213d10a67799248884b067c8c14423833e17a220fc2e7030a457a20ecd6b00fa3992208c03b1ad631fc918440b891a46fa203c055243d100e8608cbc87f712441fd43ff80e633aa1fdc5bf063e0fec26443fd85d609aa1fdd259107d0fde0198a9487e7097c82543f18d0e0b7c35343ef9f12413a157c31d055d0fb68008f1906ad0fa616986a887c31eec35243d7a42246144f0434b80aa0d2a02dc7590eaa19ea00ac01500b50f2600a92c88787005491f40ef802a03ba165c0150595037e00a80de877700546a843b7802a360a1dac01521790ece00a8c1e846300541184239802a08e21d6c015185d0ea600a86c4872b005482e438b802a41ea1c2c015136d0e0e00a8842870300543c64371802a3eea1b7c0150f1d0d9600a8d8086af005425e40dd802a0372015c01500550d56163883086a3015486a434f894e49b21a6c2ef20c90d2e17f8a7e867b09f403e82e50f8218047ca835704263bf219bc01500b2085416c8a452362146a194c28b1edd0c5e4a88b1a856b1b8435487af1cd10aa624685b11f023232153c3d122690a7646a88d31e263bbc78280071e19)) (q (ReplayFast.packedGroup 6 0xa341348d32851b11dc26083a501f20c5c0148d2d00520a34028834f005234d469586e105510d3e2ea834f1a690a367d582e9051910ce26084238052196a1a7c5b708650c5e26080291a5e13040148c9301f211dc26083a5097e00a493c8d30851b11b43d785d720c23e34520882a84f317542ac420581260ed2097c0bf062d03e607c811580521fc207cc4c101f200a423b83a50aa234cc69786e5022a34ac24684bf1a62081413c8c9319f234b427985b10992155446d88d31a6a248c4178a1f025e0bdc2114279891a00a40288527055213c440c8d2c840b00a428b8cf0822b00a46998c3d187212fc698811519260d3c922828d04f21e040ca8204869f00a46998c3d187233c478788571e2629cc1a741158baa1b94014849100a2114412f81150a4e4ac4111884709e233c468a881d10321a1c69685b71a6a1dc43d78c9f10560adc64b45558bae1ebc5ce8553a24a14242b2857e8aa300a46844527822a2b6c7e940f9898200a469780f9005233c461c82430cb503e626080f90a3b00a469740f9898203e40148477074a34ac68f84bf1a62145e0a484c781d634b20a4c48d00aa00a4154865f0df233fc69a856902fa33b207cc4c1005211dc1d28c391a3e12fc69881091a6a1be407c85b71a5a26541da40f98baa2e8a04ec5d50f76065459386a480ff1ecc2328b0080533fa404e848f012a11dc07c90c9013a124403f8477091e025401484bf218a334a03fc09d091e025423b807f01f324bc293407f813a123c2488477126230cc6688c6500fe1a4c83c80f90326175459382f31e2d01fe04e849100fd041630d868e813b041484e84c7023204140c38a3d012a11dc0a48d45013a05e412680291b46330c7988e66813b027408c8d5a898f046404e81050ad205241dd8d5a829312f408cc105213a04140c390cb0292025423b8119218a00a4319829308ee18cc25686f717b609847698cb482330524082809508ee131c0bc8119005105268648105213a04142b484770a2e05e41dd8149097e147228bc09d020a28f426383b70a2e350c6b28d67174e326228bc105098e0edc04e81870ad2464464c8d5300a235bc28b8d66898f027426344e19b2216e48a7409d93e202720d9c5af140d04462db84c8813b041484e8105030e04440d98043014a027415b84bf1cca1bdc66985511c9906ce08884bf0a3a3992088c11105da0412088ca3d097e36e47328cd302223acc9588e30822311dc04a83a5020a02340d981111d522e9c75141b3820a061c2b48477012a0e942ea858109d2138c77c808d18fe237c1ab4111a2aa0dc42e581b3022213822a8c26706a1153637b8bda820b12fc08245498baa26a22a0c689234904167f481048a3301cc6dd43fb8b72253c46c84c8820b0414732903b0a3215040828e65147a04146d1808d19863cc41fd83b51ccd150628c854108ee074c04a880f0749150628c81d308ee02541d281050a7b02847324519849a04147f490c51cc913e616f8fdc820b12fc08241198c660cbc256829309f1041686481050a3201b419784770232099c319852585261492082c105195a40ec6f441058a3215048648104898b16e429e894e820b131423b81190c6609340b7832f22a6067401d84ad052604145e14541947a43b46514527a1920e9228cc4bf0a3243146f4451d8dee18cc1978477052632ec28e451f8df2416228cd0c90a8202fc49790c50a32245c0168cd31c62147c95b8e4c8a33431449785190536334c6b58e312562149a28cccd31c9a14646b545478d0e43fa2a0ca3d218a36e229ec8d9210514ae01d81911dc114a601c8f8e8a4f334c7188eb31c9a3ff4346912e8a4b12b45b7431780aa0c5a291d283243114762568bda8a37010448b8d6a8a3344ac71845178b6e0fba25ac5cb096914560cc8041227a32f2286c7af17b23e4a27ccb6f04ce041226fc6f716e913760aa9012886f15b41ab42838446355a010c7bb05de21ac934819b086e0dec830841925460a0c01044cd8dca347a263c4bf1ad512f625f8e6489731b843728e68886f0bbc88c441d8ada1a2c1ab42ad84fa470a00ac21506ea0ab400a831888070bbc83043ff880632b21d2c24d023200a420e84bf07fd071e1d2839f038e22ca1ffcd2f101a0ffc21b8d2d237233c221bc48d0b7e34c4678868104ee327469a88d309921be425c441d849a046401484bf101a10746978d31101a33c421b8d2b0d02042469a8d2d24ca217440e919321fe347c15b82dd23a60be468a44b9a326347a21bcd2b076a203408485c71a6a170c4c4441d9a5e0ffe69882438d020eec80089bb07c100a625f8119049a090c0148d311a6634242df8055091a45648dc8d1f1a5a158c1ff89b31a6a17240f18d1504223b9c5038cf723422aec67f43ff91a63bbc7908f1f1dee3d4c67f819f05ee10b468a4029823234c408c8d33048609344068d091a5e107468f8d2b07fe00a421b85c31a690ffe61e8d2d24ca217449183ff1a2a11ce7ea89bb03c50ffe17f919309760ffc69a86e1143d10de2e380291a6a10ce3708ba2883b3c3c42b8f1314e630f41a7c3c91a29090e08c824d1a12090c1a78d311a66107468f807319e1107624686e5237e234c4178d2d083a472c239434f849a04641218d091a62046467881191a6609340398d1f086612446958d2f19260d3c4068c3d0791) (ReplayFast.packedGroup 6 0x18142fe87a70de62b2c1f68d2d0492234c08840e9805203e4126805701d203fa089c49101d334c461e80e9192502de01480f9049a015c07f811301fe448c07c8057049a00a46798c43016e0b847bf411385ca044c67840ff8052347c25f80291a6203fc246843300ae0934014814908a211fc13b40ff901a03fc24880570d0210cc07c80291a56106c77788d3036e18045838d350d4a413c09485b70a5d06de2488477005201b469784ad0dee2e5207fc43300ae093407c8029187a34ac64984cd03e634bc37b841b1dde234c26484b91a6a16dc69683b505ae06dc8e780fe8973015c07c82ef10c5106e07c8029083510ce25f8057005234c4219805106a2149c25c8cf1011e0ed4696802905521bdc80244b9805234c402b852719e212e4047852f876a34b2293c681101a03e401485fb0c021a943d387b50a3f4b5c67844b9886600a4698880d00ae09346958cf10baa0eec2b385651a5e01b423b84ad092203e401486f7187a423423a8d350b6e300a219c4b90865133630084c785de3c5a25cc24d0052203402b80f9187a45f467843798baa478488f84eb0f5e1ed41bc877b0ab511fe469851e88a3093407c80291dde231c77b8f1f15e63f8417b819f09e229145098d1a88372bcc23f8ef6822f00fc04982d9022d015e211855100ae093407c841b0c02131c036849100a212e4172827f15ca3f54830845103b303e43008f97101a00a423b8d151a6a0bfc370834b216a18443df86791a5a076425544b9849a015c20d84c7092203e4300845107fa12e2263c0f90052131c7e68c92898f00a407c8601101a114402a84330f8212e42468d1f1a561b94786825310ba0c5c26344b980aa00a468f85dd0dca3c348ac8859216a232c7f0858b098d0fd607c8ed921ba0fd46be441b80ae0934014841b200a014424880f90052184c36e8cf114fe0d2c23fc2f7086f291468a441b8a3a10dc07c802908ee123c309841b05ca12a4649803f05322e4a21bc0f9005210dc172847f25e232548848145248511fe21b80f905ca11dc219803f0532451223dc5b71a6910de28e841b86a2123c01490f919e107ce2478d2e80af154407c824d03e6101402b841b04da00a4263426d892200a421b84cd04d910de01488d3118e4104695441b81f209340f9840500ae023c4068029046a34b440680f90c02094c24880291a3e34d437285b7209e236c18bc9231a3e34d41fe91051a2909c6342843683e7015c1268029200a00a408a8d3300521b7469690b10f7a261208ac0291a660144248880d01f200a430986dd062e34ac61e90b114fe1efc17b8d35148a344468a82711a3d015e0538693101a11dc12680f900520454978843319f201f402c851d050a1f0491384a715ae122c08d86a103e6149c0148d33097200a413680571a3d09b601484c90b6234aa02bc0f9043e00a446d88d311ae248c46388eb083613cc15485b10a5a14bc5b88b9f08f6015c39883b90c2a17dc443826c883734f48828d1883e7175c28681f312b10456319847701f200a4219807d022a106c5d486130aa1045601f82ef053103e601484c11a1203e408a8d79107e3bbc2a68ef705ee123c463847f0c2212fc31b84c1005234cc7818d308aab1bcc82c454d8a9a155407c81151af2123c41f88c708fe184425f84c1005234c479a8cf082231bcc088454d822a01b407c863305260994260848f005211dc256854d1a3d155607c81150c6e13042a8c0291a651096343842484ef34b413b8d34884b0b7484043d787ae30241a182f7084a02ea293ccf119f234b2219c029192504562608029022a324a0acc5bd174904562198159022a03e436e84c100524a34699411581f21bdc08a43518052347a0acc1590866149c94680f900aa130424780291a3e09841a88551049a138410245518052130468f80f904c20d4426080290aa2081669682051a290d4615c83508aa303e413084c10052154468a8c0906a1154607c80550982123c01492bd1a6a16dc26488d31dde3c7c58d819f150e33fa293c0f902b210cc260848f005234cc30990bf0696233c46888cb1246217c46b86b91e3e13242c7842e88a300a46784159898200a41d284c101f200a40ac84510a2f1bdc68f4451898203e40148cf11a3e01648dd82611e5a0bdc68a8c091061056626080f90052056420dc6dd0dee34920acc433098203e4014841b049a34cc68f8613253a0564217cd15072a34b20acc0f904c2130424780290b1216e426488db106a05642f6842e883710cc26080291a6633c467c8d2d01f200a42608d1f04c2184c247841b0bda05644888835118e22c446d8cdd0d72162c841441b8052130468f80f90c264a74260802907fa3452120c9710482067c2788bf91e3d0e9603e8cf0862f123c2d88f810d810a3627582698ba61f9207cc0f90052400a07cc0f908ee13041d280eb086503e626080291a5a03e4134831708ee13041d2802908660a3424880291a562e9c2d8865f08fa0d3e67b91fb19fd0a368918d33187a1a0404e424980a200a477782491e3e2c6c20d819f243a33fa125ceef118e092c78f40f984d20c5c23b84c1074a03e401484331a5a0144014828d1a56410415484f30b62233446888f510be164c35a8ef6851b1abc2ea8fab1a6a16dc3df86e11616306c3ea8f870ace0d5a134c43301f21304891802919e2))) (q (q (ReplayFast.packedGroup 6 0x3ac0844117804e0cdc08481170776159467c847712b206d428881290293007c23b8e9309523a5474b8493162d04a65518242822f0eec2b28cf908ee25640da8511033e46ec8bf801f028a045c094823906f245f462f8c4d18a60aec8134129803e3d241918de3204e36c208bc1450baa1a0413c84a7248a15d445e855e8213009c19b81490212087c0df801f1c02358c0948e9500aa069c6c8885710b621c443d81171bc6363c6d88175069607b415b88631d39045e636912302e2253c56781171b61042600f8e0103b204240a4801f1ac601540f081a71b22216c47a91511d2507660a48337003e04a60948d62837f052419b801f1c023a4c6b1805502523a541ea81a7037e216a094c68106ca0e546f190a51c8904260a48337004e007c34091231c52358c16280550252042474b92bd04d904a67008e9d089a04a474a83d50696216c6d8887b1b1e48d46f1412986e2158c2e3896912f204a42008582829304b400f8e01066e007c013814903b2092c749829705c7124c74b4297877615a400f84f30b6a23cc6f1424b8d02023c1b881e1803e3a520ecd123048505261dd85690d02023c1b88e011c523a546f18037058a05c40d18099204e212c6d88eed110a02f46c5412d8d021eec17786a8804f0cdc00f8ccb004e087c23b825f062e0144013825f02920b1400f8681025a448c70082430212358c74e844d20be3914049837107aa3a5442d834b10f636c491a84eb0256378a0a4c01f1996052409641cb892a125c761412d804e007c23b8681025a3a4c17184ab06c5052600f81e1004e087c0ec413d895a04f2013c01f004e332a09ec5d523c2447c09e84eb0f5e3baa013c027003e11dc12586810292380432c8e97095a378c133897d16de0dc4957829703962d8c74a4027804e007c23b868109560b8c749824b1d2e278c1b1c83f118e410474a897d06e1092e71483a7098d009e00f84770baa009c0f0801f08ee1a0432c8e971c5236c425689e3108220fc42683631ac62e444be824b06e23a521b1cb33077639142b482bb2596462a0f0c681224631b404e40278baa13ac8f0911f031e04f401387af06c607841ee8735095a15821eecb3b1c5104b612f8051025a21d21eace011b223a5208bce29022e39121dbcf1324dd0e9e3008e2886fb101c72243519fc62c6a1a5c03502ea2bf46c84337803e3972191c2c505763872136c01f1c52391401b82c504d9076600f81d8862f196429242a985f20ae486942778122030c015426d84c201541ea82f910ae216443f88cb1f06434c3248ff083e71b2c41d832283b306c41498477095a32420d8c1b11995071e16e82ae83633b4c73982651c4504567698c0481f3007c69440cb803e358a05bcd1f18123422041c6851145016e3d5871f074e0f7420b4057832a114c103402989c632e41ab401f898212fc0148057003e03e423b81b1103634c202bc01f019602dc02a805703a600a46958d1f10aa12348ac401f897e0454014805b0106032c05b8055003e203407c81b104fe30f4698860115ca0fd454181d8822b12fc014805b010602dc065811500aa015c40680f91a6218041298d1f1a6a170c8ac405b897e03e4014805b03623f3469841b1805234c401481f3200a032c05b805500ae00a430986dd06961384217405b803e203407c802908ee34c402d8115805207cc28e80cb016e43e41a840cb8052007c69940b7805233c425f81c7003e015c0e980f9005234c46998d2d00e6347c37280b70c02032c1368d2b19260aa420587c1000e235446d8d151e26248c17d8f05143e0adc8308d34819703e43008029003e34cc68f86e500ae16e4406847704a60c5c46d84c90922016c64940b78052007c699805703a601cc68f86e50b7230f4047880d01f207cc69784c9022a236c6498923007e01648ec8d15016e08546be82d90d0e33dc01586a7098a33fc1f280ca80b7129c300828500b61eec1778a0301fe084c0d88b4306fa1a143418cb3114618c426c857f0a7619ea0f4c7bb2479071e25f802919e2071c0f486330ac6162400f805703a6203407c80291a6209dc9788d3310aa34ac208842f091a1b9417d84c911b6237440e887d05de00848308cf71a6a047c22691e3068e07c40cf825b02da139441e42d789da3bc20f4c4bf005207cc2c4801f00ae074c0e3851d1a6634c467888550dba01cc264917303d109de0e980731a6507a6699842f23b2347a0e3c029003e203467885c70ac6023c698843511560d5c65c81e90303138c7c240e998aa45ec0c091cc803f108c01480f904ee03e4014801f0de603a417288631a6903a600f86f706a1007e02b848f01d2015427080291a5a015c0e980e9014e123c319880d01f211dc2b183b5076e25f40e383b5003e158c34080ff0bfa12a42b585c70a6624e445140e981f200a40748277a5e2131a074c80d01f200a40748b1f18f618142fe87a70a3d09262b2908c81d303e40748029029233c459983bb0ace06de3dd819b05de0dec20b841908620f9a0a4c681022702442b4835681d300a428b802900ae123c074811319e20eec2b48cf707f633fa089c0291a5903fe177926881d30ed400786f7132902de61e83371a29015e25f80b701fe015c12680f90052044c0748d3100da03fc891805708ee093407c80290d020b944318ae5163e31ec69a8d2f095a) (ReplayFast.packedGroup 6 0x7ec6644247866a2e0a117c659095a2df20a4cb95172e18ec5c940c7807e0a041178149239d017601f8085018e0172121c7570f2a1c7c26a84d10ab908fe5cc8b97172a1fd475f8ec10dee39a2096ce5f0b623982002c12d000908f639a8f3b0479027604e8d671c0a06846f2409d813a353c0d18d4a83e70cec73441c796d62dfc1988339170906fe5d58baf0fc22eb2071c0e3002246f20d6cc17035a30744018bf4835b1ff43fd87f517e506a63ad8710827717ac5c6412f882e10541de8ca6822f012c7fd400593e20012013c06525de448200bc06523d24482002c0171c52005c0138e85000a1a0430f883b1a3a303c00b80270d5e045c979928d0f7643fc35282dd03e60e5c123823f0c4e093c097866d0c9625d44b2899513220dcc4cc863f0ea225846b18de30772243c0d48426822f001430f808f00ca090c7a783b50731001600b8d29000a4a34149801703624bcc6658de31cba0b1408b8d6316d2259402582dd076a391480482111285045e00b92f31bc631a463687bb000a023c1dd83b50aca045c96581711b6238048f084b1210a411450887d306fe13b47c84117802e4a3472e82c5000a332c74b81b1006e1a0408b8853110604ec2f692570456391410781c682e706fc5554017802e0c1a09dc68107c1045676984de81c322fc1a44017802e001448e4017835a13044068681022a18cc60782430c3e347441d812f002e192c495848909160dcc946809305ee00cc01386810d5e07cc4c8896112ea091c12787510c322594487825f04c64b6c0708cee822b13040b981150276130497980331a5e0994678921b19fd045600284c120ee0454697829309be347a0dfc2f71f8105ce24e8d2e82771304002928d052604544b2852e825f1a048008357071626ec23a4129809642b2002d03b037e05cc002808f076a04bc09d8fc5025201f46f18e951cba38a474b8171034600dc16282610132214c425881d11063bb48d3815b1d3a002454b8474837f04a4694413b82e600140948e0118d204ea0b9c173025340ec09483068277023c7068567025e3b5c02c91bb0642256467a8143037e04ea094d03b098204a2125d29f016904ee706856703fe0f9c09d4129800a023c1da81ad1f8a34bc1258005025206b40478e0d1a5a16e467f856700fa347c76b8fc5101a016413684a30c4a120c31388a309e204fc67b8dcb02820a441df8f9084db098437b8d2d0b721a046958499237e236c469881d105e0f5a125c005049633e4681424b835a04a4002880d1a063b5c02c808f23760c844ac8cf5036a050c70685670aca0f9c09d850b037f128c31285d50112228c1e68560827738342b2868120560eb459586a50e8e11749254129825e001681d8004801f34e469b875f1a75001600281bf1f8a04a40078e96825304ec0df92f3000a378c0b88d28801f0014094800f1c5104a60028d62801f06fc0948395076a04ec0028fc5251a003c1308e4512ca0be42e7896c8253001471480051ac606fc9798005251a378c6948e951cba250416281288277001409d8e00840b128c2414005a076130467884c1037e3f1469781bf000a0e5412592f30b12342467f820503424a3468f80b70dee098417c8f7c800b06fc7e28d2f037e017c002848b090613c424c824b25e633fc6968d2b0b7204fc1364005849606fc9798fc5251a347c0028cff1a5a1314136c20719ed092e260813b1a05081e02f886883db130467841e1807a09da0e8d25f1482208a0dfc173207606b20b9c0271d0904ee2958681037e3f1409d86250f760784385860b0d4904ee0e881bf1f8a017c979928d02e603ac7148d631a523a5c6f18e9d1cba402437a8261058a409c9678f7d1b62391417b813905ba0ff409d912c83a3130467881bf101a3f140f084c103a107860ca85d50946189496691a483a34a3407592f3000905ce3dd819501d64bcc23a85d708ca407c413882b0c1630a43e6902b03a2081a002cd2b1a5a34246978cff1a3e16c424c81ab04c21bdc26488d511b6234c438881d1dde05cc67d8b1b1a2a0bdc00282dd054e057a0ecc4990aa906fe0138e85035b009c80d41738572433a058c85f0161052602e80c9005504ce3af84f3180104be2b483ba804f4a3401341299096045a045c1330115045e04c80371c510426302871e81f302f47ce4027804e27c407c40cb85e643fa04ec1a709fd009e23b8337021204a404e8027019615a40be81ad19da143c266801f08ee12a47498e951d2e3a7427984930dea2ffa065c117019604a404e8027099a04ba082c60101fd009e08b801f1ac611dc01381090252027401f8145099a05243408113020905260c792070a460de2082c09d02520cdc00f868102e606fc082814882e72b3c6f181731b6105267298dd5207a367a082c2d90a8d027608b801f1ac6009c19b8109022e04a404e810508ee04bc2b4817d035a143c0a4412f803e3a4c6f182e31d2a01541a84105803e3a547148e931ac613cc02a837d22463a4c74a8c6d0d0206fc0978db1007a04e40c792831f263a742d981d91bc615a476a8d8507ca1c7c41b810483b3358c74a9009163643d42ca412f825e0e4c6f1412fa012409a04ec129022e042419b801f013a3a546b18e9704da06341c98db11bc64b2c097409d804e04240a285d50d02129c8ff9123013906fe15b90fe8253)) (q (ReplayFast.packedGroup 6 0x36ca009c2af06fa403c0a880431d3a332c70090c91c520cdc019825f0486378c0098e4506aa1b5c1cb8e93152a048c7429097069a122c17b807903ba3a0a1cbc7b30ba611ac18b8445020236c21aace011bc6004c72290c91c52097c0ce8c6d2246088c1aa8e9b05ee0d3474283f71d26021c2e9902d23490d36032861f1292122436784432381004e8648e29058e067483782db002601041538db114a205bc5e64243a19238a401987b3033a15a483390c12466455c0438e451d262a5474282430dae187c2448c891355090e12f822306aa3a6c17b861f129232242444043947a0e5c700834d1b62215c021887104850e5e3788043072d054625f815080d70e1c0c982db00d610f47fc4151a01e064c1be8e9d219628f419b807f02a10b561bd8059011e00fc10a82d506ea00ac83691ec802b00fc00a43999dae319a1cbc1c9013a2d9a1c5c0c3242603a21bed0ed201d0d2e864900e8487253c6f141f7925e403a0a4c61f0d1a0d2a069c7b30a9613ac0fb92d901a6090a021cf3d00863cf40c3801101463e6c53592c106fa0e8414792b707d644440a4437d839e3f44915837c87030a14955437d887e05221bccdf71c360fcc723432386463f146b643739dde3d921b2c68d063a29b219bc29302aa0cda1b1c16f13610d4600f8d26866f3a5c71486eb066d0d366658d63227238021a5d1c707090cee13085f123e5088641582211051040608e81008673175c0ca8465020e3f1c91c820c848710f420941078bae1ecc08341cb99b6338c0e58eb884670194822912102c214c452785e1048608ca19bc5f117bd0a8e2b9848883bf077c4fe4209824616d429640f99e26084429480f9054505462eb819508ca1ecc104820d10560f3c0a84335823e36fc66f4333894a3bd2157c2af1d5104d625081350a022a32191c03b094a1942121c3810a6220843c9824306ad0c5e2e9901c855f12fc74a41e9873a05420d6c1db224606b400787df18e607a20edc1ad1d2a06b415741bf8f760ba48c9919908e106b60ed81bf035a001472e844d1d361b8c3ef87bf23e90a462788611090d076e0df81ad0fbe003c2dd80051d361efc636912305d2464c14086850d0636c450d8de322c6281c45185da837f06b40078e00835b27c400781db065e1be40028a89089a06fc00f87df026e1efc0d685db09820a42175ca2f0b2508be9518356837f16dc3ef80051746176c5c489ad23de38643dd81bf175e2d9c29d8591174107a61758c84835b16dc3ef81ac83b708bc260800f101a1f7c0f48d1f18c6076c175c5db047f032c0ce82f31f3e4afa0f4c005001e16dc26081e90f7e08bc3ef823f03b601cc2ed82911e6e003451b42918f7e16dc6938237004e1324308848b0d72411448f84f111dd08fe002800f0b6e13040f487bf045e20343ef823f05d641cc60d85db05d6032c7dc9195033a4afc3428683001a07342a2801f1146120c633423f8f7e33c468181a725a2230c68a422f8982003c00286e103d334cc7058e671fda0bac66a8fa31b76302c7d98dea83b716dc5d141ad98360c5c3ed843d23de1f5427a8449071a110c5f787070f0606b43be8bd10a26068c0ed83d9003e2ef445c85430a9e239c60984f71821003e0078e95001e13048628d2c801f1f7c14887bf045e08fc3718005218a1eec0ca92d10646310461f8d1705f608c468582ef03d20d3487f92bf221e17f4302868511461de40078c2a864700141998e4505de0aec19143339c52391417d8230866306e44a4423f845e08fa11bc6e10b6e1efc845422f846e1f7c002822f0fb6441c0dc8949003e431480d422f845e0a42191d07317d50a460028e9b000a431409b423785223a548628236846308c4539423786460cc437187bf05221f7c8918d291ac60174714823725a23912198c291047f08fc72e43238522001474d4321864e2e12171c2fd009642d2148d0c505220abe2608d2c8523001409b8291055e13041718cf0862f306c8f78bf085c70bf42db86e109821efc50f891b123e3c4c47a8a7324ce165c68a89d519fd0abe11f87f085231f7c406805d060d091e0ca85d5052108fe00287df0f76464c0ca82e908c246648cd85831f0e04ec2ea8d00846f0bfc6478231924a1af2117c6e1229507e651481f3a1ea499a02ec7bb069a01720e3c01f1cb505265b5814925c6091a0a4cb8906662e12063c3af1b9d0176177919921ca071c02e870d0eaa1d5c87f819524e2078c2c185d50e1e07cc0db82011d6d01760e390e505de1ab430285fd2332001487f819524e241cc25d8cb90d0a160c451900b095207cc22984610292031c02e41f385de1ab425480050c52106409d82370c7a4bc42608eca82931ab400286290c0a1964256822f17322e540f98b87250a47bc11f81491736007c76441f38ffa07ca0e3c2ef2332071c96681a900be12c40ca9112838f0bbc35686052332001487f819524e20a040f19073097632e4342858309a6402c8b68327038e117422981f921e636d41f38231082d071e20c813b046e071c73440e99dc603a2140ceff050109de2508276847b299c11e41cb8922072a0e6c75b039901de24a807680c70e5c03142a78d1a0aba14bc4eb24450a4625085348503066c61142798942187213bcff51e9509b681f83c884c711b47ec4077806201da127c6e30d7d018e1d0806283f7) (ReplayFast.packedGroup 6 0x399c0f891231cbe126c1178e61025a43146fd8123060a398c1198dd70ad20b2c0c38a070bb609dc4a491ad14d610e4008839e84ef061c2b487af0b0a281c0328c89208a1224331823f85e64182119cc0b089d08be0148e5f0936089c73381f1133a37ec09185bf2246318c1828e63027a0d7a113c1f10052448c63184bf1cca08fc25f8e651ab6012c7338e5f0936089c1ca868705be04b47d18da322ba008c15a8914844f356c2ee90af089d07d613c827683e300a43f841d9811e158c8bc83a9130900a67f480291239070e1e88f7281f30b0407c40299fd200a20c6c5b91fd5011e0d08dd11e4500a62608029000a196a014d123005213040234181832a1522088c08f0ac610d4113811104e20d5c65c81c503021f5a09ec065011e0ecc28180b3a3f24112023cc3d1a6602cc6818073201e349c69880471a5e127436e813d1a5a16e426482371a6a06340dfc5d3037d0636697849d1a0634cc36e8d2d0b72132446b80231a5612c4091850717761e940a680451a1104f661e808f0ac6005c13883570d0615cc2f38949027a171c27e88a31f0a0e8a09ecd2f093a340c69588550962054c0918bce808f34cc059900f1a6201cc6938c3d011e04f40ed8d35008e051e25082d104a613a411940479a6602cc8078d31027a076c69a87af1db201cc69383bb187a0ba48ca8463050217e40238cfd245a19b40fa8822827b340c8078d3100e6349c61e808f0ac644dc1ab8d2b10aa126c091813d0dc234d42e48f8505ae05345dc91950cda28ca09ec0731a4e44dc8078d3100ca30f404782e9232a0a041d9814d0a0647e45dd40b39a6630f40c68d2f0dba12fc69881c31a5a07642ea80b319fe051c693813d00a2288c67b88c9006202fc005820f251e34540bb852903e1051e2ea90eb028e22820f8cd351a2234220eccd33031a34bc36e81c31a5a127469584b103b2349c858861312321ef453d8d3505ee175c2368fc283b343ac890904507220e3c78041c3a0c6261469387bd2161063661e865b080a11841748195232a1eec14484190502329a014d123098200a2088c5c7218502ae2eb8f9308da4382033c461038500a66788c3d1a66012c0888d0300ce34bc24e86dd09c234b42b180ab097e075c2648d311a6a21547c28435132a00a2055c04b11a6235c777802301563c8c6b0834e80cf340c00f8d27009630f425f8d310776345457882ff10ae216442d8eef1e26008c43d88d3031a34ac0338cf724f600c408e8d0900e23cfc108825b056e0a941ae83d10f7646540df8445025e16bc0b681f080cf128461e84eb164a04ac69a806703b5063624d8c15136600cc69a8d090f5e3b62088c01f1a4e33c40258d33187a196c0ec8d2b0baa08bc697849d0dba063467b8031056234241a68d11015a34d477788d30222463469642b19a661b7424e801f1a4e012c1328f1d158620fc011819f1dde235c11380ad15e2132469682f71a2a16dc16982b11a6a10f48ba422f987a3eac13c82e083b3126c1178d2f03b205b40be818f19fe33dc05f803102424714844842e83b3012c1de90ad1a120d3417280ad23ee3bbc69a88d303b10ef641f80231dde235c57881d91a2a34d416991f6845f126c1178cf702420eec01890891a290eee1ca82d30d0e076c1dccc9f1a6908be61e818f1f2634d40ed85bd0dc2158c2e59161161608ba182c6dd20a21e92087d0df1f9e0c1408741c3859e070a1dac43d221e1ec420a41cf8b0a06a4508410f821e073a1d3cb37004a3f921cfd1e500ca3b5c0478325071e09641cf43a1a55e357a1cfc48908560f0a1cbc2e90f62106470b882286fb130c65543678d0e0fa210dc79904350d86032850109fa092a1aac2c11e7d040e21684b7020504a66b581291d590d3617b82ff086d0b860d68d3484ff34341708ed90c0209fc7d7421b8f360d5a10cd03f05ba1a1c21283df0566009410c821b065645941cf838d087e15c43db92890d550cde3ef809e83ef09842f88039249d020601f91cf0101056e0d580bf24ce21dc0ad41f3a48e23da0a2c1f319f5003e0a281f701d6003a157c68705ba3522121c75f0be230920fbc92f03ed08162ee832083ef07dc80a892f20210516497814501d6081480a84bf040b24bc80880eb028b24bc1578d1f066e0abc0a2809f000a08144068d35187a34cc6968d2b1f26175c3d786e50b6205b40c7817d19ee33fc05f834d0486349c279855318250d3689f8cf0866f0abc19c8d34855f1304102424380b2129476b920884131b9437b8eae840b027c10491231d3a31b4102420986723a72102c1951f2505162d68145013d07762608350828b051400285d9070e11940ca8567246e4a1a0b0cd5d0356376204fc013013e39920a8c03b06cd046602f8204813f004c03fc4bf1cb901ae7e38161020d004e15780131d6a3a6482a819d00d6382403f8de9013e034e020803b1b72302c669407f9d32007c74690c91c621ecc2b49157010e136c751807f0dca1bdc0a88eb31d5a334c829861f0066097c091908700f235ac422806511da1224278820880ff42740ee406ba19238c43d9819d1d320d8449785d71f8e1194083838719a601fc413873b0aca04640358e8d1c9a034c895851b09dd07761f98cd280ff334c74c9053093a01fc75641518dca1bdc7598fc51d59010e08e8042802712fc00940438246)))) (q (q (q (ReplayFast.packedGroup 6 0xc8204dc01b0136334a05ac2110572429a04dc0b300362034050800519aa00a405a8cbd05f6026c66786e5196a29cc15c929d0462224c44686110f7a1efc46d88992242335c24587af0052001466a86e5068a132422285af104d02d604d8ccf000a3b5c047802905360b7c86282cb07e214549598caf0ad215941d98af5194632b466891210916131204dd0c9000a33540148395197a0bec8318caf065e32d404d8a730572335c446889923a502ce48e801b8166432400d406b8916425a013ce9f0b72380a00dd01500520cbc013801b000a04dc3728204804f006c4069015000a04dc05a80d3000a00a419780d501c60384260806b1a5e340c6968267209616e47e08fdb1a560e840138b7281c31274802406b80520bec03284c11a5e34b4133806b11b608dc40e89231a6a0d1c8d4869f088a18443de912109121ec425885390a7d01ae2608d2d099204442d8806b1a55035607080b5800a04dc069800500520cbc05a80e301aa482c8a684a102a613046958d0302462d5206ac2fb000a035441284a10c22039482284f1098234b469a85b721ed044626084c908f634b206ac11109360352088c4c11a5634b42d884c9046e34d42eb8ba281cb176409a40b5800a01940538029065e44dc07280b51fb645342448153098216741518d0310aa2d4a072ced700520cbc0e640d3800a0a3401440b3803600a440680b301a603947268e311ad644ac17c82b904be012c893905320be434c79f8129088a1be413c8eb323ae3ad2072c0e5000a38cc01486e5065e0812086c1931f250396014810d0dca03941118d571c961274958410d865e00142ee8d6d1c9e012c88040e58052097c19780050bba1b941118d5718ba012c05692b121b2216424d82b70046391c7d192631b3a04741238df681a7034c002901481a70c1c12f8c09026e1b9486c82828167006c014880d065e02cc14980d3041a00a4769811101ca38bc716849d218a37cc2dc810d11ae008c03c811d22523652072c029000a3b4c0728eaf1d5612748628e0b0b72043446b91290046467c6dd40e58052001410482231c96392424e90c51bee16e40728304822300a400282091da63b5c83181151be6412c0888e2a822b418c00282091da63b5c08a8e0b209604447524115a0c600141048ed7044604441bc40e5823a44a46ce40d380520cbc05982931da6006c0698d311c3e0bd475686f717a5034e0148005060e082406940e18052001419780e48167006c0148477101a0cbc3198115016631e463e8e4d1c620ae412f812d04f2051c00982231d66187c84b848b01c20fbc2258447009e013445a890f0c322ea2096c02904be006c72682b9014e418c89b82b103ce382475186f90dca048c75a8eb300f21f2c30f8841076e1b3a08ac01b202a00a40028137060e1b9411180e389823452069c4c11a2a088c699401b80362694096802901a63ab419782930229034e096801b01a6269471840d381a604b46b58029065e07d413c8ea900261f7c0a480e31d6507d600d8029025a034c12f80331ad631fc40681f50ac6414c1c286d91d65034e00d89a500520cbc0698293025a083608a8eac81a7029c096801b00520b6c8608fdd20de382471882b31bd2034c12f8eb31d521b940f3d063226e38248258ea2825b27c400d40e38f7e0b8a00dd015056a04b4014832f014e012c0028093041213046998d2f1e1a0bf424e82672542217442c92b122b21b6415b881d004634242d7802d0062006c1a38079042a2914063802b19ee11140f3811b01c60834681412d800a0ad44068029065e13046788c3d00ca3f048a1831503c615a41108069096212240968360856b00a415a9015101a1a1c002804b05ba0e542608d33187a34b478682c110b6126c47a8d2b0726327c1238cff1a6a2efc68142c1800a34cc0258f0d10b2008c3438ffd22b234242db82d907710ad680a81ed1dae09b2159c3651ad5051e1978ea90b6e004a09ac135028d0ac682991371ad50a8e67891371a550a3637281368513061c7f34279865e1be4009427786d204fa12cc2ff1b0e08443d6424983122b72110ced722423f6c034c2dd07fa09b49598af480371a1c00d80690566351c89641479dae188c3b8845915f2088419840cb811a158c1ab868304e2064c2e58ced074622ac0a340b3a192067417987bb01961ab495f86830e8a02cc305409b800a026a072cfdb002d02ce0328ed7011e0ecc26780b281371ebc76b84791ef23e14341809b0d5a04f485d409b80ca3b5c047809b1f8223fc8a6914300c203941c7836e84670ff40f18691049108be265850a844f070447f40f1832a0ba43dd919b114203c421041d185d20ed43d881d124e5017676c87af00b907c63d78366839b261440c8563011e0d5c3418271072a00147e08503088232e43eb8d5f064a3e1412c873b039a19dc00b419980ca13f489b82a31291020e3d790610ba61aa48cc8bd90afe178c041412d832a3b5c2a441278eae049a014c12d0052330a096c029025a001425e41478a063d42096c02903e204b425f853c825b00a40e380291c42089c73381f1011a318c89184bf1cca04b408881990dc21b7473481471cc506668918c630222398473390c51bf616e41178e63093a0c14264811d046e368c7348199051908be8918c63011a128482284fb07660d7a096c2270052) (ReplayFast.packedGroup 6 0x4234109914c81a7052440682328163006c0a4903b00ce0cbc056801f0036003c3728053029200146848cf1187a215469781bd1a4e02d402c88d31a2a20bc1ca81e31a5a15a467f806923d502b600d800f00a605240028d4f1a060384949909d0965019e03381370fe10286049821501be222a033c01b00fa014c0a48fed03d9014e260814900a602c40a480051a661304033408b81420522033c14900a6028400d805300ce0ccc1a8406780ce13040794067815a022c033801b1cc604543728f5b0946034c75340f3815a022c03386dd02cd02c617880b0815b130400d8053029202b469782f1214102b605680b10dba022c03380a7029200140b180e7872a0812058d0a1003502b636e808b00ce074c0298149056e0bc416c8d1f037a0a7468a408b89820524029801b1fda09f401f83510116180476c84a5070219fc93592731b11022e00d81491fda019c1a88c3d00a60d34406808b015a3d6c69681a7015e21744918a1f1a2234d2056c01b02923fb4697808b00ce0d44029834d03a606f446a88d31e263bbc05680af000e067c0d081a719fe34b42b7801b02923fb461e82e504fa0e545648d15054a0f44079816b0c0a2d0a033c4c10036039c033824d0292014c050801b04fa001419e803f1df6451c0a48053003609f417289df25e22a442458049101a0d3461e8d271432175485f907f11a2067c05840678036019c073c00f00a605240508d0280cf019c0a4805305ca006c002833d047a039c02f8a771fda340c6958d2f1a6a070c0ac875f1a5a07f410087bf076a2ec2073c14902a6006a033c01b00a6052413e925e80a7130409784c100ce014c372814680cf006c0a48fed00a61b8436e8067101a342461e8d35037e34bc0738d3480a71304029812f8292001400d903b1a65014e260812f00a6019c0b3c149003640ec00d83511eb6128c0e641478292006c81d8d1e825f130402980670292006c097814702ce12940c6903b0399009e0e985bf004d073668f80d31a59063600d805f094a052402980a7000a0e542ee84850c2240ec05bc0b703b9059e0a4801b02ce40ec697416782ce052400d903b02c7074c68f81bd02c634b20b3c1d3026e059c0de8d2e828f007c0a4801b2076349a097c149003640ec684405380a60524002827b0035014e260801b02923fb4033835100a63d6c0ed8d2d1a6a16e48ee40538292019c00d8fed1a12014c1a884a500be30f440680e71a6a06b41ca926b090a3454281861105fe077415b92770bfe32e48c940e7803605247f68d2b06a2129402f8c3d101a1ebc0a381f11a5a34540d38a8b056e327c83086830bfe49ac09482811e8a073a029c1cd003605247f680e71a6a170c697835100be30dc61d832f0d263d6c2518d2d034e1efc09781d7031a23c447b88fb10fe248c47c885f143e1ae40298d9106020c0c32286390c82001c000822d0456202c1d58389112e361c166412f91b6234c491882f025d073600d81491fda039c69a8d2f03a600140de81670bb605a4696416791a63bbc46a8f1302920e5468a82ff0422361c152819f03420f4467f81891f91039e00d81491fda34bc00d81491fda0d440e981f11a2a059c0de8f5b01ce34b415b9168837b21549458d2a82cf006c0a48fed03e2345417f88db11a6248c77786bd1b0e1ef40cf81a7130234b2073c149101a020a033c4c100ce039c0a480051c16019c073801b0292340c7f686e51bf5039e0a4801b001e49e40a4801b001e3fb4045c149000a34cc36e8d2e80cf0524033903b0035019e0458d030036019c0a49279001d019e00d8149001e3fb40028d330036003c920801b0292003c7f68d2d1a1200140338d1505fe08441748461032a1eec20a81d107a234d422f82a480cf006c0a4800f1fda34ac69685b1187a1a1c16981f11a6a06541fe87bb00ce466c67f874724ce07cc073408b82ce0734045801b00be1294242861102920e540a480050036382c6f98d031bee3fb494e8dfa8117006c02f84a5090a188c0d4880d001e0a2c0458455037a0d6c220922483bb05240028d091a2a2fa469941cd838605241ca8149000a006c7058df31a06381c6fb8fed016a37ea0e1c0eb0291059e126801b0292003c0a9cfed06a1016e1bd8c550336016a0a4c4bf026e40520a3c48508ae120a09bd0ed003504d6048838a821b15a4086412f8d720a442cc412d90fe0cea094c189033633fc4e88cf6822b007c7454111961e06240e081c302cd04360c3858281df0e7488140e5834248a2071c2cf07b60c22070c27301dd03563d785d70afd034e2dc801b1eca069c17e885d10b6248c47a86bb114a165205ac2610169026e0858a53213100a6346831d0d960954153401b897e007c00d8cc90036007c746801f00360014747809b003600a400f80d30142389a069c6e5003e088c721868705be3e8c6d784791d123f741268c0b1f66378204dc1dd0037006c04d8cd2816715cc1ab409b8136006c40680b3014200a40028cd5193232d40698ccf01aa334413080e1016a32f2070c029000a335417e829b0d0e0b7c28a86a7194606743dd83ff025e33ec0d580bf07a22eca06ac029000a335437282fd1866035465e82b904622a2c3df81a719ae043465740d58052001466a82fd05361a1c16f8c9f19ae16dc0a283fe81a700a40028cd50dca326417e832f072a)) (q (ReplayFast.packedGroup 6 0x73c10c801a816b04a409782c5016a2da416e8162814b06c414980a516ea127c36c86d31cc90276000812d02c202741248513003a00dc0f681dd00963ba424f82651e3a07f4561883f033e0e5477781f51e2206ac17b83a7037d02760b08001025a144c00e809d02ce0634774815301d60e4c0b58ca9039902760b08001025a144c00e86af013a04dc0a68ee904ca04845a58151052a0e540f887db0466071c3df8b56813b00dc0698ee9093e09940908ac325f2067c17b80eb04e601a408181c28003050c0ea800f1c0e144c00e8dfb05fa1b7c13089ff016a00047be8df71c120e540f18569013907560078df28287050c0b087bb22c60ba48ca87451a09050e289801d02c24a9c17487bb08c20654075919b082a4b0c0ea82030286329c8ca41d583aa10ec65383fd07cd056e109802702b6070a0b0c513014740c400e4043803a014c8768042808f05bc023406f8066012c12f8b8e808f048c794804710c1010e0b08a3d030e074c357814d008608b479e80a300223e6c0378b4f256e0942116c1871f7243040088a6b1f36067c1e8812d04b201a20b0ca3d008608240698161038621840b780478a42011a021c04304f607b20c9d03920e21abc09680690dae02b494e8d210c22007c25290aa827b432409e41618412070c79480d2827b3fa48768293036212c45b780c797ce2f82060c1a71eca37348a0402d85fa3c3c79592948003098436f82c7005a00047ff402d84c20bf436f82c70059028624990be8103017c01f88c51afa291416c80c10872031c050808081e71eec2318f79076a0e5a065d0bf11ca3d4a00ec0b7003a03cc0298283041a24bc9898d41027a02b417e8a8f10ba248c0c986af0402448c7c980cb004e0584109413d832635146a0892f0d5e0954618812f02523e4c06582fd027a08c41164283925e414c10680671fd202b40a78145a19204b2079c0f300a501de03b904081e7062c10680670326432c05892b1022a03cc0a242318dc61efc11884f902c501de468884900ed05863718a1e8037006c0b041cb8036072a13dc01b066906c600d81b084a3006c128427980362a7a139c01b201109c600d8ecc84db006c7644255803630d2129c01b1c25093600d8c4a8493006c6e14247803638da11bc01b1d7508d600d8e568467006c707422d80363382115c01b18d5088600d8e988427006c74a420d8036358a104c01b1b61081600d8e928403006c63641fd8036367a0fac01b1b8107ce00d8dc483db006c65241e78036371a0efc01b1899077600d8d8c83b7006c6d341d780363a6a0e8c01b1d9d073e00d8e70839b006c6f741c7803638520e1c01b1bc506fe00d8d7e837b006c6ec418d8036338a0b5c01b1d89059e00d8e1082c7006c65f4159803639420a9c01b1ca9054600d8df88293006c75e4147803636f20a2c01b1c6904f600d8ce6826f006c658412f80363312096c01b1c5104a600d8cb6822f006c6fa41158036365a079c04b03be2a3a070c5b30289007605b801d01bf062c029401d8036014c4978fe9003a39cc6e18d751d86338c547804b10b2008c5f089fc803b432400d8d63003624bc976801c81a7006c66540a58036331465b8ce5058e029200ec01b125e3fa40d88193003a034c03380df0db24ac40188d9681bf006c35791231b4e39bc0658121006239c412e8117033e058417b82511fca009494d40d3803624bc0d8829309620382052c01b198a329465b8ce505fa1b7c01c802d9ffe0d0c003812d1135007600d86af095e072c0168d45014a0c9c1288bed01be0072016c01b052606c4069802d193635c46ba86371aa900b600d81b1052600b47398ce3256238ba016c01b01c203cc89e802d1e4e1b6473540d380361abc06940f38036331487c8cd881c3006c5ed80df8da61b7c73a40d3864e09445ea40b780363802058cfe9015b006c72e408b80363a5a034c01b1c89019e00d892f1995014e00d8d28804f006c74e401f9d0a006e260801f004e019c0298149000a006c69983231d1d009e260801b029240ec00d8069065e003c3728067004e129c0298149101a0014678824d187a023c11a801f1a5a349c2dc926b224213c427d86110766094c69a87bf05d501a606980278036052481d80690116009c00d80df00fa019c0a48d2d1a3e1b9400f8d27094a49ac89084f10c2202b468a82fb235202dc48f803f070223d452791af22c633fa056c067187a09b40a4408b8292006c06f807d001e023c033880d000a03841ca8271187a347c68a86e505f6007c69384a524d604f489085030c2202dc01f828505de41d2034c01b01be01f40564067898204bc26080670292006c06980df003e01a4045929302a2045471380b51c8501a603380d30162037c126801f0dca052400d8d271eb6128c6969045224216e427885010c2201a468a91a9123e23d48d78cff0f7615a41244069803e0e640a4800500d1037e0298149003640ec67840d38036034c03e8d1f02a2071a069c0530292006c6ad8fed19e102c6029801b001e24bc1d240678982019a056c00f0499019e058808b0162019c19780ad003e052400d800f0dca014c6788c3d10aa34ac69781bd1a4e016446d88d3124620bc0698d152352184424484f101be34b42158129235e33fc2b49163140e059426790e881bf0524177808f0036203400282710a06) (ReplayFast.packedGroup 6 0x27c0338075203201fc09682090242004c034868d08f101fe7f4807e813f432480c40918dde027a03ac0a9012240640338fe902c6012c0538213015a070c1398027145216cc42c885b08fa008c47a801f0b2a187c2788481091601d40a240c1803e2e9c10440a9a03243040338fe902c6012c86480ad00d204b4013825f0dde0aa2048c51300ce01b406384b120323fa48648155052606c45eb8081811617c40964067a032019c008405d858e084494b913b1ec1004605b805d000a0042037c56901220d5c16b812a8023000400881d68027012c00940478a121a84941401384be449c9314011a03228f410482212032020403780130ac60e1402380d300d2061c79e82890022067c7cd83d10151004e2898081029a047c03780130dde2d52040c22101ae122c0378513201e0234040856306e20e140608563070a01a415e826f01dd03067e290ab011601a4361902905f22e12040c06f201e00ec060806f065e144c109801f0b6a13cc09f81630386176c04040c19f8a030206bc06f01ce3f1406b8563070a007c0348241057a03be00f8069004e0be46a640d79f8a035a073c06f201e03042b18385011601a417c814501c30af40fb40d784263db400f40c18076047c109808b0b6a40a406083e3038503060d3856921b60e1415b806905f23df413081448103061c86d810d1f5a1d041fc921509dd01be01080ac80bb00040eb404781a6082402381c280433fa480c401d898609c2000c001016e0174069806f044240ec03782210042082400e80ad00ba034c35780a700a605d4040808b0dbe03040738212810305d401a80ad0102007c07e8acf0147070c1c9806881030ccc09680ab058a0e5404c821306e6212a037c5130986014c09e84c300a6017406990c90325010e16b83568043010c894804300de0bf402e801d00021abc05380d32246080402980a30042022c907801f01020c9c03482bb05de2dda051c12d01560b1491082dd033649f40e1409d81ae25b2021c513014e406404a804280df00740564043a192010a02ec001016e048c00e805d015a014c037814480bb000405b802f003a029c091805d25f2097417e8251033e068486f81bc80bb048c036801d014e000404a86af0a2602b406382fd203201bc0968021029a08245a78175064e376c05140218c02448c010401d80ba034c070801d013a048c07782ff09864be424f808b24f60882077c06901c2007404e8123025e127c97c82f7026d039611a8ee9048d028e1ca82128143043c185405d81c2007402e8fcd0285017600e9021014600fc050816700be029c00e805d205e027435785130402063407780270ebe03940b88175038604d410440e5804e17041728513047a08041408209023e03940e1818916bd03960d08f1501c903be3dd805f05ca0cbc0d7827d007e35dc939925301e60a0430285fd065a03bc7e581890efe122494880cd024d059e13a801c8143007402e902f031a02820a1c05d205d04ee82381c2825f022c100805d02ce0882092c095201d03f60ba8ac081c3028c00e809d015704b403480371c7a323c15f819f0342224c0e1885312ba02640ba82088147028c1ca81f10002144c2ed809d0426050c01340a3a0620072050c0fd0141027600e8001254d0176261801d803a203c029401d814e144c02140018276074c0538513003a0004051812f0426080489180d3005e063478888591196410400f805d015a02ac045809d0412063c0928f9303860384013409d83a6029c00080a3005e02ac0458601025e084c0c68f1110b2008c42e89230096448c10081211952027403881c30916096c0be8f93004e093c308867880bb074c05380d3025e084c0518001031a3c4442c88cb2082007c89182010a260b9402e80c7013a08240c791f7004e16cc0fc81250385063617b82ff02d72914034413b83a6029c2898001014604bc3579123001e0b9413e805d1f1a08f401387bb08c20654887813a8147029c28981d3014504be09780a70a26074c04a801c82d3423c10c41438fbe050a0b3cfa108e5058e0028336802b08e400a416184720b520a8c5d70a19024e534809280270cbc0094063871e018a0a1c6af02d104e617b82ff00d204de5229030825f014c094c4c301d60882055c267093e1b6204ec12125f10006289801d254e02740008513003a063c05580b5009604b42fa814f058a097c110912304023ffc7c986e3004d02ae04e80010a2600748919031031e02ac0758103835a009a04ec0010a26007404e92a70a2601b4063812d206203ac810802f04ca2b0c0cf827312ba070a04ec513003a4a9c000809d016b003c069409d8a26007409680d3031e144c09c916f01260274075818f027245bc052c1ad25cd02768108155004e088436d824281271cd489880f680030004289801d025a40c40698ee925a201a2000c513003a000400dc00f254d00060008513003a058493c92a68003144c00e8001013a006c7178249031a0484774806f1c7e024c0528687072a39f45d38ca91cda45ac6ee40a5824201bc206401b813a0004289801d003602d4651802f093e02946c98ee90c6e09946cd8da51586024c3438395209a36a42b481ab1af502d61be802f093e02942618dac814b3b4c36c401b80020274289801d006a0a4c35781b1014a02d424f86d902422b0c97c8251072a))) (q (q (ReplayFast.packedGroup 6 0x30c68785690f12080473d8068803743b4000807d0fed000e876800100fa1fdc0eb809700e24b9c17d807105761b8c00d844d068a130c44d88990442213478988b11e0a287c00182130132158c0b687bb0b09006e038800100fa006a04fd22f01b5025e876901922c601c4876800100fa003c80c8f85012e4a9c0e18171010d025e038800100fa003c95390ed00e2406415d829b0386084c0d19027010a0822043c12d160a075a038d0ed00a50156371846e80030004106404b862202b201dd2b316d20a3c1df83c5079a2de45bd809f170100b66dc8147000a1462008c03100e1002e0698213041221bc0e14001805a014c07180010ac60044025832f014206748648b6d025a0b1c0a780d3016a00ec7ad80b720de03ba000c00b000206741e98cce801700040058eab2192012c00080a1029e38b2025c0ad1fd20152000c055147a0004102804b014e015410480e3016e02b417e80970146009c0e18569010d012e02a804b2072034a025c2090096015405380a1016e44e442b887101c6253c0e1818715b204b41aa80cc814f015405880e3014e02840a7814500a9029e19780b4814702fc1b14097812e3d92050c055013b27c4110409790ba248c37182fd143d022638c87090bfa32ca038c11d01b101b62b6879306ad01760368209015a0474068405580a600b60508011206200b402e85c700e100b600581d700aa02840088207028200b41948f491b1e022c00f81c3016e40c43098f21015605c40d0885705a61a1c49b8871091605749248a9a80ab02840088207028200b4194827d0112122c045801f01960ab4034402d81c6004402a800f041202b405b820705fa007c77b8857109a00b40b88d8f038500b6053800b01c60bf404e8207003e050401e8acf00d200dc0968f1b011643e4016848b04422abc04b4037806e442a04bca45042a0ebc015825706550176069801101c6015404a8097015e3ba4261805d0baa3d240ca81df049a07f46dc81db07fa4b14593900480bb034c06790331452215c42680af014e025c02e80550392028c0ee81db02e20b148c540a38336028a057c0a7019e02bc02e801100aa04547a481c9022e066c8f8409789860884891801100aa0ba43dd8083012e47841044097a066034c0678a2910b623d40d5805d01c6015405381c916c2025c5ac819b03ba2efc0f340cf80ba070a057c055041201740e1801109d60174053920503360724051d1f1254d02160cd81b70f76306202ec0d30022038c05380850142030c275805d008a3f3c8b184c301c9028602a8208810b004402a82090baa15a427589c080e31eec14b405f8b76459a02ac0df006a0154071805f058a01c495381750132212c7778f0f04e901c606f92a700aa017c16280e300e2004406f803502ea02644258eef01a63d6c050405f810a017c096408580aa037c9538175010a007c5678068810b05d4071805500e2004406f803501a601a47ad82bb15fa028202fc0df014e015419780710022002c10a84c3254e028c069822100be00fc25182af0109028e261801f044203f4343813a814302dc7b2821280ab002c0eb805501be4a9a02ad031015a033c09680a1003e015407e80e701450286067812d00e2034c0088f5b0426069c05380df1c7a01a40508857015e0bdc3438175061a109401385bb02b502861098871129e02840e140cf80e2034c0ba8011031a033c00f805f09463d6c6e482130236069c7bb885710b621c443d894f03d606cc0e140cf80e2034c13e803f05ca06340ba800b08ee03f477b81c310b209fc465808b0532033c30990bf0cae06245e340cf9dee184c7974071a06201c4067884b1dde038c54780ac819f01c4025800b01be033c05380b7015a05d4075918b038605a415d806880e3038c038812d1dd201a426192d1044101c6038808b24f640c2038c0df016e038c09c811d009600d478892f910ba2164491802300e2195c32286ba81d706841ac8da081cf0bfc7858c8e81bf130c06f902e81c7002c0eb40df8002081407580df0baa281c0e18ca90425037e06980112482003a06bc22504a50346069812d003e097c02892628083010402940a9825a088c034409f889a0ec2005c00b00210236261807f800a088202ec9470262060a005c0052062002c06f800500ba002c02989e5015a088404880b70426069c056804120de0c5c0348921004d0176029862f0017001411084c300020814029800b224608040468479083a1a24054400b8412004404f805d201e084c018804b0baa3fa4056807f038602fc514929910ae035c1e8800b00d2083c34680d080ff448c100807e81af215c78982bd24060512066d0c100d1027e02e804b042602dc89c885710e2253c0e1809f019a403a04fc213015a058c04f8026819b061c5538ad900d203e409640a9914646da04fc11d034e44e46e681ee80bb0174069407f82263eb434586891145017602e8221201e008400f803b015a088403f8d21028901d608981890a810176818809f01a611dc0008fc504f20554102822100a60824045812d0be200ec01c8075015a098402e807fa0de01a203ac4a30c4e189403a821d131a046402f803b0056107c06640758946189c02f81a9249a038c2144067a192014a008c205000300040eb800500220882009c19125690046008901900ea004c7bd84b48027) (ReplayFast.packedGroup 6 0x5340bd8075038500ee104811d015a01fc000803b1082211403d8f1310f636647b181c305ee419c08880bb0426058c0cf81ef004d00ee104811d000201740358078806700cc87680d2806701a40eb8a73111e220415c821f04be02a47c1804914a217b4013823f0441006651e8069002e02b410f80b700a600640e181710053023404340198402448c261806f0441005e03480030402448c00080190386005c104862f212a014c261822105ae281c275830d0bb5005e00c81c3002e224c429800100fa034c05b8fe900a60afc0ba918a8033000403e80d30066000c26d80b70032082408e816f1b32219c4288fe900a60afc8c54019800602dc3178053057e014c000807d01a605c48c5885110f6023c100912309d6081426b82130ac6403c0218220802f005c104862f00a60afc4398ed4802f000403e80d30066000c26d80b71fd2014c15f81750132213c4328011017a06245894003800e014c05880b7000e014c00b821300e2082401481c32182000c00c80d3065e00048b191571f5a432411080910f3e1ecc2ed812d0152009c12f81d7089a0d240f2889d0102008c7a7805c8053000c069811d000e014c4a781a302de0404776844d10f2009c0ce87b31fe607aa00cd0c9025a0b1c04e4017800e014c00b80190c5e02b200cc03b002f001c0298017015a01040144017841202dc00180d3023a001c0298097038605bc00b819d1691005e020800700a6000c000814d002e09ac0eb40178082000400b8019226e02b4039801e812f00040e0822712ae007c03981d680e3001c51e80528083001c029804105ce02b2020c00700a60104000800700a607040c28fc907f246d200cc03b00020cbc05b800700a6000c069808f029a025c15b8071038215bc0c28fc902ca0f4400c8357161e066415582f700d20a8444782ed0046017201dc00700a600ec0004097800e014c014c00100e207042b780971021005e00380530052000400b80ad000e014c01dc17f032e00ea00bc003000208048918063002e007c03981d7062602e476f83cb078e0d4a00bc00100c6023c100912300ca005c5769077044e3dc48a1862b0c120f041e3871301ba0f9c2074061800e014a014c003000200a4056806102960f2c1e3835c8053000c0a68001005213f47fa903515d20102014c08b01a608240188001003e1964256921703ae01fc0148069057a2df204bc007033a014a042c3cb00c2052a038c00700a601060ce803b816e070c01d804080931bbc371807f03ad010600380530006034c2b1905b219246dc2c08221025a08142e4825f058e048c01386ef089a41ac44f83488077001c029800301a60804891816d02de082402091291f46158c23c90c920de08842c085850b921ee4204802701f61bbc06280a911be075a003c001007602b4024821300e202dc003816d02e227ec0e14071809204a4109405f8d260242024c5890986088402480b71f8e040a024c03b015a001c0b89163038500ee00180d3005e0254000804900be070c03880b700e605c4807801f044200ec096808515da01a2042c00102e20afc04c8853112605ca038c09520320ba40ca92be80bf04948b18220809302540eb900f00fd00f6102804900ca0c6c4f6403b8002001c05681d3000a075c039801f00960804891800324f6458c04481c3010a082401d802700be084c00b80630c5500ee00081d3000a075c039801f0402448c0018d111f0a081425882130b6a09da003c003000e0adc16282c9057604b403f822100d200de34381050d2200049598687208e075c0e980d30402448c045900d003e01949528af5211a005c24485050495001e00180d30002462c429881d024a01fc1108007004a021c03482dd065e4acc5b48293051e0f2c3198b4d023a00ea012c07f03ae088400d8343067e1b7c012808a803701fc0eb801b0441001e092807f03ae088400180d32316214c40e825f04ce04b40458025000e0d1400dc2f705f605aa003c1250442000c069825f025a099c045860100fe075c8c5884f0046214c449832f005e080489186e3004e1ebc35682d900d23c14003801b05a20812012c601089a100c013401b81a60004289831f13da07ec24580c700ca24ac9054003800600148769018802b000403e800f0c2d000e001801b002a01c40b6800122460804034803d1096130c01b8221004a04b201ec19b041206240e1800100fa003c05b8eed129e025a012c2dd25661a1c02c808f007e08541ba86910056439c04480ff0192042200ad0ed00a6006c000807d001e02dc012820902ea000c034803d0386080400a812d058a40c416e8b5a807b000c034803d012f084c2618395044100f60128209000201f400780b703ae43b40ab883d129e068c776805f098621e40138221228209a410240258036000c876800100fa003c02c808f007a47541c180970142009405e80c5016e08040298069038605c40b0812d006e212c77688850426029c07b837f13ae028a053d0ed00a6006c000807d001e02dc100800300d20584096803710a221ec08d8141040a41ac8e8802681470ddc18c80ec814300f407a80fb0236343c0008059011e00ac04b838323aa006c00190ed00fa003c05b820100a601a40e18319042a05c409682c5006e2d6c428840910f6161c23380ba812f000402c808f007a0e0c8ea800303c2)) (q (ReplayFast.packedGroup 6 0x24003800f020600143dd800d0016003c08381951f8e0e1c50285d702a248e42b3882700321f72006c465001727c40048616800f27c430b4001803a088400190d7000e000c01a81c3017e003c1098011002a00c4034822b005e04b4108825f001a007c00d80330046000417b819f00420384741808b111e22444468195110221b444c8017252e08a40af83410bde17cc1b5836d088a104c3d9802700aa20cc0eb804d009e00dc005822f048900361088007000600d40e180bf002a00c40288833111e3a0c47482f7001a00a200ec039056e11a4017801d058e0af470d401d80720adc01784691c9a0ae47184019803a015a008c011005d005601d80028017006c8f340078412000c0c59019000e003c0d69123004e063c0a840078012002c51e800708b5002e51e80150a26002a00aca3d002a0092003c0070005002e0158060800f001c007818b2032424c0814007831600648078221001e084c891818f0016034c002818b02a2075c0298027000e24640154019805e002c069812d04be11dc2568659005a022c00c80050316075c80680528033137411040178032005a008c01100bd00ee00880b4807300443584001a286000201bcf4f000100d60bc800080673f04000402f802202b2016c011052500a67968000804306d4000401d8372000200dc0650001004600d8021005200443d780a48023004401080a500510046000802d000600840088005003a448c03e815108da175c06a8263031e49d438d877309de1c547db87dd03d2082a016c021096e464a008c0010022007403e8025896200da008c033025a000403e801d005e0084002820501a6004400181d70116007c0c785a51232046c8b780268023000401780350042001400e820500fa034c008824904da3a2c05f8051208224644648eb10a5207c40a94011800200bc010801d000a081403e80d304ca00440a4807703e50046000802f00420074102869300fa034c008802d028e246419c81e68023000403e801d095e072c0178021000a081406981210b4a00440ac828703e210f485b8e9080230004014802525960084002801d040a0afc00880d7032a0ba45e54035804a070a019c02f006a00cc000801d00fa12c401b82050182034a01bc001003241148908fc111fe07fc0594035a4f60082019cc070002011401082e5000a007403e86330962141c14c8003000200840028633003a141c102807d01a6127c017818f0066011c8fb814903a2024c0994033800200840028633003a141c102807d01a6127c017818f008e47dc0498bfd21523a42017d03300510046000807d01a6127c01482bf04ca00448c5401d805202340008003003a018c03289f71dae448c0c0401d80060074019821f0baa03c200ec02f00523fdc000801d006601f4069830f0c6e08da00ec01d005100ce01081d7025a00bc00082e50052000c0079123012a01f40698083003e084c8028177004d00be1878029205e000c00780290eee0292014cfe900a50096000917f0005008e47f80008037003c0014019811e000200bc21b07cd0046427802313b9003e000801103b2023c4c2806d001d004689180170022418c29b81bb0ba216ac8344017933a0182008c1bb0ba23ec2007c7d7038a0042005c00b001d004622080b8801701f4000400983a6000e005812d00ce005c0eb800b025a000c000808f0402448c00d8009002201a415d82c3015a0884039801f24f6022400c83ad0c0a465200cc4e3099e4602008c009056e02dc00d8095002e002c0968029059200dc11040098036034c01780b7003205d48c5884f0006136c43280112266070c00480bd10a6224c01240298002012c80c40259f9e06240348f5d1f35006605b801b01a6002c09682012246082401280192316130c0b88221038602240744019841202dc00d819b000613b427384eb002e075c005812d000200a400f84ab262601cc05682bb16ba00640344029856e00040478201224600d2012c2090036034c00b800b025a000c000808f016e0804891884f004600a401282b70066007c27584e709da00d601a8215042e01a41d682c3044100d61bd80450476042c04d922d224100ce10480b70006006c069884f004600bc18f802b89d60812014c045005e08040008171038613ac01e8134804b002c096802503362d6a012c2ef2061006e00b800b025a000c05b801b041200941ce839b071a080489184ed09860884177808900b50096000807d015a04b401f805903ae08040b0806905760bec0cd81350986070c110817105de37c41928bc8803702dc005812d000640c4349803f0002016426d808f0402448c177801b00d20854348802b09a642341fe401b800201f4056801b006a05d401f82bb0132214c427881d11262194012829f04b60024107809e802f01fc005834b0259002e00080170016069401480528017005c00184db016e00a402982db21824284019822122521a1c23c800a806702b40148053002e0b6c85080d304be43040e1800309b602dc00082c7033a3e8c104800b02de04745e08085176900a681892d1002d00660b88175038648841044017843e02dc0348017015a0064104803300a605d40144033816e00641048069002e02b401c803321da034c08e825f00fe001415c8211043e000c26d82012246067401d808102aa0a4c5e28bb702de) (ReplayFast.packedGroup 0 0xc0028221000a403c0098000800b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29594 : (runProg 6 (evenMask 217) (s29594,get4 s29594 0) p29594).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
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
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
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
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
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
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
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
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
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
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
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
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 42, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 53] [24] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 53] [58] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h34 h38 h72 h94 h98 h103 h104 h110 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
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
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s29594 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3281,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z822,Z4222,Z822,Z822⟩,⟨(R u94 Z1540 94),Z5765,(R u94 Z1540 94),(R u94 Z1540 94)⟩,⟨Z2580,(R (R (R Z7445 u34 34) u98 98) u104 104),Z2580,Z2580⟩⟩,⟨⟨(R Z188 u72 72),Z3491,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1029,Z4464,Z1029,Z1029⟩,⟨(R Z1812 u103 103),(R (R Z6562 u34 34) u98 98),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u101 Z2729 101),Z7682,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u27 Z518 27),Z3775,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1167,Z4642,Z1167,Z1167⟩,⟨Z2205,Z6927,Z2205,Z2205⟩,(R u57 Z2917 57)⟩,⟨⟨(R u94 Z703 94),(R (R Z4014 u8 8) u72 72),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨Z1357,(R (R Z4810 u8 8) u72 72),Z1357,Z1357⟩,⟨(R u110 (R Z2377 u102 102) 110),Z7183,(R u110 (R Z2377 u102 102) 110),(R u110 (R Z2377 u102 102) 110)⟩,Z3103⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3311 u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z894,Z4296,Z894,Z894⟩,⟨(R u27 Z1559 27),(R Z5853 u120 120),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2627,(R (R Z7502 u34 34) u98 98),Z2627,Z2627⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z3550,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨(R (R Z1066 u5 5) u53 53),Z4524,(R (R Z1066 u5 5) u53 53),(R (R Z1066 u5 5) u53 53)⟩,⟨Z1852,Z6750,Z1852,Z1852⟩,⟨Z2786,(R (R Z7750 u34 34) u98 98),Z2786,Z2786⟩⟩,⟨⟨Z580,Z3823,Z580,Z580⟩,⟨Z1194,Z4684,Z1194,Z1194⟩,⟨Z2234,Z6978,Z2234,Z2234⟩,Z2946⟩,⟨⟨Z726,(R (R Z4046 u8 8) u72 72),Z726,Z726⟩,⟨(R u91 Z1390 91),(R (R (R Z4879 u8 8) u72 72) u120 120),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2421,Z7223,Z2421,Z2421⟩,(R Z3180 u30 30)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3352,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z933,Z4358,Z933,Z933⟩,⟨(R u91 Z1597 91),(R Z6072 u104 104),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2655,Z7575,Z2655,Z2655⟩⟩,⟨⟨(R u65 Z434 65),Z3616,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1102,Z4558,Z1102,Z1102⟩,⟨(R u38 (R u37 Z1909 37) 38),Z6815,(R u38 (R u37 Z1909 37) 38),(R u38 (R u37 Z1909 37) 38)⟩,⟨(R (R Z2832 u39 39) u53 53),Z7793,(R (R Z2832 u39 39) u53 53),(R (R Z2832 u39 39) u53 53)⟩⟩,⟨⟨Z606,Z3866,Z606,Z606⟩,⟨Z1223,Z4724,Z1223,Z1223⟩,⟨Z2258,Z7038,Z2258,Z2258⟩,(R u121 Z2978 121)⟩,⟨⟨Z765,(R Z4106 u120 120),Z765,Z765⟩,⟨(R u91 Z1423 91),Z5073,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2454,(R Z7267 u104 104),Z2454,Z2454⟩,Z3233⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3412,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1002,Z4420,Z1002,Z1002⟩,⟨(R u94 Z1646 94),(R (R Z6454 u34 34) u98 98),(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨Z2675,(R (R Z7647 u34 34) u98 98),Z2675,Z2675⟩⟩,⟨⟨Z489,Z3713,Z489,Z489⟩,⟨(R u94 Z1132 94),(R Z4606 u120 120),(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨(R Z2141 u34 34),(R Z6858 u104 104),(R Z2141 u34 34),(R Z2141 u34 34)⟩,Z2867⟩,⟨⟨Z645,(R (R Z3982 u8 8) u72 72),Z645,Z645⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z4769 u8 8) u72 72),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2275,Z7113,Z2275,Z2275⟩,Z3073⟩,⟨⟨Z789,Z4150,Z789,Z789⟩,⟨(R u94 Z1482 94),(R Z5408 u120 120),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u121 Z2516 121),(R (R Z7353 u34 34) u98 98),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3265⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3288,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z827 u72 72),(R Z4240 u120 120),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u94 Z1544 94),Z5776,(R u94 Z1544 94),(R u94 Z1544 94)⟩,⟨(R Z2590 u98 98),(R (R Z7450 u34 34) u98 98),(R Z2590 u98 98),(R Z2590 u98 98)⟩⟩,⟨⟨(R Z192 u72 72),Z3512,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1033,Z4474,Z1033,Z1033⟩,⟨(R Z1817 u103 103),(R Z6618 u104 104),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u101 Z2738 101),(R (R Z7736 u34 34) u98 98),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u91 Z544 91),Z3784,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1178,Z4652,Z1178,Z1178⟩,⟨Z2217,(R (R Z6949 u34 34) u98 98),Z2217,Z2217⟩,(R u121 Z2932 121)⟩,⟨⟨(R u110 (R u94 Z707 94) 110),(R (R Z4022 u8 8) u72 72),(R u110 (R u94 Z707 94) 110),(R u110 (R u94 Z707 94) 110)⟩,⟨(R u27 Z1377 27),(R (R (R Z4855 u8 8) u72 72) u120 120),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2382,Z7189,Z2382,Z2382⟩,(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3315 u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z904,Z4306,Z904,Z904⟩,⟨(R u27 Z1566 27),(R Z5869 u120 120),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2641,(R (R (R Z7523 u34 34) u98 98) u104 104),Z2641,Z2641⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3569,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨Z1072,Z4532,Z1072,Z1072⟩,⟨(R (R Z1865 u98 98) u104 104),Z6760,(R (R Z1865 u98 98) u104 104),(R (R Z1865 u98 98) u104 104)⟩,⟨(R (R Z2803 u102 102) u120 120),(R (R Z7760 u34 34) u98 98),(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩⟩,⟨⟨Z590,Z3829,Z590,Z590⟩,⟨Z1198,(R Z4696 u120 120),Z1198,Z1198⟩,⟨Z2242,(R (R (R Z6993 u34 34) u98 98) u104 104),Z2242,Z2242⟩,(R u57 Z2950 57)⟩,⟨⟨Z735,Z4070,Z735,Z735⟩,⟨Z1394,(R (R (R Z4894 u8 8) u72 72) u120 120),Z1394,Z1394⟩,⟨(R Z2432 u103 103),Z7233,(R Z2432 u103 103),(R Z2432 u103 103)⟩,(R u94 Z3193 94)⟩⟩,⟨⟨⟨Z88,Z3359,Z88,Z88⟩,⟨(R u27 Z941 27),Z4368,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1616,(R (R Z6196 u34 34) u98 98),Z1616,Z1616⟩,⟨Z2659,(R (R Z7592 u34 34) u98 98),Z2659,Z2659⟩⟩,⟨⟨(R u65 Z447 65),Z3644,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1111,Z4570,Z1111,Z1111⟩,⟨(R (R Z2036 u8 8) u39 39),(R (R Z6839 u34 34) u98 98),(R (R Z2036 u8 8) u39 39),(R (R Z2036 u8 8) u39 39)⟩,⟨(R (R Z2853 u103 103) u120 120),(R Z7813 u104 104),(R (R Z2853 u103 103) u120 120),(R (R Z2853 u103 103) u120 120)⟩⟩,⟨⟨Z611,Z3875,Z611,Z611⟩,⟨(R Z1227 u8 8),(R (R Z4733 u8 8) u72 72),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2262,Z7056,Z2262,Z2262⟩,(R u121 Z2982 121)⟩,⟨⟨Z772,Z4114,Z772,Z772⟩,⟨(R u91 Z1427 91),Z5088,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u110 Z2464 110),Z7283,(R u110 Z2464 110),(R u110 Z2464 110)⟩,Z3241⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3432,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1011,Z4434,Z1011,Z1011⟩,⟨Z1650,(R (R (R Z6538 u34 34) u98 98) u104 104),Z1650,Z1650⟩,⟨Z2682,(R (R Z7651 u34 34) u98 98),Z2682,Z2682⟩⟩,⟨⟨Z497,Z3722,Z497,Z497⟩,⟨(R u94 Z1136 94),Z4614,(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨(R u110 Z2155 110),Z6866,(R u110 Z2155 110),(R u110 Z2155 110)⟩,Z2871⟩,⟨⟨Z669,(R (R Z3990 u8 8) u72 72),Z669,Z669⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z4784 u8 8) u72 72),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u110 (R u101 Z2311 101) 110),(R (R Z7133 u34 34) u98 98),(R u110 (R u101 Z2311 101) 110),(R u110 (R u101 Z2311 101) 110)⟩,Z3077⟩,⟨⟨(R Z798 u8 8),Z4164,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u94 Z1527 94),Z5489,(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨(R u121 Z2529 121),(R (R Z7359 u34 34) u98 98),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3269⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3294,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z836 1),Z4250,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R u94 Z1548 94),(R Z5798 u120 120),(R u94 Z1548 94),(R u94 Z1548 94)⟩,⟨Z2594,(R Z7464 u104 104),Z2594,Z2594⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3522,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1037,(R Z4498 u120 120),Z1037,Z1037⟩,⟨Z1825,Z6719,Z1825,Z1825⟩,⟨(R u101 Z2746 101),(R (R Z7740 u34 34) u98 98),(R u101 Z2746 101),(R u101 Z2746 101)⟩⟩,⟨⟨(R u91 Z554 91),Z3793,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1183,Z4664,Z1183,Z1183⟩,⟨Z2222,Z6956,Z2222,Z2222⟩,(R u121 Z2938 121)⟩,⟨⟨(R u94 Z711 94),(R (R Z4030 u8 8) u72 72),(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R u91 Z1381 91),(R (R Z4861 u8 8) u72 72),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2401,Z7200,Z2401,Z2401⟩,(R u121 Z3138 121)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3320,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z918,Z4320,Z918,Z918⟩,⟨(R u91 Z1580 91),(R (R Z5990 u34 34) u98 98),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2646,(R (R Z7528 u34 34) u98 98),Z2646,Z2646⟩⟩,⟨⟨(R (R Z326 u5 5) u39 39),Z3577,(R (R Z326 u5 5) u39 39),(R (R Z326 u5 5) u39 39)⟩,⟨Z1092,(R Z4540 u120 120),Z1092,Z1092⟩,⟨(R (R Z1870 u98 98) u104 104),(R Z6785 u104 104),(R (R Z1870 u98 98) u104 104),(R (R Z1870 u98 98) u104 104)⟩,⟨Z2811,(R (R Z7765 u34 34) u98 98),Z2811,Z2811⟩⟩,⟨⟨Z595,Z3854,Z595,Z595⟩,⟨Z1202,Z4706,Z1202,Z1202⟩,⟨Z2250,(R (R Z6998 u34 34) u98 98),Z2250,Z2250⟩,(R u57 Z2954 57)⟩,⟨⟨Z753,Z4082,Z753,Z753⟩,⟨(R u27 Z1398 27),(R (R Z4902 u8 8) u72 72),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2440,(R (R (R Z7249 u34 34) u98 98) u104 104),Z2440,Z2440⟩,(R u94 Z3199 94)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3376,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u91 Z971 91),Z4390,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1632 u30 30),(R (R Z6256 u34 34) u98 98),(R Z1632 u30 30),(R Z1632 u30 30)⟩,⟨Z2663,(R Z7597 u104 104),Z2663,Z2663⟩⟩,⟨⟨Z471,Z3651,Z471,Z471⟩,⟨Z1124,Z4584,Z1124,Z1124⟩,⟨(R u121 Z2096 121),(R (R Z6844 u34 34) u98 98),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R Z2858 u103 103),Z7849,(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨Z615,Z3881,Z615,Z615⟩,⟨Z1238,(R (R Z4741 u8 8) u72 72),Z1238,Z1238⟩,⟨Z2266,Z7075,Z2266,Z2266⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z776,Z4122,Z776,Z776⟩,⟨Z1447,(R Z5294 u120 120),Z1447,Z1447⟩,⟨Z2471,Z7303,Z2471,Z2471⟩,Z3251⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3443,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1015,Z4448,Z1015,Z1015⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z6544 u34 34) u98 98),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2689,(R Z7662 u104 104),Z2689,Z2689⟩⟩,⟨⟨Z501,Z3752,Z501,Z501⟩,⟨Z1140,Z4622,Z1140,Z1140⟩,⟨Z2170,(R (R Z6891 u34 34) u98 98),Z2170,Z2170⟩,Z2875⟩,⟨⟨Z673,(R (R Z3998 u8 8) u72 72),Z673,Z673⟩,⟨(R Z1330 u30 30),(R (R Z4791 u8 8) u72 72),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u101 Z2320 101),(R Z7137 u104 104),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3095⟩,⟨⟨(R Z803 u8 8),Z4178,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u94 Z1531 94),(R Z5734 u120 120),(R u94 Z1531 94),(R u94 Z1531 94)⟩,⟨Z2554,Z7378,Z2554,Z2554⟩,Z3273⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3302,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z868 65),Z4262,(R u65 Z868 65),(R u65 Z868 65)⟩,⟨(R u94 Z1552 94),(R Z5848 u120 120),(R u94 Z1552 94),(R u94 Z1552 94)⟩,⟨Z2619,Z7489,Z2619,Z2619⟩⟩,⟨⟨(R (R Z268 u5 5) u8 8),Z3545,(R (R Z268 u5 5) u8 8),(R (R Z268 u5 5) u8 8)⟩,⟨Z1041,Z4516,Z1041,Z1041⟩,⟨Z1835,(R (R Z6738 u34 34) u98 98),Z1835,Z1835⟩,⟨Z2768,(R (R (R Z7745 u34 34) u98 98) u104 104),Z2768,Z2768⟩⟩,⟨⟨Z560,Z3818,Z560,Z560⟩,⟨Z1188,Z4672,Z1188,Z1188⟩,⟨Z2226,Z6964,Z2226,Z2226⟩,(R u121 Z2942 121)⟩,⟨⟨(R u110 Z715 110),(R (R Z4038 u8 8) u72 72),(R u110 Z715 110),(R u110 Z715 110)⟩,⟨(R u91 Z1385 91),(R (R Z4866 u8 8) u72 72),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2407 u39 39),Z7211,(R Z2407 u39 39),(R Z2407 u39 39)⟩,(R u121 Z3149 121)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3337,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z929,Z4344,Z929,Z929⟩,⟨(R u91 Z1590 91),(R (R Z6062 u34 34) u98 98),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2650,(R (R Z7568 u34 34) u98 98),Z2650,Z2650⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3593,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1096,Z4548,Z1096,Z1096⟩,⟨(R u101 Z1902 101),Z6802,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R (R Z2827 u39 39) u53 53),(R Z7772 u104 104),(R (R Z2827 u39 39) u53 53),(R (R Z2827 u39 39) u53 53)⟩⟩,⟨⟨Z602,Z3861,Z602,Z602⟩,⟨Z1214,(R Z4716 u120 120),Z1214,Z1214⟩,⟨Z2254,(R Z7012 u104 104),Z2254,Z2254⟩,(R u121 Z2974 121)⟩,⟨⟨Z758,Z4094,Z758,Z758⟩,⟨(R u27 Z1403 27),Z5014,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2444,(R (R Z7254 u34 34) u98 98),Z2444,Z2444⟩,(R u110 (R u94 Z3203 94) 110)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3385,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u91 Z980 91),(R Z4408 u120 120),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1642,(R (R Z6364 u34 34) u98 98),Z1642,Z1642⟩,⟨Z2667,Z7615,Z2667,Z2667⟩⟩,⟨⟨Z481,Z3692,Z481,Z481⟩,⟨Z1128,Z4594,Z1128,Z1128⟩,⟨Z2112,(R Z6848 u104 104),Z2112,Z2112⟩,Z2863⟩,⟨⟨Z621,(R (R Z3974 u8 8) u72 72),Z621,Z621⟩,⟨(R (R Z1251 u72 72) u120 120),(R (R Z4751 u8 8) u72 72),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z2271,(R Z7099 u104 104),Z2271,Z2271⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z781,Z4132,Z781,Z781⟩,⟨(R Z1470 u30 30),Z5377,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2480,(R Z7335 u104 104),Z2480,Z2480⟩,Z3260⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3469,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1025,(R Z4456 u120 120),Z1025,Z1025⟩,⟨Z1773,(R (R Z6557 u34 34) u98 98),Z1773,Z1773⟩,⟨(R Z2696 u120 120),Z7670,(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨Z509,Z3756,Z509,Z509⟩,⟨Z1151,(R Z4634 u120 120),Z1151,Z1151⟩,⟨Z2197,Z6912,Z2197,Z2197⟩,Z2879⟩,⟨⟨Z699,(R (R Z4006 u8 8) u72 72),Z699,Z699⟩,⟨Z1347,(R (R Z4800 u8 8) u72 72),Z1347,Z1347⟩,⟨(R u110 Z2368 110),Z7173,(R u110 Z2368 110),(R u110 Z2368 110)⟩,Z3099⟩,⟨⟨Z813,Z4202,Z813,Z813⟩,⟨(R u94 Z1535 94),Z5750,(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨Z2568,(R Z7415 u104 104),Z2568,Z2568⟩,Z3277⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3282,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z824 u72 72),Z4226,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u94 Z1541 94),(R Z5770 u120 120),(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨Z2582,(R (R Z7446 u34 34) u98 98),Z2582,Z2582⟩⟩,⟨⟨(R Z189 u72 72),Z3495,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1030,Z4466,Z1030,Z1030⟩,⟨(R Z1813 u103 103),(R (R Z6564 u34 34) u98 98),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u101 Z2732 101),Z7683,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u27 Z522 27),Z3776,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1168,Z4644,Z1168,Z1168⟩,⟨Z2207,(R (R Z6936 u34 34) u98 98),Z2207,Z2207⟩,(R u57 Z2929 57)⟩,⟨⟨(R u110 Z704 110),(R (R Z4016 u8 8) u72 72),(R u110 Z704 110),(R u110 Z704 110)⟩,⟨(R u27 Z1364 27),(R (R Z4815 u8 8) u72 72),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u110 (R Z2379 u102 102) 110),Z7184,(R u110 (R Z2379 u102 102) 110),(R u110 (R Z2379 u102 102) 110)⟩,Z3105⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3312 u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z896,(R Z4298 u120 120),Z896,Z896⟩,⟨(R u27 Z1560 27),Z5854,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2630,(R Z7504 u104 104),Z2630,Z2630⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z3563,(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨(R (R Z1067 u5 5) u53 53),Z4526,(R (R Z1067 u5 5) u53 53),(R (R Z1067 u5 5) u53 53)⟩,⟨Z1853,(R (R Z6754 u34 34) u98 98),Z1853,Z1853⟩,⟨Z2797,(R (R Z7751 u34 34) u98 98),Z2797,Z2797⟩⟩,⟨⟨Z583,Z3824,Z583,Z583⟩,⟨Z1195,Z4688,Z1195,Z1195⟩,⟨Z2237,Z6979,Z2237,Z2237⟩,(R u57 Z2947 57)⟩,⟨⟨Z728,(R (R Z4048 u8 8) u72 72),Z728,Z728⟩,⟨(R u91 Z1391 91),(R (R (R Z4885 u8 8) u72 72) u120 120),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2427,(R (R Z7228 u34 34) u98 98),Z2427,Z2427⟩,(R (R Z3181 u30 30) u46 46)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3353,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z934,Z4360,Z934,Z934⟩,⟨(R u91 Z1598 91),Z6092,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2656,(R (R Z7588 u34 34) u98 98),Z2656,Z2656⟩⟩,⟨⟨(R u65 Z437 65),Z3619,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1105,Z4562,Z1105,Z1105⟩,⟨(R u38 (R u37 Z1915 37) 38),(R (R Z6819 u34 34) u98 98),(R u38 (R u37 Z1915 37) 38),(R u38 (R u37 Z1915 37) 38)⟩,⟨Z2845,(R Z7799 u104 104),Z2845,Z2845⟩⟩,⟨⟨Z608,Z3868,Z608,Z608⟩,⟨(R Z1224 u8 8),Z4726,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2259,(R (R Z7043 u34 34) u98 98),Z2259,Z2259⟩,(R u121 Z2979 121)⟩,⟨⟨Z768,(R Z4108 u120 120),Z768,Z768⟩,⟨(R u91 Z1424 91),Z5078,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2455,(R Z7268 u104 104),Z2455,Z2455⟩,Z3234⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3413,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1003,Z4426,Z1003,Z1003⟩,⟨(R u94 Z1647 94),(R (R Z6456 u34 34) u98 98),(R u94 Z1647 94),(R u94 Z1647 94)⟩,⟨Z2676,(R (R Z7648 u34 34) u98 98),Z2676,Z2676⟩⟩,⟨⟨Z491,Z3715,Z491,Z491⟩,⟨Z1133,(R Z4608 u120 120),Z1133,Z1133⟩,⟨(R u110 Z2144 110),(R Z6859 u104 104),(R u110 Z2144 110),(R u110 Z2144 110)⟩,Z2868⟩,⟨⟨Z665,(R (R Z3984 u8 8) u72 72),Z665,Z665⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z4774 u8 8) u72 72),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u110 (R u101 Z2304 101) 110),(R (R (R Z7129 u34 34) u98 98) u104 104),(R u110 (R u101 Z2304 101) 110),(R u110 (R u101 Z2304 101) 110)⟩,Z3074⟩,⟨⟨Z790,Z4154,Z790,Z790⟩,⟨(R u94 Z1483 94),Z5409,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u121 Z2519 121),(R (R (R Z7354 u34 34) u98 98) u104 104),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3266⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3289,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨(R Z828 u72 72),Z4242,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u94 Z1545 94),(R Z5779 u120 120),(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R Z2591 u98 98),(R (R Z7451 u34 34) u98 98),(R Z2591 u98 98),(R Z2591 u98 98)⟩⟩,⟨⟨(R Z193 u72 72),Z3517,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1034,Z4478,Z1034,Z1034⟩,⟨Z1818,Z6704,Z1818,Z1818⟩,⟨(R u101 Z2740 101),(R (R Z7737 u34 34) u98 98),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u91 Z546 91),Z3786,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1180,(R Z4658 u120 120),Z1180,Z1180⟩,⟨Z2219,(R Z6951 u104 104),Z2219,Z2219⟩,(R u121 Z2934 121)⟩,⟨⟨Z708,(R (R Z4024 u8 8) u72 72),Z708,Z708⟩,⟨(R u91 Z1378 91),(R (R Z4857 u8 8) u72 72),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2388,(R (R Z7192 u34 34) u98 98),Z2388,Z2388⟩,(R u121 Z3132 121)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3316 u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z906,Z4308,Z906,Z906⟩,⟨(R u27 Z1570 27),(R Z5870 u120 120),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2642,(R (R Z7524 u34 34) u98 98),Z2642,Z2642⟩⟩,⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),Z3570,(R (R (R Z322 u5 5) u8 8) u39 39),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨Z1077,Z4534,Z1077,Z1077⟩,⟨(R (R Z1866 u98 98) u104 104),Z6761,(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,⟨(R Z2804 u102 102),(R (R Z7761 u34 34) u98 98),(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨Z591,Z3830,Z591,Z591⟩,⟨Z1199,Z4698,Z1199,Z1199⟩,⟨Z2243,(R (R Z6994 u34 34) u98 98),Z2243,Z2243⟩,(R u57 Z2951 57)⟩,⟨⟨Z739,Z4074,Z739,Z739⟩,⟨(R u27 Z1395 27),(R (R (R Z4898 u8 8) u72 72) u120 120),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2433 u103 103),Z7234,(R Z2433 u103 103),(R Z2433 u103 103)⟩,(R u110 (R u94 Z3194 94) 110)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3372,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u27 Z945 27),Z4376,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1624,(R Z6202 u104 104),Z1624,Z1624⟩,⟨Z2660,(R (R Z7593 u34 34) u98 98),Z2660,Z2660⟩⟩,⟨⟨(R u65 Z450 65),Z3645,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1114,(R Z4574 u120 120),Z1114,Z1114⟩,⟨Z2064,(R (R (R Z6840 u34 34) u98 98) u104 104),Z2064,Z2064⟩,⟨(R (R Z2855 u103 103) u120 120),(R Z7814 u104 104),(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩⟩,⟨⟨Z612,Z3877,Z612,Z612⟩,⟨Z1228,(R (R Z4735 u8 8) u72 72),Z1228,Z1228⟩,⟨Z2263,(R (R Z7058 u34 34) u98 98),Z2263,Z2263⟩,Z2998⟩,⟨⟨Z773,Z4116,Z773,Z773⟩,⟨(R u91 Z1428 91),Z5092,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u110 Z2465 110),Z7285,(R u110 Z2465 110),(R u110 Z2465 110)⟩,Z3245⟩⟩,⟨⟨⟨Z139,Z3433,Z139,Z139⟩,⟨Z1012,Z4438,Z1012,Z1012⟩,⟨Z1651,(R (R (R Z6539 u34 34) u98 98) u104 104),Z1651,Z1651⟩,⟨Z2683,(R Z7652 u104 104),Z2683,Z2683⟩⟩,⟨⟨Z498,Z3727,Z498,Z498⟩,⟨Z1137,Z4616,Z1137,Z1137⟩,⟨(R u110 Z2156 110),Z6881,(R u110 Z2156 110),(R u110 Z2156 110)⟩,Z2872⟩,⟨⟨Z670,(R (R Z3992 u8 8) u72 72),Z670,Z670⟩,⟨Z1307,(R (R Z4785 u8 8) u72 72),Z1307,Z1307⟩,⟨(R u101 Z2313 101),(R (R Z7134 u34 34) u98 98),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3089⟩,⟨⟨(R Z799 u8 8),Z4166,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u94 Z1528 94),(R Z5505 u120 120),(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨Z2537,(R (R Z7360 u34 34) u98 98),Z2537,Z2537⟩,Z3270⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3296,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z859 65),Z4254,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u94 Z1549 94),(R Z5819 u120 120),(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨Z2600,(R Z7466 u104 104),Z2600,Z2600⟩⟩,⟨⟨(R u101 (R u65 Z239 65) 101),Z3524,(R u101 (R u65 Z239 65) 101),(R u101 (R u65 Z239 65) 101)⟩,⟨Z1038,(R Z4500 u120 120),Z1038,Z1038⟩,⟨Z1826,(R (R Z6721 u34 34) u98 98),Z1826,Z1826⟩,⟨Z2753,(R (R (R Z7741 u34 34) u98 98) u104 104),Z2753,Z2753⟩⟩,⟨⟨(R u91 Z555 91),Z3795,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1184,Z4666,Z1184,Z1184⟩,⟨Z2223,Z6959,Z2223,Z2223⟩,(R u121 Z2939 121)⟩,⟨⟨(R u110 Z712 110),(R (R Z4032 u8 8) u72 72),(R u110 Z712 110),(R u110 Z712 110)⟩,⟨(R u91 Z1382 91),(R (R Z4863 u8 8) u72 72),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R (R Z2403 u39 39) u45 45),Z7203,(R (R Z2403 u39 39) u45 45),(R (R Z2403 u39 39) u45 45)⟩,(R u121 Z3142 121)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3321,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z920,Z4326,Z920,Z920⟩,⟨(R u91 Z1584 91),(R (R Z5992 u34 34) u98 98),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2647,(R (R Z7529 u34 34) u98 98),Z2647,Z2647⟩⟩,⟨⟨(R Z347 u72 72),Z3578,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1093,Z4542,Z1093,Z1093⟩,⟨(R u101 Z1898 101),Z6793,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2813,(R (R Z7766 u34 34) u98 98),Z2813,Z2813⟩⟩,⟨⟨Z596,Z3858,Z596,Z596⟩,⟨Z1206,(R Z4710 u120 120),Z1206,Z1206⟩,⟨Z2251,(R (R Z6999 u34 34) u98 98),Z2251,Z2251⟩,(R u57 Z2955 57)⟩,⟨⟨Z754,Z4084,Z754,Z754⟩,⟨(R u27 Z1399 27),(R (R Z4903 u8 8) u72 72),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2441,(R (R Z7250 u34 34) u98 98),Z2441,Z2441⟩,(R u110 (R u94 Z3200 94) 110)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3378,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u91 Z973 91),Z4402,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u94 Z1635 94),(R Z6264 u104 104),(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨Z2664,(R Z7607 u104 104),Z2664,Z2664⟩⟩,⟨⟨Z472,Z3689,Z472,Z472⟩,⟨Z1125,Z4586,Z1125,Z1125⟩,⟨(R u121 Z2100 121),(R (R Z6845 u34 34) u98 98),(R u121 Z2100 121),(R u121 Z2100 121)⟩,Z2860⟩,⟨⟨Z616,Z3883,Z616,Z616⟩,⟨(R Z1248 u72 72),(R (R Z4744 u8 8) u72 72),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2267,(R (R Z7085 u34 34) u98 98),Z2267,Z2267⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z777,Z4124,Z777,Z777⟩,⟨Z1461,(R Z5323 u120 120),Z1461,Z1461⟩,⟨(R u110 Z2473 110),(R (R Z7322 u34 34) u98 98),(R u110 Z2473 110),(R u110 Z2473 110)⟩,Z3257⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3445,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1018,Z4450,Z1018,Z1018⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6552 u34 34) u98 98),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2693,(R Z7663 u104 104),Z2693,Z2693⟩⟩,⟨⟨Z506,Z3753,Z506,Z506⟩,⟨(R u94 Z1141 94),Z4626,(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨Z2175,Z6898,Z2175,Z2175⟩,Z2876⟩,⟨⟨Z676,(R (R Z4000 u8 8) u72 72),Z676,Z676⟩,⟨Z1331,(R (R Z4792 u8 8) u72 72),Z1331,Z1331⟩,⟨(R u101 Z2322 101),Z7141,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3096⟩,⟨⟨Z804,Z4180,Z804,Z804⟩,⟨(R u94 Z1532 94),Z5735,(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨Z2559,(R (R Z7401 u34 34) u98 98),Z2559,Z2559⟩,Z3274⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3303,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z875 65),Z4270,(R u65 Z875 65),(R u65 Z875 65)⟩,⟨Z1553,(R Z5849 u120 120),Z1553,Z1553⟩,⟨Z2621,(R (R Z7491 u34 34) u98 98),Z2621,Z2621⟩⟩,⟨⟨Z290,Z3546,Z290,Z290⟩,⟨Z1042,Z4518,Z1042,Z1042⟩,⟨Z1836,(R Z6740 u104 104),Z1836,Z1836⟩,⟨(R u38 Z2770 38),(R (R (R Z7746 u34 34) u98 98) u104 104),(R u38 Z2770 38),(R u38 Z2770 38)⟩⟩,⟨⟨Z565,Z3820,Z565,Z565⟩,⟨Z1189,(R Z4678 u120 120),Z1189,Z1189⟩,⟨Z2227,Z6966,Z2227,Z2227⟩,(R u121 Z2943 121)⟩,⟨⟨(R u110 (R u94 Z716 94) 110),(R (R Z4040 u8 8) u72 72),(R u110 (R u94 Z716 94) 110),(R u110 (R u94 Z716 94) 110)⟩,⟨(R u91 Z1387 91),(R (R Z4867 u8 8) u72 72),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2414,Z7215,Z2414,Z2414⟩,(R u121 Z3150 121)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3339,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z930,Z4348,Z930,Z930⟩,⟨(R u91 Z1591 91),(R (R Z6063 u34 34) u98 98),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2652,(R Z7570 u104 104),Z2652,Z2652⟩⟩,⟨⟨(R Z352 u103 103),Z3596,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1098,Z4550,Z1098,Z1098⟩,⟨(R u101 Z1903 101),Z6803,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R (R Z2829 u39 39) u53 53),(R Z7773 u104 104),(R (R Z2829 u39 39) u53 53),(R (R Z2829 u39 39) u53 53)⟩⟩,⟨⟨Z603,Z3862,Z603,Z603⟩,⟨Z1216,(R Z4718 u120 120),Z1216,Z1216⟩,⟨Z2255,(R Z7015 u104 104),Z2255,Z2255⟩,(R u121 Z2975 121)⟩,⟨⟨Z759,Z4098,Z759,Z759⟩,⟨(R u27 Z1404 27),(R Z5017 u120 120),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2445,(R (R Z7255 u34 34) u98 98),Z2445,Z2445⟩,(R u110 (R u94 Z3204 94) 110)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3386,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z989,Z4412,Z989,Z989⟩,⟨(R u94 Z1643 94),(R (R Z6410 u34 34) u98 98),(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨Z2668,(R (R Z7643 u34 34) u98 98),Z2668,Z2668⟩⟩,⟨⟨Z484,Z3694,Z484,Z484⟩,⟨(R u94 Z1129 94),Z4598,(R u94 Z1129 94),(R u94 Z1129 94)⟩,⟨Z2117,Z6849,Z2117,Z2117⟩,Z2864⟩,⟨⟨(R (R Z640 u5 5) u45 45),(R (R Z3976 u8 8) u72 72),(R (R Z640 u5 5) u45 45),(R (R Z640 u5 5) u45 45)⟩,⟨(R (R Z1252 u72 72) u120 120),(R (R Z4753 u8 8) u72 72),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨Z2272,(R (R Z7108 u34 34) u98 98),Z2272,Z2272⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z783,Z4136,Z783,Z783⟩,⟨(R u94 Z1475 94),(R Z5378 u120 120),(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨(R Z2486 u104 104),Z7338,(R Z2486 u104 104),(R Z2486 u104 104)⟩,Z3262⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3472,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1026,Z4458,Z1026,Z1026⟩,⟨(R (R Z1786 u33 33) u39 39),(R (R Z6558 u34 34) u98 98),(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨Z2697,Z7671,Z2697,Z2697⟩⟩,⟨⟨Z510,Z3757,Z510,Z510⟩,⟨Z1152,(R Z4636 u120 120),Z1152,Z1152⟩,⟨Z2198,Z6915,Z2198,Z2198⟩,Z2880⟩,⟨⟨(R u94 Z700 94),(R (R Z4008 u8 8) u72 72),(R u94 Z700 94),(R u94 Z700 94)⟩,⟨(R u94 Z1350 94),(R (R Z4802 u8 8) u72 72),(R u94 Z1350 94),(R u94 Z1350 94)⟩,⟨(R u110 Z2371 110),Z7176,(R u110 Z2371 110),(R u110 Z2371 110)⟩,Z3100⟩,⟨⟨Z815,Z4210,Z815,Z815⟩,⟨(R u94 Z1537 94),(R Z5757 u120 120),(R u94 Z1537 94),(R u94 Z1537 94)⟩,⟨Z2571,(R (R Z7424 u34 34) u98 98),Z2571,Z2571⟩,Z3278⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3283,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z825 u72 72),Z4234,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u94 Z1542 94),Z5774,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨Z2585,(R (R Z7448 u34 34) u98 98),Z2585,Z2585⟩⟩,⟨⟨(R Z190 u72 72),Z3508,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1031,Z4468,Z1031,Z1031⟩,⟨(R Z1814 u103 103),(R Z6570 u104 104),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u101 Z2734 101),(R (R (R Z7733 u34 34) u98 98) u104 104),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u27 Z531 27),Z3780,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1176,Z4646,Z1176,Z1176⟩,⟨Z2211,Z6946,Z2211,Z2211⟩,(R u121 Z2930 121)⟩,⟨⟨(R u94 Z705 94),(R (R Z4018 u8 8) u72 72),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u27 Z1371 27),(R (R (R Z4822 u8 8) u72 72) u120 120),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u110 (R Z2380 u102 102) 110),Z7186,(R u110 (R Z2380 u102 102) 110),(R u110 (R Z2380 u102 102) 110)⟩,(R u57 Z3106 57)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3313,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z898,(R Z4300 u120 120),Z898,Z898⟩,⟨(R u27 Z1564 27),(R Z5857 u120 120),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2632,Z7509,Z2632,Z2632⟩⟩,⟨⟨(R Z298 u102 102),Z3564,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R (R Z1068 u5 5) u53 53),Z4528,(R (R Z1068 u5 5) u53 53),(R (R Z1068 u5 5) u53 53)⟩,⟨Z1854,(R Z6756 u104 104),Z1854,Z1854⟩,⟨(R (R Z2800 u102 102) u120 120),(R (R Z7752 u34 34) u98 98),(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨Z588,Z3825,Z588,Z588⟩,⟨Z1196,Z4690,Z1196,Z1196⟩,⟨Z2238,Z6980,Z2238,Z2238⟩,(R u57 Z2948 57)⟩,⟨⟨Z729,Z4058,Z729,Z729⟩,⟨(R u91 Z1392 91),(R (R Z4886 u8 8) u72 72),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2429 u103 103),Z7229,(R Z2429 u103 103),(R Z2429 u103 103)⟩,(R u110 Z3187 110)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3355,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z935,Z4362,Z935,Z935⟩,⟨Z1606,(R (R Z6132 u34 34) u98 98),Z1606,Z1606⟩,⟨Z2657,(R (R (R Z7589 u34 34) u98 98) u104 104),Z2657,Z2657⟩⟩,⟨⟨(R u65 Z441 65),Z3620,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1107,Z4564,Z1107,Z1107⟩,⟨(R u38 Z2025 38),(R Z6821 u104 104),(R u38 Z2025 38),(R u38 Z2025 38)⟩,⟨Z2847,(R Z7808 u104 104),Z2847,Z2847⟩⟩,⟨⟨Z609,Z3873,Z609,Z609⟩,⟨(R Z1225 u8 8),Z4728,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2260,Z7049,Z2260,Z2260⟩,(R u121 Z2980 121)⟩,⟨⟨Z770,Z4110,Z770,Z770⟩,⟨(R u91 Z1425 91),Z5082,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z2456 u46 46),(R Z7270 u104 104),(R Z2456 u46 46),(R Z2456 u46 46)⟩,Z3239⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3415,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1005,Z4428,Z1005,Z1005⟩,⟨(R u94 Z1648 94),(R (R Z6534 u34 34) u98 98),(R u94 Z1648 94),(R u94 Z1648 94)⟩,⟨Z2677,(R (R Z7649 u34 34) u98 98),Z2677,Z2677⟩⟩,⟨⟨Z492,Z3716,Z492,Z492⟩,⟨Z1134,Z4610,Z1134,Z1134⟩,⟨Z2147,(R Z6860 u104 104),Z2147,Z2147⟩,Z2869⟩,⟨⟨Z666,(R (R Z3986 u8 8) u72 72),Z666,Z666⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z4777 u8 8) u72 72),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u110 (R u101 Z2307 101) 110),(R (R Z7130 u34 34) u98 98),(R u110 (R u101 Z2307 101) 110),(R u110 (R u101 Z2307 101) 110)⟩,Z3075⟩,⟨⟨Z793,Z4158,Z793,Z793⟩,⟨Z1493,(R Z5412 u120 120),Z1493,Z1493⟩,⟨(R u121 Z2523 121),(R (R Z7357 u34 34) u98 98),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3267⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3291,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z829 u72 72),Z4244,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u94 Z1546 94),Z5780,(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨(R Z2592 u98 98),Z7457,(R Z2592 u98 98),(R Z2592 u98 98)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3519,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1035,Z4482,Z1035,Z1035⟩,⟨Z1823,Z6714,Z1823,Z1823⟩,⟨(R u101 Z2742 101),(R (R Z7738 u34 34) u98 98),(R u101 Z2742 101),(R u101 Z2742 101)⟩⟩,⟨⟨(R u91 Z548 91),Z3787,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1181,(R Z4660 u120 120),Z1181,Z1181⟩,⟨Z2220,Z6952,Z2220,Z2220⟩,(R u121 Z2935 121)⟩,⟨⟨(R u94 Z709 94),(R (R Z4026 u8 8) u72 72),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R u91 Z1379 91),(R (R Z4858 u8 8) u72 72),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2389,(R Z7194 u104 104),Z2389,Z2389⟩,(R u121 Z3136 121)⟩⟩,⟨⟨⟨Z35,Z3317,Z35,Z35⟩,⟨Z907,Z4312,Z907,Z907⟩,⟨(R u27 Z1571 27),(R Z5871 u120 120),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2644,(R (R Z7526 u34 34) u98 98),Z2644,Z2644⟩⟩,⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),Z3572,(R (R (R Z323 u5 5) u8 8) u39 39),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨Z1089,Z4536,Z1089,Z1089⟩,⟨(R (R Z1867 u98 98) u104 104),(R (R Z6769 u34 34) u98 98),(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨(R (R Z2805 u102 102) u120 120),(R (R Z7763 u34 34) u98 98),(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩⟩,⟨⟨Z592,Z3833,Z592,Z592⟩,⟨Z1200,Z4700,Z1200,Z1200⟩,⟨Z2245,(R (R Z6996 u34 34) u98 98),Z2245,Z2245⟩,(R u57 Z2952 57)⟩,⟨⟨Z751,Z4078,Z751,Z751⟩,⟨(R u27 Z1396 27),(R (R (R Z4899 u8 8) u72 72) u120 120),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2434 u103 103),Z7235,(R Z2434 u103 103),(R Z2434 u103 103)⟩,(R u110 Z3196 110)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3373,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u27 Z954 27),Z4380,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1626,(R Z6204 u104 104),Z1626,Z1626⟩,⟨Z2661,(R (R Z7594 u34 34) u98 98),Z2661,Z2661⟩⟩,⟨⟨Z455,Z3647,Z455,Z455⟩,⟨(R Z1119 u30 30),(R Z4576 u120 120),(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨(R u57 Z2067 57),(R (R Z6841 u34 34) u98 98),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R (R Z2856 u103 103) u120 120),(R Z7815 u104 104),(R (R Z2856 u103 103) u120 120),(R (R Z2856 u103 103) u120 120)⟩⟩,⟨⟨Z613,Z3879,Z613,Z613⟩,⟨Z1229,(R (R Z4736 u8 8) u72 72),Z1229,Z1229⟩,⟨Z2264,Z7061,Z2264,Z2264⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z774,Z4118,Z774,Z774⟩,⟨(R u91 Z1429 91),(R Z5098 u120 120),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2467,(R (R Z7297 u34 34) u98 98),Z2467,Z2467⟩,Z3246⟩⟩,⟨⟨⟨Z141,Z3437,Z141,Z141⟩,⟨Z1013,Z4442,Z1013,Z1013⟩,⟨Z1652,(R (R (R Z6540 u34 34) u98 98) u104 104),Z1652,Z1652⟩,⟨Z2687,Z7656,Z2687,Z2687⟩⟩,⟨⟨Z499,Z3729,Z499,Z499⟩,⟨(R u94 Z1138 94),Z4618,(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨(R u110 Z2162 110),Z6885,(R u110 Z2162 110),(R u110 Z2162 110)⟩,Z2873⟩,⟨⟨Z671,(R (R Z3994 u8 8) u72 72),Z671,Z671⟩,⟨Z1321,(R (R Z4788 u8 8) u72 72),Z1321,Z1321⟩,⟨(R u101 Z2316 101),(R (R Z7135 u34 34) u98 98),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3092⟩,⟨⟨(R Z801 u8 8),(R Z4174 u120 120),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u94 Z1529 94),(R Z5547 u120 120),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨Z2541,Z7366,Z2541,Z2541⟩,Z3271⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3297,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z862 65),Z4256,(R u65 Z862 65),(R u65 Z862 65)⟩,⟨(R u94 Z1550 94),(R Z5843 u120 120),(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨Z2606,(R Z7467 u104 104),Z2606,Z2606⟩⟩,⟨⟨Z247,Z3525,Z247,Z247⟩,⟨Z1039,Z4502,Z1039,Z1039⟩,⟨Z1827,Z6727,Z1827,Z1827⟩,⟨Z2764,(R (R (R Z7743 u34 34) u98 98) u104 104),Z2764,Z2764⟩⟩,⟨⟨(R u91 Z557 91),Z3799,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1186,Z4668,Z1186,Z1186⟩,⟨Z2224,(R (R Z6961 u34 34) u98 98),Z2224,Z2224⟩,(R u121 Z2940 121)⟩,⟨⟨(R u110 (R u94 Z713 94) 110),(R (R (R Z4034 u8 8) u72 72) u120 120),(R u110 (R u94 Z713 94) 110),(R u110 (R u94 Z713 94) 110)⟩,⟨(R u91 Z1383 91),(R (R (R Z4864 u8 8) u72 72) u120 120),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R (R Z2404 u39 39) u45 45),(R (R Z7205 u34 34) u98 98),(R (R Z2404 u39 39) u45 45),(R (R Z2404 u39 39) u45 45)⟩,(R u121 Z3143 121)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3326,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z922,Z4328,Z922,Z922⟩,⟨(R u91 Z1585 91),(R Z6000 u104 104),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2648,(R Z7539 u104 104),Z2648,Z2648⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3579,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1094,Z4544,Z1094,Z1094⟩,⟨(R u101 Z1899 101),(R (R Z6796 u34 34) u98 98),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2815,(R (R Z7767 u34 34) u98 98),Z2815,Z2815⟩⟩,⟨⟨Z598,Z3859,Z598,Z598⟩,⟨Z1208,(R Z4712 u120 120),Z1208,Z1208⟩,⟨Z2252,(R (R Z7000 u34 34) u98 98),Z2252,Z2252⟩,(R u57 Z2956 57)⟩,⟨⟨Z755,Z4086,Z755,Z755⟩,⟨(R u27 Z1400 27),Z4906,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2442,(R (R Z7252 u34 34) u98 98),Z2442,Z2442⟩,(R u110 Z3201 110)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3382,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u91 Z977 91),Z4404,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1640,(R (R Z6312 u34 34) u98 98),Z1640,Z1640⟩,⟨Z2665,(R Z7608 u104 104),Z2665,Z2665⟩⟩,⟨⟨Z475,Z3690,Z475,Z475⟩,⟨(R u94 Z1126 94),Z4588,(R u94 Z1126 94),(R u94 Z1126 94)⟩,⟨(R u121 Z2102 121),(R (R Z6846 u34 34) u98 98),(R u121 Z2102 121),(R u121 Z2102 121)⟩,Z2861⟩,⟨⟨Z617,Z3886,Z617,Z617⟩,⟨(R Z1249 u120 120),(R (R (R Z4747 u8 8) u72 72) u120 120),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z2268,(R Z7087 u104 104),Z2268,Z2268⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z778,Z4126,Z778,Z778⟩,⟨Z1467,Z5330,Z1467,Z1467⟩,⟨(R u110 Z2474 110),(R Z7324 u104 104),(R u110 Z2474 110),(R u110 Z2474 110)⟩,Z3258⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3446,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1021,Z4452,Z1021,Z1021⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z6554 u34 34) u98 98),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R Z2694 u120 120),(R Z7664 u104 104),(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨Z507,Z3754,Z507,Z507⟩,⟨Z1144,Z4630,Z1144,Z1144⟩,⟨Z2193,Z6902,Z2193,Z2193⟩,Z2877⟩,⟨⟨Z682,(R (R Z4002 u8 8) u72 72),Z682,Z682⟩,⟨(R u94 Z1344 94),(R (R (R Z4795 u8 8) u72 72) u120 120),(R u94 Z1344 94),(R u94 Z1344 94)⟩,⟨(R u110 Z2361 110),(R Z7148 u104 104),(R u110 Z2361 110),(R u110 Z2361 110)⟩,Z3097⟩,⟨⟨Z807,Z4184,Z807,Z807⟩,⟨(R u94 Z1533 94),Z5736,(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R Z2562 u34 34),(R Z7403 u104 104),(R Z2562 u34 34),(R Z2562 u34 34)⟩,Z3275⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3306,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z878,Z4272,Z878,Z878⟩,⟨(R u27 Z1554 27),Z5850,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2623,(R Z7493 u104 104),Z2623,Z2623⟩⟩,⟨⟨(R Z294 u72 72),Z3547,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1044,Z4520,Z1044,Z1044⟩,⟨Z1837,Z6748,Z1837,Z1837⟩,⟨Z2771,(R (R (R Z7747 u34 34) u98 98) u104 104),Z2771,Z2771⟩⟩,⟨⟨Z576,Z3821,Z576,Z576⟩,⟨Z1190,(R Z4680 u120 120),Z1190,Z1190⟩,⟨Z2229,Z6968,Z2229,Z2229⟩,(R u121 Z2944 121)⟩,⟨⟨(R u110 (R u94 Z717 94) 110),(R (R Z4042 u8 8) u72 72),(R u110 (R u94 Z717 94) 110),(R u110 (R u94 Z717 94) 110)⟩,⟨(R u91 Z1388 91),(R (R Z4876 u8 8) u72 72),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2415,(R (R Z7217 u34 34) u98 98),Z2415,Z2415⟩,Z3155⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3341,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z931,(R Z4354 u120 120),Z931,Z931⟩,⟨(R u91 Z1592 91),(R (R Z6064 u34 34) u98 98),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2653,Z7571,Z2653,Z2653⟩⟩,⟨⟨Z406,Z3613,Z406,Z406⟩,⟨Z1099,Z4552,Z1099,Z1099⟩,⟨(R (R (R u101 Z1904 101) u102 102) u103 103),(R (R Z6808 u34 34) u98 98),(R (R (R u101 Z1904 101) u102 102) u103 103),(R (R (R u101 Z1904 101) u102 102) u103 103)⟩,⟨(R (R Z2830 u39 39) u53 53),(R Z7774 u104 104),(R (R Z2830 u39 39) u53 53),(R (R Z2830 u39 39) u53 53)⟩⟩,⟨⟨Z604,Z3863,Z604,Z604⟩,⟨Z1219,(R Z4720 u120 120),Z1219,Z1219⟩,⟨Z2256,Z7021,Z2256,Z2256⟩,(R u121 Z2976 121)⟩,⟨⟨Z760,Z4102,Z760,Z760⟩,⟨(R u91 Z1421 91),(R Z5038 u120 120),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2452,(R Z7257 u104 104),Z2452,Z2452⟩,Z3211⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3388,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z999,Z4416,Z999,Z999⟩,⟨(R u94 Z1644 94),(R (R Z6412 u34 34) u98 98),(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨Z2670,(R (R (R Z7644 u34 34) u98 98) u104 104),Z2670,Z2670⟩⟩,⟨⟨Z486,Z3696,Z486,Z486⟩,⟨(R u94 Z1130 94),Z4602,(R u94 Z1130 94),(R u94 Z1130 94)⟩,⟨(R (R Z2138 u34 34) u46 46),Z6852,(R (R Z2138 u34 34) u46 46),(R (R Z2138 u34 34) u46 46)⟩,Z2865⟩,⟨⟨(R (R Z642 u5 5) u45 45),(R (R Z3978 u8 8) u72 72),(R (R Z642 u5 5) u45 45),(R (R Z642 u5 5) u45 45)⟩,⟨(R (R Z1253 u72 72) u120 120),(R (R Z4758 u8 8) u72 72),(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨Z2273,(R Z7110 u104 104),Z2273,Z2273⟩,Z3052⟩,⟨⟨Z784,Z4138,Z784,Z784⟩,⟨(R u94 Z1477 94),Z5379,(R u94 Z1477 94),(R u94 Z1477 94)⟩,⟨Z2488,Z7339,Z2488,Z2488⟩,Z3263⟩⟩,⟨⟨⟨Z183,Z3475,Z183,Z183⟩,⟨Z1027,Z4460,Z1027,Z1027⟩,⟨(R (R Z1787 u33 33) u39 39),(R (R Z6559 u34 34) u98 98),(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨(R Z2698 u120 120),Z7678,(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨Z511,Z3762,Z511,Z511⟩,⟨Z1158,Z4638,Z1158,Z1158⟩,⟨Z2201,Z6917,Z2201,Z2201⟩,Z2881⟩,⟨⟨(R u110 Z701 110),(R (R Z4010 u8 8) u72 72),(R u110 Z701 110),(R u110 Z701 110)⟩,⟨(R u94 Z1351 94),(R (R Z4803 u8 8) u72 72),(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨(R u110 Z2374 110),(R (R Z7178 u34 34) u98 98),(R u110 Z2374 110),(R u110 Z2374 110)⟩,Z3101⟩,⟨⟨Z816,Z4214,Z816,Z816⟩,⟨(R u94 Z1538 94),Z5763,(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨Z2574,Z7431,Z2574,Z2574⟩,Z3279⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3284,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z826,(R Z4238 u120 120),Z826,Z826⟩,⟨(R u94 Z1543 94),(R Z5775 u120 120),(R u94 Z1543 94),(R u94 Z1543 94)⟩,⟨(R Z2588 u98 98),(R (R Z7449 u34 34) u98 98),(R Z2588 u98 98),(R Z2588 u98 98)⟩⟩,⟨⟨Z191,Z3509,Z191,Z191⟩,⟨Z1032,Z4470,Z1032,Z1032⟩,⟨Z1815,Z6588,Z1815,Z1815⟩,⟨(R u101 Z2736 101),(R (R Z7734 u34 34) u98 98),(R u101 Z2736 101),(R u101 Z2736 101)⟩⟩,⟨⟨(R u91 Z541 91),Z3783,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1177,Z4650,Z1177,Z1177⟩,⟨Z2214,Z6947,Z2214,Z2214⟩,(R u121 Z2931 121)⟩,⟨⟨(R u110 Z706 110),(R (R Z4020 u8 8) u72 72),(R u110 Z706 110),(R u110 Z706 110)⟩,⟨(R u27 Z1374 27),(R (R Z4849 u8 8) u72 72),(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u110 (R Z2381 u102 102) 110),Z7188,(R u110 (R Z2381 u102 102) 110),(R u110 (R Z2381 u102 102) 110)⟩,(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3314 u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z901,Z4304,Z901,Z901⟩,⟨(R u27 Z1565 27),(R Z5863 u120 120),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2639,(R (R Z7522 u34 34) u98 98),Z2639,Z2639⟩⟩,⟨⟨Z300,Z3568,Z300,Z300⟩,⟨Z1070,Z4530,Z1070,Z1070⟩,⟨Z1864,Z6759,Z1864,Z1864⟩,⟨(R (R Z2802 u102 102) u120 120),(R (R Z7759 u34 34) u98 98),(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩⟩,⟨⟨Z589,Z3828,Z589,Z589⟩,⟨Z1197,(R Z4694 u120 120),Z1197,Z1197⟩,⟨Z2239,(R (R Z6992 u34 34) u98 98),Z2239,Z2239⟩,(R u57 Z2949 57)⟩,⟨⟨Z733,Z4062,Z733,Z733⟩,⟨(R u91 Z1393 91),(R (R Z4888 u8 8) u72 72),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2430 u103 103),(R Z7230 u104 104),(R Z2430 u103 103),(R Z2430 u103 103)⟩,(R u110 Z3192 110)⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3357,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨Z936,Z4364,Z936,Z936⟩,⟨Z1615,(R (R Z6194 u34 34) u98 98),Z1615,Z1615⟩,⟨Z2658,(R (R Z7590 u34 34) u98 98),Z2658,Z2658⟩⟩,⟨⟨(R u65 Z443 65),Z3642,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1108,Z4566,Z1108,Z1108⟩,⟨Z2028,Z6826,Z2028,Z2028⟩,⟨Z2850,(R Z7812 u104 104),Z2850,Z2850⟩⟩,⟨⟨Z610,Z3874,Z610,Z610⟩,⟨(R Z1226 u8 8),Z4732,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z2261,Z7051,Z2261,Z2261⟩,(R u121 Z2981 121)⟩,⟨⟨Z771,Z4112,Z771,Z771⟩,⟨(R u91 Z1426 91),Z5083,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u110 Z2462 110),(R Z7271 u104 104),(R u110 Z2462 110),(R u110 Z2462 110)⟩,Z3240⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3417,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1008,Z4430,Z1008,Z1008⟩,⟨Z1649,(R (R Z6536 u34 34) u98 98),Z1649,Z1649⟩,⟨Z2681,(R (R Z7650 u34 34) u98 98),Z2681,Z2681⟩⟩,⟨⟨Z496,Z3719,Z496,Z496⟩,⟨(R u94 Z1135 94),Z4612,(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨(R u110 Z2150 110),(R Z6862 u104 104),(R u110 Z2150 110),(R u110 Z2150 110)⟩,Z2870⟩,⟨⟨Z668,(R (R Z3988 u8 8) u72 72),Z668,Z668⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R (R Z4780 u8 8) u72 72) u120 120),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u110 (R u101 Z2310 101) 110),(R (R Z7132 u34 34) u98 98),(R u110 (R u101 Z2310 101) 110),(R u110 (R u101 Z2310 101) 110)⟩,Z3076⟩,⟨⟨Z796,Z4162,Z796,Z796⟩,⟨Z1499,Z5468,Z1499,Z1499⟩,⟨(R u121 Z2525 121),(R (R Z7358 u34 34) u98 98),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3268⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3293,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z830,Z4246,Z830,Z830⟩,⟨(R u94 Z1547 94),(R Z5783 u120 120),(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨(R Z2593 u98 98),(R Z7463 u104 104),(R Z2593 u98 98),(R Z2593 u98 98)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3521,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1036,Z4486,Z1036,Z1036⟩,⟨Z1824,Z6717,Z1824,Z1824⟩,⟨(R u101 Z2745 101),(R (R Z7739 u34 34) u98 98),(R u101 Z2745 101),(R u101 Z2745 101)⟩⟩,⟨⟨(R u91 Z550 91),Z3792,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1182,Z4662,Z1182,Z1182⟩,⟨Z2221,Z6954,Z2221,Z2221⟩,(R u121 Z2937 121)⟩,⟨⟨(R u110 Z710 110),(R (R Z4028 u8 8) u72 72),(R u110 Z710 110),(R u110 Z710 110)⟩,⟨(R u91 Z1380 91),(R (R Z4860 u8 8) u72 72),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2392,Z7197,Z2392,Z2392⟩,(R u121 Z3137 121)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3319,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z913,Z4318,Z913,Z913⟩,⟨(R u27 Z1572 27),Z5963,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2645,(R (R Z7527 u34 34) u98 98),Z2645,Z2645⟩⟩,⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),Z3574,(R (R (R Z324 u5 5) u8 8) u39 39),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨Z1091,(R Z4538 u120 120),Z1091,Z1091⟩,⟨(R Z1869 u104 104),(R (R Z6783 u34 34) u98 98),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2806,(R (R Z7764 u34 34) u98 98),Z2806,Z2806⟩⟩,⟨⟨Z593,Z3835,Z593,Z593⟩,⟨Z1201,Z4704,Z1201,Z1201⟩,⟨Z2248,(R (R Z6997 u34 34) u98 98),Z2248,Z2248⟩,(R u57 Z2953 57)⟩,⟨⟨Z752,Z4080,Z752,Z752⟩,⟨(R u27 Z1397 27),(R (R (R Z4900 u8 8) u72 72) u120 120),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2435,(R (R Z7248 u34 34) u98 98),Z2435,Z2435⟩,(R u110 Z3198 110)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3375,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u91 Z967 91),Z4386,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z1628 u30 30),(R (R Z6254 u34 34) u98 98),(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨Z2662,(R (R Z7595 u34 34) u98 98),Z2662,Z2662⟩⟩,⟨⟨Z459,Z3649,Z459,Z459⟩,⟨(R u94 Z1123 94),Z4578,(R u94 Z1123 94),(R u94 Z1123 94)⟩,⟨(R u121 Z2093 121),(R (R Z6843 u34 34) u98 98),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R (R Z2857 u103 103) u120 120),(R Z7817 u104 104),(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩⟩,⟨⟨Z614,Z3880,Z614,Z614⟩,⟨Z1232,(R (R Z4737 u8 8) u72 72),Z1232,Z1232⟩,⟨Z2265,(R (R Z7072 u34 34) u98 98),Z2265,Z2265⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z775,Z4120,Z775,Z775⟩,⟨(R u91 Z1430 91),Z5149,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2468,Z7300,Z2468,Z2468⟩,Z3247⟩⟩,⟨⟨⟨Z161,Z3441,Z161,Z161⟩,⟨Z1014,Z4446,Z1014,Z1014⟩,⟨Z1657,(R (R Z6542 u34 34) u98 98),Z1657,Z1657⟩,⟨Z2688,(R Z7660 u104 104),Z2688,Z2688⟩⟩,⟨⟨Z500,Z3750,Z500,Z500⟩,⟨(R u94 Z1139 94),Z4620,(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨(R Z2167 u98 98),Z6889,(R Z2167 u98 98),(R Z2167 u98 98)⟩,Z2874⟩,⟨⟨Z672,(R (R Z3996 u8 8) u72 72),Z672,Z672⟩,⟨(R Z1329 u30 30),(R (R Z4789 u8 8) u72 72),(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨(R u101 Z2317 101),(R (R Z7136 u34 34) u98 98),(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3094⟩,⟨⟨(R Z802 u8 8),(R Z4176 u120 120),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u94 Z1530 94),(R Z5689 u120 120),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨Z2548,(R Z7373 u104 104),Z2548,Z2548⟩,Z3272⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3300,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u65 Z866 65),Z4260,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u94 Z1551 94),(R Z5847 u120 120),(R u94 Z1551 94),(R u94 Z1551 94)⟩,⟨Z2616,Z7469,Z2616,Z2616⟩⟩,⟨⟨(R u38 Z267 38),Z3531,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1040,Z4514,Z1040,Z1040⟩,⟨Z1828,Z6731,Z1828,Z1828⟩,⟨Z2766,(R (R (R Z7744 u34 34) u98 98) u104 104),Z2766,Z2766⟩⟩,⟨⟨(R u91 Z558 91),Z3811,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1187,Z4670,Z1187,Z1187⟩,⟨Z2225,(R Z6963 u104 104),Z2225,Z2225⟩,(R u121 Z2941 121)⟩,⟨⟨(R u94 Z714 94),(R (R (R Z4036 u8 8) u72 72) u120 120),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R u91 Z1384 91),(R (R Z4865 u8 8) u72 72),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R (R Z2406 u39 39) u45 45),(R Z7207 u104 104),(R (R Z2406 u39 39) u45 45),(R (R Z2406 u39 39) u45 45)⟩,(R u121 Z3144 121)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3331,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z924,Z4342,Z924,Z924⟩,⟨(R u91 Z1586 91),(R (R Z6061 u34 34) u98 98),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2649,(R Z7543 u104 104),Z2649,Z2649⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3589,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1095,Z4546,Z1095,Z1095⟩,⟨(R u101 Z1901 101),(R Z6798 u104 104),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2824,(R Z7769 u104 104),Z2824,Z2824⟩⟩,⟨⟨Z600,Z3860,Z600,Z600⟩,⟨Z1210,(R Z4714 u120 120),Z1210,Z1210⟩,⟨Z2253,(R Z7009 u104 104),Z2253,Z2253⟩,(R u121 Z2973 121)⟩,⟨⟨Z757,Z4090,Z757,Z757⟩,⟨(R u27 Z1401 27),Z4946,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2443,(R (R Z7253 u34 34) u98 98),Z2443,Z2443⟩,(R u94 Z3202 94)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3384,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u91 Z979 91),(R Z4406 u120 120),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1641,(R (R Z6362 u34 34) u98 98),Z1641,Z1641⟩,⟨Z2666,(R Z7609 u104 104),Z2666,Z2666⟩⟩,⟨⟨Z478,Z3691,Z478,Z478⟩,⟨Z1127,Z4590,Z1127,Z1127⟩,⟨(R u121 Z2106 121),(R (R Z6847 u34 34) u98 98),(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z2862⟩,⟨⟨Z618,Z3891,Z618,Z618⟩,⟨(R (R Z1250 u72 72) u120 120),(R (R Z4750 u8 8) u72 72),(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨Z2269,(R (R Z7097 u34 34) u98 98),Z2269,Z2269⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z780,Z4130,Z780,Z780⟩,⟨(R Z1469 u30 30),Z5376,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u110 Z2477 110),(R (R Z7333 u34 34) u98 98),(R u110 Z2477 110),(R u110 Z2477 110)⟩,Z3259⟩⟩,⟨⟨⟨Z165,Z3449,Z165,Z165⟩,⟨Z1022,(R Z4454 u120 120),Z1022,Z1022⟩,⟨Z1765,(R (R Z6556 u34 34) u98 98),Z1765,Z1765⟩,⟨(R Z2695 u120 120),(R Z7665 u104 104),(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨Z508,Z3755,Z508,Z508⟩,⟨Z1148,Z4632,Z1148,Z1148⟩,⟨Z2194,(R (R Z6907 u34 34) u98 98),Z2194,Z2194⟩,Z2878⟩,⟨⟨Z698,(R (R Z4004 u8 8) u72 72),Z698,Z698⟩,⟨(R u94 Z1345 94),(R (R Z4799 u8 8) u72 72),(R u94 Z1345 94),(R u94 Z1345 94)⟩,⟨(R u110 Z2367 110),Z7153,(R u110 Z2367 110),(R u110 Z2367 110)⟩,Z3098⟩,⟨⟨Z809,Z4186,Z809,Z809⟩,⟨(R u94 Z1534 94),(R Z5747 u120 120),(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨Z2563,(R (R Z7413 u34 34) u98 98),Z2563,Z2563⟩,Z3276⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3309,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z883,Z4286,Z883,Z883⟩,⟨(R u27 Z1558 27),Z5851,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2626,Z7498,Z2626,Z2626⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3548,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨(R (R Z1065 u5 5) u53 53),Z4522,(R (R Z1065 u5 5) u53 53),(R (R Z1065 u5 5) u53 53)⟩,⟨Z1838,Z6749,Z1838,Z1838⟩,⟨(R Z2775 u53 53),(R (R Z7749 u34 34) u98 98),(R Z2775 u53 53),(R Z2775 u53 53)⟩⟩,⟨⟨Z578,Z3822,Z578,Z578⟩,⟨Z1193,Z4682,Z1193,Z1193⟩,⟨Z2233,(R (R Z6972 u34 34) u98 98),Z2233,Z2233⟩,(R u121 Z2945 121)⟩,⟨⟨Z724,(R (R Z4044 u8 8) u72 72),Z724,Z724⟩,⟨(R u91 Z1389 91),(R (R Z4877 u8 8) u72 72),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2418,(R Z7219 u104 104),Z2418,Z2418⟩,Z3158⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3351,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z932,(R Z4356 u120 120),Z932,Z932⟩,⟨(R u91 Z1596 91),(R Z6070 u104 104),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2654,Z7574,Z2654,Z2654⟩⟩,⟨⟨(R u1 Z411 1),Z3614,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1101,Z4554,Z1101,Z1101⟩,⟨(R u38 (R u37 Z1908 37) 38),(R Z6810 u104 104),(R u38 (R u37 Z1908 37) 38),(R u38 (R u37 Z1908 37) 38)⟩,⟨(R Z2831 u39 39),(R Z7775 u104 104),(R Z2831 u39 39),(R Z2831 u39 39)⟩⟩,⟨⟨Z605,Z3864,Z605,Z605⟩,⟨(R Z1222 u8 8),Z4722,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2257,Z7037,Z2257,Z2257⟩,(R u121 Z2977 121)⟩,⟨⟨Z761,Z4104,Z761,Z761⟩,⟨(R u91 Z1422 91),Z5041,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2453,(R Z7265 u104 104),Z2453,Z2453⟩,Z3219⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3390,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1001,Z4418,Z1001,Z1001⟩,⟨(R u94 Z1645 94),(R Z6420 u104 104),(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨Z2672,(R (R Z7645 u34 34) u98 98),Z2672,Z2672⟩⟩,⟨⟨Z488,Z3708,Z488,Z488⟩,⟨Z1131,Z4604,Z1131,Z1131⟩,⟨(R Z2140 u46 46),(R Z6856 u104 104),(R Z2140 u46 46),(R Z2140 u46 46)⟩,Z2866⟩,⟨⟨(R (R Z644 u5 5) u45 45),(R (R Z3980 u8 8) u72 72),(R (R Z644 u5 5) u45 45),(R (R Z644 u5 5) u45 45)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z4765 u8 8) u72 72),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2274,Z7111,Z2274,Z2274⟩,Z3069⟩,⟨⟨Z787,Z4146,Z787,Z787⟩,⟨(R u94 Z1481 94),(R Z5404 u120 120),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u57 Z2490 57),Z7340,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3264⟩⟩,⟨⟨⟨Z187,Z3489,Z187,Z187⟩,⟨Z1028,Z4462,Z1028,Z1028⟩,⟨(R (R Z1788 u33 33) u39 39),(R (R Z6560 u34 34) u98 98),(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨(R Z2699 u120 120),Z7680,(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨Z512,Z3763,Z512,Z512⟩,⟨Z1164,Z4640,Z1164,Z1164⟩,⟨Z2203,(R (R Z6922 u34 34) u98 98),Z2203,Z2203⟩,Z2885⟩,⟨⟨Z702,(R (R Z4012 u8 8) u72 72),Z702,Z702⟩,⟨(R u94 Z1352 94),(R (R (R Z4809 u8 8) u72 72) u120 120),(R u94 Z1352 94),(R u94 Z1352 94)⟩,⟨(R u110 (R Z2376 u102 102) 110),(R Z7180 u104 104),(R u110 (R Z2376 u102 102) 110),(R u110 (R Z2376 u102 102) 110)⟩,Z3102⟩,⟨⟨Z819,Z4218,Z819,Z819⟩,⟨(R u94 Z1539 94),(R Z5764 u120 120),(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨Z2578,(R (R Z7444 u34 34) u98 98),Z2578,Z2578⟩,Z3280⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29594 ok29594)
