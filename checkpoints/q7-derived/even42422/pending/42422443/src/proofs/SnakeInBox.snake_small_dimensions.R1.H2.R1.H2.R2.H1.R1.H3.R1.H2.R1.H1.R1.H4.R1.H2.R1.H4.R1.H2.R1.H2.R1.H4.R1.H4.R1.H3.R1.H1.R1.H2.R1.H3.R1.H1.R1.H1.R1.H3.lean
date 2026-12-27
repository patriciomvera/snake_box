import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s37224 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277089) (lf 6493974574551758274586) (lf 57349)) (node (lf 55528894341157) (lf 864793392700719162) (lf 8781650099156684619868) (lf 55528894341157)) (node (lf 35738222026797) (lf 9150666030031676768320) (lf 35738222026797) (lf 35738222026797)) (node (lf 131407143297191) (lf 120955406614536) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 110512261243017) (lf 3457393) (lf 6494019613846566944800) (lf 110512261243017)) (node (lf 102816082665643) (lf 7379481339386699038744) (lf 102816082665643) (lf 102816082665643)) (node (lf 96718788228421268019740704) (lf 103366105989134) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 132507192107185) (lf 7305676342096147333132) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 2080579607) (lf 774706006654812190) (lf 8707863092075386617892) (lf 2080579607)) (node (lf 97318524510375) (lf 1116988373152940060) (lf 97318524510375) (lf 97318524510375)) (node (lf 13893181585) (lf 1153018270220443696) (lf 13893181585) (lf 13893181585)) (node (lf 17114833147) (lf 84668301131790) (lf 17114833147) (lf 17114833147))) (node (node (lf 51131384569877) (lf 1135043454868357240) (lf 120958090969136) (lf 51131384569877)) (node (lf 134702322458773) (lf 954855486422417448) (lf 134702322458773) (lf 134702322458773)) (node (lf 9224371956933029675162) (lf 1071931485486956552) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 70927023611969) (lf 8191048004439824875540) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 1335443) (lf 3178801) (lf 765696604954247194) (lf 1335443)) (node (lf 125905692565637) (lf 116557897007188) (lf 125905692565637) (lf 125905692565637)) (node (lf 68723570745373) (lf 1135043453861691488) (lf 68723570745373) (lf 68723570745373)) (node (lf 68727060930661) (lf 1062926485121253388) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1215997190170861574) (lf 3539325) (lf 8781496943784004911136) (lf 1215997190170861574)) (node (lf 33538124898341) (lf 963853889584152600) (lf 33538124898341) (lf 33538124898341)) (node (lf 7121298999747529801888) (lf 1112492472388780058) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 2023651) (lf 9445525676248111906828) (lf 2023651) (lf 2023651))) (node (node (lf 84628054144109948558278664) (lf 837764098019508268) (lf 103365502009386) (lf 84628054144109948558278664)) (node (lf 35737416605737) (lf 105559559241756) (lf 35737416605737) (lf 35737416605737)) (node (lf 14832804051) (lf 1112519963132674118) (lf 14832804051) (lf 14832804051)) (node (lf 114852675792886373586534460) (lf 765702099425329166) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 122606352326807) (lf 102264245534748) (lf 8781541995173441486908) (lf 122606352326807)) (node (lf 1466519) (lf 8855274919476792344620) (lf 1466519) (lf 1466519)) (node (lf 69825498701855) (lf 8707556831907562078216) (lf 69825498701855) (lf 69825498701855)) (node (lf 141304358904001) (lf 8707601874500905631764) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 11074183301) (lf 3350935) (lf 8707709964190497603610) (lf 11074183301)) (node (lf 11745419427) (lf 1135043455203901560) (lf 11745419427) (lf 11745419427)) (node (lf 9298023808194401697964) (lf 1071955126732570632) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1135037413930598572) (lf 6051225687487578062860) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1204243) (lf 136349106659448) (lf 8117333094534983532580) (lf 1204243)) (node (lf 97318390292645) (lf 1035914782559158300) (lf 97318390292645) (lf 97318390292645)) (node (lf 1468220762355195910) (lf 990890335050367008) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 7852564565) (lf 9395961868) (lf 7852564565) (lf 7852564565))) (node (node (lf 1269787) (lf 1135002772938129454) (lf 8707854088174666743850) (lf 1269787)) (node (lf 106114751766697) (lf 138546787385372) (lf 106114751766697) (lf 106114751766697)) (node (lf 1108007568553853078) (lf 1112519964609069148) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9445872513900345131196) (lf 990888681219162126) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 35736342732825) (lf 86871083057182) (lf 13288276038) (lf 35736342732825)) (node (lf 12953526453) (lf 1080958476085887020) (lf 12953526453) (lf 12953526453)) (node (lf 70925010329693) (lf 8117333079141820743688) (lf 70925010329693) (lf 70925010329693)) (node (lf 3227913) (lf 8117414150532183326740) (lf 3227913) (lf 3227913)))) (node (node (node (lf 22541666164743) (lf 3342685) (lf 8781641055673546145818) (lf 22541666164743)) (node (lf 101716705222793) (lf 6198817661073102192664) (lf 101716705222793) (lf 101716705222793)) (node (lf 17114341567) (lf 1112497969007476748) (lf 17114341567) (lf 17114341567)) (node (lf 140203773452463) (lf 8117288045344570212364) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 83418980840616371656237074) (lf 92368305192988) (lf 8781496945983028166692) (lf 83418980840616371656237074)) (node (lf 103915460010125) (lf 810742494416699420) (lf 103915460010125) (lf 103915460010125)) (node (lf 1925327) (lf 93466475036714) (lf 1925327) (lf 1925327)) (node (lf 2023655) (lf 8781713105571002810380) (lf 2023655) (lf 2023655))) (node (node (lf 33537319477275) (lf 1117002668079775816) (lf 8707709976285125509168) (lf 33537319477275)) (node (lf 483379) (lf 7895981169550786134046) (lf 483379) (lf 483379)) (node (lf 66526426865689) (lf 6936606350433440595976) (lf 66526426865689) (lf 66526426865689)) (node (lf 140203773386943) (lf 130849266401294) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 105563922088080) (lf 954857688666898476) (lf 999920069864292440) (lf 105563922088080)) (node (lf 94905178124558541550665754) (lf 7084387492795500675124) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15772442787) (lf 8707709954294892953608) (lf 15772442787) (lf 15772442787)) (node (lf 3195157) (lf 8191345242015231868948) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 286727) (lf 3227941) (lf 87971265249306) (lf 286727)) (node (lf 88255274414894044227608580) (lf 1116994971833925690) (lf 140752253354076) (lf 88255274414894044227608580)) (node (lf 33539064504349) (lf 9150548940839411433544) (lf 33539064504349) (lf 33539064504349)) (node (lf 1108016365720617126) (lf 122054918258696) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 7379454317793297612932) (lf 3375481) (lf 93469226123296) (lf 7379454317793297612932)) (node (lf 129205167038635) (lf 8855247886883911794712) (lf 129205167038635) (lf 129205167038635)) (node (lf 141300197744829) (lf 1466382) (lf 141300197744829) (lf 141300197744829)) (node (lf 17248952557) (lf 93467883945996) (lf 17248952557) (lf 17248952557))) (node (node (lf 14429659287) (lf 900806796221415454) (lf 140748495257636) (lf 14429659287)) (node (lf 131404458746027) (lf 98962489376796) (lf 131404458746027) (lf 131404458746027)) (node (lf 131955221397648) (lf 103362079686716) (lf 131955221397648) (lf 131955221397648)) (node (lf 17114816747) (lf 1071941381091704846) (lf 17114816747) (lf 17114816747))) (node (node (lf 18144022454287) (lf 711652313672171544) (lf 122057602613296) (lf 18144022454287)) (node (lf 9002839869819446395028) (lf 1116985074618466344) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 68725987057693) (lf 7305577260705321746440) (lf 68725987057693) (lf 68725987057693)) (node (lf 70926889525345) (lf 9445426601454356086804) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 1409359877) (lf 3309873) (lf 6936768489915630878746) (lf 1409359877)) (node (lf 8412490009117514285188) (lf 117657408634966) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 95509714830349899516968988) (lf 806229004821676040) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 139104396091627) (lf 6051198665889813790732) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1215997190170861574) (lf 3441023) (lf 10738139168) (lf 1215997190170861574)) (node (lf 59927477723179) (lf 1080947480969609240) (lf 59927477723179) (lf 59927477723179)) (node (lf 9445602264933327044768) (lf 135800021516314) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 2056403) (lf 103363488743436) (lf 2056403) (lf 2056403))) (node (node (lf 84122774184073) (lf 1080958477897957420) (lf 8117459198623085019178) (lf 84122774184073)) (node (lf 11215908654132681343016) (lf 1080973869248479260) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14832803989) (lf 2023512) (lf 14832803989) (lf 14832803989)) (node (lf 139105067180221) (lf 999889283538255886) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 855771900802187414) (lf 9664462876) (lf 1062952873400926268) (lf 855771900802187414)) (node (lf 1368215) (lf 7896071249239915102252) (lf 1368215) (lf 1368215)) (node (lf 1576329145255452702) (lf 87970057289736) (lf 1576329145255452702) (lf 1576329145255452702)) (node (lf 1157564759124410608) (lf 8707628896098669903892) (lf 1157564759124410608) (lf 1157564759124410608)))) (node (node (node (lf 1006706695) (lf 3522881) (lf 108861986488346) (lf 1006706695)) (node (lf 15503515783) (lf 756688302966538264) (lf 15503515783) (lf 15503515783)) (node (lf 1135012671898681516) (lf 806229005090111500) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 62129856897071) (lf 7305604284502109274124) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 10403094675) (lf 711652313336627224) (lf 8781415881189735350308) (lf 10403094675)) (node (lf 103915460059301) (lf 1144001175226662940) (lf 103915460059301) (lf 103915460059301)) (node (lf 1035945575865450695) (lf 1153057305031344160) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 16712114357) (lf 8191345237617185357836) (lf 16712114357) (lf 16712114357))) (node (node (lf 1270031589472165906) (lf 102263910301754) (lf 8781650071668893925418) (lf 1270031589472165906)) (node (lf 132504104607917) (lf 1144039658134208540) (lf 132504104607917) (lf 132504104607917)) (node (lf 48934106603545) (lf 1112518865231642718) (lf 48934106603545) (lf 48934106603545)) (node (lf 9445872510601273245884) (lf 1153018270220419086) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 10625612834976808796184) (lf 1144001176435408926) (lf 8191345269503022563398) (lf 10625612834976808796184)) (node (lf 12953526441) (lf 9150666019036560490540) (lf 12953526441) (lf 12953526441)) (node (lf 70925010329633) (lf 8781415865796572561416) (lf 70925010329633) (lf 70925010329633)) (node (lf 3178765) (lf 8117459186528457113620) (lf 3178765) (lf 3178765)))) (node (node (node (lf 9740205152083657170950) (lf 3277151) (lf 8781650062872800903194) (lf 9740205152083657170950)) (node (lf 828755251310133384) (lf 711652310450946072) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 12819226783) (lf 1112511163147206668) (lf 12819226783) (lf 12819226783)) (node (lf 9372026984762365821102) (lf 6272631652368769122316) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 117108257235091) (lf 102263909990428) (lf 8781541981979301953572) (lf 117108257235091)) (node (lf 6936768500368374268044) (lf 954857684640038940) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1925259) (lf 16577282090) (lf 1925259) (lf 1925259)) (node (lf 13872528070710259515480) (lf 720657306387382286) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 51129237069845) (lf 1135023663659057236) (lf 8191246178216592326704) (lf 51129237069845)) (node (lf 1466531) (lf 864777996316704798) (lf 1466531) (lf 1466531)) (node (lf 66526426767385) (lf 76974940848136) (lf 66526426767385) (lf 66526426767385)) (node (lf 9445881518900173848766) (lf 1071977664975962126) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 2885984291) (lf 1135001673762045996) (lf 1153042459476590680) (lf 2885984291)) (node (lf 103916399583387) (lf 864793389479493690) (lf 103916399583387) (lf 103916399583387)) (node (lf 15906676963) (lf 8191246156226359771144) (lf 15906676963) (lf 15906676963)) (node (lf 3424537) (lf 9445723839029763080212) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1138821) (lf 3408169) (lf 6936714446720102334490) (lf 1138821)) (node (lf 125905692565667) (lf 105562780729408) (lf 8781713150650979549278) (lf 125905692565667)) (node (lf 68723570860061) (lf 1117009263874277460) (lf 68723570860061) (lf 68723570860061)) (node (lf 15906726059) (lf 140746616209416) (lf 15906726059) (lf 15906726059))) (node (node (lf 1269899) (lf 3473785) (lf 8191147090228696973344) (lf 1269899)) (node (lf 8633913991695816810634) (lf 900803494800850968) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 106115557171377) (lf 135805658841102) (lf 106115557171377) (lf 106115557171377)) (node (lf 1153054011731837104) (lf 6936768482219049484300) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 14429708439) (lf 1116979578335592478) (lf 792726998811541546) (lf 14429708439)) (node (lf 1071961176731410598) (lf 954865381221548060) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14698586323) (lf 12617932860) (lf 14698586323) (lf 14698586323)) (node (lf 16846119099) (lf 792721498568917006) (lf 16846119099) (lf 16846119099))) (node (node (lf 52229017165839) (lf 864774701003046936) (lf 129754184122416) (lf 52229017165839)) (node (lf 93696104730989123072213014) (lf 8855220876281263800364) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 138553297944788) (lf 81372987424776) (lf 138553297944788) (lf 138553297944788)) (node (lf 70926621089857) (lf 8117288049742616723476) (lf 70926621089857) (lf 70926621089857)))) (node (node (node (lf 2483200005) (lf 3473719) (lf 96767358402586) (lf 2483200005)) (node (lf 1368103) (lf 131951059927136) (lf 1368103) (lf 1368103)) (node (lf 103916399665325) (lf 1112497968739041288) (lf 103916399665325) (lf 103916399665325)) (node (lf 139104127639725) (lf 666609716570521612) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 97317584773261) (lf 86871083409438) (lf 8707854082677108604960) (lf 97317584773261)) (node (lf 59926672416805) (lf 774706000279355420) (lf 59926672416805) (lf 59926672416805)) (node (lf 15369576581) (lf 16577151002) (lf 15369576581) (lf 15369576581)) (node (lf 1728691) (lf 8117459182130410602508) (lf 1728691) (lf 1728691))) (node (node (lf 101715094446217) (lf 837765197531136046) (lf 990885382684606506) (lf 101715094446217)) (node (lf 106114751783085) (lf 1117009263874179100) (lf 106114751783085) (lf 106114751783085)) (node (lf 1761367) (lf 140746079264856) (lf 1761367) (lf 1761367)) (node (lf 141304224653533) (lf 846770192460890126) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 999903581552459926) (lf 139647641436188) (lf 8707854098070271393852) (lf 999903581552459926)) (node (lf 1515577) (lf 900814489917128748) (lf 1515577) (lf 1515577)) (node (lf 140202699579551) (lf 738665111585325064) (lf 140202699579551) (lf 140202699579551)) (node (lf 1157563659344281792) (lf 792714904183635988) (lf 1157563659344281792) (lf 1157563659344281792)))) (node (node (node (lf 4764852231) (lf 3260743) (lf 999883785980543002) (lf 4764852231)) (node (lf 10920724719606218145828) (lf 864774695634042904) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 8523358271) (lf 1112479277309526028) (lf 8523358271) (lf 8523358271)) (node (lf 132507192090855) (lf 84671790792716) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 14161240211) (lf 864774700667502616) (lf 8117360116132747804708) (lf 14161240211)) (node (lf 130304812884139) (lf 864783491727163420) (lf 130304812884139) (lf 130304812884139)) (node (lf 1035945575865442438) (lf 90167940153380) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 16443547861) (lf 9445723834631716569100) (lf 16443547861) (lf 16443547861))) (node (node (lf 120409073901723) (lf 963875882702389312) (lf 140748897910826) (lf 120409073901723)) (node (lf 132503030800529) (lf 1144050653250650140) (lf 132503030800529) (lf 132503030800529)) (node (lf 66526426882121) (lf 15973376110) (lf 66526426882121) (lf 66526426882121)) (node (lf 115457138711704186634616894) (lf 1071960072789655566) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 10625756967207516209176) (lf 954855489643642920) (lf 9445723866517553774662) (lf 10625756967207516209176)) (node (lf 16711622825) (lf 7084387489496965791790) (lf 16711622825) (lf 16711622825)) (node (lf 70925010280481) (lf 8191147077034557440008) (lf 70925010280481) (lf 70925010280481)) (node (lf 3293453) (lf 8781541973183208931348) (lf 3293453) (lf 3293453)))) (node (node (node (lf 92919001325703) (lf 3440993) (lf 8781713113267584204826) (lf 92919001325703)) (node (lf 32438747504683) (lf 6641602569237720039448) (lf 32438747504683) (lf 32438747504683)) (node (lf 35738221944865) (lf 1112518859728715788) (lf 35738221944865) (lf 35738221944865)) (node (lf 70926084202605) (lf 738667310608580620) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 117110136316053) (lf 117657073008668) (lf 1062939679261392932) (lf 117110136316053)) (node (lf 8707709974640019669132) (lf 1116987273641295900) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 892941) (lf 1112497971423395888) (lf 892941) (lf 892941)) (node (lf 140754200477940) (lf 990873288056143886) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 18143888187405) (lf 126453166162016) (lf 9445624775231123537968) (lf 18143888187405)) (node (lf 33538661720085) (lf 1026907583170740254) (lf 33538661720085) (lf 33538661720085)) (node (lf 14832853203) (lf 666607512983814152) (lf 14832853203) (lf 14832853203)) (node (lf 70927023841393) (lf 15972810766) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 15235063971) (lf 864786795630952494) (lf 15838576728) (lf 15235063971)) (node (lf 138001260044443) (lf 9150485886046581620800) (lf 138001260044443) (lf 138001260044443)) (node (lf 134706081079461) (lf 9445624753240890982408) (lf 134706081079461) (lf 134706081079461)) (node (lf 3244315) (lf 9445732846229017837588) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 1204359) (lf 3162411) (lf 8781388854094412939290) (lf 1204359)) (node (lf 99517145063557) (lf 963880281084444744) (lf 9445804952201567518828) (lf 99517145063557)) (node (lf 35738221912093) (lf 9372062999808240975958) (lf 35738221912093) (lf 35738221912093)) (node (lf 15772442795) (lf 846753699786244108) (lf 15772442795) (lf 15772442795))) (node (node (lf 95117487743109) (lf 3375485) (lf 846764696781946912) (lf 95117487743109)) (node (lf 26941055131685) (lf 9371846792941266337816) (lf 26941055131685) (lf 26941055131685)) (node (lf 106115288670369) (lf 990890334245060628) (lf 106115288670369) (lf 106115288670369)) (node (lf 2007267) (lf 8191147079233580695564) (lf 2007267) (lf 2007267))) (node (node (lf 18143619751945) (lf 954855489308098600) (lf 8707655929791062081578) (lf 18143619751945)) (node (lf 35737416622125) (lf 1135009369000722460) (lf 35737416622125) (lf 35737416622125)) (node (lf 14698569875) (lf 1112511167039520838) (lf 14698569875) (lf 14698569875)) (node (lf 70926889492541) (lf 990879885126008846) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 52228882882575) (lf 86871082516508) (lf 9445804919216218685488) (lf 52228882882575)) (node (lf 1515671) (lf 810742497369554988) (lf 1515671) (lf 1515671)) (node (lf 16913244372) (lf 693629115311538184) (lf 16913244372) (lf 16913244372)) (node (lf 141304359002353) (lf 8781370836397368541204) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 1122437) (lf 3522875) (lf 7305757414586021543962) (lf 1122437)) (node (lf 11342766243) (lf 1135032460087623780) (lf 11342766243) (lf 11342766243)) (node (lf 139101174472885) (lf 1112510063367127048) (lf 139101174472885) (lf 139101174472885)) (node (lf 139104127590573) (lf 8707529812508821061644) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10805715081) (lf 105562781081664) (lf 140748226822176) (lf 10805715081)) (node (lf 33538124849165) (lf 900806791724777500) (lf 33538124849165) (lf 33538124849165)) (node (lf 125358554284164) (lf 1112492472791433248) (lf 125358554284164) (lf 125358554284164)) (node (lf 8121131109) (lf 8781541968785162420236) (lf 8121131109) (lf 8121131109))) (node (node (lf 828750302635278484) (lf 963865987097739310) (lf 1071950177185234986) (lf 828750302635278484)) (node (lf 132503030849705) (lf 1144031961552699420) (lf 132503030849705) (lf 132503030849705)) (node (lf 118211661586583) (lf 16577691740) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104664527037) (lf 1071950177184858126) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 53328528793629) (lf 864777999537930270) (lf 130854501072956) (lf 53328528793629)) (node (lf 8120705081) (lf 954857685445673004) (lf 8120705081) (lf 8120705081)) (node (lf 1144036915530023070) (lf 8781388844198808289288) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3318163) (lf 8781442893991406600212) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13355901063) (lf 3178845) (lf 1153006175592841242) (lf 13355901063)) (node (lf 97318121824393) (lf 1035911484024258584) (lf 97318121824393) (lf 97318121824393)) (node (lf 8523341855) (lf 1112485874379390988) (lf 8523341855) (lf 8523341855)) (node (lf 132507192058031) (lf 6272613637970259607564) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 29139004497941) (lf 83572212629528) (lf 7305757420083579682852) (lf 29139004497941)) (node (lf 130304007577765) (lf 1116985074618007580) (lf 130304007577765) (lf 130304007577765)) (node (lf 13490512009) (lf 1062947929356861476) (lf 13490512009) (lf 13490512009)) (node (lf 1040503) (lf 9445732841830971326476) (lf 1040503) (lf 1040503))) (node (node (lf 981886983751221386) (lf 1116998270033264704) (lf 846773492874969136) (lf 981886983751221386)) (node (lf 8855234388183685070992) (lf 7822176178857304195102) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 66526963769429) (lf 5903588682303826657288) (lf 66526963769429) (lf 66526963769429)) (node (lf 141304358887647) (lf 120952453791758) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 106113677861009) (lf 783720902826508332) (lf 129755660517446) (lf 106113677861009)) (node (lf 34638710399003) (lf 900815589428756526) (lf 34638710399003) (lf 34638710399003)) (node (lf 15772459235) (lf 7305757404690416893960) (lf 15772459235) (lf 15772459235)) (node (lf 3260687) (lf 9932832788) (lf 3260687) (lf 3260687)))) (node (node (node (lf 110511187370117) (lf 3457383) (lf 738678305724858400) (lf 110511187370117)) (node (lf 1342104577880981547) (lf 9150359763266782461976) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 70922862469153) (lf 98416625664014) (lf 70922862469153) (lf 70922862469153)) (node (lf 13577380161132323242032) (lf 8707601870102859120652) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 7822230218758660702340) (lf 131950724382748) (lf 120957285662756) (lf 7822230218758660702340)) (node (lf 61026184060971) (lf 864786790262095900) (lf 61026184060971) (lf 61026184060971)) (node (lf 14966972615) (lf 1112510066051481648) (lf 14966972615) (lf 14966972615)) (node (lf 140754200477880) (lf 738675003700232206) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 51129505521677) (lf 139647305891936) (lf 1062946276331159600) (lf 51129505521677)) (node (lf 101716973625493) (lf 7084387486198430908456) (lf 101716973625493) (lf 101716973625493)) (node (lf 16846151899) (lf 846751500762988552) (lf 16846151899) (lf 16846151899)) (node (lf 70927023808609) (lf 6493947549655459119124) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 1351717) (lf 1035923581471342638) (lf 1153051255569743960) (lf 1351717)) (node (lf 9224218816401005428890) (lf 1080969471202164800) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1892455) (lf 1062924286098604040) (lf 1892455) (lf 1892455)) (node (lf 3522845) (lf 8781713109969049321492) (lf 3522845) (lf 3522845)))))) (node (node (node (node (node (lf 155653) (lf 3326241) (lf 6936696432321592819738) (lf 155653)) (node (lf 88253503491431971867082756) (lf 954865385248292922) (lf 9445732885811436437596) (lf 88253503491431971867082756)) (node (lf 35738222026781) (lf 9372026958916594040896) (lf 35738222026781) (lf 35738222026781)) (node (lf 1108016365720846534) (lf 8707854069482969071624) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 6198790635083801870468) (lf 3482023) (lf 6936741471616401489952) (lf 6198790635083801870468)) (node (lf 129204361732267) (lf 7895990173451506008088) (lf 129204361732267) (lf 129204361732267)) (node (lf 96718788228420168508112928) (lf 16576610318) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 17248952559) (lf 765688908372852748) (lf 17248952559) (lf 17248952559))) (node (node (lf 10268893331) (lf 783713205909569566) (lf 8781650068370359042084) (lf 10268893331)) (node (lf 105015240155307) (lf 1135002771930857500) (lf 105015240155307) (lf 105015240155307)) (node (lf 16174882961) (lf 1153018270221000752) (lf 16174882961) (lf 16174882961)) (node (lf 16980599019) (lf 990876586591076366) (lf 16980599019) (lf 16980599019))) (node (node (lf 51131384569869) (lf 1144050654123114616) (lf 8707854091473201627184) (lf 51131384569869)) (node (lf 6936804533563976614036) (lf 9150539916047970631720) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1810525) (lf 5682263782215928414216) (lf 1810525) (lf 1810525)) (node (lf 70926889590897) (lf 84672327663636) (lf 70926889590897) (lf 70926889590897)))) (node (node (node (lf 729663413244969092) (lf 3211569) (lf 93468823470106) (lf 729663413244969092)) (node (lf 125906229436549) (lf 1117009265485086804) (lf 125906229436549) (lf 125906229436549)) (node (lf 95507501207548606221221916) (lf 1144050653250650208) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 68726792429613) (lf 1152998479010840588) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 148436083138566) (lf 3359103) (lf 108862389141536) (lf 148436083138566)) (node (lf 24741897609229) (lf 8855401009271242670104) (lf 24741897609229) (lf 24741897609229)) (node (lf 9445602264933595545776) (lf 891811142845382682) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 2023635) (lf 7305757406889440149516) (lf 2023635) (lf 2023635))) (node (node (lf 84628054252200188107210760) (lf 864785695783780396) (lf 8707709972986590625834) (lf 84628054252200188107210760)) (node (lf 62125695672361) (lf 1080969471201902620) (lf 62125695672361) (lf 62125695672361)) (node (lf 121510330785941) (lf 122053777408088) (lf 121510330785941) (lf 121510330785941)) (node (lf 141304224768237) (lf 792723697592205326) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 122608365609119) (lf 105562780467228) (lf 990895278289256508) (lf 122608365609119)) (node (lf 1564839) (lf 9297996777246626889772) (lf 1564839) (lf 1564839)) (node (lf 69825364418591) (lf 8781343808202534502408) (lf 69825364418591) (lf 69825364418591)) (node (lf 141304224751809) (lf 8781388850795878055956) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 1220741) (lf 3375425) (lf 8781496940485470027802) (lf 1220741)) (node (lf 15503515811) (lf 1144050654458658936) (lf 15503515811) (lf 15503515811)) (node (lf 1135012671898730676) (lf 1112519958971924488) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 1135039063399366828) (lf 6272586616372495335436) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 1812111379) (lf 138548129915004) (lf 8191120070829955956772) (lf 1812111379)) (node (lf 103915728511147) (lf 1080950779503951900) (lf 103915728511147) (lf 103915728511147)) (node (lf 1468229558448218118) (lf 1112510064977739808) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 16980582645) (lf 1062926485121859596) (lf 16980582645) (lf 16980582645))) (node (node (lf 32437673631771) (lf 98965375418420) (lf 8781641064469639168042) (lf 32437673631771)) (node (lf 97318390276241) (lf 139646433230876) (lf 97318390276241) (lf 97318390276241)) (node (lf 9076798001593970114710) (lf 1153057309057876060) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9445872513900345000124) (lf 999895880608120846) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 53328528777241) (lf 1080950781652107294) (lf 1062958370959065158) (lf 53328528777241)) (node (lf 12416622761) (lf 1116987273641721900) (lf 12416622761) (lf 12416622761)) (node (lf 53332690051105) (lf 8191120055436793167880) (lf 53332690051105) (lf 53332690051105)) (node (lf 3260681) (lf 103364025614356) (lf 3260681) (lf 3260681)))) (node (node (node (lf 9740061028098481635332) (lf 3162463) (lf 9445723842328297963546) (lf 9740061028098481635332)) (node (lf 6789194545579406164104) (lf 6346391613663047041048) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 12819325103) (lf 135799081992204) (lf 12819325103) (lf 12819325103)) (node (lf 9372026984762366017742) (lf 87970325725196) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 83418980840616371454885892) (lf 94567328481308) (lf 8117459195324550135844) (lf 83418980840616371454885892)) (node (lf 130304812884133) (lf 837764092583575580) (lf 130304812884133) (lf 130304812884133)) (node (lf 1695883) (lf 1112510065648828458) (lf 1695883) (lf 1695883)) (node (lf 2023639) (lf 9445795892225754628108) (lf 2023639) (lf 2023639))) (node (node (lf 51129505521691) (lf 1135017066589290568) (lf 9445579739234849751088) (lf 51129505521691)) (node (lf 417827) (lf 774706003769131038) (lf 417827) (lf 417827)) (node (lf 66526963769417) (lf 7305541231908302716936) (lf 66526963769417) (lf 66526963769417)) (node (lf 9445881521099734106334) (lf 140746079010830) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 864779649745617040) (lf 963864887921655852) (lf 14764703832) (lf 864779649745617040)) (node (lf 94905178124557991190806554) (lf 864790090944610356) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1053968771944571042) (lf 8781496930589865377800) (lf 1053968771944571042) (lf 1053968771944571042)) (node (lf 3227925) (lf 120956211920916) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 286739) (lf 3260709) (lf 8707583863400931000346) (lf 286739)) (node (lf 99517145063587) (lf 1135009370343440442) (lf 8781713149551467921500) (lf 99517145063587)) (node (lf 68723570860085) (lf 1117002666804510792) (lf 68723570860085) (lf 68723570860085)) (node (lf 16040960235) (lf 8781650052977196253192) (lf 16040960235) (lf 16040960235))) (node (node (lf 7379454317793767399558) (lf 3408249) (lf 7305703374689027883040) (lf 7379454317793767399558)) (node (lf 129205167022243) (lf 9150395792063801491480) (lf 129205167022243) (lf 129205167022243)) (node (lf 106115691323553) (lf 2023438) (lf 106115691323553) (lf 106115691323553)) (node (lf 141303419347121) (lf 8707628891700623392780) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 10671546515) (lf 954849991749959710) (lf 9445804912619148918820) (lf 10671546515)) (node (lf 855780697969082534) (lf 1135006070465789980) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 16107815056) (lf 135802303217724) (lf 16107815056) (lf 16107815056)) (node (lf 17114816731) (lf 1153006175592333326) (lf 17114816731) (lf 17114816731))) (node (node (lf 52229017165851) (lf 774702708455473176) (lf 8707863098672456384560) (lf 52229017165851)) (node (lf 9002857884217955877012) (lf 7084333445201925619756) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 68725718556701) (lf 666607517547266056) (lf 68725718556701) (lf 68725718556701)) (node (lf 70926889525313) (lf 6936696429023057936404) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 2483101701) (lf 3391797) (lf 792718202718519322) (lf 2483101701)) (node (lf 8412526037914533249156) (lf 1117010364996714582) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 106115557187765) (lf 1112473779482869768) (lf 106115557187765) (lf 106115557187765)) (node (lf 132507057873069) (lf 6493920523659648335884) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 88520417976457) (lf 3473791) (lf 1062937480238137376) (lf 88520417976457)) (node (lf 59926403964941) (lf 1116976278525444120) (lf 59926403964941) (lf 59926403964941)) (node (lf 9445602263833815416992) (lf 1112510064575086618) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 2056371) (lf 8707709956493916209164) (lf 2056371) (lf 2056371))) (node (node (lf 88520954929289) (lf 1116987274916986924) (lf 108863060230186) (lf 88520954929289)) (node (lf 11216124826914795126824) (lf 1135017065582231580) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 134705007206549) (lf 129754385449048) (lf 134705007206549) (lf 134705007206549)) (node (lf 139105067049149) (lf 11006148622) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 999887088878043286) (lf 125353990062108) (lf 1071960072789884988) (lf 999887088878043286)) (node (lf 2023591) (lf 864785692898099244) (lf 2023591) (lf 2023591)) (node (lf 140202699612375) (lf 8707583853505326350344) (lf 140202699612375) (lf 140202699612375)) (node (lf 1157564759124410560) (lf 8781415872393642328084) (lf 1157564759124410560) (lf 1157564759124410560)))) (node (node (node (lf 4764803079) (lf 3547567) (lf 8707755000186771390490) (lf 4764803079)) (node (lf 8486285992611741450374) (lf 774702701744455704) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1564735) (lf 1112473779751305228) (lf 1564735) (lf 1564735)) (node (lf 69826572574767) (lf 693631314334793740) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 14161191059) (lf 774702708119928856) (lf 6936768495413189017636) (lf 14161191059)) (node (lf 95119232770189) (lf 774711497837576220) (lf 95119232770189) (lf 95119232770189)) (node (lf 963883583378350214) (lf 806237802793877540) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 16980549861) (lf 120955675049996) (lf 16980549861) (lf 16980549861))) (node (node (lf 1270046982769180699) (lf 1116994971498381370) (lf 9445732858323645743146) (lf 1270046982769180699)) (node (lf 132503030833297) (lf 1117024657037197340) (lf 132503030833297) (lf 132503030833297)) (node (lf 53332287348809) (lf 1112519964743286878) (lf 53332287348809) (lf 53332287348809)) (node (lf 2089087) (lf 103359999082510) (lf 2089087) (lf 2089087))) (node (node (lf 10625756950164884652056) (lf 774711504548495400) (lf 120959567364166) (lf 10625756950164884652056)) (node (lf 12953526425) (lf 9372026947921477763116) (lf 12953526425) (lf 12953526425)) (node (lf 70925010313305) (lf 7305703361494888349704) (lf 70925010313305) (lf 70925010313305)) (node (lf 3195149) (lf 8191246162823429537812) (lf 3195149) (lf 3195149)))) (node (node (node (lf 9740205152083657170948) (lf 3318163) (lf 129752707727386) (lf 9740205152083657170948)) (node (lf 828759099802173576) (lf 756688306724732952) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 17114325167) (lf 12013633548) (lf 17114325167) (lf 17114325167)) (node (lf 9372026984762097385646) (lf 6493992581253686394892) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 117110136283283) (lf 105562444922908) (lf 990882084149723172) (lf 117110136283283)) (node (lf 8707709976289488486564) (lf 94564442800156) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 128657491869834) (lf 1062947929759514666) (lf 128657491869834) (lf 128657491869834)) (node (lf 13872528070710259515448) (lf 738671705165299726) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 33537051025421) (lf 117657073090646) (lf 108863462883376) (lf 33537051025421)) (node (lf 1466515) (lf 9150539910550412492830) (lf 1466515) (lf 1466515)) (node (lf 103971162662587912732344344) (lf 8707493781512778776584) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 9408965512754617893054) (lf 14898937870) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 6644129827) (lf 1144008873016803372) (lf 14898937944) (lf 6644129827)) (node (lf 138001394393259) (lf 9150539925943575281722) (lf 138001394393259) (lf 138001394393259)) (node (lf 130307497681061) (lf 108860778528776) (lf 130307497681061) (lf 130307497681061)) (node (lf 3490073) (lf 122055723565076) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1204357) (lf 3424553) (lf 738675007189975066) (lf 1204357)) (node (lf 125906229436579) (lf 1116998270368809024) (lf 9445804944504986124382) (lf 125906229436579)) (node (lf 35738221977645) (lf 1117010363385905238) (lf 35738221977645) (lf 35738221977645)) (node (lf 16040943843) (lf 8781713103371979554824) (lf 16040943843) (lf 16040943843))) (node (node (lf 1400971) (lf 3506553) (lf 96767761055776) (lf 1400971)) (node (lf 8633913990596238000266) (lf 8855337958876459368472) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 106115557171361) (lf 140754065293326) (lf 106115557171361) (lf 106115557171361)) (node (lf 1007733) (lf 7305703363693911605260) (lf 1007733) (lf 1007733))) (node (node (lf 14429642887) (lf 1134993976845107230) (lf 8117360119431282688042) (lf 14429642887)) (node (lf 1071961176664260774) (lf 102261024309276) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14295916691) (lf 16577429564) (lf 14295916691) (lf 14295916691)) (node (lf 9372081034554964132026) (lf 846764694902669326) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 52228882915351) (lf 900803498022076440) (lf 130853695766576) (lf 52228882915351)) (node (lf 1515699) (lf 6862999537914772619308) (lf 1515699) (lf 1515699)) (node (lf 14832845012) (lf 8707529810309797806088) (lf 14832845012) (lf 14832845012)) (node (lf 70926620958785) (lf 8191075026037589147668) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 9463472261) (lf 3359035) (lf 8707655920994969059354) (lf 9463472261)) (node (lf 3154452519) (lf 136349106503776) (lf 3154452519) (lf 3154452519)) (node (lf 139100906021045) (lf 98415418212360) (lf 139100906021045) (lf 139100906021045)) (node (lf 139104396091621) (lf 8117234002149041668108) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10805715085) (lf 94567664803884) (lf 122056528871456) (lf 10805715085)) (node (lf 33538393350157) (lf 783713199668314140) (lf 33538393350157) (lf 33538393350157)) (node (lf 15302557896) (lf 806237802525442080) (lf 15302557896) (lf 15302557896)) (node (lf 9224480056518695862450) (lf 8191246158425383026700) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 101715631349897) (lf 864786795295408174) (lf 999892582073565226) (lf 101715631349897)) (node (lf 97318524526737) (lf 1135023662652096540) (lf 97318524526737) (lf 97318524526737)) (node (lf 52232775721031) (lf 140754065293400) (lf 52232775721031) (lf 52232775721031)) (node (lf 141304224653501) (lf 93464394285070) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1318945) (lf 756691608480841758) (lf 8781641074365243818044) (lf 1318945)) (node (lf 4362543157) (lf 8486403088396713525292) (lf 4362543157) (lf 4362543157)) (node (lf 1144036915530088654) (lf 8117306057544056471560) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3195139) (lf 8117360107336654782484) (lf 3195139) (lf 3195139)))) (node (node (node (lf 10134560903) (lf 3342663) (lf 10335485978) (lf 10134560903)) (node (lf 10920724719606218145800) (lf 900803493189877784) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 4228341791) (lf 806237801183264780) (lf 4228341791) (lf 4228341791)) (node (lf 140203907735787) (lf 8707556834106585333772) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 7748434236364146507923) (lf 900803497686532120) (lf 8191147092427720228900) (lf 7748434236364146507923)) (node (lf 130303739125901) (lf 92365419511836) (lf 130303739125901) (lf 130303739125901)) (node (lf 1646665) (lf 135800692604964) (lf 1646665) (lf 1646665)) (node (lf 16443547829) (lf 122055186694156) (lf 16443547829) (lf 16443547829))) (node (node (lf 837756402512576650) (lf 105562445185088) (lf 8781713122063677227050) (lf 837756402512576650)) (node (lf 132504104607889) (lf 1144052852273938460) (lf 132504104607889) (lf 132504104607889)) (node (lf 48934106505241) (lf 17181335680) (lf 48934106505241) (lf 48934106505241)) (node (lf 115457101795695841518534718) (lf 999907975236206606) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 88521357598865) (lf 92368641196072) (lf 122059079008326) (lf 88521357598865)) (node (lf 16711622809) (lf 864786792409727022) (lf 16711622809) (lf 16711622809)) (node (lf 106390194929471084095537184) (lf 96766150443016) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3162383) (lf 9445624759837960749076) (lf 3162383) (lf 3162383)))) (node (node (node (lf 110511187370119) (lf 3490145) (lf 9445804907121590779930) (lf 110511187370119)) (node (lf 32438747488291) (lf 7084324427007554584600) (lf 32438747488291) (lf 32438747488291)) (node (lf 70922862567473) (lf 1071955127001006092) (lf 70922862567473) (lf 70922862567473)) (node (lf 62129856946225) (lf 8117306059743079727116) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 810731505810817156) (lf 9328918556) (lf 1071946878650351652) (lf 810731505810817156)) (node (lf 8707709976289488437388) (lf 1135001672419213340) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1695943) (lf 135801497911344) (lf 1695943) (lf 1695943)) (node (lf 1153058410315284664) (lf 999880487445102606) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 33537319477269) (lf 131950724382816) (lf 990888681219489840) (lf 33537319477269)) (node (lf 93091568025198314593337364) (lf 1080950779504492574) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16846135515) (lf 693629111150690312) (lf 16846135515) (lf 16846135515)) (node (lf 70927023841377) (lf 17180917774) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 11476983971) (lf 900815592649981998) (lf 15972810840) (lf 11476983971)) (node (lf 7010609527555859234970) (lf 963875879816708160) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 15906676901) (lf 990866690986934280) (lf 15906676901) (lf 15906676901)) (node (lf 3277083) (lf 129752305074196) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 1335431) (lf 3195179) (lf 6494019610548032061466) (lf 1335431)) (node (lf 125906229469349) (lf 109960827240520) (lf 125906229469349) (lf 125906229469349)) (node (lf 68723839311917) (lf 1117024657037197408) (lf 68723839311917) (lf 68723839311917)) (node (lf 16846250155) (lf 76971719639052) (lf 16846250155) (lf 16846250155))) (node (node (lf 79174300680324) (lf 3391869) (lf 8117414157129253093408) (lf 79174300680324)) (node (lf 33538393350187) (lf 7896161310237346398232) (lf 33538393350187) (lf 33538393350187)) (node (lf 141300197695665) (lf 12013699092) (lf 141300197695665) (lf 141300197695665)) (node (lf 2007251) (lf 96766418878476) (lf 2007251) (lf 2007251))) (node (node (lf 48930482233365) (lf 92368305651752) (lf 9445525692740786323498) (lf 48930482233365)) (node (lf 35737416622121) (lf 1144016568389681180) (lf 35737416622121) (lf 35737416622121)) (node (lf 981902380739747986) (lf 13289021510) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 68726792364093) (lf 999887084514967566) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 88521357615255) (lf 92368640737308) (lf 891816086218522684) (lf 88521357615255)) (node (lf 2023609) (lf 9150395803058917769260) (lf 2023609) (lf 2023609)) (node (lf 1826911) (lf 8117261021547782684680) (lf 1826911) (lf 1826911)) (node (lf 141304359002305) (lf 7305649324896429572116) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 10000375941) (lf 3244349) (lf 846761398247063578) (lf 10000375941)) (node (lf 11745435815) (lf 1117024658647875696) (lf 11745435815) (lf 11745435815)) (node (lf 139101174472877) (lf 12013600776) (lf 139101174472877) (lf 139101174472877)) (node (lf 1135039063399416036) (lf 8781316788803793485836) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 11879456905) (lf 116557897359444) (lf 6494019616045590200356) (lf 11879456905)) (node (lf 59927477723173) (lf 963857187447488540) (lf 59927477723173) (lf 59927477723173)) (node (lf 15302557828) (lf 87966836219936) (lf 15302557828) (lf 15302557828)) (node (lf 8121131093) (lf 9445624755439914237964) (lf 8121131093) (lf 8121131093))) (node (node (lf 828746454143238280) (lf 95666840535086) (lf 1153014971685863466) (lf 828746454143238280)) (node (lf 106114751783057) (lf 125351037239324) (lf 106114751783057) (lf 106114751783057)) (node (lf 1108007568553951430) (lf 1062970470351863900) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 139104664395965) (lf 1153014971685486606) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 35736342749209) (lf 900806796556959774) (lf 140750105870396) (lf 35736342749209)) (node (lf 3825541145) (lf 9150539918246993887276) (lf 3825541145) (lf 3825541145)) (node (lf 1144036915261587614) (lf 6936741458422261956616) (lf 1144036915261587614) (lf 1144036915261587614)) (node (lf 3383707) (lf 9445525680646158417940) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13356032135) (lf 3195229) (lf 8191345245313766752282) (lf 13356032135)) (node (lf 101716705222821) (lf 1080947480969052184) (lf 101716705222821) (lf 101716705222821)) (node (lf 12953575611) (lf 846775145632071692) (lf 12953575611) (lf 12953575611)) (node (lf 140203907735759) (lf 6493974566855176880140) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 46732801155093) (lf 1116976279800709144) (lf 846766895805202468) (lf 46732801155093)) (node (lf 103915728511117) (lf 1134999473395925020) (lf 103915728511117) (lf 103915728511117)) (node (lf 13490512009) (lf 806241101731463210) (lf 13490512009) (lf 13490512009)) (node (lf 974951) (lf 129751768203276) (lf 974951) (lf 974951))) (node (node (lf 8043618172539877081226) (lf 1135012668542779456) (lf 8117414165925346115632) (lf 8043618172539877081226)) (node (lf 8855301943827497320592) (lf 756691605259616286) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 53332287332377) (lf 6051162634893771505672) (lf 53332287332377) (lf 53332287332377)) (node (lf 141304358887615) (lf 122052099637262) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 864779649745617040) (lf 837764098355052588) (lf 130855172161606) (lf 864779649745617040)) (node (lf 33539064422427) (lf 9150485876150976970798) (lf 33539064422427) (lf 33539064422427)) (node (lf 15369789603) (lf 846751502642413576) (lf 15369789603) (lf 15369789603)) (node (lf 3293455) (lf 1062930883168370708) (lf 3293455) (lf 3293455)))) (node (node (node (lf 92919001391241) (lf 3195245) (lf 8117306070738196004896) (lf 92919001391241)) (node (lf 1342104577746755618) (lf 9297933715856727310360) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 96716463925156082222497824) (lf 98417028366350) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1657395039200722992) (lf 8781388846397831544844) (lf 1657395039200722992) (lf 1657395039200722992))) (node (node (lf 954862087049461892) (lf 136348770959388) (lf 8707854084876131860516) (lf 954862087049461892)) (node (lf 61026184060943) (lf 95663954444316) (lf 61026184060943) (lf 61026184060943)) (node (lf 16040714439) (lf 1112511165563125808) (lf 16040714439) (lf 16040714439)) (node (lf 8523849851) (lf 765696601867108366) (lf 8523849851) (lf 8523849851))) (node (node (lf 51131384602653) (lf 1117024658312331376) (lf 1071953475720118320) (lf 51131384602653)) (node (lf 103915996881045) (lf 7822257249148155150376) (lf 103915996881045) (lf 103915996881045)) (node (lf 14967070875) (lf 74772696383496) (lf 14967070875) (lf 14967070875)) (node (lf 70927023808577) (lf 6936669407425293664276) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 29140078370853) (lf 1116988374764159022) (lf 1153052355081388120) (lf 29140078370853)) (node (lf 9224227823600260169882) (lf 1116998268757999680) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 108203214782563297027211302) (lf 1071931485487562760) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3178785) (lf 9445795896623801139220) (lf 3178785) (lf 3178785)))))) (node (node (node (node (node (lf 286725) (lf 3178789) (lf 720660608680460314) (lf 286725)) (node (lf 88255274378863047984037892) (lf 102264245846074) (lf 129757136912476) (lf 88255274378863047984037892)) (node (lf 68723839311931) (lf 9372062987713613070400) (lf 68723839311931) (lf 68723839311931)) (node (lf 1108016365720846502) (lf 8781641045777941495816) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 7379382255801213173892) (lf 3539313) (lf 765699903489130528) (lf 7379382255801213173892)) (node (lf 102815948431523) (lf 783709904489005080) (lf 102815948431523) (lf 102815948431523)) (node (lf 106115691421873) (lf 122057803939854) (lf 106115691421873) (lf 106115691421873)) (node (lf 141303419363505) (lf 8117333081340843999244) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10671562903) (lf 837756401438113822) (lf 129753378816036) (lf 10671562903)) (node (lf 131403519221931) (lf 837768490630152220) (lf 131403519221931) (lf 131403519221931)) (node (lf 16107815112) (lf 1153057306105086000) (lf 16107815112) (lf 16107815112)) (node (lf 16980599003) (lf 10334978062) (lf 16980599003) (lf 16980599003))) (node (node (lf 85837127663781805736280084) (lf 1144052853146370172) (lf 8781641067768174051376) (lf 85837127663781805736280084)) (node (lf 9002857885867424759972) (lf 963862685677174824) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 68725987057749) (lf 6493920521460625080328) (lf 68725987057749) (lf 68725987057749)) (node (lf 70926889590881) (lf 8707556838504631844884) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 1089541) (lf 3244337) (lf 8707628899397204787226) (lf 1089541)) (node (lf 6641602578041397330052) (lf 1135023663994601556) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 95509714830349899919622172) (lf 1144052852273938528) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 13429788193594314358828) (lf 5682263784414951669772) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 148437156880390) (lf 3383707) (lf 990879885126467616) (lf 148437156880390)) (node (lf 59926403964965) (lf 9150548914451132366872) (lf 59926403964965) (lf 59926403964965)) (node (lf 9445602264933595545760) (lf 1112497969947000858) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 2023603) (lf 846753701665669132) (lf 2023603) (lf 2023603))) (node (node (lf 84628054252200188107194376) (lf 900814492802809900) (lf 8781496949281563050026) (lf 84628054252200188107194376)) (node (lf 62126769446957) (lf 1116998268757737500) (lf 62126769446957) (lf 62126769446957)) (node (lf 14295916693) (lf 135804584968280) (lf 14295916693) (lf 14295916693)) (node (lf 141304224768221) (lf 846766893925957646) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 122606218076311) (lf 116557896908828) (lf 999902477678215228) (lf 122606218076311)) (node (lf 1564823) (lf 7379562415175108132908) (lf 1564823) (lf 1564823)) (node (lf 1576329145255452758) (lf 720650713075810312) (lf 1576329145255452758) (lf 1576329145255452758)) (node (lf 141304224686273) (lf 765693306419363860) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 1351813) (lf 3408193) (lf 891797394520850458) (lf 1351813)) (node (lf 11745419399) (lf 1144052853481914492) (lf 11745419399) (lf 11745419399)) (node (lf 1135012671898730668) (lf 1153057303420731400) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 1957999) (lf 6493947545257412608012) (lf 1957999) (lf 1957999))) (node (node (lf 1812127763) (lf 139647641542782) (lf 93469494558756) (lf 1812127763)) (node (lf 97318390292621) (lf 1116979577059786780) (lf 97318390292621) (lf 97318390292621)) (node (lf 127008023060679) (lf 12013797408) (lf 127008023060679) (lf 127008023060679)) (node (lf 16712114405) (lf 1071933684510818316) (lf 16712114405) (lf 16712114405))) (node (node (lf 32437539397651) (lf 1135006071473012788) (lf 122057199960106) (lf 32437539397651)) (node (lf 132503030833321) (lf 1117018059967332380) (lf 132503030833321) (lf 132503030833321)) (node (lf 53332287348821) (lf 14899634270) (lf 53332287348821) (lf 53332287348821)) (node (lf 9445872513899808129212) (lf 11811553294) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 53330676293661) (lf 1116979578671136798) (lf 1071965570348023878) (lf 53330676293661)) (node (lf 12416622745) (lf 1135001672419639340) (lf 12416622745) (lf 12416622745)) (node (lf 70925010329689) (lf 93467615510536) (lf 70925010329689) (lf 70925010329689)) (node (lf 3293449) (lf 8707709960891962720276) (lf 3293449) (lf 3293449)))) (node (node (node (lf 9740205143286557491204) (lf 3211615) (lf 122056126218266) (lf 9740205143286557491204)) (node (lf 828759099802173604) (lf 6420178589958019465240) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 12819325087) (lf 1112510063635562508) (lf 12819325087) (lf 12819325087)) (node (lf 9372026984762366017710) (lf 8707583855704349605900) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 83418980840616371656237060) (lf 95666840125468) (lf 108862657576996) (lf 83418980840616371656237060)) (node (lf 130303739076749) (lf 864785690750451740) (lf 130303739076749) (lf 130303739076749)) (node (lf 1925339) (lf 1112511165160472618) (lf 1925339) (lf 1925339)) (node (lf 2039929) (lf 9445804899425009385484) (lf 2039929) (lf 2039929))) (node (node (lf 15944730714125) (lf 116557561462868) (lf 891809489148756016) (lf 15944730714125)) (node (lf 1482931) (lf 9371720695450234617886) (lf 1482931) (lf 1482931)) (node (lf 53332287234073) (lf 630578720528236552) (lf 53332287234073) (lf 53332287234073)) (node (lf 9445881521099734106302) (lf 999920069864292366) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 105563922038928) (lf 94567664451628) (lf 1062970465587003480) (lf 105563922038928)) (node (lf 105016045559979) (lf 1135006070466150452) (lf 105016045559979) (lf 105016045559979)) (node (lf 1876069) (lf 891787498916200456) (lf 1876069) (lf 1876069)) (node (lf 3277077) (lf 8707854076080038838292) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1161947396767268868) (lf 3309861) (lf 8781370839695903424538) (lf 1161947396767268868)) (node (lf 125905424130211) (lf 1144016569598197818) (lf 129757271130206) (lf 125905424130211)) (node (lf 33539064438813) (lf 963886874932985940) (lf 33539064438813) (lf 33539064438813)) (node (lf 15906726115) (lf 129751499767816) (lf 15906726115) (lf 15906726115))) (node (node (lf 7379454317793767399556) (lf 3424633) (lf 792721501253402656) (lf 7379454317793767399556)) (node (lf 6862972516324592599178) (lf 864774697781821464) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 141300197744817) (lf 129754385448974) (lf 141300197744817) (lf 141300197744817)) (node (lf 16175177905) (lf 8781415867995595816972) (lf 16175177905) (lf 16175177905))) (node (node (lf 14429642899) (lf 963857191004717086) (lf 6936768498711723900970) (lf 14429642899)) (node (lf 1071953480082866342) (lf 864793387331960860) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 16107765904) (lf 990895284127760444) (lf 16107765904) (lf 16107765904)) (node (lf 17114816699) (lf 738678302235164686) (lf 17114816699) (lf 17114816699))) (node (node (lf 52229017165847) (lf 783709907710230552) (lf 8781650074967428808752) (lf 52229017165847)) (node (lf 516153) (lf 7379481350381815316524) (lf 516153) (lf 516153)) (node (lf 12839492374438441811996) (lf 8117233999950018412552) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 70926889394241) (lf 7305631310497920057364) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 1409392645) (lf 3359031) (lf 8117360110635189665818) (lf 1409392645)) (node (lf 8412526040113556504708) (lf 1144031962760986710) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115557187757) (lf 1112485874110955528) (lf 106115557187757) (lf 106115557187757)) (node (lf 139104127639781) (lf 6936642381429482881036) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 97316510998665) (lf 83572548526104) (lf 1071944679627096096) (lf 97316510998665)) (node (lf 33538393350181) (lf 9372026936926361485336) (lf 33538393350181) (lf 33538393350181)) (node (lf 15369674953) (lf 1112511164086730778) (lf 15369674953) (lf 15369674953)) (node (lf 1859795) (lf 8781496932788888633356) (lf 1859795) (lf 1859795))) (node (node (lf 88520954912905) (lf 1135001673426501676) (lf 8707755008982864412714) (lf 88520954912905)) (node (lf 11216124835161333678124) (lf 1026937269984591900) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 16443416725) (lf 135805524607064) (lf 16443416725) (lf 16443416725)) (node (lf 141304224719085) (lf 1071946878649925646) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 999903581619609754) (lf 136349106503708) (lf 1153024867290513468) (lf 999903581619609754)) (node (lf 2023575) (lf 9150449846254446313516) (lf 2023575) (lf 2023575)) (node (lf 122610245099679) (lf 6272631650169745866760) (lf 122610245099679) (lf 122610245099679)) (node (lf 1157564759124345024) (lf 9445498659048394145812) (lf 1157564759124345024) (lf 1157564759124345024)))) (node (node (node (lf 1543626759) (lf 3162439) (lf 8781541976481743814682) (lf 1543626759)) (node (lf 1384489) (lf 783709901133414424) (lf 1384489) (lf 1384489)) (node (lf 4362592315) (lf 1112477078286237708) (lf 4362592315) (lf 4362592315)) (node (lf 69826438291503) (lf 8117261023746805940236) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10403111059) (lf 783709907374686232) (lf 7305703376888051138596) (lf 10403111059)) (node (lf 130303739125925) (lf 783718697226534940) (lf 130303739125925) (lf 130303739125925)) (node (lf 1035941177416278150) (lf 846775147242684452) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 16980549845) (lf 8707854071681992327180) (lf 16980549845) (lf 16980549845))) (node (node (lf 1270046982634954770) (lf 1135009370007896122) (lf 129753781469226) (lf 1270046982634954770)) (node (lf 106114751733905) (lf 1135039055815114780) (lf 106114751733905) (lf 106114751733905)) (node (lf 66526963769431) (lf 1153057309192093790) (lf 66526963769431) (lf 66526963769431)) (node (lf 70927023726687) (lf 990895278289027086) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 10625756967207516225564) (lf 837761899331797032) (lf 8707854103567829532742) (lf 10625756967207516225564)) (node (lf 16711688377) (lf 9372062976718496792620) (lf 16711688377) (lf 16711688377)) (node (lf 53332555800609) (lf 792708307113869320) (lf 53332555800609) (lf 53332555800609)) (node (lf 3244301) (lf 108861583835156) (lf 3244301) (lf 3244301)))) (node (node (node (lf 84122371432583) (lf 3342687) (lf 130852219371546) (lf 84122371432583)) (node (lf 828759099802157192) (lf 9371702677753190219800) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 17114325151) (lf 16577036300) (lf 17114325151) (lf 17114325151)) (node (lf 9372022478413690945710) (lf 6936714439023520940044) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 99516071190661) (lf 109960491499548) (lf 999889283538681892) (lf 99516071190661)) (node (lf 8707655931444491223180) (lf 1026915279751708700) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 893021) (lf 1071955129014272042) (lf 893021) (lf 893021)) (node (lf 113643749955258445950812216) (lf 846758097832804366) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 51129237069837) (lf 1117010364661170262) (lf 8707755012281399296048) (lf 51129237069837)) (node (lf 1482805) (lf 963857188119035934) (lf 1482805) (lf 1482805)) (node (lf 103972048106303450790821912) (lf 8781280757807751200776) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 2105473) (lf 1071978764487606286) (lf 2105473) (lf 2105473))) (node (node (lf 11208532131) (lf 810743600102408238) (lf 1062971565098647640) (lf 11208532131)) (node (lf 138001394393243) (lf 7896107289032050409536) (lf 138001394393243) (lf 138001394393243)) (node (lf 15369789605) (lf 8707754990291166740488) (lf 15369789605) (lf 15369789605)) (node (lf 3162395) (lf 8707863083279293595668) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 1335429) (lf 3457321) (lf 90170288537626) (lf 1335429)) (node (lf 99517413531813) (lf 1135012668878323776) (lf 130857722298476) (lf 99517413531813)) (node (lf 35738221977629) (lf 1144031961552781398) (lf 35738221977629) (lf 35738221977629)) (node (lf 16846282987) (lf 9445804897225986129928) (lf 16846282987) (lf 16846282987))) (node (node (lf 1155085) (lf 3187075) (lf 8781442900588476366880) (lf 1155085)) (node (lf 8633913991695749628042) (lf 9150485864056349065240) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 106115557105825) (lf 1112485874916261908) (lf 106115557105825) (lf 106115557105825)) (node (lf 2023669) (lf 792710506137124876) (lf 2023669) (lf 2023669))) (node (node (lf 7895918115861830975622) (lf 1144001176099864606) (lf 8191147095726255112234) (lf 7895918115861830975622)) (node (lf 1450033) (lf 1026922976333217820) (lf 1450033) (lf 1450033)) (node (lf 14698602707) (lf 1112510067527876678) (lf 14698602707) (lf 14698602707)) (node (lf 2072701) (lf 891800691847462926) (lf 2072701) (lf 2072701))) (node (node (lf 34636696870927) (lf 963853892805378072) (lf 140749300564016) (lf 34636696870927)) (node (lf 1564857) (lf 7084360466799689891884) (lf 1564857) (lf 1564857)) (node (lf 16913244378) (lf 8781316786604770230280) (lf 16913244378) (lf 16913244378)) (node (lf 70926084087873) (lf 87970862596116) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 10000343173) (lf 3391803) (lf 8781442897289941483546) (lf 10000343173)) (node (lf 6912548903) (lf 138548129792096) (lf 6912548903) (lf 6912548903)) (node (lf 139100906021037) (lf 135798813556744) (lf 139100906021037) (lf 139100906021037)) (node (lf 132507057823917) (lf 8191020978444014092300) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 11879456909) (lf 95667176431662) (lf 129753110380576) (lf 11879456909)) (node (lf 59927477755949) (lf 810734797835190300) (lf 59927477755949) (lf 59927477755949)) (node (lf 14228717700) (lf 1112482577186635808) (lf 14228717700) (lf 14228717700)) (node (lf 2007157) (lf 108861046964236) (lf 2007157) (lf 2007157))) (node (node (lf 6789122479188201341064) (lf 900815592314437678) (lf 11409227818) (lf 6789122479188201341064)) (node (lf 132503030849709) (lf 117654187327516) (lf 132503030849709) (lf 132503030849709)) (node (lf 122609976631495) (lf 1112511168515915868) (lf 122609976631495) (lf 122609976631495)) (node (lf 141304224522429) (lf 990885382684229646) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 18144022470681) (lf 774706006990356510) (lf 122058407919676) (lf 18144022470681)) (node (lf 4362543145) (lf 9150485875051465343020) (lf 4362543145) (lf 4362543145)) (node (lf 1004422578034032798) (lf 90169080578056) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3219847) (lf 8191147083631627206676) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11208302727) (lf 3178841) (lf 1062934181703254042) (lf 11208302727)) (node (lf 97318121824421) (lf 963853888912588824) (lf 97318121824421) (lf 97318121824421)) (node (lf 8523341883) (lf 792710503654096908) (lf 8523341883) (lf 8523341883)) (node (lf 132507192090799) (lf 8781343810401557757964) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1220629) (lf 954846693215076376) (lf 96768029491236) (lf 1220629)) (node (lf 103915728511141) (lf 1026913080728420380) (lf 103915728511141) (lf 103915728511141)) (node (lf 48933166964745) (lf 12013830180) (lf 48933166964745) (lf 48933166964745)) (node (lf 16443416757) (lf 8707863078881247084556) (lf 16443416757) (lf 16443416757))) (node (node (lf 981871590588432522) (lf 1035933476740448320) (lf 9445795908718429044778) (lf 981871590588432522)) (node (lf 7084346957107568115856) (lf 6641584558137745408030) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 66526426882073) (lf 1071986465699643500) (lf 66526426882073) (lf 66526426882073)) (node (lf 141304358985967) (lf 13288128526) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 106113677910169) (lf 1116985076229275688) (lf 8707863110767084290118) (lf 106113677910169)) (node (lf 9150449853405299277976) (lf 8855301942174068244526) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 12987084341976316444704) (lf 8707655911099364409352) (lf 12987084341976316444704) (lf 12987084341976316444704)) (node (lf 3211535) (lf 990873288056700948) (lf 3211535) (lf 3211535)))) (node (node (node (lf 84122371432581) (lf 3514795) (lf 6272631663363885400096) (lf 84122371432581)) (node (lf 10994520702001000833058) (lf 7822194189957278826520) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 70922862567457) (lf 1112519959240359948) (lf 70922862567457) (lf 70922862567457)) (node (lf 70926084202545) (lf 8191093036038052151308) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 954846693886673028) (lf 125353654517788) (lf 1153011673150980132) (lf 954846693886673028)) (node (lf 1433647) (lf 1144008871808172060) (lf 1433647) (lf 1433647)) (node (lf 1827023) (lf 990888681219186736) (lf 1827023) (lf 1827023)) (node (lf 1153058410315284664) (lf 9932275726) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 51129505521685) (lf 136348770959456) (lf 999895880608448560) (lf 51129505521685)) (node (lf 103916265447589) (lf 6420241649148895789096) (lf 103916265447589) (lf 103916265447589)) (node (lf 14832853147) (lf 720650709317566472) (lf 14832853147) (lf 14832853147)) (node (lf 70927023841345) (lf 1153052355081388046) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 15235113123) (lf 963865987433283630) (lf 17180917848) (lf 15235113123)) (node (lf 9224227824150620029098) (lf 9150548936441364922432) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16443547813) (lf 999873890375893000) (lf 16443547813) (lf 16443547813)) (node (lf 3293467) (lf 130851816718356) (lf 3293467) (lf 3293467))))) (node (node (node (node (lf 1204363) (lf 3244331) (lf 6936741468317866606618) (lf 1204363)) (node (lf 125905424130181) (lf 1117002668415320136) (lf 125905424130181) (lf 125905424130181)) (node (lf 33538661785629) (lf 1135039055815114848) (lf 33538661785629) (lf 33538661785629)) (node (lf 9224444023324234498218) (lf 990868890009583628) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 774698310208405636) (lf 3416479) (lf 103364830920736) (lf 774698310208405636)) (node (lf 26941055131661) (lf 954846690329395224) (lf 26941055131661) (lf 26941055131661)) (node (lf 141300197695649) (lf 1112518860265586708) (lf 141300197695649) (lf 141300197695649)) (node (lf 2007219) (lf 8707655913298387664908) (lf 2007219) (lf 2007219))) (node (node (lf 48929945329673) (lf 1116985075893731368) (lf 846770194340085802) (lf 48929945329673)) (node (lf 62125695688745) (lf 900825483422728220) (lf 62125695688745) (lf 62125695688745)) (node (lf 1744981) (lf 1112518863621029958) (lf 1744981) (lf 1744981)) (node (lf 114852675792889672658419772) (lf 10737680398) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 105014166282395) (lf 94567664025628) (lf 8117459208518689669180) (lf 105014166282395)) (node (lf 1564851) (lf 7084387488397454164012) (lf 1564851) (lf 1564851)) (node (lf 69825498701911) (lf 8191047997842755108872) (lf 69825498701911) (lf 69825498701911)) (node (lf 141304358969585) (lf 738671708655091732) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 11074117765) (lf 3277117) (lf 8117414153830718210074) (lf 11074117765)) (node (lf 11342766215) (lf 1135039057157390448) (lf 11342766215) (lf 11342766215)) (node (lf 139100905971885) (lf 16577003528) (lf 139100905971885) (lf 139100905971885)) (node (lf 1080994218402152620) (lf 9445399575458545303564) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 11879587985) (lf 117657408987222) (lf 6936741473815424745508) (lf 11879587985)) (node (lf 59926403915789) (lf 86867861291036) (lf 59926403915789) (lf 59926403915789)) (node (lf 1630279) (lf 87968916897824) (lf 1630279) (lf 1630279)) (node (lf 8121131061) (lf 990868890010189836) (lf 8121131061) (lf 8121131061))) (node (node (lf 828750302635278472) (lf 1080959577409585198) (lf 8191345254109859774506) (lf 828750302635278472)) (node (lf 132504104607919) (lf 131948912312348) (lf 132504104607919) (lf 132504104607919)) (node (lf 1108007568553951382) (lf 1112518865097424988) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 139104127525053) (lf 891809487940616206) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 53328528793625) (lf 954849992085504030) (lf 990900775847395398) (lf 53328528793625)) (node (lf 8120639529) (lf 963864884700430380) (lf 8120639529) (lf 8120639529)) (node (lf 9371950412022486253726) (lf 7305676339897124077576) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3178761) (lf 7305757411287486660628) (lf 3178761) (lf 3178761)))) (node (node (node (lf 891803995751907463) (lf 3244381) (lf 120956614574106) (lf 891803995751907463)) (node (lf 97318121808009) (lf 1116976278524887064) (lf 97318121808009) (lf 97318121808009)) (node (lf 12953575599) (lf 1112492471449255948) (lf 12953575599) (lf 12953575599)) (node (lf 140203907735727) (lf 6936696424625011425292) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 83417800140907063963435012) (lf 1134990678310223896) (lf 103365099356196) (lf 83417800140907063963435012)) (node (lf 130304812916909) (lf 1144006672784883740) (lf 130304812916909) (lf 130304812916909)) (node (lf 1646729) (lf 846775147645337642) (lf 1646729) (lf 1646729)) (node (lf 2040055) (lf 130851279847436) (lf 2040055) (lf 2040055))) (node (node (lf 18143888236565) (lf 1144019867797536832) (lf 8191201142220318539824) (lf 18143888236565)) (node (lf 8855301943827497287824) (lf 8855193846986918133790) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 66526426865737) (lf 6272523563778688778248) (lf 66526426865737) (lf 66526426865737)) (node (lf 141304358756543) (lf 720910) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 88521290481808) (lf 864785696119324716) (lf 8781713137456840015942) (lf 88521290481808)) (node (lf 67623924883483) (lf 963865984212058158) (lf 67623924883483) (lf 67623924883483)) (node (lf 15772475619) (lf 8117414143935113560072) (lf 15772475619) (lf 15772475619)) (node (lf 3326223) (lf 1071938082557329428) (lf 3326223) (lf 3326223)))) (node (node (node (lf 110511187435657) (lf 3285391) (lf 90170691190816) (lf 110511187435657)) (node (lf 1342104577880973346) (lf 9371720692151699734552) (lf 1342104577880973346) (lf 1342104577880973346)) (node (lf 96718788228421268288241712) (lf 98417699536910) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 141303419363565) (lf 6494019602851450667020) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 954862087250813060) (lf 138547794247708) (lf 8781641061171104284708) (lf 954862087250813060)) (node (lf 25841409253391) (lf 1026916379263352860) (lf 25841409253391) (lf 25841409253391)) (node (lf 16040845519) (lf 12013928496) (lf 16040845519) (lf 16040845519)) (node (lf 8389615675) (lf 792718200033984526) (lf 8389615675) (lf 8389615675))) (node (node (lf 33537050976269) (lf 1135039056821846128) (lf 1153018270220746800) (lf 33537050976269)) (node (lf 134702859460773) (lf 900812290893873192) (lf 134702859460773) (lf 134702859460773)) (node (lf 14698569883) (lf 999873890375286792) (lf 14698569883) (lf 14698569883)) (node (lf 70927023743073) (lf 693635712381304852) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 55528357437477) (lf 1135002773273673774) (lf 122060555403356) (lf 55528357437477)) (node (lf 1548349) (lf 1135012667535917120) (lf 1548349) (lf 1548349)) (node (lf 131407143526599) (lf 1152996279988191240) (lf 131407143526599) (lf 131407143526599)) (node (lf 3211553) (lf 9445804903823055896596) (lf 3211553) (lf 3211553)))))) (node (node (node (node (node (lf 155655) (lf 3195173) (lf 8117288053041151606810) (lf 155655)) (node (lf 88255274414894044026257412) (lf 1080966174814896186) (lf 130856648556636) (lf 88255274414894044026257412)) (node (lf 33539064504365) (lf 963880277863219272) (lf 33539064504365) (lf 33539064504365)) (node (lf 1108012517094375590) (lf 9445723832432693313544) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 7379454313395251101828) (lf 3252619) (lf 8117333092335960277024) (lf 7379454313395251101828)) (node (lf 129204227498147) (lf 810731502253277208) (lf 129204227498147) (lf 129204227498147)) (node (lf 106115691421857) (lf 135804584968206) (lf 106115691421857) (lf 106115691421857)) (node (lf 16175194289) (lf 8191120057635816423436) (lf 16175194289) (lf 16175194289))) (node (node (lf 10268893319) (lf 864777999202385950) (lf 130852890460196) (lf 10268893319)) (node (lf 131403384971431) (lf 864790088797028380) (lf 131403384971431) (lf 131403384971431)) (node (lf 13826064528) (lf 1112497972228702268) (lf 13826064528) (lf 13826064528)) (node (lf 16980598971) (lf 1062934181702746126) (lf 16980598971) (lf 16980598971))) (node (node (lf 1302559) (lf 83572547616792) (lf 9445723854422925869104) (lf 1302559)) (node (lf 9002857885867424759956) (lf 9150548923247225389096) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53332555767837) (lf 6936642379230459625480) (lf 53332555767837) (lf 53332555767837)) (node (lf 70926889590849) (lf 8781343814799604269076) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 872488965) (lf 3260721) (lf 8781415875692177211418) (lf 872488965)) (node (lf 8412526040113757855906) (lf 1144030863249358932) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 95509714816837451367415836) (lf 9372063014101892137072) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 132507057873125) (lf 5903624713299868942348) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 148437157003279) (lf 3408255) (lf 999887084515426336) (lf 148437157003279)) (node (lf 33538124898317) (lf 1026904284635856920) (lf 33538124898317) (lf 33538124898317)) (node (lf 9445602264933595480224) (lf 98416626171930) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 2056419) (lf 8117414146134136815628) (lf 2056419) (lf 2056419))) (node (node (lf 88520954929301) (lf 94567328907308) (lf 891806190613872682) (lf 88520954929301)) (node (lf 62126769446953) (lf 1135012667535654940) (lf 62126769446953) (lf 62126769446953)) (node (lf 16443482325) (lf 1466456) (lf 16443482325) (lf 16443482325)) (node (lf 139105067180253) (lf 90165859352590) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 122608365592731) (lf 117657408552988) (lf 12617187388) (lf 122608365592731)) (node (lf 2023615) (lf 7822284272944942678060) (lf 2023615) (lf 2023615)) (node (lf 1576312652513853470) (lf 8191075019440519381000) (lf 1576312652513853470) (lf 1576312652513853470)) (node (lf 141303956250817) (lf 93468420816916) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 1105927) (lf 3440961) (lf 8117459189826991996954) (lf 1105927)) (node (lf 15503581351) (lf 711652306021744664) (lf 15503581351) (lf 15503581351)) (node (lf 1135011022429913260) (lf 1112470481216372748) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 69826572574823) (lf 6936669403027247153164) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10134659219) (lf 83572212072472) (lf 8707628904894762926116) (lf 10134659219)) (node (lf 130304007577771) (lf 1134993975837704220) (lf 130304007577771) (lf 130304007577771)) (node (lf 127008023044231) (lf 16577200160) (lf 127008023044231) (lf 127008023044231)) (node (lf 16712114389) (lf 1152998479011446796) (lf 16712114389) (lf 16712114389))) (node (node (lf 10404224882845128286226) (lf 864793392365174842) (lf 8707863095373921501226) (lf 10404224882845128286226)) (node (lf 106114751766673) (lf 1135032458745249820) (lf 106114751766673) (lf 106114751766673)) (node (lf 66526426882133) (lf 16577708126) (lf 66526426882133) (lf 66526426882133)) (node (lf 9335178535360133824700) (lf 1071953475719790606) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 53330676293657) (lf 1134993977180651550) (lf 1153030364848652358) (lf 53330676293657)) (node (lf 16711622837) (lf 1144008871808598060) (lf 16711622837) (lf 16711622837)) (node (lf 53332690018337) (lf 8707628889501600137224) (lf 53332690018337) (lf 53332690018337)) (node (lf 3326217) (lf 8781496937186935144468) (lf 3326217) (lf 3326217)))) (node (node (node (lf 9740205152082650513412) (lf 3244383) (lf 8707863086577828479002) (lf 9740205152082650513412)) (node (lf 792726454291169416) (lf 7379409281792660979736) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 17114325179) (lf 999897532962947084) (lf 17114325179) (lf 17114325179)) (node (lf 8855513644349823500462) (lf 8781370831999322030092) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 99516071190675) (lf 98965375057948) (lf 8707755005684329529380) (lf 99516071190675)) (node (lf 130304812884109) (lf 900814488306286620) (lf 130304812884109) (lf 130304812884109)) (node (lf 1794187) (lf 12013879338) (lf 1794187) (lf 1794187)) (node (lf 70926621122649) (lf 693635708220506126) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 33537051025429) (lf 1117009265149542484) (lf 8117459201921619902512) (lf 33537051025429)) (node (lf 1532083) (lf 783713203023888414) (lf 1532083) (lf 1532083)) (node (lf 66526963769369) (lf 8190984947447971807240) (lf 66526963769369) (lf 66526963769369)) (node (lf 9445881521099733975230) (lf 14764703758) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1335331) (lf 1116987275252531244) (lf 1071977664975962200) (lf 1335331)) (node (lf 105016045559963) (lf 9150666023434607001652) (lf 105016045559963) (lf 105016045559963)) (node (lf 1603345246266892324) (lf 8117459179931387346952) (lf 1603345246266892324) (lf 1603345246266892324)) (node (lf 3375385) (lf 8781641052375011262484) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1106053) (lf 3375401) (lf 6493992588950267789338) (lf 1106053)) (node (lf 99517413499043) (lf 963875883037933632) (lf 130856782774366) (lf 99517413499043)) (node (lf 68723570860077) (lf 9150548947436481200212) (lf 68723570860077) (lf 68723570860077)) (node (lf 16846266603) (lf 130851011411976) (lf 16846266603) (lf 16846266603))) (node (node (lf 1155211) (lf 3449251) (lf 8117360113933724549152) (lf 1155211)) (node (lf 8633859947400709554314) (lf 7896107267041817853976) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 141300197744801) (lf 130853897093134) (lf 141300197744801) (lf 141300197744801)) (node (lf 17248952497) (lf 9445498654650347634700) (lf 17248952497) (lf 17248952497))) (node (node (lf 10671546503) (lf 86870747512862) (lf 7305703380186586021930) (lf 10671546503)) (node (lf 1071961176731410602) (lf 900822184887795740) (lf 1071961176731410602) (lf 1071961176731410602)) (node (lf 14430150867) (lf 1112510066856788028) (lf 14430150867) (lf 14430150867)) (node (lf 16846250171) (lf 765699900402040846) (lf 16846250171) (lf 16846250171))) (node (node (lf 34636831121423) (lf 810731505474502680) (lf 9445732861622180626480) (lf 34636831121423)) (node (lf 466967) (lf 783720899605282860) (lf 466967) (lf 466967)) (node (lf 139103053766869) (lf 8191020976244990836744) (lf 139103053766869) (lf 139103053766869)) (node (lf 70926621089889) (lf 720657310145576980) (lf 70926621089889) (lf 70926621089889)))) (node (node (node (lf 2483134469) (lf 3424567) (lf 8191147086930162090010) (lf 2483134469)) (node (lf 8412526040113757855876) (lf 126453501706336) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 139101174472891) (lf 1112492471180820488) (lf 139101174472891) (lf 139101174472891)) (node (lf 130307900350637) (lf 7305577262904345001996) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 9731940489) (lf 9664815132) (lf 120957017227296) (lf 9731940489)) (node (lf 26941055082509) (lf 756691601501437980) (lf 26941055082509) (lf 26941055082509)) (node (lf 14295834757) (lf 12013748250) (lf 14295834757) (lf 14295834757)) (node (lf 1859763) (lf 891789697939456012) (lf 1859763) (lf 1859763))) (node (node (lf 101715631349909) (lf 1144008872681259052) (lf 8781541985277836836906) (lf 101715631349909)) (node (lf 11216124835161333661736) (lf 1080980466318344220) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1098999269653364884) (lf 130849870561368) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 141304224719069) (lf 792726996127137806) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 999903581619609750) (lf 138548129792028) (lf 120958896275516) (lf 999903581619609750)) (node (lf 9076653869361316282518) (lf 7896107278036934131756) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 140202699612319) (lf 6936714436824497684488) (lf 140202699612319) (lf 140202699612319)) (node (lf 1157564758855909568) (lf 7305703368091958116372) (lf 1157564758855909568) (lf 1157564758855909568)))) (node (node (node (lf 2617368583) (lf 3227975) (lf 990876586591584282) (lf 2617368583)) (node (lf 26940786647049) (lf 810731499300290584) (lf 26940786647049) (lf 26940786647049)) (node (lf 4362592303) (lf 806234502648332300) (lf 4362592303) (lf 4362592303)) (node (lf 1648386740367253550) (lf 8191048000041778364428) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 14161207443) (lf 837753102903230488) (lf 792723700276658212) (lf 14161207443)) (node (lf 103915460059277) (lf 837761893560287260) (lf 103915460059277) (lf 103915460059277)) (node (lf 1035945575462789254) (lf 98417297260580) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 16980549813) (lf 8781641047976964751372) (lf 16980549813) (lf 16980549813))) (node (node (lf 1270046982769172498) (lf 900825487919087680) (lf 130853293113386) (lf 1270046982769172498)) (node (lf 132504104607913) (lf 1135043453861691420) (lf 132504104607913) (lf 132504104607913)) (node (lf 53332287348761) (lf 15839158380) (lf 53332287348761) (lf 53332287348761)) (node (lf 115457138711704186634747966) (lf 12616957966) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 10625756967207516225560) (lf 900812294115098664) (lf 8781641079862801956934) (lf 10625756967207516225560)) (node (lf 12416524441) (lf 7084360467899201519662) (lf 12416524441) (lf 12416524441)) (node (lf 70925010313249) (lf 8117360100739585015816) (lf 70925010313249) (lf 70925010313249)) (node (lf 3260685) (lf 8707754996888236507156) (lf 3260685) (lf 3260685)))) (node (node (node (lf 92918464454791) (lf 3375457) (lf 140747824168986) (lf 92918464454791)) (node (lf 1400875) (lf 6420241640352802766872) (lf 1400875) (lf 1400875)) (node (lf 1581121) (lf 1062947927746248716) (lf 1581121) (lf 1581121)) (node (lf 1974385) (lf 7305649320498383061004) (lf 1974385) (lf 1974385))) (node (node (lf 117108257235077) (lf 116557561364508) (lf 11006574628) (lf 117108257235077)) (node (lf 8707709976289488486540) (lf 1080958476085461020) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 761869) (lf 1112519961253625898) (lf 761869) (lf 761869)) (node (lf 13872496543863466033208) (lf 81369766199310) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 51131384569883) (lf 1135024763170685014) (lf 8781541988576371720240) (lf 51131384569883)) (node (lf 33538930286613) (lf 8855401012569777553438) (lf 33538930286613) (lf 33538930286613)) (node (lf 14967087323) (lf 9445363544462503018504) (lf 14967087323) (lf 14967087323)) (node (lf 70927023841401) (lf 15838576654) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 11476967587) (lf 837765197866680366) (lf 1071978764487606360) (lf 11476967587)) (node (lf 105015911211163) (lf 900825485033406528) (lf 105015911211163) (lf 105015911211163)) (node (lf 16443613413) (lf 8781541966586139164680) (lf 16443613413) (lf 16443613413)) (node (lf 3195163) (lf 8781650059574266019860) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 1138823) (lf 3522857) (lf 8707601877799440515098) (lf 1138823)) (node (lf 125905692598437) (lf 1144019868133081152) (lf 140753327095916) (lf 125905692598437)) (node (lf 68723839311925) (lf 9372026971011221946454) (lf 68723839311925) (lf 68723839311925)) (node (lf 16040943787) (lf 792710503452491788) (lf 16040943787) (lf 16040943787))) (node (node (lf 1206988891270258692) (lf 3219847) (lf 9445525687243228184608) (lf 1206988891270258692)) (node (lf 1417261) (lf 9298059816646293913624) (lf 1417261) (lf 1417261)) (node (lf 141300197728417) (lf 846775146168942612) (lf 141300197728417) (lf 141300197728417)) (node (lf 2056437) (lf 8117360102938608271372) (lf 2056437) (lf 2056437))) (node (node (lf 1253401) (lf 864783496760524840) (lf 96768432144426) (lf 1253401)) (node (lf 26941189365801) (lf 1116994970222805020) (lf 26941189365801) (lf 26941189365801)) (node (lf 14430134419) (lf 999907980940656710) (lf 14430134419) (lf 14430134419)) (node (lf 70926889492573) (lf 87966836064270) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 52228882915343) (lf 83572548173848) (lf 9445795912016963928112) (lf 52228882915343)) (node (lf 1515687) (lf 7822230229749414133804) (lf 1515687) (lf 1515687)) (node (lf 138553297944788) (lf 9445399573259522048008) (lf 138553297944788) (lf 138553297944788)) (node (lf 141304359002361) (lf 8707583860102396117012) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 11074084997) (lf 3440955) (lf 9445525683944693301274) (lf 11074084997)) (node (lf 3154436131) (lf 139647641436256) (lf 3154436131) (lf 3154436131)) (node (lf 106115557138605) (lf 990890333439754248) (lf 106115557138605) (lf 106115557138605)) (node (lf 139104396091565) (lf 81373255860236) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 97317584773257) (lf 102264246198330) (lf 130852622024736) (lf 97317584773257)) (node (lf 59926672416781) (lf 864777994168942620) (lf 59926672416781) (lf 59926672416781)) (node (lf 15302459524) (lf 1112485875721568288) (lf 15302459524) (lf 15302459524)) (node (lf 8389599349) (lf 8707754992490189996044) (lf 8389599349) (lf 8389599349))) (node (node (lf 720660063086346376) (lf 954858787842981934) (lf 1062942977796276266) (lf 720660063086346376)) (node (lf 106114751783081) (lf 1117010363385823260) (lf 106114751783081) (lf 106114751783081)) (node (lf 122609976631447) (lf 14765416540) (lf 122609976631447) (lf 122609976631447)) (node (lf 139104664527069) (lf 11408850958) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 35736342749213) (lf 783713206245113886) (lf 129754989428796) (lf 35736342749213)) (node (lf 4362543129) (lf 9371846803936382615596) (lf 4362543129) (lf 4362543129)) (node (lf 1144036915530088606) (lf 8707601867903835865096) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3227907) (lf 96766955749396) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13355786375) (lf 3277145) (lf 1071941381092212762) (lf 13355786375)) (node (lf 92919941079177) (lf 83569326391320) (lf 92919941079177) (lf 92919941079177)) (node (lf 8523341871) (lf 792710508217499660) (lf 8523341871) (lf 8523341871)) (node (lf 140203907735783) (lf 9445426597056309575692) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 29138736029715) (lf 963853892469833752) (lf 8707655926492527198244) (lf 29138736029715)) (node (lf 97318390243469) (lf 1080956277062172700) (lf 97318390243469) (lf 97318390243469)) (node (lf 1646791) (lf 16577232932) (lf 1646791) (lf 1646791)) (node (lf 991351) (lf 8781650055176219508748) (lf 991351) (lf 991351))) (node (node (lf 981886983952621706) (lf 1080969473014235200) (lf 9445804915917683802154) (lf 981886983952621706)) (node (lf 8855301943827497320616) (lf 7084306415907579953182) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 53332287332425) (lf 5460866824533992112136) (lf 53332287332425) (lf 53332287332425)) (node (lf 141304358985951) (lf 1071965570347876366) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 106113677910161) (lf 1134999474738790440) (lf 8781650087062056714310) (lf 106113677910161)) (node (lf 1531963) (lf 7896107279136445759534) (lf 1531963) (lf 1531963)) (node (lf 15504023779) (lf 8781442887394336833544) (lf 15504023779) (lf 15504023779)) (node (lf 3244303) (lf 999880487445659668) (lf 3244303) (lf 3244303)))) (node (node (node (lf 92919001325701) (lf 3391845) (lf 6936714450018637217824) (lf 92919001325701)) (node (lf 1342097980676988962) (lf 774702705234247704) (lf 1342097980676988962) (lf 1342097980676988962)) (node (lf 70922862534689) (lf 1153057303689166860) (lf 70922862534689) (lf 70922862534689)) (node (lf 70926084186161) (lf 90169349013516) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 954862087250813074) (lf 126453166161948) (lf 8191345250811324891172) (lf 954862087250813074)) (node (lf 26941189349391) (lf 837765192095219740) (lf 26941189349391) (lf 26941189349391)) (node (lf 1958095) (lf 990888683031461936) (lf 1958095) (lf 1958095)) (node (lf 136905708437688) (lf 1071938082556772366) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 33537319477261) (lf 138547794247776) (lf 11811881008) (lf 33537319477261)) (node (lf 103916265447573) (lf 783718700582027304) (lf 103916265447573) (lf 103916265447573)) (node (lf 14967070931) (lf 738665108095483912) (lf 14967070931) (lf 14967070931)) (node (lf 70927023808625) (lf 5903651739295679725588) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 8338730055520019054755) (lf 95667176079406) (lf 1071986461069115480) (lf 8338730055520019054755)) (node (lf 9224227824150620029082) (lf 9371909865326282195008) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1099008066820260004) (lf 9127526408) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3326235) (lf 140747421515796) (lf 3326235) (lf 3326235))))) (node (node (node (node (lf 1335435) (lf 3309867) (lf 7305676349792728727578) (lf 1335435)) (node (lf 125906229502117) (lf 963886878154211412) (lf 125906229502117) (lf 125906229502117)) (node (lf 68723570810925) (lf 1144046255204073568) (lf 68723570810925) (lf 68723570810925)) (node (lf 1941613) (lf 9395355660) (lf 1941613) (lf 1941613))) (node (node (lf 94567463469188) (lf 3441021) (lf 8707709967489032486944) (lf 94567463469188)) (node (lf 59926672416811) (lf 9150539907251877609496) (lf 59926672416811) (lf 59926672416811)) (node (lf 141300197630113) (lf 806232304564568090) (lf 141300197630113) (lf 141300197630113)) (node (lf 2056439) (lf 8781442889593360089100) (lf 2056439) (lf 2056439))) (node (node (lf 48930482233353) (lf 783720902490964012) (lf 8117414162626811232298) (lf 48930482233353)) (node (lf 62126769446959) (lf 954868679756480540) (lf 62126769446959) (lf 62126769446959)) (node (lf 51133264076821) (lf 1071965574978715718) (lf 51133264076821) (lf 51133264076821)) (node (lf 114852675792889672658288700) (lf 1071944679626637326) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 122606352326811) (lf 95667175669788) (lf 108864268189756) (lf 122606352326811)) (node (lf 1466535) (lf 837764095133827116) (lf 1466535) (lf 1466535)) (node (lf 53332690001951) (lf 84671522357256) (lf 53332690001951) (lf 53332690001951)) (node (lf 141304358969537) (lf 90169885884436) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 1155205) (lf 3309885) (lf 103364428267546) (lf 1155205)) (node (lf 15503532199) (lf 1144046256412147824) (lf 15503532199) (lf 15503532199)) (node (lf 864795044787683500) (lf 1112518859460280328) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 1135039063399415980) (lf 5903651734897633214476) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 792721505079361672) (lf 9664815200) (lf 765702102512386084) (lf 792721505079361672)) (node (lf 59927477723149) (lf 1026907583170199580) (lf 59927477723149) (lf 59927477723149)) (node (lf 56630687899719) (lf 135800424169504) (lf 56630687899719) (lf 56630687899719)) (node (lf 8389566549) (lf 999876089399148556) (lf 8389566549) (lf 8389566549))) (node (node (lf 828750302635262088) (lf 1116988374428614702) (lf 120957688315946) (lf 828750302635262088)) (node (lf 132503030849681) (lf 136347495694364) (lf 132503030849681) (lf 132503030849681)) (node (lf 1108003719927611542) (lf 1071977669606621276) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 9445872513900345131228) (lf 96762929217550) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 53330676293663) (lf 963857191340261406) (lf 999907975236354118) (lf 53330676293663)) (node (lf 8120639513) (lf 9371909854331165917228) (lf 8120639513) (lf 8120639513)) (node (lf 53332690051161) (lf 765686709349597192) (lf 53332690051161) (lf 53332690051161)) (node (lf 3211529) (lf 846758099712180244) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1122313) (lf 3293533) (lf 8707854079378573721626) (lf 1122313)) (node (lf 101716168319113) (lf 1143997876691763224) (lf 101716168319113) (lf 101716168319113)) (node (lf 12953575583) (lf 891811141905858572) (lf 12953575583) (lf 12953575583)) (node (lf 131407411994799) (lf 720652912099065868) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 83418980732527781374738436) (lf 86870746972188) (lf 8707709969688055742500) (lf 83418980732527781374738436)) (node (lf 130304007577741) (lf 783720896249823260) (lf 130304007577741) (lf 130304007577741)) (node (lf 1794255) (lf 93464394358826) (lf 1794255) (lf 1794255)) (node (lf 2089207) (lf 140746884644876) (lf 2089207) (lf 2089207))) (node (node (lf 18143888236557) (lf 109960491696200) (lf 103365904662576) (lf 18143888236557)) (node (lf 8855301943827363070096) (lf 9150341752166807830558) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 48933972287513) (lf 6493884492663606050824) (lf 48933972287513) (lf 48933972287513)) (node (lf 140204578824415) (lf 129749620555790) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 105563922088088) (lf 900814493138354220) (lf 9445795924111591833670) (lf 105563922088088)) (node (lf 94905178124558541550665770) (lf 8855401021365870575662) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 15504007331) (lf 103363220307976) (lf 15504007331) (lf 15504007331)) (node (lf 3178773) (lf 1153002877057957908) (lf 3178773) (lf 3178773)))) (node (node (node (lf 110512261177481) (lf 3309935) (lf 8707601881097975398432) (lf 110512261177481)) (node (lf 96218878664867) (lf 7084333434206809341976) (lf 96218878664867) (lf 96218878664867)) (node (lf 96718788228421268288241696) (lf 98418102239246) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16175194349) (lf 6936741460621285212172) (lf 16175194349) (lf 16175194349))) (node (node (lf 1237015) (lf 139647305891868) (lf 122056797306916) (lf 1237015)) (node (lf 61026049810447) (lf 1080959575597105180) (lf 61026049810447) (lf 61026049810447)) (node (lf 16174932169) (lf 1071955129416925232) (lf 16174932169) (lf 16174932169)) (node (lf 8523833403) (lf 846761396367736846) (lf 8523833403) (lf 8523833403))) (node (node (lf 51129237020685) (lf 1144046256076603504) (lf 8191345257408394657840) (lf 51129237020685)) (node (lf 134702859460757) (lf 7896161319033439420456) (lf 134702859460757) (lf 134702859460757)) (node (lf 16846119067) (lf 9126920200) (lf 16846119067) (lf 16846119067)) (node (lf 70927023743041) (lf 8117261028144852451348) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 55528894308389) (lf 864790094165835828) (lf 8707863122861712195676) (lf 55528894308389)) (node (lf 35738222026805) (lf 1144019866924875840) (lf 35738222026805) (lf 35738222026805)) (node (lf 131407143526567) (lf 8191345235418162102280) (lf 131407143526567) (lf 131407143526567)) (node (lf 3244321) (lf 6272613645666841002010) (lf 3244321) (lf 3244321)))))))
set_option maxRecDepth 524288 in
private def p37224 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x340c68091710366075c0e988c711d60edc8cc88970faa028c053804f009a12028ccc0932236024481b808f1d421f2c3f79199000605228ccc09705560a9c277919722c61cf48c35171830e02440478093017e4d3c8cc9171267f11a418583a9035145c699f8f4909d2138c33385050bf2134c26d917126a7014426180a326a3213c44387d6a69f3d24049911b0c8a0bfc9a6c30d11c94d2e8c3808f09de3a829a2c091206e023c75084e726894d26051800702914d1e0478ea109ce16549a053458b2a05b48c353438fb6029a9a0c4ef230d4cfe0478ea10cfe4cf62789196a5eb024c97a533b8366024400f8011002e138c99d81ab0b6211b40d48a9f117e071c456533b916206fc45f5339914a20ca99bc08f036602fc03d8975038e236a99ac1bf11914cce0dd81c7121d4cc64bb81c711b94cbe226844f12614cb6234830aa64f4c9c497532b8126024421992a4a6531b7c32b826ca5ef11a497b532792461dec4955325843618f298ec45d26394c8e47d877711fd4c8671d931f82be3e1a98ec23b066e0c2a98dc78f11f51bce36e86f2a60b1b74922498392f6260c3be8974a5f7117c25452f784760c2a923c6dd248d4afe235866692e74afc4b9897b0f26255a95fd2bf25ee1e3c4a952f78f221e4c4b952eb8d964baa977c093011e4bba978c8f311d61e4c47d527ba5ee49ea4bfd2fb0f1e1de44bf49718d9e0e2211ac093046208d4119897125e224ea97bd2f726094c660c08e4ca62f23cc3c288fca62b1e1c4a0530788ce4c1a989c6df0e021d8a988c36508720f043678386a61f007400880f4a61b2294444497d92fa1e1c3c1895692fb25f43c8895aa5e3195c235831291070ef436b92f0902b220c40a530b81260cd497a530989520e5c1855307812602441b3870d07f54c164ae879312f14c0e4239301911e223297fd2ff12f21dbc4bb52ff8f0a1de44c252fd8d961d0a97dc9730eee25e297cc1bd120d0e2e1b2838aa5ef1de43bd8952a5eb197418652d3812602441b392d2a5e71c043a052f184a61bbc448c81511062242976c36507820e1a972d2ed25c94bbe31b82ee9ef7057c7bd52ed8f1e1de43c9895d1246255c38086370e814bae3198740a5d310e421e89230f26249a973d2e512ee1e1c4a952e58f0a1e4c4ad52e3924e1e1449652e1820a4b7e23681a8835b041422f81a8835706ac1d281aca5bb05a471f52bb88da4aea96dcf7b02da3f0296cc6cf0e854b5e26984b4a5ab4174765815f215d1fa644787e8a5a7116c1f952bb8122044495d4879910621e2968c6dd0d920f1c37952cf89ce164a966c5d70c0d4b2e38687668f771eec41683909027223c4094881910622027bbc1791eed4b2635583aea58f1c0435952c592d625c425f895ea5871b4c1c452c18e021cfc16e8742a57f25643ca89748ee34afc3c5877112b94afe4ad877f13094af60b6815f1f214aee2d881b0a5730d941c2438986ca0e22958c093011e4ac495bd2b522320af473e52b585460a9474e52b39302260c3ba8958a21b0afc88643df86c20f7a958c093011e39ae86b8e6b21770aac85d52af8f1a2602187c7010ec90c3618683a3061d4ab630892ab812607bc1474a7594f2156453a52a9821204ea3f2c87d0fc94a9e2ba81548e930d9c1fa869f075d0e0e1b283828e8b1d2434b8744a54b0d9c38383f8a5471b8c084850f0a794a8636e86c524e54a7e35385f6a4830d9c1f943d18dba0f4248ec6cd0e8d246648d891d0ab22462240c44f09020e449208842970f1b745c344ab8dc2090c2ef8604827f1a5c354852e826f04fc1cc8136894f12ac1ca84a6a53b1cc43d8859107a30f4494dc6c70ded4a665ff8c1f0f22308a94bc3cf027a0ea41345295872a0e8c13452938a52164a948c03f01354a3e1e7826aa51b00f4934528b82764a160479284a51304f40d183aea50f0f2c0ea813c8937126c24683ae813b023c172803d01394a1601d809aa5070f3437c5281807e12da93ec6dd24f949fe047803f013949f61e886f8a4f7260c4ba878112b149d693a83a50ed149e61e79277821204f293ac6df0a7a1aa43b1426d847e1822133c267072e09b2939c3d10ded2a7e08281030b6a139c0114a9d953a2a7c5528545155549c636386f0a4df0f4c37c4b8787a61bda5c1cb7f170e2e242a28b8296ff2dfc5c2854717012dfe2a6855916fd2a7654d8aa10a8e2a7254dc54d0ab22a6a936c2470bae1812935c6c50de149a6047809c9033225440c481b860a199a3dac7b5103609da933c2d7013949960c4926380a2028a40fc4ef23d11ee63dc881ea4c3007c27b860b09d5497e346850a901b21ac406525d8cfe182c31e525b85ee029492cd22904ed495e44b881aa4ab0124052525380a2494617d80a4900b48c4402524f814a48a6914881aa49b15ec275524b803e005405a82c50139492617c8276a48f0f44922c6c30de9213644a884ca487201c44b87bea4832294416523f84ba021a91ec119039548ee40c88950f9148e602880a4a46f19fc91ac4f70a1148ce3e49231912a1f4a917c12b075d48b644a87eca4571fbc914c8970fa920264438808a44f138428352258b0a1afc38f487390ea21ca911c44d06c209c420083dea443119c38683f6843b083410e8022a43f0f2c0ec813ca43b08fc302521b821214f21d9c3b307fe11f2374c6d70dd1) (ReplayFast.packedGroup 6 0x1bda23bc76d260a49ea1dac09101264cfa11ac235009a070c27384e30b72458c48789070f02245211ac1c30366139c271809325f216e48b1936d0d060c349ac8902838708d497c81c3046a1b7c0d681b30122024c0d5918f25761d6418683730f2e11dc1da895312664d944ac447781260c3446c88d712da23321dac093061a071c49d896b25364d5a1b9d33112b5070e0e186df036601341b9918f0df225ca1b9c23525f1094e8b18912846b070c0d9936c838706b40d9809103861e644ad8977037e4cc4970891283871b7c0d681b3011e004400b84e3009a070c97c9355231e4aec05f85030996022499482352662491c99b879311b225ac962929b22c908d627180170996254c4a8894f12aa174425f9164838701343a581b30386174411a936926d508d602685d10b9206cc04881bf038a45d454f92df11bd070e02692f5260e1b7c0d681b3011e005c271897712a6252449d870126764cbc23b847506c202fc03d935d00be246c4af8235038625d436b8253101e22944168833072203fc1da888306e615442ae813912d625941c983950d9a143c359830f0a7e17f426643b58d261af4373922312864ba48ac437381aa094c408889d1056220c1b9855d128603c44b241c387a649120d6c1b3011e004438a81c322fa4db40d6895326964c1c99d92f5017e01ec9ae932f12360ed4026911b09690ed61da9307129210143b6879d08fa25d442386d70d6e22329a5d17d035a254c0d981c326da1c542738091002e138c4bc936f0eea06ac8c78105035201342d983a707461a0c9b387aa835b06cc0e1936d01224d2c3d081ad26df45f427384e3121e16e48b1536d89c614149ae850aa697070c1e581b3269545f60e181b322fa4db41e5934b895211849a5536d8366070c8be804d0f1a1dcc9b485d126d74cf448353698122041468081a908da25728bec1c30e2a06cc2738091002e138c8be81ab231e04140d483a707461d7422f85b30f561eb43419367827a1bdc34d86990a7e18149b1c4db099945f68be81c30366139c271809326c616e49b4935d0a0a1a0c186890326ae171c8c6936722294da68be88b0a6cf0bfc7a15363a2fa070c0d984e326c64d74285933b0f42241a9aec08f26b94d8e271850512121a0c97a879d120624449b0c56326ad45f60e181b309ce023c27181bf22c616e454f917d26c222e44ac80bf00fa1e7428253618386458c54f81bf0366023c99e856322fa22e44a7935d80fa02fa8bec4e307961e8409e850500fa142a0e1c09322fa070c95d92f926ba4d843cf9363061a4d9c0de935911994d9e049830d1192244448193658ace4d5a9b1d17d03864aec97c93610f3e4d743ac9163119224442b39176a6c34d748be81c325764be423081b3009a12a43c285d1079a4cf4488535da2fa070c95d88d9121e06d44795359a22e3d1417f9192838745f438a81b30122024c9ac846d03520ea418581c311b225ac49d935d12a64d7c680879f26ae15544ba535d838623640e088f2a53715542a48975253625920e1c09322fa4d6423681b3012206a41d4830b231e06ac36f87150386233446b935d0f1a01343ac93570a9a151446d929b11a94d76049846d012206a41d4830b119a23449af8d010f3e25b69ab854d11b5070e9ac917d0e2a06cc0e381c326ba4d7c9ab85d10ace153c026896d0f3e25429abc09326ad4d7e8c7809103561b7c3ac804d1a021be481b535d812611b404881a907520c2c472535989ce138c2da9163121e4d3e46481c311bd45f60d984e70122138c8be85b30356458c486890f119224542a7859d22e945f68be934b0e2a06cc273808f09c61b8c99a85b922c64d3c48788c9017e4d649adc5050f52136c1e686f70d3614ea9acc0930d061e9c18689111206159c9abd1111e7e0bfc8bd53358122117c08881a8a2fb1c540d984e70122005c27192f90356463c2d986e3022206a41d193350f561eb434186f70d361a64363853f0c0a1644266917d0a0622ba99ac6e3009a1be493d533391e61dcc47f52f9a5f2254c99988d8a5f34be499a88d0a5f3071c97c5355a67622e29a7c1b3012206ac8b188b0a69706cc27384e3009a34042dc9163121e1dcc48a534788c21e8425453458b2a45f254fc01f0022005c2718109153d4d0645f88b9038a22ba99ec0911e7e062481553098be61902938c09308ba4c228bec091011e45f4722817920590f861b0814307c146661b083e0a32f1b7437c518f8122461e1cc8395035134060488d00911b223c44686eaa2fb057c0b18e96a2e3229445151638122458c81781891e85458e048818b03223bf288dc46f25ce25d484bc6dd24e140de97389589e93065c0a44ea1874a12a2027c6f524f501369a584e7012240dc0478ea10b2a01340b5804e809b139c02684e3012240dc7a49097032e463c9a585b90b2a4c1c049911b011e3a8447483db009d425e0478ea12682013446f8091206e023c750816b268a013e02791629f771cf42ca4d058312057c46f4d0188be12a41cc81a88767210c1d9404d809a34044574d038a1e14fa680c091206e023c750816b02da4d148b19187009f1cf499e404d8126446c0489037011e3a846828011003a4d1c026816b02be05940b69163212e3eec8c3873d0e76074c0799197087a0ddc8be82ab0dea249c4958567119501369a381871e92)) (q (ReplayFast.packedGroup 6 0x24c222844306f60bb430f87210e3a162437e8948809b013c1df80db009a03fc3f581430dea4c1c4a3894d0f0e252a37ad2b311ce256c3b7895c81ff170411a8011003a1b7437a837f0d8e03ea027c2350b82036c04781ad077e0ed443a888d11ba03fc23683a706fe013c37b80db0f55013e06d823501fe170404781ad077e0ed443a888d11ba11b41d3837f009d239e3bd8787130903fe11a85c101b6023c0d683bf076a21d444688dd06fe03fc02686f311051dc64be895913021e2c4bd42fd8a4a1aca07fc093046a170406d808f035a0efc1da8875111a23741bd80ff088a0bb404881b10d120eb41bf86f70f6103fe049888d012206c41d4830b011e06b41df83b510ea170409380ff046a036c46e837b09d2138c983843105fa19a431f92b1125e24a448f864b0ee2239c74f42fd81b608d42e0808f035a0efc1da8875111a2374048930703620eb41bf82fd009f013c02642fd81b608d42e0808f035a0efc1da8875111a23740498091086206c409383a9061603fc1bd876d11ce315c62a8e171cfa0bf434492b091cf06b4049816d1e8233dc8898cf521a20a8c17ec9231196247c1db82fd090123760488011003a110c0798465024e06c2446c08f035a0efc1da88750b8208d406d80910126068c446869d0d2e0dfc1fd8442911b023c0d683bf076a21d42e0823501b60044049801d111a074c079837b11ae220c02687b10f564c1c222868905d9223644688d78dba1bda452c0a3114701943e9c7d3112a1ef2446c3b501b6223445188830099228e049808f1cfa385c06d87b10f564bd43ac88a31d3d22361df80db012605b47a09113111a01343d887ab25ea1d648c288a385fe22d2446c0db110740dc97392af12e921d672d816d211d17061df84e7011e170471581690b2a3a5a416c399072a06c23f5c90712261e1c48845c1877e139c0b681650b2a3eca1dfc091011e39141da84ef20590ed62738594846b139c1da859504690ed6273808f0b2a0ed20dcc46507e5036e273808f0b2a036c0dc8235076b0ed40b7816d1d210ed674b816b22b508d6048808f076906e606d92d3037208d40eb81d9035a024c47988fd118e237c474810106c2114c2e0804d091e1274441879f11f61b5c35b83bf0ace1bb44448893114a21d441687eb0722048c118805f06162394119826b11c1220e46f88f309ce024427180930b7223fc2d0915d205e0f6c88a45c191fa1db44079333079a124e23084a281b706e411a84e70b2a0764008801d092e124c02685c111e623f498b88c711f61bcc36386c901ea23bc473858501b63eca2e0c5c10372125c026823509ce16540eb81d90122220c44685cb0b12244c4a6814320552236048808f0022024c00e8e97205a444c0b28fb301e60dec21b90d1054624840a189009107024404780110126007448789490286406c722902d02fe3de4079837b086e403c15189268b8306e424b804d090e124c11a84e70b2a075c0ec80910022138c049801d06ce4c1c1fd842b0b724bfc34f869701e6220c446897711fa23744a285c101b23ed2446c04d2666162437a8974910702440478f411d2e40b48bf8fb3032e059446f483387b605ac47443b38766240a3e0c09326391e7644387c0846b230c11a804d0f3a20ae4608785117d203e98b88fa8f3b1b7494146f98cfe0c321dad0291c8a060c816437386e623a420788e286e710442108920846b06e424b92d3116e22fc46184e70b2a22bc2c4841122b5070e18582470cc506e60d68cb71e22024c8408091200206e40e186e7035642440cb8913121e24543b9859d009a243411a8683061a425417f8902846b1b9c04780bf09c64d6a0e1c08f037202fc27181c309ba14120e1c08f017e004400b850306e506e60d68f11012240040dc819721221b9c98381ad0122400445b8143115d06e60d68f110126420404888b1035634041da86e70eb222d417f9094835b06e411a81c3036606b437c82350386138c3d2850a835b06b4273934511f91be668088b0876724041388904837308d41d981b9117d0ece11a88ae84a723e42309322846b08d40e181b30122094c0d59163121e0ecc3d2804d0b9217448ba43b3812206cc0e1823504a606ac8b1890f26da4d3a129c08f017e138c129850509b61b9c36f84610f360ecc18746e789ce138c2dc93350b650ece27484e709c61b7c2308759095234049388399072e16d4333853f0d5a181a129c08f017e139c008801709c61e942818d0106e616e211ac3b3046a094c0e1846f035a06cc27384e3267a244c99a935f0b650ece0d68093061a250411a935686e74d1c1e583c90111094e0d681b3012206ac1294235835a25dc0d981c30ba2013411a936d11ba06f42a78913266a25ba11ac7a70a0626042b18962838706b40d984e70122138c0e182350356463c1da85b30dc60ecc4ad897712820dcc4c28781118601349ae87ad0f561a0c4b186f726ae1b1c2ab89688d7b4c34451469389e2464223bc89710f50ece0e181b3046a463c23b804d0122139c0d584e30b6604440d4846508960ed42cd86930f5e4d04281868307661af4499895926c2253a35ec1c522ee23ec2b188ec8767254c4a4893b12ea25e44af86ff26ae1b5c2b4855d0ea223644b288a3027203c445283b312851a4e0e181b3046a463c27380910356138c2d986e30d86) (q (ReplayFast.packedGroup 6 0x17949bbc51d09754dd602b8022a6e703d4369821f078a4ae29b8c7bd109a13029b7c2f7249e385a9b6c51d09694dae0249250a6d3139433153678d5214fa9b2c2ff04ed211623f883510894d8e0f68022a6c3010c25d535f8bda17d4359412b825609629acc04126b14b96061814ca57b03240aa52b5808614a425d52898092028a93ac127025e0eba933c4fb0995458e2b885730bda1aca807c0010149385e17b827898af065c7a48261800e028a12cc25904c20eba54dc0490f9248c4052497989fa403a4acc105251124560848978913b1db4972404f89ee013a44dc4fd009d225e0498720912b13f448a488f89fa385a443c299256921f60b292bc90ef1b7c93a4751811e499a36dc567153517ee36d85fa87c70d841f146ed8dae1bb2375c6d70dd51bbe36b86ee8db31b643a847538db21d4a3a7c6d90e9d21ae1b38c569097024c8b1484189fa256241cc84b1071205e42588168ff3212c3fc47b3911e1eca3fbc8410fed1f7642087dc801b225c0064807912e201a431c89d1135215e44e8876906b227441a483f90d620fa427c87d10ad1ede44387b69063221c427482f912a218a1c8c83107211ece4178390801b1ecc00647b78f6e0032966c09103550fce28b83f2861f1b7c18752a78dc24b32939c091254d49be36e926ea4d71b74935526d8dba49ca90ec6e124d909b6370826c82af02440ab41538122054a0acc09102b1056e048815a8527024c149428d81260a323b1c6df0ec50fee1b383fa87f30d9c1fc476b8dbe1daa3b2c6df0ec90fd61b383f48523024c148429581260a52147c093051d05560488154813f023c04f46f18dba1bc23b4c6df0ed1034e1b580d2870f0d941c346078dc2181a301c6e10c05486e370921c8c0b1b8430246098dc218220fbc36903ed026e047809a9cfb1b8c90d453b8dc614ea2a1c6e30a8514f6371853c8a831b8c2a04949812639f2352c6a512914ab616692ac90d321f4434535d812200841428158a6b70b049555359875e04bc1bc80f2a6ab0114293934f8bea12ea9a5c4fb09d54a362b9928ca68f137c2c9487f90d621fa948c05325214d16055933ea52301541d7494f8126253a058c08f01624a429a0c029023a019299fc08f0066026a99ec0650f8f21043e3408d811e4a42045c08b001e023299dc6cb0e814cde0498617060a0a3a98bc11f0b9a0742117c04b262d089e1178015044d4cce2888580a51b15c43594cf58f5a33d43d747ef912e1fba400d28d100139f630c8e7ca663410c0ae8fc6a65f400c72e8e4702c63a9a801d00302be05e481e5003a13605b480153298f7e1f2e44b87caa647343468783aea63b085c1335317823e1354032530d808a12da910c36724414bfe2b7859292bb024c4ae52f3a5e63b240b78e4ea5e705ac0c1905aa5cf1c2c1c252e187964a0c09e52c588be4b140d743f786ce11941fb52df823e019271fce3f02ee05840bd8e4c9c7f4b7c0c1816f1c7d4b7e730816b200d285e50b8a110ef2284a681c6e31a054b2e1b383f6a58b0e64250453f8dc614fa95dc96b03911fb63f680df112a1f7a959c47106594ac60f081dd0796128a957c50f0d654a6e30b866892c700ec06480fa865f093c197487b90f6225c4b1528d90fa1f0a3f0c5c7023e072a035c8970fc101a6035800100d14a1e90f83cb25070e942505245a48a1642938c5270a424202923c105250d491629392238a42423a8bec5b30dc6044429f47e3910e1f8a438d30110e1458e30c84eaa2bb186c30c86b2a2b707d4011511b839244563f688950ff542562b7859490072104401508f89d6420630a86130d6540de23881cca0530bbc572500f8ade256497985b89d3f02442754e7d83ea0a5270bc7610b71340601b813304be023267bc7590cd133d63618746996f023c01e82cb013d315e38383f498ab185c16592aa930b07bc1124981879612824bec52901e925ee096808492f304bc1d786b10a7d25be26e876692db0b2c946483d90fa20f24b5c87d1001258e411832c90b7225c42d495d8c2e13aa4add2ed044925662b7891492ab15bc2dc49538d9a1d024a8c09101924a9a4a7c617052916f637186df0b79252e37186df0b6525261cf86af0c09251612f80889287009c03347f390fa1fca48dc6850cd124563ac85b8922700e4044490780ae4d8a473c2c903de08a246ec2d506a92236247849d075d21d61b58369004521263d8865d0f5520a643588288fd70074009809e8ecf010c29484b48e43184427546f7810e02141e781388cb700e425b4653808a12e22ddc3cf027916de2dd84df0b6d170627084e50b69120e32d865309d50fce086853c877f1b7c23392ca870b1b7c3b3437f886a1c1c3a0423586ce10c41c3838507e6010410781b98192008a07fc09101260d9c0dc404f8d06142a026c1ad09ce023c008801d046a0efc2e0804d06ee03cc097859510e90136027804d1226139c2ca890f0b124602026c04d009e17041df823501b6139c27181430b2a03fc2dc872081ff1b7c983844312960dfc37b404d809a013c1df80db0dca120c07f890702861fac4a34483809a013c1df80db1226050c3f5894c81ff01343b6823507fa06b41dc84831092212c45086e501b61adc07f87eba60e1eaa390c72102da3d040cb917e8e43023c70b81971d3103fe026876d0b8208d41fe80db011e) (ReplayFast.packedGroup 6 0x53b424f81dd09ca137c398858f0e5e1e8c3cd87a50cc61b84a9395290bfa4a346938a9d953a1b6c2a4cc0d0a9e15246084c0d981e156c60946db8ac21b6c2aa8c0caa5b139c010801b002a0454120549d808203dc07a8365293954ae9488088aa53077c2c78497093e1cc439787a509ca137c3cd86630cd20c1c247849d254e07740ef85750ae653b4a9386e10c0e1abc1d784bb0026003c08a55278dc215c42b784e509ce14f41d08113021a4a340fa829300460264a92c04505e5013e05c804eaa4713dc3418504aa43061c2da551f892e077aa8ec0510985546e2728151052954660878105010902b601980acaa2f0564a688154aa2b004c04d55138a66544602884c0aa1f15ec0cf85b4aa1b00fc25a550b8c220a4aa84c12f09320792098c13106ee03caa83c15900420a4aa82c04b0981540e08c815d0186037c3ef923128d5540606494ff87d20562a7ec7690ec60e5434b86f2a9f707c4230876509460cec1a9834d0cce175c11454f98af6055a120c02310ea09041d747038e061c1427554f783a606ba22bc4570e9d53d617c8278a9e74a841e884b8a9e31ebc3d686c324d953be30b935aa9db116c96554eb8df61d3a981c79908d6197418752a58d9e1c1c96592a5072a118c95692b88907120c3b246ed8ab21bb21dcc78707721bb4981847ea9d3182c31f54e78e020e12a72c0b524fd538e00784cca9c315bca6fc4fd09d50b16162927ea9bb4e344a754db8e0e0a4aa6cc46d0ed5535e2ba9040a9ab13842e085b308da1d92a3cd4792579534e0aa81590b2e5346232886aa99f1d643d754cd89ca18f242bc5750b25204642b8810a99713942c954c98076027aa0ac02928290bf629682fca98f15ec95e538f89fa4e3aa62d3870f79530e0cf92bca7f7190c31e870327f55306398859509ca18eaa5fc60f0c1a149ca5ec5210d6552ee24f835ea9731cc42c854b783d20812a5acea905564482a59d3ff0d6552c69188820a95f176c2eb8023099e133427c83f2928b04c44a254ad89f24a8aa55c4f9099952a600c8088a94f15ec0d754a5843e03daa51c7b90fb602829b7c29f26dd515ea2b84eaa943182c334549f8a4214f29b9c03f26e5522e369948aa93b031c1d7549b87ea1c3c275545989aa5162a4cc5e52501525e0038062a92b175c35954938af2186c27554818fde495ca408148a92315e42bb946ea91f15e4275548d8fba50aa9b9c0c912c64dcc04f548b843e4ae2a33c11f28cd522627d908ea90f0bec05354858c2e4dfaa41c2f704ed52060058276a8ff0bfc91c5441831201440619440a8fb16542c986cd0e061aca386c0c32899119e38684670ec951ee2ba81af28f311940ac4a2f943628a425f8a2e815b02b416f9268a8ef0bfc05454758322170ca1b547389d651c62bf857d28df17a42f786b2a8db00a402494150f7a48c4a17546b83124a22a34d433014d519e0249438a8cb14cc4d354638d9617daa30c3c5070d517e0f782cd0451517628b853ea8b703240ac5459845e012c2999370a8af056438783f4a8ab15bc2c845378a6e146aa29c0cb0a6a146aa28c56f09d5513e1098022a89b062c0a4544b808a15fc2be935f097551269fe84eaa88f119c38683f4a88b06240a491150395510e0c49441a70a0522a1fd08126fd50a628f9428a87b0bfc9f6943ba452029aa1cc1910b8e50dea159435839650ce4b587d8a863016c1d7542f8312028aa16c0c301bd50ae0c880a2a853046c06f542783de0b0411454258e6e14ac2cb54238c164dfe048937ea843024427c84eaa83f07d42f1541da7be1aca9d1c5f32745506e2f992b4a833047ca0bc04900c9505608c8064a8270a3c149823b08c60c42a08c03f013d503e17b80a481af07a414c820301ae1edaa06c2e5007a027aa05c60b269550263f287cea80f0f1c379540586020a3aa01c197014d500604880c901e6082c01153ff81e61b5407a41db866e076a9fec60f27f7183435953f981e603d49fbc6d525714fd6369838aa7e7030c0b28f48a7e31a2c398863ea7df130c17a85f90ccd4fb61519364a7d702442ba84eaa7d314cc260536583d24d929f3d28d0d66183c27553e5874a0c3a9f1d36b27c31f4c03153df8196146a9eec02104514f6e2f9930c81fb130c9a8923881ef03f400980f6a7b315cc2ba92caa7af1844163828ea7ab17a42f784ad251a165c9e9c62d09d54f462be86b2a79f059492c533da67a214a9d1c60b05b24e8a9e6c79d00c94f2e0cb80a2a79314cc50c5233812e48cc91c539380724e4a9e3c7310c7548ee01781e9012e48ec924539185ee4eac3ea87cb24ae4e4404b53c58f92025a9e1c2d324fd4f061e18386a77f0f0c36a8386a77b0b7c93f53bb8cde1c5431d53b9808a4ede2f984baa76b48cc04b53b38f621ebc9d8c7010ed54ebe233870d0ed54eb62eb8604a7570bdc91c53a985fe49529d3c4e10c794e96287853ca7471a0431e522f826648ba9d0c1ef05254e7e23192caa73b169c4348850a7371b343a15399909a1ef29cbc03b01f51d4601e8750a72b0b2c934539389b2015c0425391800a09da9c7c7590b654e3638883f6a7170ebc9c4c10b021e008a9c3d23101454e163f987d9014549660618148815349640545383803202129c0c1e904ed4cde1629336a6ff13f4926537d896a4dee36885f6841300c410480e326f3)))) (q (q (ReplayFast.packedGroup 6 0x1cec36185e7083a12cc02f80d5017a140c85591a9026e43c408c8371151607fc3c78a888bcf55146fc436f83a616d2100cae12aca035439786cf0e6e1b34365873b06de1074aa290df1bc2047410085d1017a427a100c1ff017a04da0ffca87154e08040ff8a77068629aa1b7cae12aca1cbc36787370d9a1b2c36186b506de559c76d436f862a03540be8b9b163e0d1c19d834d044e0dbc2e88c1109660dc415c956d172d0dbe06a8b0906de0dc425995452ada36dc08e8aa7150a29ac11982511022179a5cdc17d17362c242098b3f0f222bac1a58b3c973711d43ca8793083a30441b882b917360d2c5f34c11817a41fa58fcb1f2ad22c82570cc110e761b2c36687372aca3aac57081672ace164c2ba8e5295c31cec36586cd0e6e559475586cf26aa559c74e8e7905e60dc41568ae098231cec36586cd0e6e55943618eab02fa107404a8aab05e630445744eaba2c2107425984bb2a8a437c2698025007e37841278eab023a01a455587bf0f96025c0b294d70b2555be0be8171213d55b60ec807d026d55ae0b58c56aad315645925567807e12ea9b8d37100c955963658737256a3fcaab1c2512ac32244377555f83de08b2aaec0492681556e08c8371149d55661e584a4aaaf042429f5555874a0e5409e555380964fa2397c7370e5e485aaa6c9ad134a151c4d3554b935a15644d45549868e129aaa3c0210455551601c84baa98b14c4a8854ab832e4a228adc17d0572025a88cc5511451443629f94ab0a7903be07780e900452f8629e8a9c972b4d7c20ec0450975106620c841d081a2f8220ac41508062b841ff8ae48807105420184091729212615f8848a17b0124a62806697272e4c8a682bf22412e4e15582a7236d10565718b93082a2e72657c2a705660c2488c4c1386ce0d94aa64aa5aa922a92608caeb0ab22bc2604c2bd055642f2424c2a70572431a184c2ab221906c608281b0813303c4604404f8612013c2579522809f0c2429485270b1e013caa580991822212424e813b075a4f3c3424c11995e0c24293954b0b1e14a42b780992546013c2b885730aea139427384df182630449e7928d2a8a1a1424b813b01a61ec43d583970046195ca0f84ad09920172184c5990612246e059808c8d0b139c081c1070206008a184ccaf0e5e1cc4aa785710ae615d427284df061212ec8ad935f0d0654ea184c72f0e6215cc2ba84e509be005402286850dc20c24608828f2442246c1794309860a0c2417992cb0525456e2fb81f50bae1a1634286630cce4884aa346858d0a1e64179866d05260c249654caf813215d42b784e706d60d941b383a106d20e7434e915b05ea06c4aa895530072008c03681e1092e32baaa9c36b06ca55441c983a102760262aa8c529008603ea451c049114602929cbc36506d64e5a183c30706120ebaaa7c7350b31553624b87350885552eaa58b870131552e39786c70b31552615b8aaaaa8f0a4c18282f298af48b49188c56aa8b4884a7687aaaa8719f4a744b9794e2156c5cb5541849e36427a4d4031e921f5400195258f96025a865c02d2195537602480511ac553060868022a79f0da40fa928ca2b7304c60850d7872a235a865d3cf02ca1fcc3e780969827139426f8c0b8dc21b7c3364c098daa0e22603c2bf057a432a555caab22c20ae486b4aab85660abc86f4aa5aa7a3aac1568e78850b27944f1854d13cd026604c85750ade139c5528aab180e119414293890361301e5558aa50132301c2ba856f09ce55040d883ad021e042c608827f00452aae55280990aea15bc2728aab271a0a4c148836903ea0c240d883ad251a301e39785270b312aae2ba856f09ce125c39a8449088a16641b286d508ca06c41d6810f0216456c9464aa58ade15d404c882d09ca0054552829315564e32552c015013215d455282c3060a5372552c0990ade15d44168aa51557125c39a85990d061ec436388d6954b00fc552868329825492552c4b12a45028602480a0952b1beca75871f10c6229a547caa1151e2a94548854d15292a962aa854f18152a3e5508c07151e159c6044aa19556304c55085631549304e2b4856518252aae2a585510aa62aaa437d17110dd55061d384691821303618d82330901026660685990a4e0262a9ec2b705620ad47364099981a077c2ba8573092e53b404c867d2a76304417a953caa7f4ce444c553d8cfa54ec272863b0b3215c42b985750ade14a4657946eaa77139426f95398dc21b7c33140998d060262a99c0510092372aa97c04900cd54b6272809f002a0a4a607c059099902660ef8c0f2a5e30342ba8573092e53b424f848f093a077427284df0f52199c36f8307013254b414995332a6a178c9468365008a08ac25b807f04d532be6888caf19123514a948c9aaa6f010407955358b3212b4a91553383be125c24f81dd01660bcaa98c4e70742088602e8874813354bc3d486df0aea15cc24b94ed093e15c42b784e509ce54c42a183a10226043494681f50526178c0118221013154c6a9787a90dbe16642b8856f09ca137c29e83a102264a3426681f5095a178a04cc09905e554be27284df0f3e1e9c3314c0f83be125c24e85750ae653b460686e11822235c60755298186059c7a45527865a52c491c4f49a80648ac7a44c11929e25241b4928c981f198432c87a8981b077c2ba8573092e) (ReplayFast.packedGroup 6 0x22bc05d81ac9c3713a404784e301263a0c70d8ebd02c6239417b82ff1d2a3b143438668953f0ecc99588e907b63d2c1bd843d2bca3c9a45fc8bf153e490aaf3c093210a023c72f95e707652a7e1d980f109ce023c0498593153e397c84290a502da23cc4b495e7a65623a41ed909906f610f483c95e58546238a54fc4e70b26023c54f8e1b1d7a06240b188de953f139c2c984e302be341447988df1eb206fc2e78969214e23ac54f8f62a48722fc1d980f109ce024404784e31c9640142c9904f02f223cc46f85c3037e173c4b4905111d6416454fc79b0b7122fe1d980f101222a7c9679243209e22bc45d8587117d490e1d980f1259e2a7c04792431d7a57940b78ea5116207840a1842b116d579654f88aea4870ecc07892cf153e490aaedc0931e66065c89955d785460a9caeb837b1e96065c8d255d79e4e065c87652438766024c457924302d605b4a04d1a322620dec954c2a321d5490e45788b3116205ac0b68143234610c445b4a9f876603c4273808f0126076405e8593153e490c70d8f331e7e3d6414e92a8a4870ecc05e84e701e2164c04792431d2a13bc8b952438766139c0788593011e024c9218e8309de44c2921c117076604b427380f10b262a7c1b6808f05ee50246b28ebd0092575c1bd8e7103d20a64127802b0406490c03155d78122023c0498ea507b605bc47488e508c64902a04c3b3017a139c0788593153e076414e91e325530f140b688f311d6238c4b486cf087a4bbc95c88f9042a0c9c4704a9f8122023c725890389de413a1d9c3c50122024ca0495d71e024084af283b3017202f4954813b153e40ac1d283a920a20bdc18589391206167c49d43b3abca0244aeb8f7d28120eccaed904f02fe22baaf2d409078a138c08281d32bc204eaaebd4090766045c1b680932bae3bbc799802d0186059406e87e50f9e22bc05e8097053a3cfaaebc3c52bae0e9409d94090172138caf055d7a8120f1427195d70276578e05c95e189ba141aaefc16502da3f52aedc4e70b2a4c440f055d78766024c1d481052bae0c2caed88df11ca065c54f917505ee44caaedc105012605947d28fb105ee2a7c48181971fad575e082940907660f1405e88af02ca05ac7df84952bae22c2a04c3b3078a045c1b68139026e0e941d481052bb6502405d95df1a0a3e3c0b288aeabbf04dc1d983c502720e941d481052bb63bbc0b288df153e429aa04d5dd01260c2ca0455dd812642146828f32a81357747778f3f005a030c0b2829d01ba502404b55dd9a0a3e3c84681652b9d576e04880931e023df4810900502e222bc05d902b0616573e17b88e4a14f429c78b818b1eb5429e0cb8189214d4c0e15b913687670f14048808f1c62386c72595db2bbe023c0488e4b1c620f142738011002e57740b48ebd259e16549959311087a1cd49828ec712e649ec98183b3153e04ec05c95ce8767023c0488e4b1c36024c7418ebf29ce065c23683b2abbb023c0488e4b1c360f1427384e3115e02e40e992a911be16d4aee55df811e024472580931d0638c41e283871d4a1a5c1ed816707f223a2aeec1971d7d576e09c8e5f020a05740c488deabb31cf431f52e9a5d224aaaebc187032e3f5c54f81e1016e04eaaeac4e71f75573e1e28099003e573c32d80810451574e14e9390aba323ec47a86b911d623f4474844d0771573e10d95cd895a021a4b4d5cd0b0e16244b455cd91de161447e479f917e008a249c3cd0f3e124a807d00f012d56460579590ab971d740d185b8ab9349bc93e808aab2f565c2d355c78fba21b2ae2c0a729620cb2ae1c03706ea097c11240ab806602ac93455c183d24922a7fc57529fd56fe39d86b2ab7b15bc27a85b8ab7315d4adc55bba44216da062c0c502020522adcc3e902ad56de0f4827aab6b4dac17d832aab67059c0c48471023256ca195d4b10655569e01e95a6ab670724ad8d433251156be059809aab5b02cc94255ab807a0b8493455a9807a026aad3c2e1013d48f60ba923c879f0f3c131525982ba49624a2c3c50705208e01b89448f6b07a419587b51045193e32780a4ab4b004c0ac55a380ae021aad0c3ef051921fe2998a288c9f1f6c43f864eab3f006c25584ccab3b00dca13559b8c061824353894910960e8c2bd92ca920f13cc48355998bae180aacbc86d0fba028aacac28d00420562ac9c189029556460199268ab1f50ac2e4874d032256363ec88690b51562e24a81e4ab131ee413d5469831251a40e65587819a066c0aa558582f640daac1c37b0449560616492aaaaff095c0f68224aafb0b8c3088de08be317c42f586b2aaf70f14078813aaaf30da443a80ef00724aa2abbc191217955d61f48290aae71cf432085950be217ac9465571859a4e82ab6c60b29c24b9c27553ef80a248c442693ef014955a6173927ea91b544c028948d10a5551626a9544aacb02d43a85545809614cc9ce84c0aa43058c0a454d780660b3c934543182ee025a83fc4d709653aae426923100a2544405185312a4137860f783e90525304627286290b2d130e02584c297cf11e42e881d0973707bc1464b9789ae12d2584c4db15c302bc2834a8b810a132c08486f6951302f4286481181a2146a397c6890a09179e366852e871f15bca5c41258ade225a090c125071e0482100c059286107fe10095650e5e1b3c39b86cd0d96)) (q (ReplayFast.packedGroup 6 0x24c8428cbd0f661eec42387e70246017c05f83db062a11ea06dc0db11c50ec685f837b1f49031691680c481b70ee404b87d1107e06fc1b684e9011e024c1ec86ef08de0d1c21b82e9043e036c88e9111085219e438a82fb0c7644e433e913b25a2203a06dc3b9037e025c1d883d90dde10dc23e834706da188406d91590e2a20f2377c3d90762025c3e887b9037e024c37782e305ba42fca4190ce8ddf23ac1ec83b101262a6c47086ef223a42fc16c911108e60c6c193913b11ca23e433e830c8ddf06fc04b83b107b211f43108eef21b60b648ac4679907e20a4274832d277610a2310c7d10f72520a23ec7d10f720244049902120260b64a41902a87b30ec41dc808f0126337c17882ef1536087c1a3833306960f62227c1b3259a4be20ddc947119e06ec48243c7878e235a1ecc315012e1f2491681bf001a024404988c711d6238447a88e511f20edc119844f04a2205c4098815110a211c31088fd265623a41b083d919c24084062839087b323f499588e906c21b3c47088f511ca113c00688c7076e0c5404b87c906da0f6441e8d0908fa1bbc3b694068c431e2c310913705fe19e266fc3b10772025c3e481bf011e024c1fe95ed086e10c447588fd19be0bb410a821f06ea0df44708f4b061a239418d93569e9723ac47e88f51e9623e4474844d0dfa19147ac831b035a235cae84f598fa21ee43e48091012609dc472902107be4c2c62b883511fe229c3a94f4b8c420c9c8bc4cdf89d20244271809305aa0ccc1a59013217e239447c8c5705fe1e2c87690f319ee43d21d8c3b9012e1f443dc880d0f9206fc1b684e90122023c271809303f2080c10385e5076257b4471843711d623f466f8f4b1eb20bb482a91f706660d2c62b866911f247b43c5875923f13d660df809305ba44d47ac917b061a573a7acc4e90cfe18ea7a5c0930c8a4fb489b82dd22220c3418d88e499bf023c049861f0c420bb41a588f887630ec44714427878e1b2495c43d98122414a1d8c09120a607e42748093011e0bc41dc80970fa220341b682070bca0ba41a5863b0d9e4ae41e383b10e2a0ccc1a382030f9220fc3dc81bf001a315c7a58ce119be447421383d90ddf48b446388e511f608cc35c86ef111203143dd4f4b83f21b3c95c83c70e2a06fc1b684e909c64d9441e91ab234a19a43ac897323593bbe1ed80972b121f420dfc0911e020034008801d037e05940b68eef12fa3d620dfc1bf1e4e00bc0498f3303d257ac1b680970fa21f3440682070bca3d2c77792b509de3d627a5c5e50fc60244780836d0022030c9bb80e2837f57ac0488f0109d206fc7a5837b1dde0594af684f11ebe17cc1718640abdb10f44714f63887a165a0dfd5ed01223c040498f3307b605ac0df932b11d106fe2f984e90c8206fc0068011002e08546bdc4dd011106feaf580931e66024478084e91af6009c0df8f3f2bda57bc38a8f631e9605ac1ed80970fa21ee4a7a8f610cfe18fc10f863a9ec70dd41be82e3276e3d8c37992e3a5c624aaaf7d5ed1af6009caf580931e660244780836d107a3d2c1bd82e31dde059447153b789d21a241d9483d82d60f6c04b8427107a1f3a0dfcd7b004e57ac0498f3301223c041dc800d06da4edc777837b1e9605ac1ed80970fa21f243dc883f245a108c05e8f1704f6002c0a381bb037e23629dbcd7b004e024478081650186025c3e687e301c614749db95ed89e23d7a9dbc011276d57ae0498f3301223c041dc800d052e0a9c14e82ab05463d2c79f8f5f1e4e0dec77781652bd635ec05e8f170232231aaf5c01f002209742f98228abcf1a1c2854e1b8436190254dc4e9011e024c1e1821505d20bc495c83450da61b3c31d48b7804e2a6c04b48af89e246a21dcc3b9115d211604889028773003404880110126007470d95e72bd64084827817f03063df481d93ff028a0ddc45688b3087a10dc21888c3077222e445b86f3076e113437e876d108a4662af5ce1b012605b489895df02d6468c1bd90eb0546003404895e9116610dc0f255e9abce40140b690a4abcf057c0bc904eabcb490c81d815f2131490e0b581772009386e96785291c350ee645c88c31166230435b84310772113445b4ec588564b4a70dd2cf0daa00340488977153e386c98892ed086e1254026829d1165386e04881e5153f2a7c0af81651f1d2a7e7be8171200925de04880931f4a0594810496992d225dc2c58964917f1a2c1d9c7330c7d051615182a720260dec81d406580fa12d2006c3b301e20f14048808f012622fc082800d1e02392c8108065035204f480292cf08d2413c0bc8ec511c90196048800d117e0ecc078801f0022005c00e92cf03a6386c032904e801b22fc1d980f1011e007c0088017003a2a7c921800d1cbe4b3c0e98ebd00cb22ec2c3879e801b490c54f88bf076603c408b84e3012605ac0b695e5025a4b3c0e98df31eb2468c8988507004e01241bd84d321d601940f482a30f7e22cc0068431028a22daaf2d2cf2149490e54f88bf076603c44778e1b2bce4b3c47e90a50b0a23ca70dc1d3115d2a7e45f8105076603c41e28091036606a409e846908da117c9678e1b02be239447592431d8a2a7c7ac5243812622bc05d807b22220c6c4704a9f917e024408281b303520ecc234846d01e24b3c70d815f11ca0f1409e8ec5153e25a44794ec585ee) (q (ReplayFast.packedGroup 6 0xd942748011003a42540ef85b90b6a164c36783c108724c44380850f27f253ec35943b7abae3f5a1a9d2d1036a031403f816b02ca061c00683b71f7e0d4c7ef43b780fe031496881b502da05ac0c3800d076e47a41a991a2876f0074008800d12f906d603f800d0122004400e8121953e25f4af440c5830e01fc0068091012640840628101153e57948028145036a06dc465843711a104061dc80bd02024b440489059012640840df902b053a0bdc09083b7077610f448f932708d6539a1ddc7710dea4bd44999315127d0ede048807f001a004400e903b02fa060c7be897d209d04860498091204206fc81582f7053a4b4482c807f09ce0f040de903b0946060c230845d209e036c48f92ef0b290406968809120b2024c810800d02420404815829d06a7077c0dec43708724b8a090c091195201fc1dc800d06ca13a4273801109c6007481d817d03063df482793ff01ea148c84a81df0b720f04230870127f2128c3a0834706a617c431e40c581260244810818700fe06fc00684e709c60314090902b05ee06f4828889503be16e41868ec5092e1e6c498903b082225020dec09301224084090902b053a01fc0628187001a139c04781bd2076060c82781df0b2a1cc43cd82ef125e168449341bd801a547a090c07f018a040605e83b8818b0244af2847b2bd101fe006809100fe231c0629005020206f447941018122031403f800d118e048482c900511be240c27388f30b2a071c23f88ea818b024c1db80c5020203fc47484ef23460f6c8984101801a231c06283d911c62a6c47083bb024201fc0df80910126237caee8d05020232ec65e909907b623a4762924111d6118c60688e487b3031403f81bf07b2577468282a721310f6614b812109d2024c07f88e907b217ec47e8373223a0f74155863f235117ee09080ff11d20f6403f847f11d610048d3447f812206ac27384e3266a1e6c2d943d987b246b2062c3b702420314214447da55244c2214c4f109de47949db91e8818b0edc00688c7052e10dc47580c5005a10a42778fd488530a5c00688c7086e23ac062802f076e0dec27790ea876f10a4471812109ce024c23e83b70b2911f647184e9012611ec89d82a3055643d48fc873d261111ee27384518e6a1652226c011003a25f2214c4e7085210f42ca44299536004400b800d1af60a5c00688c700fe0ee40478011003a02fc1a388eb018a009c016897d1b150f7688e814d05561a2c8d443d98122024c89d83db20b10ede1db82a7057e44ec3989136876f46b488e8731055646a21c8c3a906250c6637f86d884e70644828425389e247e2090c3b900fe04843b692d125e104863b692d10782048421c880e82431db425384a506a6094a06dc97f130501fe1dc80db024209cc4708215068623b403f826684e704840068391063209cc008801d11da12b407a439181b6238218cc23704e713c409083b909d2024c47688e30632140c31e8272863304841dc84e911da140c31e80bd22f1048e2778df282430c6409080db0772238405e812286fb0ee42748093029a0aac15182a706a246a499290da86c719fc28243198632036c1dc836311c10c6605c83b884e70a74981423787861b4c10d8388829b053414e82a722b1053688882b32239048e00684e90126077c4718ec50f8223a4472827122220acc15b82af223a44dc85f84391c35048626980db03660ee40a688e111e608dc139805f016e04844718319053a048a090c00d118e0edc14b8a9b07fa57b421888fd11d21bf43c6847f108e210c3f493390242466401680c484e7036c1dc88e104e60d8e10a834304cd09ce1dc80db11c205344718273017a0c66049911106324bdc472427391c60ee414e827306a245da139c4d309c6141211bc44d08a223fc98388e883d717cc31e40db877202f406d917682470aac151917927b6433a06dc1bf01260c5406d88f903d6048c14e82b711ca1be489b41eb85ee44d2091c3b901b607ac47c80b9062a06fc0498123269a023c04982370cfe238c21b82ee846f1a0c96888e5002e138c32e865924f613348e341eb8772036c28188f8832b1bfc2d086d881b70ee419380db029b075c4754123a72248e46df87d5004e549206dc091077206fc191831d0172053418a8093064e2394186864501b6048c829414d9e9222dc6cc412391ca06fc7a4831506da023c04983fd0246248c17482ef043e19e43e887db201d048e1fe8093061a139c1e08ec508ba23a425183db112a44ca06dd1eb09ce024c06d8895061a46ac24b893281b74b448d391f52bda203a062c1bf012e1f2491880db0012031411b80a4818b06fc06d80970f9248c49168009001605241db80c50312061c62b8363085206fc06d80970f9248b4005814911c605341eb846f0312024c3b6812319c207a41ed8cd11a12087c1ba837d2bda1bccae841238772036c1b181bf012e1f24918922d001605240c480c5032a05341ec83b718ae024c3d987bb072222a441b88470fce21e4091847d03d60f6c13983dd275211ec91c8753062a17ec47f88f711ca11ac123830a8c4325cc240c6c9078d11f623e8093223a0f7caf686fd11f911f61dc809308e602f4888414d812e1f24916800b029910a605284e7012610a42408ce11a4634c417f88951a5d10a6273809324a2503c89c9133112a44ea1ecc3b7011e) (ReplayFast.packedGroup 6 0x54c2ab8c2a5270153de14d94f6aabf0084112539185924e42a98c161206d3d8e0a783d7129d238608c870d0fea1fc4406879d11c124064b1857529923d8c48040e38016038aa96c105019a49caa92c4790b920732a8fc17303a11fb608c870d02ba030c3f655038316169aa7dc2cf07d254b4ad2809ea9ef11c41ed832d018a2082a77c0c92a6d535e2ba8156a6c715ec9b154c3a8fa13aaa57c45f0941524e0bb81cca89f15d4a2d50078b9e3dde23a81cc90fb21f47bb817102fe401a7bbc87d1eee3dfaa22c223289d4f7600993dca007096c1bc82269ef705dc0b88f7a9c7f025471f90029f230dec224c495089130463218c110c813e2e7c8818302fe3e2a7c8d09b02fa3e42a21d44321c20a9c864544385720a8c892543b85ba1cf432154378c220b1c31e5431a15e05fc7ca44d18dc21342a16c2dd2bb1507e31d84e50b214dce12d9372a813062c0a5540786d60d9c0ac540183de4e7a9ddc0c900820dec07d53b78afe4f429cfc293273e0a3a952c22d254a19029c8c04106f6557a9c6c4e50c814dce1ba8226a6c703240ad535789c219029a6c6d325714cfe3718111075d09a61ac835b079209a299ac73d21294cbe0828138a6570dec113412b816e04aa993c6a1295d4c960b19442a62b0104a00471f82c6511220cd3130e3d01fe17f807e88071064201530ba6e6559a984c05126dd48ee14e923a922b1b8c48a530382c6564a1a9d26b06a54bde0139430a5eb00a4a814caf87fa32ba603c2b7180d0c2615b83088db7045c36d4131806a04c2604c2bf18114bc61cf95308ddb1aec3764e1788d253da2f0c29f1c2d0a2e2f0828a99770b4465d4837817620da407c45f101d4ba601b957e8633115418c4b0989e62c22971c4f50e5d37861648de0a57f02bca6b52a588664a92954c6112ae148fe30c941e81330f1404c51c78212340a1f9c6e307e546b6270863ea35312541af51a580ae136c54d518f89e63d628acc105035d426605e925ea01f13d492f4fd789e6136c2844f798aea16527acc0bb13053d2e23c832c9ddf11741884ec58e7a33426bdc0b91af50a2e387828b0c392a6e01b8a9a9c3702e44bd4d8ba57e198a1ddc037077535ee27984db0a0d34c604994929a5f175c90d4d238082560a684c6890c7d341626c865a99c3137432d4cdf8ae651ba668c5750b2d04ae66880850256021a668c05500a648bc12c808a997b0b0c1f28303051932ee30883e5052130361739268902b20540e58a9f800e1ff403580de953702ec91f4a8b8b8e14cc2d349838d1a14224bdc03512f525fe08d81ca92fb13cc2654977815e00cc02b84f309b62a2a4a3c0af267d2506169809e9267202440e493181ce008a497c0492855241642586b29203532401d80c90aea4af44b1815901ea165c367846510d60f1416592b88e1b057438648ff8c2e0a4247bc15d285923d627984d70a1123a69f787bc91c3018c004820491bf1a1c91a48d18bca12ca467c57b298522de05a93bc915f184414748a98072136425a489d89ae14120a8c1512719225612780490056221643c8066910706442e1959690f31ef4918940e908f13d42854845827e4e6a421c17128cd20f6287853a906f1a1c26e9234902f0abc04b4815832250da409c4f50a0d203e0ea95588cd710d4140846310d5199633584e10cc91fa606481528fcf016c9b147c18166142a3d9c17f02fa37723a9c10902711c7e3b483bf08c2111237cc30529dd1bd637e871e8ddf024404786eb9c7e4cba33cc6d501e2518232ec4e709c61b9c0ea85b88c431ae42fdc3bd0dd5065622a8194838713a4271809303860c3223fc4f122a911f67bc816d1c5511ee231830a88531b3c95c43dd8f460f3498243d9a31e041409e43c7820a06a21ddc25d04510ee636186f0876f11ac3b443b18df61b621bec4630cd10d4e00f801125a249f411541bf89e247da0dec4dd27b505162f9822c824313bc8f3410189da3af2062c81904f101fea1d9364801b023c760801d00fe00440068091024201fc2738145018a165439a8731012222bc0b580db89e24152062c14500fe00341b2801f0022024c00e810102ca05ac1da80c5052e036c07a8523037a4474685837d05460aac86d91a904521c9c2f841bd8e7a0dec0da83b1057a44da0dac2a3055643c206dc9771f7e0aac39e8fda818b01fc080816b018a13c40de40c58d9e01fc080816b25a2051406283b90e7a06d48d6862101b60f040eb84612572240416c84a2837b4b448d4835323f106d639e8637235a240449581d7113a249a080d2d1028a03140df83b909ce02440499021020241640eb85950c4249ec337846d0e021d9427890552baa1a0481d902b029a11cc17b95c4828b01fc1dc8091012606d496881bd20420404827905903ae05fc0c188831efa40ec21e814525d106f60da92d100fe024c0b5816d2bbe468c8f4837b08fa06f44418353887a4ba20dac07f001a004400e876d108a05ac0b695df23464ffc24b84f10852479421e8689078e1ec2062c07f037e00340c380c502d605b40cb81b506a60edca8f91a2876f139c27181df0b2a125c3cd895523490d4e0da807f018a05b40b58187077200340498353223a576c8989095087a0eea1a9c1b5037e03140cb807f02da05ac0b28187077200340498353052e0edc1dd94092bbd0eee27184e70b7a))))) (q (q (q (ReplayFast.packedGroup 6 0x5e471b43df8dfe0f7ab6dc5f3008a08a2b6cc04903124c9400188a4ac0b173cb0256d78a2e043406956d586d20d9c160828cada748a49c04885849e2212b68c39f072609acb6556c18af60d9c1b596c0ad9f1d942dc488580922212b66c73d0b315b2e1b48365007a0b941124cdb85fe336ab64ccfd053a339ab63c60b29c15b0e1cf839d07260e84b174145873e0e4c0a296c305b209aab62c31306a95b0e1b483650be608aab60c19f02b501860048060ac671844b194ced99da0be417d8c7cad7f01dc0388022a96352c41944ced991e0bdc67656bd8092503ab5dc04505c60512b5cc2d12a170da41b3950aad6b0b2c5005571a45255c250ac297282128061cf839d06d20d9c14682930c2e0c424ffc6112d69102e1b3836513fe28042058a14ad6f52c495956b586d20d9c1698292ad6714a49cb56b1811e00fc43a544d86ce0daca264cc185ae3302b57c1e9040f00c4103567ba8da4bd4269968cac770da41b3963aa94f00e425a5407873a0e841b3836b02a6529ca0354df8c16537a0a2c36906ca0512660c25d2cf5327e0bf816519825a9464f537586d20dac9ba56ad86d20dac01a9374964f2c9c2058b0cad5704f407956a985ce027ab53c0c326495a962ba9406ad4703d41e280faad431fec0e5569f81920fb40ac569d822214f2b4dc5dd0c095a661619594ad2f04dc52556958e7a1d9c29492b527aa5a4e26f8596ad23134c3b3568f851613aa3dbc1e90f6d5a3628e950ca8130f14a0455b78d1656da66fc57119bd56de398864290a3062c86545a58a66554c3a6885110d216923dbc0c307b61edc40e95b6ad170b6ca724251877a0942b44c5d90c3956562ba9594ad0f1b3c1c5568585523a8ab41c7ef24b1540e9fe964c8fef1fdc386486d8bb2187434b85f68fef540c3fb886ca7e313849f8568189e239dab3fc6a90e8159f6018817306e20372b2fc1090a81081e1b8820690cb171c4324867854a52da432c5330316540c0b0886510ce1fbc418965f0291051e15481469893312c62483aeacf700dcb2156799d520584731567782ca40f2b28c1792ca159d608293f8ace70a9c85f56638c6213aa96dd663218a0a9c86e4f7fa5b605ac0c18f7eace3057c0b88f84acdf05c40bc81771f8159b69618440acd71cf47bc56698e6a3de2adfc72b2b7d4b26161828e98131a7c964484998122122316c62d0b21599e1e58138a3630dec21f509f8a46032c07a5041a08205ac0c1905ea08341040b691b0a017427c8208177201555be0249414a1bf529c0ac48499092448c15190de9f8b55bc7cb81771f89568612d8255075d548618195a084c306241309520accb588c833566385460ae4890518f89b6463a4bec05709b625f2b30c3a9072e04e2b2fc00727d136be1208245075d0186101800700c203726d6cdaf054e0ae46d65425872e5092acac3e92b29597602b84db1c35536ea6d939eacb70624aeb56598ac2156c5e1562389ea588aa12c39506255076a1285970e4e5072b2bc2dd0c861ce49fd565587ae4d8a60ac5330b8a1d3460a565383e60a52a1bc68d286d59460af905e9b7703240794daf9b5e0a8c6dd500f817a403a858d0b102da402aa59c1f5020a52ca8d4c0bd2351593e21980fa99770c0c65d564d8e7a1902b25c2f5049a0d5a608c73d18215926230866884f348a413c564782b2055423281aeac8b11940aa564386ca0da41125641830e498a242c303090a0d52ad1c4db2b45206e30b881aac7f1a3c285563da4721924a8e427b858609ea982d3050de61b1c2cb54d192a2513ca688cd0abf30d94afc563b860a253ab1cc7c7282d58de08f88a4a5370c1494d427baa021394aba414787b609ec0058146ac6b1d2c50b877b0f0228caa82c84d2a0958ce1b38369052958c69d994f124da1a5c3b5435b893e1a3c1ad537385aa4dcaab1c3bd2ac5237624a88dc92e311144b8843ea8c31b4ca3044cf80ae133aacec25d2b3958be61e8c3b075d58b612a830106a958a605e9628914b0124452562b8dbe1992b14c4f72bcd589e010801501f558961b28367087d588e2b78eaaac434d1c285435f892a0d7ab0fc4c51539587636e86df0f5d586e93190e4ac33079408281e0ac2f1a3c54456158d8e2e1a7c8c2d51f21584e096808aac234edc0ad560f8fae20c4a89560d830e07821afc2d506bd4d660cd9358ac17091412054ef86f653ba3aec75d0f5d57ceaf9853cab13171cac4560987ae513a062c3db0189581e1f4944ea13f05ac0af909eac0b11e40e8560383e2008ab00c5c908f2073a7a5c6771e9557fe1238608a89b15d40ad486f82be513236cc6d910de174aafecff302ca41aaafdc61b051d57e61e083aea1770af485d50c7855e0a7486355f78ade223aafac3db29e957ce28780f486f30de407b55f18dc61b7c2db55ef83de0a52abfc79b061d502633c83870d9e166288ac16128124454abf511b8316446c386551f8236547a413c96b104d57b62308768abd71c3c1fc55e9a47e1acaaf2c16128130f6ca0455df80765776167809ea4ef0fcc07d80f5078a49daaedc1f10bc5575e1ed814aaba311c4ae854f785f253daae8c2f905360cb27b1c02101823d8aae7c0cd004556961b283690455565e01a8129018e03d2ac9c25f04ae0eba13ec3d704f956262999502a5670ad4959558383de0b24691557f8316) (ReplayFast.packedGroup 6 0x1f8640a907d0f8e39dc05490ff116640540c587e121f24a143b380af21de135c6da85c72a8a43923f0d6f50fc21f6405490ff102a41f42e188b3202a062c3e38e77116e43547959697251243746da80af2ad11f8640a907d116640540b180a921fe170c0c587c71cee25ac43481cb022e43bc3f08a8b1b6a4394057939291671f1c73b881520fa02a487f9285128e504405a8db51e5643540c892890fb225ac9b890f90b86561427688b2a6e314a44805105832222924d3c4d50096554c9cc9340916743741739104902b1f1c48d8e768f8f5b9cb7c88150f8e02a487f89a71b6a02e46bd8ce10072141c87290ef096a13dc29988b30a42149cacc853b145e158c2b28a2b170e26524d3c7c70ece3e7c79580a921fe335c66a8049134e028ca558187202a49cca6b80910aea004c00c80d10b2a164c25b90ef0d9a1c1c08e86b3264e439429984d526e1269e79580490f8e1d9c7cf8815015243fc66b8cd50faa1f5c3f7879d27e6405404885750b2a561c2c990ef0d9a14849a0853d09aa439427984cb29121324275805b2d3520563e38f2b20fa1d9c7cf8171102a269c6da48158ece3e7c05490ff032200e487784b50b8e046c28e8814934f05c405490ff1e56519c87747c79e5602a487f84d30f8e41f44d38db509b64394a4690ee934f02a487f8f2b20fa064494487d70f3a5baa3e3c9a709a63cac05490ff017236d402484d721ca43bc9f488530f8e1f749a080a329563e7c0c389512029269e26988b309ae4392459d0ef1e5602a487f95130a665234429907d0fba498c0c38197202a254493994d70aea07847cf83f30b2a10bc45989a6a4b7197c123969aa21315fcb4f4ca199423342883c7310b294316ab394110c72165a226c0390cb612d436882618bb217da054c0a921aa0984882844d016a5a02054c261220a113492d8e77011e13b487c84f5015e02cc2b7803f09d636d4795907d0092502c05287db0fae20a43ce95d521ba0ad49598f4b0cde19cc8848505220e2104b758617030e001405490c4abab027c2ca82970e6a3d2c884540b85f60bdc88386172189496eaea8261889a496c3e49231109a13d4130907d0172403c7958db521aa49549b582f5220e182c33f86670a0a17e426984d72a3a4392130d40b202a598c87c925b0f9248b491882611e555bae26b90e5045e43bab31c4f52816405492d87c9246211342b78897218a3cacb31907d28d606246da80a701760bdc86a56639e5615bc27a8897218a496c3e492312cc61132a05d40b0c2215ec048964f89ea13aaa05d40b2c9e43e2b31c0b9201e36d4b5e90d4a81713d4862940b0af6024466b8cd52cd62554a23815b01a213ac9fe87370a4e5152b27d64f2cc65bdaa05c57b0122496c3e49231030e502c795564f8af6024492d87c92462593c8628f2b2816061c95e540b814e498c17f90e52816441ab27cf2b0c22508487280512c9d50862bd9420ac9f496c3e492310146061ca63525bae1243e4b7b925b2dd6593a92dd70921f2593c0008005052e13bc73b82d305be431486a925b1e555c26b27970b2e120a5c0008005011e0b4c16f96c7218a435488392490f721f6c9288f2aae17593cb7597099cee5be6013802d1b6a25bc7cf56eb804a027ab4bc1892a621ff43fd87ef24620982b27d6f91cee598c01d809f089a02cc83e964f21f25a5c0578db51e56012405a90d505a60b9c86290dd281e11c4b75569782f65c2417390dcacc7593c87c844d016641f47cf81752e15593e50a844d015e36d4059907d1e56023c27a856f2c9e3e7c08c967b202a59ac86e859502e6598cb4b564f811e593ca6456eb8fb225acb75570b889a02bc6da8f2b009202cc83e84f51f3e5c2c26984d728da505487290152e1b1ef42bd8eaaae17023c2268f2b016641f40578db51f3e046402480b521aa13d466b8cd525024b8ca48910909d6581430587fb220e48c4928570982ea027c01d8f9eadf35be427a84ef21f2049486292db053a1cf486a94550d1a50ec2568504adf3025c27790f90ade164c2ca85290e7a3e7c459c17d21b911364599107011a39dcb7c90c52e125c0c6da802721de3cac17f88a309e2045c08e84ef220a3e7c87c844d09ea023473b8cd719aa13bc87c856f0b2652fc275570989a6204a28dc6b30a4a146ab83c52925fd5c16007805b275a12dab80c6350a115be6b7c970121f15c0e26e8812ae03023473b84f5024a5752b7fc6110c3217dab7ec67325655bee0cf9272916722cc86a95e789fa579a459c8b321f25be604696f6aa8715dc2bc84e509fa1d6433e95430c7a198c3969494adef13bc73b48b3811a22cc73b96c72bab13c488248b3862a024c04790c51cee0a7445982ed2baa0ba2b7ac4ed22095bce2e889f6a4e349c4a704c0d85ce1cccaa1403380663032b78cd0526f622a2b77c67f0a155bb6a4884eaadd74c5c87756e9894e2772b73c4ef21f1593eb318594a73b009c04b4ee78486177c3034ca18192593ca274c058a664e74a8844158f4e1bca203c16d1941100e0b5817d1dcd100620a8403080e2c142008b06880f104c2038b0c8eff5b9c6028bfb0efe308a602c77d0f2a3012b73c7910f1e1ddc5ff56e580820dec11656e39d4e38b40b48e46adc358d451b56df8c1a178ab6ec3a9072e04eaa18d6dd2862398ab6ed6dd1d9605c47f156dd82ea)) (q (ReplayFast.packedGroup 6 0x1c4495e9241059a13c482047a188b653b41fa92bd247e4f42144c45b25a61b7c1df9221288e1e84bad95f905020a24bb2893095935d8c0ea845b0dc65d7cafc4915922a2b2459a85a316852b262d0859f1671245655e8abb0b3a2b2243fc67903aa5d8cbb8812d01ce03b40ec845b25a65dd48da8915185e37746ed95f90b7e1f9cbaf887f1bb124560ea97632eea46d433c977101da045c0138b97122a468c8ce84d500964cf4aa9491583aa5d8cbba91b5122a16fcbb9577589ea233ca7692210e2216e2bb9c9150cf20754bb19771070207641e2845b0e924b4c68595f91262091468397670b0a16244d249158cf20754bb19771070207641e2845b0e924b4c48a8d0b2bf25dd44984915878a19e40ec81d52ec603b4bb88b970702116c3a489152ee65dd612289a91442162cbb38d0790d61c1c9568746922b07540ec845b2bf2245468395f110fe46d2bb9c0e701da1e7abb8c9510b325dbe38394ecaedb5d9c4d4976b8b0a2692bb4c71b2ecf26bc512858714695d9600c824902aa137c2bd8667275d1316262853eaec70f141c386970d2a1a6c33c836517295d865758af30b0a2ba2bafd2d301da039c3f385430d52145495e94ecaebb0f141c381350da60eea3a4c1ed03de1d22badc45b07820d9436f9447275e57e40f983070c2e0a3aa22d445269909661e28365075e0964b6e823d047224c60768930ae8b08f4ba244578dfe4ce48b883df05f2115abacc03d2b5d5d5e75587bcad43062462b96a0aeab1854275534b8992132c2eb82490d664eb42bf8615269518b6a5f862d2acd2a7e0c89439153e1f1aba9c04911055d46a8891610a6213949c7574fac461ef2ba6c4f1236d5d2e26a948cae9315d43a740fd80a203f2ba3c6f124d61b0c31d4e6b8322521a47fc30511fd085610a8e6aae8b08e401157438bb6008a0e8c1d10ffa216c2c650a78e121d8a802c23b0621186602281ef26b60b04afd861926be2e5435986d5045909ce853900504e63c02ba0c3cd26095cfe3088290ae7b00ac031573b8e224e7ab9cc0a92302093c700573780765cd605a809a9e0f419c0c88f06a53f1a5c94f41f78bb607da455c6ad0d4e1602440c191031241923a7c4f309d5131e1f98023098e044c2a0467b8c961d3c33d888111555cce8dd906f07b645422efc2430bbe07dab98c68f232d5cbe92083f5019215fca2b572d87460e5413156d385ee503c14c96d2ae57065c85e549bae560272402c02b10095126a489448834f15ec95e945b034e569c65b949aae574f6c17285f32772140cb94c5250a5a4feaa66d49129995c9ea48862f09d518a631484eaae4b010c27a84dd19c212d436894910a4a5122b91c6690cc6091c30353d38a524ad42b784f527a65152862c529256a17bc2f4928d21895c86021946f096d5c7e26e9236ae3b009ca2c53f3a7e648aca55571b83221f1ab8cc4f50a0954fe061816701bd50063089400aa7b144c2888158a7630b9ca6452b7843a5c4238ec6fd0e3a39b6a9f91989cd70f0c2144609898a18241d48d0288d711ac9d8471389be13843894bbfa56e39aa5b2cb65177a2d8c2d18bc696cb2efc5b0859d16c92efe2cf85a1177d21268db88491cda0a9473f4e91872e0ea409e4aaba36e54f45558e90ae2f17a49f35715807e2502b89c4ed236d5c4601c84d900ae0222b77cddf1f83093c0544caf82f205c47e04309995e0c2240ac77b102905160228144ac5b13dcb7744858586121285dc2c12c590d6e05e835a8db70adc85d45498db61522b87c0b3108d570614c95c0a8f30f3420a4c9f819251e222ac171193d0f7e22a83dea8a715dca2955f7834657da70bc1051c2d5176086945ca8af0244a2b529dac3a4a72ab9c2e32ae551f6272947cae171c2427554b7920e17f4b784805a7562014a5b555389aa554ab84c6cb28a95be608c9104adef1b4429756f58aea4a4a8b0c0510eb213f407ec6690cc60bd42fc80fca24702e4b8143098612448c14e9160add7062455e56e78056093c03354b7910a093c14c84d3293252dab4fc0cb26bd5a5e35685f6ad1b0b9431e56838a1a18d494056818cc6362c973566388f246eab0dc4e10c75575635686990a5d51d6935909726c1502e27993e989ae141a9d0c5292727010c5cb5383804e58da9a8d6830fa92b8626e8ae0a5774aec3ec50ff89ae4f6a87cc63328c543be02c80cd0996044493950e589ee257286ec1dd03c20f2c09d50c780264e0a83ec2b7218d405616493a09f3f4d44a884f2b8b7e39de0cb8c04980f004c00c80869557301c5554db588d206c266bc01b002a021a66ac2af056e43ea4bfc45d08d2078a4b8c30d08c60a4a459c6ad1cf920563b7877917f91fce1d086b10a791fb61ca848708c625c2195c32b01491f8617b94b1281d1f1e2e3897e81531f1c73b80a9123641f2054c7e11e5613cc8728051015243fc0c8942b0fb221a454590ee8fc31f1c73b808f015243fc66b8cd5102a41f401f87e11f3e1fb480a87f31b6a046445990e5172e135c9408f2b0092435487c85750a4213ac2ec947ca1ab05d4a3a48b38fc23e7c3f98db50052205483e80a921fe516487747f38f8e251c73b47ed8fc23e7c40a907d0f8e39dc05490ff0e1a062c3f987d90fda36d44bb961b1e551fb605490ff0fc23e7c40a907d0e1a1fc43ce87c71cee00a43f696eb2d19) (q (ReplayFast.packedGroup 6 0x126a372c09303de24c212ccb1b1c3223f2128d00b0dca07e468380e701da0cec32983150cf20f14006887f0426522c10d802300e604f4923921f0916094400680e701da0cf4122825916361b8caf889151a49402e240833b1a6b194c69a8f7f83b226b269ac3c5027a01f44d64d078cf20f141b28945070e1a5434d86971729330e98c9565068e2514076809e901f512c0ab433b82a20f141b28f7f0676330c6838945070e203ca0494310d2a1b4c24595a125a5341e683833a9a2751149b04cc386763dfc3298151078a402c0ec807d026a039c61787e886773dfc32983c50676402c0ec807d198604d219dcf7f2556313424581d926ce03b4073833b04b2344c658816b18d909661e295f904b2582c1ac433b989a127c0ec8f7f02a219e41e2833d06764d344968b9b0d1a34d499e433b86764d9a69ad0411c8e34d29b3d40911214b4e3f4815327ba2512805c75124d203b44a24c4983da08a2203cc4918ca101c6874c65830605ac6554c4987560e9c6328c4902de31724b6d00b12d94ac603e921e9eff0f141a3948b26323dfc95a94089eff054495881d525a63dfc99ecea91ca205bc7654f7f89de4ac40a881d525a6391c8d7489191224cf47bf817f2ced4cf644896e2a5a719e43f48945043e1072958c34725a64c6495886eaa6331d449428944a5634ac433c8598a5a70f1409c8d0782a2039c68352b182a20f14367842926220b6407392b1289e05642bf8746a5630d1c1e284290ea23132955c67909c64ac41a492ab0a154ac627381510cf24ac42cb837312d246ba958c3c50cf2139c048808f0852164c375849f27721d12955c4e703b2164c377513b8466558a128c99b134a267c4d6823304a20ef435d9560a1bf1e9c9684e4782d6060c82e4e19963657e437195f119d2351c63682a716c934d675491af207e52d40b6899c9a0f1fa45a3c1d5185d194e33c8b470da6194c4a280ed097133e65748b11081e2cca661d285068e5322329cb470da619e432945a3946e28a42d189c099730b045cd4c77899e132c27d84aa989b3134b3c8e50989b313481f8177201131360b5815f21390a06626840f162e2bdc1408ace989b2b2c56f8af1050308cc1404b47878a2d1c1c34b0f961e427481f8163235d2c3e587900902de42ba595c4ef1ca12c3e0bd816120b92b9e5958b0f081e2b9a5a3c0ed168d30be22f8ac8929b47a489d8ec7054e5d82496c59925d615cc2c948fd8b6e24548da437386e624b44a6840d11f92d1e33c84b4967303b425d4b1b8dbe1184afc480f878a0e1c34a8365101e075424d81ed2eb92b263a481a892db394c0b08e64912322444b68e2502de38ca4b6c167263122460be8f7e90ff19e420e483b8ede46ea3d0cb13162e1de458d4749a1be054a210cb47162a103c5764151878a05441c0c945269a0cee33c936082a3116c1e28365067605441fa869f07021082211c58b0b122882140c2510d6e0a02210d2d3078a116c0a883f50d2e0e1c3a48930850322443744151878a116c14084a10e920b040a88c09060257ea0a8c151078a116c14084a10e920b04bae833b25a60d944988381a522491a0a8c679277219e422d8281078a128419d815108421b7c36e874905825d741c095590e8e1ea419e935b035e13844a54421a68e252c0d7433b86760f1422d874925a610841fa92410d2e1e841c3442186760f1422d828109421d2496982c106025d74afd87a129d90cee1e2845b05021284afc8c090d2a53b41fa8387257a0b0426f84e525560cec19e850a85130a246268c6502f63172144c2891a1e05dc661428982f2060c65c4281878a116c3a481d903aa5d8c07680e70846108456482890502245441d95f9181231a44b683f4907746d433c81d52ee2076422d92d30f4253b4920870712da3b2441d976b2ecd20ee5a089310e3609149568ed48843116c96995f110761f9cafc4281884619e40ea97632ee20e0407681d9078a116c3a48ac9051221fcafc8c0929da0fd495e809b09be13946328c6918ba318c2df82811a0e4ab4bb48c708503317422d83f505022d942108b392562316418882b52a7219f46384b39893e0c1463b874318ea1d34612487f9592108c33c81d52ec65dc409680e701da07641e2845b0e924b4c3f387a129da49043838d3512da0b3443f8e1d1d7a3ac47648e4d032e14cc4df487f967205bc43f91b49673394cbb48e4690ff05bc7528e191ac23a8c26a8f2a8f430eac1c08365257a137c388857d19f224c4b9786b3043e092491f44238cf20754bb1977101ce03b40ec83c508b61d24969809510fe2ce461787e71076108c97992bd19f21e84498483b919e56ec9b394ec88474b4cbb180ed01ce19e40ec81d5025a5dc443f8b39185e1f9c1eb846f022e0db499e84ef084647246ff91e1107613540258027279956ee46795baa67b0f1433c81d903aa5d8cbb8887f167230bc22d874925a60a5c67c92bd29da490469ad5fb048a24c267cc4df09ca24c4b978245255530be22d95f90dc61b74af88d351a4a060caa64b3990fe19e40ea97632ee207641e2845b0e92166c5648289122a060c0b58b392bf2302465583f5257a137c6178b65059a13c469e4c2f83060acc15f8cf9213234f259cc9150702116c9698931048a341c3d08b65084228d44e385a114891e861c08365043e0eac22d82490f42) (ReplayFast.packedGroup 6 0x85456c40718cf2054458d825908be101c1e28071291612041058b15157e2d245968b451676168456e840e84171204203825908be2c6c0a886790762082c3d082810ee6094459f43b18d721b045984319934230bc18bc9a5135a08ce20789b0841701c4105823285032d4c1408b3284672c4433c8599080e09641e2813903b2123c661823285032b1c5a0840f169d08ce40f8ec6841719e41e28a2c8327166cb2f8914831b1bf41b086d704660ef42fd8889267245c43dd83b129d606340c9900105f20f8a038c80f1622101c12c845f00362c6c10781510502082c038867919f21b04581859909360c5c2c28e97205a0c645588af515c616841ed840f22262bc45cd84268633188c15391832e7e444a18bcb1916a62b1c579840f04e22d3c2138b9b222d01c60a8801b080e2c441078b1b0502082c581867919f201c415a829b05660c5c2cc849b0632161456d89af00f64a3a207c5590ef225b218ccecd2e7e3a12038c2810cf205442038b11041e2c6c00d820b19f21b0412c845f08962ac4038831915d62bcc57a876f0b42156435e420b8cf2457c105840f15e62ba457a8ae315be2bc437e876f08ae22649128aea881f457c207915f236e2aac5cd8b36881f5cfc2074373862e266a105d15f0bca0f143648427173601c459b91b7082a190a038c427078a1b241c388e315be0dcc565820b126201c41354373863a2bbc4ce87a703b2129a140cb11080e006c58d820f02a20a048af83730d92109c5cd8421043651e42078adf15960c745774421962a2bf4576827122410dce8af8679078a0dcc57e8aed062e26ac56a807b04d50dce9a6821b17360dcc207cea9053a44821b9caf315d22bd45718adf15e22b2c35f876f08ae22242fd42819622101c12c801b1636054433c83c5084233e49a68b9b0502123c2cc849b25a20c642ac8b1307022532140c3c5269a1b4c1c3821b0426120410784a703f219e40a8840719f20dcc12c845f0896006c58d83c515ba0a0409e8931063201cc2ae8ae686332c5c5a7840f15e10a063b68b0306320a045a78adb1a262bca140c76d05022b3c5588af50b422baa567c40f062e2b3a581caf71606103c56f43198d7a0c6457b840f16052b7635d86bf169d0c6635e8319162e103c5a743198dd2344c4448acf15ba45c418c46bd95e62bd457883b10d7a1ba2689c3172275341e1de86ec99cb2d445808b4b15b20c7433d4cc3934a4b44aa54cb18ab226b2589c58523d21dce3c2877316a12b1e5a08ac70b422d4a24dcb1309362d02638d1b71d3a0a6c7454c5da32213b48c04c2f935226642d089b092db1ba435e8318901f054412c845f02ae054c3f4867901a215fc1d38365172a2512203c25908be006c58d820f02a219e41e28407094e203c3f48b110dd61664a6593470e6210a43d295ef0cd20bbc4b68c2f18ba31c40b0816b1cb131c672181771ffd31761548c71196231747228177200132c672a8177201931c6154816102d6396c62e8e66985f457c59b8c2f18ba410c850815f1d59317633982f9172130be73f901d02be420a59bc2b7053e39fa4b6c96d236d2c4633c83c52ace522ca084a4583e21aca516d48b26c1203e20383c50271101e12c845f074e054433c836503b2101c4a2880f28122514ad488908847108cbb348fd9de205f47a6487fa2be3ecc0be8e96907705ac74b45a3a2be060c0b78e44880f054458d8259074e117c0ec848f080e4b4409687e90cf221fc32e85b71076168c47e8a2725b21aa438184f90a7d289e5058a252ece29040a18559209d23f62c488fd0822280c504855913931e148f448fd8b1246ec81e87850286282241dd2d1140a28cc51b88fd0b7215e496c8a35082220ea47ec0e70cf20f1427c805d1a2521fe3f4887f250a1c1243fc59d1cfa1a6c354874310fe281451089c1146a050c2c58411207921fe2d185a1148628345228a27028610442ac903a8b4726f44e289c90ab2161c3bc91e88b3b168c2cf89c90b3a26fa382d2f32369101e33c84070b251b9675f816b20a1167e2cf85a11459101e1e286790b3210a41b287050ae22e5212cc01b1636083c0a88679078a1284afc81d903aa1a5495c838701da1fa412c81ef272a0a5443f94cb080d09661e2820f094257e434a838702a207543f486dd0dc607642518b1b0cf209643728d0b11fa4a142cc873118ba0bbc184828491fb04b494584068dcb1a541c38cb12be205ac3728b370dc64a142cc873118e2316417782b516c91b969428c6884b357c436e86e304b1006e10781510cf20f1422e84a12bf207640ea8695070e03b4372801b16220c2a12cc91511fa34946568ce507b6096259bd285080d2c4622e95f90d2a0e1c3f492b916364e5443f84070b32532ca6d948b256921feaf886dd0dc62454aa68d248dcb0f14107845d2bf21a541c392b90dca0c2a329c45d048a57e224dc40f15d50e063bc8b5286772cfc5a082518ede2d0a107c3c507020cec10792d10936094469a449b8ca64ac419d86791349094619d82510ca6156424d833b243e26a224dc07d135109665888b170ab22c4a107cd0704a221fc1e286790676194c24f813d00e61b940a880e7185e12346618365166e24c410781ed09361b8c12c4b3791de1564479487f8ca60f1424f813d00e6120433c833b06ca2cc447d8b3f126215140f68b370dc6)))) (q (q (ReplayFast.packedGroup 6 0x1adc3b7818c84331dbc54a40d38aea15c4069420fa0fa2efa03bc01b0872166403b957a841713c47694077803610e42cc8099086e00dc03b815184ae312203bc01b087210ac1b28b1b00ee07640ea8487245e125ca6b8135abe2054203bc01b087201dc2cc404d99c2013203bc3c501e204e2026c04d1636006c21c8437271a10ac09a81d903aa121c24b815700ee57e40a8c6dd0dc616746568d4d041e082a09ac3c5026a03c459c404d803610dc1e2804d092a05441bd81ed077604d20a8c3c50036013424a815101da04e2100c201032b4b540ca8b2a809b0e8c00d8439086e190c1e2804d03b21a24254419582c605b4731404d809a006c21c84370c8610ac1fe83c521be065410c8c110462039c1bd8b470c3e08ccb9c899b13ae27444ea89d3139a26cc35d878508a6050c38e4231982255a49c6813503aa125c0ab823120ba08ce211976c8463082c1078215134a26a44d7858524110866abd8195809a006c21b8195013207b401b8228842b08540b681691c79085676881651fd1083e1078215028626a43c289ae842b282c3c28a04841f27043c289c6841726b45048143138908064cd89ab03fa26720cac01b087210dc32183c521be065459c8138832b30441d193570c86075424b86410a0e13a4272860f09b6120c2dc82152cbe065421191fc832b55348f541858b9616fc76c4151813212ea03bd357271a16e2026c3c5009a01dc076813a809b0f14026809901e2095c09d404d809a020425c404d803610e421b8643069e4ee4133401b841e0f1400d83a3094207640268151046e251410c86790975054633c8239047a03b4073848100460034038c79f1182156445d404d878a083c00d83a3094207540ec84a302a219e41b28071009a1b3c21493110f3607b407680e70fd206148af82010416085402d8194841740bc0b592851d3108068af87e9250a4bfc2d1883b04a106161d184a103aa1fa40f684a30f4a1e8c3cd81d9075606140ca8201042a082c2db853f25fe1aa49dc87468417082c3f4965f236a103494291b50dca1c1414294cb0e620a5417742158b36597c2ce41958f3e008c047865d118a4b3c45885a10e0906161d183ab048a070c120404d80e20f14107801b074612840ea81d90946054433c8599030a1b2421384930f4e0e1c3f48195009a08c42118214846307b41d18245038624c210ac20b082240f40a189b713660c744e1420b939a281c18e89ee809b0f14107801b074612840f686790b3207641d5815122be013420889310ca609243328423141a281c4f7864b230906561e2820f00360e8c250815103aa19e42cc807103b2282c0ca9767041506561e2820f00360e8c25081850d920e1c21381ed09461e9c0ec819513ad082e1288143138d065607380ed078a083c00d83a3094207641d588c3147a008c18e865313f906161e2820f00360e8c25081d902a208540c28a0b078a083c00d83a3094207640a88a0900e20f14107801b074612840ec8151032a27320ccc6fb0b42116436c4195878a083c00d83a3094207640a88a05041e0f1400d83a3094612840d9858b0eda15641058d06830b08541e2820f00360e8c250807109461db40ea81d9032a162c35f84110dfa08cc44f889911424c0499c87f9030a0e1c369823104b206645ad862116e1096610783c500360e8c25081d503b22712118c45307c1066668386ed071a46640a189b2830b06cc06a8185028626cc4e08d07138906561e2820f00360e8c25081d9146a0f14107801b074612840ea81d9138e01c410a8361078a083c00d83a30942076422989d702a2083c1e2801b074612840ec81d50cf216640ca87e9144d06560a8820f078a006c1d184a103b2075433c85990366128c1188945070e1ad436981952eb24d9a0cac5870eda054c009809b1472290431086d7032a0ef444487bb033223f470e4251a05a1fa40a9951510fd08561e2820f00360e8c25081d90cf228941e2820f00360e8c25086790b3207645108071078a083c00d83a309461db425081d502a219e42c4821516d62fac229814308221bf48cc903d10721fa445083870d6a08ca10ac0710b120f14107801b0746128c3b684a103aa054433c86b7042a07643b685890d6e17ec4458863140608ce20886f4842b2d645bd84530286104437e8e6d0de901c61e2820f00360e8c25081d90cf226941e2820f00360e8c25080710e2a1204251876d03b206cc56e89a9135a16142ac86e90417224c43985d4832b156437488710ba501c6240820f003605441e283a3094207640ea84a30cf226bc3cd89a904160c62032c8ed0045006e2038259074e0f141b280710d9e4c440ca801b042a223433c8065041508561e2820f00e21b3c0ca801b080e19e425381d90417269435d89ac832b1e8c379401b80e24c44203825908be0e9c58d815106ca006c105888d032a01961e2813d01da19e403241958cf20652105c20f0036101c12c845f1636054433c84a703b206564d48c2f134208cc4d2401b880e083c59f801b0eda3dfc253401b880e096422f8b1116362d440a88b170dfe006c58080710896083c0ca91950f4a19ec5a54195962e2d445808ac5032a229c41a820b078a10a410a8b9b15e20a6c1598e88842b2b145a885a10dfe19e410a831703b255243d28ce48417457c8dd83df0f4a09c45a58af1063a) (q (ReplayFast.packedGroup 6 0x353c14f82b7046631aa120c0ed01ce0a5ca8596c92b2231aa119c0e701da0a5c1cf83932b2209ac11b82239402332a0a1c299140233aa076c0e70d1a08cc0768c6b057a353a076c2330d1a039c14b836906ce0d940768cd918de08dc19c834f051a33ac153843f236d03b60738297028603b41b4836706ca088c146833d087d088e0a1823301ce0a5c1208237069e088a120cc4f0556332a111c0ed01ce0a5cb1241438466039c14b836906ce0d94111823706720d3c146844104820aac0a1424198a60afc66e423786d20d940228224844708cc073829706d20d9c1b28c4f04460aac2208ccb067a0a32119c0e7052e5392111c223057a0afc6664223989e0aec62d41438552316a076c6ab0d3a1a34347874081cf039c3468d4f01ce03b434682411982088a09ad3ed24524ea2076c0e70d1a08cc07386af0d3a0e7c1d0803f2d62017407684d725021a342fb40e799fa04d407386a4826b0b5c073866f073e0e741c983a106e608dc3448d51191258bc6a782fb26d6012419587d50fb6050c23b8829065a13c463581352d6a00f42f28ce72c8618949b782e1080a344211bc37301ce08dc28183bd073e0e74188866f0d3a0e4c1d096331aa23224b1786f31aa60e2402489f713f61de432743bd81ce1a4211bcc8906e630ec1b9804901ce19bc6a88691046e4f6c0a14373920e0dcc1cf839d01ce0c446a88c891a3602a4120963319ce0eeeae087b90fb6494a1d8c2ed13b10dce16b839f073a039c188869d07261ac401b83732c8618d41d88d5119121a4468882fb09ba12d41de83bb0f4a128405c808b0a0e04b426f85950a5d0ef61b3836508e2331405c89ed07fe27ba1ddc36706ca2f3c5e8840915f10ec616b8373006e590c31a82e104650e266768cff19b631fa16bc0e70d4a0e4c1cf826b120e09343378cfd1aa2322416b8d1a86e700dcad242d780a208de17d832a81cf19fc6a7868701cd03b63a882d706a2590a073c373046e1a0c357869d19fa346c07680e72b5617dc140c4d72501039e355869d01cd03b63418d5319fa0e4c1cf828104d608dc337836906ca140c6448389007a5ad409a822519ce179417082f701da34421c4c6af0d3a17dc94040e78e82039a1b9c4bd05020e7c11b83a100ba5ac2140c947046d039e18a8393073a128c6a980e71a21090634e86af0bee338211bc67f0467353c111c4f118d5050e7e096c2826b00f4ad240ed8e3211cc43d862481cf11cc205407385ee55c49d540718b6211b408883850d52150a026c5ef2891006e03883c5027a013400d8437078a01ccad5926901da4b0a039c01b092e121c0ea849500e601c42408437085610e41e2957b027603b4073837b0fd20904119838903320a02039c071003610e4abd859880e3013400d842b08720f141d881d903aa121c24b812d258608dc1118071028601cc09a41438b32088c11b95cc80e301341e283b1025a4b0c111823703b21b4c00d836500e20dcc25680ab80aa021a038c01b076212540ec843900e208cc8c040718036013424083b103b2125c096843701560f149618213044601c411b848703aa10ac21c8241046604d40a18ebd053a0adc89892a923c9050e0a189a91962269209ac365010e301c02a929102a62c6c09a414380e60ef44de8a231442280c0a180230a9a41741dd8a1e877b0ef4519879f140a27042a3814314520eec82e43bd8a8a156451580232dae0eee28b94f91cf901c611b801d002e003404384ad00e10ec61e2801b07620dec09c43b1809a0f14961809901da137425a42618c4e09821c6c57b28b50e261c48e731d2e0a64742438987120abc14e90c087134344151911284a311841c24151965e2cf42c28b4c80ef21f41288e4d1c660574730404d809a55ec00d8437009a026407886d500ee0f141b2815102720dce243922f06c31a8c2974151806e054218cd2310fbd0c5e2778e9884e3058cb75425184a24b74713425182ea058c712423182d23912100cbbf056209420c6c29f1d1101e6b2890b0809b12cc2408077003610dc21c92b1040209040c692b1046201e403b804d003610dc1e2813b027a03b41bd849524d243448c182bd1d2d01e60c68231256201dc026801b086e020403c926904e2460c74b82ab057a444c47390d084e34ac400d843700f249a41188077009a0f1424a813906f602a490282bd1d9508c6958801b087208ca0ccc23103e60914146418d84024ac403b804d003610dc21c83c5031a04ec076837b24d209c20c6c01b031a121c0ea8201256210dc2158439010201e40cc93dd1892054c140cb1b026a57e20ccc01b086e0634055812d090e07540d98201256201dc026842b08720f141c48697033109c6138824193d2279c11989e5048227220ccc27103320e14a7c823313b626744da82410286413a138c23304b1066611989e913ce27ac4da89e504821dbc0cc418d862a08049588077003610dc2158439078a04e409e84a901da039c040844b08be118422e926902a606340ca8373133d096666a8258831b0c540c64201a562006c1e28497027a020410042599d9a0ac47394257a8b644249e84251853e39a2118c1f304620a4a120c9e513ce15644f0423989e243ea100c01b086e0f1424b813901da49a41bd80e7091201dc21580a90e920802118c4e9004506364ec89e913b6279c4da89eb1396) (ReplayFast.packedGroup 6 0x38ac0ba8e9684bf097c01b808b19ae0f1411246f38e0a32bc3798ea68e0b3e2c72e40538122014cae746ffabaa4dea37ec595027d1bee2768df88037049c00d4319a4ca0c6447b46f5a30e52ba123c663048e19a2379c17502f638b2376cd3112091ba6291852b211d1b961d181ae8db30a5cac8820f8db2083c74588871cf11b6610782008d7b137c28346b981b6360c35c84ef1b351ae66158c2909e2368495a8529252617bc96793470ae25c5a35ad2b525264d548b1467b85c6540a24dd2b509364d7a300c5730e06165a2cec7290e724ee42f98525148a1802274cc1b183a1e1c5fc4457915214842938d0500ae136401c84df09ce15cc3679375264e1aca221d26b212e12ea06dc17f01b6059482e40db89e205c40b2900902fa036c83584430e7a40fa221c0b90b2a137caf040db82ca367c0b284431e0205940be86650886115c6548ca7207613a406d4457888619940b2817d08ae036c049861120765ae4168873d2c9a16542f784df0ae232a4b8b456d8c220b44aec445782ca110c809844302e20594804802d08ae15b482b962920562214810456d826a408222bc4d308ae19ec2b68507017a167480d467bac5240c222bc4d308ae19bc282856d89ee408409a905688af093c81182af05ee1ed2221c66502e20594804817d0cf6115c35a811d005a15b4a0b84430f7a404480e86d9110a502c05e915e8adb047401684d30d7213cca0580bd0ada0d8c0549023026a41b22b6c56d09e2405a2b6c0490ada018c12790308b3b04d481a456d809213c481288792065110e08e802d282e1f0c4278443281602f42b684f1202e409444290328adb135c279850501ce1b3c39e93350d1216542cc85710ae61474a3784b7001e132c2988e7d0ada15ac54b878520dd110e08e802d282e017c06a86bd0e7a4cd42ce85950b32137c2b885730a4e141c282853b0d121bc454781d90132110c1fd83a5072a04ea2cec73d266a16542cc84e50ae215cc256853b0c7619fc34485030ec622940c3859d20c91ad608e802d0d6a17cc9ed84d309ae505c3de86d90e7a0b8c9c685948db340e44d3962323691ad6ba6805f01aa1b9427984d70a0a039c367804509e6135c5cb930d0db214842f684e72b7e1652274c73d2ae613942ca445782ca199433d86b508ae13a4372c0490d7a1ae49a046d9a6aa01149868505096a17b407385210dae1b8c1d6839b0dba04ec54746d7a51a530a274c09309e6135c986804526aa14142f684e901ce1b3c946947d0e9d1b3e37186e10991115e16684568d6b19940be816502e2402433d802d01aa1ad436784f321321844049874f09ae14141b180e72b3e40fc2b985710e7a0b449c688af28de1fb41d583108d9f047435c94170f7a48c436789a72c4648e465691b505ea1cf416888af0b2a166429393ce8d9f328c81c8ca50d931cf416886c18b2a1afe66f938c8d7b1ef4278904b09aa269cb3246bb89e241aa35cc4d520911ad606a84f12bf91a8e05e940a8d031cf439a86908cf70594782466582ca05fc82e465d984630943c38bfe8ca717f4aed4625a51a488a311c399072a06ba310c0430a52328230dd49129bd180617196e48bf7093c01584408bab1c0c4a945ad8b5a5a722e9c45f035d172e305867f2e8d16c62b784508b4b0b7c04f45a38af605522d0c51d11a1162e2ba8951193e06ba2c4c2c727e2225a2c3c2b1049e10fa2c2d4db0c7d115611d845504d515162bc87570e2616e22a1c44b2a5d109e15b8427216913a627984d7172e143c2888513099243943a787e72d35031eac180c72b2512e630d83eb2029126e065804106f6148c07d4427884e0abc2f980a8890713d42bb84ea884f0acc14e82af052e109c24184ef210d120e14b82af053a0acc213848309de41ea241c297055e0acc14e842709061226abe8456890f121c5a88781167d121e3bd87931685120e277909a884f109c30886412c9a1cdc83b8045256a07bcb6d93c1045911dea8c81ae884f32cc83a9083196a109a22cc51109d5115e30892a903de17cc02292a488ab0e54188405b80b6180426644538cfe19a2225c7d301491106024952f0fa6494221fc6732b6910e60818138884f4ee4a5f964c8847182c340942c884333842eb96f0882b492c99b440f809610364748066881713f433e8cf6881311a49c5440780725d1448943e38af216ca1f0c11329810f7e287910c877b429c989863e87130a6ca7a4373807625021b4c4f309b6141216bc5c505ad0d9e061871e865b02ec46f42ab99fa0aac26e832c867b06444cc432d81ce02ec28642ab99fa0aac05481451a9e13c411142ab855633f216bc4d50b490afead881ca8557088c073839f073a0e4c1d08c892c5e0aac47a84d7017a0afcb8c8d44857f33142778d372742349c64d845528cd0aae1118393073e0e841ce962f005e039c358805d1a360aac05e853f1a4e211c6a289a70a66326c45e804310e90aae6448cc505560afc2698d2709de5064ba78d36857f039cb8c42ab998a3514b8e8d2684831d6467a423782be06244cc4233a70e1fea111cc6b028700fcb9a40ed82ba062452340e781da33f407382970286542c111829919cd088e11980a8828708cc07680e7052e050c158829f0445050e11980ed01ce0a5c0a18cd8846708cc07680e7052e0e7c1c9826b046d08ce0fc80e70482))) (q (ReplayFast.packedGroup 6 0x68c44740d7849e503c43c87d701ae018a0e6c4790b9e073260ed60f27952fd60168171276a50aa33ec4fd17e918f630585f32772122495482cd0c7a1904383867d27353046269936c97ff0e541854bf58c16186c97884ea97e74a9c5f84581819603242c041b9812206e25f8c6671b160c2a5f7c2e517912fb6057971e97d70244a394bd1adde457a5c2c53317092f3e1218666979b3f0474d426b87260e7c135964297970e8c9538d8a979317cc92e4bc78c022e52171c60b05c607aa5e1d23f05f92f066c381831b192efea2387ae977705c40bb8fc2975f09745d741158a5204525dac37b2a6d2ec60c1915e975f02dc46e411585aa04525b8c17716e12e6e0bc81711fcd2dee88482fd27752dc60b88fc68b3b4ee4296852527fa17cc2ce4b6b81b6574a204c2b3053a4492183c2b3053a447a164d45d15390456691837b2c4d031e1bd8041012607bc30b82c9202a1c74ac092e907ca0c1c2049291018e040c1f0811496b3182c33e8662897307bc25c93912d3e008a577c67d15dd2d4e9aa80450976576ca5e4b4d8a424ee25a4c56f220d2d1e0099546968b183ca474b418c1a576a59dc5150a752ce630882d12ae92cde25685909407210450181870a623e7c9314b338aea257235fc6bf0b2d1d764d38e24891b12343ae4b31a71206ba57ad053234e2bd489a4b2f86e205f4070440b8c16102a596c5752cd6165431887eb2a2d2caeb7d819f29f25174a2385b6964f046458cc02922092b3ea7d8ace90ab15bc27e8241929649c2104c839048106060188181055a0dc442a82ad06e2082258bc6d32acd2c561eb9308829706241ed816102952b1e563903286f30de4a4e4a0589fa281241cc4fd10712c4e171932a962346dc581c17b08e24c5a580c3ad074e06a42de4afd823238c257ac5750fbd2bce30882d12c992bc627e856f1296023ca7086e929952bbe30593c695db0a5c04f4ae989a65262573c471110d2b76238951e95b7252ca5f4475945a465423a915e95b33cdc7a295c11ee12b5601f96a89147495c451438387820e0a567d48523692b1e06485a323152b16082941081c700c415680e2957f0144b6942078016081a558c0c91557327ca2b40e382e6038a54bc4fd2a76252a54ad25305f65ada53ac01329512916a0a8a4190e21ef251ec02b28b128e630882d30c79289e5139200945b11c4b314a2982ea05ec7e14a27830e0624a639060944b0b1c31f43eb89de42ba148c3eb0521086e10d80f88b3b0b8c2ce86408713228c1c496092011288e1509364829f0bdc0a7427581a2534a0a7c3db032e500c3ea87ef24ae053c005827494435cec1494a1fa70a052a506c7e301c11616308858494171b84b154a0985425aba503c4610f36539a502c7590f4520462b885211021280e2b7938e9403532429494a52569190e2f9864293fb0324021802293f7198423547e78b7e14cc28f811d0fcd08fe11f92a68cb74df432d49ef8daa4bb24f0d1732e6e3af24edc0910afe52224ebc6d1255d27564be890719c2224c69792a32e2108d6a64808f0aea0412071c37101c6081a082c0c90076516c0aa8c9f035e188c0829389021e4ffc079935d0469039607289d517f6152c5fa49d58ac615445f940e597e22fbc2a68bec81c3039400180e093a3188cb3a81ae939b3b14a6849c988ce5b1c1df45938a42164a121c2430492008a4e3d2e72e160e120bfcd6902fe36424e2c5c51809270e67086ff112526f604984f509d6212c4a5947c8f0f385c3c349b389e237524d8c4f309ae132cb8284c8935f4dec25b49ada5fe26ae27a87f8934b3f048c449a181260c324cfc4970f61103e013840e86df555c1b749538a66254a4cdd0ab23da06447af496d832e22924a9c0511105253690291810ce6481a4a2c4ef1d6d244e1cc9282920b42ac08c8fda91fb3e3c7be81611f7d23de0b981611f01239e0b08f8691c3461c99748df89da3832468c4ed1bd90f3e03d83ce918b0e6c1d384a09183510c73d82a11d1922fe22f8105159122f67068ddf0e36380245dc45b07e922be1868463255108ee11d972d0621229e27294d48fbf18443ef48a3853657d2450c2dd117d1c860478720913f0ad459b489980ae31da244c2e30911006e0ec801a86c713dc1b1489389ba529a2d6c5150b59016e27d805a911b1184abf48098052238206bc80901ad018600080608f6f0a843db488bad0649fa444c1752851221e0ae911a910b05ec803487f872655e243dc1972011128e1cc84a288bb1174b24430f88da0c3a0a3c7ef24ae051a439d5bf19a121c6918884d2c79218e01388a28cdb1b841d383ab0dbe0c2c33648558016080a41dc4f1242d20e62bc9754906b0e64750481f807215dc32d96f709690ffe59383ff082e2c62407cbb1175e15345da47f98ade149c29086ec8fdb1a6cb3f43e387c6068468147e78ad6541442a47df87d20b44a8344538c1613dc22940a380a2064405187bba86640da3dac53d284214fa38cc4ef1c01180e3d386028de71c64379817702f605cc71947a789ee1e8e12392a70cc51e7e3cf87a3178e1ddc5e147a38efa1e3c5e6479f97922f2c3bc8bc08f0f056401082948f0b554c26a963910a5199638086c30f2e1d02118c66504623a5a3a8c1d913011c760f782c92b851c667c586f31c4e0604730471394ea156c2b38bba8e0b) (q (ReplayFast.packedGroup 6 0x288c6e24a2590f62d3a506c6111449241627c8d308edb010c9b096a30eda03ea1a3c905023e2c8a1a1c343068e0f52388c5ef14191c3e1fa870f0e2131c67488958955715ec5554c4f827e1872613c2f50a6d30862929452983f0b1c30880450be64ab40f58339284d306e86193db228d28369fe8bea903b283440e4c13802612da1fdc3a707f5300e9dc85f32e512d0e163973e8e73378427295008c835ae4168861116720fa4149802103e607d41888eef074e0e5423496110e7259b43204a9596864af23ddc17b0b861eea22fc6731529116e22d845f26c51eee0c887bb1cd530062b7909509fa252cadf4bfb89e2460a1efc4d900ae133c1ef88a897cb14a42cc47dd8fba59025e3cf3705f23dc25e0c2b3056e46da06ec37102fa03725d8cbb11c79227e17b82fb1d191ca644f830918e118fe394863e977f0bec17b912e97730bdc17d9142976b153c2b29510961700e426c88a91a0a015c2f7852f0a1e2c2c27184ca976354a472b4b5189de4602457c8af28bd2b160478ac4905b36ec4164b4b8aea2d2a598cb3112a12d3e6ba818b1ae52d2e4a88b43993e4564a774b318aea02440208c9f16612d060b085c7198254c245dd2bd193e565c0d7439f91762efa110c3a1073e088259fc4c9181e0fccaf94b3da4625af211fc529047d2cb66c98df9023636aa591c11d1f2d0d8634a8360887f0ac421f4ac5a76e2b12585c0570a26143c44c80229183046444344b9812612e23a3c7010e8d125e60984972c3a230256bc3f315ae03ea25cc04509712c1e01c950d2baa196a4cfc735133d2c1634d9696833b06741f38156847f4d54ab385ed251a00fc047927727be2f1a055d2a7047e02aa57fc7d326810fc61f88be484c75d141314ad7a54603ca568c623265d28fe07884388ca742043294a3b89de47fa51bc05725465b5c95b4a31827e275a4b2c4f11d65230639a9355008a125c228954f0ae615c494687b126be07c424083d10455013e027895c8e8f1d1c48e934e8feb04b45da47b7862a0aac16c93550f6d1fc6a5f941e8f6f17cc5a693fa8f2718e4a0847818bde18ea3b6c5f3269910163b68c1f2bda4c4c202406180560182202d4fd08091dfe46094431d590a863678d2082db13bc903416982d205b471d416981b63b3c0b48e5482cf429c3b1870b09d501861b882a10f6e0f6c0b392e50fea01843f84779a84a0d72389c71312c9107e3bf841f0ef21e4c3c08c268ef3107c3bf8c030ef230023c7c2f722ad1df6b6e928e8837106c3c7877d16a105b67f3816d1f0d190e16c8642915f4ab43c1c8af20091c463888e9f24811dde3bb878314761de451f4777946e28cc3bb8a3086fb57ac1be4acd89be5a023d9c7b3178109d62b8827494873f0470749bd8ade26f245fc1d5117d23061fe88c0946b057cb50481f8ade207a461d26b1185288636f8b4294171844596459dad7616724ebc6e313ad1b6e2728a2084031b6c10049fdacde3e2a4e4d307139127ae04889fc819f15dc06745eb8bd62d024f4c42f2edd18b6048934a8c3357fcacd46038bae180a203c4e50c59015602a84068843108448342018c3e08020d3c091034d14deb6a861887570eac1d3830b1415033e06785368d331a64353874293cf3a4c5d891668edf279c4f4876f13d5271e5e589c70f45285e0b587888cd3023c0498e8f05ee388a22ec45d0cd1259653b96591771230e968927d044d20ae41588c2902b285cb1a96e10f26290a3c5c78b102a2d2c3c98b22902b1e54627478b967e2cf43c88b20842b08543c4ce5701b63e223c1c78f0efa290a3baccd91469158647d88ef0ac2231a3b9c0132abd13a64899666863f424c08c8fb6863b0c745918ad706362bfa18ec4e9063e0c7456844e9959a0c9c57c437da88e0df4920440589d21014610879117f910163c587890f062fea1ffc3ff160a2c2c2028b06882725944ba856111b10e0632e841286770cec3b98381169d197632e881518421dd45fd44d18dc61342209c41323752f9606493b702b12f8e064877a8cd3091c1858668978b4cf4723903f02da46ba5ccc8c711f61554478418388da11a4334416fa376060c0b78ed08307060c0b5906296871b34963477ba76e055220fc77f2532306c3bd8bf882df05bc72b441b967e1ddc5a144139732106c5f2841317f9106e20f841b17c52e665cc8bc5082e2eaa223cd6109de3772222c447088a0f049614cedad6643122a1c0490a85053e14d814e8e231c441fa4ceb8232012486a4ce7a88e0df41fa4ce583461d842db4061901a1f8c0304cdf8f3a134c9a04cdda652025a629c19102ee314a66dc78f2e6533665188783146533560168f9a999b3ad4665c4ef2395330e0c481911f0132d60b181890b8632d2660c7fd0ff61fbc9189348996b315c3fd95309967177c658c035037115ae08d856a86cf173408d8366995f11c4a494ca589de46f2651c2f703225712650c2f71d11326e36288d698ff31bc79282b31e4531de63790cd05664362637c2b9055e457a62dc82d03c5100e06d84031dd90996ba2826498a717247bb49cd8a522732037c03d013a023cb6596d100de21d2627c78f164930be1c586d50e6e165a615c36b06ca0e841c996aa98530b9caec40d78056035a43dc19110f530760288c1c984b571c2d34c23853a432a4b0c35312c1223e1f085408b9f) (ReplayFast.packedGroup 6 0xac8828ed284c33dfc73741fd854a13d42b784d727425c6440983510d1e0d2c76081b3026e02a46b4811f1dbe174453588d914ee07f40fd84eb154e2a1c3698260854b3b0405482a513573ad426a8d68854b3ad46b4802b2c461ef4a0c40e385960a9407147878ff2224a071c0e31c3d0c664d5889281c73b047c0896f08ee224c670851d0bca1e1c0548e371d36046c018925306321f54728806b100e038cb358ea88f0f224c28e803909ba0144226865b0d421abc0548e371d363b6c08d803105f619cc22f82b100e60c641958ea91d12394412695b929fe0fa42ba8a75135a1e1a23bc4bd0366137401c88932e0620f474d8ed305f6064429989f5137e11a423b42a5854a387a45dc57511750a964b782a4916722cc90d4f7fa91a39d2152c2cb1f020a94424c0bb0d1a3dfa152c05105963b0405d82a51f1238dc754811b02e650e4b818ed2854b01440548edb1d125c0c0f482a51da60644a3b42bb857621227c7ce371da61fdc7284f8b8d1a15b27c4c4bd058602ec0d984dd0072224cb81844d0cb620f40fa829307d23b4c0d58b6d8322171c2998b6c9f0306cc32283df1d693dfe26e850c9b4f01249b5811f0056093c9f04a2383de0b046d3481d82e60dc440e8a229eef13542fd4ea1a5fe175484a4e9f9a063a6608895bc9cff422c60e90908c9f193c6af4e2d9ace13547594e2b9ab613547374bbd8b8a2ef2682ce7f0b69193e7498e2b134e3a6227cd60f24a5114633982fb00a2494c32787d70e9620c4a6285b2861f1654187888d03c10aa674a85fb1ce109e617f82a907b609e405242cb859642bc165864508a213e476580b32b5a478c70084d51d3e472a27cc2cb128e3b2a228c2cb0c8a114476580b32b5a3d9c7f191e31c0204740148049282e1ef49189251014a46041628d0688a34d1476582cb88a2398c16589470c8a42a46d484d50712428a165c2cb1cc619141c4c4f3011e0a0401f89b109ae2e5c371959f0a420f8429e84f92e321764073947c8597341473190a31e3a42a46d48d2f1f2a5324b9b909326d617ec3ea80a924ae0b2c7168389211134be02889a726825d3c8594d05928e398a1efc90712de22a46828d2f0bae0f7cb884451923611424cace0d0bf63dba228c4512d22387c76093a11d6a5c1cb7a8ed3183a3942228cea1132a387c7608f7709a619146358e9b1c6e31b46b48049023a00a49b584d50faa1f5c75a806b0f3a13cc4d880630a0a3f049ed9355008a4c343488b970bda14744eb928d0e4a11447bc8ea92a7e39427bbce1f1d3638dc7608d6915ff012457f936a9ebf17143a684049ddb387c71b8ec11ad23d7c75a49958c8a35ec05c8ec11d6a3bb4269881311263384769883d2b3214cc51785650ac62654b0a8a2a9ddb35ec05c8eec9327224cb8184dd107a286c50c854f0a9a264cb0a8a1c9d433a8470f8e371d8235a43518eb509aa3d7e08e8029282e1ef44d38f5e9d4335ec05e86451d42097475a8ec11dda134c4099617011633847698edf2cbe56642e28a2e9d4335ec18a82ab017a191477684d31026585c76f95c91d413d7eb118ed29ddb3b0475a88932e06137441e93c91da53a86544868d2c2e02f467080390cb64a7c35087630256122c40a44f989f2514274fc8f501ce3a32747d12313a93a3614089b1007e2e5c518d5d51461255604885750c523de2233c46707ee255273fc30f0b6539ee27a81249ce714a4b104b0789ba2c1a736d2952c61399e27a856f2b7a16cc0d08d0325fd39862b784f51cbb252c4d64e5b830e5952726c2fb232925fea7d91aa8e3b11e475d449185aa09741cb839509221c74b624391874a0e42189c97f0625335612e80372b3a0b04a30898495bb466c7de91b511ff05c4b8d456b8a3e15aa1f2c2c307ca23fa44cce2f15ba3a8a3a9c02f19a9133e7aa80a91f9a44ac504919e87bf136401c8899099e1d4c08483970c0a0f7a267c057099e132c9d684e31c992266acf94ad113128265118933141139667518e6f14463a02726c3970871391e25594052759390e2788ece920b24144eb4e3d8aea367a2c9c53d0b5a164a719d707047d10fe7e080a9087e3d72716d5a72139116609f852f0c3a1162713c315061a276417d82f722a52f1e5e382fb05ee453a711ce23023e04747cc4e239fba04648564e218b5a077a70ec94b0ff1386695492ad112e118c9ec4449892a562cb0c83c50275026616e873d0892562c04c96cc9bc315d45584da7abf632e4a768354944b28946d38d9d031235f26ead3d7067e1612345c7310d1628326ddc313074a04ec4bf4c4984aa31226d5d3cf0db5362e278916c949f0dc40b9811b149d360e2f4876d251a0fcca0e41ff8a4e07fc2cb4d7390723086610847c962f0e2c2938b169ac359ec8304d53831250d4a354d4d823e04647ec4d458312417269ac02b00523e8a68dc1891e0d29c61b88a7095331e74a0b4a93a84a235a35fc2dd0e7a1afa325ca991502192c5494d13833e535a688c2ff1d11042eadc94ff0606042a683d13f05fe481a67fc73117c9042e08581ae90f721ec9444cf98c22024c294876d00424e7ca6d96930c01194e710955d1c7111f65ca935f0a5a194c17e42318b0608c423e4cf787e614f42be815488ab011495685f3059a07bc22a822899eb13b47094cd989e237b25a7c4ef09da35aa591cddf0152)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24fe27890b48b131cc424f858929724a749e387b106ba1b44549493b8072137432d86a1025524e605b84dd19c21af428696170b2a4bac35390f8926f296c2818a52865311c41568328926b0b2c1c880e2920b0f8429e48258056012412793e28aaf047ca3692f50aae354a3b5c17328cd1d461fe81b30312058455986f515f11236a4087d487230e44025c03d1eba1914ab2803d0712569c4a38f451afe3d3c7aa940d009613547b78673196e3cdca7b95d11e0a20949b8879d26823bd20a5d5a7234e052c65b913488bf08d427a8de0847f0a6c537403dab4e00f40478645128e0e24110848d05f61d449b587db10521dac11f91a7281a117c8f8476bab4e467ca0696fd23b108fe9b587d71062569c0d984d52a262bfc11f940d0ed508fe94287670a52140497f8d47047d1dae7f9845f1f851d46ad38ddf1bd6503422f8e0c891b55940d98dd322ee1d44a99916b1f6e1354a46848d26811d46ab293552b4e023c9428a010ece14a4aaa8b870a06140497f86010ea21dac9d9841f23291fb62e396a08723050c1c887ec90e3047c08d8d708fdb19144a380a91afe32247ae8c8b00560e247aa9459045e3dac3df9257135a2b621c8c143072110fe0c4901e8723191401f8947087e5aa41c48391015245dc6fb91a705f6093c9b58471055a52c21c8c0a90f8e369c054803f2d5206cc61e8deb1bbe33b492982ad026e2c5c6c887d50722495c1698b22887f251c01f864507121fb48bb91f1087e37da3f6c0a90f8e1fb46f5858723b11fb60548f770152494c3ea92572b82014417d8e0d1b8a2bb4339845f2bba2f4419547c79ba645ac08f802b147a1354a0b848dae9e462223bd0cd291a434a1ecd4330f8d0e4608d8a7081c7038c765435189ba3d621a6d48d1d6107f63ce824d2e79038e16580e30212387a08ac68d0f6d04260fe8109022a0d34322941b27b6086c2698eec869b06cc05f864509ea04944098847061a3b042698476822b0454084868d03fa0d3463187b6869b191410d868d135635a443880292836311c3db411582121a342b784f512961eda084ce1f03fa042408a81b3017e38ac1a641159d820454084834d8c8a086a152c0910aea2cc4b47944e843713cc26b930d008a26c45cb85ed0a1e14f41d48605181d04560fe8109062a06cc32284d7261a01149d089b1172e0aac40997190bda04dc482868f067e086c08f8e89022a3b7a10dcd571aba35bc08d811585fe1744542410983fa042408a8ec113561d9c776411589a63b0408683150ade13d41a841099d823a6c08481fd1356045408641a989024a844c2411590265c6419f80e703fa26ac0d987671cc204dc6b48d11023e2a02084c2ab1d363b042698109021b0a9475a410983fa011426994dd036619147308d11022a09b408481a90a62517493c83910a52086c95a4109a6aa49b427a856f129607f4347963f091a0d34ad083d929e2044c0848111021a1d5c97c821d126a2d4a08ac1fd09a634440d98645126e06a429883910a524ad408a94550fda4cec3808e990a7d0e46a6e8d69014a1f5c3ce8831282a544471741a989ea15bc2d985b51a0a11b4a2a87650a521c2409b84eb119a02441c881a8926f07f42698d1109ea537405287d50fae495c3ce883107b214c4a888d631d6e3a0496f9415000a38bc13b81152d090f662b781b30c8a16cc2da846d0eae24d4275809107b206a41c888cd927224ec2a788cc926b02943eb879d0c8a18742ec8d69256a505471b48998ade39720fece1f03fa3b0228bc191154d07f60de81fc88ef1a2474d82fb1dbe17445ec850313ed07f60fe80370c8a11dc279897d120e015c26d86cf0a2e06b44d0893505f624ec2ab85650ac624dc4669615127d145e2558023098e145c44c49358c8a06b44d082fb126922662b786a52c9e1774a3e447794ea07f426e930d12de224cb8c85ed0a4220f423b8e9318be31847598e2f1cd6171c3ea87d90fde25ac38688991c9256fc7bc447789ba5c644b784771d363b6c7698e3705f619cc0c8853302362a8c5ef8e1716dd2ab674d84f91da529d60fe8a750c8a1a4407384dd261a25bc4498521155a31b4769935f0b8e14cc3928f791f1d2ab62f6935518c24a349af87250b2929d6322869101ce0aa21a8ce9b1db6114475a42a989ea15bc4a584dd261a224c290935f0eae3a7c2d941fd9c3e07f476042a5a91a3b4a0fec25d017600dc0d9864509ba25bcb818a9b0116335c00b8047022e10e42488ed31c6e3aa40b9943881c70b2c0718e1f03fa0a946b28e951ce20124154936b049e0d42152c1fd036602fc57e8d690c8a0a940548aad09e629d2556c81309a62ab257ec1b303fa02fc70f8afd1aca3a5473885871d852bf66b4940b15f938ae26b881295fb26ac0548aad8bf63a6a553c1891c9d2a1e26b971890e3047c0d98645220a50644528eb30f7a061c0c49231109a21c4727923928fe130c4a88e870c9a04dc34582c7077a2ab2152c11f13562a1c1528260950f047c27a8125015200aca0c88a50f7e1ef40c492572c463924b358e5883fb387c0fe8ec086a31f5c269879d0ece2bf4b9e41fd86a213cc0fe86451ad229d626b93a1136214c41f981b31da638dc2e394671f1e05cc2ba90ef24e6056475483e7035d1b4e347850486a307f41a842619c5609821a8cec1135609846b4811f054b) (ReplayFast.packedGroup 6 0x14cc2e28485866a2f72095c25d017a022c6038cd5092a1214095836129fe06c40f04791810e29c49ed84d71d6a1e4453893db09a62ab453893db09a619143c881bd08aa270c4678c6d1d3635a47288e890b3a4dac75488a30fa9270e4b88d68932b011426b89b1172e4c3429a85f50a5d25c671b8aff1d351e4605e8a710be6157e16c83c38d1a4e9c92f432b817a137412e96128593067c2bd95212d9d0a3e3089437058e391a05bc4ed1cc9021e1478087016e0faa147c0871cc5061614782c901e9021e05b87910abe021c0c283c30aca13cc05484ef065638022b2c265015200bc2778aed083613e46f343c38c8a02e474784dd19c2224c1e18133107a099427786452b3248242e28a2f2395099627791fc830b02dc3c8855f16a2021a099c6890a19021e05480e3010e35a40998e9b26d620942fd87d50fb2154c2b2811d09a626ac92b886909e61b3c7698c6b1c6e57042d380431d12065c25b861117d63942099cb171ad1021e74d82fb0c8a3a3c26e8ce1112620f4071803907861b4405c850d0a0e489c073868924d618d42718a8f025a04cc1b0852f0a26099466b8087252206144b889f6878700e426e80b9138604b470d90c70116005c13283c301e50cae127832a8abf448c3c88ab309de448c133899501522be474d8fc1104a17ec2b485650abe134c5c48b8125c6425a4cac99515f22c5e58b85871db52c5e2768e9c95f3448c6b44ab389ea02dc0719739015238048c0832b80920bec15785fb0656134c337850484735ce4322894d04722acc5fd82af2b6929d605e88468f231e4405b8a7509de2be2549ca9308d52bf62f7852d26c111ae3d7846b0f611dd63bb93130ee92be605e864515f22bf456c868d162e0b1c5919475077a2cbe3bb9208964702f424f8e6d29752c5e0548e01026a44fa57ed00f15b12be6096965d2246137467088932c2e49ac41e8a8e94eb13bc05e8ad90d1a23d48078a751fc6472c4d391fc94eb29d47004aeda39613547004ad989e24812559c4f11c052a9e08e886294eb29d44e14aa38d1a2a223c8c79114e2403c34680e3017a23d453a89ab1d6a3b4c79585bf1ca230140c392bd09be497a53ac68d09ba2a223c8c0e314e21e44807868d017a23d43f3cd69135638dc76987e71d691e4653880b7062a0aac34680bd1fae403c32284dd19c2224c01c961724d60d8409f883d02561d8c2458ed31d6a3b7c299874d18322fdc3c88c1694e3038c4e2c4ed1db526562768e788d474bfc29189bc816f02dc2c182cb0d4626543b3896f09a636a4013841b212526562c182cb132a27143468315055619143b392b50bd217bc0548cc7026a4a3484488971cf60b1c3458501077a51d43bb90b8938b25bc6d449958b061f7e49f82ca8d4702dc2c182cb0d461d9c9d096f52e0e134c3ef8027083624e68c4916b183a40c23efc96f00864e8494992f10a52532c9a392cf17ca5c1c95a87670c8a02a43ef8cff2d9a18cc31c93d52e8e059c637879f18891f7e4b780a90ece134c6e984f113291a8e2c182cb017a54242948767256a25bc9d0970725264d1cb1084d30ae258fcb98892d0a7612542a481e1030e16847048e11138a37aa2d0c02711490a3e968909701ed081e08e848701ba337c3e640dd8572121c3e887cd101a1f8c59785a1040e037205bc583059602dc14780a90d463edc6c885fb055e5504ada84d309aa19bc7e684f30a091a8e351811d026a209488b80930fbe184473d9189134e4fcc8b5974920611f7e08e88250d251a8e6e982fb055e13c470686a31bbe4cd4b358e0901b63d246cf46a389e2383417d817d090e48ec3e48dc52462024c3088e7b247238246f595291c7a1d3a20dcfc108810a3e05b8583059602a4147841b1f2a364405e900f0d1a04d435190990a1a02647f58fa71f9a137c2698fc30a66307416382b913c63e0cac3854088370a3c05b80a9062a0aac2c182cb0836331c6d481352112024c30894371cf617a42f790b3251a269c3a790a288371a3432280bd201e142c351850d0132137c27084d30b125d1c202804926821efc3e58487236a269c8cf44058a16137c3228e091bbe38443a685c502fa1014187841a890f00bc8ad428f8b060b2c23680b70152160c165828f127d109e27891d8851f1a8c017819d023a13c48ec84d5134e505cba7920c833b13c470640dd805e037205bc583059602dc054802f0c8a06741479093198e3e546628ce111260f7c17d84270da2428c91c84f10faa42d43e592570bd2025cae0928d01b61f7c844428f8b060b2c05b80a9033a00bc3228c6f21263e5484e83df05f605f491990a2833b191405c84dd0d7a14340ce88931af602e4b81883d09ba1434670803918de24e426e80b90a0e138c28680e719c2179491386bd00721914179865b253e1a842ed828f18de1914243893ba2be3edc5049116927318d4344844305090a3e9cf8293051e504cac383ef0116301c0998dae890f13c4713419d8d02165205bc0b71272121c01c8575062a0aac0ce80bb09ba3384b81865b0bb6014c37b80192c8d06762ba819d127502de2c182cb127202dc243c73d05ba0d461a8868d235902de18a82ab127e02dc236c4f11fe502de24a80b70842036c26e88932e0624ecac581e12c2e20f4937846d01ca121c41d49398b060b2c49c80bb09ba24fc500c68d0a19)) (q (ReplayFast.packedGroup 6 0x17d40f540f189da4762077c10300b9006e27780bd008a191409d80ef0036086c078812b083a4ee42fa81eb28ea059c90481930a760fccb2f85410d5203e4089873f042620ac0114167883a17d4b7a8599030a1ad496793470e0612541fd91b08257191410d80f1025602f4294852d107a2bb40d884ad03d63804a3a81668363191410d8529107a14b480188d70c8a228c05e83c30327191490482851726125420c881481e31914095804505b20b54078841d096a17d410f84d3030a38040c9811701ed064e43182ff09e245020c2c0bd1ce607ac49640f18c8a086c09580bd008a14a42968aed1c0203c42409097170e235c24f882d03c503c6322821b107a14a405e80f1095a059e50e8a190aaa341c43140f18a5202f4322826d01e20d24af68b2e81e3064c0f2401b827604ac05e80450c8a403c42388132e0e1a3c26984d728ea03c4acc84ad02ce38040d8834f030a006c3b980fa830b01140c241b1808a06140c9c1172c1a16820b3c0f12e0e011410b821f04220d2419a8167022e078407d8187034600642d0824b187249d20b3ca9d28ba03e2078c8cf2e0e011420e8193200631240b3849509160d3c3a2822701e207740d09323075e2c6c632833b1a85059e0f2811702cd064e1a28349032608ac07881e4832707b40f28117025e059e0f0818712b2168461c40ef827604ac3228193043607bc0228093111e0b040b381a9017a03bc54e812f024e06c424a848b003603ec4c280c904aa0cdc60494ed197106c609381ef217601744f581e1036236d42328cb881df024c05e84ad244e2a3ca02812700ba03ba0c9c1670bea07bc1608c1f012602f402284f5108e204cb8388cf1a621a3c26b873f1f224e7c453945d07c2008c02e823d0602288a0b3c1ef0582024c05e8045261a509c20e822d09ae095429280eb01e2008c02e83ad021e076c29b413b82560b24187813b03263f8c0c985f30bea191405e804503d6110c0b3827703aa1254496962083ab13c440a8ffa82cf011432285f503d6110c10d81930be602f4256883d0a0e2a3c27196dd02ce12140ea828511ba2e4a0eac25b041a270a0c9c6450436064c576832a832717cc2fa8645017a01140c981d5096a134c0f5844304ee0c4cb108339092a0d3c4ad4339817a28ba189c0bd154e588213bd3130ec61c2c2c841eb817a127c3478a9306b6085c1ae41d58326191410d85f3017a0114256883d2c2e141c84b84e3151e5b744e18167072a12643b481d503cf067426a842683ab11fc17f8bdb17ae15345ec41938be6191410d80bd0042083410881ed02ce23741aa819306b20d6c49641938c8a02f4256883d2c2e1af484b8a8f2bda07540aa80db032613c49064167a84a36ea09dc64502560dd47f183410c8a086c20e883d261a02f49aa813b02ce142c2708313212e079c0f58b930509079e32282d91fe63fac7fb86711ebd059e00f81e7107a134c05e86450d1e1a3427f909702ce17547bc867904ee089c19c834f07020e1c17f8d9110c6153c4fa4277852e0d241c382ff04ee1ee43ed93a91b210e1e40a8fac86eb4c34269864502560fdc1958341883a02f40229355027608a41ba850b09c60e1c12d8341138607921c3c22b070e27bc3bc4375868a0d241ba426d817a011424f868f0a16138445187af0f6209b416c82d50e8d09b6b0e846b0f5e1ec41ae870104da2d4a1fbc12b017a0fdc2af840488934e9c2854405883a425c98684d3017a0cac09d8449080a047443182ff095713c48a64449817a10749aa813b003e4c342698645043613fc5568448827712549b9958b2c3204ea224c64502ce425c41e80bd0baa3de433c8227069e0e042558449023a168440a859f229519e633c838713de316a556c645003e4c3427f8167083a425c2698aa7817a0d24517c47f09570bfc553819c88ff205423f444989e2371a1fbd30d09a6107409580bd0c8a1a3c28584e106560c4e24f961d095607b49aa8b530e4a1ec41e88b8706260d72187c0bd1026135c423868f0c8a0fdc1878fe2845308a49df822c87ef02f440984d709a6211c34782c902561914195830f9cce15bc187432b8c8a0caa1bac22b0cf20792195cd0708910b2609580450c8a024c16081ef05922acc10d888f06564c3425a81a906ea096c517437583de0b04049898507ee0dd4517c9c3151d0fde33c8a8e865719141608045043607bc049888f065606a42568aad145e0fda559ce611fc50b260f782c1012604ac0228645065606a4164821b111e2acc25a8a8f0206270cabd825b13092ace0f780450126191410d888f058206a42568ab3155a28be0f782c1012626141ba8a2e95670b040d481ef0126223c1fb8aad84b628be54e89c3820604ea451c49f0d1e11ac1ad43f785822614a308a9c859307bc160812b017a011432284f5108e204c698868f09a6135c1648e6107ee125465e90bb0eca112417a935b11ba1394453825b267e16e2224caa71c010fde049939f114e51741f0802321ba01741fb8198865707bc16080bd008a509c20e822d08924efa095c04522461374449832b0256228a242d6171f9a3fac7fb8fa7151214cc2e282ff0909228e12e80bd09ba585c44986451d1e33842fa8d01224620f466b832b037a228c5d783b709e2476490b8c152419228eb0b8045070e0894278914d05fe476490b920d1512) (q (ReplayFast.packedGroup 6 0x1a341f583378be60b643db943b2b6e0e6c1d386dd0dbe3324252841e860f1354697427d808a13cc26b821b172e1b3c3fc426181d607f600d893e83f713c407540f589aa290411740eb866e22dc19b822301d60cec08f801b01c6173434680f505b24f6c26984d703f631b460141fb80be04dc183830081eb0cdc07580e30676047c2e6830f0446012402f801b0c8a07ec02180f5015200ac68880a50fae1e74a0c84d3135612d425b8c6d1ca213cc292871081eb2bf4346811f0b9a0c3c111804900be024c30882c7286e283414781f30bd20984015827d01ea4a5c0fe82f5014a1f5c3ce9419135631b472884f317d507f61638b4306ae487c92389e9075a2f8a07ac02b286e17a43468a0d0c22010c08f85cd061e160c111804900be07f407a82f5014a1f5c3ce941909a626ac72884f328422cfa07ac04316864f5c383802101e603d4219828905f907f6015868d141a1c5402185cd023e01240fe82f5014a1f543eb885b0f3a1634608941883fb1a345068715058e010c9eb802103fa147407a41fd83a21634237885d03fa0d5a13ec04900be23d413489ab05ea112ca0c426198a2390416d8beb09e609820fdc33701c603ac19d834104fa38dc07580e30676047c024851f02ea3a2417f80a50faa1f5c03592570f3a03849b281fb2e7909f6071811f0b9a0c3c0248e411c5239a401490d502ea0bfc73a82bf014a15ec0c387d500d6495c44480c1001609f40ad43418d1a0b1c5068715015238dc2e6811f0092147c0ba81d10b1a11bc42c885d24621e74052964b2e790cee19c88b7066d0ce600d8e62866f050c5384335a7ea0e2c36a956686574d7c98640ef812203bc0dc4313a2ba1ed2187c1631aa50c1e0248e37148a3ad2180caa9048b2a442818996835313d469840eb81d606a4b9b82451ad10b6e27a96ec848b02ec26e9737140227120d4c0eb2e6e038a075c0eb035255941228d68858b265410d4245803619142c180bb04ba00dcab281bd1126137409f8a9b0116335c00b8439072a0f141e584910de6335448e83f507fe3aa20d4d56501c503ae07581a91ad202d49de88de8353160c67088930da2575442485f681d70b2c0718935016a02b46c68db3007e0b1493f811b1b820b6c6ee8a0926f22072056c0ad160d032e0208093059a4aa495681ef115e118c3c181a90622560c11283a9072e09144989445019603ac5f042e381664f0a16ac6752a4d021601b80848037246c00d408589b6015c4be89072b4622cc04242c989da4642142c4ed059508a604986111a624934114401b8366006a13cc4f51d4109de1638dd484db55f4320425b8d3e0fc212ac5cd0ad5092e1a38b2c847b05acaeb412d8d5204b2116c4f72ad908a61669400844f0c545524213862a1ca2108c4e5159904ee34e813a83e707cca0241ed8cfe0b8a0f5c4f716b1077627b94a083271b3c31641858a4e1892082c091020904b634f89da8037021c3228791003606140f5821b025a06f49ed941b09a607b40c9936b0fae20c413295531995064e0ee819283db506c5a8412d8c8a086c0f6820d112620f409641ed8c8a086c1558b510d6a1b8c0f6420d833a4dac3eb883109e24834aa991d8825b02e426e8ce112f604b400c808b0fea085c5e0898b13c6154c4ef41ed92de14a435a86dd185a33ec6788549004e1e120f5c1850c8a448cb8388cf03d617cc9ed845509a607b438c802726d611043ea824d0f962c4c5e2939d09de0c1a0f6d70716a107aeb8381b083cf13bc57641e589de48120c9c4ef1bcd061632281850436064c0de93db09a6076c0f284f91bd62bfc7e641e59fd62bfc70441938c8a086c0f28645043602e426e8ce1112634042fa883d032507960ed81d58c8a086c0f381d483c738340f0c4d523b107560ea8cd903bb13e470441db9ba645ac7db89a72311064e46b8192836313bc56c419389ba02e44c981670ac6152c515418589de448c32281850256064c9ed845509a60c340ed81b1224605149dc93db0be613d4022864526aa15bc5a6933512964ff4275801f045207742818637116a20ac72641db8c8a11541868e0127b605149dc85f309ea19149aa856f169a252c9fe84eb03b6077631d87271a0a18245a941db8a06374c17d88b48327191427a86910a0a135c26991230326075434941939c0215bc6e98cd908a238320c2d12309ea06142f993db2772051434484d303263f8c7008aff2301064e2b78adb278d061689184f5008a064c0c283930d3a039c13588d70a0a0bbc269899f065632620c2c193224613d40228645030a076c98684b50bda077402481e115da13542d88b2b209247648958279233d07863229599061a06c42b785b10a42252c18482ef26be2ecc5c687570c9a2eda0edc193030a13d426984d7036215bc2d895cb05de1c3c97f856f129616c49aa8045095a076a0eec9b1132a275c2b787250df9076e2908229003e07c427586b30e4a1c241f185448327448c27a80450126064c073889d0441064e27a8d3122460114322818503b64c3425a85ed13ae064c4d88aed0361076e0c284f509a622640d841d595fe11b20d8d18115fe3f8a0c9c56f1c390616891819c80371e4404383150556006a0b3ca1b223228ca09dc6950d361a5c2968b948257425c935841c8227086c05e849f0d1e044c20e826d07a21b1c549835c8227) (ReplayFast.packedGroup 6 0x204c02481fb022a13c441290e683f713cc2834115a2da43347d79169057a2fd2085c8250151022e045801b07d503ae02f84d309aa4f6c075408b804e008408f808b09de441443188a505f60bfc0c4917f222640b427a857b112e2fea045c4d3023e008404593db015220945a8408b89a6135402f808b01d7008400d8095017e204c0108645043608348b5408b80be008427782388043008408580eb011630f40fd81151c19042e1a480eb804203ac13086450092009c08f810b27520bfc27887d50fae218c035879d09a613542778063049a079c02293db0ece12d48ec8ff30a3a086c279817101c25c64409959f06da0d2c11241e7a7b64812085c0eb04c2008408581e726aa0c54155811f004e33a418980910aea09eca0c9105114a1ef48a2818709ea588c2da84eb225614d49fe84aa84f703ac085802109a64f6c25541e781d6042c277913e821719140f38021062a0aac13e8e6104c2047c075810b1102168426984d5051e1d9c82493f31f99042e3228315055600840f3827d03de024c022801b1cc2223c130811f01d62cc4085881117760b04a3388631a8e309a0f3c021183e0a32010c0a904f603ac01082610512079c1818313823e408c0af81890aae1684b488fa6860707ec13d80eb00420a240f38049229a27347d382072cd6448213dc0eb004209ec144c135015109ee0f3834f227d09de06e91b483cf098401080eb062a0aac0fd81e705120c0c13d8f8b2ce2398413b427b8606006c045802103f6079c1448137062a0aac0498261023e03ac7bd827b28ce137c2b8856f04b606aca1b85e90bde4f9c523818919590c0e0f383150556006c2ba827b058753fc085829381a226f213dc01b011600840fd81e7051204dc18a82ab0126098408f80eb0c8a09ec30882c70d1a1a2c73d889703e61d3c1de82c110c60a4c17a850104d10b061478bbb28cd0a4e43182f50c950a3e26a91d284f7009c02491b704b613d44a587f928aa212ca3184b320fe134c13d975728310a26130811f01d6009c3b384d3114a061c0c4895120d60b1c7c58cf884ef519c7f6855720cd042e085969884b701247e291b728ce3fb4103910083cf0984010811f011603ac00d864504b604dc13b81e710fa0a34308868d051e32ec450834714b629643b2864714bd079e13b82c3062a0aac1308021023e022c075864507d20a241468b3905ea079c431428d836203aa144c4f309ae567c160828d29c509de00d808b04b604dc0fd82610042047c075864513fa261c14984f309ae567c1448277240a0a46148906a852703ac00d89fd04c2008408f808b026e261c32281e709de218c49b8ad90c920a3c52c4289862a0aac27984d70582003c266828f03c909ee7e7820721cd096e18a82ab04c2008408f80eb004e006c021825b04f60a2426984ef1a8a2292144c01b062a0aac021825b04f60b0c01081fb0126098408f80eb0c8a12d425b86d10a4a5bfc723828906061a341a3829328de057c0bc8caa86071b44b7f937b0bb64b2417a81e110c50a2604984f31362567c3a78c0f259214f435e833f2e31096e0fd83150556024c1308021023e03ac013801b04b638fca33828909a613bc452818920be32ac82d861105b650da144c645008600840fd825b051203ac00d8e3f0126009c13084b5096e1b44b7f8293236e4a7c9bd85db273e0a5c97b87c90f9a48c43ce946b045e412a144c3150556024c27984d713622e5c367959f096e0f8428786d122ba14f43a786db0d7a0d2cb8c425b83f603ac064825b09de4814a1b84ad0ed9096e32283150556010c01081fb0582024c0758095003612d425b86d10a4a5bfc18185e905260a2412d972085271a3402184b7062a0aac075802704c2519c14984ef1a2a0b6c8e4430383ca03aa160c09309e6135c4d88b970d9e567c25b83e10a1e1b44189429389aa03d4594427b85860324a80827b22120fa4272857d06061d243f48293075a52ca148c5cd061d097616182908117017c04580208467086c13e84d7136206a429a8c390655022e0fd80bb04ba03ac13084dd037a2a6c0458047022e0794b81896f241a08cc7f9425f84ba335c04580370582261412f8a3e804300841a4c0eb03f61c6407584ef10924812151c96b11fd008601080eb04c202a401783491b8a50f49f682a309e206243dc8e0d1b3e1f444e6809702e236421a4c0bb015203ac130801b0c8a25bc670889309ba0f7cb8185e5107a13c41a4868d13061384a1684cf177651941ab4349a29a0d24906423382e250e2010c09300421844163868d1f16283439b8233231e1d3c61e85751b5508ce0108f8b1cf61a2c0758261109237ac7088e091bbe01440c8823318a50086322801b01d60984054802108420672010c3550aea0084b0389510192327cb5286a322b2188c02193f880430d540ce80bb0072338426e97030cb600842ed8bbb00a61bdc02383572872046c23643579fd646d408d80dc86ab0d544b7819c86ab0d546c88d9f019a37aa1aac0bb11261374b81883d110206ac4dd89bf0a962702066c1712881008616183e92b7253fcaca844500420334a2e83030e561cd414988a7035d0d3e27780ea86930644a1e434785ba18fa1a2c4ef23990a36149925b05190d0626b8b97146212da19dc4d709e61b3c0498b9707c21fe4a4f426181d60254043801b04c2)))) (q (q (ReplayFast.packedGroup 6 0x38dc7699431006206a20edc0051ad106763228021013a067444981bd13aa14740ed822524a602a43ea802f055e1f2c92b80972b8205c45dd815f1f4e09b47c142258ea63f340b881a923a5076e0ce88930a3a00847db802d02e246240d4c11b153d067600d8021013a001405f940b033a09ec12b85c7032239ac27787d50fb208a43e5896b10d232bc0d480a927b617cc0a29355169a134c33d948d15b906a601782af012e05c45458d88833b00840ed409d94e206a40ce84dd013a0bec010801b0c8a13c427781d503fa48146a782be83fb137440f84f50072196c226884b2c9e0c3436c82ed123d075614684208353067404e864513aa06a407184f103aa494c3ec896b241a23fc7f941d5a3aa3f3c0c88e6b02e20f620d4c19d0c8a275404e85cd09de3b4c73581a90fb214cc4b58e2f02ea5c6a0cec00503aa0674071409d804206b467e801b0c8a0274071822509ea07f426e881f09d6113414682bd057f5c641548690857b00845fd428d87be0b12112c09d01c6008432281fd13aa3edc08d81711b160144a1c84f1231507f600280211366357a07ad66106220e941ca8138809b03d40fe822500990a269d880c906e62aaa112c289044a042c4a38228851313d41449591015e338426e970085132bf49d8803b011e001432282390442095c132949b04fb00146f580a907763712132c4f5168a184430c848305b657a212bc005187908e604784f5168a00ec1408b97136217a461d89d6844b4ec4322808b128e1734002827b0f7606a42998dd8811713cc26b89b10d9e1fcc025404d83fa03d40458005009a06f4a0d8e00809b2bf407182fb00361914112896f19c2137402685e904724b8c8e580a904ae482211cc01b04ca171c0c88e6b015250f43ea87d9005e0abc3e5896b10d2025c657815f1516411c89481fb2339089607182fb000a008400d8645017e089411c827d27a6380213ec043044200142b2876709a609ec2e381911cd652343ec8c3112d65a546578dd884f700147044257855e11e416a408b83fa022c07a41a9832230947354195812618443a7408b8b9a0bec010801b0c8a065404581bd061a02fc4fb41958c8a006c17d858304ae01344498ce10bd202a40ca84ef1d5231b46358eb505fa494c88487d50fb2394492b88692b82562474481a91da5065617d82570b9a11c43dd817b28d213bc6368c6b1da639440489724809b224c29284dd19c2010c279890700ae2754acf86cf0d4a487402681b9032a2392130c4ef1ac5095e00284ef1ad108e602184f309ae2e5c4d888f52b3e1b3c25b852507c2039c02693a4844b268445a41fd83fa251c0fe8225012a03ac114c0051c0108964a3820d800a237a0fec1fd01c613c4106896f240908360028e0c83fb13b42778eda83f703241f4940704ae0eb41d3874883ab00145a74115861a083c1d840f581ea251c065410b812a24d207ac09d019600844b79180819700840028dd2813b00842778e9a8117184416680cb03de504c27a8d23045101be27a924c807b581c4a8944f01920fbc35189d0800b022c00282cb0b06006c322803d00de02740ea80f1198a3a3204ec03d013a01bc002801b0c8a03d42fd940d015103d60788cc7198a012a078c4d52145027604580050596006c27690b480df0014010801b2125012e01f808f050213cc26b8b971362567c29283e1009a14f201ec00501160ce2002c11f0042012c07a80f10216209457f80a9013a4f6c172806f000a00f42818d3918063f8a085c0f501e2503401080f501e2012c04580eb2302017c0108cfd023e006c32285cd0216047cb6c85cd00424ec48af817b28ce0afc0c381fa81e303d4025811f0116008407180f126d620943ec896b160602a463689710b3a3aa207ac04b004219140fe8115007a03d417d936b0fb620a4002894d240a4acc084d5a7235d00169b587d70f3a506400287d912d61f5492b8b03142a4924ad38cb7224103d601e8021230200f408f805f003619142e68109026e0b1418080211f6e45ac01480f48213047cb6c85cd0042569c084915e83f740c4a639188834f577c8db410b826e3a341808021015245ac01580f4821305eca3382bf030e13b456340f18116008474d404b823e008432284d309aa012c9ed80f1011e00fca869281015217a44128cfd22d613cc4d8959f13ae143c1f08b450a7903c608f808b0042042c74d404b81160454078804b021103c608a81fb09aa017c32281fd034e0b140788aec834f4dac3ed882905f6134c01086452b4e069c0f3894d256646ba0d3d5a726d61f644b584d5023e19142e68b03061e467c81f84f3034e086a0fec08b14e107ee26a811f011600843228e9b22d600f427982c5043646040d385cd061e40c208ac11f011603ac085802118b903ae2c189348117022c08a80eb012a021c010801b03fa506c84981d595fe3e52075c095022a03ac04341158116009c08f8115283244143de886305fe0bec02f80210036025405f81d5041a135c9ed81fa841b00848c48e7b2c46443a0fdc05f04ce204c4d289ce83ab008404a81d509ae4624b118d8a83ab008400d80bf1026462208ac08b00be008400d8095017e134c409811f0ece04549ed80a9104a46244218fb6822b134c3b3805f0042006c04a80bf1026135408f8645022a075410d916a822b1d9c02f8095017e) (q (ReplayFast.packedGroup 6 0x40c2b7894b04de338444984dd0da21484b8c80e724e250fc46991c711c216d2137c90709b60b241b494e126fe195c46988e12b79040e081948d0415040e0d884f702360eb467084dd1126147429083b10356548c36886f1107a00e41dd844d0cb6176c1378103012610fc484410389ba548c4498ce10da21bc401c84f709d6264c547806d0206034c011426f862a09bc14f82ed101d0eee0d585210a3a17b40d4869f0d5606144408908876302442ba84eb0c2a11340d4948d09e2319c634935e83530ebc01681710352345c68c935e875f317c630935e875b13dc483897d09b61b842fe87f31126061495188d2874f13b46c6439b9b8e37b455f8db683a311c438d81d08593241c328836884af13dc122c4db12fa43bc1f9947b19ed06c612b81b1048300148c941b18592095c0d88245035a5384309883909fa15bc67e824116020614ab3945507264cec365897905d71a0c37a918711ae533a120c4fd0ade090442b424583620b24122823504ae1d9c9d084d31271091612b81b107360bac0d58137048a0db46e8902f2cf63ed21b6c5c7032229a2175c257073606c427b82c906da15d44ae81ad19fa457ca0882eb26aa09d464a8c2d0ed633ea13ac57509d6184c4ae818504ea42021b6c1ad09ee15d427586132b4e0db41d384d32a1a4dec94043a78f8e11da1cdc94703610e4ead394630b2d06c612b81b11d35095e0a18256871736e4b3d901884af095c0d88380870f02444a8944f00de215c13c81a507da340c4534381800a3b721bac0b52bcd0bc627b857512a2327c0d783ad0625095e0a182568577047c4c44257906e0b2412b969104ae0b249d082bb0362043216acd67291a358a010c52909ee15d401042bb85925c1c12bc1b11db6095c26984f705a9095e0d8835d026e0b2434382570576135cb8c81ab0a2e299a15dc1b105920aec178435d8236047c6ab42f19ac63924a368e2e85770aeca468d671c9e51b471a42bbac461ef46b4956f1c6d095e12b82bb1d6a13dc343889c857702442ba84bd021a014427b84eb0c2a25743438a97044649c45019623248a1ef43a0933b07724d5425d82f1004a1c4c96f82bb1ab5095e343835d04ae0db6b5284f7012215d4275861309ae1b3c0c28cd1172e12ccadf80451609095e6b182571c5e047c58c8eb286bb1a1c25e810d04af5a9412b4355860a185c9648ee710350b26164835523010d6e27b8ae085930d54164419389ee00fc14084d70d9e2e5c58286d126f6522445585d7032639f459f4359807e0a0437f8b96851b0a34a5b4357a86a498a056d7372aca02b21aac14306aa06c476d42558b9a35ac08f83471ca6024471c865300021f0c76a896b109e01bc91e8255030e14c42e04355828606c41a7c4ed1d950d2e8b0975109ca214c3ee85b8869300ac0148e28868f06240b1871f0396000c54c87fe868b53746b1853311050cfe037813b10da559a19cc5cd000a3b5c6b681912ea6551429889b11d710c0e27e857b290a2ac2166c171035106c634984f1036220dc16641b189e206c418181e31c1a096e0c49382836306c418184f103c60c7c34382ab1c1a13dc01394190f7a096cb1182572095096e01394190f7a2134918811f220a47546a4906727de498ca8880910c2a184c0c38531030a25444088b9510e6096a18fc0051c26477408f8027220a5064ba79210862715d404886e910ad0c0e27984f109ae0b3416ac6870a090b360029214858b0d14a468a3a857f13bc905428d9126149426e8ce1007213dc4be80570d9e35cc73e83f3043a0222144c0bb2e0509f600285c7291a41346f7811f146909ee002827789de480212bc09125fe2a5c938424582360c7c6c24229800a481a0edcfef04ee440a09dd5d5189d04b6711811b1b29038e09d84f709ae4e4c09686cf0a4a11f201ec0430a52188401e94d0816f134c3b38aec810f136402b84fb099622a42879488804318844ae94d08037091c1d740058036008405b82cb012a021c0de80048037006c01087df016f02dc4a38005803600140108da8816f0084002801b010e02dc27781bd1ab102de00d802109de02da065c58302f21c12055c4710ea1027627a8288809b4a446584021809a008400d8645013a025401f81db019625dcac880af19c2224c26e81bd05ce0b4c05585e50bde03ac186852f0a1e038c17d89f313ea27e425f84ce81c7008449d80a88197027400280cb07223802065c01b026e027401086450b06173406582fb01c6046c106800104f613d4114928109a6091451c830d150908a601f808f0442095c2f994910e4209f2000c51f02ea046c86a80010351083601f82811d1a2e5c2f7820c83b7013404e894703b50836358852e83b7013404e820d072208a20cec6af26f5038e0028d90813b02740ce84f5051a038c2c182bf03b613740de8b0b103e02a444b8eb507763a220edc1db051b02740ce84f5057e0b1426e81bd103e225c146925301521f5401782af0f96495c04b95c102e23e9a146c19d09ea027416284dd103e225c14681bd057e3f340b880a9247644aa162c01b004200146c88137017e046c160c171130d0afe04e8021033a13d40d680cb19c2137440f84eb057b189cb8c428d813a006c010819d0c8a0a341ef8b0a851b135c112c4f5017e141a0cec09d00360674071858303b6224c0de851d0152) (ReplayFast.packedGroup 6 0xc3e0648437085a03cc45f87e884af0324048804316f60deca7785ed03e25afc115415b849e21e4b9e40d385de084c4ee404783620c5402380d304ae0bac4a3813702b60cbc1258d931fca3f3c2e6830f1f0a52147d4880527563e843ec95a712d62c42197c3a7023e0cbc2e68fe2865f0c5419782671f8229aa197ca571fc6569c51442eb807e023c27b856f128e252c09b82ea84af034c023894704ae0cbc7f68d931fca519c4a9817b1f9e46dcad38358865f095c0698047128e0d6c1d8832f09da3f82197c92f0fae20c4aa9832e876336346c789531b110d6e12b80d30362011c4a38137007e023c27b84d705022e5c36895d50a5e4dec288850f21ca13ac264865f074e047c1ad81ab1986299417b8fa686b7569c28985112a7a5914a2b425781a606c40238947026e0c540d481ab04ae3fb4125836c84af0ec41dd825709a654341ad811f09aa0db47e5435b907a363c5b68d8884af095c08f83bd0ba20d6a1decff1291a3f4a1ddd52309a6095c08f836d1fd50ec626b9523076217446c8811f110229a21d8cff11b2e171c0c8811f14d10d6e33b8300865f13b47e440d3808e034c7f942579b1e52346c440ed81225d22069c04709e238da043c4dd2a46224c2908ce10da213dc18a86cf12fa115c3f9853d2546021c41a844e814b13dc59940478236011c05285cd02ea251c09b8a56814b02940699204808f029402380d3023606c418a80ed02ea09540ba8ce111261374368881f2a4614bc872850f12fa095cb02915523be574c77142578ff648c42778eb727563a2a076c3151d9a05c40768255826e02fc4c340ed9a76338444984dd2baa04fc40f89d721ca25f407640a5808e034c08d81b1014a251c09b832f02b613f408d825504ae174470391d1005259ec26a822f2e1a418a12bcaed060219dc904425582b61a0c5768e01239655bc9cc975082b700fc26b8281172e548c368852f0a1e49ac54740a5808e034c0d88315014a02fc09b94310236261a084c4f11d950296670889309ba1b4440f95230a5e4394287897d09da02940b880772a7a3a1458a8eb0814b046c05284f11d09029614f82f7014a2f9c4138f4a814b13c4768404781a60294084815b241a00040238e03134e47320adc1b1062a02fc10081e3058a095476641098362034c052835b19c2224c368852f0a22143c872897d01da05d40008ed523aa574c8a340eda2823b3412b91cc814b034c08d81b101da04dc0ad84f702120ec4052832f8b9a05d452b40a5a39237fc02884d52cf655bc82d87c50f7a20a4918884d2d7a0294261913d05ea17e430b8acf18aa199c23882b521ee19bc19743b189ee00fc04784d705022e5c368852f0a22143c27584c90ca21412084c1b101a603b409b815b0002011c5768102808f000401f811b09ae0a045cb86d12baa14bc2fb850f24ce011ca1c81730211056e08d8315017e056c10585cd132d082e2788ec8840313dc9f4415b8236171c4cb4103a91a472a076c35b01a6046c0d88ce111261b4429785110a26143c08180ed00ee06ac1008a4681db439426e811b062a024402a815b01da0bdc5408a830a962a120add32d08f6056a081c0d311263384368852f0a1e25f408180770416046c2e3819100020d5c1c9c4f11d61040e568889319c21b4429785130d6257541b0877a81db13c474440d389ee034c09b81b1062a040c04780ed0ade252c01f82eb83520b0493892452ace0b26365808f29c2184c41c856f072625e417587408583039c543822081db06c418a81a901d909be4408a4681db06ac08d80ed0356419408d836c835300fc04784f70aea5a9404d895d09d6184c42b81850dc61b741d58503151d040e27b80d3026e046c0d88315017e22b4081856f108e226ca70895d132e19542e8898d05ee4542081c0d303620c5405f81370236040c0d588811311040e08d857521ca040c1608e88820722b427b857509d60bdc4c686550a15034e4a384f7023606c418a80d30ade25744a58ce11126137429385212a465c6437880e724e2040c1d6875f26be0bb410789271256158c4924103859209ba069c0d3023606c408181a907623b6c066906a8763046c75b91d5209605c43f641a989ba224c67084f7023602442ba895d09d611340fc81a900a20ec4a1c81711db50ec676a8c1b04af05c4ae94103912633844be842104ae4a8c51b81ab1a362322069c9470206134ca9184f7023606c418a80d30ade5c644ae894b01ce0b2467088930072110c2909271075a1d7c9af82ed041e249c2b1892a875b15bc8be95bc8593134cb8c9523120e0b2432b94e126fe56f4470918711b2465c2b188da840313c428b418d832214cc5b040d38236040c26983ad036206340d580d31102498c3ea87ef09e239443868ed281a700e426995230886224c41e8ce109ee080404990e50352196c35e8aa10bb601b434280d32e85080601c8443107a0c544b2819107760ec40d48200877720f42e38191076206a41768b628353148428e85ed03521a7c3558184876324342a88910831b224c290851d19c2134ca9184f7023602442ba90e509d6185422681a900a2082ca1c83b102e206321d8c19128562fd43ec8edf12d658021d6c4f70362241c4be80570d9e17f43f98ce1112600e421092a3030a022412b92cd1192085c28b82b71195040e4a384f70236))) (q (ReplayFast.packedGroup 6 0x258c1bc822705e61c4a086c1e704150426086811f00be031c03c804703620c540ce8a2d0212023c181821f10721d1410b85d117fa2a3410491b70e2e40f46878d0d03122da48c38c70842f28b408f805f237608242e6920884132ff4546955525962fa42088b20821306c403c8315008e031c086805f033a28b405f80d30c2e22e4a4294e10211067610b80bf113504360638079008e06c418a819d011e0c0c12b9707041228b43a28947021a22f45fe42098d06082212bc4f7094e244c37a86830eb2548c2db85b90a2a13149b4421f811e09e210bc03b011e1a0c1048c2b15e106760638079008e06c418a819d017e226c51684a701a65214b838108833b067418a896f112613742969523145a129c10b86eb163a2c8437885631649085e26e952326fe085c226419d89ee0c549d084d72a461b3c51684a7043e0a3441c80bf11ea039c610819c843f1bbc47540d3862a034a109c315042640a210bc315290a084c17789dd042e230c5d64217842e2e942a8855d0ad22ea45d391c714e5085e03e8a730ace2eaa105c4a70dea21020cec22705e60c540ce80bf113628b4b74419d862a241c02b84db2a4628b4253819d0dd62b920ced485196504362e885cd1c0d042637589a281c72c942b18b20818f06c40238079018e042408680e3033a064c01d811f04160a448ff420b823e017c0d591b508e20c5404d820b02c209bc9438189156d082e276905a833b017c0c991b5062a04140ce41f192d62c0a0cec11f051e3f0403487c312d62c0c8fe41058076027c082857f09ca4c2c292852d250a0324047822109ee32dc3368ac526be07c4b0185e32502090c281805d19ce043c3f440e38362011c03c80c70212064c08691b508e2017c27b84d7050208040ce80e3035600ec02f809f043e2b5c265801900b2220458780f3243e2ada071c03b1856038a0c9c03b011e017c27b83150ece14a495a93a1250a532428193970b3249dc300931d2526532c2b8953b0f464d7c3328fc1170506360b08ab7250e291a086c047021200ec063811f00be01e40d885c7032224bca3387d70fb220c44b58c2b2aa6073c238810d233e064c0718b0e821b4e848cf4109818e017c03c804703620c5405f8109236a11c4100820b051e0434010818c8417031c02f82c4831b095c764410d80be06c418a80bf035604340c6818909e23c1a0c6c05f062a26e497082ba8213031c02f81b1062a02fc08f80790b8e064449787d70fb220c44b59553039e11c48db84f104023a8a063c109128e382402380c7021206744a3818d068a254c468419da7260a040ce8192831b251c2c193a1016e52346f54109818e01e402381b1062a089c179810907363822084c04712de04240c68a3b1da90636276820a821306c40238079042e224c41e896f062a031c1798227072646dc0848471031a47321c9c1b1062a01e4063822705e6011c10b8893107a25bc1d38471031a13b41c9418d831a14cc9628ba8874f0e9c4a984ef1d450e9e2788ea687370c5405f8191136a06ac96281e713ba11c422341e789ee02946f040c7818e0ec40638079008e06c4706896f09ba085c0f3810909de3b5210bc28d042e024c109410992a62512063c047008206c418a80c7011e251c65b810904420b54276834485ab13dc2948e33299619b2084c04700f2031c65b8947036213b49d08dff186e37746e080e3029e366a063c04703620c5408480bf018e0b1627782c4818f08041a280b7004206ac06382d4851b5ab4146410992de13b4084423783122d02063c237018d01e602381b100f200ecad3809f059e0e9c1cd914d023e0eea1cdc1b1008e01e4ad3803b128e30ac1cd83a7023e2bc404f82cf077613b489f43bb82b602a21d3c079074e0ec64a38e0c874f01e40238947007630ac1cd8af109da38021cdc079008e00ec04f82cf128e30acad381b103260e9c1cd811f07620eec0ad9147147a44b21ddd0e712a644021d3c3a709da0ec61dd811f0076027c16783b102b644f451e9128877718840d583bc8763569c1dd81ab07620ef601d809f128e569c18a8529256a0d64aa7931d1f822dfc221888116bd0eee9b883b1a1ee5d2c87143a7ab4e251c01d809f052e0b3c27680a9074e37046e18dbd0ece134ca464193811e4e840c943a785ee01cc9c08de90f7206449a143459bfe02dca468de682b701240ad433d85ee528c2f0407980f213bc76d84ed00f10b160d88315017e08044d5810c84b30d146b3407980f22b64765425789e20b1203cc1b1062a01e405f80470c421d9c29493a109a64bfc0d5810d046e1aea063c6b9067a367203cc047036225bc12b83b1074e3b3469e8d3b20be473403c92652ba61f548a087cb018e096487d802f012d0ec60d8804704ae13744b784f7296e015c36783a71d9a34ec82f8079097206248a082f7053a123405343a7808e25bc08442179126338436894b709ba015c41188d712fa1fcc951828d2e22085c465892b0ad2249212bc8930a4a338436884dd12de0c540489407051a0e9c12b838d290a50fc1eb8ce31a2a4c2469e42578122501c146889319c21b44064813111ae149426e804309ee14ec12b937b2e8601b45474257a80e095c39c8a9509ca19b21d3c4f70a0d040e08191fc86b727042818b7286b314ecb2f909e865f49943eb87d9106225aca988bb50391) (q (ReplayFast.packedGroup 6 0x35e02381b1062a0c3400280c701c62e3a026c0c90262501c1f481fb0fd21a840fa894908d20132039c31505da083c08a899d113e05e45dc404180a644240648091008e06c418a8073017e035c2bd838d0b4654040d29247027a16ec1bb8157008201bc30e828b0bb208aa0abc31505da083c08a89dd0636272a06bc04703620c5403995551d220c4405f805300fa45643f483e901ae038e44f84ef1771035e0028159136d01ce02991090122011c67080730af601bca80968880e7224c6708053006a501c88480c9012201f402381b1000a031c03980d700da5d0c17e8c7502f2350206bc8932546031c26e961502cd01ce4ea889319c21b4401a9407221203240488005135201b4ba182fd03f631d469095d319dd01564ce8ae515be01ec18d8aca80a701f402381b1000a014c02a80d71fce3fe47c385cd0312058c66081cb025a56444bb92bf05c23f447d580731f45035e03e805300aa011c00280d709ea038c0ab836720d9055e6b08e0481c7023c95f8ce111261b44aea845881af001402380d7023601540d5810d128e04dc52340d782ea05748304055808e001402a8047000a05a40d883150236095406b80e319c2224c26e86d114a614bc2878a550a96295a071c4f5062a05a412a88e119c2224c26e86d1103e14bc28785b481af011c0028169035604340638abc80a701f4023809100a6035ca7d95a7067d035e023800502ae014c03e804703620c54002811b01c6035c12a418fa4160adc767413b9c86482a06bc09119c2224c03786d1027614bc1f4953c80a701f402381b1000a014ca7d95a7128e04b409b80d71fce13b47fc40d7862a0c3400280d702ea0004526815f85ee452206bce05228643f402480d682b3064413b8ed68273484407bc4f11dad031e2e385cd2401014e002804700fa06c406380e302360c54029825481c72e6c0ba8ece818f001402acfe709de38ea029d40700fa014c67088930da20d84aea852f0a261dea029d4070122188c5688ce11126137401c86d106c214bc289953d00aa0fa41f381af2a564a44029821d03ed01f6063970700fa031c071804703620c5401d95dd29924a144a395a7000a06ac086815f0272056441a8437243e14a407b4139800a04e408f8e1482b311e42e88b6881c75324480944f046a59a4295837f2129031e03e8047018e13d42b7909525fe1cd4682850f07120672063c0c700fa251c09b8005008e04b40d5810d148e056407185d114d1056600287350b320db428e8fef20d24bd470540e39ffa057483940c780fa251c09b8005008e04b4ad381b1062a53ecb34813908f217440638a8d106a038a063d66900fa06c418a80c7106a174ca6b9273085a1faa063c1b1000a011c03e95a7128e04b4a7d9669027211e409b80c68273442c70a815b22ad031e18a94fb061a2f1c53f407d808e06c418a807d018e063c0d581c502b200140868999027213c476b8ee50b8e19dc1ad8766838b057c03e418fa5fe42542918735033a063c05f8691108d06762b784f51a0a0eb49f28d02831f425439a869106d1057e39a8be482b325bc05f41399dc2057c83841119dae171c5b440c780fa06c418a944f12a259a4063842f25f6425431140c780fa4424b039669289e024402381b1062a031c0379095070e187414584350bba176448396e5017e083c4ce89e5038a2772063c04703620c5403e9607061a15d464f966912a200145a5858b22b2188c10782ed02224c14063813908f207048ab82f715bd04e65d485551759031e18a830d14e629bc23c878e80fb011c0028157018e01f4237804703620c54002811b02723b8483880cd110e477490884d707be089209cc005008e031c08d807d08de06c418a813909ea15bc10b8b0103cd031e03e804703620c5400285752cd220d4ba0966701c6031c08d81579c7613c47fc40e3acd215d4b52809109ea01bc84a92ff1296341439d842f0a1e340c36b815909ae176460940c7906a15d42c183fd2bda174cadc815724e60f9c216842f085612a41e48773041e29e45318a7b14fa1adc0c7821880fb011c0d88315000a031c7708ff9023601f48388189019a477426b83df026e02fc4c48813035501f67fc811b1dc205c4b34807d08f24862063c047000a031c0ce80e3036211e402383150416085c05f84f109ea15bc580804703620c540028c731dca0c641ef889f055207f210bc4f11026134c0028e5528da5c0c6b6420b808e13c4104c0050212046c72a87ed1dad0676023800501c6031c02381b1062a001408d813909ea15bc580819d03cf02fc27881d1800a042408d8e5518e606240e487fb2462029c18c889e833b15bc27a88b91322211c40984eb026e238426d85c10d02471ca2a4139821204340e487fb09e2395462b8ed6821b06240c89068821305c40ae8e54818f011c0d8800501c6031c23c966909e23b92071c4f11c75031e02381b1062a001408d807d02e2031c05f80e3212a1cd477285d10cee1a045fc40e3808e001476b85c70322073c3fd923124c63ae42798244818f5a9418a89912a5a03d409c89f1113e56e4a7f82930c4501f618a89a314a202fca96807d02722c741e980e280f305ec2e6811b0a3e0742023c1b1062a011c03c80c70212043412b8315094e1d643738683118a116c4c084a1072e0f041e687a9033a20e448e419d862a) (ReplayFast.packedGroup 6 0x19fca9c82ab17d6595c06594671ba501e603a80350c16024427b84eb0aea508c03c91b50de6519c6ee4079806a182c04884f709d615d42be867f2a72508c1558beb24ba595c14b8dcf1d2e45fc7d9804917e901d601a82ab00e7182c27b867f2a722fac6704047869a3b2201ac005008e00d411484ed242901b6238800520c2289c19791ce809b00147028055240100d603697070069010618a830d08e2368c6e482f70ea100d60238041006a0134039806d00ea001403c807b82e6239a03cc1b1008e00d42c1804d00e60104036807508e20014096807900f63e1c0c492bb28d501ee0d88041006a01b4023804d00e601d42388005025a160c03c95b3000a41b203cc0051882384c6d18d950312058406181c90ffa1fec0358147246259f46e49265071608cc6f74075800a378c821967b2e0e3f1a036c073009a00d4020804703620c5400281ab021a01b42388075250a01e408f8055031a41a203cc0051b4608dc705407580da011c0398005021a06ac026812d026e0db447b8a4680db00140238073021a01340208de3236a01b42e3954527424682039c04d006a023c020804703620c54002857500e6425413c8079025a04dc03a847100f629440b98ff480f74bfc27a89130f361e942d9971909ae340a03cd6a50d46117a03ac005237101ce02680350082011c0d88315000a08d4096813700da11c403981731fde01546ca407394a2244c9628cf71ef2295c52a83dd0a9a2972036c005009a011c01a80411bc63f1c8da89a707124682026c947006b011c0028035009a0afc01a84f1009b011c026403583620c5401a80bf008e01b4039881309a613c426b831e80e701b40238041006a5d340bb800509e24844a338e1280db011c1c04055823e171c0c8892f2866073a01ac047000a00d402682bf008e00d4278804d800a013201ac96f00e600d4020804703620c54002807917822dc4ba6847100aa01b47fc90710236062452386f514a101b60d88047008200d403984f100f1015697f856f09ea0c5407a84e900aa23844d1821311d60bcc2da807500da07bc43f833b238d01e62b784f5129600147568e3b08e20742039c0350082011c0d8807309e2001472a8ead046e3b5a039c005236e41c411b921080a700141048e3a806b010402381b1000a00d4029807300f20afc00284f100f33b847678ead0b9a1c6c15a817b00f201ec2c6407982f611c442f8861107e200c2128e5b2b0901ce0398ee11d9e3ab403c8e3a80a700d427a804100a63784a0386a280a706c40208005008e014c01a807d17820244037857b09ea2dc40408ff91aaa46dc08d802d08e2025c3e7896b0392061cade85b50e12338444985d913ad02060028041008e06c4029803509e201f627a857b129602440378c7300fa1a8c6f0407d98e638ec08d807d0ba23b941ef84dd0552113203ecee11d5a0ad4639831514ee0c641774035808e001401a804d00e713c415f403580a601040238073006a03244a8858b117603cc311810f27ee4c5415280830a020222039c047000a01cc77092110b8e0212039c047000a01cc2e380f680e713c402080470362001471d8ead1dae05cc05183df1d71014e039805280f714744494073808e01ca029c041008e00140298129027615d4a27858b193e501c351886b2129014e020804703620c5400280f509d2014c69f818f23661bcc238805505e6338444984dd0bda04fc4eb961501c9014e0d88315008213a402380f5012200142ba807d00ea01b403d887500a613d44a58081013e13c490a409f89ea00147708ead08e20ad45c58787113d02062ba84f512960244037887505de0bcc143843900460f140688b470dda1b44b84405383620c5402084e9008e00145688081010a171c0294085800a01040238b71036213c48db921107be028c8ee4081800a3ab476b84710322044203ec0910082011c0d8800500fa5c0c2e3831509d246d49088471056a277406982f3010a07bc01b965f0872283c1e9854d142501f60d88315008213a402380f500fa27dc4098a1101020c6c4e9407d808e001456889c1032204e2029c4f12421010602381b1000a01f4029804101ae569c01d8947013e0b3c08a80e30b9a03bc0b18a57023e33d2077c0051b46047c07740e3800a381408f80e2822b011c0d880d700a600ec04f82cf128e569c020807d000a045caaa83c701c6173413880ef9b4640640ad902681c7381487e815b22850136026813a81af011c03e8005027601ce2778005009b13b4770404180a601f402381b1062a001404880c922120104ad394fb0076251c04f830d061e01340798377087a10c4a2d838d0fd2031ca6c85ad04c626c42408073177e19743d58bb912a6484a039ca4316ed013602980410076251ca7d91090122011c748804d071a01bc30e828b0bb20a04077404d83620c540208053250a569c4a38e91079e555401d809f061e011ca7d830d00fa00140639159009a01cc17b90c91b924524127819116b501ce5b381b717a501365908afb06362b4a020c053019201f402381b1062a0104a77804d017e01cca8083e909ca1fa406b8949052a07ec00a93fe81af11a456483a906210136029804129de032403e804703620c54002803527fe03cc026830d05da083c06b838d0856038c09d8179113e29bc0e08b8a81c7292c57281c715d5))))) (q (q (q (ReplayFast.packedGroup 6 0x19fca9c856109d6533419981dd022316ac54e410f89ee19fc305840b25c6226c3ac84d7017e198c301833324b901e633f860b161601e467084dd1126143c2418a0511da425c077c8f10aa223ea023c0010356030c03b8035008e04dc0648a470236047c1ae84ef1b19035e305867f0c761eb43d483cd193503260c481910a2e13bc82d40c3806a182c27b867f2a72000430f8069026e034c2e580c30ade5b1c040884724c2135c05f8315285a4e8c1558c2f212a4bfc0ff87270a4212b41d686b324ba1d84b6f9549068617fc97c8973267e0322061c035000201a406981370356035c04284f70cfe182c2e580ef0e4e027407a810324ba030c22741038f462f2ca7340f589ae0d8a04ec4f70c1613ac04e85710b1e14ec54e40ef862a0aac30584f70cfe54e4a74863b141a17a42f7837d251a13ac2cb84ad246e55240dd87712e65035e00081ab006a13dc33f860b08461cf405f863b11ea1e8c5e58881116208b2069caef0e6254d2064cb99237605843c440c38cfe094419881dc813b13dc33f860b09d608442c7961f06c501a601a804789ba0d8a01ec7a3070a08441d192a6800300d4023803d007e5aa4000937106e650342d28947013a00140698241009a290c03980ed023e0014061806900561f0c0f890e080e700146f789531c15000601a803d007e5aa40238005019201cc09b812d116e0834000857b09ea225c06b80ed01c603d40778ff481ef11c414d87e081df0014ab787bd01de48c48d093ab224903d6002915f1f7203bcab740e3861a00148c291b301c6450c5dc82e5047d035e1868d951c0a375c6e4817505ee2932000c00501ae0904076804d00023fbc4a98fd080030004ab780ef2369013600291b308e20132077c5cd0a3e05d43df87c310b601ac4b5858d01c2105c98b40e589ba02bc44540c9806a00f401f96a9008e02440028575116e01cca068c2f128204dc096838901ca34d407680c9018503b626a91da81cb36546f18a4f1b71035e0028d951c16000470240c9941601ba061c049000a441496f918d10f24522039c947007b011c04f803d006a01cc73d89cc80e700f42bd8005008e01cc01a8091026e04b4037966b07023544051c4f5129639eca5f80c928aa0e3c3bf863107721c4a040c8132e321a3405f403d800a011c0398035007a028c06180d304f60204a468953016d034e02184f309ae4e4c36789b1096e14943f987108187011c039803d014600140968b9b01860204028943904ed030e023803d006a26c43f984d709e61b3c4d88341001e133406184e50afa51c43da907f0752575430240c389e6135c4d88341001e13341f986cf01221d3c306969b07520e8c29e81af0d361dea051c00506723b3a01ec03501ae028ca0d803c8147035c02380730702001401a8137025a028c00280c301a6310cb8e8d4a81af0e841ce81af2899034e06180510aea001404880c92cd600145b894391c163fbc065d103040e46d2064d3550be64ee49ed8b4d0cf652fc5b884eb0a02261a061c00523b5028e01a804700e6135c9ed80ed0c1e13cc3678575032a00140968137070226c43f994bf096a3b14259800f03b61dfca37862f099a064429c8a630dca5a6a039c073008e027e1c08083800a05b2040c4ef239d01ce01a809100e6338426e82bd00dd01ce01a8047000a01cc0de889313aa25bc28e920f00fb00140c8807d24c63fd415187d880fb00147e88753059901ce1c08047812200d4305867f09ee54e4275857d0aea011c1fe807317da00fc5f7805500ea12ec5cb82210e2101d62f387810a5d0156305809109ee13ac2bf94230cfe03241b98ce700a901ce03a84ef006a508c305809109ee13ac2bf857d0aea01d4023817b00e601f42e6867f2a72359c6338beb0c761c540408e2d1d664fbc3de8859045e16340129376810319fc305863b09ae41fc04f85e680fb00d4a3384ef000209646ab84d7013d01ce03984ef18d501d602383fd006a182c04884f709d615d42be857f2846020c8fe80350b8e06440408075013e1fec379971b28ce363203ac67f246220bc05385a905ea1d2c0ee4047806a182c04884f709d615fca11867f00ea032402393b106e600ec6738bef00ab1fa40c189d0808f01d401a860b012213dc275857d0afe19fca9c9423008e010c051809f09a6135c1108beb0c7601548da807d01090156277948d1d46358c03e873300aa1c7474940a3a80e01ca023c075006a182c04884f709d615d42be857f284619fc041809f09a6135c0408345008e472401388e92831027e30584f70cfe54e491a9721017e0c54155408189a6135c04080468107182c04884f709d615d469b807280fb182c27b867f2a72228416e9657042253a4365949480eb00d430584f70cfe54e4a11808300ea00fcb5491b512a600047de8c9717d60a0203ac07d00ea0c5401a8085817e58b2041c0350c16024427b84eb0aea020c01f96a9235d020e03e8075062a00d4305809109ee13ac2ba94230cfe02fc28484d30402040a040d48d1bce047c013910480fb00d4305809109ee13ac2ba857d00f3338444985ef0a5d01d601a807515aa22dc8af407580ea00d4305809109ee13ac2ba942300f201f48da86f328ce00046c3407d806a182c04884f709d615f433f9539284601f41558beb2cae0c5a03ec0350c16024427b84eb0afa) (ReplayFast.packedGroup 6 0x18042e2803d0a0603bc7e0826713a503be2b8804526aa17b4978928d075e30746254077821e046c08b85c501de00a408e89a700ed046eb5280c6822f3aec60e8e56821f311c4d38c6080e70aac62c91951d26031c2e28e771c89013e00084f7019e1a0c027807304ce043c95a852900862f94aa794cb06b21e8c3328bcd1705043e4d5864f06923f04650854280e70eac4d58001008a125c177826b018e1ad43278073183a1d72086c00101e235a476584d709ee1b3c02493a12a46141407380c7021e3a6c71b8edf1ca200a408e85c52956065c3eb87d90f3a21a403185a71f821544086410f89ee135c367850501ce031ca9193a1021e099c1a48bcd217a2df40cb85c51cad043e07384d72a4613dc3678045261a17b45cb8521030a005c4af8961099a132c2e285670cb239f48ca86691501043626b952309ee0114986812b0bda2e5c4ba818481e313dcaf140ef9c5e39dc71240cfac520002063c0910147215c9f586130309027e7e0894280ef25b472440739d663a8c740814f1c9100d63438a74800300140008035216d012e15881e910ce24cca414035800213dc02580350c1619fc03988b717de02a46d490930056093c02480f5214603c42064035800242d4000803500ed022e34184f70eb20d2a03bc4ed215d01ce01a800100e5012e01a800100962fb4039d0af09de398a025c94700e501061699590806b00d40008005216d00d60208035009601b6942803b15e202bc615404b8082023c01a96c706ea0baa01ac041007e012c02f803500ee30ac0644035809601040478001006a1d9c95a8529250a08d4269900909ee5cdc9d085030c0239fc94994cb0b32064c39a803c806b0004025805f026e010404581a900da03c485980012012012401a93410fa621ea036c4f709ae1b3c662806c8117050c020404b80820004025406d89ee00fc04784d705022e5ca91926b0a42061454785db1209012e4a38da88083000400290b70002012c020806d017e58b449f406d80960004036808b009a135c85183072e0e3e52045c04100960004036802709ee1a1c039860b066e108c9f590b30152313484e9009057201a2039c041000224fa036c0011b5101a6ab593c480a7045c28e855b0825013640997190d0e02fa025c001008213741b1893e808f1b9c93d40418002398a01ac0011f2630747c64001800a00d4000804700d2014c051809f009a166c27a906d031201b42e681630082047c1a3835709a603b41508d510095010645b93b1011e2bf40028c411886010411c826480db22dc9d880051a7e35048c291b300960584036404d800a22dc9d8808b018e09040268073023e03b41a3906912a6413204fc069013e028e0238035256a14a405194c90c721662051c0470a524bfc023800100d2014c01a941b0ece134c9d080a3000a043413e91031c1600bcb1b40a380d20e02029c94700a6027c034c047000200d4305867f09ee54e403480a32c5a0d8c57e804309ae033c2b785770af24bc4a3786b30c7603bc9d8973714721d0c12b840b0eb2091c3d790d7061503be33f860b0c7613dca9c80bf021e595c34c40cf806a011c57e962d014601a433f860b29be023c05f810f019e497495a863b06664b040ee40cf806a58b403480a329be023c05f83150556011c00e836309ae2bf430584f70cfe54e42f484ad0f4e1d7ca37851b019e03bc958930e81df00d403480a3011e043c1b184d70b9619fc000897301de062483740ef80e24be44878911238e156448540a380d200d430584f70cfe54e402380010146023c01d93b109d633b4455836309ae0884b91870b0b020bf43b640e384864a9a051c069006a13dc33f860b008e58b41b180bf09ae0c5415580c90146228416e811b24b903261b184d715fa182c27b867f2a724ad429485e9251a16443988102814700d41b184d3000206ac03480c90dd62af42e385cd20b637fc12d8ec88107070c0ee407d922e255c191892280f723bc478854711f5019600b801d01de0192029c96f008d01066eb80411bc5011e0238001006a0014029803f0b4a5aa44a0807b00fa251c09b812d01c6173452b407b80f64cc203ec03500a600fc0478047000200140418137025a01f416084f50ade2c0420384ea8107251c029c005008e00040518053010604c2084c4ef1fcd028e084932080a700140238053025a04dc01a80010272231c18a82ab00fa13d42b79095070213ac39e80a280fb06ac0868a4680a700d40238001000a338426e81bd11260f7cacc813b00a604a403e413ba12a18ccb8c407d8a3a011c000800503560434029883d15722b0403e8abb097e475a09cc047000a04b412a4131800a395471d83671d9d04a6084931e808f00d4023811500ed046e08194e8822b00fc5f6860b09ee023c275867f2a7215bc03c9567172e4bc430d4077807e25045f6813717de182c27b808f09d619fc03b82110b96177c263811500f22a7208ac5cb0c1613dc04784eb0cfe15cc04e863b01ea00f203bd41117da04dc30584f7011e13ac33f80d300f201dc31c956680ef00fc5cb89412d5222dc27b867f0c1618ec2f780770187235c1cb8bf280f3144403a4077807e2e5c3d88a9d12261502023c0350002030c03b804700f204dc08785cb023602142e581152c59046e33f860b00ea143c5cc8482822b0c54155860b09ee)) (q (ReplayFast.packedGroup 6 0x13c476e401b8002008408b802109ee19fc3058001003642641b184d70b96008c049803d0c7617bc06140238042006c27b80010b960d8c26b84d32c5a02e484c867f0c16008c361810f0f2e1ccc39888d70c7a114c0f586032e4603f41cc82f524ba1ab414b853f004a16dc0c38035009202843ea87d70f961e740298fc12dce250c737405393ce4e74749403584c2379a012c021003613dc00085cb213258b405c80230f2e07ac33f836309ae182c301925d052e091c36188d707320174b9186ad1dce114c17a84d301fa1cc4087863d170e1ccc1ee84eb115627ac03a84bb004a00d4029805b014e061c0ef405b8faa1f5c3e5879d012e1ecc024809e80a7358c7e08542806b0084000801b2c5a19fc305836309a613dc2e5879701fa1cc484c810f0c7a1ccc26b80b92a66457c32790cd1b96081c7d740238c1613dc27585cb06c6135c33f953929d218ec06b85ef09621d5446b822107320e5ca37805d254e1464011866704fe2fc200dc0210002016c03b80350036004433f84f7213258b41b180b900a612ec92e84e7003a508c30584d700e601c49cd843b087a25cc03d852506de03ca03dc075042a143c07740538be618e4256826700a624640ec807d12e64652038c4e70b9e024ca11836309ae58b405c84f7213219fc3059539266a4bfcb838521095a0eb492e82e9028a2d4c330807b238e01c429f84a303bd01ee27385b501de075c0e98973119a46548dd878902d619a200dc3632c5a02e403d925d0c16538427b84eb0cfe135c0399099013a01e4257939b044207b421d843d04ce006c1d28d0319c9006ea9c80c503be0f542d781a100350316a9c80e9024e04bc93a8daf179d02761b1962d017201ec92e860b29c2120c27b84eb2846135c84c867f26c24ee413380c50d322244b9185ab02222e0c0ec97390f1602747e08e10818b13dc84c962d0172099ca11867f08760b4406396dd2aae33945c1830b2e7202747e0817f063902768ca82310f1501ee26b867f0c1613dca9c84b10cf901ce35387012e4500d6010807709ee19fc1b184d700b6182c08184d3000258b405c909900e6024c0088091021a12ec4b9883d232a03bc01a816f03da047c76f403581221cf495a91bb142e00d2039c02100b601dc27b867f06c6135c305810324ba033c000962d017213ac381821116763b9c03d80c526c212ec54e80730026074c3038153115501ee01084f706c6135c03b867f0c1613ac1088ee71676016c081925d019e134c000962d0172426439e92b50b1e02749dc81d90efa0ba45c182950cc2107c07e91951f8237c203bc02106c6135c269805b0e6201dc0458ccc80ef016c01087310e660d8c26b8077012201ec41e8bc501df03bc479407b803a014c3b6965f00f501de02d80210e461cc4399836309ae0004b1680b909ee426433f860b2a7213ac094807700f24ccc2578581044204b417e849d091e076409593f8825b1c8c398860b09ee13ac2c08363095e4ccc288925d0e66426433f95390f5e1d6c510812b05d248fc0fa824313f649d4a8d81de825719fc30584f72a7218f4b0185eb073e09249ac815280ef008402d800109ee4264b1680b902520d8c26b860b09d62cec39893612772099c5c180772e7104a61b184d70c1613dc2758b3b0e5a1c8c399867f2a7217cc2f48639096212b43d18bcb04ce08845c18a07276e51bc5e892cb0a3210043b693f4820f13dc33f860b138d031603c939b266612bc2c0843d0372090c079810700b9016e010867f0c1613dca9c800129d218ec2f990992c5a0d8c05c84d7096212b498e87a31796016c2738053123216440ec97390f62031202dc4eb04421c2cb9383851676016c3d8407b8122224403d411f89de480c8318e072e72065c01390bc822f19fc27b87c0821f00f42e540538826014c4b3856711a9014e029855911b50436503845c81df23ec2a688f0819f19ac1df8452818f388454e407d80fa0c9c1908928818b25a43c58151232a0c9c58f407789de1f9a039c3a92dba150454e405b83b22a7201ec72d09ee19fc305879711ae114c1238bfe806b19a45d88ed88043000448d805b00ee079403b80210002016c039803d006a5c1c2b790e523b246447f98b6b229901de02d8eda80e7016c76d81e50002008401e805b20d600d48c884d709fa14140738edb00e6009cb83856f1fe6439406d811d229a056c14e82f70152025c022930d0f922e5c2f680c50a4230048db4073804200048918e0d00b713c41a784f10002008402d9707224653744d580731c6e4d043de96231d6901ce039802080b713c401097071c6e008403980012bee15bc872803509ae016c185971901ce13f44a5811d1d363a2414f82f7077601149868b970bda49c42908c0105de247a039caf9000100f627e88cf033e5b042bd950f0b7a055401e801306825172027c3db06790086010920d009e00840398077019e079427b80c6819f07848358c1d23b1031e08d96f51a3a269c64e407780423b6a039c04f00423b6c0f284d709ee1b3c9d0811b1fe64fcc835404f8042483401084f71db6013c03981e509ee0004af18c3f03c6046c60e8da080e70004af18dec809f00046bd8e0c804313c4010403d89ee031a010c4ed1da6033c00080f11ad2043476589ab09ee033c027807300ee00843b392b50a524a4c08b92cf2996) (q (ReplayFast.packedGroup 6 0x1dc000809b01af22dc760409b8002013c41b809b23da3b0c85591e52e6e33ac7ed40778002013c41b809b01ae58a403b80d9084622dc7528e831d7e397c72595e5245621ea06cc001009e01dcb14883701363b0c85590552e6e59ec7ed409b9bf222dc6b2407789ee050c9f5860b1d85016e000804f27465594761809d0002013c41b93a31bf20124ab28ec30df244dc8f680452c5242aca1587d50fde016c82a95e527e621bc8d38fdb01820dec29480fa80b7013c00093a32c52266cab28ec3106e37e46968045062a0aac27b809127d60bc4309824b030a4b5c2d0401589ee1a1c94d881b0c2e0c14605963b0126029402d92211292594c4a781850c0e00545cb405b8d0e13dc30b835500ee135ca91404f89e200162768005009e185c04994e100f9013e02d804e80fb00048f140678322019c497405b800a016c04d80d701c6032c01f82672b5e000404d8005014200fcaee80a5035609cc06c84d31bee02a4854807d23d503663b38137066a2abc5308b5501b223f2071c00500b6008c06bc0a509ee024c00083052c52105434382731d7e397c7258d6510364a243ea87ef0e1a3d8c71880432742038c95a405b800a185c049805b29c213f40008ae10201016e04d80050c3e0004a5b80f1128e3afc7578e5f00a250ac3ea87ef0202251c052896f00b638c204dc4f10135031e073889d25e1026e0028cb70195001627880048097149425a4005800a032c000804b2269013e00084ed23c5012e027809b015200ac127889515d2012a04dc94701dd013e0a18023800245da002c4ed000a5d640654005808a187c0008023000a135c26e80cb011e08848f19565011e13f4022856f2b4e4d5442a894b248a09d416484ba800b008c27e80450002141425a80e7000a023c42a91e2800b000401184fd0a0a1a1c02284b5096e17b4063866f2a46141c7418e5f017e3b1c14f82f7000a11e4a938eae8047011400080d70136008c26b84dd01d2032c04795a701e60884082804905aa013a011c4f700021414a9187670cde47a48f090a52262008c4f0409b81ae000407680cb01e6478c02284dd09ae023c11084f72b4e4d5407e809b04ea140c1d540fd800209cc94487d50fde0004854814b20a503ce26e80ef800237da076c0d709ee011430f80010a0a12dc25a95230cde039c93585ed018e03b4047894701de03cc8f090a51faa00948f440f3811e569c0c285d5094e1b7c6928cbf1a66172432e40ef9be630d40c240ed80023a0c72f8ebf1d8e008e14f802281af13dc0008223106e1a1cab2850518c63a0c72f8ebf1d7a3594269892f26aa035c3ea96f50a524ad43f78e4b0bda57949468ea50b221cac24d404f84e6413c898804f234503a600082ab1d2a0b548b940d78002397c75f8b271c61033e0008fb122ea42345938dcc8197000476040c785563a548b98cf3011e0612062c001018713bc8f1407b87f20c546198d991bb636fc03d847107b6099c0508b78814f00046fa8d991bb632d46f940a19f8237da04fc4f706250276000809989de4792039c6170cfe27fc16995392a8601ca03ec02b2aed01ee2f8968c80ef4a6c18283e504ba0e1202ad3b100765324172805480e719fc92e92fd29d101c6013805d2df1019e2e1958c80bb134c1b1405b9d7e397c3868e4a807b5d5cab74035a2f242ac8f691f9004b04640c8892f28665802011c479194500860c89524803713c46fc4005920e136c5848ebd1af6548cb8c856f1d8e195c328874f06a6011a000c05b09de016c02e8049000a006c0108023004a03b40138035007a3f0403387bd109a48c400084f52e0e34fc6a091cf247254747558bb90bf252442bc8bc326c1000602d805d0092001400d8021004600940768027006a00f47e080670f7a2134000805f04ce01c426095530a6248042948cff28ea2e0a038c05b00ba0124002801b004600940768027006a00f47e080670f7a48c48e791d72dea4f2c826403d800a006c0009192806b016c27780210046006ca0d8228804b016c011801b000a4e840b6400180b613bc010868d0002008c05e8e730079008e002801b0042016c02e8049004601c403b805f08aa05b40768e7b004a3f044a187bd109a00d403995531fdd01ce73d8073134e1cf416896b91a961b0201acd1f1a421b2401a4077800a006c02e807101da008c02d804900f64d0427780770f7a461459e914280f7006c0028ff480ef001400d805d00e203b4011804926821ef49188077134e588c91c815f231901de3de92310046017400d800522de5af4897407180b6006c0028ff502da13cc01080050036135c282895527b6008c02d805d004e012408e80db232602a47e082af19ba5cf2011c05b00ba0124010801b00020014011807100ed008e010868d000202f447a900f00ba016c00d80050046042203bc68d017a23d480780990a16137c27085892e8e00d40398fef1ffa17143ba4073934e032a01acfd1006a43a2038c0210d1a000405e85f305b2112202ec0050036383c02d801b000a05b426e80010172008467086bd0a1a18cc2ca405b80360004002805b01663b7202dc0050036023476e405395fa5c1c29492b50d7e360a010c021007e56bc000403d803608a201ac2072341008e00d800509de008a012d16f231a269c7dc4023a402269c8e740218036001490a801b000a) (ReplayFast.packedGroup 6 0x182c27b8001003613ac00e800d2aa2031200dc04309ee031c00a80190192031200cc04f0002009c8f680131fb6026402780011a5634b4b14809f0ece1ad48bc905509a63f04b954015809e00048f88095018a00540424013800200dc8f5802100360464024801909ae05c401184f3002600b404a8191125e2fd43eb87d90f3a25ac283850500c6072405f83210d1a00d400c801b0092135c01084f30002563c27882530da645e201ac03501e500de00c84d70046004c04a808101d1006e0118001003600d400080231bf630cc00c84f309ae1b3c01093db1b6200dc6fa8191287a36fc0ca803d0aea15cc2b88d9928de432c579943718dd00f6011805a806f008c0098095010100d604a80130046006426b80c5009e0004a91804d002a02fc91b80351bf1008e00c84db004600dc1b18420806f00dc00c801307bd00de06a801300322c2c0ea4023806e00648d284f300ae134448384db12fa004c06a8001007a008c02785fd215634ac8bc8ce111260d0404385f513ae548c0c286f10ebe011c8fc4023804603f201ec01909b64f6a011c01909b64f6c3228019002603540ea401980320086009800121510066000801900a2470200cc4f10042006400091a700be0244038803d018a008c8f580130002563c5fa82b900ee025c6fc90f10176137412f8892812f1a2c60f90f480ef0a9c06c9137037a36fa00cc0c500be01c40118021000259a427880192b1e2fd48fc8dfd052e1cf41a84019818a017c011803d00e2008418a82ab00260b0c2788001226600646fa91ed037a43b202fc05f007a00048288013007a06ac02f8071004205c400081911b3202ec4cc4071807a00b4000807109a65be48f5407181d2008c024805f0232031400093db0152037400c8af4807b0084009809500020a2401e84d30102038a01ec071023203142b784f500460004278803d10c6470c17f8e7b224d01c6010828901dd008e010802300ee0414000804f106e016c04e8071020501de01180770002329203bc105009e033400080772846026203bc0011205008e0b88013012a00040118077012e03348f9856f09ea0004027804d09a600f407694231b31025e06a81370ade00046f291c50232013c8e188c729bd01de0108013002a03f2011c021000220dc8f94021818a000401084f70046182c9f5807722ca03348154077804213dc011860b27d619fc0008077208a062404b8c23224d025e33f84f70ada386463b90ca80ef05c40008051019a574c8108e7b0ada414481d82b317e9008e010804f02e200048bc91c3019a574c82a80a5226d0086010802302e200b40008077019a494cae984f10faa1f2c04b82b323e2000457a407780024702010c02302e2000401091c52ba603443e48076804300840118001238a47bc8fd8051019a2fd482b82b32cd246aa010c023000247140b8800100a2574c01080770f9247bc068c013012a0004b1184d32e32204c07380bf0ade13d44a58319227101de016800109e2025c15982af21e647dc89c84892355008601094332855017e0c49351285d006617f924f27d9004e062805f0202000408484f100ee004c0c392890faa1f2c00c80d120a90066080801900be042427880770026061c94487d50f960004b528f79033603a4b3587270b264f6c40891a702fa121c9ce8cd305660364a379437219d01de00084f706c634b408d9054802713c400c810900be0404024800100ee004c82a80d10f9248c49288aa3205503466548ca701b64e7414b80d120761cf436040d1890e4f6c8094013ad4a3de4a6b9273275e1c1c00980d107e612dc0868d2528de47b2086c707122a05f4086966b2b7210d4696913716ca0cac0da410da36e342ca374077a0ae47dc8f7966b29ae49cc8d593af07e601da00cc10900be00640009052803313d42b7894b2e32039c0488f7910ae543cb7d95870d9a1484681801300321b5c99384b68213017c080800127e60594084939d09e2043427a9719102615bc07380bd129604448bc829d135a44da088d3351cf60532086d1ed021a0abc9ed90ec8213040402f93f30f9248c4084410da2ea2a8c8f64109800247acb8c8813017a45dc9b591f30cfe013c8f8405f8002017c07141058002048202fc05f09a6135c082962901f904160808001238245dc8f9867f09ee182c9f7840f0f923f040f68bc9234e0a5c0be939c80bf134c080805f005a000432284d7020a47048bb841b08aa44d427795d323c6036c0be966b234d04163228105062a0aac807868d017a040401680d5000234a489a813505fe150c054824d02264ee43db864306be2112082c68d017a0404024805f0002184460f82c703e609a417a92550faa1f5c3e5879d128609348d480a9090e469a080c0ef09ba0402081c4ef23c1040607780b90a1a03bc0748101017204ccae4868d10265c7c0008ce1037a18d4319917700020bec8fa80a9055e27641db876e820303a407780b92e3e03f600091f281f752fca1640f3800206fa076c0011bf103a600080e389e247c203bc17d122901a60ae818b148d016e0008122802b01dc02d8001106e13dc06b860b08464fac00a91a704e6490c03480d9273a1f24918922d10f644cc11e905081b30ae4b394069800236c46fa8d991b5a00bc03440d7809e026e00091f080ef000403b80d70002013c48d8ec280ef)))) (q (q (ReplayFast.packedGroup 6 0x324a025c001191101260008c8e8083000463e403d800231ea01cc03929e61b145c380888077171c88a40058052001201bc4f1004500d60008f1c805f00047b5402d80023d72012c0011ea9008e0008f6e802b02e4286400d80023d12005c0011e81000e7b380018006000400a800d0016050c8b9400b802a0004001800d0016013c8f380232346012c6f985872b4e43aa011c00d0046002c02780030002479c17d8673002a4acc410923124aa0092006c003001a24d4005804f01f900964a38df28047002c0278003001a000416591e6801700b400a8035015e02d4012809b00160004011838922f637ec8e29715100a44e2016c015006a02bc05a802d0366009404d808f001607e400084f70c1619fcb63953906c6034c676941109d65c549f58c2904ce134c2b98571035609ccaa48475019e00bc1278b56805b0094001800d126a00b404d8015000200d4b8a80b3210900b600a802d011900d60468014805b00b404d80150016000405980b51b4a4234856805d112900b604d801500022fb49a290ad005a0092019c60b0cfe18ec59b8362805b000c00689348017002c01b8014804b000c03e40238006003400dc3910595002e00680011ce2002c00090f1011e000c00090eb2d8e006a005c00d000239c4000800b21e2000401f80232b5e5aa48768cd3219e006c83c90db19da13dc5f6860b08e23e7406993eb1b62230401290588047000c00090ea8037000c006800121d624d4879400b800222dc87840058232037a001c003000247cc00a800500765cdc01681b3011e160c00084f701ae01545f6860b0cfe4ec4a9c84eb001620e4241825700e600bc0248023097a088400d861b09a6559c31d808b273500be03d8dcc8047035c07a801509ee002c04780d70c1613ac2c18005276220e4039802d2e6e2fb401e800122ca449c8cd80a101ed002e00a808f09ee035c30584eb0cfe00b40d9800500aa160c00088ab06c6135cb91874b0046019c00591be8047005400280d727622fb401681b300aa5cdc2c18001014e3732005c0d70cfe13dc305802d03660054002973700aa0d8c269800104e64d4c2fc866705ea4fbc410808f09d6160c45584d72e461d2c9d8803d00ce46d48769175134a0ca2002c00d0002002c00291f1002a002c01f84f7009600f401681b3011e160c000860b022a19fc45b953909d6099c03c950d172e559c2698221020e51c40678c0d04e606ac050802f155d002e016804b000600046fd80491fba046401e90f3002a002c8bd824f02b65cf489c87bf0f7a01ac4039231285e415c01f818112fd002e0a18014800700540a1802d004606240b181410c8a00f40d98015011e00042768cc10066000c67e8cf322f23734024946b2d4e4c9450f87d51f6203041eb885b0fde00ec9d891a7110a596c8ca91110d12184416985852e7e066468481f506221c543968723072a55543598429090603e48ba851d0b861632001c023005a06240b18cc1007a00540478001290e07343ea87ef006a000c65a965b0016334c66790f5217e43b4344861105b628e2005c02d0006000401e80230312521c3ed882905f600cc05083288007000400a803d005a008c0b1818919820734a4387d524ae1fbc92c803500820524001800b01824c0c1eb88070066050432281b31bb6436c7df91bb049e17ecae0803b0d12134c88e8a3925c60b4cb9f81990bca06ac11d8eef040a2d741928b5680834ec47ce8fdf2b82004c7d24035804600b40c494870faa1fbc92c9257006613b401e8015000243c47ed8df92b82016c0d391368067008c016818909da005400080af006a521c3ea87ef24b200cc9428fda806700b40118189006a521c3ea9257002a564414b81630fde0524005924905f602bc0a08645000200cc020911d061a02aa01ac0152b220a5c016802309da062401e8001219e45e403f80412221008e01a800122ee008c01a803d005a06cc00a800109da43c48bc80b52e6e5a2c7ed91a706e201441258137066a263a028c0150b0602b201ac00100a600d42769054806b014c028803d002a000401a805b00be53ec85f8587226d017e00091b70b0e436a02dd36b0fb620a417d802d007a000427690f100af093c194403580a6014400080350df60054a7d805305f600b401e808f000202bcac8928500ae11c43dd84ed23da43c47ed806f06e20a0c4f6838313e1015eb89805380a20054000805300ae016c4a38dbe80b70c54322802d002a023c000837304da18440208ddb00de1eec6fa40579b320104810405380a2014c17d802d062a191400a800126d6209412787db023220a4194805720764ec47be40578002015c7d2826d1f7d015e9d883732239014e01e802d002a023c0009013217e0dcc30880411f3a01bc6d88ceb21d9014601e805126d61f5492b95c1015101460008df70097251c00a403d802a13b401bc001281a47c201ac00109da44da017c17b02ea3efa016c0012152246c00a4023916e0052010c67508e62f5200ac00d0195004e344861105a20eca006c0c500260034b838014803b135c00dc04300965c82009c01300023f64000896f018500660178816801b03bc07480011a4e000400680270032005400d84d31a52106c8bb80530189006e00a87670189006600a941b0189005600080131fb1003607780fd002600047ec80150032) (q (ReplayFast.packedGroup 6 0xa4689802100f6040c04d80e908e605ac018803d015a173c33f805511f223cc4758493263500f60189335004203a427a909901360acc0148d13020605ac03d856f0cea165447c863711c500c601084f5008215bc4a584eb2d8e2d14453860d25fe143ca3e4021a66a00a468984f52132008401e80492d8e2d1405780b3020e1024080876507b611840184049a66a028499a80291a2620cc079403d80424cd40148d1309ea4264ade81a3007a0154024810680ab19fc04140499066040201ec021266a00a468984f5213215bcb6380af0166041c204810107b605ac01897410f4100a627a89c90e1e1194ade4021a66a13d484c8645061a00a45a2803d00422724233819f2b7900f627a856f005213ac99a909922be46ec33a829d05f200f45c88629212900f602e856f09ea252c315862f0c621fc2010cd1309ea4264322830d0042048c8ca83db02d60be457b4021854e344c27a856f21321914186802909d600841ed816b0b2a18c457140318ade13d40188b9f173a1e543c68ba10c522e8a018c4f50ade13ac318909480430a9c27a856f09d6191484c80fd05f211cc01880210c562e2a018c4f50ade13ac0188629111a18c41ee879e806303e42b784f5129652fca2a4029a66a13d484c8091005202841538031106603f433a82f9127a247c9779094806303fc98395bc8053024409191bb232a05ac17c88e48033000c00c803109e239ec0958e60803313d42b7895d00923982004c13100390016127811900520abc0b880190fa21f34406879d0fc6018c00280090a3a08142f2907e807713bc001402b8e621a24099850b09be586c25694b8803b13c406140138002002e27780c28003000427b808f0c1613ac009857d27d619fc00580d500ea00fc00084f7011e182c27580130afa15fc33f953901ca559c5cb822128dd004e00980010016035408a401395aa000433f80e50016035400e8013281a22dc2f293f50056034407b805f01be034c08c8ae6805706cc0d580d5005605cc1b88ab50076556c512403b836604da015c1b30356457c06c8105236a093c08c815d0316202444383251585004e00e81b303562b54000867f0c16039400580d524ba28e4b4682df002604dc015803b01b204148da811900d100ee0d981ab02e60dc45278273156900ae06b80f700be037c069803b019d007656a80010c1619fc072800b005628e4b46801c8057000433f879329d20b941698ad500020394005801d822e032c804809f00ce018404b4001800201da009c67f0c160b9c172968727ea18ea005c02b003a13dc047860b09d619fc00994e1168a508cb878113013a047c9d8973701da01cc005847102c2038c1be83db04ae2c32009c02b003a13dc305867f2a72004c0888ced010100ae01e8013003a0444ad68bed010a021cb9b8089276246d45f7805f011a03d4015808a807b007433f970f2846023c27b8b450b06182c27588b717da00fc08a93b115fa01cc12b8c2b0cfe182c24184f7168a54e430d86b30c761a6408794ce803b004c00080b501760004ad680ab2e6e02cc9d88107011e13d45a2804900b633b4b92949b003a029c052812100d600ac0844013800201dc00980c10c16023c27b84eb0b3606cc02a867f2a7233b4455836309ae5c8c385858127624ccc3b640138026045c08640138c16023c27b84eb0cfe54e42cd97372b5a031c01e949b19da2fb406680c501ea027413380cb049e16fc03e8b3b1709000645b8000800f023c061400180ae56440388057299250340068057026a0b8c4ff95910c8a025400d80c1015200b401a851f0002001c33a80a1002601ba09ad40d001a015cac88645061a099c7e08bc7013202a414c8b7480af246c4a380568217160c0854057801a04d416982e701320be4ae0881900e200d402b80a0826b0b94054403183660b2a002c031049e0464a4b8004800301c40d985831d1a00b409b802509aa0002098c095050a13b41c88002819b019cad680cc8037030c00d800280031734000830081c30ee484b9454805700ac5818801045d015e4108056800f0dc40b98031055a093c08c800701c2080c3f280090f86018a003c119101620343f287c52cfa001cb9e4001800221c2097c001080504b60008c7e82570004646412980023212093c0011e01048e0008f0a824300046c0411f80023c0a08dc0011e7d044e0008ef082230004779410d80023ba2084c0011ead041e0008f50820b000477f410380023bea080c0011e1103f60008efc81f3000463c40f780023be2079c0011e0903be0008c8a81db00047a640e980023cc2071c0011e69037e0008f2281b300046bc40d780023c82069c0011e4903460008d76819f000479340cd80023baa065c0011ae9031e0008f10818b000478b40c38002387a060c0011de902ee0008ef6816b00047b640b380023d1a057c0011ee902b60008f388157000478f40a780023d82052c0011ed102860008f4e813f0004789409d80023c6204dc0011e5d02660008f36812f0004787408d80023d6a045c0011ea502260008f42810f000478d4085800235f2040c0011ec901fe0008f3c80fb000478a407b80023cea03cc0011e6501de0008f7080e300046bf406f80023dca035c0011e59019e0008f0c80bf0004794405d8002320202dc0011921014e0008c8680a30004641404f8002) (ReplayFast.packedGroup 5 0x13dc00c80c1002a578c0074015805a0094017853301de012c27b80350b8e1fdc05180f2801f01c4006c00b0032009401680c1134e00ba005c00509ae0d8c005800d000d002e00584d7261a17b40228b97000a13dc367804b030900360058045172e135c98685ed0032001427b86cf002e132c3f980910126148400284f70a0a1a1c1da95bf25de0c2409788e28017135c00c800509ee002c00784cd001a17f400889ae801f003c02c84b7274a4dec2fe84c8801b1b3c26584cd0fe617f40c2400b800a135c25984f7096a003c26685fd28c61662002c07701d6006c00c801513aa01c4005803721fe008405480c1000a003200dc00b0069005600a807100ee002c00c85830036009c0164015804a0064449883d018200b403b85830036002c00c802f0a6600542e38034802b002c01a81711669002e03b800b002a009400c821b0151002e00a81f9004a13cc26b8505001612cc25a800f099a175c87c85988017002c00a802503f2006400e80c1001a35ec038858303660b2c015811d005900ae6bd8071049e135c0fc80dd09ae13cc282826713621a4405092a32cd2036c524401d89ae13cc0058d7b00e20064397800d018200bc13389b1005a01bc7e08877254604743a68a6c802b006400a84dd018200bc01689a700e100560168019005e005403889a701810056299858300ee06cc16584bd001600644498ce10172005441e86bd09e2008c01581bd0c6a3eec037812d1779002e005802301620072005c0bd00321a3484c802b15121384005974726261ddc0374019807e00f4018856f0032010426e8071026e353402396c700661cf45dd88c6808f00dc01e4041807e15bc27a895d007a0254018894b00325c64026832d06c6548c073889301c249c429081ad0082011c41d404181ce0d8c04a875f065641f4176892b124a249c2b1802c807f002401f84dd0276338201fc4f51126148400c84dd2e320f7c1d682890d221e6484a403d818600f44a38008807b030c4a3856f09ea001c27586130186252c01f82c1030a4bfa018c01900690086016802100e20024013c025005e5c7401a40218d1a0082005c4df0b2212b4b0d40098016000c0048019001601dc0068035003600b408580bf108e13c40118e7b0d122f1c18696f300dd002627a8019001601dc038831505560024001856f129600d400d802d0046009c3468e7b00420264012822f0f7e1f2c01880a101f64bfa018c2a725ed002600480768017002c03b81310002008a010c4f31139006601080c300020064014c4ed004500862778019804200dc0018b4900060064010c91b0185006600c84f1004613d42b79099266a))) (q (ReplayFast.packedGroup 3 0xc3058007097a1e9c27b93eb0002030c99a96c7024a5154502922125b618e42e5892b1252336c4904007800600040618005004a4e8401d4003804613c40148003000a030cad69737000e00b40218029274225bc95a87670a524dc494294c9016e0884038800f0216140c28083592996166498e807725261804a9c89c70f4615c439a8797172a2e0c7e089a517a2031c03f886501f9003e002810b00da01da002c005001b000c0098028801704a402986b2800b0304002800d00e213740058019112620f4007801719c200e441b80f1000e024400f80110126036c032808d00f2049c08d80c5053a2142007c00b000a) (q (ReplayFast.packedGroup 2 0x2f92000c00d000200145f28003000a4ad42f4896f00ee0024038801115fa001c3938731001e15c4946800b00a20b5c027400fa5260012000c00d00060004061800509ee182ca9c8afd256a14a4a0d85e900224a3444b84eb00264cd4a2a92db0c72003c4934013800600140648011800a0dac1b29550801f) (ReplayFast.packedGroup 0 0xc002800d00024ad4a0d85e921f2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37224 : (runProg 6 (evenMask 217) (s37224,get4 s37224 0) p37224).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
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
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1075 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1086 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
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
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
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
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [24] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [58] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 43] [58] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [58] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6421 := (m.poolC false [20, 43] [24] 0 0 (by decide))
  have Z6423 := (m.poolC false [20, 43] [58] 0 0 (by decide))
  have Z6428 := (m.poolC false [20, 45] [58] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 51] [58] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 54] [58] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 43] [58] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6635 := (m.poolC false [43, 46] [58] 0 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6647 := (m.poolC false [43, 54] [58] 0 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [58] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [58] 0 1 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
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
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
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
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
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
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h38 h52 h71 h78 h98 h104 h108 h112 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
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
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s37224 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3472,Z7295,(R u1 Z3 1)⟩,⟨Z901,(R Z4838 u8 8),Z7835,Z901⟩,⟨Z1502,Z5747,Z1502,Z1502⟩,⟨Z2639,(R (R Z6870 u52 52) u116 116),Z2639,Z2639⟩⟩,⟨⟨Z187,Z3829,Z7411,Z187⟩,⟨Z1070,Z4969,Z1070,Z1070⟩,⟨Z1631,(R Z6126 u71 71),Z1631,Z1631⟩,⟨Z2889,Z6962,Z2889,Z2889⟩⟩,⟨⟨(R u27 Z518 27),Z4194,Z7558,(R u27 Z518 27)⟩,⟨Z1175,(R Z5112 u78 78),Z1175,Z1175⟩,⟨(R u104 Z2044 104),Z6489,(R u104 Z2044 104),(R u104 Z2044 104)⟩,⟨(R u121 Z3132 121),(R (R Z7061 u71 71) u108 108),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z690,Z4722,(R (R Z7674 u52 52) u116 116),Z690⟩,⟨Z1353,(R Z5383 u112 112),Z1353,Z1353⟩,⟨Z2325,(R Z6746 u71 71),Z2325,Z2325⟩,⟨Z3274,Z7183,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3545,(R Z7325 u108 108),(R u65 Z31 65)⟩,⟨Z928,(R (R Z4869 u8 8) u112 112),Z928,Z928⟩,⟨Z1520,(R Z5850 u112 112),Z1520,Z1520⟩,⟨Z2764,(R Z6898 u71 71),Z2764,Z2764⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3879,Z7442,(R (R Z321 u5 5) u8 8)⟩,⟨Z1100,(R Z5029 u112 112),Z1100,Z1100⟩,⟨Z1653,Z6252,Z1653,Z1653⟩,⟨(R u121 Z2936 121),Z6981,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z587,Z4322,(R (R Z7584 u52 52) u116 116),Z587⟩,⟨Z1212,(R (R Z5141 u78 78) u112 112),Z1212,Z1212⟩,⟨(R u98 Z2148 98),Z6596,(R u98 Z2148 98),(R u98 Z2148 98)⟩,⟨Z3184,(R Z7082 u71 71),Z3184,Z3184⟩⟩,⟨⟨Z757,(R (R Z4756 u8 8) u78 78),Z7703,Z757⟩,⟨(R u91 Z1385 91),Z5450,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2392,Z6776,Z2392,Z2392⟩,⟨Z3299,Z7212,Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3613,Z7350,(R u65 Z69 65)⟩,⟨(R u91 Z973 91),(R Z4901 u8 8),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1548,Z6022,Z1548,Z1548⟩,⟨(R Z2804 u102 102),Z6918,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨Z406,(R Z4038 u8 8),Z7495,Z406⟩,⟨Z1122,(R Z5068 u78 78),Z1122,Z1122⟩,⟨(R (R Z1787 u33 33) u39 39),Z6326,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨(R u57 Z2954 57),(R (R (R Z7018 u52 52) u108 108) u116 116),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z618,Z4414,Z7620,Z618⟩,⟨Z1238,(R (R Z5176 u78 78) u112 112),Z1238,Z1238⟩,⟨(R Z2221 u108 108),Z6668,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨Z3206,(R Z7112 u71 71),Z3206,Z3206⟩⟩,⟨⟨Z789,(R (R Z4777 u8 8) u112 112),(R (R (R Z7778 u52 52) u108 108) u116 116),Z789⟩,⟨(R u91 Z1421 91),(R Z5490 u112 112),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2438,Z6812,Z2438,Z2438⟩,⟨Z3353,Z7242,Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z149,Z3749,Z7386,Z149⟩,⟨Z1032,Z4921,Z1032,Z1032⟩,⟨(R u91 Z1586 91),Z6068,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2850,Z6940,Z2850,Z2850⟩⟩,⟨⟨Z482,(R Z4126 u78 78),Z7520,Z482⟩,⟨Z1138,(R Z5089 u78 78),Z1138,Z1138⟩,⟨(R u101 Z1896 101),(R Z6423 u108 108),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7034,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z674,Z4578,Z7640,Z674⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5214,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2239,Z6720,Z2239,Z2239⟩,⟨Z3257,(R (R Z7156 u71 71) u108 108),Z3257,Z3257⟩⟩,⟨⟨(R (R Z827 u78 78) u112 112),(R Z4804 u8 8),(R Z7818 u108 108),(R (R Z827 u78 78) u112 112)⟩,⟨Z1470,Z5587,Z1470,Z1470⟩,⟨(R u121 Z2532 121),Z6836,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3413,Z7278,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3491,(R (R Z7303 u52 52) u116 116),(R u1 Z10 1)⟩,⟨Z909,(R Z4846 u8 8),(R (R Z7839 u52 52) u116 116),Z909⟩,⟨Z1506,Z5765,Z1506,Z1506⟩,⟨(R Z2645 u116 116),(R (R Z6874 u52 52) u116 116),(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨Z191,Z3858,(R (R Z7419 u52 52) u116 116),Z191⟩,⟨Z1077,Z4987,Z1077,Z1077⟩,⟨Z1636,(R (R (R Z6154 u52 52) u71 71) u116 116),Z1636,Z1636⟩,⟨(R u104 Z2899 104),(R (R Z6967 u52 52) u116 116),(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u91 Z548 91),Z4214,(R (R Z7563 u52 52) u116 116),(R u91 Z548 91)⟩,⟨Z1189,(R (R Z5120 u78 78) u112 112),Z1189,Z1189⟩,⟨(R u104 (R Z2060 u102 102) 104),(R Z6507 u108 108),(R u104 (R Z2060 u102 102) 104),(R u104 (R Z2060 u102 102) 104)⟩,⟨(R u121 Z3142 121),(R Z7066 u71 71),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z726,(R Z4734 u8 8),(R (R Z7678 u52 52) u116 116),Z726⟩,⟨Z1357,(R Z5400 u112 112),Z1357,Z1357⟩,⟨Z2345,Z6755,Z2345,Z2345⟩,⟨Z3278,Z7187,Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3550,Z7332,(R u1 Z37 1)⟩,⟨Z932,(R (R Z4876 u8 8) u112 112),Z932,Z932⟩,⟨Z1526,Z5966,Z1526,Z1526⟩,⟨Z2781,Z6903,Z2781,Z2781⟩⟩,⟨⟨(R (R Z326 u5 5) u39 39),Z3883,(R (R (R Z7470 u52 52) u108 108) u116 116),(R (R Z326 u5 5) u39 39)⟩,⟨Z1104,(R Z5038 u112 112),Z1104,Z1104⟩,⟨Z1657,(R Z6268 u108 108),Z1657,Z1657⟩,⟨(R u121 Z2940 121),(R (R Z6988 u52 52) u116 116),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z593,Z4354,Z7599,Z593⟩,⟨(R Z1222 u8 8),(R Z5153 u78 78),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u98 Z2161 98),(R (R (R Z6640 u52 52) u108 108) u116 116),(R u98 Z2161 98),(R u98 Z2161 98)⟩,⟨Z3193,(R Z7090 u71 71),Z3193,Z3193⟩⟩,⟨⟨(R Z771 u71 71),(R (R (R Z4761 u8 8) u78 78) u112 112),(R Z7715 u108 108),(R Z771 u71 71)⟩,⟨(R u91 Z1390 91),Z5456,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R (R Z2406 u39 39) u45 45),(R (R Z6789 u52 52) u116 116),(R (R Z2406 u39 39) u45 45),(R (R Z2406 u39 39) u45 45)⟩,⟨(R Z3311 u112 112),Z7224,(R Z3311 u112 112),(R Z3311 u112 112)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3619,(R (R Z7366 u52 52) u116 116),(R u1 Z89 1)⟩,⟨(R u91 Z982 91),(R Z4905 u78 78),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R Z1552 u78 78),Z6038,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨Z2813,Z6923,Z2813,Z2813⟩⟩,⟨⟨(R u65 Z437 65),Z4054,Z7499,(R u65 Z437 65)⟩,⟨Z1126,(R Z5072 u78 78),Z1126,Z1126⟩,⟨(R Z1812 u97 97),Z6348,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u121 Z2976 121),Z7022,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R (R Z640 u5 5) u45 45),(R Z4486 u112 112),Z7625,(R (R Z640 u5 5) u45 45)⟩,⟨Z1242,(R Z5182 u78 78),Z1242,Z1242⟩,⟨Z2227,Z6680,Z2227,Z2227⟩,⟨Z3210,(R Z7117 u71 71),Z3210,Z3210⟩⟩,⟨⟨(R Z798 u8 8),(R Z4783 u8 8),Z7782,(R Z798 u8 8)⟩,⟨(R u91 Z1425 91),Z5503,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2445,Z6816,Z2445,Z2445⟩,⟨Z3372,Z7259,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3754,Z7390,(R Z166 u8 8)⟩,⟨(R Z1039 u116 116),(R Z4930 u112 112),(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u91 Z1596 91),Z6084,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2856,Z6946,Z2856,Z2856⟩⟩,⟨⟨Z489,(R Z4142 u78 78),Z7537,Z489⟩,⟨Z1142,(R Z5093 u78 78),Z1142,Z1142⟩,⟨(R u101 Z1903 101),(R (R Z6436 u52 52) u116 116),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R Z3073 u52 52),(R Z7038 u71 71),(R Z3073 u52 52),(R Z3073 u52 52)⟩⟩,⟨⟨Z678,Z4614,Z7655,Z678⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5261 u112 112),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2243,(R (R Z6727 u52 52) u116 116),Z2243,Z2243⟩,⟨Z3262,(R Z7161 u71 71),Z3262,Z3262⟩⟩,⟨⟨(R u1 Z836 1),(R Z4811 u8 8),(R Z7822 u108 108),(R u1 Z836 1)⟩,⟨Z1481,(R Z5656 u112 112),Z1481,Z1481⟩,⟨(R u98 Z2573 98),Z6851,(R u98 Z2573 98),(R u98 Z2573 98)⟩,⟨Z3434,Z7282,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3509,Z7309,(R u65 Z20 65)⟩,⟨Z916,(R (R Z4852 u8 8) u112 112),Z7846,Z916⟩,⟨Z1510,(R Z5799 u112 112),Z1510,Z1510⟩,⟨(R u101 Z2736 101),(R (R Z6880 u52 52) u116 116),(R u101 Z2736 101),(R u101 Z2736 101)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3862,Z7429,(R u101 (R u65 Z238 65) 101)⟩,⟨Z1092,(R Z5014 u112 112),Z1092,Z1092⟩,⟨Z1643,(R Z6164 u71 71),Z1643,Z1643⟩,⟨(R Z2907 u116 116),Z6971,(R Z2907 u116 116),(R Z2907 u116 116)⟩⟩,⟨⟨(R u91 Z557 91),Z4242,(R Z7571 u108 108),(R u91 Z557 91)⟩,⟨(R Z1199 u71 71),(R Z5129 u78 78),(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨(R u121 Z2096 121),(R (R Z6518 u52 52) u116 116),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z3150 121),(R Z7070 u71 71),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z733,(R Z4740 u8 8),(R (R Z7682 u52 52) u116 116),Z733⟩,⟨(R u27 Z1377 27),Z5427,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R (R Z2376 u102 102) u112 112),(R (R Z6760 u52 52) u116 116),(R (R Z2376 u102 102) u112 112),(R (R Z2376 u102 102) u112 112)⟩,⟨Z3282,Z7196,Z3282,Z3282⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3577,(R (R Z7339 u52 52) u116 116),(R u1 Z43 1)⟩,⟨Z936,(R (R Z4885 u8 8) u112 112),Z936,Z936⟩,⟨Z1531,Z5996,Z1531,Z1531⟩,⟨Z2788,(R Z6910 u108 108),Z2788,Z2788⟩⟩,⟨⟨Z393,(R Z3982 u8 8),Z7476,Z393⟩,⟨Z1108,(R Z5058 u78 78),Z1108,Z1108⟩,⟨(R u98 Z1754 98),(R (R Z6280 u52 52) u116 116),(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R u121 Z2944 121),Z7003,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z605,Z4374,(R Z7612 u108 108),Z605⟩,⟨Z1229,(R Z5162 u78 78),Z1229,Z1229⟩,⟨Z2170,(R Z6651 u108 108),Z2170,Z2170⟩,⟨Z3198,(R Z7096 u71 71),Z3198,Z3198⟩⟩,⟨⟨(R Z776 u71 71),(R (R Z4767 u8 8) u78 78),Z7720,(R Z776 u71 71)⟩,⟨Z1394,(R Z5466 u112 112),Z1394,Z1394⟩,⟨Z2427,(R Z6799 u108 108),Z2427,Z2427⟩,⟨(R Z3316 u112 112),(R Z7231 u108 108),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3647,(R Z7378 u108 108),(R u1 Z101 1)⟩,⟨(R Z1011 u52 52),(R Z4910 u78 78),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u27 Z1560 27),Z6048,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2833,(R (R Z6928 u52 52) u116 116),Z2833,Z2833⟩⟩,⟨⟨(R u65 Z450 65),Z4078,Z7506,(R u65 Z450 65)⟩,⟨Z1130,(R Z5077 u78 78),Z1130,Z1130⟩,⟨(R Z1817 u97 97),(R Z6375 u108 108),(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u121 Z2980 121),Z7026,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z660,Z4522,(R (R Z7629 u52 52) u116 116),Z660⟩,⟨Z1246,(R Z5191 u78 78),Z1246,Z1246⟩,⟨Z2231,(R (R Z6694 u52 52) u116 116),Z2231,Z2231⟩,⟨Z3234,(R Z7126 u71 71),Z3234,Z3234⟩⟩,⟨⟨(R Z803 u8 8),(R Z4790 u8 8),Z7786,(R Z803 u8 8)⟩,⟨(R u91 Z1429 91),Z5521,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2454,Z6824,Z2454,Z2454⟩,⟨Z3378,Z7263,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z175,Z3760,Z7395,Z175⟩,⟨Z1044,Z4953,Z1044,Z1044⟩,⟨Z1620,Z6092,Z1620,Z1620⟩,⟨Z2861,(R Z6952 u108 108),Z2861,Z2861⟩⟩,⟨⟨Z501,(R Z4158 u78 78),(R Z7549 u108 108),Z501⟩,⟨Z1146,(R Z5099 u78 78),Z1146,Z1146⟩,⟨(R u38 (R u37 Z1915 37) 38),Z6460,(R u38 (R u37 Z1915 37) 38),(R u38 (R u37 Z1915 37) 38)⟩,⟨(R (R Z3099 u108 108) u116 116),(R Z7047 u71 71),(R (R Z3099 u108 108) u116 116),(R (R Z3099 u108 108) u116 116)⟩⟩,⟨⟨Z682,(R Z4654 u112 112),Z7659,Z682⟩,⟨Z1324,(R Z5292 u112 112),Z1324,Z1324⟩,⟨(R u101 Z2307 101),(R Z6731 u71 71),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3266,(R (R (R Z7168 u52 52) u71 71) u116 116),Z3266,Z3266⟩⟩,⟨⟨(R u65 Z866 65),(R Z4815 u8 8),(R (R (R Z7827 u52 52) u108 108) u116 116),(R u65 Z866 65)⟩,⟨Z1493,Z5714,Z1493,Z1493⟩,⟨Z2585,Z6855,Z2585,Z2585⟩,⟨Z3445,Z7286,Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3517,Z7318,(R u65 Z25 65)⟩,⟨Z923,(R Z4860 u8 8),Z7852,Z923⟩,⟨Z1514,Z5836,Z1514,Z1514⟩,⟨(R u101 Z2745 101),(R Z6890 u71 71),(R u101 Z2745 101),(R u101 Z2745 101)⟩⟩,⟨⟨Z285,Z3873,(R Z7437 u108 108),Z285⟩,⟨Z1096,Z5020,Z1096,Z1096⟩,⟨Z1649,Z6210,Z1649,Z1649⟩,⟨(R u121 Z2932 121),Z6977,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z576,Z4278,Z7575,Z576⟩,⟨Z1203,(R Z5136 u78 78),Z1203,Z1203⟩,⟨(R u121 Z2109 121),Z6584,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z3173,(R Z7076 u71 71),Z3173,Z3173⟩⟩,⟨⟨Z742,(R (R Z4751 u8 8) u78 78),Z7687,Z742⟩,⟨(R u91 Z1381 91),(R Z5436 u112 112),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R (R (R Z2381 u78 78) u102 102) u112 112),(R Z6772 u108 108),(R (R (R Z2381 u78 78) u102 102) u112 112),(R (R (R Z2381 u78 78) u102 102) u112 112)⟩,⟨Z3292,Z7200,Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3596,Z7344,(R u98 (R u65 Z65 65) 98)⟩,⟨(R u91 Z964 91),(R Z4892 u8 8),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1539,Z6008,Z1539,Z1539⟩,⟨Z2797,Z6914,Z2797,Z2797⟩⟩,⟨⟨(R u104 Z397 104),(R Z4006 u8 8),(R (R Z7485 u52 52) u116 116),(R u104 Z397 104)⟩,⟨Z1112,(R Z5063 u78 78),Z1112,Z1112⟩,⟨(R u98 (R Z1762 u97 97) 98),Z6308,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨(R u57 Z2948 57),Z7007,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z614 u108 108),Z4390,(R Z7616 u108 108),(R Z614 u108 108)⟩,⟨Z1234,(R Z5171 u78 78),Z1234,Z1234⟩,⟨Z2211,(R (R Z6660 u52 52) u116 116),Z2211,Z2211⟩,⟨Z3202,(R Z7105 u71 71),Z3202,Z3202⟩⟩,⟨⟨Z781,(R Z4773 u8 8),(R (R Z7728 u52 52) u116 116),Z781⟩,⟨(R u27 Z1401 27),(R Z5474 u112 112),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2432 u112 112),Z6804,(R Z2432 u112 112),(R Z2432 u112 112)⟩,⟨Z3326,Z7236,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3742,(R Z7382 u108 108),(R u65 Z129 65)⟩,⟨Z1021,(R Z4916 u78 78),Z1021,Z1021⟩,⟨(R u27 Z1572 27),Z6056,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2839,Z6933,Z2839,Z2839⟩⟩,⟨⟨Z471,(R Z4094 u112 112),Z7513,Z471⟩,⟨Z1134,(R Z5085 u78 78),Z1134,Z1134⟩,⟨(R u98 Z1848 98),Z6390,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7030,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R Z669 u78 78),Z4542,(R Z7636 u108 108),(R Z669 u78 78)⟩,⟨Z1250,Z5199,Z1250,Z1250⟩,⟨Z2235,Z6716,Z2235,Z2235⟩,⟨Z3245,(R (R Z7152 u71 71) u108 108),Z3245,Z3245⟩⟩,⟨⟨Z820,(R Z4799 u8 8),(R (R Z7791 u52 52) u116 116),Z820⟩,⟨Z1450,(R Z5544 u112 112),Z1450,Z1450⟩,⟨(R u121 Z2519 121),Z6830,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3386,(R (R (R Z7274 u52 52) u108 108) u116 116),Z3386,Z3386⟩⟩⟩,⟨⟨⟨Z182,Z3789,(R Z7404 u108 108),Z182⟩,⟨(R (R Z1066 u5 5) u53 53),Z4963,(R (R Z1066 u5 5) u53 53),(R (R Z1066 u5 5) u53 53)⟩,⟨Z1626,(R Z6106 u71 71),Z1626,Z1626⟩,⟨(R Z2881 u52 52),Z6956,(R Z2881 u52 52),(R Z2881 u52 52)⟩⟩,⟨⟨Z509,(R Z4174 u78 78),(R (R Z7553 u52 52) u116 116),Z509⟩,⟨Z1152,(R Z5104 u78 78),Z1152,Z1152⟩,⟨(R u101 Z1995 101),Z6472,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R (R Z3103 u108 108) u116 116),(R Z7054 u71 71),(R (R Z3103 u108 108) u116 116),(R (R Z3103 u108 108) u116 116)⟩⟩,⟨⟨Z686,(R Z4670 u112 112),(R Z7670 u108 108),Z686⟩,⟨Z1347,Z5352,Z1347,Z1347⟩,⟨(R u101 Z2316 101),(R Z6737 u71 71),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3270,Z7176,Z3270,Z3270⟩⟩,⟨⟨Z883,(R Z4821 u8 8),(R Z7831 u108 108),Z883⟩,⟨Z1498,(R Z5734 u112 112),Z1498,Z1498⟩,⟨Z2594,(R Z6866 u108 108),Z2594,Z2594⟩,⟨Z3458,Z7290,Z3458,Z3458⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3475,Z7296,(R u1 Z5 1)⟩,⟨Z904,(R Z4840 u8 8),Z7836,Z904⟩,⟨Z1503,Z5749,Z1503,Z1503⟩,⟨(R Z2641 u116 116),Z6871,(R Z2641 u116 116),(R Z2641 u116 116)⟩⟩,⟨⟨Z188,Z3830,Z7412,Z188⟩,⟨Z1072,Z4971,Z1072,Z1072⟩,⟨Z1632,(R (R Z6144 u71 71) u108 108),Z1632,Z1632⟩,⟨(R u104 Z2893 104),(R Z6964 u108 108),(R u104 Z2893 104),(R u104 Z2893 104)⟩⟩,⟨⟨(R u91 Z541 91),Z4198,Z7559,(R u91 Z541 91)⟩,⟨Z1176,(R Z5113 u78 78),Z1176,Z1176⟩,⟨(R u104 Z2056 104),Z6491,(R u104 Z2056 104),(R u104 Z2056 104)⟩,⟨(R u121 Z3136 121),(R Z7062 u71 71),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z691,Z4726,Z7675,Z691⟩,⟨Z1354,Z5387,Z1354,Z1354⟩,⟨Z2329,Z6748,Z2329,Z2329⟩,⟨Z3275,(R (R Z7184 u52 52) u116 116),Z3275,Z3275⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3546,(R (R Z7328 u52 52) u116 116),(R (R u65 Z34 65) u97 97)⟩,⟨Z929,(R Z4873 u8 8),Z929,Z929⟩,⟨Z1521,(R Z5851 u112 112),Z1521,Z1521⟩,⟨Z2771,(R Z6900 u71 71),Z2771,Z2771⟩⟩,⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),Z3880,(R (R Z7457 u52 52) u116 116),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨Z1101,Z5032,Z1101,Z1101⟩,⟨Z1654,Z6258,Z1654,Z1654⟩,⟨(R u121 Z2937 121),Z6983,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z590,Z4326,Z7585,Z590⟩,⟨Z1214,(R Z5144 u78 78),Z1214,Z1214⟩,⟨Z2150,(R Z6635 u108 108),Z2150,Z2150⟩,⟨Z3186,(R Z7083 u71 71),Z3186,Z3186⟩⟩,⟨⟨Z760,(R (R Z4757 u8 8) u78 78),(R Z7712 u108 108),Z760⟩,⟨(R u91 Z1387 91),Z5452,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2401,Z6777,Z2401,Z2401⟩,⟨Z3303,Z7213,Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3614,Z7351,(R u98 (R u65 Z70 65) 98)⟩,⟨(R u91 Z977 91),(R Z4902 u8 8),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R Z1549 u78 78),Z6024,(R Z1549 u78 78),(R Z1549 u78 78)⟩,⟨(R Z2805 u102 102),Z6919,(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4042 u8 8),Z7496,(R u1 Z411 1)⟩,⟨Z1123,(R Z5069 u78 78),Z1123,Z1123⟩,⟨(R (R Z1788 u33 33) u39 39),Z6328,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨(R u121 Z2973 121),(R Z7019 u108 108),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z621,(R Z4442 u112 112),Z7621,Z621⟩,⟨Z1239,(R (R Z5177 u78 78) u112 112),Z1239,Z1239⟩,⟨Z2222,Z6672,Z2222,Z2222⟩,⟨Z3207,(R Z7113 u71 71),Z3207,Z3207⟩⟩,⟨⟨Z790,(R Z4780 u8 8),(R Z7779 u108 108),Z790⟩,⟨(R u91 Z1422 91),(R Z5491 u112 112),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2439,Z6813,Z2439,Z2439⟩,⟨Z3355,(R (R Z7244 u52 52) u116 116),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3750,Z7387,(R Z162 u8 8)⟩,⟨Z1036,Z4922,Z1036,Z1036⟩,⟨(R u91 Z1590 91),(R Z6076 u108 108),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2853,(R (R Z6942 u52 52) u116 116),Z2853,Z2853⟩⟩,⟨⟨Z484,(R Z4130 u78 78),Z7533,Z484⟩,⟨Z1139,(R Z5090 u78 78),Z1139,Z1139⟩,⟨(R u101 Z1897 101),Z6428,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7035,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z675,Z4582,Z7642,Z675⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5215 u112 112),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2240,Z6722,Z2240,Z2240⟩,⟨Z3258,(R (R Z7157 u71 71) u108 108),Z3258,Z3258⟩⟩,⟨⟨(R Z828 u112 112),(R Z4805 u8 8),(R (R (R Z7819 u52 52) u108 108) u116 116),(R Z828 u112 112)⟩,⟨Z1473,(R Z5601 u112 112),Z1473,Z1473⟩,⟨(R Z2537 u97 97),Z6837,(R Z2537 u97 97),(R Z2537 u97 97)⟩,⟨Z3415,(R (R Z7279 u52 52) u116 116),Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3493,Z7304,(R u1 Z15 1)⟩,⟨Z911,(R Z4847 u8 8),Z7840,Z911⟩,⟨Z1507,(R Z5771 u112 112),Z1507,Z1507⟩,⟨(R u101 Z2729 101),Z6876,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z192,Z3859,Z7425,Z192⟩,⟨Z1086,Z4988,Z1086,Z1086⟩,⟨Z1640,(R (R (R Z6156 u52 52) u71 71) u116 116),Z1640,Z1640⟩,⟨Z2900,Z6968,Z2900,Z2900⟩⟩,⟨⟨(R u91 Z550 91),Z4218,Z7566,(R u91 Z550 91)⟩,⟨(R Z1195 u71 71),(R Z5125 u78 78),(R Z1195 u71 71),(R Z1195 u71 71)⟩,⟨(R (R u104 (R Z2061 u102 102) 104) u112 112),(R Z6508 u108 108),(R (R u104 (R Z2061 u102 102) 104) u112 112),(R (R u104 (R Z2061 u102 102) 104) u112 112)⟩,⟨(R u121 Z3143 121),(R Z7067 u71 71),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z728,(R Z4736 u8 8),Z7679,Z728⟩,⟨Z1358,Z5420,Z1358,Z1358⟩,⟨Z2348,(R Z6757 u108 108),Z2348,Z2348⟩,⟨Z3279,Z7191,Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3564,(R Z7336 u108 108),(R u1 Z38 1)⟩,⟨Z933,(R Z4880 u8 8),Z933,Z933⟩,⟨Z1527,Z5968,Z1527,Z1527⟩,⟨Z2783,Z6905,Z2783,Z2783⟩⟩,⟨⟨Z390,Z3884,(R Z7471 u108 108),Z390⟩,⟨Z1105,(R Z5039 u112 112),Z1105,Z1105⟩,⟨Z1658,Z6272,Z1658,Z1658⟩,⟨(R u121 Z2941 121),Z6989,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z596,Z4358,(R (R Z7601 u52 52) u116 116),Z596⟩,⟨(R Z1224 u8 8),(R Z5155 u78 78),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2162,(R Z6642 u108 108),Z2162,Z2162⟩,⟨Z3194,(R (R (R Z7091 u52 52) u71 71) u116 116),Z3194,Z3194⟩⟩,⟨⟨(R Z772 u71 71),(R (R Z4762 u8 8) u78 78),(R Z7716 u108 108),(R Z772 u71 71)⟩,⟨(R u91 Z1391 91),(R Z5457 u112 112),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2420,Z6790,Z2420,Z2420⟩,⟨(R Z3313 u112 112),Z7225,(R Z3313 u112 112),(R Z3313 u112 112)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3620,Z7367,(R u1 Z92 1)⟩,⟨Z985,(R Z4906 u78 78),Z985,Z985⟩,⟨Z1553,Z6040,Z1553,Z1553⟩,⟨Z2815,(R Z6925 u108 108),Z2815,Z2815⟩⟩,⟨⟨(R u65 Z441 65),Z4062,Z7501,(R u65 Z441 65)⟩,⟨Z1127,(R Z5073 u78 78),Z1127,Z1127⟩,⟨(R Z1813 u97 97),Z6350,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u121 Z2977 121),(R (R Z7023 u52 52) u116 116),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R (R Z642 u5 5) u45 45),Z4502,Z7626,(R (R Z642 u5 5) u45 45)⟩,⟨Z1243,(R Z5187 u78 78),Z1243,Z1243⟩,⟨Z2228,Z6684,Z2228,Z2228⟩,⟨Z3211,(R (R Z7121 u71 71) u108 108),Z3211,Z3211⟩⟩,⟨⟨(R Z799 u8 8),(R Z4784 u8 8),(R (R Z7783 u52 52) u116 116),(R Z799 u8 8)⟩,⟨(R u91 Z1426 91),Z5505,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2447,Z6820,Z2447,Z2447⟩,⟨Z3373,Z7260,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3756,(R (R Z7392 u52 52) u116 116),(R Z167 u8 8)⟩,⟨(R Z1040 u116 116),(R Z4945 u112 112),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u91 Z1597 91),(R (R Z6086 u52 52) u116 116),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2857,Z6947,Z2857,Z2857⟩⟩,⟨⟨Z495,(R Z4146 u78 78),(R Z7546 u108 108),Z495⟩,⟨Z1143,(R (R Z5095 u78 78) u112 112),Z1143,Z1143⟩,⟨(R (R u101 (R Z1904 u97 97) 101) u102 102),Z6438,(R (R u101 (R Z1904 u97 97) 101) u102 102),(R (R u101 (R Z1904 u97 97) 101) u102 102)⟩,⟨(R Z3074 u52 52),(R Z7039 u71 71),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z679,(R Z4622 u112 112),(R (R Z7656 u52 52) u116 116),Z679⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5282,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2245,Z6728,Z2245,Z2245⟩,⟨Z3263,(R (R (R Z7163 u52 52) u71 71) u116 116),Z3263,Z3263⟩⟩,⟨⟨(R u1 Z849 1),(R Z4812 u8 8),(R (R (R Z7823 u52 52) u108 108) u116 116),(R u1 Z849 1)⟩,⟨Z1482,Z5677,Z1482,Z1482⟩,⟨Z2574,(R (R Z6852 u52 52) u116 116),Z2574,Z2574⟩,⟨Z3437,(R (R Z7283 u52 52) u116 116),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3510,(R Z7313 u108 108),(R u65 Z21 65)⟩,⟨Z918,(R Z4856 u8 8),Z7848,Z918⟩,⟨Z1511,(R Z5820 u112 112),Z1511,Z1511⟩,⟨(R u101 Z2738 101),Z6881,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u101 (R u65 Z239 65) 101),Z3863,(R (R Z7430 u52 52) u116 116),(R u101 (R u65 Z239 65) 101)⟩,⟨Z1093,Z5017,Z1093,Z1093⟩,⟨Z1644,(R Z6168 u71 71),Z1644,Z1644⟩,⟨(R u57 Z2915 57),Z6973,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u91 Z558 91),Z4246,Z7572,(R u91 Z558 91)⟩,⟨(R Z1200 u71 71),(R (R Z5131 u78 78) u112 112),(R Z1200 u71 71),(R Z1200 u71 71)⟩,⟨(R u121 Z2100 121),(R (R Z6520 u52 52) u116 116),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z3155,(R Z7071 u71 71),Z3155,Z3155⟩⟩,⟨⟨Z737,(R Z4741 u8 8),(R (R Z7683 u52 52) u116 116),Z737⟩,⟨(R u91 Z1378 91),Z5431,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R (R (R Z2377 u78 78) u102 102) u112 112),Z6761,(R (R (R Z2377 u78 78) u102 102) u112 112),(R (R (R Z2377 u78 78) u102 102) u112 112)⟩,⟨Z3283,Z7197,Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3589,Z7340,(R u65 Z62 65)⟩,⟨(R u27 Z941 27),(R (R Z4886 u8 8) u112 112),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1533,(R Z6002 u108 108),Z1533,Z1533⟩,⟨Z2790,Z6911,Z2790,Z2790⟩⟩,⟨⟨(R u104 Z394 104),(R Z3990 u8 8),(R (R Z7479 u52 52) u116 116),(R u104 Z394 104)⟩,⟨Z1109,(R Z5059 u78 78),Z1109,Z1109⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u102 102),Z6298,(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R u98 (R Z1759 u97 97) 98) u102 102)⟩,⟨(R u121 Z2945 121),Z7004,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z608,Z4378,(R Z7613 u108 108),Z608⟩,⟨Z1230,(R Z5163 u78 78),Z1230,Z1230⟩,⟨Z2175,(R Z6652 u108 108),Z2175,Z2175⟩,⟨Z3199,(R (R Z7100 u71 71) u108 108),Z3199,Z3199⟩⟩,⟨⟨Z777,(R Z4768 u8 8),Z7721,Z777⟩,⟨(R u27 Z1395 27),Z5468,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2429 u112 112),Z6800,(R Z2429 u112 112),(R Z2429 u112 112)⟩,⟨Z3319,Z7232,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3651,(R (R (R Z7379 u52 52) u108 108) u116 116),(R u65 Z116 65)⟩,⟨(R Z1014 u52 52),(R Z4911 u78 78),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u27 Z1565 27),Z6050,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2834,Z6929,Z2834,Z2834⟩⟩,⟨⟨Z455,Z4082,Z7507,Z455⟩,⟨Z1131,(R (R Z5081 u78 78) u112 112),Z1131,Z1131⟩,⟨Z1818,(R Z6376 u108 108),Z1818,Z1818⟩,⟨(R u121 Z2981 121),(R (R Z7027 u52 52) u116 116),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z665 u78 78),(R Z4526 u112 112),Z7630,(R Z665 u78 78)⟩,⟨Z1247,(R Z5192 u78 78),Z1247,Z1247⟩,⟨Z2232,(R (R Z6698 u52 52) u116 116),Z2232,Z2232⟩,⟨Z3237,(R Z7140 u71 71),Z3237,Z3237⟩⟩,⟨⟨Z808,(R (R Z4792 u8 8) u112 112),(R (R Z7787 u52 52) u116 116),Z808⟩,⟨(R u91 Z1430 91),(R Z5535 u112 112),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2458,(R (R Z6825 u52 52) u116 116),Z2458,Z2458⟩,⟨Z3382,Z7264,Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z176,Z3762,Z7397,Z176⟩,⟨Z1053,Z4955,Z1053,Z1053⟩,⟨Z1621,Z6094,Z1621,Z1621⟩,⟨Z2863,Z6953,Z2863,Z2863⟩⟩,⟨⟨(R Z506 u78 78),(R (R Z4162 u78 78) u112 112),(R Z7550 u108 108),(R Z506 u78 78)⟩,⟨Z1147,(R Z5100 u78 78),Z1147,Z1147⟩,⟨(R u104 (R u101 Z1985 101) 104),(R Z6468 u108 108),(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,⟨(R Z3100 u116 116),(R Z7048 u71 71),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z683,(R Z4658 u112 112),(R Z7667 u108 108),Z683⟩,⟨Z1330,(R Z5294 u112 112),Z1330,Z1330⟩,⟨(R u101 Z2310 101),(R Z6732 u71 71),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3267,(R (R (R Z7169 u52 52) u71 71) u116 116),Z3267,Z3267⟩⟩,⟨⟨(R u65 Z868 65),(R Z4816 u8 8),(R (R (R Z7828 u52 52) u108 108) u116 116),(R u65 Z868 65)⟩,⟨Z1494,(R Z5725 u112 112),Z1494,Z1494⟩,⟨(R u98 Z2586 98),(R Z6863 u108 108),(R u98 Z2586 98),(R u98 Z2586 98)⟩,⟨Z3446,(R (R Z7287 u52 52) u116 116),Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3519,Z7320,(R u65 Z26 65)⟩,⟨Z924,(R (R Z4861 u8 8) u112 112),Z924,Z924⟩,⟨Z1515,(R Z5847 u112 112),Z1515,Z1515⟩,⟨(R u101 Z2746 101),(R (R Z6894 u71 71) u108 108),(R u101 Z2746 101),(R u101 Z2746 101)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z3874,Z7438,(R (R Z295 u78 78) u102 102)⟩,⟨Z1097,Z5021,Z1097,Z1097⟩,⟨Z1650,(R (R Z6218 u52 52) u116 116),Z1650,Z1650⟩,⟨(R u121 Z2933 121),(R (R Z6978 u52 52) u116 116),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z578,(R Z4286 u112 112),Z7577,Z578⟩,⟨Z1206,(R Z5137 u78 78),Z1206,Z1206⟩,⟨(R Z2112 u97 97),(R (R Z6586 u52 52) u116 116),(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨Z3178,(R Z7077 u71 71),Z3178,Z3178⟩⟩,⟨⟨Z751,(R (R Z4752 u8 8) u78 78),(R Z7698 u108 108),Z751⟩,⟨(R u91 Z1382 91),Z5440,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2382,Z6773,Z2382,Z2382⟩,⟨Z3294,Z7206,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3601,(R Z7346 u108 108),(R u65 Z66 65)⟩,⟨(R u91 Z967 91),(R Z4898 u8 8),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1541,(R (R Z6014 u52 52) u116 116),Z1541,Z1541⟩,⟨(R Z2800 u102 102),Z6915,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u104 Z398 104),(R Z4014 u8 8),Z7489,(R u104 Z398 104)⟩,⟨Z1113,(R Z5065 u78 78),Z1113,Z1113⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),(R Z6321 u108 108),(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,⟨(R u57 Z2949 57),Z7008,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z615 u108 108),(R Z4394 u112 112),(R Z7617 u108 108),(R Z615 u108 108)⟩,⟨Z1235,(R (R Z5172 u78 78) u112 112),Z1235,Z1235⟩,⟨(R Z2217 u108 108),Z6662,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨Z3203,(R Z7106 u71 71),Z3203,Z3203⟩⟩,⟨⟨Z783,(R Z4774 u8 8),(R (R Z7729 u52 52) u116 116),Z783⟩,⟨(R u27 Z1402 27),Z5478,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R Z2433 u112 112),Z6807,(R Z2433 u112 112),(R Z2433 u112 112)⟩,⟨Z3341,Z7237,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3743,Z7383,(R u65 Z130 65)⟩,⟨Z1026,(R Z4917 u78 78),Z1026,Z1026⟩,⟨(R u91 Z1580 91),Z6058,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2840,Z6934,Z2840,Z2840⟩⟩,⟨⟨Z475,Z4110,(R Z7515 u108 108),Z475⟩,⟨Z1135,(R Z5086 u78 78),Z1135,Z1135⟩,⟨(R u104 Z1851 104),Z6402,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7031 u52 52) u116 116),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z670,Z4546,Z7637,Z670⟩,⟨Z1251,(R Z5201 u112 112),Z1251,Z1251⟩,⟨Z2236,Z6717,Z2236,Z2236⟩,⟨Z3246,(R (R Z7153 u71 71) u108 108),Z3246,Z3246⟩⟩,⟨⟨(R Z824 u78 78),(R Z4801 u8 8),(R (R Z7792 u52 52) u116 116),(R Z824 u78 78)⟩,⟨Z1455,Z5548,Z1455,Z1455⟩,⟨(R u121 Z2523 121),(R Z6832 u108 108),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3388,(R Z7275 u108 108),Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z184,Z3811,Z7405,Z184⟩,⟨(R (R Z1067 u5 5) u53 53),Z4964,(R (R Z1067 u5 5) u53 53),(R (R Z1067 u5 5) u53 53)⟩,⟨Z1627,(R Z6110 u71 71),Z1627,Z1627⟩,⟨(R (R Z2884 u40 40) u52 52),Z6957,(R (R Z2884 u40 40) u52 52),(R (R Z2884 u40 40) u52 52)⟩⟩,⟨⟨(R Z510 u78 78),(R Z4178 u78 78),Z7554,(R Z510 u78 78)⟩,⟨Z1158,(R (R Z5108 u78 78) u112 112),Z1158,Z1158⟩,⟨(R u101 Z1996 101),Z6476,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u57 Z3106 57),(R Z7055 u71 71),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z687,Z4710,(R Z7671 u108 108),Z687⟩,⟨Z1350,Z5354,Z1350,Z1350⟩,⟨(R u101 Z2317 101),(R (R Z6741 u71 71) u108 108),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3271,Z7177,Z3271,Z3271⟩⟩,⟨⟨Z894,(R Z4823 u8 8),(R Z7832 u108 108),Z894⟩,⟨Z1499,(R Z5735 u112 112),Z1499,Z1499⟩,⟨Z2620,(R Z6867 u108 108),Z2620,Z2620⟩,⟨Z3469,Z7291,Z3469,Z3469⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3488,(R Z7300 u108 108),(R u1 Z6 1)⟩,⟨Z906,(R (R Z4842 u8 8) u112 112),(R (R Z7837 u52 52) u116 116),Z906⟩,⟨Z1504,Z5751,Z1504,Z1504⟩,⟨(R Z2642 u116 116),Z6872,(R Z2642 u116 116),(R Z2642 u116 116)⟩⟩,⟨⟨Z189,Z3832,(R Z7416 u108 108),Z189⟩,⟨Z1073,(R Z4972 u112 112),Z1073,Z1073⟩,⟨Z1634,(R Z6150 u71 71),Z1634,Z1634⟩,⟨Z2894,Z6965,Z2894,Z2894⟩⟩,⟨⟨(R u91 Z544 91),Z4206,(R (R Z7561 u52 52) u116 116),(R u91 Z544 91)⟩,⟨Z1178,(R Z5115 u78 78),Z1178,Z1178⟩,⟨(R (R u104 (R Z2058 u102 102) 104) u112 112),Z6492,(R (R u104 (R Z2058 u102 102) 104) u112 112),(R (R u104 (R Z2058 u102 102) 104) u112 112)⟩,⟨(R u121 Z3137 121),(R (R (R Z7064 u52 52) u71 71) u116 116),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z694,Z4730,Z7676,Z694⟩,⟨Z1355,(R Z5390 u112 112),Z1355,Z1355⟩,⟨Z2341,Z6752,Z2341,Z2341⟩,⟨Z3276,Z7185,Z3276,Z3276⟩⟩⟩,⟨⟨⟨Z35,Z3547,Z7329,Z35⟩,⟨Z930,(R Z4874 u8 8),Z930,Z930⟩,⟨Z1524,(R Z5852 u112 112),Z1524,Z1524⟩,⟨(R Z2775 u53 53),Z6901,(R Z2775 u53 53),(R Z2775 u53 53)⟩⟩,⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),Z3881,(R Z7468 u108 108),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨Z1102,Z5033,Z1102,Z1102⟩,⟨Z1655,Z6260,Z1655,Z1655⟩,⟨(R u121 Z2938 121),(R Z6985 u108 108),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z591,Z4330,Z7586,Z591⟩,⟨Z1216,(R Z5145 u78 78),Z1216,Z1216⟩,⟨(R u98 Z2152 98),(R Z6636 u108 108),(R u98 Z2152 98),(R u98 Z2152 98)⟩,⟨Z3187,(R Z7084 u71 71),Z3187,Z3187⟩⟩,⟨⟨Z763,(R (R Z4759 u8 8) u78 78),(R Z7713 u108 108),Z763⟩,⟨(R u91 Z1388 91),Z5454,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R (R Z2403 u39 39) u45 45),(R Z6786 u108 108),(R (R Z2403 u39 39) u45 45),(R (R Z2403 u39 39) u45 45)⟩,⟨Z3305,(R Z7220 u108 108),Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3615,(R Z7363 u108 108),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u91 Z979 91),(R Z4903 u8 8),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R Z1550 u78 78),Z6028,(R Z1550 u78 78),(R Z1550 u78 78)⟩,⟨Z2806,Z6920,Z2806,Z2806⟩⟩,⟨⟨(R u1 Z417 1),(R Z4046 u8 8),(R (R Z7497 u52 52) u116 116),(R u1 Z417 1)⟩,⟨Z1124,(R Z5070 u78 78),Z1124,Z1124⟩,⟨Z1799,(R (R Z6334 u52 52) u116 116),Z1799,Z1799⟩,⟨(R u121 Z2974 121),(R Z7020 u108 108),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z624,Z4462,(R (R Z7623 u52 52) u116 116),Z624⟩,⟨Z1240,(R Z5180 u78 78),Z1240,Z1240⟩,⟨Z2224,(R (R Z6674 u52 52) u116 116),Z2224,Z2224⟩,⟨Z3208,(R (R (R Z7114 u52 52) u71 71) u116 116),Z3208,Z3208⟩⟩,⟨⟨Z793,(R Z4781 u8 8),(R Z7780 u108 108),Z793⟩,⟨(R u91 Z1423 91),(R Z5492 u112 112),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2441,(R (R Z6814 u52 52) u116 116),Z2441,Z2441⟩,⟨Z3357,Z7245,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3752,(R (R Z7388 u52 52) u116 116),(R Z163 u8 8)⟩,⟨(R Z1037 u116 116),Z4923,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u91 Z1591 91),Z6080,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2854,Z6943,Z2854,Z2854⟩⟩,⟨⟨Z485,(R Z4134 u78 78),(R (R Z7535 u52 52) u116 116),Z485⟩,⟨Z1140,(R Z5091 u78 78),Z1140,Z1140⟩,⟨(R u101 Z1901 101),Z6432,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z3052,Z7036,Z3052,Z3052⟩⟩,⟨⟨Z676,(R Z4594 u112 112),(R Z7653 u108 108),Z676⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5221,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2241,(R Z6724 u108 108),Z2241,Z2241⟩,⟨Z3259,(R Z7158 u71 71),Z3259,Z3259⟩⟩,⟨⟨(R (R Z829 u78 78) u112 112),(R (R Z4806 u8 8) u112 112),(R Z7820 u108 108),(R (R Z829 u78 78) u112 112)⟩,⟨Z1475,(R Z5636 u112 112),Z1475,Z1475⟩,⟨Z2541,(R Z6849 u108 108),Z2541,Z2541⟩,⟨Z3417,Z7280,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3495,Z7305,(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨Z913,(R Z4848 u8 8),(R (R Z7843 u52 52) u116 116),Z913⟩,⟨Z1508,(R Z5789 u112 112),Z1508,Z1508⟩,⟨(R u101 Z2732 101),(R (R Z6878 u52 52) u116 116),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z193,Z3860,(R Z7427 u108 108),Z193⟩,⟨Z1089,(R Z5005 u112 112),Z1089,Z1089⟩,⟨Z1641,(R Z6158 u71 71),Z1641,Z1641⟩,⟨(R u104 Z2901 104),Z6969,(R u104 Z2901 104),(R u104 Z2901 104)⟩⟩,⟨⟨(R u91 Z554 91),Z4222,Z7567,(R u91 Z554 91)⟩,⟨(R Z1197 u71 71),(R Z5127 u78 78),(R Z1197 u71 71),(R Z1197 u71 71)⟩,⟨(R (R u104 (R Z2063 u102 102) 104) u112 112),Z6510,(R (R u104 (R Z2063 u102 102) 104) u112 112),(R (R u104 (R Z2063 u102 102) 104) u112 112)⟩,⟨(R u121 Z3144 121),(R Z7068 u71 71),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z731,(R Z4737 u8 8),Z7680,Z731⟩,⟨(R u27 Z1363 27),Z5421,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R Z2352 u45 45),Z6758,(R Z2352 u45 45),(R Z2352 u45 45)⟩,⟨Z3280,Z7193,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3572,Z7337,(R u1 Z40 1)⟩,⟨Z934,(R Z4882 u8 8),Z934,Z934⟩,⟨Z1528,Z5984,Z1528,Z1528⟩,⟨Z2784,Z6906,Z2784,Z2784⟩⟩,⟨⟨Z391,(R Z3974 u8 8),(R Z7472 u108 108),Z391⟩,⟨Z1106,Z5053,Z1106,Z1106⟩,⟨(R u98 Z1752 98),Z6276,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R u121 Z2942 121),Z6990,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z602,Z4362,Z7602,Z602⟩,⟨(R Z1225 u8 8),(R Z5159 u78 78),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u98 Z2163 98),(R Z6644 u108 108),(R u98 Z2163 98),(R u98 Z2163 98)⟩,⟨Z3195,(R Z7093 u71 71),Z3195,Z3195⟩⟩,⟨⟨(R Z774 u71 71),(R (R Z4765 u8 8) u78 78),(R Z7717 u108 108),(R Z774 u71 71)⟩,⟨(R u91 Z1392 91),Z5461,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2421,Z6793,Z2421,Z2421⟩,⟨(R Z3314 u112 112),Z7226,(R Z3314 u112 112),(R Z3314 u112 112)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3642,Z7368,(R u1 Z99 1)⟩,⟨Z989,(R Z4907 u78 78),Z989,Z989⟩,⟨(R u27 Z1554 27),Z6044,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2824,Z6926,Z2824,Z2824⟩⟩,⟨⟨(R u65 Z443 65),Z4066,Z7503,(R u65 Z443 65)⟩,⟨Z1128,(R Z5074 u78 78),Z1128,Z1128⟩,⟨(R Z1814 u97 97),Z6358,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u121 Z2978 121),Z7024,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R (R Z643 u5 5) u45 45),Z4506,(R (R Z7627 u52 52) u116 116),(R (R Z643 u5 5) u45 45)⟩,⟨Z1244,(R Z5188 u78 78),Z1244,Z1244⟩,⟨Z2229,Z6688,Z2229,Z2229⟩,⟨Z3219,(R Z7122 u71 71),Z3219,Z3219⟩⟩,⟨⟨(R Z801 u8 8),(R Z4787 u8 8),Z7784,(R Z801 u8 8)⟩,⟨(R u91 Z1427 91),Z5507,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2448,(R Z6822 u108 108),Z2448,Z2448⟩,⟨Z3375,(R (R Z7261 u52 52) u116 116),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z172,Z3757,(R (R Z7393 u52 52) u116 116),Z172⟩,⟨(R Z1041 u116 116),Z4951,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u91 Z1598 91),(R (R Z6088 u52 52) u116 116),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2858,Z6948,Z2858,Z2858⟩⟩,⟨⟨Z499,(R Z4150 u78 78),(R Z7547 u108 108),Z499⟩,⟨Z1144,(R Z5096 u78 78),Z1144,Z1144⟩,⟨(R u38 (R u37 Z1913 37) 38),Z6442,(R u38 (R u37 Z1913 37) 38),(R u38 (R u37 Z1913 37) 38)⟩,⟨Z3075,(R Z7042 u71 71),Z3075,Z3075⟩⟩,⟨⟨Z680,Z4638,Z7657,Z680⟩,⟨Z1307,(R Z5285 u112 112),Z1307,Z1307⟩,⟨Z2247,Z6729,Z2247,Z2247⟩,⟨Z3264,(R Z7165 u71 71),Z3264,Z3264⟩⟩,⟨⟨(R u65 Z859 65),(R Z4813 u8 8),(R Z7824 u108 108),(R u65 Z859 65)⟩,⟨Z1483,Z5709,Z1483,Z1483⟩,⟨(R u98 Z2577 98),Z6853,(R u98 Z2577 98),(R u98 Z2577 98)⟩,⟨Z3441,Z7284,Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3512,(R (R Z7316 u52 52) u116 116),(R u65 Z22 65)⟩,⟨Z920,(R Z4857 u8 8),(R (R Z7849 u52 52) u116 116),Z920⟩,⟨Z1512,(R Z5822 u112 112),Z1512,Z1512⟩,⟨(R u101 Z2740 101),Z6883,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z247,Z3866,Z7432,Z247⟩,⟨Z1094,Z5018,Z1094,Z1094⟩,⟨Z1646,Z6188,Z1646,Z1646⟩,⟨(R u121 Z2930 121),(R Z6975 u108 108),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z560,Z4250,Z7573,Z560⟩,⟨Z1201,(R Z5132 u78 78),Z1201,Z1201⟩,⟨(R u121 Z2102 121),Z6580,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z3158,(R Z7073 u71 71),Z3158,Z3158⟩⟩,⟨⟨Z738,(R Z4743 u8 8),(R (R Z7684 u52 52) u116 116),Z738⟩,⟨(R u91 Z1379 91),Z5432,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R (R (R Z2379 u78 78) u102 102) u112 112),Z6762,(R (R (R Z2379 u78 78) u102 102) u112 112),(R (R (R Z2379 u78 78) u102 102) u112 112)⟩,⟨Z3284,(R (R Z7198 u52 52) u116 116),Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3591,Z7341,(R u65 Z63 65)⟩,⟨(R u27 Z945 27),(R (R Z4887 u8 8) u112 112),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1535,(R Z6004 u108 108),Z1535,Z1535⟩,⟨Z2792,Z6912,Z2792,Z2792⟩⟩,⟨⟨(R u104 Z395 104),(R Z3994 u8 8),(R (R Z7483 u52 52) u116 116),(R u104 Z395 104)⟩,⟨Z1110,(R Z5060 u78 78),Z1110,Z1110⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u102 102),Z6300,(R (R u98 (R Z1760 u97 97) 98) u102 102),(R (R u98 (R Z1760 u97 97) 98) u102 102)⟩,⟨Z2946,(R (R Z7005 u52 52) u116 116),Z2946,Z2946⟩⟩,⟨⟨Z612,Z4382,(R (R (R Z7614 u52 52) u108 108) u116 116),Z612⟩,⟨Z1231,(R (R Z5165 u78 78) u112 112),Z1231,Z1231⟩,⟨Z2207,Z6656,Z2207,Z2207⟩,⟨Z3200,(R Z7101 u71 71),Z3200,Z3200⟩⟩,⟨⟨Z778,(R Z4769 u8 8),(R (R Z7723 u52 52) u116 116),Z778⟩,⟨(R u27 Z1399 27),Z5470,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2430 u112 112),(R (R Z6802 u52 52) u116 116),(R Z2430 u112 112),(R Z2430 u112 112)⟩,⟨Z3320,Z7233,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3725,(R Z7380 u108 108),(R u65 Z117 65)⟩,⟨Z1016,(R Z4913 u78 78),Z1016,Z1016⟩,⟨(R u27 Z1566 27),Z6053,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2836,Z6930,Z2836,Z2836⟩⟩,⟨⟨Z459,Z4086,(R (R Z7508 u52 52) u116 116),Z459⟩,⟨Z1132,(R Z5082 u78 78),Z1132,Z1132⟩,⟨Z1827,(R (R Z6386 u52 52) u116 116),Z1827,Z1827⟩,⟨(R u121 Z2982 121),Z7028,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z666 u78 78),Z4534,Z7631,(R Z666 u78 78)⟩,⟨Z1248,Z5195,Z1248,Z1248⟩,⟨Z2233,Z6702,Z2233,Z2233⟩,⟨Z3239,(R (R (R Z7141 u52 52) u71 71) u116 116),Z3239,Z3239⟩⟩,⟨⟨Z809,(R Z4796 u8 8),Z7788,Z809⟩,⟨Z1446,Z5538,Z1446,Z1446⟩,⟨(R Z2461 u40 40),Z6826,(R Z2461 u40 40),(R Z2461 u40 40)⟩,⟨Z3384,(R Z7272 u108 108),Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z178,Z3763,Z7398,Z178⟩,⟨(R Z1063 u5 5),Z4957,(R Z1063 u5 5),(R Z1063 u5 5)⟩,⟨Z1622,Z6096,Z1622,Z1622⟩,⟨Z2868,Z6954,Z2868,Z2868⟩⟩,⟨⟨(R Z507 u78 78),(R Z4166 u78 78),(R Z7551 u108 108),(R Z507 u78 78)⟩,⟨Z1148,(R Z5101 u78 78),Z1148,Z1148⟩,⟨(R u104 (R u101 Z1986 101) 104),Z6469,(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨(R Z3101 u108 108),(R (R (R Z7049 u52 52) u71 71) u116 116),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z684,(R Z4662 u112 112),(R Z7668 u108 108),Z684⟩,⟨Z1344,Z5313,Z1344,Z1344⟩,⟨(R u101 Z2311 101),(R Z6733 u71 71),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3268,(R Z7172 u71 71),Z3268,Z3268⟩⟩,⟨⟨(R u65 Z875 65),(R Z4818 u8 8),(R (R (R Z7829 u52 52) u108 108) u116 116),(R u65 Z875 65)⟩,⟨Z1495,Z5729,Z1495,Z1495⟩,⟨(R u98 Z2587 98),(R Z6864 u108 108),(R u98 Z2587 98),(R u98 Z2587 98)⟩,⟨Z3447,(R (R Z7288 u52 52) u116 116),Z3447,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3521,Z7321,(R u65 Z28 65)⟩,⟨Z925,(R Z4865 u8 8),Z925,Z925⟩,⟨Z1517,(R Z5848 u112 112),Z1517,Z1517⟩,⟨Z2748,(R Z6895 u71 71),Z2748,Z2748⟩⟩,⟨⟨(R Z296 u102 102),Z3875,(R (R Z7440 u52 52) u116 116),(R Z296 u102 102)⟩,⟨Z1098,(R Z5022 u112 112),Z1098,Z1098⟩,⟨Z1651,Z6224,Z1651,Z1651⟩,⟨(R u121 Z2934 121),Z6979,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z580,Z4302,(R Z7581 u108 108),Z580⟩,⟨Z1208,(R Z5138 u78 78),Z1208,Z1208⟩,⟨Z2117,Z6592,Z2117,Z2117⟩,⟨Z3180,(R (R (R Z7078 u52 52) u71 71) u116 116),Z3180,Z3180⟩⟩,⟨⟨Z753,(R (R Z4753 u8 8) u78 78),Z7699,Z753⟩,⟨(R u91 Z1383 91),Z5443,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2388,Z6774,Z2388,Z2388⟩,⟨Z3295,(R Z7208 u108 108),Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3602,Z7347,(R u65 Z67 65)⟩,⟨(R u91 Z970 91),(R Z4899 u8 8),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1544,(R (R Z6016 u52 52) u116 116),Z1544,Z1544⟩,⟨(R Z2802 u102 102),Z6916,(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨(R u104 Z399 104),(R Z4018 u8 8),Z7490,(R u104 Z399 104)⟩,⟨Z1114,(R (R Z5066 u78 78) u112 112),Z1114,Z1114⟩,⟨Z1765,(R Z6323 u108 108),Z1765,Z1765⟩,⟨(R u57 Z2950 57),(R Z7016 u108 108),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z616 u108 108),Z4406,Z7618,(R Z616 u108 108)⟩,⟨Z1236,(R (R Z5174 u78 78) u112 112),Z1236,Z1236⟩,⟨(R Z2219 u108 108),Z6664,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨Z3204,(R Z7109 u71 71),Z3204,Z3204⟩⟩,⟨⟨Z784,(R Z4775 u8 8),(R Z7776 u108 108),Z784⟩,⟨(R u27 Z1403 27),(R Z5481 u112 112),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2434,Z6809,Z2434,Z2434⟩,⟨Z3351,Z7239,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R Z139 u71 71),Z3745,(R (R Z7384 u52 52) u116 116),(R Z139 u71 71)⟩,⟨Z1027,(R Z4918 u78 78),Z1027,Z1027⟩,⟨(R u91 Z1584 91),Z6060,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2841,Z6935,Z2841,Z2841⟩⟩,⟨⟨Z480,Z4114,(R (R Z7518 u52 52) u116 116),Z480⟩,⟨Z1136,(R Z5087 u78 78),Z1136,Z1136⟩,⟨(R u104 (R u98 Z1857 98) 104),Z6406,(R u104 (R u98 Z1857 98) 104),(R u104 (R u98 Z1857 98) 104)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7032 u52 52) u116 116),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z672,Z4550,Z7638,Z672⟩,⟨Z1252,Z5204,Z1252,Z1252⟩,⟨Z2237,Z6718,Z2237,Z2237⟩,⟨Z3247,(R (R (R (R Z7154 u52 52) u71 71) u108 108) u116 116),Z3247,Z3247⟩⟩,⟨⟨(R (R Z825 u78 78) u112 112),(R Z4802 u8 8),Z7794,(R (R Z825 u78 78) u112 112)⟩,⟨Z1467,(R Z5559 u112 112),Z1467,Z1467⟩,⟨(R u121 Z2525 121),Z6833,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3390,(R Z7276 u108 108),Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z185,Z3823,(R (R Z7407 u52 52) u116 116),Z185⟩,⟨(R (R Z1068 u5 5) u53 53),Z4965,(R (R Z1068 u5 5) u53 53),(R (R Z1068 u5 5) u53 53)⟩,⟨Z1628,(R Z6118 u71 71),Z1628,Z1628⟩,⟨Z2887,Z6959,Z2887,Z2887⟩⟩,⟨⟨(R Z511 u78 78),(R Z4182 u78 78),Z7555,(R Z511 u78 78)⟩,⟨Z1160,(R Z5109 u78 78),Z1160,Z1160⟩,⟨(R u101 Z1998 101),(R (R Z6478 u52 52) u116 116),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u57 Z3112 57),(R Z7056 u71 71),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z688,Z4714,(R Z7672 u108 108),Z688⟩,⟨Z1351,(R Z5375 u112 112),Z1351,Z1351⟩,⟨(R u101 Z2320 101),(R Z6743 u71 71),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3272,(R Z7181 u108 108),Z3272,Z3272⟩⟩,⟨⟨Z896,(R Z4824 u8 8),(R (R Z7833 u52 52) u116 116),Z896⟩,⟨Z1500,(R Z5736 u112 112),Z1500,Z1500⟩,⟨Z2632,(R Z6868 u108 108),Z2632,Z2632⟩,⟨Z3470,Z7292,Z3470,Z3470⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3489,Z7301,(R u1 Z9 1)⟩,⟨Z908,(R Z4845 u8 8),(R (R Z7838 u52 52) u116 116),Z908⟩,⟨Z1505,(R Z5761 u112 112),Z1505,Z1505⟩,⟨(R Z2644 u116 116),Z6873,(R Z2644 u116 116),(R Z2644 u116 116)⟩⟩,⟨⟨Z190,Z3854,Z7417,Z190⟩,⟨Z1075,(R Z4984 u112 112),Z1075,Z1075⟩,⟨Z1635,(R Z6152 u71 71),Z1635,Z1635⟩,⟨(R u104 Z2895 104),Z6966,(R u104 Z2895 104),(R u104 Z2895 104)⟩⟩,⟨⟨(R u91 Z546 91),Z4210,(R (R Z7562 u52 52) u116 116),(R u91 Z546 91)⟩,⟨Z1187,(R Z5116 u78 78),Z1187,Z1187⟩,⟨(R (R u104 (R Z2059 u102 102) 104) u112 112),Z6500,(R (R u104 (R Z2059 u102 102) 104) u112 112),(R (R u104 (R Z2059 u102 102) 104) u112 112)⟩,⟨(R u121 Z3138 121),(R Z7065 u71 71),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z724,(R (R Z4733 u8 8) u78 78),Z7677,Z724⟩,⟨Z1356,Z5394,Z1356,Z1356⟩,⟨Z2342,Z6753,Z2342,Z2342⟩,⟨Z3277,Z7186,Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3548,Z7330,(R u1 Z36 1)⟩,⟨Z931,(R Z4875 u8 8),Z931,Z931⟩,⟨Z1525,Z5870,Z1525,Z1525⟩,⟨Z2780,Z6902,Z2780,Z2780⟩⟩,⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),Z3882,(R Z7469 u108 108),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨Z1103,(R Z5036 u112 112),Z1103,Z1103⟩,⟨Z1656,(R Z6266 u108 108),Z1656,Z1656⟩,⟨(R u121 Z2939 121),Z6986,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z592,(R Z4342 u112 112),(R Z7598 u108 108),Z592⟩,⟨Z1219,(R Z5146 u78 78),Z1219,Z1219⟩,⟨(R u98 Z2160 98),(R (R (R Z6638 u52 52) u108 108) u116 116),(R u98 Z2160 98),(R u98 Z2160 98)⟩,⟨Z3192,(R (R Z7088 u71 71) u108 108),Z3192,Z3192⟩⟩,⟨⟨Z766,(R (R Z4760 u8 8) u78 78),(R (R (R Z7714 u52 52) u108 108) u116 116),Z766⟩,⟨(R u91 Z1389 91),Z5455,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R (R Z2404 u39 39) u45 45),Z6788,(R (R Z2404 u39 39) u45 45),(R (R Z2404 u39 39) u45 45)⟩,⟨Z3308,(R (R Z7223 u52 52) u116 116),Z3308,Z3308⟩⟩⟩,⟨⟨⟨Z88,Z3616,Z7364,Z88⟩,⟨(R u91 Z980 91),(R Z4904 u78 78),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z1551 u78 78),Z6036,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2811,Z6921,Z2811,Z2811⟩⟩,⟨⟨(R u65 Z434 65),(R Z4050 u78 78),Z7498,(R u65 Z434 65)⟩,⟨Z1125,(R Z5071 u78 78),Z1125,Z1125⟩,⟨Z1811,(R (R Z6336 u52 52) u116 116),Z1811,Z1811⟩,⟨(R u121 Z2975 121),(R Z7021 u108 108),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R Z639 u5 5),Z4470,Z7624,(R Z639 u5 5)⟩,⟨Z1241,(R Z5181 u78 78),Z1241,Z1241⟩,⟨Z2226,(R (R Z6676 u52 52) u116 116),Z2226,Z2226⟩,⟨Z3209,(R Z7116 u71 71),Z3209,Z3209⟩⟩,⟨⟨Z796,(R Z4782 u8 8),(R Z7781 u108 108),Z796⟩,⟨(R u91 Z1424 91),(R Z5493 u112 112),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2442,Z6815,Z2442,Z2442⟩,⟨Z3359,Z7246,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3753,Z7389,(R Z164 u8 8)⟩,⟨(R Z1038 u116 116),Z4927,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u91 Z1592 91),Z6082,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2855,Z6944,Z2855,Z2855⟩⟩,⟨⟨Z488,(R Z4138 u78 78),Z7536,Z488⟩,⟨Z1141,(R Z5092 u78 78),Z1141,Z1141⟩,⟨(R u101 Z1902 101),(R (R Z6434 u52 52) u116 116),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z3064,(R Z7037 u71 71),Z3064,Z3064⟩⟩,⟨⟨Z677,Z4610,Z7654,Z677⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5228 u112 112),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2242,Z6726,Z2242,Z2242⟩,⟨Z3260,(R (R (R Z7159 u52 52) u71 71) u116 116),Z3260,Z3260⟩⟩,⟨⟨Z830,(R Z4810 u8 8),(R Z7821 u108 108),Z830⟩,⟨Z1476,Z5647,Z1476,Z1476⟩,⟨(R (R Z2567 u34 34) u52 52),Z6850,(R (R Z2567 u34 34) u52 52),(R (R Z2567 u34 34) u52 52)⟩,⟨Z3432,Z7281,Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3508,Z7308,(R u65 Z19 65)⟩,⟨Z914,(R Z4851 u8 8),(R (R Z7844 u52 52) u116 116),Z914⟩,⟨Z1509,Z5793,Z1509,Z1509⟩,⟨(R u101 Z2734 101),(R (R Z6879 u52 52) u116 116),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3861,Z7428,(R u101 (R u65 Z227 65) 101)⟩,⟨Z1091,Z5013,Z1091,Z1091⟩,⟨Z1642,(R Z6162 u71 71),Z1642,Z1642⟩,⟨(R u104 Z2905 104),Z6970,(R u104 Z2905 104),(R u104 Z2905 104)⟩⟩,⟨⟨(R u91 Z555 91),(R Z4226 u112 112),Z7569,(R u91 Z555 91)⟩,⟨(R Z1198 u71 71),(R Z5128 u78 78),(R Z1198 u71 71),(R Z1198 u71 71)⟩,⟨(R u121 Z2093 121),Z6512,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z3149 121),(R Z7069 u71 71),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z732,(R Z4738 u8 8),Z7681,Z732⟩,⟨(R u27 Z1365 27),(R Z5424 u112 112),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2361,Z6759,Z2361,Z2361⟩,⟨Z3281,(R Z7195 u108 108),Z3281,Z3281⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3575,Z7338,(R u1 Z41 1)⟩,⟨Z935,(R (R Z4884 u8 8) u112 112),Z935,Z935⟩,⟨Z1530,Z5988,Z1530,Z1530⟩,⟨Z2786,Z6908,Z2786,Z2786⟩⟩,⟨⟨(R u104 Z392 104),(R (R Z3978 u8 8) u78 78),(R (R Z7475 u52 52) u116 116),(R u104 Z392 104)⟩,⟨Z1107,(R Z5057 u78 78),Z1107,Z1107⟩,⟨(R u98 Z1753 98),(R (R Z6278 u52 52) u116 116),(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R u121 Z2943 121),(R Z7002 u108 108),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z603,Z4366,Z7603,Z603⟩,⟨(R Z1227 u8 8),(R Z5161 u78 78),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R Z2166 u108 108),(R Z6647 u108 108),(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨Z3196,(R Z7095 u71 71),Z3196,Z3196⟩⟩,⟨⟨(R Z775 u71 71),(R (R Z4766 u8 8) u78 78),(R (R Z7719 u52 52) u116 116),(R Z775 u71 71)⟩,⟨(R u91 Z1393 91),Z5465,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2424,Z6795,Z2424,Z2424⟩,⟨(R Z3315 u112 112),Z7229,(R Z3315 u112 112),(R Z3315 u112 112)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3645,(R Z7377 u108 108),(R u1 Z100 1)⟩,⟨Z1001,(R Z4908 u78 78),Z1001,Z1001⟩,⟨(R u27 Z1558 27),Z6046,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R (R Z2830 u39 39) u53 53),Z6927,(R (R Z2830 u39 39) u53 53),(R (R Z2830 u39 39) u53 53)⟩⟩,⟨⟨(R u65 Z447 65),Z4074,(R Z7505 u108 108),(R u65 Z447 65)⟩,⟨Z1129,(R Z5076 u78 78),Z1129,Z1129⟩,⟨(R Z1815 u97 97),(R Z6374 u108 108),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u121 Z2979 121),Z7025,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R Z644 u5 5) u45 45),Z4514,(R (R Z7628 u52 52) u116 116),(R (R Z644 u5 5) u45 45)⟩,⟨Z1245,(R Z5190 u78 78),Z1245,Z1245⟩,⟨Z2230,(R (R Z6690 u52 52) u116 116),Z2230,Z2230⟩,⟨Z3233,(R (R (R Z7124 u52 52) u71 71) u116 116),Z3233,Z3233⟩⟩,⟨⟨(R Z802 u8 8),(R Z4789 u8 8),Z7785,(R Z802 u8 8)⟩,⟨(R u91 Z1428 91),Z5510,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2451,Z6823,Z2451,Z2451⟩,⟨Z3376,Z7262,Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z173,Z3758,(R (R Z7394 u52 52) u116 116),Z173⟩,⟨Z1042,Z4952,Z1042,Z1042⟩,⟨Z1606,Z6090,Z1606,Z1606⟩,⟨Z2859,Z6950,Z2859,Z2859⟩⟩,⟨⟨Z500,(R Z4154 u78 78),(R (R (R Z7548 u52 52) u108 108) u116 116),Z500⟩,⟨Z1145,(R Z5098 u78 78),Z1145,Z1145⟩,⟨(R u38 (R u37 Z1914 37) 38),Z6444,(R u38 (R u37 Z1914 37) 38),(R u38 (R u37 Z1914 37) 38)⟩,⟨(R Z3076 u52 52),(R (R Z7046 u71 71) u108 108),(R Z3076 u52 52),(R Z3076 u52 52)⟩⟩,⟨⟨Z681,Z4642,Z7658,Z681⟩,⟨Z1319,Z5288,Z1319,Z1319⟩,⟨(R u101 Z2304 101),Z6730,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3265,(R (R (R Z7167 u52 52) u71 71) u116 116),Z3265,Z3265⟩⟩,⟨⟨(R u65 Z862 65),(R Z4814 u8 8),(R Z7825 u108 108),(R u65 Z862 65)⟩,⟨Z1487,(R Z5710 u112 112),Z1487,Z1487⟩,⟨(R u98 Z2584 98),Z6854,(R u98 Z2584 98),(R u98 Z2584 98)⟩,⟨Z3443,Z7285,Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3515,Z7317,(R u65 Z24 65)⟩,⟨Z922,(R Z4858 u8 8),(R (R Z7850 u52 52) u116 116),Z922⟩,⟨Z1513,Z5834,Z1513,Z1513⟩,⟨(R u101 Z2742 101),(R Z6889 u71 71),(R u101 Z2742 101),(R u101 Z2742 101)⟩⟩,⟨⟨(R (R Z268 u5 5) u8 8),Z3868,Z7433,(R (R Z268 u5 5) u8 8)⟩,⟨Z1095,Z5019,Z1095,Z1095⟩,⟨Z1648,Z6190,Z1648,Z1648⟩,⟨(R u121 Z2931 121),Z6976,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z565,Z4270,(R (R Z7574 u52 52) u116 116),Z565⟩,⟨Z1202,(R Z5135 u78 78),Z1202,Z1202⟩,⟨(R u121 Z2106 121),Z6582,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z3172,(R (R Z7075 u71 71) u108 108),Z3172,Z3172⟩⟩,⟨⟨Z739,(R (R Z4744 u8 8) u112 112),Z7686,Z739⟩,⟨(R u91 Z1380 91),Z5434,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R (R Z2380 u78 78) u102 102),Z6763,(R (R Z2380 u78 78) u102 102),(R (R Z2380 u78 78) u102 102)⟩,⟨Z3291,Z7199,Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3593,Z7342,(R u65 Z64 65)⟩,⟨(R u27 Z947 27),(R (R Z4888 u8 8) u112 112),(R u27 Z947 27),(R u27 Z947 27)⟩,⟨Z1537,Z6006,Z1537,Z1537⟩,⟨Z2794,(R (R Z6913 u52 52) u116 116),Z2794,Z2794⟩⟩,⟨⟨Z396,(R Z4002 u8 8),(R (R Z7484 u52 52) u116 116),Z396⟩,⟨Z1111,(R Z5062 u78 78),Z1111,Z1111⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u102 102),Z6304,(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R u98 (R Z1761 u97 97) 98) u102 102)⟩,⟨(R u57 Z2947 57),Z7006,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z613 u108 108),Z4386,(R Z7615 u108 108),(R Z613 u108 108)⟩,⟨Z1232,(R Z5169 u78 78),Z1232,Z1232⟩,⟨Z2209,(R (R Z6658 u52 52) u116 116),Z2209,Z2209⟩,⟨Z3201,(R (R (R Z7103 u52 52) u71 71) u116 116),Z3201,Z3201⟩⟩,⟨⟨Z780,(R Z4770 u8 8),(R (R Z7727 u52 52) u116 116),Z780⟩,⟨(R u27 Z1400 27),Z5472,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2431 u112 112),Z6803,(R Z2431 u112 112),(R Z2431 u112 112)⟩,⟨Z3321,(R (R Z7234 u52 52) u116 116),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3729,(R Z7381 u108 108),(R u65 Z118 65)⟩,⟨Z1018,(R (R Z4914 u78 78) u112 112),Z1018,Z1018⟩,⟨(R u27 Z1571 27),Z6055,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2837,Z6931,Z2837,Z2837⟩⟩,⟨⟨Z462,Z4090,Z7509,Z462⟩,⟨Z1133,(R Z5084 u78 78),Z1133,Z1133⟩,⟨(R u104 (R u98 Z1845 98) 104),(R (R Z6388 u52 52) u116 116),(R u104 (R u98 Z1845 98) 104),(R u104 (R u98 Z1845 98) 104)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7029,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R Z668 u78 78),Z4538,Z7632,(R Z668 u78 78)⟩,⟨Z1249,Z5197,Z1249,Z1249⟩,⟨Z2234,Z6714,Z2234,Z2234⟩,⟨Z3240,(R Z7143 u71 71),Z3240,Z3240⟩⟩,⟨⟨Z811,(R Z4797 u8 8),Z7789,Z811⟩,⟨Z1447,Z5543,Z1447,Z1447⟩,⟨(R u121 Z2516 121),Z6827,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3385,(R Z7273 u108 108),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z181,Z3776,Z7400,Z181⟩,⟨(R (R Z1065 u5 5) u53 53),(R Z4959 u112 112),(R (R Z1065 u5 5) u53 53),(R (R Z1065 u5 5) u53 53)⟩,⟨Z1625,Z6100,Z1625,Z1625⟩,⟨Z2874,(R (R Z6955 u52 52) u116 116),Z2874,Z2874⟩⟩,⟨⟨(R Z508 u78 78),(R Z4170 u78 78),Z7552,(R Z508 u78 78)⟩,⟨Z1151,(R Z5103 u78 78),Z1151,Z1151⟩,⟨(R u104 (R u101 Z1987 101) 104),Z6471,(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨(R (R Z3102 u108 108) u116 116),(R Z7051 u71 71),(R (R Z3102 u108 108) u116 116),(R (R Z3102 u108 108) u116 116)⟩⟩,⟨⟨Z685,(R Z4666 u112 112),(R (R (R Z7669 u52 52) u108 108) u116 116),Z685⟩,⟨Z1345,(R Z5333 u112 112),Z1345,Z1345⟩,⟨(R u101 Z2313 101),(R Z6734 u71 71),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3269,Z7173,Z3269,Z3269⟩⟩,⟨⟨Z878,(R (R Z4819 u8 8) u112 112),(R Z7830 u108 108),Z878⟩,⟨Z1496,Z5731,Z1496,Z1496⟩,⟨(R Z2589 u116 116),(R (R (R Z6865 u52 52) u108 108) u116 116),(R Z2589 u116 116),(R Z2589 u116 116)⟩,⟨Z3449,(R (R Z7289 u52 52) u116 116),Z3449,Z3449⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3524,Z7323,(R u65 Z29 65)⟩,⟨Z927,(R Z4868 u8 8),Z927,Z927⟩,⟨Z1518,(R Z5849 u112 112),Z1518,Z1518⟩,⟨Z2753,(R (R (R Z6897 u52 52) u71 71) u116 116),Z2753,Z2753⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z3876,Z7441,(R (R Z298 u78 78) u102 102)⟩,⟨Z1099,Z5026,Z1099,Z1099⟩,⟨Z1652,Z6234,Z1652,Z1652⟩,⟨(R u121 Z2935 121),Z6980,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z583,Z4314,Z7582,Z583⟩,⟨Z1210,(R Z5139 u78 78),Z1210,Z1210⟩,⟨Z2130,Z6594,Z2130,Z2130⟩,⟨Z3181,(R Z7080 u71 71),Z3181,Z3181⟩⟩,⟨⟨Z754,(R (R Z4754 u8 8) u78 78),(R (R Z7701 u52 52) u116 116),Z754⟩,⟨(R u91 Z1384 91),(R Z5447 u112 112),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2389,(R (R Z6775 u52 52) u116 116),Z2389,Z2389⟩,⟨Z3297,(R (R Z7211 u52 52) u116 116),Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3603,(R (R Z7349 u52 52) u116 116),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u91 Z971 91),(R Z4900 u8 8),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1547 u78 78),Z6020,(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨(R Z2803 u102 102),Z6917,(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨(R Z400 u71 71),(R (R Z4022 u8 8) u112 112),(R Z7494 u108 108),(R Z400 u71 71)⟩,⟨Z1115,(R Z5067 u78 78),Z1115,Z1115⟩,⟨Z1773,(R Z6324 u108 108),Z1773,Z1773⟩,⟨(R u57 Z2952 57),(R Z7017 u108 108),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z617 u108 108),Z4410,(R (R Z7619 u52 52) u116 116),(R Z617 u108 108)⟩,⟨Z1237,(R (R Z5175 u78 78) u112 112),Z1237,Z1237⟩,⟨(R Z2220 u108 108),Z6666,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨Z3205,(R (R Z7111 u71 71) u108 108),Z3205,Z3205⟩⟩,⟨⟨Z787,(R Z4776 u8 8),(R Z7777 u108 108),Z787⟩,⟨(R u27 Z1404 27),Z5487,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2436,(R Z6811 u108 108),Z2436,Z2436⟩,⟨Z3352,(R Z7241 u108 108),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z141,Z3747,Z7385,Z141⟩,⟨Z1029,(R Z4920 u78 78),Z1029,Z1029⟩,⟨(R u91 Z1585 91),Z6066,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2845,(R Z6939 u108 108),Z2845,Z2845⟩⟩,⟨⟨Z481,(R Z4122 u78 78),Z7519,Z481⟩,⟨Z1137,(R Z5088 u78 78),Z1137,Z1137⟩,⟨(R u101 Z1895 101),(R Z6421 u108 108),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7033 u52 52) u116 116),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z673,(R Z4562 u112 112),(R (R Z7639 u52 52) u116 116),Z673⟩,⟨Z1253,Z5205,Z1253,Z1253⟩,⟨Z2238,Z6719,Z2238,Z2238⟩,⟨Z3251,(R (R Z7155 u71 71) u108 108),Z3251,Z3251⟩⟩,⟨⟨(R (R Z826 u78 78) u112 112),(R Z4803 u8 8),Z7795,(R (R Z826 u78 78) u112 112)⟩,⟨Z1469,Z5562,Z1469,Z1469⟩,⟨(R u121 Z2529 121),(R (R Z6835 u52 52) u116 116),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3412,(R Z7277 u108 108),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z186,Z3824,Z7408,Z186⟩,⟨Z1069,Z4968,Z1069,Z1069⟩,⟨Z1629,(R Z6122 u71 71),Z1629,Z1629⟩,⟨(R u104 Z2888 104),Z6960,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨Z512,(R Z4186 u78 78),(R (R Z7557 u52 52) u116 116),Z512⟩,⟨Z1164,(R Z5111 u78 78),Z1164,Z1164⟩,⟨(R u104 Z2043 104),Z6486,(R u104 Z2043 104),(R u104 Z2043 104)⟩,⟨(R u57 Z3118 57),(R Z7057 u71 71),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z689,Z4718,Z7673,Z689⟩,⟨Z1352,Z5382,Z1352,Z1352⟩,⟨(R u101 Z2322 101),(R (R (R Z6744 u52 52) u71 71) u116 116),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3273,Z7182,Z3273,Z3273⟩⟩,⟨⟨Z898,(R Z4827 u8 8),Z7834,Z898⟩,⟨Z1501,(R Z5737 u112 112),Z1501,Z1501⟩,⟨Z2633,Z6869,Z2633,Z2633⟩,⟨Z3471,Z7294,Z3471,Z3471⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37224 ok37224)
