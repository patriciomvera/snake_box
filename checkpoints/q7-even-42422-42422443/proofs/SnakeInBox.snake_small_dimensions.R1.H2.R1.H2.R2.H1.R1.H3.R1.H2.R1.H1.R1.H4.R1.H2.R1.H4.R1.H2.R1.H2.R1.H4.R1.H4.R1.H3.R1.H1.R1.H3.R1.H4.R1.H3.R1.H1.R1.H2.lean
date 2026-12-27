import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1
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
private def s19409 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9150593952646429409308) (lf 57349) (lf 57349)) (node (lf 57727112224777) (lf 666610812324053006) (lf 57727112224777) (lf 57727112224777)) (lf 14832803989) (lf 113643749955258445950943288)) (node (node (lf 94568470126724) (lf 9371846808334429126708) (lf 94568470126724) (lf 94568470126724)) (node (lf 9002857885867424759956) (lf 127553281785876) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 139103053717661) (lf 70926889394241)) (node (node (lf 48929945329673) (lf 9396215820) (lf 48929945329673) (lf 48929945329673)) (node (lf 103916399665325) (lf 120958896275516) (lf 103916399665325) (lf 103916399665325)) (lf 9003074085041039229092) (lf 3408193)) (node (node (lf 18144022454287) (lf 6936642379230459625480) (lf 18144022454287) (lf 18144022454287)) (lf 1035941177416278150) (lf 13503584176538450182222) (lf 7084252369413516525592))) (node (node (node (lf 1409359877) (lf 7895981175048344272936) (lf 1409359877) (lf 1409359877)) (node (lf 15772115119) (lf 78071231414286) (lf 15772115119) (lf 15772115119)) (lf 53332287348809) (lf 16980598971)) (node (node (lf 1543675923) (lf 9371954901322555981888) (lf 1543675923) (lf 1543675923)) (node (lf 1466519) (lf 120956614574106) (lf 1466519) (lf 1466519)) (lf 123710025195679) (lf 3547567)) (node (node (lf 102815008792731) (lf 1112518859862933518) (lf 102815008792731) (lf 102815008792731)) (node (lf 9298023808194401632412) (lf 15838576728) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 66527500755017) (lf 3227993)) (node (node (lf 2214846489) (lf 9127526408) (lf 2214846489) (lf 2214846489)) (lf 15638012041) (lf 2105581) (lf 7084306412609045069848))) (node (node (node (lf 1006706695) (lf 7896161319033439420456) (lf 1006706695) (lf 1006706695)) (node (lf 15906349229) (lf 140747018862606) (lf 15906349229) (lf 15906349229)) (lf 103972048106303450790821912) (lf 141304224768221)) (node (node (lf 99516071190675) (lf 9150620998433449492552) (lf 99516071190675) (lf 99516071190675)) (node (lf 16711622837) (lf 15838576672) (lf 16711622837) (lf 16711622837)) (lf 70925010329633) (lf 3195157)) (node (node (lf 15944730714125) (lf 16577232932) (lf 15944730714125) (lf 15944730714125)) (node (lf 17114325167) (lf 140753327095916) (lf 17114325167) (lf 17114325167)) (lf 15638241481) (lf 3490145)) (node (node (lf 1859747) (lf 666609716570521612) (lf 1859747) (lf 1859747)) (lf 7449731143) (lf 2056403) (lf 8265006119719660945432))) (node (node (node (lf 79791760605869319544422404) (lf 9371972902526925963304) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1071961176664227982) (lf 84672327663636) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 9224371956933029675162) (lf 141304358985951)) (node (node (lf 2080579607) (lf 9372063005305799114848) (lf 2080579607) (lf 2080579607)) (node (lf 1548349) (lf 1153042459476590624) (lf 1548349) (lf 1548349)) (lf 15504007331) (lf 3440943)) (node (node (lf 86322065875085) (lf 17181335680) (lf 86322065875085) (lf 86322065875085)) (lf 15369674953) (lf 13429788191944845590604) (lf 3539315)) (node (node (lf 8412526040113757855906) (lf 1071933684510359564) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 1843401) (lf 16980549861) (lf 8412724187497681911832)))) (node (node (node (node (lf 155659) (lf 9150620974244193681436) (lf 155659) (lf 155659)) (node (lf 92919941079177) (lf 8191020979543525720078) (lf 92919941079177) (lf 92919941079177)) (lf 48934106587207) (lf 1153058410315284712)) (node (node (lf 96217938911367) (lf 7896107289032050409536) (lf 96217938911367) (lf 96217938911367)) (node (lf 466983) (lf 891794095985967124) (lf 466983) (lf 466983)) (lf 1135028616763703452) (lf 141304359002305)) (node (node (lf 84628054252200188107210760) (lf 98415820406798) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 139100906021037) (lf 130854501072956) (lf 139100906021037) (lf 139100906021037)) (lf 131407277777095) (lf 3162439)) (node (node (lf 122606218076303) (lf 7305604282303086018568) (lf 122606218076303) (lf 122606218076303)) (lf 57730333745223) (lf 16040943847) (lf 8264843990133075312664))) (node (node (node (lf 2483200005) (lf 8486313014205142695976) (lf 2483200005) (lf 2483200005)) (node (lf 128655344107682) (lf 1152999578522615822) (lf 128655344107682) (lf 128655344107682)) (lf 48934106505241) (lf 16846250171)) (node (node (lf 10403094675) (lf 9371900862525073948744) (lf 10403094675) (lf 10403094675)) (node (lf 2023591) (lf 140747824168986) (lf 2023591) (lf 2023591)) (lf 122610245099679) (lf 3227913)) (node (node (lf 120407194820755) (lf 135800692178976) (lf 120407194820755) (lf 120407194820755)) (node (lf 4362592303) (lf 127558113624156) (lf 4362592303) (lf 4362592303)) (lf 66527500738601) (lf 3195229)) (node (node (lf 6509830175) (lf 129751499767816) (lf 6509830175) (lf 6509830175)) (lf 745551) (lf 958515) (lf 8264898033328603856920))) (node (node (node (lf 10134560903) (lf 8412679160297501147176) (lf 10134560903) (lf 10134560903)) (node (lf 130303739076749) (lf 8560181040999756775438) (lf 130303739076749) (lf 130303739076749)) (lf 6376104027) (lf 139104664527069)) (node (node (lf 86321931657349) (lf 9372062992111659581512) (lf 86321931657349) (lf 86321931657349)) (node (lf 12416524441) (lf 999902477677985824) (lf 12416524441) (lf 12416524441)) (lf 70925010280481) (lf 3326231)) (node (node (lf 51129237069837) (lf 16577511494) (lf 51129237069837) (lf 51129237069837)) (node (lf 11806492703664705601592) (lf 1062970465587003480) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 1925227) (lf 3178861)) (node (node (lf 88255274378863047984037892) (lf 6936669403027247153164) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 7449731087) (lf 1728691) (lf 7896107267041817853976))) (node (node (node (lf 7379454317793297612932) (lf 9298275998224501112872) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1532083) (lf 891794094777696276) (lf 1532083) (lf 1532083)) (lf 105181121531399715726983244) (lf 9445881521099733975230)) (node (node (lf 10671562903) (lf 806221308240166920) (lf 10671562903) (lf 10671562903)) (node (lf 68723839311931) (lf 1153043558988234784) (lf 68723839311931) (lf 68723839311931)) (lf 15638241507) (lf 3424565)) (node (node (lf 121506572230797) (lf 76974940848136) (lf 121506572230797) (lf 121506572230797)) (lf 14228717700) (lf 110016824868412175078228012) (lf 3449251)) (node (node (lf 8412526040113757855876) (lf 108861046964236) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 14698586323) (lf 16443547829) (lf 7084261378811794538524)))) (node (node (node (node (lf 1204357) (lf 8265006123018195828766) (lf 1204357) (lf 1204357)) (node (lf 1044936279962468516) (lf 84671925010446) (lf 1044936279962468516) (lf 1044936279962468516)) (lf 1108007568553951430) (lf 1153058410315186360)) (node (node (lf 113261375897743) (lf 9371846814931498893376) (lf 113261375897743) (lf 113261375897743)) (node (lf 93696104730989123072213014) (lf 10335027226) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 53332690001951) (lf 141304224751809)) (node (node (lf 101165338640532) (lf 891811142040076302) (lf 101165338640532) (lf 101165338640532)) (node (lf 139101174472877) (lf 122059079008326) (lf 139101174472877) (lf 139101174472877)) (lf 9076870068535266394278) (lf 3293511)) (node (node (lf 855771350710796430) (lf 74772696530952) (lf 855771350710796430) (lf 855771350710796430)) (lf 1646791) (lf 17114718415) (lf 9297861658262689251352))) (node (node (node (lf 1122437) (lf 7896071247040891846696) (lf 1122437) (lf 1122437)) (node (lf 59927477723173) (lf 103363622961166) (lf 59927477723173) (lf 59927477723173)) (lf 53332287332377) (lf 68727732019293)) (node (node (lf 7748434236364146507923) (lf 9371909869724328706120) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3825639449) (lf 90165859352608) (lf 3825639449) (lf 3825639449)) (lf 9371954918371161129118) (lf 3244301)) (node (node (lf 981886983952629915) (lf 2023456) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12953575611) (lf 127558247841886) (lf 12953575611) (lf 12953575611)) (lf 13282128667113555558440) (lf 3342685)) (node (node (lf 53330676293661) (lf 1062924286098604040) (lf 53330676293661) (lf 53330676293661)) (lf 1794255) (lf 2007267) (lf 7084324427007554584600))) (node (node (node (lf 11208351879) (lf 8412724196293774934056) (lf 11208351879) (lf 11208351879)) (node (lf 61027123585039) (lf 1062927584633487374) (lf 61027123585039) (lf 61027123585039)) (lf 14832853203) (lf 9445872513900345131196)) (node (node (lf 117108257235077) (lf 9150593983432754987092) (lf 117108257235077) (lf 117108257235077)) (node (lf 11585104751533025091634) (lf 1062958370958917664) (lf 11585104751533025091634) (lf 11585104751533025091634)) (lf 141302345490653) (lf 3244315)) (node (node (lf 51129505521685) (lf 16577691740) (lf 51129505521685) (lf 51129505521685)) (lf 11806492703664571351072) (lf 16846266603) (lf 3342701)) (node (node (lf 125906229436579) (lf 9395503116) (lf 125906229436579) (lf 125906229436579)) (lf 1695887) (lf 8121131093) (lf 9371846792941266337816))) (node (node (node (lf 122891) (lf 8265096202707324796972) (lf 122891) (lf 122891)) (node (lf 33538661720085) (lf 1062930883167911956) (lf 33538661720085) (lf 33538661720085)) (lf 105181121517887267174711324) (lf 70927023841401)) (node (node (lf 14429642899) (lf 9127223304) (lf 14429642899) (lf 14429642899)) (node (lf 35738221977629) (lf 120957285662756) (lf 35738221977629) (lf 35738221977629)) (lf 15906709733) (lf 3359035)) (node (node (lf 121508719730837) (lf 8190984947447971807240) (lf 121508719730837) (lf 121508719730837)) (lf 1630279) (lf 139104127639781) (lf 3187075)) (node (node (lf 11342766215) (lf 127552744914956) (lf 11342766215) (lf 11342766215)) (lf 14698569875) (lf 974951) (lf 8486258964412544385052)))) (node (node (node (node (lf 1335443) (lf 9371846796239801221150) (lf 1335443) (lf 1335443)) (node (lf 12550791341) (lf 738668406630514702) (lf 12550791341) (lf 12550791341)) (lf 53332287348821) (lf 8523833403)) (node (node (lf 2214715401) (lf 9298122889031309770816) (lf 2214715401) (lf 2214715401)) (node (lf 1515671) (lf 90170288537626) (lf 1515671) (lf 1515671)) (lf 105785658228184424664121374) (lf 17249018049)) (node (node (lf 1269787) (lf 999897533097164814) (lf 1269787) (lf 1269787)) (node (lf 139100905971869) (lf 140750776959046) (lf 139100905971869) (lf 139100905971869)) (lf 1908841) (lf 3244363)) (node (node (lf 999903581552427150) (lf 90169080578056) (lf 999903581552427150) (lf 999903581552427150)) (lf 128106595147913) (lf 1958125) (lf 9297870665461944008728))) (node (node (node (lf 11074183301) (lf 8486403086197690269736) (lf 11074183301) (lf 11074183301)) (node (lf 12684992677) (lf 122055320911886) (lf 12684992677) (lf 12684992677)) (lf 53332287234073) (lf 70926889361469)) (node (node (lf 83418980840616371656237074) (lf 9371954905720602493000) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 8120639529) (lf 720928) (lf 8120639529) (lf 8120639529)) (lf 70925010329693) (lf 3211535)) (node (node (lf 18143888236565) (lf 122057803939872) (lf 18143888236565) (lf 18143888236565)) (node (lf 12819325103) (lf 129757942218856) (lf 12819325103) (lf 12819325103)) (lf 136904835916005) (lf 3277151)) (node (node (lf 6510092321) (lf 78074720927756) (lf 6510092321) (lf 6510092321)) (lf 7315628109) (lf 2023651) (lf 9150359763266782461976))) (node (node (node (lf 7305658333200028598407) (lf 9371954888128416448552) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12819226767) (lf 8560289127390813863950) (lf 12819226767) (lf 12819226767)) (lf 16846151899) (lf 9445872510601273245884)) (node (node (lf 6641530511650192507012) (lf 9372081014206750490710) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16845873339) (lf 140746079010848) (lf 16845873339) (lf 16845873339)) (lf 6913040483) (lf 3309861)) (node (node (lf 33537050976269) (lf 15839158380) (lf 33537050976269) (lf 33537050976269)) (lf 140750441906360) (lf 1958123) (lf 3309935)) (node (node (lf 125905424130181) (lf 990868890009731084) (lf 125905424130181) (lf 125905424130181)) (lf 16040845519) (lf 16980582645) (lf 8265105198911463276568))) (node (node (node (lf 94568470126724) (lf 9150611975841031946284) (lf 94568470126724) (lf 94568470126724)) (node (lf 101716973625493) (lf 108861583835156) (lf 101716973625493) (lf 101716973625493)) (lf 121510733455517) (lf 70927023808577)) (node (node (lf 1253401) (lf 98415686189068) (lf 1253401) (lf 1253401)) (node (lf 68723839311901) (lf 130852890460196) (lf 68723839311901) (lf 68723839311901)) (lf 16443613413) (lf 3309885)) (node (node (lf 990895282651873428) (lf 78074452492296) (lf 990895282651873428) (lf 990895282651873428)) (lf 98531217821735768159698950) (lf 1135037413930598572) (lf 3383707)) (node (node (lf 15503581351) (lf 8117414146134136815628) (lf 15503581351) (lf 15503581351)) (lf 14832804051) (lf 2023639) (lf 8486403079600620503068))))) (node (node (node (node (node (lf 155653) (lf 9298167905236374257692) (lf 155653) (lf 155653)) (node (lf 57728185999369) (lf 81373390077966) (lf 57728185999369) (lf 57728185999369)) (lf 16443416725) (lf 113643749955258445950812216)) (node (node (lf 1171471) (lf 8265105214304626065460) (lf 1171471) (lf 1171471)) (node (lf 9002839869819446395028) (lf 129752305074196) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 1135030266232520916) (lf 70926620958785)) (node (node (lf 48930482233353) (lf 16577036300) (lf 48930482233353) (lf 48930482233353)) (node (lf 103916399665309) (lf 122058407919676) (lf 103916399665309) (lf 103916399665309)) (lf 1892455) (lf 3440961)) (node (node (lf 52229017165851) (lf 8707529810309797806088) (lf 52229017165851) (lf 52229017165851)) (lf 1035945575462789254) (lf 13503516619794991923246) (lf 7379400274593406222360))) (node (node (node (lf 2483101701) (lf 8412490009113151242280) (lf 2483101701) (lf 2483101701)) (node (lf 102266259734690) (lf 999877188910317582) (lf 102266259734690) (lf 102266259734690)) (lf 66526963769431) (lf 17114816747)) (node (node (lf 1812111379) (lf 9298276011418640646208) (lf 1812111379) (lf 1812111379)) (node (lf 1564839) (lf 127553684439066) (lf 1564839) (lf 1564839)) (lf 123710025162911) (lf 3383707)) (node (node (lf 120407194837147) (lf 1153057303823384590) (lf 120407194837147) (lf 120407194837147)) (node (lf 9298010295745849426076) (lf 15972810840) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 66527500754985) (lf 3277145)) (node (node (lf 35736342749209) (lf 120955406614536) (lf 35736342749209) (lf 35736342749209)) (lf 647245) (lf 2105577) (lf 7379454317788934766616))) (node (node (node (lf 4764803079) (lf 8265096200508301541416) (lf 4764803079) (lf 4764803079)) (node (lf 15906218125) (lf 8560136005003482988558) (lf 15906218125) (lf 15906218125)) (lf 103972048137830297584074776) (lf 139105067049149)) (node (node (lf 117108257235091) (lf 9298194951023394340936) (lf 117108257235091) (lf 117108257235091)) (node (lf 12953526441) (lf 15972810784) (lf 12953526441) (lf 12953526441)) (lf 70925010313305) (lf 3227925)) (node (node (lf 33537051025429) (lf 12617932860) (lf 33537051025429) (lf 33537051025429)) (node (lf 17114325151) (lf 140753461313646) (lf 17114325151) (lf 17114325151)) (lf 15638241449) (lf 3514795)) (node (node (lf 1351717) (lf 8117234002149041668108) (lf 1351717) (lf 1351717)) (lf 5302181903) (lf 2056371) (lf 8486367048604578218008))) (node (node (node (lf 756688309476966532) (lf 9150620980841263448104) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 434227) (lf 693635712381304852) (lf 434227) (lf 434227)) (lf 1810525) (lf 140203773386943)) (node (node (lf 5838675991) (lf 9372081019704308629600) (lf 5838675991) (lf 5838675991)) (node (lf 35738222026805) (lf 1044957166320730144) (lf 35738222026805) (lf 35738222026805)) (lf 1053968771944571042) (lf 3506479)) (node (node (lf 103914386186389) (lf 17181892736) (lf 103914386186389) (lf 103914386186389)) (lf 14295834757) (lf 13429788191944845590572) (lf 3252619)) (node (node (lf 8412490009117514285188) (lf 1152998479010988044) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 15034073288) (lf 16980549845) (lf 8486511163792654336024)))) (node (node (node (node (lf 286739) (lf 7379508364282998194206) (lf 286739) (lf 286739)) (node (lf 101716168319113) (lf 8559955861018387841038) (lf 101716168319113) (lf 101716168319113)) (lf 52232775721031) (lf 9445854497302812360888)) (node (node (lf 95668115988614) (lf 8265042170506912530496) (lf 95668115988614) (lf 95668115988614)) (node (lf 466967) (lf 990873288056700948) (lf 466967) (lf 466967)) (lf 1135030266232471708) (lf 17249067257)) (node (node (lf 84122774184073) (lf 135799215751182) (lf 84122774184073) (lf 84122774184073)) (node (lf 139100906021021) (lf 140750105870396) (lf 139100906021021) (lf 139100906021021)) (lf 131407143526599) (lf 3211591)) (node (node (lf 122608365592731) (lf 8781343808202534502408) (lf 122608365592731) (lf 122608365592731)) (lf 48933166964745) (lf 17114718443) (lf 8412417942723020161048))) (node (node (node (lf 9463472261) (lf 7896044225443127574568) (lf 9463472261) (lf 9463472261)) (node (lf 128655344124066) (lf 90169483231246) (lf 128655344124066) (lf 128655344124066)) (lf 66526426882073) (lf 16846119099)) (node (node (lf 14161191059) (lf 8265105225299742343240) (lf 14161191059) (lf 14161191059)) (node (lf 2023575) (lf 8117414153830718210074) (lf 2023575) (lf 2023575)) (lf 140202699612319) (lf 3293449)) (node (node (lf 120409073901723) (lf 417824) (lf 120409073901723) (lf 120409073901723)) (node (lf 4228341791) (lf 129757136912476) (lf 4228341791) (lf 4228341791)) (lf 57731139051561) (lf 3244381)) (node (node (lf 53330676293663) (lf 130851011411976) (lf 53330676293663) (lf 53330676293663)) (lf 876623) (lf 111830139851395718072385586) (lf 9150341748868272947224))) (node (node (node (lf 11208302727) (lf 8486466136592473571368) (lf 11208302727) (lf 11208302727)) (node (lf 1062952877763625100) (lf 8707754993589701623822) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 6241869851) (lf 139104664395965)) (node (node (lf 99516339658901) (lf 9372081006510169096264) (lf 99516339658901) (lf 99516339658901)) (node (lf 16711622825) (lf 108857557303328) (lf 16711622825) (lf 16711622825)) (lf 12987084341976450695200) (lf 3490073)) (node (node (lf 51131384569883) (lf 1466456) (lf 51131384569883) (lf 51131384569883)) (node (lf 96718788228421268288241696) (lf 1153042459476590680) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 7449976939) (lf 3195245)) (node (node (lf 88255274414894044026257412) (lf 693631314334793740) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 1695943) (lf 9224480056518695862450) (lf 8265042148516679974936))) (node (node (node (lf 900812294652502150) (lf 9372062974519473537064) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1466531) (lf 990873288056242196) (lf 1466531) (lf 1466531)) (lf 105180088500219139439820828) (lf 9445881518900173848766)) (node (node (lf 10268893319) (lf 1112466082901360648) (lf 10268893319) (lf 10268893319)) (node (lf 68723570860085) (lf 103365099356196) (lf 68723570860085) (lf 68723570860085)) (lf 15906676963) (lf 3473717)) (node (node (lf 121508719730843) (lf 6936606350433440595976) (lf 121508719730843) (lf 121508719730843)) (lf 15302459524) (lf 13429788191944442740780) (lf 3473785)) (node (node (lf 3154452519) (lf 9395961868) (lf 3154452519) (lf 3154452519)) (lf 14295916691) (lf 16443416757) (lf 8264852999531353325596)))) (node (node (node (node (lf 1335429) (lf 9298023791147809767454) (lf 1335429) (lf 1335429)) (node (lf 1044928033423917192) (lf 7305604285601620901902) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 1108007568553951382) (lf 2056315)) (node (node (lf 927837191354310790) (lf 8265105220901695832128) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 1515699) (lf 846761396367786010) (lf 1515699) (lf 1515699)) (lf 69825364451415) (lf 17249050849)) (node (node (lf 828746454143238280) (lf 1112497969141694478) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 139101174472861) (lf 127556637229126) (lf 139101174472861) (lf 139101174472861)) (lf 9076843046387410583718) (lf 3342663)) (node (node (lf 999886538786652302) (lf 999873890375434248) (lf 999886538786652302) (lf 999886538786652302)) (lf 15638012103) (lf 17114718383) (lf 9371648634557661675544))) (node (node (node (lf 10000375941) (lf 8265006128515753967656) (lf 10000375941) (lf 10000375941)) (node (lf 59926403915789) (lf 108861181181966) (lf 59926403915789) (lf 59926403915789)) (lf 48933972287513) (lf 70926889558109)) (node (node (lf 1220629) (lf 8486511190180933402696) (lf 1220629) (lf 1220629)) (node (lf 8120639541) (lf 1153011673150554144) (lf 8120639541) (lf 8120639541)) (lf 9371950412022486253726) (lf 3260685)) (node (node (lf 981886983818403986) (lf 135802302988320) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12953575599) (lf 129757271130206) (lf 12953575599) (lf 12953575599)) (lf 13282196222757367775272) (lf 3162463)) (node (node (lf 4362346521) (lf 9445723832432693313544) (lf 4362346521) (lf 4362346521)) (lf 1925327) (lf 2007251) (lf 7822194189957278826520))) (node (node (node (lf 13355835527) (lf 8486511172588747358248) (lf 13355835527) (lf 13355835527)) (node (lf 1360121175480778766) (lf 1071934784022446094) (lf 1360121175480778766) (lf 1360121175480778766)) (lf 16846135515) (lf 9445872513900345000124)) (node (node (lf 117110136316053) (lf 8486511197877514797142) (lf 117110136316053) (lf 117110136316053)) (node (lf 12819341499) (lf 122052099637280) (lf 12819341499) (lf 12819341499)) (lf 17248821471) (lf 3293467)) (node (node (lf 33537319477261) (lf 16577708126) (lf 33537319477261) (lf 33537319477261)) (lf 106115624304824) (lf 1941739) (lf 3162479)) (node (node (lf 99517413531813) (lf 846753699786391564) (lf 99517413531813) (lf 99517413531813)) (lf 14966972615) (lf 8121131061) (lf 7896161310237346398232))) (node (node (node (lf 221195) (lf 9150539918246993887276) (lf 221195) (lf 221195)) (node (lf 93091568025198314593337380) (lf 1071938082556870676) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 105181121531399715324264476) (lf 70927023841377)) (node (node (lf 10671546503) (lf 12013600776) (lf 10671546503) (lf 10671546503)) (node (lf 68723839311925) (lf 122056797306916) (lf 68723839311925) (lf 68723839311925)) (lf 130307766132901) (lf 3391803)) (node (node (lf 121508719730829) (lf 8781280757807751200776) (lf 121508719730829) (lf 121508719730829)) (lf 98531217821735768226848834) (lf 16980484325) (lf 3219847)) (node (node (lf 15503532199) (lf 129751768203276) (lf 15503532199) (lf 15503532199)) (lf 981902380739747986) (lf 2040055) (lf 9150341751067296202780)))) (node (node (node (node (lf 89070240841860) (lf 8486466131094915432478) (lf 89070240841860) (lf 89070240841860)) (node (lf 15772016813) (lf 9529720846) (lf 15772016813) (lf 15772016813)) (lf 48934106603593) (lf 17114833147)) (node (node (lf 2214699017) (lf 9371909865326282195008) (lf 2214699017) (lf 2214699017)) (node (lf 2023609) (lf 103364428267546) (lf 2023609) (lf 2023609)) (lf 105785658228184424395685918) (lf 9482770506747171569856)) (node (node (lf 85232590831888008332066826) (lf 1112511163281424398) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 139100905906333) (lf 14764703832) (lf 139100905906333) (lf 139100905906333)) (lf 66527500755045) (lf 3260747)) (node (node (lf 18144022470681) (lf 8191093033839028895752) (lf 18144022470681) (lf 18144022470681)) (lf 1908937) (lf 1958121) (lf 6346436649659320827928))) (node (node (node (lf 1220741) (lf 9150485872852442087464) (lf 1220741) (lf 1220741)) (node (lf 11611185293) (lf 127552879132686) (lf 11611185293) (lf 11611185293)) (lf 66526963769369) (lf 68727329366109)) (node (node (lf 83418980840616371454885892) (lf 8486529204579442917448) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12953526453) (lf 14764703776) (lf 12953526453) (lf 12953526453)) (lf 53332690051105) (lf 3490065)) (node (node (lf 18143888236557) (lf 135804584968224) (lf 18143888236557) (lf 18143888236557)) (node (lf 12819325087) (lf 130857453863016) (lf 12819325087) (lf 12819325087)) (lf 128108608659625) (lf 3293535)) (node (node (lf 1351843) (lf 5682263784414951669772) (lf 1351843) (lf 1351843)) (lf 6241755149) (lf 2023635) (lf 8412526029114077249560))) (node (node (node (lf 1122313) (lf 8486529186987256873000) (lf 1122313) (lf 1122313)) (node (lf 16040583343) (lf 8707908115977032499214) (lf 16040583343) (lf 16040583343)) (lf 14967070875) (lf 2089087)) (node (node (lf 7822122132367603810436) (lf 9298185957018279116896) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 138001394393243) (lf 1044956066809085984) (lf 138001394393243) (lf 138001394393243)) (lf 15504023779) (lf 3457321)) (node (node (lf 51129237020685) (lf 16577822828) (lf 51129237020685) (lf 51129237020685)) (lf 581699) (lf 1925347) (lf 3482023)) (node (node (lf 125906229502117) (lf 999876089398689804) (lf 125906229502117) (lf 125906229502117)) (lf 14966972559) (lf 16712114405) (lf 8412679151501408124952))) (node (node (node (lf 10470137988) (lf 9371846805035894243374) (lf 10470137988) (lf 10470137988)) (node (lf 103915996881045) (lf 9932832788) (lf 103915996881045) (lf 103915996881045)) (lf 139103322218709) (lf 70927023611969)) (node (node (lf 48929945346069) (lf 135799081533452) (lf 48929945346069) (lf 48929945346069)) (node (lf 95509714830349899516968988) (lf 140748495257636) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 134706081079461) (lf 3326269)) (node (node (lf 990895282651873420) (lf 5682263782215928414216) (lf 990895282651873420) (lf 990895282651873420)) (lf 127008023044231) (lf 1957999) (lf 3441023)) (node (node (lf 15503515783) (lf 990868890010189836) (lf 15503515783) (lf 15503515783)) (lf 121510330785941) (lf 70926621024345) (lf 9150485866255372320796))))) (node (node (node (node (node (lf 155655) (lf 9371954881531346681884) (lf 155655) (lf 155655)) (node (lf 10920940896786378440740) (lf 7305577264003856629774) (lf 10920940896786378440740) (lf 10920940896786378440740)) (lf 1098999269653364884) (lf 113643749955258445145505848)) (node (node (lf 3154370575) (lf 9298122882434240004148) (lf 3154370575) (lf 3154370575)) (node (lf 9002857884217955877012) (lf 130851816718356) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1008927827197329564) (lf 141304359002361)) (node (node (lf 48932092846089) (lf 1112470481350590478) (lf 48932092846089) (lf 48932092846089)) (node (lf 139100906021045) (lf 127555966140476) (lf 139100906021045) (lf 139100906021045)) (lf 57731273482311) (lf 3522881)) (node (node (lf 52229017165839) (lf 84671522357256) (lf 52229017165839) (lf 52229017165839)) (lf 1035945575865442438) (lf 13503584176538449985582) (lf 7822122132363240767512))) (node (node (node (lf 1409392645) (lf 8486276985408123666472) (lf 1409392645) (lf 1409392645)) (node (lf 128654538801314) (lf 1044913185855111182) (lf 128654538801314) (lf 128654538801314)) (lf 53332287348761) (lf 17114816731)) (node (node (lf 1812127763) (lf 9372062987713613070400) (lf 1812127763) (lf 1812127763)) (node (lf 1564823) (lf 129752707727386) (lf 1564823) (lf 1564823)) (lf 140202833862863) (lf 3178761)) (node (node (lf 120409073885339) (lf 12013699092) (lf 120409073885339) (lf 120409073885339)) (node (lf 9298023808193998979228) (lf 17180917848) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 57731273269289) (lf 3293529)) (node (node (lf 53328528793625) (lf 122054918258696) (lf 53328528793625) (lf 53328528793625)) (lf 745549) (lf 140753462198504) (lf 7822176175558769311768))) (node (node (node (lf 4764852231) (lf 9150539916047970631720) (lf 4764852231) (lf 4764852231)) (node (lf 103915460010125) (lf 891790797451083790) (lf 103915460010125) (lf 103915460010125)) (lf 103972048137830297449857048) (lf 141304224653533)) (node (node (lf 117108525670547) (lf 9371981927318366765128) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953526425) (lf 17180917792) (lf 12953526425) (lf 12953526425)) (lf 53332555800609) (lf 3277077)) (node (node (lf 51129237069845) (lf 16577429564) (lf 51129237069845) (lf 51129237069845)) (node (lf 70922862567457) (lf 990895278289256508) (lf 70922862567457) (lf 70922862567457)) (lf 136904835899561) (lf 3539297)) (node (node (lf 55528894308389) (lf 693631310576697356) (lf 55528894308389) (lf 55528894308389)) (lf 7449862223) (lf 1859795) (lf 9298023787849274884120))) (node (node (node (lf 900803497552822404) (lf 9298194933431208296488) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 483379) (lf 8117261028144852451348) (lf 483379) (lf 483379)) (lf 53332555767837) (lf 9445881521099734106334)) (node (node (lf 84023517438318590189256710) (lf 9150621013826612281444) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 35738222026797) (lf 1062971565098647584) (lf 35738222026797) (lf 35738222026797)) (lf 1876069) (lf 3375413)) (node (node (lf 121506572230805) (lf 5460866824533992112136) (lf 121506572230805) (lf 121506572230805)) (lf 15369576581) (lf 13429720636300764741676) (lf 3375481)) (node (node (lf 8412526037914533249156) (lf 90169349013516) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1728595) (lf 16980549813) (lf 9150593950447406153752)))) (node (node (node (node (lf 548883) (lf 8264952079822667284510) (lf 548883) (lf 548883)) (node (lf 128104447385737) (lf 8707529813608332689422) (lf 128104447385737) (lf 128104447385737)) (lf 48934106488855) (lf 1153058410315284664)) (node (node (lf 113260302033030) (lf 9150485886046581620800) (lf 113260302033030) (lf 113260302033030)) (node (lf 516135) (lf 1062930883168370708) (lf 516135) (lf 516135)) (lf 1826911) (lf 17249067201)) (node (node (lf 101715094446217) (lf 12013649934) (lf 101715094446217) (lf 101715094446217)) (node (lf 106115557138605) (lf 13288276038) (lf 106115557138605) (lf 106115557138605)) (lf 131407143297191) (lf 3227975)) (node (node (lf 122606218043535) (lf 9127067656) (lf 122606218043535) (lf 122606218043535)) (lf 57729259986953) (lf 16040943791) (lf 8486204919017992585240))) (node (node (node (lf 10000343173) (lf 8264979106917989695528) (lf 10000343173) (lf 10000343173)) (node (lf 1417261) (lf 7305649321597894688782) (lf 1417261) (lf 1417261)) (lf 53332287332425) (lf 2072701)) (node (node (lf 10403111059) (lf 8486466154184659615816) (lf 10403111059) (lf 10403111059)) (node (lf 9076653869361316282518) (lf 999883785980543002) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 9371954918371161194702) (lf 3326217)) (node (node (lf 837756402579759250) (lf 1466400) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 8523341883) (lf 130856648556636) (lf 8523341883) (lf 8523341883)) (lf 66527500509225) (lf 3277149)) (node (node (lf 35736342732825) (lf 140746616209416) (lf 35736342732825) (lf 35736342732825)) (lf 876635) (lf 2023669) (lf 9297915701458217795608))) (node (node (node (lf 13355786375) (lf 9150548923247225389096) (lf 13355786375) (lf 13355786375)) (node (lf 1433647) (lf 999877188910776334) (lf 1433647) (lf 1433647)) (lf 6376087579) (lf 139104127525053)) (node (node (lf 117108525703317) (lf 8265105231896812109908) (lf 117108525703317) (lf 117108525703317)) (node (lf 16711622809) (lf 990900775847247904) (lf 16711622809) (lf 16711622809)) (lf 12987084341976316444704) (lf 3162395)) (node (node (lf 18143888187405) (lf 2023512) (lf 18143888187405) (lf 18143888187405)) (node (lf 11806492703664705601568) (lf 1153051255569743960) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 16040960235) (lf 3260781)) (node (node (lf 125905424130211) (lf 8117261023746805940236) (lf 125905424130211) (lf 125905424130211)) (lf 1827023) (lf 8389599349) (lf 8486403077401597247512))) (node (node (node (lf 900812294652502148) (lf 9372080988917983051816) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 1466515) (lf 999880487445200916) (lf 1466515) (lf 1466515)) (lf 105181121531399715726983196) (lf 9408965512754617893054)) (node (node (lf 14429659287) (lf 98415417753608) (lf 14429659287) (lf 14429659287)) (node (lf 68723570860077) (lf 108862657576996) (lf 68723570860077) (lf 68723570860077)) (lf 130307497681061) (lf 3359031)) (node (node (lf 103914386137229) (lf 7305541231908302716936) (lf 103914386137229) (lf 103914386137229)) (lf 125358554284164) (lf 15906726117) (lf 3506553)) (node (node (lf 11342766243) (lf 120955675049996) (lf 11342766243) (lf 11342766243)) (lf 14698602707) (lf 991351) (lf 7379454319987958022172)))) (node (node (node (node (lf 1204359) (lf 7896107270340352737310) (lf 1204359) (lf 1204359)) (node (lf 1044936279962468488) (lf 693632413846421518) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 1108003719927611542) (lf 8523849851)) (node (node (lf 1006739465) (lf 8486466149786613104704) (lf 1006739465) (lf 1006739465)) (node (lf 1564857) (lf 84668301180954) (lf 1564857) (lf 1564857)) (lf 105785658228184424664186958) (lf 17249050817)) (node (node (lf 101165338640520) (lf 98415820865550) (lf 101165338640520) (lf 101165338640520)) (node (lf 103915996946589) (lf 129755660517446) (lf 103915996946589) (lf 103915996946589)) (lf 9076870068535266164902) (lf 3162443)) (node (node (lf 999903581552459926) (lf 1044909887320227848) (lf 999903581552459926) (lf 999903581552459926)) (lf 13490512009) (lf 140203773485231) (lf 7084261376612771282968))) (node (node (node (lf 11074117765) (lf 9298023796645367906344) (lf 11074117765) (lf 11074117765)) (node (lf 59927477723149) (lf 9530179598) (lf 59927477723149) (lf 59927477723149)) (lf 66526426865689) (lf 70926889492573)) (node (node (lf 83417800140907063963435012) (lf 9150593976835685220424) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4362543145) (lf 12616957984) (lf 4362543145) (lf 4362543145)) (lf 1843297) (lf 3293453)) (node (node (lf 981886983952621714) (lf 16576610336) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12953575583) (lf 130856782774366) (lf 12953575583) (lf 12953575583)) (lf 13282196222757233557544) (lf 3211615)) (node (node (lf 6509830169) (lf 8560289124092278980616) (lf 6509830169) (lf 6509830169)) (lf 1925339) (lf 2007219) (lf 7895981166252251250712))) (node (node (node (lf 13355901063) (lf 9150593959243499175976) (lf 13355901063) (lf 13355901063)) (node (lf 11745419407) (lf 1152999578523074574) (lf 11745419407) (lf 11745419407)) (lf 14832853147) (lf 9445872513899808129212)) (node (node (lf 117110136348821) (lf 9150593984532266614870) (lf 117110136348821) (lf 117110136348821)) (node (lf 105016045559963) (lf 129749620555808) (lf 105016045559963) (lf 105016045559963)) (lf 17248821469) (lf 3326235)) (node (node (lf 51129505521677) (lf 15570722920) (lf 51129505521677) (lf 51129505521677)) (lf 140750441922748) (lf 16040943843) (lf 3211631)) (node (node (lf 125905692598437) (lf 891789696731185164) (lf 125905692598437) (lf 125905692598437)) (lf 16040714439) (lf 8389566565) (lf 8265096191712208519192))) (node (node (node (lf 1155085) (lf 9150593961442522431532) (lf 1155085) (lf 1155085)) (node (lf 93091568025198314593337364) (lf 1153002877057499156) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 123709890978005) (lf 70927023841345)) (node (node (lf 14429708439) (lf 9127780360) (lf 14429708439) (lf 14429708439)) (node (lf 35738221912093) (lf 127554355527716) (lf 35738221912093) (lf 35738221912093)) (lf 16443580645) (lf 3440955)) (node (node (lf 846763051944411276) (lf 9445363544462503018504) (lf 846763051944411276) (lf 846763051944411276)) (lf 98530627489893313900199942) (lf 15906676909) (lf 3391869)) (node (node (lf 15503515811) (lf 130851279847436) (lf 15503515811) (lf 15503515811)) (lf 1744981) (lf 2089207) (lf 8265006121918684200988)))) (node (node (node (node (lf 1089541) (lf 9150548917749667250206) (lf 1089541) (lf 1089541)) (node (lf 12550774947) (lf 846754799298019342) (lf 12550774947) (lf 12550774947)) (lf 66526426882133) (lf 16980599019)) (node (node (lf 149535728975880) (lf 9150593972437638709312) (lf 149535728975880) (lf 149535728975880)) (node (lf 1564851) (lf 108861986488346) (lf 1564851) (lf 1564851)) (lf 123710025195735) (lf 3318163)) (node (node (lf 85232590957988797898440714) (lf 1062927584633184270) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 9298023808194401697964) (lf 14898937944) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 57731273498697) (lf 3342667)) (node (node (lf 35736342749213) (lf 103363220307976) (lf 35736342749213) (lf 35736342749213)) (lf 1646729) (lf 2105583) (lf 6641584554839210524696))) (node (node (node (lf 1351813) (lf 9298059825442386935848) (lf 1351813) (lf 1351813)) (node (lf 15906218149) (lf 129751902421006) (lf 15906218149) (lf 15906218149)) (lf 66526426767385) (lf 68726792364093)) (node (node (lf 83418980840616371656237060) (lf 9150611991234194735176) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 12416622761) (lf 14898937888) (lf 12416622761) (lf 12416622761)) (lf 70925010329689) (lf 3522833)) (node (node (lf 33537319477275) (lf 135805524607008) (lf 33537319477275) (lf 33537319477275)) (node (lf 17114325179) (lf 140753058660456) (lf 17114325179) (lf 17114325179)) (lf 15638257833) (lf 3318163)) (node (node (lf 15235063971) (lf 666609712812425228) (lf 15235063971) (lf 15235063971)) (lf 7315496973) (lf 2023603) (lf 8486313005409049673752))) (node (node (node (lf 2751668233) (lf 9150611973642008690728) (lf 2751668233) (lf 2751668233)) (node (lf 16040452239) (lf 9445795893325266255886) (lf 16040452239) (lf 16040452239)) (lf 14698569883) (lf 70927023726687)) (node (node (lf 7822230218758660702340) (lf 9371981940512506298464) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16845856923) (lf 1062970465587003424) (lf 16845856923) (lf 16845856923)) (lf 15772459235) (lf 3522857)) (node (node (lf 51131384569877) (lf 15973376110) (lf 51131384569877) (lf 51131384569877)) (lf 680003) (lf 2056427) (lf 3359091)) (node (node (lf 125906229436549) (lf 1044912086343483404) (lf 125906229436549) (lf 125906229436549)) (lf 16040714383) (lf 16712114389) (lf 8486466127796380549144))) (node (node (node (lf 11543879812) (lf 9298023803242437673012) (lf 11543879812) (lf 11543879812)) (node (lf 6936804533563976614036) (lf 120956211920916) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 123709890928797) (lf 70926889590881)) (node (node (lf 18143619751945) (lf 9395658764) (lf 18143619751945) (lf 18143619751945)) (node (lf 106115557187757) (lf 108864268189756) (lf 106115557187757) (lf 106115557187757)) (lf 15906676901) (lf 3350935)) (node (node (lf 990895282651824268) (lf 666607513789169672) (lf 990895282651824268) (lf 990895282651824268)) (lf 1035945575865450695) (lf 69826438324327) (lf 3539327)) (node (node (lf 1384489) (lf 9445777877827245113356) (lf 1384489) (lf 1384489)) (lf 14295916693) (lf 66527500640313) (lf 9371846795140289593372))))) (node (node (node (node (node (lf 286727) (lf 9150611967044938924060) (lf 286727) (lf 286727)) (node (lf 10920940896786378424328) (lf 666610816082149390) (lf 10920940896786378424328) (lf 10920940896786378424328)) (lf 1761367) (lf 141303956283577)) (node (node (lf 81605370723245044522893318) (lf 9371846811632964010042) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 516153) (lf 140747421515796) (lf 516153) (lf 516153)) (lf 1135030266232520860) (lf 17249067261)) (node (node (lf 84628054252200188107210772) (lf 1112473779885522958) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 103916399599773) (lf 129754989428796) (lf 103916399599773) (lf 103916399599773)) (lf 61029942616135) (lf 3547567)) (node (node (lf 52228882915343) (lf 6936669400828223897608) (lf 52228882915343) (lf 52228882915343)) (lf 1646665) (lf 13503584176538181550126) (lf 7895909108658213191704))) (node (node (node (lf 2483134469) (lf 9150359772062875484200) (lf 2483134469) (lf 2483134469)) (node (lf 128655344124076) (lf 1062927584633028622) (lf 128655344124076) (lf 128655344124076)) (lf 66526426882121) (lf 17114816699)) (node (node (lf 10134659219) (lf 9372081002112122585152) (lf 10134659219) (lf 10134659219)) (node (lf 1368215) (lf 130852219371546) (lf 1368215) (lf 1368215)) (lf 140202833862815) (lf 3211529)) (node (node (lf 102815008776339) (lf 12013748250) (lf 102815008776339) (lf 102815008776339)) (node (lf 4362592315) (lf 122060555403356) (lf 4362592315) (lf 4362592315)) (lf 66527500738633) (lf 3178845)) (node (node (lf 4362346527) (lf 127552476479496) (lf 4362346527) (lf 4362346527)) (lf 876621) (lf 1007733) (lf 7895963151853741735960))) (node (node (node (lf 9597689991) (lf 8265105207707556298792) (lf 9597689991) (lf 9597689991)) (node (lf 130304812884133) (lf 8191246159524894654478) (lf 130304812884133) (lf 130304812884133)) (lf 1794139) (lf 141304224522429)) (node (node (lf 117110136283283) (lf 9298276015816687157320) (lf 117110136283283) (lf 117110136283283)) (node (lf 16711688377) (lf 990895278289027104) (lf 16711688377) (lf 16711688377)) (lf 70925010313249) (lf 3326229)) (node (node (lf 33537051025421) (lf 13289021510) (lf 33537051025421) (lf 33537051025421)) (node (lf 11806208975238779568160) (lf 1062958370959065158) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 16712016073) (lf 3309929)) (node (node (lf 55528894341157) (lf 84671790792716) (lf 55528894341157) (lf 55528894341157)) (lf 6375989263) (lf 1859763) (lf 9371810764144247308312))) (node (node (node (lf 900812293645844612) (lf 9371981909726180720680) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1482931) (lf 9932374036) (lf 1482931) (lf 1482931)) (lf 68725987057693) (lf 9445881521099734106302)) (node (node (lf 10268893331) (lf 9372081032898448162936) (lf 10268893331) (lf 10268893331)) (node (lf 35738222026781) (lf 1071978764487606304) (lf 35738222026781) (lf 35738222026781)) (lf 59930430971941) (lf 3391797)) (node (node (lf 103914386186381) (lf 5682227753418909384712) (lf 103914386186381) (lf 103914386186381)) (lf 15302557896) (lf 13429788191944845393964) (lf 3408249)) (node (node (lf 8412526040113556504708) (lf 103363488743436) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 14430150867) (lf 16443547861) (lf 9150620972045170425880)))) (node (node (node (node (lf 1106053) (lf 8486313008707584557086) (lf 1106053) (lf 1106053)) (node (lf 828755251310133384) (lf 9445399576558056931342) (lf 828755251310133384) (lf 828755251310133384)) (lf 122609976631495) (lf 1121531563521933496)) (node (node (lf 113261375774854) (lf 9298059838636526469184) (lf 113261375774854) (lf 113261375774854)) (node (lf 516119) (lf 1071938082557329428) (lf 516119) (lf 516119)) (lf 69825498701911) (lf 17249050873)) (node (node (lf 84122707067016) (lf 16577052686) (lf 84122707067016) (lf 84122707067016)) (node (lf 106115557073053) (lf 120959567364166) (lf 106115557073053) (lf 106115557073053)) (lf 9076870068535266394310) (lf 3260743)) (node (node (lf 122608365592719) (lf 891787497707929608) (lf 122608365592719) (lf 122608365592719)) (lf 57730333745161) (lf 16040911023) (lf 9150287705672744402968))) (node (node (node (lf 11074084997) (lf 8486340035802906968104) (lf 11074084997) (lf 11074084997)) (node (lf 33538124849165) (lf 8707601871202370748430) (lf 33538124849165) (lf 33538124849165)) (lf 66526963769429) (lf 70926889607261)) (node (node (lf 14161240211) (lf 9150548940839411433544) (lf 14161240211) (lf 14161240211)) (node (lf 3825639465) (lf 11006148640) (lf 3825639465) (lf 3825639465)) (lf 8265145767599913156766) (lf 3178765)) (node (node (lf 981871590655615122) (lf 974880) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 8523341871) (lf 140752253354076) (lf 8523341871) (lf 8523341871)) (lf 13282196222757368004680) (lf 3293533)) (node (node (lf 4362346525) (lf 8191246156226359771144) (lf 4362346525) (lf 4362346525)) (lf 99740291233317385855844362) (lf 2056437) (lf 9371702677753190219800))) (node (node (node (lf 10134610055) (lf 9298122875837170237480) (lf 10134610055) (lf 10134610055)) (node (lf 61026049777679) (lf 1044913185855569934) (lf 61026049777679) (lf 61026049777679)) (lf 14967087323) (lf 9445872513900345131228)) (node (node (lf 99516071190661) (lf 9150548947436481200212) (lf 99516071190661) (lf 99516071190661)) (node (lf 1531963) (lf 1044943972181000224) (lf 1531963) (lf 1531963)) (lf 15101321437) (lf 3195163)) (node (node (lf 33537319477269) (lf 14765416540) (lf 33537319477269) (lf 33537319477269)) (lf 11806492703664705568800) (lf 15906726115) (lf 3309933)) (node (node (lf 125905692565667) (lf 738667307118886924) (lf 125905692565667) (lf 125905692565667)) (lf 1958095) (lf 8121131109) (lf 9150485864056349065240))) (node (node (node (lf 106507) (lf 9371846803936382615596) (lf 106507) (lf 106507)) (node (lf 1482805) (lf 1044916484389994516) (lf 1482805) (lf 1482805)) (lf 105181121531399715726917660) (lf 2105473)) (node (node (lf 10671546515) (lf 135798813097992) (lf 10671546515) (lf 10671546515)) (node (lf 35738221977645) (lf 11006574628) (lf 35738221977645) (lf 35738221977645)) (lf 15369789605) (lf 3424567)) (node (node (lf 121506572181645) (lf 630578720528236552) (lf 121506572181645) (lf 121506572181645)) (lf 15302557828) (lf 15906726061) (lf 3539321)) (node (node (lf 11745435815) (lf 122055186694156) (lf 11745435815) (lf 11745435815)) (lf 14430134419) (lf 1040503) (lf 8412471988117571960860)))) (node (node (node (node (lf 1335431) (lf 8486403080700132130846) (lf 1335431) (lf 1335431)) (node (lf 1044936279962452104) (lf 9445426598155821203470) (lf 1044936279962452104) (lf 1044936279962452104)) (lf 1108007568553853078) (lf 8389615675)) (node (node (lf 2214715405) (lf 9150548936441364922432) (lf 2214715405) (lf 2214715405)) (node (lf 1515687) (lf 990876586591125530) (lf 1515687) (lf 1515687)) (lf 105784551419033653416149022) (lf 17249018081)) (node (node (lf 101165338624136) (lf 135799216209934) (lf 101165338624136) (lf 101165338624136)) (node (lf 139100905971885) (lf 130855172161606) (lf 139100905971885) (lf 139100905971885)) (lf 9076870067985174806694) (lf 3195211)) (node (node (lf 999903581552459918) (lf 1062924286098145288) (lf 999903581552459918) (lf 999903581552459918)) (lf 13490512009) (lf 9372022478413690945710) (lf 8264852997332330070040))) (node (node (node (lf 1155205) (lf 8412616109902717845544) (lf 1155205) (lf 1155205)) (node (lf 1351112876580175884) (lf 120955809267726) (lf 1351112876580175884) (lf 1351112876580175884)) (lf 66526963769417) (lf 70926889492541)) (node (node (lf 83418980732527781374738436) (lf 9298167929425630068808) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 8120705081) (lf 13288128544) (lf 8120705081) (lf 8120705081)) (lf 53332690051161) (lf 3326221)) (node (node (lf 1286173) (lf 135804450734112) (lf 1286173) (lf 1286173)) (node (lf 17114341567) (lf 140752387571806) (lf 17114341567) (lf 17114341567)) (lf 15638257893) (lf 3244383)) (node (node (lf 53330676293657) (lf 8781650052977196253192) (lf 53330676293657) (lf 53330676293657)) (lf 15705260238) (lf 2056439) (lf 8264916047727113371672))) (node (node (node (lf 13356032135) (lf 9298167911833444024360) (lf 13356032135) (lf 13356032135)) (node (lf 16040452263) (lf 8560280120191559106574) (lf 16040452263) (lf 16040452263)) (lf 14967070931) (lf 9335178535360133824700)) (node (node (lf 117110136283269) (lf 9371954913417183887446) (lf 117110136283269) (lf 117110136283269)) (node (lf 12685107355) (lf 130849266401312) (lf 12685107355) (lf 12685107355)) (lf 140752589668572) (lf 3227941)) (node (node (lf 51131384602653) (lf 16577790056) (lf 51131384602653) (lf 51131384602653)) (lf 140750441922744) (lf 16846282987) (lf 3285391)) (node (node (lf 125906229469349) (lf 76971719786508) (lf 125906229469349) (lf 125906229469349)) (lf 13893165199) (lf 8389566517) (lf 9150539907251877609496))) (node (node (node (lf 81000834017453136196747268) (lf 8486529189186280128556) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 103916265447589) (lf 103364025614356) (lf 103916265447589) (lf 103916265447589)) (lf 139103053766869) (lf 70927023808609)) (node (node (lf 14429642887) (lf 16577003528) (lf 14429642887) (lf 14429642887)) (node (lf 68723839311917) (lf 129753378816036) (lf 68723839311917) (lf 68723839311917)) (lf 15638241445) (lf 3522875)) (node (node (lf 990878240020267148) (lf 5460875831733246869512) (lf 990878240020267148) (lf 990878240020267148)) (lf 98531217785703672605851654) (lf 16980484269) (lf 3416479)) (node (node (lf 11745419399) (lf 140746884644876) (lf 11745419399) (lf 11745419399)) (lf 51133264076821) (lf 2023655) (lf 8412616103305648078876)))) (node (node (node (node (lf 872488965) (lf 9150593953745941037086) (lf 872488965) (lf 872488965)) (node (lf 15772115117) (lf 891790796242812942) (lf 15772115117) (lf 15772115117)) (lf 48934106603545) (lf 16980599003)) (node (node (lf 149535728959496) (lf 9298167925027583557696) (lf 149535728959496) (lf 149535728959496)) (node (lf 1466535) (lf 10335485978) (lf 1466535) (lf 1466535)) (lf 140202833862875) (lf 3514795)) (node (node (lf 87421711769747) (lf 1062927585371848718) (lf 87421711769747) (lf 87421711769747)) (node (lf 9298023808194401697948) (lf 15570108504) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 57731273498665) (lf 3211609)) (node (node (lf 53328528793629) (lf 108860778528776) (lf 53328528793629) (lf 53328528793629)) (lf 15638012041) (lf 1941737) (lf 6862945483724127797272))) (node (node (node (lf 1105927) (lf 9371846801737359360040) (lf 1105927) (lf 1105927)) (node (lf 12684992653) (lf 130851414065166) (lf 12684992653) (lf 12684992653)) (lf 103971162662587912732344344) (lf 114852675792889672658288700)) (node (node (lf 86321931657363) (lf 9371972920119112007752) (lf 86321931657363) (lf 86321931657363)) (node (lf 12416622745) (lf 15570108448) (lf 12416622745) (lf 12416622745)) (lf 53332690018337) (lf 3178773)) (node (node (lf 51129505521691) (lf 12013830180) (lf 51129505521691) (lf 51129505521691)) (node (lf 12819226783) (lf 130857722298476) (lf 12819226783) (lf 12819226783)) (lf 16712016101) (lf 3342687)) (node (node (lf 1368227) (lf 81373255860236) (lf 1368227) (lf 1368227)) (lf 6375989319) (lf 2056419) (lf 7379562404179991855128))) (node (node (node (lf 4899282953) (lf 9298185926231953539112) (lf 4899282953) (lf 4899282953)) (node (lf 131403384938639) (lf 693635708623208468) (lf 131403384938639) (lf 131403384938639)) (lf 16846119067) (lf 115457138711704186634616894)) (node (node (lf 7822230220957683957892) (lf 9298276029010826690656) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9224227824150620029082) (lf 1071977664975962144) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 15369789603) (lf 3457325)) (node (node (lf 51131384569869) (lf 16577839214) (lf 51131384569869) (lf 51131384569869)) (lf 811075) (lf 1941613) (lf 3424627)) (node (node (lf 6641602578041397330052) (lf 1062926485121400844) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1843407) (lf 16712114357) (lf 9150548914451132366872))) (node (node (node (lf 11544002701) (lf 8265042163909842763828) (lf 11544002701) (lf 11544002701)) (node (lf 9002857885867424759972) (lf 122055723565076) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 139103322218653) (lf 70926889590849)) (node (node (lf 48930482233365) (lf 12013633548) (lf 48930482233365) (lf 48930482233365)) (node (lf 139101174472891) (lf 12617187388) (lf 139101174472891) (lf 139101174472891)) (lf 16443547813) (lf 3375425)) (node (node (lf 1302559) (lf 81372987424776) (lf 1302559) (lf 1302559)) (lf 963883583378350214) (lf 69826438291503) (lf 5829873772398985314328)) (node (node (lf 57727112241189) (lf 5682263785514463297550) (lf 57727112241189) (lf 57727112241189)) (lf 16443482325) (lf 113643749955258445950943320) (lf 9371909845535072895004))))))
set_option maxRecDepth 524288 in
private def p19409 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1cc08d426384c609ca043c071010d0dd61ad837480ef01bc03b470787b6274a37bc7070ded1b7638386dc8d7b1c1c35e46fd8ed21c5a148c7690521039637e80e48df71bf437d46d58dfa1b52363c6fd0d8d1bbe3b986ee8d771d0c35d46df8eb61b7a399c7770ee91bce3bb86f28df31cf437c47238eae1c8a390c7630e411c363b1870c8d931dc4364471b8ee21d4a38cc7710e6516ae3b085aa8e2f1d7c2d543af8e360eba38ac719075d1bbe38b83ae8d931c541d742918dde0a42072c6c901c92eae018836a8d331a645d54b9587de2ec22fac5f517292e662fb8b98973717dc5cd4b738be62dca308c5f30c212dd62fb8b74842f17dc10b46658bea1992336c5f50cd9199e2fa86668c1f17cc307460b8be6182a304c5f30c1119ae2fa866a816309b4058428184ce0a02289c5f70a25145e2fb85168a1f17dc2874b518bee2d42288c5f70a2114562fb8514969f17e45a744118bf21042209c5f90825105e2fc841684bf0f7412f45bd8b7a2f225c9c3d117a12dde11e8b928a8b15145bb47398eae1ce25d1c06f0282028c5d18076985700f41ff84ff06dd2fa62298be8985300bc613c1bb00351d6639e8758984b13a427a85ca8b0b19742c24c238092012c156452f8a0e14ba356c02b00f501b637e86ac80d701ac007806c83d318f423741e183d2004c0f0425f80a2097c0474beb87d211825f4c4510b952aae5de85688d9f1dcc36749f98ab62fa24e9c45b03122faa4e4caab13a6272409f89f89557308c09d81551555308e5638149152530860ea8212983f00f41b54c1d88aa0eda60dc44f09092fae5f5812e97b7189433449c58c7a159a1d5c86910ae19dc436425984b20ab21d4c047005a018a16fc26906760b7a0a9c3a902a604f40ab89cc87530ea40af814b13890ea64ec8147152d0e8e1d583a9074618f45ed4b7b8be62dea60cc4c708dd305e13482de982b09742ac8224982718dc31e8ae08d9b1b3405b87710d7d30462ae85ca981f08ec606c1bb045110562fc841498170f9c2e54bdb97b6159a604c13517d70054046481384ba15645f541a1902606843e24c07873e2eda602cbf30b95300e2728564980303a45da4bcd83122f32360c7730d812ff65fe848297ff0ffc1fc8bec97fb0ffc5fdc3f917dd2fe61c383e297ef12b42fc80f508291b0e3b186c297eb06ec0f24bf38ab60eda5f8c55d0ab6172a5f7cbed076d2e862fc8ba097db155c2aa85ca97d708ac00b809297d307041154be7806a08ec04047b98ab21ee25f2c559076d1ee611d87b897c706ec0ef4be1808e2d525efc39d176d2e1611d8b8497b300d40dd8bd88d6f1bf435b4bdd84ba023a394c7730e512f6e3a6872d08dd2f6611d81de97af09742ac87b897ab00dc27b836a97a702a432c4bd1808e02325e7c55904552f36054845b025d2f2e2fc85f509592f2614f85c70a212f1e0dd822a978b00c40344bc3809a0e541c04bc1847206ec0f14bbf8ace2ef63a7872e977709b4135801a97732d5c2b34bb7807610041b44bb580ce0194164811097670ef4012807716ae15923a7c73d0e9d045616481148b230ecc1da84ae8b1716442c583b6976303c420946698bea19a2165c2cb04292ebe13380cb057e0a025d6c9d102922aea38ec71d075d1aa63b186a8975717cc2a386108e971dcc3a5460d8be61832550c1551541064614c829503212ea6226818702352e9e1528356974b1c243a44ba382362d643574ba187ce10523bcc09714811ba63b486e88de31de43784a6b8be629aa5cfc5e10ae6193a13ac26304e91b6e3ad86da973b15dc32a428584ce0a120cbc6e70ecd064e0c982a5032d1c160a289c48d431a84382475d80ba0422351c6a30eba16aa5cdc4db0a251b9e3bb86e6973307e42c7851494d717643054a5f82aa297a365c149027629aa34fc69f0d9509fe133827e8507099c1414b978c2e0b4613282d0972b186c3334b938aa61ee60dd82248f671ee421787b28d8b1d5c362465988aa04ba13ec26704f9195632c85af0ca92e462fc80ed07ce104a5bbc5f30bb62dda5c7c5e10cae2e362df8500971717cc5c54b798bc6195a376c329069e0a4437686fe89c317cc5bc43598bee07d42708510822f16bc2e08404821f045c14c810e86ab0d6414a835497170b2c2ee860e971300dc03d4b87859208523a3c0cd006601ea162c2c502291a7634e8746849309245c2c03500f92e0e019816f00f518461638610970300dc1b546e185221b843b486ee96fb17cc5be4b7f806e01f25bec2cb0c21085e0f985148427084c14b821696ef0b2c30747d796ee1f5c3ef84190fc92dee166861096f30b34307441d883a213442a8419108910765bc8847083a210a5bcc423085e21025bbc7d30fb210743ea47d3884610bc3e94b7583f2136c2884b738bb618225b8c6b30e5b1d5c3964b6f87d2172a5b6c5e10b952dae2a983b696d315341db46d98e7a1b625b3c5370a0216642884b6588b60eda306c5d90c192d8e121807c96c3019c0328b5f85920842384c7710e112d7600b801300cd1bb63bc86ec96b708340334b598ee21b3235cc6cf0ee61ae25abc74f0e7a1ad236bc6b10ec61b5a5aac3d1011d2d4e1d983e285170a2c147834a8e831d0c3a040c9864e099417282d0817f02fc064801a83b307340ec801a96a307cc2884b4f81da104a2ffc5ed0bfd) (ReplayFast.packedGroup 6 0x1d6c1bf817f080e125a6abc2bf04f9355602287729aa70fdc21f4d51845e01da6a7c67b1119353600b8359070109ce1e082728ee30f043b882729a970f2c5e14d4989b6143a626cc4d00c1351e15e827c9a8b09ec0ef4d438c7a152c5dc4d41857e034c08943118622195269fc23d181934f60238c01172534ee1c58043081631441ba41e982ae12ec22483b903d134e6015823f00f933ae0bf8cea9a6f0e7c5d54d3587220d9a699c1bb05ae08a2139c04304e534c627584f917d2120a697c4cf07c534b60dd82229a5703d42094d298a6e2dd2693c39106d12ed61cb806506fe03b45da4d25815e0fca687cd0f00ed348e2f184049a4312741f14d1f889e2daa68ec2b30c05345e68b8b069a3700dc1b74d198376079a68bc3451581345602983d706fd324e0078c929a270f341f14d038786340a66dc47b0bc6193a253c4a706870d0c33540d1882a336c20940c381a2030c00d4d1188261812660cba311ab00f41b748d1887a27ca455cd1113d115ae10089408ac7034c45540e781d6039c00d43a78ac60e9c2b548af81e2006a455c5eb05051f7e46889e68f9708d41198aea887b2c1c1178af688730cfc19d8bce885310a421c843d0f96108c3e7443d8856109445a4439885222ac3e4843b115d10a621484390fb210dc3ef4439887a10e446a44298842109c21487e48ddb07ac3764087808a0f0c043494b8ba63302468c23113c9233e02a8380919b00e406c47d7929625541c489468c0b1f5c30288cd084a107c46848cd919e10c446a4605886a181421588cc9a2327bc20589ea9a1f2dc42354d0d808a09ca685c3b5025608aa079c0f301d20192684c62105bd341e1e883e297730ef45dc80769a0b102c681c04506e934062cc8500988f112c6234cff8aa608a267ec24316fd33ee1fb8c3898c71abc03b4c17847e01fa5d7c0a90c3f0b5c09945ff8b9e17fa0fcc58f03f2144230ec61d0c3e0eda284c00f002e079a1ccc399009a14221b6c54517160db2198c331182d22f60298c628d0f1a1c1a085930be922ee2f28621182e0a5419c8b7704fd20ee2c5866686330c645d74837885e180a16fc12105bd147e28f883b1072146c41b451f8a3e14a429188ba8a3f230428f88bc8c37186c3344cf9889e33de1ec83b699cb0d6c6724cf58a0e33ce298869d0e2133c61a1866c9793100c5e44cef9872112465b4ced807a13dc1b74ceb849a0242674c5510a9e339e1ff83f90b9533963b9854b0e2912be1ed84ae99c7112c3774ce1867e066266fc4df09b6006c1c1838107a62e5266ec3d31721336e1e9838099b3116c0cc4c378ab230da666c5e9199931ce2ac8c7298e331c424b4cd78c42305a0c6c18d0119335600b822499a71164668c55d076d333e22c845719711c563868714999b076c13f4c87873e321a665c161171133261ea8bee998f00ac662c16900f5330e31a84c708e5330615985ee997f19743c94487890e12142f1861d0b95189e0518c98867b189c19e8666997b1c8c3874cbb88be117465cc4eb09f2172a65bc72d075d31963678c6498033004032442d885a10641ba4cb582d22e220f2c4f703c932ce38686d099630ab408683a8995f03d420b4cad8bc21402655c3c50d9132a615f82808e631b1c3984ca7837608f40f1425984aa0962652c18d031e0ab2651c3ef0829315625d8c549943001405b4c9f815204ca64ec44f09051bde055840f07e51a8e0e8801a855f1a8c15786e504c516ae37b85aa99370a540ca4c998306113408d477387821dca64bcc7f076d32561fe8ba29927005c0f24c91814602da647c54b0ac932360e084e29917089411481ef06720982284c3d50a1111a625c846899131b0c3684c8789e22eaa642c40b06e5320e28388ac9903102c61c8c7b06e70f04283837298ff15442a785ca98fb17a41424c7b8e1a1caa63cc40b06e931de5f485cb0aa20eda63ac5270fe531ce12e822a98e31bbc39a4c6f8b8a104a636c4fd183d31ae27584f906c22fa42448571076d31a622e85ca8c9319245f483b6987f050461f4c6780562d8a632c735092d318e1eb808e97bb0f745ee4c4980623122630c2bd0bd60a0262fc03d09fa0dba62ec33d0c4e19b262dc4db0a2131661f3841298af00ac03e4c55889211aa61cc4491871314e19c8c1698a3125c627c7390e1d194e2f18652989b1c243524c4b87d602c2624c395009a0192623c0a3028a046a622c62b05bd310e1568c4181de03cc00d4c3f8146046a61ec01500c930ee09b8b88987312dc2354c3787b22d9261acc1713f130ce1b48c318bce1402617c04d003530b6390872a98471c9c23540639846018a614c6c70ea12f461a586f38de61c025e4c3fd0b951df637b877c9767056c0128076976300ec1b74ba9875a11ba5d1c4ef09fe172a29cc5db0a72136c2804b678a060dda4e9c031102701341ca80668fa72d6422587d3023504765ac844b023a1f4e00686c88eef112c3bac0a302391dce28382728ee3160c3b4c7590e211d8e01d840106dd1d861ea837e8ebf0f5c02980928a1314241c0475b87ae014c0464757809a30a23a9c2cf07ba204a3a1c06f17651cf626d8b668e2f00945d146cb80e62ea232fc1410d95181621d87d28c0717b430146018bda18122f7c5ed0c010de62f7865e86ef0d6c1bc411d80e604721b9c35b06e509ce1ad83768237)) (q (ReplayFast.packedGroup 6 0x12260b8864d176e10043b18c6b0762122263cc189012512be22d8189095d1bee0218c7889a3113c26844998306189c2268498829f053c13882310c6e1bea4bdc97b012537ee3878739092935e60548db899e7010c1e08d788acf0ee42b342738a0e0e3410084e719e609ca626c38d0086080462687728df70bec37d83a6974b1dcc5d28564840b0ae41024df98c7a11ca611c7d31845378e0128de28a671a742994497892e189a632c44d18ca30fa6fbc15b17662dc467d4df580622eea24dc3c10cba12f4205849a9be72e240168065019a366a6a8c0271aa137c625f840b11a51cfe2fd88c0892f125c36ac6d50e7d37be3e98726910709c44414c85871232121b9c40b1b16313c1b94deb80620e740794d678b821942402c4e7100932c6014814f04e202d20e5c0ed082d04f60ac8271039601da08dc40b0306125c226813d0e6a1cdc367870d1bd6046a638c3e111a506361ed818c89331b3c39a8498930f102c63848799aae01aa43bc8771046148c43c410b821632c24c0c7590b012016119854b0e85190e3218d6690071fd440186751009051e0a389870282260266cccd9026535c62618d7085db0bb42384d89809a0e5c6c44ded854e0a5c0884deb800a2b226f4c435086221d246bc40b097a197446b4de79222244c2e54c1b899e306a6f2c095132d378e0a680769bc30aac14d81109bbf099c13581de8c3f05ac30f4dcd84ce373217dc637068a0bea6eec26904d608aa2b3c6350acd0ebe1d78ddb8e5a11c21c1c04d070536861268da09bb3152c31a85609baf102c6cb46ed82be1bb26d4c05306fd306631a8c18993b00b4079416582ca36a2608c22b13f23042631c4cf19392a5e0a08a9718c537561e284969ba712fc6db4d878976361a245c17109152f360b28bcc9ba3056c31a8bb89b9f115409a4c99827632626e6c2bb05592a5e1e28a969b9704040a280b69b932ef41d34dc78c7a052c23743258d1217d218fc32504320c7a6e2c043159132ae2a58caa9b871b3c64c4007800e0182377c54b07821b22271c54b07821bba03cc03302da08fc03c41bd837a138a2b3c54b0acd13462688482993f058464f4dc1837608e413b81e69b7f09742ac85969b7b11246c5419785e6065a056c0ad003536ee0e982bd062a09f2104c20b04120ab26dcc163026536de20584969b6b03a41564127837636d2053c01b014e0962045c08f07660f6c00d822b011603bc0934db5847235126d9c1710909346611c8d18870b0f5c1c24c0987b606246044db1972a006a6d7c44b1b5d1bee37d87508017002c05d4daf827e11aa6d6cd7b1b571c9c0f44da1837636826d4c4550911368616b823904451b3607e86270272028c36644978306113424b4bbf83d218f45df4d5b847e356a638c449097631c254bc0731b41299624383b694bf05ac0984353866a0d4a093c33b024e065232fc65f14be05340ad8a9694bf197c52f8a648d470774351418d809e06326d3c44b029211ba4bdc01502690e162fb85f900a60e120a3c14702b225ea6d2c5f70709368e0aa8c549b4311343644d9f84da09a40994d9d8376314a634c45f18d1314e1148c53044922ee0f388bb0af1346601c827b1a3135c62fd84448ee3141c3b8427f8bd209fa6a1c5f901ea0ab22c2c31d02420c921d4c3c50b09042e08583a89a7703a40884d05878235c2376c2351a850ad615a86ec99bf16e466f411d80e604723e9c0730fa51cf61df8d3a856717dc39e41978566065a41bc3c31a0917462e888369a1b0f0c6864ad3865a2b4a699c2391a6522ee18288ba97670eec5d94777828a1dda69fc5531a7d366e01b8368991b156c6464563857e158a18cc5e5063136660768ba0972b17e45ca4d978892125a6cac4db0a762d426a2c0391a89364e31683a697a705945e94d91872a2eaa6c7c39d1755363622a816b091103ce0238b9301e62f826c5c4bf08160efc24b4b5b805e2d6a6c4c3cb06fd2ed6015804d07962ed2060c0c10035361e224846e9b0b05a422a83d100f601fc0088133043e0eda313c1390c4d360e2ac8226992304e46484d818bba18226bfc3b90e521d2c23583ad0ac92fbe1fc847517dd35f61cd84f7183d35ee1ad8449077e1b226bcc38d19c935de1cd84f106d535d62a982249ae70f2c5b54c4580620e541b4412b825631126b8c071008a0e246724d6d87ce1042655c449195531e61c68772832f35b40cb894a95930efc63c4a9381da04424e4ca93030e2b2231fc6170c7d054e0a989c8995317ac0698ca88bdf173c29482b90bdd1b9637886e49adf07ac10245d78bae09d26b6c5d304c51a462f2827e8c1b1a44163860c9a3b10ec36bc5d31a3917662ec86088c2b0d0433543798c2a0de20e5c6d703952b4e30c8378955b061455645df857a17a40eb82828583177c160860e949b0b042ef827e9397272c51081831499272e0c3818115a504360a289ca81e70cfc032806701e6300408681ef05592df62ee84e096f70a9420946b996f62df40354087830e1b2c35c8086861f0c3c1aa4d6b805e09dc10581de9ad305cc040461f88aa187a6b3c64b0b95357e22783cd1abd357622a816b1ab93596156825905a6088a6b1c45709592ebe0b18bae9ac3014c00d4d5f899e12c26aec2d70261356e0b3807e810300d40404245806a091403e4081848a02026acc3d700a6) (q (ReplayFast.packedGroup 6 0x2a1c2bf89f718fe31940438a870afe27dc5628c27168600cc03e8ccb00f22aa458580731ca6112471e8daa98cb021c543857f13ee2b145c18b2f07722d0471c8b25167a0e246324c9f970627da63fcb83165d309e0438a870afe27dc5628c270e6a0efc5c18ccb165e2aa425d8db71649319625f857f13ee0efc0438a87199601e4554811b1615309e394857f13ee021c5438b83165e16645628079168207a458547d5830e319236ac40b0da91e8e6e28c7b19f51b5662386d51b2d021e04386ef93ee15fe562896112c6025c520809b1bd626b22bac4bf0306113439e40878166021c08789ad158a2c9407f80370aea0da41f086ef0afe2cbc26283f70fa915fe5c48ac502e602640958a408aeb021c4d68ac5164a03fc01b896112c60fd42ba8cc507f20ffc55486cd166e34bc70086ee8aeb0fd404389ad158a2c9407f8b7f045a2cbc262857f16861bbc5c084e50aea2d041dc854b0aca1d343968c6b18fd1bbe5a1839107362c6459e85a5189a327a2bfcb25158a2cbc26283f5010e26b401080b3021e03fc5bf859b079e166459e8d8116820e3c1dc857f17020e441f08b190fca1f84021852909ce018457d86a7048a1ca46358b0a8aff0d842f38c210f9e10143d183e90a460edc2c487cc810f2b1459280ff171204dc5bf822d016625844b1839d1b1e37ac5da8d9b09ca179c5208b1907ea15d45a080870b360f3c59e83e3071212d423e8b2f022e10146bf864f0b8a1c2c38f85011a1a111412281d50a462c2c31e883c810f2dfc6c785751682258c4b08deb148202cc5da8b1907860e746cd83f509ca2e2409b822d006e2b145a185a50a6e150c0358d990dde2cbc6628e0f08fa2aa459b8df1014612fc24c857f010d1bbe2a5835b00e213141dc85650e921d34377872d089631ac6134e0197da33e2664c0a3028602da651cc4d1685327e1248afa98ff08fc5854c279552356c5854c238aa63672354c38b0086040c4b089630046308c223845b08b2333c5548c25168204fc59e83b908d6080439586a900c1308e4b08963076e152463f8bed09ba2d045a185cb0772026c1e086230c5227dc2598c9f02fe2aa4225813f1845156e68a809914810ace61383e7079625844b182b3093a33241db89ad1c02156c6c78cd318490ace65183cb1c5231641538e570bce0aca72bcb811b1e27dc4d680950eb62902664c3e7079612745628cc91702395604d89f699930edc4b089630bce137466985ca984f0f9c1e5896112c631b460f8d7d09fe309c24e8cc90b49309e01e8e29172a0dec6134e5384862d025a4cb83150d065e29481c5032d0d4615e8690869b099c15e82ac850f0d44143834c968b2d24583863516892d2631b86391691394616e8c109c9f10f44f34e4d809a0e540188c4900ce2e446ca83829c9713ac63b4cdf8062337a009c55307b6334c1db845b13ce090c00945338a661c42709c031072a0134034489f8062384a33cc679113d37661dc8dd89bef0eec6fb46cd80421b326d1c3bb1b4512961e78be483cb00f40f2432d865a1292713cdb11bd51bde22b86f6994703d471340f181e2328a672c3c119c9121e1da84869c93188c1db4615894e185404846ab8d3a1aaa6e2c38b1b89391e6a5802b0a7a204a626c023189939161fe8c249c87102c641c389190539062f384049aa712dc6a94e3f89a62c0a71ec35b0ddd2f561cf8bd4992b32541b44e3b8b8a1402709c39d1b1e0f2c2ce8e129c7300dc6bb45b18b8a16c42024e3796e636045d8412b87a22f742ac825d002e0edc048812b179d38d62008e338076349a718c39b176d38be1ce83e29c5b11f46cd4d298b1e34a2715c00f16a915ce2b98cac9c530df44678c5896a70e441e58b53076d389e2518c589c4b18f45854c3d802230f2606c2391819388e6aa87698ed23886283854b0782160a70fc4b718a132061c48c809c3b108c45947cb80220054033443d8f9610f270dc15b1009381619c82289b7317145a7489f8ce219dc44f4c6f8542172420941f99a2a014c1e883810eb62d5407a8c6f03f1117e22f8db899bf36441ca804d19be3812627cac9189e362a70cc4e51a35156e0188bab06d2179c2ad4e018aa20ecc0268c451c020f9c1bf4e1799d20eda70ac3d31c2701341c08d9500cd36ce2678db29c23003c02b8c5b06d5383e1ce8d2e9c1b154c2adc55b0a01382e1ed8189181208640484d2f879a34ba704c1890961004e03e801318a5381e6cd8bff97fe33e2702cd91186231126d3c75b1a0e128c68a4d038776369a5d4cba90ad1029e0dd80a698a30f1c2058c511a05065e33f81969c0714fc5b94c4b89fa363a08fc09b156903ae07480eb011903be077811f018a312a700ccb91b211866047833f0119129630c82d0893f129424f83b687df0fbc07880b09bff014c1eb83809ac309ac1368d609bbb08b43e04cff8aa637723fac26b04d231ca3e0c26b04d233fa111c23f16fd069614f829d04d609a411182290ab209820cfc5531bfd066e0cf81a503361fd20cfc7c1033e1e026ffc26b04d2090c1144dfd806e2eea6fcc26904da373a617c02b185d0796135826703c930be135826d185d37d6135826d005a30ba604c45b181136c60238df49b3f05ac22a8d9e9b53014c1eb8da91a9a36c26dcc0a905b636e2635c1571bf1085e10b8d4906b2078a4c0c9810e21) (ReplayFast.packedGroup 6 0xe445c0426d98ae171c2da85c91b1e0e746cd886b0a02075403589610809054e431885d0b3623944aa82930b6a167430583cf053a09ac2e482a104d209b45e787f5113e163c49f802f0472363c0ea839d094a0da41f1806b08ea1014066827f02a61482472c59b0b6a166442e85c7038614046c7489f8fea0692431c59910c521ae3568e2f073a38b2431c59d10ba166c04383cf0d5a25642e385b51c5e363c1ce84b509ca14046cd824507ea11f44a1894f0c6e182242ec8f30fea243442dc09912590ace27c82b28fe31fc44f648098a86084a403c04b00cd1fde2a1854116b9089e70682268e0b116c6bc41398cbe1c144e689c3027227623f9c9f70c6a27ca2ddc5bb08091c163f9870513791fce0a8813f13751fc655d809b134517fe55d8097146d133626685fe8fdf27945158097155d1d065088097152114b655f8097147514ae4b489f104022792086c9c1021a27ea292c051011913363b687410999147e295851e8a431484292452b8a5a14ac63a452d900e14b43f747ed88aa120a28fc51f0fed1cfe19a81948d470e0c1bf83d506b1148635185210a5a1fc2351c7ed0a461fe2292c7fb0fe61494404417582fa373c0ba45278ce2216228fc7ed0a521fea28ec51f0d461474295852710c51a8e35185210a4a2172351c85b0a5a2392198c67310d509fe66c812c811706fc028808a83e3188419840cf8d4609fa060c0cf018107b60f881ec8de70ca437946d580420fdc6e5401380262ad2352c3890b2b17ec46345898a86363a1e1c3c3030e12dc36a401380262bfa08fce151c99004e00989e7128a250c08f899d1bd62a1a009c01316022e0c5c4803714ee05a454d86a51606060c22686270d9e1cd46c58afd079611ae1c88d2708fa0f8a009c46b073a004c5568a308a7b0ee4661446b802628c4556846b16060f342ca8afd009a0dfc6a580130e7e2c1c1f184d3093a2c2c1db86350a9216242d28e470a7a2d6c4f388131c9e055400e8bb88e7f0f3451883e315522674026837f093a2daa2cac01314621cfc2ca8aa913391cfe0098a31155a2c1c2358b03079a0f8c2698b0b0c6a12d40098a31175600c4272836907ea2bec304c3b90d5a315c09b822d1b9211ca235c46b133a1234231860915fa0f2c1f1889f09ad182657f846b133a004c518818509761124038835b1b1631442ca873507122c1c58283b90b36138c58445958c122a52235cac50027004c2ca846b13ce2c944a289431bd51656581873f073a2672235c0131606112425d812b16122e245bf8d9b170204dc116824307ea139458383b90a9611ac5de85648b230ed425985910b2a0d04269866695d7155c1db401380262bac4f34b2581362672575c9451c4e047c4ce401382562c245c28aeb00ea0f44231894512862e2401b8b7f1c4e004c66981371c16267457f8b07153605e426283b900e6112c59283f508060ff4062846b0b961c9c0e08e3d0036014c57e4b2f89a61692592c0371b36349c1cd8afd04e62c1258cc4c30c6a340a57dc09713cd2ab604c899c8e7f1cfc1c88afc8e7f112425d838715fe040c6e2840b023e1cf438789e703061c8c54d8d53199629da304c59f160a141c2bd83711b1e0e7427c8d490b422c2c5828aff0c120e2439f46a5899e0f34717899d155a1a9457e4aad899e113c5a946a5889e0f341db811f013234bc4f38a3107362bfc5c18b7f1b0a2c1453b822d0ade2a6c58386a50e121bec2528b088d4b008408187490d4a1afc5568c9115d60fd446a8c6309ca364a562c09914612ab61c6804300460804030810315692aa604c8ab4952b16645844a87812e28c2002c4bf00090d460e9835083db07b400d46f381921bcc1a446238c461992520c1ef04c11b86370825293970f745b4475b8eb6023402784169393272c54a8aad142926b63158c5292c72bc459482011345046e1df811a92c31d1c6cd4005889a060c1c483bf1b6e313c39a80051b851e662d78b8c8ef32aac23746ef894632ba0d9c5c50b7e11820d3c7290e962ea20d0c1a1034e06cc3cc46a987a20eda328c9c9143915fe1e583b686f72e5400d837b01ee105a2adc03316c50ace6678c96810f2b1404389ad0ca20e1c377857f164a0e2c58c8d9b0566156a2bfc57f166e0f345fc8650810f19441c3857f166e021c25a8d12810f021c54386ef0afe2cdc4b089630d5a315c09b822d0d5217845a046a9810e2a1c3778ccb155219441c3857f166e34bc597844b00f22c2c1dc863d08de1cbc3a783a709ca2e02328c6ef0afe2cdc0438a8712c2258c5628651165e2c9426286a9135a17846c7839d18ae2d042728d9b00f208b41dc83f5161631ac31e8dc88d53021c54386ef158a19445978b25098a00cc081807d19962e2403c8aa9026e2c2c225877915f6090c5a083b90c7a11bc395872101321aa45208391073604ac58c8ca316791de65c286ee8d53021c5438b250dde2b140818651165e13142bf8b37079a366c5c083f507fa100c21f84070d52156c58c465196861bba2a6c54d19ed178601d83cd073a363c1b485e7199e0ff464b4571889e1d8c20083cd1b66318c1db85e10c3a15c4328457f891a1de426b857f16320f2c1c883e2969300ec65c836a8ef32b140438a87193e258c4b08087150e2d2404d89ad193a1de25a4c57f16320e5c4d68e551687021c5a4457f810e)))) (q (q (ReplayFast.packedGroup 6 0x22a445f842f08ca14a426640e181ae21bc4648197110203243b38733112222e434188cb0d3617345858301062a221c3fe84670c7d035e06988c9032e2204064876f0d421d94378889111721a0c06b80e711961a6c58580e10ffa0c0c4438327172d039e06b83190ffa03860d8828681af0bdc17a88cb06321ff2069c0d3107e22e444887d1036e232421d8197110203243b786a10eda1a7c34182b7069e0a3c3ae40d3917222443e881b71192065c44080c90ede1a843b6869f0d060af406981d310de0a1c15b82e105ee0bd409088cb0ffa20642f280e1020e0a02069c19711020af445c88910fa206dc464843b01921dbc350876d0d3e1a0c15b80d305c21a4434d8ad881a70d2c1458329021221ec02d820e8193224445c8683056e174445480d30fa210ec0db86030c02173c28c88bf019220fc2ef82bd03ae031c06b80e383da0842064c2b70c06173c45f85cd1196180428c85a90b4e17ac13385ed0a4623142fb8d2909b621ec2b98329056a076c1a780e310de1bfc45886f107ce03240f085ca81a7224415b88b90d06174445482bf0ac632a406981af107e17bc11b88bf10de07440ee80e7022617bc45f82e1056e180c30085a70b9a148c46588c5060a34a444386f310f506be44882b70d06174445480d30bbe22fc2e78603084606bc45841979192224445c8683056e0a340cb85d11151065e46488b911221a0c14686d7084622c42fc82050fa207142e982b707ce2e446cc83d3032e20fc0d780b3019a09d43fe86e7036214820d7c2c91525065e464894b0a32174c13782b7032e148c45f88c50bce136c01a8d290b9621ec22c81af0e061ba413181c31c1a0eda146c89111721dbc35088c9038a1a0c0dc8286840b07143418d1d036e1dbc3508286838b1a0c15b82e105de0bc417982e310de1ff446588870432342443d8819035607143b786a104090a262408b78838b34742e886d70fa222a421180cd0902178c0e242378ba217bc45488bf03b6158a089c423022622c4033804d1b31048617b81211195041e05980d5020e10d445441e18c42221a090c2e505ea221c3fe812106760782103c31706a10816194834e838b10141f388b0835f0ca41a44197910223240cb828d0025065e4648881032e232c0e285290b9e0ae417082630dd61b9c36d87011ade21ec102886f04320c6c44387fd064e06bc1a34205919214a444081c50572173c13186eb0db61b9c38086df040a081c144809b046d0a360cb88cb038a14a415c82f105c60bbc3fe888710de086443d8d6f0dba1dbc2f7866f0d0622e423f8b9c851307ac43d8289051a0d1c17182ef110e086443749479ade221c45dc21910f520ee2ee826a8baf392441d410d821a050445d42b18562175a1a9c19106a525166698c0489ef13dc68c494380860404030493f8b363402496c03106d111be225814b04623724237492787c20daa492c66d0d3524365b98d8106dd23fe6a488ac8ed31da464248f38a2a2e640fd8b5491c7141c4c086fa91c32fa453248a18bf217dc1be4141829a0504548464d8c9a191c2d2467f91c2238c33f88a0837b142c0de48e597d22fea45dca8b0292298a457c299052a06621efc3df076d1536667854c810305b40404469889218d4234489f82e6305a0dfc1bf04aa35d23e0c5531a661f02431c2a3052a0852254c4a91a5521760658d5690b70cd40cc444581fe111236ac0a30da907e61c881f8823f00c408f420f83de083a16cc55d05b230323ebc3cd08ae0eda3e0c5531a7e06ec27e803d11751c761c88c6c8c1718640ca460987f2392a286cdc518f630e202bc0570a1a0e022e3c3e90809163e0738110867f11f423c848117f90c2e2a5838917490b1e1ff8bee84f71d641d4426d87360daa0fccda703f1029e01c80a684d70b1c305420d867e36d20f2c03103da2f1207bc0f7115d03461f380d083c30c2c66b415381f201aa06ec3f51c31036e06d80dd04f605ea03fc54b07921c7201ac15303ca25542e38959006a24fc119823111fe01fc009403583ca25540a9822d04d6099c13681e103ce083401a426d83ca25540a9822d04d6099c2a181df005e00d601a88f304da23fa03fc153045a170c2da829d052609a413385a300fe05cc3278357063907960a9822d0f82163c28c8153045a0a7c1498959046624fc0f282151b6206922e3cddd02a5163e0a9822d16fe23fa0f2c26b04ce00f40ef419f8e921c6c710415383ca36c42c788ff033e23cc0a981e50b1e23fc5c2893f12b225741e885c7053e37f45c48053026e145c30489550b460e6c0438d9b07c60fd425a847d129e0ee431a8567177a11ca304c273128e17261c88dfe8b1f07946d888f304db026c49641e5921a079442d88f283cb054c4ae85c912b2152c486829f053a0984135826904560ecc0f285a30b7a25546a589471b1e09b427288ff077a15943a487090fae35520f2c26904d60a7c14e815304c208ac1d981a512ba17244ac854b121a163c04385a50742363c01881e506d213941fa885d129e18d449684c7012e182447f485d9b1e13944ac8bb710d6249447f824b0e86367c0a089268feb34e400945c982a60a7c14e826119fd163e2c78293053e08442e481d5034917262c78293053e363c10a458f8a86163c106890d11e602545c288fe8b1f0a7c1498d8f041d1486380828684ff) (ReplayFast.packedGroup 6 0x3224623453b896e148e20588468a430a4c14f82151bbd138e11a8012899b3684009419f833e145a255cbc906d112a62258dc688cb1544232425b827e112c12d441187da1042222c3f708890ba622a8be4857f0ba415f449387fe13a4472447f88ae309469b446f889e0f645e58bfe88d317a468d4467852a09f2103c3d9040d119622c83b688a301e4009443587b631e206ec0dd04c50dde16b8c0886e72f046548bf4868b021c1a2801286a3113c1ed83b6869f0ff422f8c24866f15641ec8cd316de0eda199c63d006e366c1b5830987ea13945558262860b12c46a184ac85f309c41fb80ff00050b960398ce285ab0b5409a41638956058a129cd4710f109065b18ac0845726b411441ff8e561b0c001412b847e04aa0f9c3370d12186a0d5c45107f234920d1c1f30a762e6a005c6c3001506766198baa8337066c0d581a3033a1e220fdc5e7181507d66c48d4b1b1e0a3c6ca8b911c25069e1dc81a6817b18f423740b9817202f444e8421112d02f621b8427112502e6446888b08462222001c0bd000602e20cfc1f503f6006a0b1cbdb1c9219a2090c3db0389037e012814100ed02b60bf8752813b156467c408f860a090405689a9066608e44cc823f0a56023c06f809c8217167404340df847e08e42958097131902764d5897904ba129422383cf0ab208fc11c852b048226a41de822d17ba024400a800f002e013c0bf822b1a160be4090830905fa0c1c4c2871712fe037c4d08401131a06544b182f10b3a12ac25084c51006021a047c3bd09ce009c0ff806f045a15ec1a4854b064e1d243a8899f05ca1c2438d8e3d0d6e0f040cf8581088e01dc126832f026e042c1d9821f02c625e4129808f0dc6005435d8133013a0ae609d898482c70ef4022830b1341042e22383b70d520f344bc89a5008a124c1bb40ad866600d411f8241047208b46c480ad13e6279448189e909ce058c4dc810b05ae363c14785e718620fd42e289f9069e09344f782b913ea388c19ac38913d50ae64f984a508aa27b42ce80870fe6372415c41639206389a085c0ad047e271c1208333047236244f489d1008a01cc4f289f31b1e0a3c1ce87990bce30c4085840113d627b41c483b9089633944fa859d010e1fcc6c0864f0b29042e4df8029137e0a3c1fa89eb0b6203fc64886bf1c1e2d6431389ee815b362419981fd048208e4116810b066a058c0568351045a0dcc0a08a6686e7299c1ce828f077a009403b86b10d86009403583f501f202dc0518a9086a30e7404b8a2b1422280c1a8813b100a1abc51f8b59094a189c51c81d7889e075a056c24103fa042c0564351877a025c6f18a02815b0b5c01a82410472363c018828f0bce30c42dc85c5038227e4056834f0b6233846ae419f833e0d221a7c3cd08b625121a5cd8f01a60a3a1a3c3cd099e0edc5f98bcb090d058e19a8239048207f41998d89021608fc116834b05ae35e4054861f02c604b4382844702fe0d1c1a78a1b15762af455c83891c3d0d3e1de8097145628dc51c802702aa01dc35787191b1628d21a5cd891b1e0a3c20084e507ea0bc43a08347077a0d2c04b8a2b146a28dc013844b098a343a1a5c3bd155e286c55d8ab9004e0114185807715861acc396859d1632021a1a3ca33012e2ada178c2f102762a8219acd89048207f4199810b147a025c560410b845a2f8412a825d021613946c7410b82161ad43a78335068e0d261de8c8e866b257c713410b821624c4713410b97c209341e880470c320cd4085834792b6389a085c035077a323c6f187490e3638844a4810b14f10cd601a8b3f12be0ef40858de315090cce18289a7047e27c44ab8e270a590c1611c8305047e016c295832981362afa193c3cb07220dfc708837c864b010c1c6831988923392182c239047e0c1218bcc1b062b0f340e2430580b614ac100809b155d0c06598820115e50be6115830104490bde118801285eb2b5407e8a8c85e70c6c5ce42f1975a2a42177c09514690b9e04a8a0285cb08044cf850713550afe1938bd1057d0b8e14c82a704290b4620a80f509610b2619c8d3e857f185c19382e905a103a6074885a857b11240c28c50827b00a409e42b9877211a215bc04d0d45022e12a808a85630efc6e94247848e1f02147c39d12590a361f684a880af0f5402b428b866e0c92143c025152d08be1c48372827b08bc09e4275804a3742137c3b9177d098e1dc8c6a84b70ee460c423786b6138a0c3c1871521083e218843510a9082e1ed820788b22baa102cb970dca0ac20f6c04d009210520f0c299174d076e65e843e83af00c422b8bab1c820da20e9c1591aa1071622783ff07f225120d8c5b31acd046e25f811a835f1a1453582950be9044e18d8112832f0ee46cd8b8107ea13946e484708243096c2ac822b044a0b4c12541138902194a084c7b3086210ec4394107937e05444f640e7841600bc0358b5d057e077a056c0490159038622d83db1c11035e19a83330121034e2d88c308197163445e40c99192224415b8197110203243b586db01a60afc06b886f01c20b8466688bf01ce232c17c82e90ffa221c0658dbb10ba20fc0e185291ade22ea073c2bf05c2333445f82b70632081c34887fd107e070c1738529128d038606b886f032e220406982bf1192224445c868301c20c6410383170ffa20fc6548ccd0362)) (q (ReplayFast.packedGroup 6 0xf8c26a85a4892312042bd80d113d112061b8857b073a0a3c6c78e0f1ada35244f883711156320a235cdb916a11106388869d0a5d10861c48d5487f701b455d40c98a8601aa036c06d13a20ad44e88a1b17060324087839b1a5e366c5c083d51ada168c7018429157103261cd8d2f198e2a44356817300562e0c2bd8d7d1b362e041ea83f51ada12042d18e030fee150c1aa806b01f2163c14a866b07f62ae406485d301721084340867b11b10fee5598b0b15d229d40a1c02902850f563008d9a86e7363c29b8d4a86a7168c04341438146050c6648c890d9502fe0328d4d017d0bfe1c683891321064655c8389156d05a61e5827f006e0c9c1c88d270bce17e46a683f901ee104c26782ff0ada383426e80350b4a35a45d184870cc219040b48d5f03220d4c307869a81a3352c5ef8c451b22365426d80d11c250d666a583971b120d64697837a868f306c1fd834685ff0f4c22783b680db01b417f8aba866b09fc19380371a4e16c42f742ff93a20ad61e5803708d62e22036c06d157503ee1c480450ee61c3c39c87110eb2141c1e4865d0b0e126a036c06d17062742030c5fb00c103a65c280848143113c1e68b6a80db01b467e89d0813f0a3c1ce8d8f1ada23fa036c06d157502161ce861680db0f5404f839900da27a2030c20109ce0184355853480db27c42bd850701f627ac4b489f31372240447e89bf13de22ac37d804304e6152c33f81010e1e1c4c4f285b7010a1c8c036803d0376197405082ff082e0ad40fe844101d2352401e836f06e61f6a074c7dd103603a444a40fb871a0e244b7409f87aa016c04f86bd0e8a03ec3568173198e15ec147839d1b1e35b423e84811a922adc55c8abf0a0e0e240c988c3115a22cc40b84910ca22b9431b84ca81f727a407d833513e103ee4f8857b1b1e35241478d6d073a141c45588ac814303ec05080e487ab2aec70789d107332dfc55b8abf15822634139823b155d0ade15b8a78872b004c2ef808684130f545e1850b009a0e543b0839900622e046cd81fb0c36081c5c88b7b04111b6e3be8ad283a70fdc0e941ff87ee09c407f81fe87070e6466f42b794fe046c53040ed9532046c57940d1872a00c415b8383152603b414b851101a10e0e1c186db18b51b7e57684e7162510b61eb842d1b510ade6a68cdd056d1b7650a85fb142d0de63bd83788db70a5c2c744358bce2512216cdff085a2dd421a46d781fa2a221d1c15707451aee0dd808b047237046b246a38d46040c0808a728d472a3c07e8ad68b9f08f469f8b77194e173c0df8339069910ce0a3896702862592053c03916ee173c13c80a681770b1c46a40b5814600a413881430d961b4436180bb086602d20dec2070d3e06f2234c28507fe11a2350cc29000514a62278be483b7371420581da8883139429488d507ea1102245c401091506f66608ba3080606f45e4414b82ae052c54846658cca194c0808a668c5708045574587810a161a314c3d319a5188e314862a85eb0bd408186228b7f16fc61a42258382089234fc3fd0ded18ee30e8289171e346a131cdaf0e6232420ffc15103fe098a318c4b5066516ae5cb863b0c6216aa348cd33076a2eba315c62b076d1a26205888281df03bc00d40d1872a01341c180d11889002e1de800a8d0b20dc65986ca8813102437e45df8c6e18e459543ad87ce120a13ec285149a09f415d85af124909d60ad8635176609d435983ad1bb510b61bf8d4d0bbd0b9631e835b08960b94364870b0e4e10b233fc3891c45143e6a4850f0b620dba1d8c3b1194d19e620584968ceb2e046cd887f0bce0a12334c1670025199608186539572268407e8a7a853f0a8414f8059177518fe4c189b101fe265a311c10114e116ee2d685ba8c4332bc3ad461b809a0fac1f382b70035158e2b186d48c2f00c46cd85b10339047e2d98e3a80af31146c88b7f13a6047c0ea80568c1708dc3858c848c072e6c0d188068c0311f45c445f7877214322fac3b90f4505661ee8be48017056400541bd97da06f21f7c04d17220fbc0ec8e12872700dc1c98d611702366c68a84e90bdf045c0fd45ed97e20eda216c4a9085a11c22f4c73108e117961c387728bc7364408f8c4483bb188c3328625076d042608481dc87632ddc164c2c91481058e1d88162888b1314222447f88b211fa1a3c44f068d16de1e088e285e301d417843c78b8216da134c269078d17461da85e289530ee425441fb8bf207ea115c3b504550bfe1c585d083e30bfc0f840db8072036a05ec3b9017916de2db8e50840b0bac10245d18042250a0f2c04b03c9047e1b0811e80ff01c403f42279a5a089a2c8c3b30b210fc614d82a904290f1e31583f10b95032606483c70cf2353a1e3c8b9116e19c445a4277878e1f520eec7b71bd221c20e8c27703a20774621420987aa01342e8802f00d21d840e680f70411178e3158d9c8bbf0fbc00d45278756149c42a45d38cfe19e446f8675113917462fc8da482f731a40bd45cf837608f40f345cd810e2ca42fd8b1a8b4f20cc42b867510b110fe305808c80af0e6402b42bd805a169a0e9c0ff087d015e1ca8c4913a6015c5af415f898a0af209ec15f1aa22dc461c400b84e2074c09e800b0d6117161dd844b0292343a0c3c185030d105e07b84168b530b5c0be45a78152006a2c6ccbb076d15ce1008af68ac7) (q (ReplayFast.packedGroup 6 0x13cc041809501320fec231805b0af62b040108aaf1afa01040ef8398808302645608021155e152c2798083012a0fec02083c90af601c46658081002635f449880351522052c1728ab7047604f424040218a960264495892f09e600dc041809507f613ec2968a67092200841fb8a911ab605761dc801305ee18f40ae82710d4215a2296c54b09e6020c04a809907f601041e4807117122dfc6658079026e08b4548801305ca112c31e8ab70722065a27dc4e509ce09b455f44f3813213b604a89d089970ee4647440f9afa2afa1d8c3cd09950e7e1c8840f073d0d1e0b88346850b2d5c1a441c587220f2c450836719d211d42bf41459afa00f41e583910902349c45081c4827b06ec115813c80ff31f414285eb1a350086080802107ee152c1e480710896051403f439f9746307a19cce3f16150c261e68cd285930d6c0388185130d0ace1e687d70565094e09f81811bde36ba117c50707121fe20fbc63d073e34dc184836883bf35f41298480838f141c3e683e10fc503ee0c28449045d033e0a8854b0c6a14f4397872b0e9e1b0c2b38561038e000a060c0390aa608f469f8b7703760ec419c82c909da13cc27d80fb04c2049c0ef82a705520a5c0fb80c1019e02ac063826907be344227ccb1515060f0c552446b872e01346c48d4b102611ac032445d8aa6334c5b2845c85cb0ee417241d3898a074a17cc15d05f113a617a863e8923016c3324473877e375a104cc2f0411117611e8c22878f170c1e342758b6a09d2133c45d1a49074613381d088e30ffc47240b7877236b203fc0b700fd0f4e64182290a0e38721a7c61d0c9d09d62d685b30b5e100c66041e383c631840f342358776152c11a89c484a735f401e8391064e349c60f840f09fe101209ec69f07a618a46608bf3179102de1dc863d02ba11c4393872b0d921b0c00680b68017094c2cf800b04ea094c4e88abb073604f41e583e30b46135a09ecaaf027a11cc6f28449077608cc6fb80950a9601c44c7897d1c7a00ec3a48c0304d904f66c7828f157a2b041fa813d077601c42a582331bee00d40098931156e299c1a78d7b05e21c9c61c425384ea2744129849088e702544c942538af607d46c78d4904a614b209ec3bb0279094e2bd81f5051e35b41ce825284eb002c23989d10922168c6c7828f190e2abc55d83bb004e0fd401a89311582021c2a582330c6a09d45dc86ed14ce0bc41a7801288e7274400584730921132e59783e288e70a3c6c785e70af62aec1dd85e312622afc01a83cd156e38343eb83b70566111c6828ac088db141c299442b8cba21621d2c5fb010d0dce5de8dd886bf13e42018bb086bb141c1c48c83118210ac3e6432b88420bee205870f0e46354a16dc3c900e20d6c38a8420850f2dc408ec473074a11b203fc54b07720fdc1e486d508961afc36186c700fe04743e9872b06be0d7419585ab08e1002e005846300da2f7c248400b88c601b404a800b131902be057864282630fe45f8400b94ce118c03682fb190e363c2728aaf051e0fe41fa8373074234bc00584f509d2321c0188035156e2b044988abd06b6152c1de8233184a2fa41438a9102d60b6c0988133002a3002005caaf004a004c0058ac085f7118c03682fb092302544c642fb88c601b4296857b1b1e03446a4828f073a00d449883151ada094e55b8e43157906d61fd80a1035203b405a802b07421ab462b8cc71a5e2e0c09b8173045a27240c9825317062bbc53d8b1d15fe2a7c051862704e21b4c3688b630df21b0c59082fb1962021c0da84d5101906a61fd80a1016a06a423440f781ee104a234ce31021e11061cd8d9b006e09b415a8d2f07aa35b429f8428835302d405cc39f1a6e366c72386ad18ae383c1ea81731ada168c29f8345061e02e205acb85016a06a215bc10301fe25da0d4ca3b146a15ec0d48169145625e45198103189906a62bd81a915ea293c35680d117be383c1ce828f02e629242348a0b1ada29641ea8a43097e1a220d4ca350af61ab466380d11c1e04dc5088a33000a28e2076c099134102d601b8b63016a15ec0b480ed028702644d340ed81da050c59089a104e62c320a1cb8301da043c2bd8099044626a44bf899f08d2004c273844081db02644cc40b599fa03b466f822302862c7c7078cc717be06a40098aa3150202d45984143806e03b466f839d1b1e180c6638e0f03262f7c111825302862724586801314f6141c138880e828703b466f828f07ea088c7078bdf198e06a41c4801314f22c4454e80ff028506a61ce83d5198e383c0c98bdf04a6004c15b8271101606a433a40ed98ce337c3568cc702e62bb45778af50712383c57680ed0025110607f82710a0e1eec6a487bc814302844f642298712110421040a187f608a44dc80a1076512061e58391183e00f41938d2709de0f9c2098359854e144446740fb858215145f140a19afa26e44f5802f0af60d6424080a10b4227a44f889ef01f6021a050c0a1090315ec265848113d108a61fd822913720ece04c896885bb0e6c278836680c3008c030422987f626e4248859f09220dcc6c7849109ea240c01a84e917d20a3c1fc8c2519a2363c2488903006a0a3c1fc8c251c6226fc4f583c907660f344f788ab097e125c4e382dd1b1e0e842a18b5d0f9608a430f824a862b0c541474491892227aa265c3cb072e) (ReplayFast.packedGroup 6 0x27b41e780cd0d5a166c017828f073a0214717859d1652081c5878cdb0b9a1ae41c488c7072a05b4122834a819b015c04c89a2810b08241c140578276034c62b822d0d5a04dc262800b1b1e0a3c1ce805709ca02140b683fd019a37cc009806b03da15142148153005e2cfc59a8b170c7a069c39a80da82a70c242698289061e0d141ca88a3111e109c44c408580ae1ab4262800b02a600bc5428085166a2c5c57c83c3167e07fc3348aa6805f0f3c0178e2e82a70a3c6c785e7080a16c408b83f509ca015c1ce8c57045a1ab409b83cd0fae38bc2a484d319b6380c0438153167e2c542cd893f167209142fd8389072a231a0a9c3b90aca050e5de853c81a704ec0698099135101861c7806081a7002c0a880d30b36167403c80871c6e0d141aa83950caa228c2fd814281a7002c0698151813226aa069c02d021e034c2ce8b8916fe091418783450caa0e543e240d38b36034c2ce808702a2267c5898a7901430e3c0504151813225fc4d383890141034e01b827f01a6349a09dc035012e002c4fa83b302a2054c4f7859b13e204ec4f4804d809a0e0a0a9c3cf006a240c6c7828f0bce0ff45f683b7073a081c2ce847f17461fcc0438e370c9e337c4f886a513d105466c7828f0bce002c4fa814b880a0fa4252413b8712057a050c3f702a203fc05041158c6a17ec463861d173d034601d839b04da39141b440a19ae230b429e40698c7a18d419c40639b120e7c66f404d851e0ff41ce8d8f00620f3c6c4804d114206f45a78b9503b201a2022c3e3005f167426b402d81fe12444bf402186ea1c3c3918442801700bc0508083005a0fec03a800b0042312c4c6402f804202840178083005a0fec03a898d051e363c2728abb07f215ec0058d7d01a213bc27f803512622b0455f8ab70b960ef402282c9061500be050802d004226345ef8aba805b00bc031802b16c600b2042cbd501d100b6050802d005e018c015846314ce2b0469c83f70a962e1455780851b1e0e7427d815d0a86054a031c0a100422632017c0830af60084050802d001604ec5bb811516ee06ec11e85531c0a098414b82a9034a322c4c6802f00c504f61dc830a8277028401680830016118c010857b131a299c4e8815b027605dc6c7839d03be35f46a4840f045e2ada09dc0a11582274401680830016299c01284630af6077c2078ab70dda06442668e22817f1ab40198e4707960e5c02680be81830e7c193402d814200844c6802d0182090405080c1004226343568161152205b40098137079201c42a5839d00ae37cc55b803f05c9030605089d10776020c0058021131a15ec0608ac102762a4422580a1010615ec0608ac10a9600844c68931006a363c1478d7d09de2afc5e482db0612120455b413b83760eec0548691057a1d5c271803f156e363c6be84e506162afa093c13b029a2982062ce4708d5028606280a1024e319c05080371aee00840418169014200dc6bb84c508c6043c0508037004215ec0418035134e25fc0a580ff133e143c1c481c6824f03140508083024e04f405a80e8827b049c14783f51b1e13940508c57045a1ab46be80b9027a068c5788b2b0b46021c69c814f0025068e09380a10d5a315c116828f07ea02e409e80ff022e363c6be84e5176a13140d181a915ee074c59983cd0b4638bc0438cdb061e34e468b8b0718fa0e54138887c83a713e406d81670e6a2c1c36082f8835302840938c57045a131401b81f70fe9068e1e48b1515da152c1dc815d04a6059c54e413d814200dc1e48a8314fa152c26283b903ee094c009816714c1049e01a80a100420f242bd8083135223c447a897f0a9604f44d3814b133e0e2421085070cfe1c2c388870f049e094439487590e4605a40af858103a61114262815107ee049a0b4c0b51345052e0b48334827b03fc2a5803700420f246be839b04da11a44cc8d9b09ca268c1fa84c5077205741298d5b1309049e20685fb0bfa047414883788143025c09380a1079a00844b4839d03ae2daa050c127004215ec2cf8097027a020c05089e9137e27c44f780ff07120caa09ec1f512d103460688cde824f00842bd8083006a049c04b80a112d227cc4f884631b1e0a3c018839d0bc6152c1dc85b1022e143c27289e9027a08a40fd83890bf60f4c269808681a303440ef4127810635f404b87ef014226fc4f983f701fe0ee4067c0cf06a504566f68261054a0a5408840fb807635da06dc1851b7902ae01d86910472049c68c82d90a420b8c1f884ef174604545e480ab01b50316062855b01f5031607d80c50042052c4d18d8f051e0e7402b83fd0e8e37cc587806b03da068c2a2835d0a862ca20a5c075010606a2062c0fb0af6020c5c48b7f199601e40a58d8f051e0e742f38747018a01ac0f281d50b1208442808295148216fa0fbc54b077207da0c0cc571b1e0a3c1ce81d50e8e01aa0a5c4c500420f244d4854b0772332c4c2813f03021f4c39384a908a103ee0418399029600d4010857b012e240c4b485e1007635dc2f189ef13e203ec4f440c18aa608f406081bb19160f346a2845c886b0f345b2414b8106052c1ccc09701410b2616c84e2829700d401083c9098a025c4f9890312d2152c1dc8d8f051e04f41fa83fd079a094c4e3845b086904f60108969079215ec4f781f5059227a2020c38b071e2b3a010c4f319fa))))) (q (q (q (ReplayFast.packedGroup 6 0x22c41c48a3b115e301c5d58d3b019103c60058cc71372115451c865d0cde15ec5e98a0301e204fc3358c5d054a0a5409a8111187904fe0058a391466102c50d835501fe0d143e381cb113503c60058bd314061154519840b0cba19bc2bd816b14be196419e80f10ffe053450d413b808e0f445c98be11a5e341c0bf824d09aa021c71382ab070a25244a9894d087e126c60e873b0a9209ea08ac00b134628dc4a88e2681f31cd43aa849b19d6077a076c40b1bf62b22062c3e11161025e1b8848d097e102c6578c708107145c6ca880680570e840188d8f0a86019a005c0c503c600ac04b808300162e140da40c5805604ea05fc0b507f502de1b9853c8133152c2db407198ce34e4583402b8056002e0058115164500ae0af81e3001603b40b7815f001615ec0f180ed013202fc586835b00f22bfc015813f08960f2403883b90a9618f407c83ae8133002c0af81e301da1ab4015811908c634e40bc402b82be078c005802b18ce03b2015c00b04222c840cc800b15de078c005802b15fe061c0c2402b80560f342a5815f03c6061411883b9073a18c4717402b8a9615ec0af81e3001601c458e8d5b01322bfc4d080b700560314586421180162a7a104c5c108b207fc16884ac83ff116472441f7970a2bba068c45f01a107961dc844b196e096a0f1c00b012e27aa0efc54b0751064e5f882250b9505b61c8803b03262d2208ac00b022a05b20ecc1770a3d074e2d783c6838f05b459141bd87222c320dbc20115dd06b6283865d097223720d5c44b02b60eec35f86c50d862d64359872b0eee0bb45d941a9804e08cc273828500ed069e080838b05f637120d2c54b0086068e03982e4814f317c27e803d048e08f40dd81e30072029c02785ce822b025c08a41a195de26841008b1e8337157c5a28e25169504560c28199022a16b42dc893f1b1d045608a81990abe002c2ac8cf907b200d4252839d13d611fc0eb859d157234e471786ad0c7625841ca83550942068208ac0b90229066604b800b170a27aa0c9c3fd06d106461d5886d10ae20ec33d8834830f059c3564185801603b455c416f98ce2c820b6c599164105a63ef88d082bf002c55c413b80162c6a08ac00b13d5025e00580971571037e1de80de805f18d4017411387ee17a436a40958202018202cc8df10020bcc43a402f82b60fdc1438bb2805b30ac0d585ca801700b4005802f158501365e48e32805f16640af802d158200b404a802f022a01340898083094a146402c8abb04262abc1008aaf09ce14641e78b890446004c31d863d10be16740438b730bf621a202cc559006e08ec3dc81bb181e2f9c12b81250ba20c0c5ec81e705c60fc427784ff00b209a400d4115822600b42764113805a00bc4c6404d805a04ec1c883cf012a1294089836b001e01341bf41138226129428c8391079e02141f1849d06fe0df400784db1862349a089c391079e228401e8c1f09de349c27f8085006a0cda026cd21010900be2cc8095051e363c2f384a507d210141ce83cf005a01340b4802f0b361ab462b8d390612167408986b9022a2b6c56e8acd158e2b841c48c130b2905a6016813b010600b404a8d8f051e179c25283e9080a01340b48519073a0f3c2ce8115957e06447018ac1022a021a09dc59b157d0206040813a82d317fc4ec4095801600b4561809d012905862ce858b00ae12b40d883e718c5025604a8b8302c2016c04a810f088200b40b0805b021e025465a816900822af40168a91012a2e240168137156e1a140518a6682d30f3c1c888a1006a05b20b0c0951706025401b802d02c20f3c05c839b04da23b447784931b35058604a802d02c202e447688ef1326043c4be8cb51522028c0b6898f05fe05a20b6c3cf006e0e4413f8d270b3a2dcc1fc8471058e10a426f80f682d330ec3424161817226520afc59b005a2afa04ac00b005a2b0c0af8161012a00b44c64161805a27420afc59b02be05841e785290b32020c0c9839d0b3a0a3c6c08bdf079e00b40b48d6d156e05b45718a6d127624e45748389028217ec19f87fa82db00b454881870816207440a8437071209dc537416997be0a3c6c7838307de36220b0c02d08aa0f3c1478161099e2f2c01a8bfe82c330742aa808302c224c4238415f805a23ec47c89dd079e363c14785e70b3a0fe46c089e317da17ec60e8cf9005a0f3c47c88fb0106064c4ed8187097a0b1c40f415d8f061e3c213878681b7066c3bf80db0fd105466c4837b1a9500b60ae802d00160542016c02d18ce057a0b0c2a1053a06646fc415f82ba002c04b89f482bb166401640f987ea0a3a06dc0f9036e036a0a9c4c9098a26ca026cdf5009904ee11d81bb17ce2f940b0822a808b0f3c02240dd8e5218f406e81a6815713dc05540db8f2e20440d687ea81730f3c435802e810b0f3c1c8804480af133c2278bf71abd00b60058057027600b40a8800b0d5a331c09b816f154e2ed458b80b91c1e2cec0028b34805b036c02b813b170604ec0a98057010a227c0418193021e00b40af818502ba13541a283550f29057e04c89a482bb12fc0c2879682a7015c09d83cf10d504ee04b83b300ae025c00589f5079e240c01a828f073a0b1c1f14021881617ec0104085810a015a06dc09d00ad034e2058020819b243426485fb0fc902161e782e880af025c0058057165a) (ReplayFast.packedGroup 6 0x154c1db803511ee01ec4b48d1f047210d422b89a3130a0eec4d084c5014e0acc4cc8027005225fc1af80fb02da2ec42e583f5038232342e2822d037e305428a4093806a23dc244809308021d8c26a8134812715c45db89a1070e024a03dc07b19fa26a203dc98d048626941a089ab0a960ad408a8b7f045a00dc03d8119130a059c137801282330ad41a081150486269425d89ab078a152c1dc803700f604dc08c81830fa61c9c0f48c5500260fd403c8d2702362682121c34113560ad408a83b9060609ac4c2807308960cd43938e3d133e090c1c981f8866b263415a811506062684262826b130a0ee42548daf00260fdc03c897e856b0c0c4c6833507360e1c5c1810f006e01ec0b98cc5056a0f444d0899f12fe269c04980ff089e133c0c680cd0b3a23cc4d585070fc606e43e1868d0d2a12b45d08c62868304ac181433587aa341a095c25d17ba15640958cd48623080457642a385160c0c2f18230851701f412d82838136098a0f9c09b045d044e225811283e3113c1e68bcb18360f9c24341b183620eb20d1cb39163e2cec5948b131546004c2a583c1034506be0d783e10f5106be0d782830f5d06be0d781f10f5a151c3d586830f42166c14541f18cfa151c3d541af8cde06bc3d6867d0d021eac30887a0835f19bc2ec81af0f561a0c34385990f42162c0f9845b089e07c41888d82835f06bc14587ab0d061e82141c6730cee19ec3d687ab0c1a1e82124c4e51a69090e01d81f90b9214dc1364187830e319c0e541ff8bce2e2401b85a31afa00d426b81ff076a088c1d4817883ff0edc3eb8459184907161e883b50b2207fc259414786b60efc677411b934a09244c2899f0cf225fa06dc9a1012726944c2899f0236004a026c32707a2263467e80530722172438e83851a2a013471a80350b420a8c0e28d3507fe0fe467482431722104c60e828d08f211dc14c81e101260a0c06d831f0866051c4b542a38ada0a8a026c39107a20c9c1c28d1506820edc2a78551072200d42cf856d009a34d41f3833486830c9c1c88d150b920f441da83ed054634d41b5803b0b3e0cd620985b106b10a8e1c284eb09e22dd41ac85110b7a1d7c151858d03290b7616e80fb0667045c5f5432793960bde1e8818e856f0ffc1fc82b7191a31da135c3d10312302421a82210121063e12e8bdd0122005c02784391a16065207ec667031e03f212bc39100a600f42168c1e819b03340434249877e0f1458b424387ae0e1470b424194ce2b0c55f898d155e2adc62681010ca503b61df80ec84730f6c232414f99e219b407ec341012103de293826b0b4d01f62cc824f00fa092413b407d8af6098c17d8035048638e401b829700fa08c41e58d73072209fc1938d2707d2333c6a680f680fb315c1818c4d01fa01f401982da819f001416440bf817e02d423181870af60c0c01a814f0166033c14b8273066a08c2067c1870606098c0a780fd016a02fc1dc839b1b360fd4067414f830e0c0c05f8263016a0ee42a582ff098a053c00982f706660e6c1c8829704e608c20a7c07905b500260f487270e5600243618cb0817f2e1413b40b580ea0fec19580b5017e35f413b40bf80ea02fc28c83fb016a0caa05fc07507f602fc195803704da1394718889f05b6004c0a78352830f2e1403a818707f6061c69c839d170213946cd83f50d5a04dc62b822d00ea0ee4265874d0e5a08e4120418780b60e74036854b07720e7462b822d05fe09dc26283330026061c03c82c900520b6a11cc3fb04c218f408e8c39096a344c11c40bf84b602fc12b43c987c20da21e3c3cf07c50f0e1a783b391be0f8446343af877e034a189cd810bb2318a006c4850626120a004c3b9001a002465543ab84c6315411d43a9876e2fcc2ae8e0d0a8212aa0a1c1430acd0e86238855518390ade2f386088017002c15b439f80161b721ccc00b0dc10e5e0058de6872b002c48f437b801624721bcc00b12410dce00589188687002c5254339801628f219bc00b144d0cae0058a368607002c4bc42ff801628d217dc00b121d0be60058a0e85e7002c50642ed80162822174c00b13fd0b960058a0085b7002c50142d180162412164c00b14210af60058a12853b002c4834297801628ea148c00b14090a1e0058910850b002c522427b8016244a13bc00b145509a60058a2884c7002c50d42618016288212dc00b1371095e0058a5684a7002c50542518016281a127c00b147d091e0058a528483002c50e423d8016291a11dc00b147108e60058a228463002c519422f8016287a115c00b149d08a60058a24844b002c5174211801628620f1c00b1459077e0058a508397002c52e41b58016296a0ccc00b14a90616005891a82df002c48b416b8016242a0afc00b124504fe00589088277002c48a41358c8a34c2078c6471b1a13440ca4029898a03fc01483f704c5032632e83c50982126204fc25d0ab20efc20584b707ba1124384871908e612540bf865b0126165c01f8b6680db045409d8d2f001601b4043809f0b4628ea04fc57b03ea002c28c8a35147215ec519840b0712141c04f406d801628d42bd81f5001628e425e865d078a28cc20580c901e22844039844d092a1cd439b870d190a28ec09a806d0b3e28f41de8236826b002c51c840b092e301c50140c9801628e4519840b0cba19bc2bd8343195e)) (q (ReplayFast.packedGroup 6 0x8bc1d086cd057902ae042810f05da0a4412882e5081612fc00587d8813f015c02a809f09aa02ac1478001015a015401b803d04b60bbc0f9804301360256172821104d2025419b40ad80aa027c1e480ab80da021405583cf07f20ffc6b6836108ea02a41db85570aaa0e5c1c48035058e0614168816b081603fc3e440ab879e043c1478de1058e0a84149811081530f3c09d816f058d027e03683cf07c60e74087806d079e0f8c1b080850b3a380c02a82ff0c0a10445f240578b3201b201fc39d007d0156036859900aa0e4460f84ef007a349c03683cf114200d423840558722021403683cf00aa366c02b4055813e003c02a836b18b230c4285837c813f22841bf838118de142c238405780da0e0c02b406d80da093c02b8463013d01b61ce806c81470e2c1c6822a813f01f404f406d88c601b204fc0b5067101b602d806d049d021604f8d2f073a000404d83cd04b602144358028810b113c1e683b70aaa133c12d807d179600d470384710722021460d409f813a04fc1e684cf089e2f2c18a8028810b05cc267844f079a058203dc231019e08ea014c02900af096c1418000809b167c19c403f85160002017c623182100a612780bf00fa0ce2012cb8304b5007604d800180020c0a006c39b00760da2000c00d02320074014803f049a0ef44d58025134e00044cc80570351000600089a5005e00f469389a10ed2267a012c001134a04540178ced073626641b48233007600944bf403f805e00fc1cd8e2b06d100fe00e8029022a04641de806f005e07e45aa800f007e0da41c38001134a26ac4d38319133d00a61e880aa804b37dc4d0401d804a00bc014801d1c662edc1c3898d0002036a00ec01d12fd00a600e897f005e00045db83e102e238c41e8848b090a063c3264025803a0f4422a8bf307a21154017800111ee00d44bf8bb11c6602a45e98165009a32bc1f9401d87a200a4012801d08aa2fcc4d4802f006a003427188f701090076012807b023225a401a800100de0ef400e8233134a26ac4c28999089a35f40a289a71342182c4cf4025805200944d440859b1a02bc30f402587a200bc04f8c1d131a15240428025029a2ee43a1862d09ca1fb41f08366810b027c01780851a6a172429b81f8810b02cc087807b12de00044b888e911d60f4460e855d08aa2fcc4c6802f005225b43108267005a02145f8824b0c96363204fc3d1013e028c055cbe500020bda051c07b12ce00044b8802f005225cc2a583c501461b4c367874f0eb21cd40558d351a4e0e442e484e5007a34542818539074e101c4c685830b0218b46ea80c9049a196c25a89750ebe1a6c07a873e815701ec000897112da2634158896e814701ec4b3800112e2189c4c6409f80de0ef40a080df0d6a1abc3a78b59013e02ac05680a3005e262c71e8c8f04922622056c44d130902ae1de802f000226dc64784e511aa0d9c4cd839b035226d2051c0a316b20ef403780ab19322632055c02f000226dc71e8c8f049226ba04fc14107a22f9422389850eea02b461f4085881603fc3da4059818a235a02bc085022900be01783f5000200a44d289a91356152c1e28057022a01ec4b48059010b05544c6405980022694224807b12d200a44d483bd00de0c0c4d084b71872051c393899f0e320e446ac4057931a10044bf89a106060f4401789ab00f625a400089a501fe0534087805709aa11f40ee8cbf010d015e200810f00f625a44bf814d134203fc00089a5097e0fe41ff830307a200d447b878908f217b2017c3f5000200344c683cf0606269447b8035134212fc017840107420cfc163810f024e25fc07f8788805f268400089a5131a268c6d180850e4e027c4cf401d805226a4116823306062f5c4cc400d80f625a2000c07b12d20464000801d12fe26344d080ff021e05341818233133208b45eb89ab09c60b6401a88f700f635f4060803d042e269c4cf83890a0e1f343c683e10fc606341bb81b90d7605dc3e18361089e003200ec119000208cc4cc803509c601ec1a380aa800300741cd8000803b00042d18001131a166c08c80871356152c697811502aa18d40a18bb907ea00741b4400180ae01ec3f8898d02aa26841818057000216744d381f902a604641e68029133e021c1c48635005e17ec4bf8e3700b200ec1f083c308060da202bc30300020d44065800106a215544d0859d0626113c26783cd005200d42c5811b095a015c0f88ba1036205c408784cf18c60c6c0844001934204644d5854b0606269c1de898d000225fc012814d100a378c07f874313321abc35884e504ae1c243618c1f11aa267c1c383f519421dca000c9a7135604642a58303077a263409a8bcd0ec6100471a82b909ca318c4cf862d061600045dc4135934e26ac08c83030052045409a8013046a1bb43a4800103f20ec438485e5133d04d64d58119077a269c4c6811502aa06a44cc807b0155046e14c82a5054e175c1824119805226a207dc3911b4d01ce03981e48127119c13e404d8c3a2db2014c98d13420c0c0148327009a26942a983d1097e03ec4d18c1d0126046a07dc07b12d223dc01a830300520c9c4d5804d133e26942a983d10776055407d858d023232042cf89a682330fd41fb8bb112fd03ee03d896902aa118c0148303009a267c4d283d10aa60edc4c282dd000a269a014c30307a2) (q (ReplayFast.packedGroup 6 0x860108176804f00fc0138cfd00970004024cab9013627aa022c03f1572000c0138001007e026c4f5826b007300e45c4403f804a2e2401280290073088c0bc403388321e9a012c00300520f6c09c8177007200cc01283f5051e043c01f84a30f0e106c022403f80060fd4046800f0791009600180330072134c0c6802902ee04e401283db004e03ec08787850b622e8401f8525011a024400781c50fae127c2028d230f26179c2ee87910f1609b43c786710a2627f428d878c807f00a4013802502fe00fa022c3e10f0500fe00087f1138e158c4df4033804a00ca01cc025008a00fc019c03900650116013810e807f000c0c6802902ee04e401283db0f1203ec683839b007e1e145d0878708461e3c2ee8d81080a1a2c6b1403f885e1e3c34c87810372274201cc103020226f2014c26b0005009601280290067009c000402980b601d43f88029152201d40bb865f00060eec00f83db14ce24c41fb85630daa044c0bf86bf0d8a06ac3168b590d66004c3bb8077059e08b4190818d0a4a0c8c06b8dcc80530074013c39d000600c469e402580ea0082011c00308b61aa40c483db095e12cc0e284d3067a25ea010c003181216a4383400b831a1052003c43d02d1000e003859f052e001c01f8003000e168471b803b0b32002c1b8836b1a920bfc0038599049e002c1c480070b42141c1d288c08017001c2cc82a3000f098c003800300460082003c00700160caa011cbdf003900861958007804a146417f80030042096c0198339000e34e43568c5703020e741478df3033a332c09b822d12c230f41fe81ed00d60db40718429052a16fc52083cf01722f94246844700d2065a003c2630006008412d807900020bfc08184c5005200941c783390042096c0098157079e000c5bf8ccb045a0b2406e84a90d4e1cbc04086d904ee139c0118201000e0722012c3390042096c05f82970b36093a010c26305fe13140aa83bb00ea000c01082830fde000401a833905f6009c119828f00ee0fd41fe84030d6617145f8872d059210d41d540218376000c01c8155077601bc231828300020e741478d8f1afa09d401a829705f60fd41fe84ef17460c240a8823b082e011403d8d490462093c634805680170094001c06d05b6098c00180290b321674000804d06720a5c04380a105fd000e01a80030042363c2b682fb0565000e001802109a60f347174003806a0134010800b073a0a3c6c7800300920b4412982f90c6a094408b8d810bf6018c5cf88c707120a42024c00300aa01246c784e5051e0fd41ce802103ae066413080b7094a091a024c021009a0e74001828f1b02002c2dd8035022e018c6c78b9f00e20d2c025804880e308a4134822f0c6a1a92025c1cd16b9012607f839d0042075c1e6828f006201540268d81006a002c2d88d8f022e07ec1db85490bce10141f5834b0b76000c272801b0092012c038807d01d2096a03ec03500ea1d0c0be8177045a35ac156818b05a901c6356825b0e8608b4073858f02b9000e1478d8f0bce13941fa8031073a00d40268021079a002c17981b5066e0de41bd839503960154263811703be0d2c6c0840500c603fc2fd81c307ca0d0c1c484450786180c38f87250c5e18cc31c88c10d821a742828003055e14d2026c04d05b601c402a82630b460a3c6c783f509ca166c04380b7049d01c62cd802880db002c195402180160cac01082db00161294038825b006e01b413f8d270bce171a036c2ff00da000411d81a7046101c617f806d000208ec1fb83bb02b630e439587210b3604041fb82970b3a0e3c6b8808680db002c1478d8f0bce052a010c23b005207d417f828f1ada00c41ce800b0042093c036829105e6102c643850f1906094a036c24f00420bfc014828f0016363c2f3840507d60fa40fa85b1006201b412d819f00fa0d0c205807d005207d41a182ff051e35b41ce8c83036a35f4112800b1b1e179c08b8071044609c403f8657110a18e42d1818680db00a402a8d8f03ea0a3c6b683f500620e7403783bb010608c402bcc390e4e1c641e284b70892102c0a384950a9215f41ef88d2804300841274055826e056c356825a80430ee417f84b7089200a4147800b1b1e179c20283eb07d207d405f825b00de008409b815b02920a441748237025e1cd40bf8472804302fc12d806f0a960ee4014828f05fe0fd40fa81470461002e036859b00aa01b41e78297013e363c00080ab001609ec14380af045d002e0558297013e363c000805700da028c00580a905de02b2005cd8f0002010c26a84b500da0f3c042800b004205ac09f80bb012900866c7800109aa12d41e7802106e60614057c2c7013602b668d825a8043363c000810100860f3c1df840b0136125c069825b0bf60e7c01a8d1b02be0e82005c00100860bb417282f9077e002c01040ab852e027c6c7800100aa02ac12d82e700da0a5c04f8d8f00aa015c0008085021e02bc11e8287050a0d0c11780ad020212fc46a87e109ce078a057c06d052e027c6c7805500ae000405583c704b60214087804305de02bc46a809b0b3a0252057c00106c60a7c6b683cf0b3a24341778101015e0cfc1d081410f1e1e242118786815f026c0b540ab9b1e0004042806d079e00dc68d829f1ada02ac0568b89198a04dc19f829d02de05ac0028184815b0fd41e7827b047a) (ReplayFast.packedGroup 6 0x348a003c0031a0e0e6c00c839111e6363c00a8213000e01ac0168b7f00fe00cc0178b21162a2ce459f8b330816141c425402f800600cc6c78d0707360e4400a800700d600b45bf807f042600bc58f8af5162627c4598840b04662082017c00307a2363c00c8d0707360e4401a88f3002a001c035802d16fe01fc6468213000200bc3548447007e139c4248823046622aa01fc9e515da2be4037806c805f000c2ae80711792053c017803f0dbe139c4f28af915e20ef40378324807f2124430848f10a100be4f78a7f164e2cd470d8af2805b000c00383f51a0e0e6c00c83d1072223cc6468015006a363c000802f04962e2409b8075005a004c02d863b007e01f62b98b3880b7000c03884790d5100fe00081a10602258c04283b90c7a236c28686de805b000c683839107a200d41cd801911e63234003802f002a092c5c48075026e01ac1fa8d8f04261694337800100b616bc311861d0aba1aa401684530c4a02cc3a380d5007e01f40478b2102062b9429d8adc811f2b440818b4680fb01f455b8103161901f60478103012601f455f409395ce17dc56f408f963e2c8c03ec54b00b2141c04c832f105e20a4102886480b7000c683839107a200d41cd801911e63234003802f002a092c5c4807500d6363c10985a50cde00045e4814f0512043c0498ce702f2023c3548123024a024401f824d05ea1a8c02d854b163e016403e408f821e084c000821f092200fe01f87ad0f3e0bac3ce407580060f44104812100522f240bc402f8006341c1c8800700d60e6c047802e80d7000c5d0818d1ad900be001823f05c2001c683839b00320f441c888f3191a363c00a82130b4a19bc01a802f006601ac309861d0aba1aa43128075007e2df407582c50d3501d600182e11a0e0e6c6c7821300321694337839111e6000403a882d10ae214c42c884710a2099419685d50be2136402486f50206102455b40758006341c6c780010096040c08284250876213c415884d057e1a64418404b9b1e012a035c00300022f240a78491021e00fe3d787a90f4e1e7c24786db065900ce00180071a0e0e6c00c83d1072223cc6468035041204845e48044805f000c11f8d07000e0d8c1cd801907a20e444798c8d006a363c16b862305a60864183821d179202446208195013e012a003c0031a0e0e6c6c7801507a2346c5d8836f001e02345aa80070496086c354828d011e084c0008491021e012c00dc0330f51001e00183d106de003c04686191762346c683839b1b1e005410980190b4a0e444798001005e01ac0c6810f0092006c01f80f1000d01ae001802f07a22ec468d8d070722363c00086210092043c302402f80060dbc0078b5504aa0f4404686191762346c683839b00320e444798c8d1b1e00542d2803505821a64347806b005e001c18f831d044201d42c286a90c0e2fa40bb408988621094420408580020c044b184b7034101d600182130002350c6528491009601d403f87a880eb01d4019c0330f4901d602684bf060101ae166820c805f000c683869904260004248879b0f6e1ec40dc804c8037042458f81b710ee209c28d8824802b00f400a8bc10006005446a803d0032341c1cd83d10b4a0e4447980351b1e00045c28bf50376323416085eb003609e415d802d076e157403886570d36053c01f8048805b0fa45f484048037000c2f58281018e00bc00d804f04b100863d587a908461e9a00ac00307a200540488095002e363c00c8d0707360e4401e88d5010a08546e082c305c62e845c588630b4a23cc01a8001170a323401780210092027c03581d3005a19b45bc869a8043000c1e8803511aa025400b80151a0e0e6c00c839111e6323401780911b1e00f404282151b820b0c5c588630b4a01d45e3855d00e20a24010892480eb188c16f402f87fa100c0178bc8802b000c6c78d0707360b8c4318085069a0254284801500320e4401e88d5042a370447980350112086410d8b85191a1aa403a817508f2100c0bd407580060fa46c78d070736021400c83d1072223cc646886305c600d40008075025a012404f833307fe238204fc317004902560018d8f1a0e0e6c04282e310c60d3446a803d00320f441c888f3006a02345aa81bb191a079c00d821b07d61aa4094843f016208245e44085800601440f78b54810727d44f489f3013227c2040c9ed0026055c4e8407f800214ac04d804c80fb1b5c56540198ab2000c35483d10032063a03ac213170e0d344664019803201d401d892680f7026c4f84075899e011200cc0191762027402240198b3a006401a846e8033000c6c7807503c20b141aa807b06c6011403e830f05fa0c3406c801918e501f60018045080601d41fe820b00060f4401a80d706ae0a6c12e819280eb000c2cd8045080636041e88599069e021c03a858b0b26198c0b1809080f7166c61b8d8f1702307c1b583670b3a084c01d8d81006a11bc0128b1f021a076203ac5d300ea19f433b8683114d01d603a867b0d02239a03ac8a30ce62292032c0031b6200c402380f31b1e0a3c14d82a900ca2d840e680c30b1d01c61ff813080db0ef4679406b8532326a034c3b9023a2ef42b04063906a017c447405b8002040c08086a309d229b4534876914dd01661c6877080af19741c5840b00b1015602183ae809b18ac55f402180060084135824502f1)))) (q (q (ReplayFast.packedGroup 6 0x153400689f10016005400089eb020600fc1b2859d0082133c2b8810f01990106003801d0016005400089eb020627cc00689f1000627a4021808700c2279427f84c90bf62dcc1c6801b13da1fcc1e1403f80160054000801d13d6040c0038035120615344f9800313d2010c00689f1071a081c2ce808716e617ec03087cf13ca043c01e8c94800700340014025806e0034012836880770ee43bc401d8016005400e400383f2000a01cc351000500ce3108002806304ac001402f81c2000a016c18d0005008e048800280370f44001400d8006006c00384f10736002c00a800109ca026c2cd8d0713e627d42d184b50a96021c01187f10fe60ee46ec874d005a01a439683f51b0e003402289ee805b000c00580150002026c00d859b13ea0e6c00385371bfe27a41e0835b09e227cc2a585a3010e008c3f88073138e240c01a810701a20202011c00300160054000809b00360e6c00383d10a6e37fc4f485a3010e166c4fa8d071a5e0124310861500ae27ba00dc00300162dfc5c4839b0b460c3c003854307a2341c27a84f11b36008c23e80150002135c11f8029068a00e44b0802d0206006c031402d8f42017c3df402b96562ccc58a81a71505007e00384e5003e008658680111645007e10081f68037066c5a28b4c802f27c44f785fb097a0152008ccf50df5002e001800b0736341c25a83d10b46001c2788d7d09ca007c5bf8d9b07aa135c014823f152207fc49e8929126e02f4499400b802a000400889d1170a000c00b800706c20054000804d04260f441c8802119fa047c005801b004f0f84007401b8006008467e8017072200540008b1f15962b54558827302562b5a007c41d0bb6138400d8089001e210a005c00300161882010c015042600040268007002e0d841c88011139e27744eb89d500420f842d0859913c6380c4f085fb108a083c6264021802e0054000801113ba273c109804d13be005400080110722275413989e10086275c003836107c216744f18e030bf601841078844802f00540008011002e00dc4e84017800600540008011000e0da4010801700a601440278b9b1742009c40481d5170e0b2c5bf89d5182a27744f0835d13ad009e0138b85003d009e001802100a6001c0288b9b06d2179c68383d1002a0004008804d1c1a1aa423a802513aa27744ec838d1072141c4f085990b3a008c4ef89e30c6a20f2012c0031a0e001c2f383d11c1a1aa423a83e919fa2e246188799004a0244013846104ba0ec2013c003000e179c70686a907d2332c20240258942009a010c003000e0da42f38d0707a22d540468d2902fe008470686a9088e128423a802519fa2e246188027824606ca012c003002a00046ff8d07096a00444ea89db0e7a275a010c00307a20da4003808d0042007a011c69308f60d3a010cb7f1712073c077401f802a000400889d0802b000c023839d0062019c01580648023005400885991581004600180150b3607e455b8ab900822afc003825f17360f442ce8087003e2af425e8010803f000c55c85fb0b36001c2ce8b7303f20104105809d1576130c55d8b9f0c6a0eca008c003008600442238158802303b432d8010802b000c55c800709ca0f44561801503f22afc0208ab70a0e1bec388869d0a62000c55f86fb0e221d64385874b126213940fe804d007a13fc27e8ac10692388411684e3049a089c5f1808b01220cec0e840198bf614ba00ac0031586007c00384e507a20e6c6be84f1155e2b0429b85a304660ef42a58dff010e159455b87490ea21d2c1c5804307821c2435b80f906ea01dc55e84071a5e008c17840119b7e000a007c41f108d001e00a839b04da00ec0038d2f0089001e00183d1000e00541cd83670b4609b40078b55006a004426b847d08ea0edc0388221055604cc21f4015800e00541f08c1e802b000c01a8d8f042600640fc8015000e00041e883e117020dac1b3800f007602343778021010e16946c084a70a3a2cec58f8b1312ae015c15b8025166100861f08213002a000434b82410a3a01ea00ac8f30005001e00180191b1e0004683839b0722001c01080151292255c4af894104e6256a00ac0030042341c1cd8d8f000e0fc400c839111e60e1c0008cfd1292255c4af89030ad6026c00a40218006341c1cd8d8f000e0fc400c803d004219bc65385a48043000c46a8d070736363c00383f10be60aac2fc8019072223cc1c38001010e25244ab894d12be1684283895b0a9601641268b5519263504010805d0fba1f8c21187e6804317cc2fc80150206008200ac5f9004e141c429884b084624d2003c0031a0e001c67e839b1b1e00b400a89f106520002016c003000e00d4053401580060f4400385a1010e33f46838391073600646c7821300fe00542bb856f005a082407e8351005e17ec0128bb1080638dc0c8833101ed00be67e804a805b000c6c7801907a2341c1cd839119fa168403f8213010e157c479838700020774310802d038e06f458e85070cba219a016c02d162e2c4425e842a805b17ec0138b35097a148a013c46d0df500560018d070736363c10980070b42021c1c88001002a01ac5d88491021e06ba00ac0031a0e0e6c6c7821307a2001c2d080870abe00641c888f3006a154c5b58c8d0af218742ec8649002a2ec420e8027038e2c6c58e81bd03ba06b200ac3e91792) (ReplayFast.packedGroup 4 0x43c2488013001200ac00c801716522cc42fa8a8080332c3c5888b170976112431e854b007500260088b8902ce004c00580150002332c2488037198a33f40078b8516422c6c58e8b2314f600245774017802a00040218007000600445bf822d19fa003c00584e50056006425f840b002e1f2200ccb27027a2cd200bc40b07c21f62008c00f00060074006800b002a0004003801b13e227a44f7838d13d6040c25f81db07ea00446a489f50a0e31344f2803d09fa0da44f9854b00b2025c1268022802300744f5800f000627a40058015000200344f8838d0206005c085400f802a000400e8003001e27a400689f1007e27d437d87110d3a1c4c1c680431202240c47e80350016001c272801b13d6040c00c8c4d010e279426984fd041227cc0418ba30a96016432d832f08ae00440f584b1005e12b4101817f138e101c1cc80a501c9003e0148039008a01e40098041000e003401f8cfd07620d841c3802d00062e1408f841507c22e2409b8007002a00345bf8c21045a33f4001800b000213940238021001e1314100807d06220e8c57c81a5153100860db8020808f258c0078b1a8073001c006803f19fa0ec41b0803918c613745c28cac808300540008003001a2c4c0218b89026e00a467e803f008a01e40d1403f8062001c01a801d1206)) (q (ReplayFast.packedGroup 2 0x24009801f0021001600a80010022003c0058103000a2cd46268b8515e5001600580150002040c0068007000635240088b89026e12fc20581db000a0fd45538d9b0a0e31c2009cb1f16262a8c2ba8b308013003c0088003003600cc5c4813716fe08b401b8cfd001a002c00a8001000e13946628ccb02ce) (q (ReplayFast.packedGroup 1 0x2e14012400180222e1400a800100160034001800f0012004c008801b0066005c002800716fe3084012831106c2009a00bc0150002002c0068003001e) (ReplayFast.packedGroup 0 0x8800300620002001c011070e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19409 : (runProg 6 (evenMask 217) (s19409,get4 s19409 0) p19409).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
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
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 50] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [58] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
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
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  intro h8 h24 h80 h85 h88 h98 h102 h104 h108 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s19409 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5175,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1005,(R Z7038 u80 80),Z1005,Z1005⟩,(R u98 Z2161 98),Z3074⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z5616,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨Z1356,(R (R Z7234 u24 24) u88 88),Z1356,Z1356⟩,Z2374,Z3280⟩,⟨⟨Z580,(R (R Z6055 u24 24) u88 88),Z580,Z580⟩,⟨Z1531,(R (R Z7637 u24 24) u88 88),Z1531,Z1531⟩,Z2589,Z3615⟩,⟨⟨Z726,Z6753,Z726,Z726⟩,(R Z1814 u97 97),(R Z2827 u56 56),Z4910⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5319,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u85 Z1083 85),(R (R Z7075 u80 80) u108 108),(R u85 Z1083 85),(R u85 Z1083 85)⟩,Z2228,(R u121 Z3138 121)⟩,⟨⟨(R u1 Z408 1),Z5737,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u91 Z1385 91),(R (R Z7337 u24 24) u88 88),(R u91 Z1385 91),(R u91 Z1385 91)⟩,Z2412,Z3339⟩,⟨⟨Z647,Z6160,Z647,Z647⟩,⟨Z1550,(R (R (R Z7670 u24 24) u88 88) u108 108),Z1550,Z1550⟩,Z2655,Z3727⟩,⟨⟨(R u8 Z782 8),(R (R (R Z6822 u24 24) u88 88) u108 108),(R u8 Z782 8),(R u8 Z782 8)⟩,(R u104 Z1863 104),(R u120 (R u104 Z2899 104) 120),Z4941⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5382,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u85 Z1130 85),(R (R Z7117 u24 24) u88 88),(R u85 Z1130 85),(R u85 Z1130 85)⟩,Z2247,Z3187⟩,⟨⟨Z488,Z5780,Z488,Z488⟩,⟨(R u91 Z1424 91),(R (R (R Z7431 u24 24) u80 80) u88 88),(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2445,Z3413⟩,⟨⟨Z676,(R (R Z6356 u24 24) u88 88),Z676,Z676⟩,⟨(R u91 Z1597 91),(R (R Z7686 u24 24) u88 88),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u120 Z2685 120),Z3762⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R Z6910 u108 108),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,(R u37 Z1970 37),(R u121 Z2940 121),Z5005⟩⟩,⟨⟨⟨Z165,Z5407,Z165,Z165⟩,⟨(R Z1199 u88 88),(R (R Z7176 u24 24) u88 88),(R Z1199 u88 88),(R Z1199 u88 88)⟩,Z2325,Z3240⟩,⟨⟨(R u27 Z518 27),Z5851,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1500,(R Z7478 u80 80),Z1500,Z1500⟩,(R u121 Z2529 121),Z3539⟩,⟨⟨Z702,(R (R Z6490 u24 24) u88 88),Z702,Z702⟩,(R u98 Z1752 98),(R Z2774 u56 56),Z3841⟩,⟨⟨Z931,(R Z6944 u80 80),Z931,Z931⟩,(R u120 (R u104 Z2054 104) 120),(R u121 Z2977 121),Z5036⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z5184,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1018,Z7048,Z1018,Z1018⟩,Z2172,(R Z3099 u108 108)⟩,⟨⟨Z343,Z5709,Z343,Z343⟩,⟨(R u27 Z1364 27),(R Z7258 u108 108),(R u27 Z1364 27),(R u27 Z1364 27)⟩,(R Z2380 u102 102),Z3294⟩,⟨⟨Z590,(R Z6110 u80 80),Z590,Z590⟩,⟨Z1535,(R (R Z7641 u24 24) u88 88),Z1535,Z1535⟩,Z2626,Z3642⟩,⟨⟨Z765,Z6770,Z765,Z765⟩,Z1826,(R u120 Z2833 120),Z4914⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5347,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u85 (R Z1093 u69 69) 85),(R Z7081 u80 80),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,Z2232,(R u121 Z3149 121)⟩,⟨⟨(R u65 Z437 65),Z5760,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u91 Z1391 91),(R (R Z7342 u24 24) u88 88),(R u91 Z1391 91),(R u91 Z1391 91)⟩,Z2421,Z3353⟩,⟨⟨Z657,(R Z6296 u80 80),Z657,Z657⟩,⟨(R u27 Z1558 27),(R (R Z7674 u24 24) u88 88),(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2662,Z3743⟩,⟨⟨(R u8 Z786 8),(R (R Z6826 u24 24) u88 88),(R u8 Z786 8),(R u8 Z786 8)⟩,(R u37 Z1879 37),(R u57 Z2918 57),Z4945⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5391,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1140,Z7141,Z1140,Z1140⟩,(R u37 Z2278 37),Z3201⟩,⟨⟨Z496,Z5787,Z496,Z496⟩,⟨(R u91 Z1428 91),(R Z7439 u80 80),(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2454,Z3430⟩,⟨⟨Z680,(R (R Z6460 u24 24) u88 88),Z680,Z680⟩,⟨(R Z1628 u24 24),(R Z7820 u108 108),(R Z1628 u24 24),(R Z1628 u24 24)⟩,Z2700,Z3810⟩,⟨⟨Z906,Z6921,Z906,Z906⟩,(R u37 Z1974 37),(R u121 Z2944 121),Z5013⟩⟩,⟨⟨⟨Z191,Z5415,Z191,Z191⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z7193 u80 80),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,Z2350,Z3260⟩,⟨⟨(R u91 Z544 91),Z5954,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1504,(R Z7482 u80 80),Z1504,Z1504⟩,(R u98 Z2570 98),Z3566⟩,⟨⟨Z706,(R (R Z6719 u24 24) u88 88),Z706,Z706⟩,(R (R u98 (R Z1760 u97 97) 98) u102 102),Z2778,Z3861⟩,⟨⟨Z935,(R (R Z6973 u24 24) u88 88),Z935,Z935⟩,(R u121 Z2096 121),(R u121 Z2981 121),Z5062⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5261,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1037 u88 88),(R (R Z7056 u24 24) u88 88),(R Z1037 u88 88),(R Z1037 u88 88)⟩,(R Z2217 u108 108),(R Z3103 u108 108)⟩,⟨⟨(R (R Z350 u69 69) u72 72),Z5716,(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,⟨(R u27 Z1377 27),(R (R (R Z7295 u24 24) u80 80) u88 88),(R u27 Z1377 27),(R u27 Z1377 27)⟩,Z2389,Z3303⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z6134,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨Z1541,(R (R Z7655 u24 24) u88 88),Z1541,Z1541⟩,Z2642,Z3649⟩,⟨⟨(R Z771 u80 80),(R (R Z6786 u80 80) u108 108),(R Z771 u80 80),(R Z771 u80 80)⟩,(R u104 (R u98 Z1845 98) 104),(R u120 Z2840 120),Z4919⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z5365,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1113,(R (R Z7107 u24 24) u88 88),Z1113,Z1113⟩,Z2236,Z3166⟩,⟨⟨Z455,Z5767,Z455,Z455⟩,⟨(R u27 Z1397 27),(R (R Z7404 u80 80) u108 108),(R u27 Z1397 27),(R u27 Z1397 27)⟩,Z2432,Z3375⟩,⟨⟨(R Z668 u69 69),(R (R (R Z6304 u24 24) u80 80) u88 88),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1580 91),(R (R Z7678 u24 24) u88 88),(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R Z2670 u56 56),Z3749⟩,⟨⟨Z793,(R Z6866 u108 108),Z793,Z793⟩,(R u101 Z1895 101),(R u121 Z2932 121),Z4955⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5397,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1168,(R Z7155 u108 108),Z1168,Z1168⟩,(R u101 Z2307 101),Z3206⟩,⟨⟨Z500,Z5799,Z500,Z500⟩,⟨(R Z1469 u21 21),(R Z7458 u80 80),(R Z1469 u21 21),(R Z1469 u21 21)⟩,Z2464,Z3445⟩,⟨⟨Z684,(R (R Z6472 u24 24) u88 88),Z684,Z684⟩,(R Z1632 u24 24),(R u101 Z2734 101),Z3817⟩,⟨⟨Z918,(R (R (R Z6934 u24 24) u80 80) u88 88),Z918,Z918⟩,(R u104 (R u101 Z1988 101) 104),(R u57 Z2949 57),Z5020⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z5474,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1324,(R Z7199 u80 80),Z1324,Z1324⟩,Z2354,Z3265⟩,⟨⟨(R u91 Z554 91),(R (R Z5981 u24 24) u88 88),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1512,(R (R Z7506 u24 24) u88 88),Z1512,Z1512⟩,(R u98 Z2579 98),Z3589⟩,⟨⟨Z716,Z6726,Z716,Z716⟩,Z1765,Z2784,Z3866⟩,⟨⟨(R u91 Z970 91),(R (R Z6978 u24 24) u88 88),(R u91 Z970 91),(R u91 Z970 91)⟩,(R u121 Z2109 121),(R u57 (R u27 Z3014 27) 57),Z5083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5276,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u85 Z1070 85),(R Z7068 u80 80),(R u85 Z1070 85),(R u85 Z1070 85)⟩,Z2224,(R u57 Z3118 57)⟩,⟨⟨(R u8 Z358 8),Z5730,(R u8 Z358 8),(R u8 Z358 8)⟩,⟨(R u91 Z1381 91),(R (R Z7308 u24 24) u88 88),(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2406,(R u120 Z3308 120)⟩,⟨⟨Z618,Z6150,Z618,Z618⟩,⟨Z1545,(R (R Z7659 u24 24) u88 88),Z1545,Z1545⟩,Z2647,Z3665⟩,⟨⟨(R Z775 u80 80),(R (R Z6794 u24 24) u88 88),(R Z775 u80 80),(R Z775 u80 80)⟩,Z1854,(R u120 (R u104 Z2888 104) 120),Z4935⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5377,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u85 Z1126 85),(R (R Z7113 u24 24) u88 88),(R u85 Z1126 85),(R u85 Z1126 85)⟩,Z2241,Z3174⟩,⟨⟨Z482,Z5773,Z482,Z482⟩,⟨(R u27 Z1403 27),(R (R (R (R Z7427 u24 24) u80 80) u88 88) u108 108),(R u27 Z1403 27),(R u27 Z1403 27)⟩,Z2438,Z3384⟩,⟨⟨Z672,(R Z6330 u80 80),Z672,Z672⟩,⟨(R u91 Z1590 91),(R (R Z7682 u24 24) u88 88),(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2675,Z3754⟩,⟨⟨(R u8 Z797 8),(R (R Z6889 u24 24) u88 88),(R u8 Z797 8),(R u8 Z797 8)⟩,(R u37 Z1913 37),(R u121 Z2936 121),Z4963⟩⟩,⟨⟨⟨Z139,Z5402,Z139,Z139⟩,⟨(R u85 Z1188 85),Z7163,(R u85 Z1188 85),(R u85 Z1188 85)⟩,(R u101 Z2316 101),Z3210⟩,⟨⟨Z506,Z5837,Z506,Z506⟩,⟨(R u85 Z1482 85),(R (R Z7473 u80 80) u108 108),(R u85 Z1482 85),(R u85 Z1482 85)⟩,(R u57 Z2490 57),Z3495⟩,⟨⟨Z688,(R (R Z6482 u24 24) u88 88),Z688,Z688⟩,(R (R Z1658 u80 80) u88 88),(R u101 (R u85 Z2742 85) 101),Z3824⟩,⟨⟨Z925,(R Z6940 u80 80),Z925,Z925⟩,(R u101 Z1998 101),(R u121 Z2973 121),Z5029⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z5496,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1347,(R (R Z7229 u24 24) u88 88),Z1347,Z1347⟩,Z2362,Z3271⟩,⟨⟨Z565,(R Z6042 u80 80),Z565,Z565⟩,⟨Z1516,(R (R Z7510 u24 24) u88 88),Z1516,Z1516⟩,(R u98 Z2584 98),Z3603⟩,⟨⟨(R Z720 u80 80),(R (R Z6736 u24 24) u88 88),(R Z720 u80 80),(R Z720 u80 80)⟩,Z1791,(R Z2804 u102 102),Z3881⟩,⟨⟨(R u91 Z980 91),Z6986,(R u91 Z980 91),(R u91 Z980 91)⟩,(R u98 Z2148 98),(R u121 (R u91 Z3041 91) 121),Z5152⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5176,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1009,(R (R Z7041 u24 24) u88 88),Z1009,Z1009⟩,(R u98 Z2163 98),Z3075⟩,⟨⟨Z300,Z5625,Z300,Z300⟩,⟨Z1357,(R (R Z7235 u24 24) u88 88),Z1357,Z1357⟩,(R Z2376 u102 102),Z3283⟩,⟨⟨Z583,(R (R Z6056 u24 24) u88 88),Z583,Z583⟩,⟨Z1532,(R (R Z7638 u24 24) u88 88),Z1532,Z1532⟩,Z2594,Z3616⟩,⟨⟨Z728,Z6761,Z728,Z728⟩,(R Z1815 u97 97),(R Z2829 u56 56),Z4911⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5321,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u85 (R Z1089 u69 69) 85),(R Z7077 u80 80),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,Z2229,(R u121 Z3142 121)⟩,⟨⟨(R u1 Z411 1),Z5750,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u91 Z1387 91),(R (R Z7339 u24 24) u88 88),(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2415,Z3341⟩,⟨⟨Z648,Z6168,Z648,Z648⟩,⟨Z1551,(R (R (R Z7671 u24 24) u88 88) u108 108),Z1551,Z1551⟩,Z2656,Z3729⟩,⟨⟨Z783,(R (R Z6823 u24 24) u88 88),Z783,Z783⟩,(R u37 Z1873 37),(R u120 (R u104 Z2902 104) 120),Z4942⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5383,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u85 Z1131 85),Z7124,(R u85 Z1131 85),(R u85 Z1131 85)⟩,Z2248,Z3194⟩,⟨⟨Z489,Z5781,Z489,Z489⟩,⟨(R u91 Z1425 91),(R (R (R Z7432 u24 24) u80 80) u88 88),(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2447,Z3415⟩,⟨⟨Z677,(R (R Z6450 u24 24) u88 88),Z677,Z677⟩,⟨(R u91 Z1598 91),(R (R Z7687 u24 24) u88 88),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u120 Z2686 120),Z3763⟩,⟨⟨Z883,Z6911,Z883,Z883⟩,(R u37 Z1971 37),(R u121 Z2941 121),Z5007⟩⟩,⟨⟨⟨(R Z188 u72 72),Z5409,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z7181 u108 108),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,Z2329,Z3257⟩,⟨⟨(R u27 Z522 27),Z5852,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1501,(R Z7479 u80 80),Z1501,Z1501⟩,(R Z2537 u97 97),Z3542⟩,⟨⟨Z703,(R (R Z6492 u24 24) u88 88),Z703,Z703⟩,(R u98 Z1753 98),(R Z2775 u56 56),Z3854⟩,⟨⟨Z932,(R Z6945 u80 80),Z932,Z932⟩,(R u104 (R (R Z2059 u72 72) u102 102) 104),(R u121 Z2978 121),Z5037⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5237,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1029,Z7049,Z1029,Z1029⟩,Z2175,Z3100⟩,⟨⟨(R (R Z347 u69 69) u72 72),Z5710,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨(R u27 Z1365 27),(R Z7272 u108 108),(R u27 Z1365 27),(R u27 Z1365 27)⟩,(R Z2381 u102 102),(R u120 Z3295 120)⟩,⟨⟨Z593,(R Z6112 u80 80),Z593,Z593⟩,⟨Z1536,(R (R Z7642 u24 24) u88 88),Z1536,Z1536⟩,Z2632,Z3644⟩,⟨⟨Z766,Z6777,Z766,Z766⟩,Z1827,(R u120 Z2834 120),Z4915⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5355,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u85 (R Z1094 u69 69) 85),(R (R Z7083 u24 24) u88 88),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,Z2233,(R u121 Z3150 121)⟩,⟨⟨(R u65 Z441 65),Z5761,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u91 Z1392 91),Z7347,(R u91 Z1392 91),(R u91 Z1392 91)⟩,Z2424,Z3357⟩,⟨⟨Z660,(R (R (R Z6301 u24 24) u80 80) u88 88),Z660,Z660⟩,⟨(R u27 Z1565 27),(R (R Z7675 u24 24) u88 88),(R u27 Z1565 27),(R u27 Z1565 27)⟩,Z2663,Z3745⟩,⟨⟨Z787,(R (R Z6827 u24 24) u88 88),Z787,Z787⟩,(R u37 Z1880 37),(R u57 Z2929 57),Z4949⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5392,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1147 u88 88),Z7142,(R Z1147 u88 88),(R Z1147 u88 88)⟩,(R u37 Z2285 37),Z3203⟩,⟨⟨Z497,Z5788,Z497,Z497⟩,⟨(R u91 Z1429 91),(R (R Z7454 u80 80) u108 108),(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R Z2459 u40 40),Z3437⟩,⟨⟨Z681,(R (R (R Z6466 u24 24) u88 88) u108 108),Z681,Z681⟩,⟨Z1629,(R Z7822 u108 108),Z1629,Z1629⟩,(R u37 Z2703 37),Z3811⟩,⟨⟨Z908,(R Z6925 u108 108),Z908,Z908⟩,(R u104 (R u101 Z1985 101) 104),(R u121 Z2945 121),Z5014⟩⟩,⟨⟨⟨(R Z192 u72 72),Z5416,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z7196 u80 80),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,Z2351,Z3262⟩,⟨⟨(R u91 Z546 91),Z5956,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1507,(R (R Z7501 u24 24) u88 88),Z1507,Z1507⟩,(R u98 Z2573 98),Z3568⟩,⟨⟨Z707,Z6720,Z707,Z707⟩,(R (R u98 (R Z1761 u97 97) 98) u102 102),(R Z2779 u56 56),Z3862⟩,⟨⟨(R u27 Z941 27),(R (R (R Z6975 u24 24) u88 88) u108 108),(R u27 Z941 27),(R u27 Z941 27)⟩,(R u121 Z2100 121),(R u121 Z2982 121),Z5066⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5266,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1038 u88 88),Z7059,(R Z1038 u88 88),(R Z1038 u88 88)⟩,(R Z2219 u108 108),Z3105⟩,⟨⟨(R Z352 u69 69),Z5725,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u91 Z1378 91),(R Z7296 u80 80),(R u91 Z1378 91),(R u91 Z1378 91)⟩,Z2394,(R u120 Z3304 120)⟩,⟨⟨(R Z615 u108 108),Z6136,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1542,(R (R Z7656 u24 24) u88 88),Z1542,Z1542⟩,Z2644,Z3651⟩,⟨⟨(R Z772 u80 80),(R Z6788 u80 80),(R Z772 u80 80),(R Z772 u80 80)⟩,(R u98 Z1847 98),(R u120 Z2841 120),Z4920⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5366,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1114,(R (R Z7109 u24 24) u88 88),Z1114,Z1114⟩,Z2238,Z3170⟩,⟨⟨Z459,Z5769,Z459,Z459⟩,⟨(R u27 Z1398 27),(R Z7410 u80 80),(R u27 Z1398 27),(R u27 Z1398 27)⟩,Z2434,Z3376⟩,⟨⟨(R Z669 u69 69),(R Z6308 u80 80),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1584 91),(R (R Z7679 u24 24) u88 88),(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R Z2672 u56 56),Z3750⟩,⟨⟨(R u8 Z794 8),Z6873,(R u8 Z794 8),(R u8 Z794 8)⟩,(R u101 Z1896 101),(R u121 Z2933 121),Z4957⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5398,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1169 u21 21) u24 24),(R Z7156 u108 108),(R (R Z1169 u21 21) u24 24),(R (R Z1169 u21 21) u24 24)⟩,(R u101 Z2310 101),Z3207⟩,⟨⟨Z501,Z5818,Z501,Z501⟩,⟨(R u85 Z1475 85),(R (R Z7469 u80 80) u108 108),(R u85 Z1475 85),(R u85 Z1475 85)⟩,(R u104 Z2469 104),Z3447⟩,⟨⟨Z685,(R (R Z6476 u24 24) u88 88),Z685,Z685⟩,(R (R Z1653 u80 80) u88 88),(R u101 (R u85 Z2736 85) 101),Z3818⟩,⟨⟨Z920,(R Z6935 u80 80),Z920,Z920⟩,(R u101 Z1995 101),(R u57 Z2950 57),Z5021⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z5478,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1329,(R Z7200 u80 80),Z1329,Z1329⟩,Z2355,Z3267⟩,⟨⟨(R u91 Z555 91),(R (R Z5982 u24 24) u88 88),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1513,(R (R Z7507 u24 24) u88 88),Z1513,Z1513⟩,Z2580,Z3591⟩,⟨⟨Z717,Z6729,Z717,Z717⟩,Z1786,(R u120 Z2790 120),Z3868⟩,⟨⟨(R u91 Z971 91),(R (R Z6979 u24 24) u88 88),(R u91 Z971 91),(R u91 Z971 91)⟩,(R Z2112 u97 97),(R u121 (R u91 Z3029 91) 121),Z5085⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z5287,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨(R u85 Z1072 85),(R (R (R Z7070 u24 24) u80 80) u88 88),(R u85 Z1072 85),(R u85 Z1072 85)⟩,Z2225,(R u121 Z3132 121)⟩,⟨⟨(R u8 Z364 8),Z5731,(R u8 Z364 8),(R u8 Z364 8)⟩,⟨(R u91 Z1382 91),(R (R Z7332 u24 24) u88 88),(R u91 Z1382 91),(R u91 Z1382 91)⟩,Z2407,Z3313⟩,⟨⟨Z640,Z6152,Z640,Z640⟩,⟨Z1546,(R (R (R Z7667 u24 24) u88 88) u108 108),Z1546,Z1546⟩,Z2649,Z3666⟩,⟨⟨Z778,Z6801,Z778,Z778⟩,(R u104 (R u98 Z1856 98) 104),(R u120 (R u104 Z2891 104) 120),Z4937⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z5379,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R u85 Z1127 85),(R (R Z7114 u24 24) u88 88),(R u85 Z1127 85),(R u85 Z1127 85)⟩,Z2242,Z3175⟩,⟨⟨Z484,Z5774,Z484,Z484⟩,⟨(R u91 Z1421 91),(R (R (R Z7428 u24 24) u80 80) u88 88),(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2439,Z3397⟩,⟨⟨Z673,(R Z6332 u80 80),Z673,Z673⟩,⟨(R u91 Z1591 91),(R (R Z7683 u24 24) u88 88),(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2677,Z3755⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z6901,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,(R u37 Z1914 37),(R u121 Z2937 121),Z4985⟩⟩,⟨⟨⟨Z141,Z5403,Z141,Z141⟩,⟨(R u85 Z1189 85),Z7167,(R u85 Z1189 85),(R u85 Z1189 85)⟩,(R u101 Z2317 101),Z3211⟩,⟨⟨Z507,Z5841,Z507,Z507⟩,⟨Z1483,(R Z7475 u80 80),Z1483,Z1483⟩,(R u121 Z2516 121),Z3512⟩,⟨⟨Z689,(R (R Z6484 u24 24) u88 88),Z689,Z689⟩,(R u37 (R u1 Z1672 1) 37),(R u101 (R u85 Z2745 85) 101),Z3830⟩,⟨⟨Z927,(R Z6941 u80 80),Z927,Z927⟩,(R u101 Z1999 101),(R u121 Z2974 121),Z5030⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),Z5550,(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨Z1350,(R (R (R Z7231 u24 24) u88 88) u108 108),Z1350,Z1350⟩,Z2367,Z3274⟩,⟨⟨Z569,(R Z6044 u80 80),Z569,Z569⟩,⟨Z1526,(R (R Z7511 u24 24) u88 88),Z1526,Z1526⟩,Z2585,Z3604⟩,⟨⟨(R Z721 u80 80),Z6748,(R Z721 u80 80),(R Z721 u80 80)⟩,Z1811,Z2806,Z3883⟩,⟨⟨(R u91 Z982 91),(R Z7016 u108 108),(R u91 Z982 91),(R u91 Z982 91)⟩,Z2150,Z3069,Z5154⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z5177,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1011 u24 24),Z7044,(R Z1011 u24 24),(R Z1011 u24 24)⟩,(R Z2166 u108 108),Z3077⟩,⟨⟨(R u8 Z308 8),Z5630,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1358,(R (R Z7236 u24 24) u88 88),Z1358,Z1358⟩,(R Z2377 u102 102),Z3291⟩,⟨⟨Z585,Z6104,Z585,Z585⟩,⟨Z1533,(R (R Z7639 u24 24) u88 88),Z1533,Z1533⟩,Z2597,Z3619⟩,⟨⟨Z733,(R (R Z6767 u24 24) u88 88),Z733,Z733⟩,(R Z1817 u97 97),(R Z2830 u56 56),Z4912⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5322,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u85 (R Z1091 u69 69) 85),(R Z7078 u80 80),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,Z2230,(R u121 Z3143 121)⟩,⟨⟨(R u1 Z417 1),Z5751,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u91 Z1388 91),(R (R Z7340 u24 24) u88 88),(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2416,Z3351⟩,⟨⟨Z654,(R (R Z6186 u24 24) u88 88),Z654,Z654⟩,⟨Z1552,(R (R (R Z7672 u24 24) u88 88) u108 108),Z1552,Z1552⟩,Z2657,Z3730⟩,⟨⟨Z784,(R (R Z6824 u24 24) u88 88),Z784,Z784⟩,(R u37 Z1875 37),(R u120 (R Z2907 u88 88) 120),Z4943⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5387,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1138,(R Z7138 u108 108),Z1138,Z1138⟩,Z2249,Z3198⟩,⟨⟨Z492,Z5782,Z492,Z492⟩,⟨(R u91 Z1426 91),(R (R (R Z7433 u24 24) u80 80) u88 88),(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2448,Z3417⟩,⟨⟨Z678,(R (R Z6452 u24 24) u88 88),Z678,Z678⟩,⟨Z1622,(R Z7712 u108 108),Z1622,Z1622⟩,Z2688,Z3764⟩,⟨⟨Z898,(R Z6917 u80 80),Z898,Z898⟩,(R u37 Z1972 37),(R u121 Z2942 121),Z5010⟩⟩,⟨⟨⟨(R Z189 u72 72),Z5410,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z7182,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,Z2342,Z3258⟩,⟨⟨Z534,Z5854,Z534,Z534⟩,⟨Z1502,(R Z7480 u80 80),Z1502,Z1502⟩,Z2541,Z3563⟩,⟨⟨Z704,Z6714,Z704,Z704⟩,(R u98 Z1754 98),(R Z2776 u56 56),Z3858⟩,⟨⟨Z933,(R (R Z6947 u24 24) u88 88),Z933,Z933⟩,Z2064,(R u121 Z2979 121),Z5039⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5240,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1031,Z7050,Z1031,Z1031⟩,Z2179,(R Z3101 u108 108)⟩,⟨⟨(R (R Z348 u69 69) u72 72),Z5714,(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨(R u27 Z1371 27),(R Z7275 u108 108),(R u27 Z1371 27),(R u27 Z1371 27)⟩,Z2382,(R u120 Z3299 120)⟩,⟨⟨Z605,(R (R Z6122 u24 24) u88 88),Z605,Z605⟩,⟨Z1537,(R (R (R Z7653 u24 24) u88 88) u108 108),Z1537,Z1537⟩,Z2639,Z3645⟩,⟨⟨Z768,(R (R (R Z6781 u24 24) u80 80) u88 88),Z768,Z768⟩,Z1828,(R u120 Z2836 120),Z4916⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5356,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1095,Z7086,Z1095,Z1095⟩,Z2234,Z3158⟩,⟨⟨(R u65 Z443 65),Z5763,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1393 91),(R Z7378 u108 108),(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2429,Z3359⟩,⟨⟨(R Z665 u69 69),(R (R (R Z6302 u24 24) u80 80) u88 88),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u27 Z1566 27),(R (R Z7676 u24 24) u88 88),(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2667,Z3746⟩,⟨⟨Z789,(R (R Z6828 u24 24) u88 88),Z789,Z789⟩,(R u37 Z1885 37),(R u121 Z2930 121),Z4950⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5394,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1148,(R Z7153 u108 108),Z1148,Z1148⟩,(R u37 Z2291 37),Z3204⟩,⟨⟨Z498,Z5789,Z498,Z498⟩,⟨(R u91 Z1430 91),(R Z7455 u80 80),(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R Z2461 u40 40),Z3441⟩,⟨⟨Z682,(R (R (R Z6468 u24 24) u88 88) u108 108),Z682,Z682⟩,⟨(R Z1630 u24 24),(R Z7831 u108 108),(R Z1630 u24 24),(R Z1630 u24 24)⟩,(R u101 Z2729 101),Z3814⟩,⟨⟨Z913,Z6926,Z913,Z913⟩,(R u104 (R u101 Z1986 101) 104),(R u57 Z2947 57),Z5016⟩⟩,⟨⟨⟨(R Z193 u72 72),Z5417,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z7197 u80 80),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,Z2352,Z3263⟩,⟨⟨(R u91 Z548 91),(R Z5970 u80 80),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1509,(R (R Z7503 u24 24) u88 88),Z1509,Z1509⟩,Z2574,Z3572⟩,⟨⟨Z714,Z6722,Z714,Z714⟩,(R u98 (R Z1762 u97 97) 98),(R u120 Z2780 120),Z3863⟩,⟨⟨(R u91 Z964 91),(R (R Z6976 u24 24) u88 88),(R u91 Z964 91),(R u91 Z964 91)⟩,(R u121 Z2102 121),(R u57 (R u27 Z3003 27) 57),Z5078⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5269,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1040 u88 88),(R Z7061 u108 108),(R Z1040 u88 88),(R Z1040 u88 88)⟩,(R Z2220 u108 108),(R u57 Z3106 57)⟩,⟨⟨(R u8 Z354 8),Z5727,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u91 Z1379 91),(R (R Z7300 u80 80) u108 108),(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2403,(R u120 Z3305 120)⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R Z6142 u108 108),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1543,(R (R Z7657 u24 24) u88 88),Z1543,Z1543⟩,Z2645,Z3661⟩,⟨⟨(R Z773 u80 80),(R Z6789 u80 80),(R Z773 u80 80),(R Z773 u80 80)⟩,(R u98 Z1848 98),Z2847,Z4926⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5371,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1115,(R (R (R Z7111 u24 24) u88 88) u108 108),Z1115,Z1115⟩,Z2239,Z3172⟩,⟨⟨Z480,Z5771,Z480,Z480⟩,⟨(R u27 Z1399 27),(R (R (R Z7423 u24 24) u80 80) u88 88),(R u27 Z1399 27),(R u27 Z1399 27)⟩,Z2435,Z3378⟩,⟨⟨(R Z670 u69 69),(R (R Z6324 u80 80) u108 108),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1585 91),(R (R Z7680 u24 24) u88 88),(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R Z2673 u56 56),Z3752⟩,⟨⟨(R u8 Z795 8),Z6874,(R u8 Z795 8),(R u8 Z795 8)⟩,(R u101 Z1901 101),(R u121 Z2934 121),Z4958⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5400,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u85 Z1186 85),(R Z7157 u108 108),(R u85 Z1186 85),(R u85 Z1186 85)⟩,(R u101 Z2311 101),Z3208⟩,⟨⟨Z504,Z5820,Z504,Z504⟩,⟨Z1476,(R (R Z7471 u80 80) u108 108),Z1476,Z1476⟩,(R u104 Z2475 104),Z3449⟩,⟨⟨Z686,(R (R Z6478 u24 24) u88 88),Z686,Z686⟩,(R (R Z1656 u80 80) u88 88),(R u101 Z2738 101),Z3820⟩,⟨⟨Z922,(R Z6937 u80 80),Z922,Z922⟩,(R u101 Z1996 101),(R u57 Z2951 57),Z5022⟩⟩,⟨⟨⟨Z247,Z5491,Z247,Z247⟩,⟨Z1330,(R Z7201 u80 80),Z1330,Z1330⟩,Z2356,Z3268⟩,⟨⟨(R u91 Z557 91),(R (R Z5983 u24 24) u88 88),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1514,(R (R Z7508 u24 24) u88 88),Z1514,Z1514⟩,(R u98 Z2581 98),Z3593⟩,⟨⟨(R Z718 u80 80),Z6730,(R Z718 u80 80),(R Z718 u80 80)⟩,Z1787,(R u120 Z2792 120),Z3874⟩,⟨⟨(R u91 Z977 91),(R (R Z6980 u24 24) u88 88),(R u91 Z977 91),(R u91 Z977 91)⟩,Z2117,(R u121 (R u91 Z3038 91) 121),Z5141⟩⟩⟩,⟨⟨⟨⟨Z35,Z5289,Z35,Z35⟩,⟨(R u85 Z1073 85),(R Z7071 u80 80),(R u85 Z1073 85),(R u85 Z1073 85)⟩,Z2226,(R u121 Z3136 121)⟩,⟨⟨(R (R (R u8 Z378 8) u24 24) u40 40),Z5735,(R (R (R u8 Z378 8) u24 24) u40 40),(R (R (R u8 Z378 8) u24 24) u40 40)⟩,⟨(R u91 Z1383 91),(R (R Z7334 u24 24) u88 88),(R u91 Z1383 91),(R u91 Z1383 91)⟩,Z2409,Z3326⟩,⟨⟨Z643,Z6157,Z643,Z643⟩,⟨Z1548,(R (R (R Z7668 u24 24) u88 88) u108 108),Z1548,Z1548⟩,Z2650,Z3670⟩,⟨⟨Z780,(R (R Z6818 u24 24) u88 88),Z780,Z780⟩,(R u104 (R u98 Z1857 98) 104),(R u120 (R u104 Z2893 104) 120),Z4939⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z5380,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u85 Z1128 85),(R (R Z7115 u24 24) u88 88),(R u85 Z1128 85),(R u85 Z1128 85)⟩,Z2243,Z3178⟩,⟨⟨Z485,Z5776,Z485,Z485⟩,⟨(R u91 Z1422 91),(R (R (R Z7429 u24 24) u80 80) u88 88),(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2441,Z3399⟩,⟨⟨Z674,(R Z6340 u80 80),Z674,Z674⟩,⟨(R u91 Z1592 91),(R (R Z7684 u24 24) u88 88),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u120 Z2680 120),Z3756⟩,⟨⟨(R u65 Z866 65),(R Z6902 u80 80),(R u65 Z866 65),(R u65 Z866 65)⟩,(R u37 Z1915 37),(R u121 Z2938 121),Z4986⟩⟩,⟨⟨⟨(R u8 Z158 8),Z5405,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨(R u85 Z1190 85),Z7171,(R u85 Z1190 85),(R u85 Z1190 85)⟩,(R u101 Z2320 101),Z3219⟩,⟨⟨Z509,Z5846,Z509,Z509⟩,⟨(R u85 Z1493 85),(R Z7476 u80 80),(R u85 Z1493 85),(R u85 Z1493 85)⟩,(R u121 Z2519 121),Z3515⟩,⟨⟨Z690,(R (R Z6486 u24 24) u88 88),Z690,Z690⟩,(R u37 (R u1 Z1677 1) 37),(R u101 (R u85 Z2746 85) 101),Z3833⟩,⟨⟨Z929,(R Z6942 u80 80),Z929,Z929⟩,(R u101 Z2000 101),(R u121 Z2975 121),Z5031⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),Z5606,(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨Z1354,(R (R Z7232 u24 24) u88 88),Z1354,Z1354⟩,Z2368,Z3276⟩,⟨⟨Z576,(R (R Z6053 u24 24) u88 88),Z576,Z576⟩,⟨Z1528,(R (R Z7634 u24 24) u88 88),Z1528,Z1528⟩,(R u98 Z2586 98),Z3613⟩,⟨⟨(R Z723 u80 80),(R Z6749 u80 80),(R Z723 u80 80),(R Z723 u80 80)⟩,(R Z1812 u97 97),Z2817,Z3886⟩,⟨⟨Z989,Z7033,Z989,Z989⟩,(R u98 Z2152 98),Z3072,Z5156⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z5180,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z1015 u24 24),(R Z7046 u108 108),(R Z1015 u24 24),(R Z1015 u24 24)⟩,Z2170,Z3091⟩,⟨⟨Z326,Z5671,Z326,Z326⟩,⟨(R u27 Z1363 27),(R (R Z7237 u24 24) u88 88),(R u27 Z1363 27),(R u27 Z1363 27)⟩,(R Z2379 u102 102),(R u120 Z3292 120)⟩,⟨⟨Z588,Z6108,Z588,Z588⟩,⟨Z1534,(R (R Z7640 u24 24) u88 88),Z1534,Z1534⟩,Z2600,Z3620⟩,⟨⟨Z739,Z6768,Z739,Z739⟩,Z1818,(R Z2831 u56 56),Z4913⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5324,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u85 (R Z1092 u69 69) 85),(R Z7079 u80 80),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,Z2231,(R u121 Z3144 121)⟩,⟨⟨(R u65 Z434 65),Z5752,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1390 91),(R (R Z7341 u24 24) u88 88),(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2418,Z3352⟩,⟨⟨Z656,(R (R Z6246 u24 24) u88 88),Z656,Z656⟩,⟨(R u27 Z1554 27),(R (R Z7673 u24 24) u88 88),(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2661,Z3742⟩,⟨⟨(R u8 Z785 8),(R (R Z6825 u24 24) u88 88),(R u8 Z785 8),(R u8 Z785 8)⟩,(R u37 Z1876 37),(R u57 Z2915 57),Z4944⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5390,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1139,Z7140,Z1139,Z1139⟩,Z2276,Z3200⟩,⟨⟨Z495,Z5786,Z495,Z495⟩,⟨(R u91 Z1427 91),(R Z7438 u80 80),(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2451,Z3420⟩,⟨⟨Z679,(R (R Z6458 u24 24) u88 88),Z679,Z679⟩,⟨(R Z1627 u24 24),(R Z7779 u108 108),(R Z1627 u24 24),(R Z1627 u24 24)⟩,(R u120 Z2690 120),Z3799⟩,⟨⟨Z901,(R (R Z6920 u24 24) u88 88),Z901,Z901⟩,(R u37 Z1973 37),(R u121 Z2943 121),Z5011⟩⟩,⟨⟨⟨(R Z190 u72 72),Z5411,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R (R Z7190 u24 24) u80 80) u88 88),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,Z2345,Z3259⟩,⟨⟨(R u91 Z541 91),Z5872,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1503,(R Z7481 u80 80),Z1503,Z1503⟩,Z2554,Z3564⟩,⟨⟨Z705,Z6715,Z705,Z705⟩,(R (R u98 (R Z1759 u97 97) 98) u102 102),(R Z2777 u56 56),Z3859⟩,⟨⟨Z934,(R (R Z6971 u24 24) u88 88),Z934,Z934⟩,(R u121 Z2093 121),(R u121 Z2980 121),Z5048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5242,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1036 u88 88),Z7052,(R Z1036 u88 88),(R Z1036 u88 88)⟩,Z2207,(R Z3102 u108 108)⟩,⟨⟨(R (R Z349 u69 69) u72 72),Z5715,(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨(R u27 Z1372 27),(R Z7276 u108 108),(R u27 Z1372 27),(R u27 Z1372 27)⟩,Z2388,(R u120 Z3301 120)⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R Z6124 u24 24) u88 88),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨Z1540,(R (R Z7654 u24 24) u88 88),Z1540,Z1540⟩,Z2641,Z3647⟩,⟨⟨Z770,(R Z6784 u80 80),Z770,Z770⟩,Z1838,(R u120 Z2839 120),Z4918⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5358,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1112,Z7092,Z1112,Z1112⟩,Z2235,Z3161⟩,⟨⟨(R u65 Z450 65),Z5765,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u27 Z1396 27),(R (R (R Z7399 u24 24) u80 80) u88 88),(R u27 Z1396 27),(R u27 Z1396 27)⟩,Z2430,Z3372⟩,⟨⟨(R Z666 u69 69),(R (R (R Z6303 u24 24) u80 80) u88 88),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u27 Z1571 27),(R (R Z7677 u24 24) u88 88),(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R Z2668 u56 56),Z3747⟩,⟨⟨(R u8 Z791 8),Z6851,(R u8 Z791 8),(R u8 Z791 8)⟩,(R u37 Z1888 37),(R u121 Z2931 121),Z4951⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5395,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1167,(R Z7154 u108 108),Z1167,Z1167⟩,(R u101 Z2304 101),Z3205⟩,⟨⟨Z499,Z5793,Z499,Z499⟩,⟨Z1447,(R Z7457 u80 80),Z1447,Z1447⟩,(R u104 Z2463 104),Z3443⟩,⟨⟨Z683,(R (R Z6470 u24 24) u88 88),Z683,Z683⟩,(R Z1631 u24 24),(R u101 Z2732 101),Z3816⟩,⟨⟨Z916,(R Z6932 u80 80),Z916,Z916⟩,(R u104 (R u101 Z1987 101) 104),(R u57 Z2948 57),Z5018⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z5472,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1307,(R Z7198 u80 80),Z1307,Z1307⟩,Z2353,Z3264⟩,⟨⟨(R u91 Z550 91),(R Z5972 u80 80),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1511,(R (R (R Z7505 u24 24) u88 88) u108 108),Z1511,Z1511⟩,(R u98 Z2577 98),Z3575⟩,⟨⟨Z715,(R Z6724 u108 108),Z715,Z715⟩,(R (R u98 (R Z1763 u97 97) 98) u102 102),(R u120 Z2783 120),Z3864⟩,⟨⟨(R u91 Z967 91),(R (R Z6977 u24 24) u88 88),(R u91 Z967 91),(R u91 Z967 91)⟩,(R u121 Z2106 121),(R u57 (R u27 Z3012 27) 57),Z5082⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5272,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1041 u88 88),Z7067,(R Z1041 u88 88),(R Z1041 u88 88)⟩,(R Z2221 u108 108),(R u57 Z3112 57)⟩,⟨⟨(R u8 Z355 8),Z5729,(R u8 Z355 8),(R u8 Z355 8)⟩,⟨(R u91 Z1380 91),(R Z7301 u80 80),(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2404,(R u120 Z3307 120)⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R Z6144 u108 108),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨Z1544,(R (R Z7658 u24 24) u88 88),Z1544,Z1544⟩,Z2646,Z3663⟩,⟨⟨(R Z774 u80 80),(R Z6790 u80 80),(R Z774 u80 80),(R Z774 u80 80)⟩,(R u104 Z1851 104),Z2858,Z4930⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z5376,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R (R Z1116 u21 21) u24 24),(R (R Z7112 u24 24) u88 88),(R (R Z1116 u21 21) u24 24),(R (R Z1116 u21 21) u24 24)⟩,Z2240,Z3173⟩,⟨⟨Z481,Z5772,Z481,Z481⟩,⟨(R u27 Z1401 27),(R (R (R Z7425 u24 24) u80 80) u88 88),(R u27 Z1401 27),(R u27 Z1401 27)⟩,Z2436,Z3380⟩,⟨⟨Z671,(R Z6328 u80 80),Z671,Z671⟩,⟨(R u91 Z1586 91),(R (R Z7681 u24 24) u88 88),(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u120 Z2674 120),Z3753⟩,⟨⟨Z796,Z6876,Z796,Z796⟩,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102),(R u121 Z2935 121),Z4959⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5401,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u85 Z1187 85),Z7159,(R u85 Z1187 85),(R u85 Z1187 85)⟩,(R u101 Z2313 101),Z3209⟩,⟨⟨Z505,Z5822,Z505,Z505⟩,⟨(R u85 Z1481 85),(R (R Z7472 u80 80) u108 108),(R u85 Z1481 85),(R u85 Z1481 85)⟩,(R (R Z2484 u80 80) u108 108),Z3491⟩,⟨⟨Z687,(R (R Z6480 u24 24) u88 88),Z687,Z687⟩,(R (R Z1657 u80 80) u88 88),(R u101 Z2740 101),Z3823⟩,⟨⟨Z924,(R (R Z6939 u80 80) u108 108),Z924,Z924⟩,(R u101 Z1997 101),(R u57 Z2953 57),Z5026⟩⟩,⟨⟨⟨Z272,Z5494,Z272,Z272⟩,⟨Z1344,(R (R Z7227 u24 24) u88 88),Z1344,Z1344⟩,Z2361,Z3270⟩,⟨⟨(R u91 Z558 91),(R (R Z5984 u24 24) u88 88),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1515,(R (R Z7509 u24 24) u88 88),Z1515,Z1515⟩,(R u98 Z2583 98),Z3596⟩,⟨⟨(R Z719 u80 80),Z6731,(R Z719 u80 80),(R Z719 u80 80)⟩,Z1788,(R u120 Z2794 120),Z3875⟩,⟨⟨(R u91 Z979 91),(R (R Z6981 u24 24) u88 88),(R u91 Z979 91),(R u91 Z979 91)⟩,Z2130,(R u121 (R u91 Z3040 91) 121),Z5151⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5295,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u85 Z1077 85),(R Z7073 u80 80),(R u85 Z1077 85),(R u85 Z1077 85)⟩,Z2227,(R u121 Z3137 121)⟩,⟨⟨(R (R (R u8 Z379 8) u24 24) u40 40),Z5736,(R (R (R u8 Z379 8) u24 24) u40 40),(R (R (R u8 Z379 8) u24 24) u40 40)⟩,⟨(R u91 Z1384 91),(R (R (R Z7336 u24 24) u88 88) u108 108),(R u91 Z1384 91),(R u91 Z1384 91)⟩,Z2411,Z3337⟩,⟨⟨Z645,Z6159,Z645,Z645⟩,⟨Z1549,(R (R (R Z7669 u24 24) u88 88) u108 108),Z1549,Z1549⟩,Z2651,Z3726⟩,⟨⟨Z781,(R (R Z6820 u24 24) u88 88),Z781,Z781⟩,(R u98 Z1860 98),(R u120 (R u104 Z2897 104) 120),Z4940⟩⟩,⟨⟨⟨Z88,Z5381,Z88,Z88⟩,⟨(R u85 Z1129 85),(R (R Z7116 u24 24) u88 88),(R u85 Z1129 85),(R u85 Z1129 85)⟩,Z2245,Z3181⟩,⟨⟨Z486,Z5778,Z486,Z486⟩,⟨(R u91 Z1423 91),(R (R (R Z7430 u24 24) u80 80) u88 88),(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2442,Z3412⟩,⟨⟨Z675,(R (R Z6354 u24 24) u88 88),Z675,Z675⟩,⟨(R u91 Z1596 91),(R (R Z7685 u24 24) u88 88),(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u120 Z2684 120),Z3757⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R (R Z6905 u24 24) u88 88),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R u37 Z1969 37),(R u121 Z2939 121),Z5002⟩⟩,⟨⟨⟨(R u8 Z160 8),Z5406,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1193,(R Z7173 u80 80),Z1193,Z1193⟩,(R u101 Z2322 101),Z3234⟩,⟨⟨Z510,Z5850,Z510,Z510⟩,⟨Z1496,(R Z7477 u80 80),Z1496,Z1496⟩,(R u121 Z2523 121),Z3531⟩,⟨⟨Z691,(R (R Z6488 u24 24) u88 88),Z691,Z691⟩,(R u37 (R u1 Z1678 1) 37),Z2753,Z3837⟩,⟨⟨Z930,(R Z6943 u80 80),Z930,Z930⟩,(R u120 (R u104 Z2045 104) 120),(R u121 Z2976 121),Z5033⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),Z5610,(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨Z1355,(R (R Z7233 u24 24) u88 88),Z1355,Z1355⟩,Z2371,Z3277⟩,⟨⟨Z578,(R (R Z6054 u24 24) u88 88),Z578,Z578⟩,⟨Z1530,(R (R (R Z7636 u24 24) u88 88) u108 108),Z1530,Z1530⟩,(R u98 Z2587 98),Z3614⟩,⟨⟨Z724,(R (R Z6752 u24 24) u88 88),Z724,Z724⟩,(R Z1813 u97 97),Z2824,Z4904⟩,⟨⟨Z993,Z7037,Z993,Z993⟩,(R u98 Z2160 98),Z3073,Z5171⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19409 ok19409)
