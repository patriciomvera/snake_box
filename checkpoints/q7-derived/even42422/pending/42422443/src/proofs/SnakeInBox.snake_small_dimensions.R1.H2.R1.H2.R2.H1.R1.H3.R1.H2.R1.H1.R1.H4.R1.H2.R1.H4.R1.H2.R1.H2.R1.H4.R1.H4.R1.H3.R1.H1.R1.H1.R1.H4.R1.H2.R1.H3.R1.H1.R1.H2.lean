import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1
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
private def s18545 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16577429564) (lf 57349) (lf 57349)) (node (lf 8412526040113757855906) (lf 12617367612) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 14832795804) (lf 3260741)) (node (node (lf 1206988890263601156) (lf 1062924286098456584) (lf 1206988890263601156) (lf 1206988890263601156)) (lf 101716973625493) (lf 68726792478765) (lf 95663954616366)) (node (node (lf 10805780629) (lf 882790193923571726) (lf 10805780629) (lf 10805780629)) (lf 139100906021045) (lf 13872528070710259515448) (lf 8855337962174994251806)) (node (node (lf 1302559) (lf 990873289264693268) (lf 1302559) (lf 1302559)) (lf 4899528713) (lf 3318163) (lf 1144019866924875840))) (node (node (node (lf 89070240841860) (lf 5460866824533992112136) (lf 89070240841860) (lf 89070240841860)) (node (lf 92919941079177) (lf 140752253354076) (lf 92919941079177) (lf 92919941079177)) (lf 70925010329633) (lf 3391829)) (node (node (lf 87970662154376) (lf 666609715362562060) (lf 87970662154376) (lf 87970662154376)) (lf 1564823) (lf 69826572574767) (lf 1117019161089736806)) (node (node (lf 102265185861787) (lf 13153894414) (lf 102265185861787) (lf 102265185861787)) (lf 4228243487) (lf 141304224768237) (lf 8855301938875533361192)) (node (node (lf 1318945) (lf 8117414153830718210074) (lf 1318945) (lf 1318945)) (lf 102157552558725185994768402) (lf 3244303) (lf 9371972920119112007752))) (node (node (node (lf 10000375941) (lf 666607516339306504) (lf 10000375941) (lf 10000375941)) (node (lf 59926403915789) (lf 9445723865418042146884) (lf 59926403915789) (lf 59926403915789)) (lf 130307497681061) (lf 3539297)) (node (node (lf 83418980840616371656237074) (lf 107761535320076) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (lf 16711622837) (lf 111830139851395718072385586) (lf 1143997876692320280)) (node (node (lf 33537319477261) (lf 129749620408334) (lf 33537319477261) (lf 33537319477261)) (lf 11806492703664705601592) (lf 115457138711704186634747966) (lf 8855473075661373751336)) (node (node (lf 106113677893785) (lf 140748226822176) (lf 106113677893785) (lf 106113677893785)) (lf 14832803989) (lf 3326235) (lf 1144046255204073568))) (node (node (node (lf 9740061028098481635332) (lf 120955406614536) (lf 9740061028098481635332) (lf 9740061028098481635332)) (lf 12752117926) (lf 7584145481) (lf 3309941)) (node (node (lf 14429659287) (lf 76973196492812) (lf 14429659287) (lf 14429659287)) (lf 35738222026805) (lf 16712114389) (lf 9150485866255372320796)) (node (node (lf 121508719730843) (lf 9932685332) (lf 121508719730843) (lf 121508719730843)) (lf 11953940565910847266882) (lf 70926621089889) (lf 8486403092794760036404)) (node (node (lf 24741763391523) (lf 11006623780) (lf 24741763391523) (lf 24741763391523)) (lf 1117010369560772760) (lf 3408183) (lf 2023438)))) (node (node (node (node (lf 286727) (lf 770099) (lf 286727) (lf 286727)) (node (lf 2751782947) (lf 13154107460) (lf 2751782947) (lf 2751782947)) (lf 53332690034775) (lf 3211591)) (node (node (lf 85771571798148) (lf 74774173433864) (lf 85771571798148) (lf 85771571798148)) (lf 9002857885867424759956) (lf 13429788193594314407980) (lf 86871083057182)) (node (node (lf 12416393353) (lf 882793492458504206) (lf 12416393353) (lf 12416393353)) (lf 106115557073053) (lf 8389615675) (lf 1144001175227203614)) (node (node (lf 52229017165839) (lf 7231844337501482516506) (lf 52229017165839) (lf 52229017165839)) (lf 13490495625) (lf 3178761) (lf 9372026958916594040896))) (node (node (node (lf 2483101701) (lf 630578720930889736) (lf 2483101701) (lf 2483101701)) (node (lf 101166412513416) (lf 15838593132) (lf 101166412513416) (lf 101166412513416)) (lf 1859683) (lf 3244381)) (node (node (lf 5570256915) (lf 84671790792716) (lf 5570256915) (lf 5570256915)) (lf 9076653869361316282518) (lf 69826438291503) (lf 1144050654458658936)) (node (node (lf 18143888236565) (lf 15838576654) (lf 18143888236565) (lf 18143888236565)) (lf 12953575599) (lf 141304224719085) (lf 8855337967672552390696)) (node (node (lf 35736342749209) (lf 90170691190816) (lf 35736342749209) (lf 35736342749209)) (lf 1744981) (lf 3178773) (lf 9371981927318366765128))) (node (node (node (lf 13221666949) (lf 666607519023661064) (lf 13221666949) (lf 13221666949)) (node (lf 15906218149) (lf 120953661784134) (lf 15906218149) (lf 15906218149)) (lf 130307497435301) (lf 3195245)) (node (node (lf 99516339658901) (lf 129751768203276) (lf 99516339658901) (lf 99516339658901)) (lf 16711622825) (lf 2056419) (lf 711654509474201628)) (node (node (lf 51129237020685) (lf 129749754937358) (lf 51129237020685) (lf 51129237020685)) (lf 11806492703664571351072) (lf 140754603131070) (lf 9372026945722454507560)) (node (node (lf 864779649745649808) (lf 8117450185926272122912) (lf 864779649745649808) (lf 864779649745649808)) (lf 9003002017000365523092) (lf 3277089) (lf 9150666049822886068324))) (node (node (node (lf 110512261111943) (lf 140746616209416) (lf 110512261111943) (lf 110512261111943)) (lf 417811) (lf 6912811049) (lf 3449251)) (node (node (lf 14429708439) (lf 76973196689420) (lf 14429708439) (lf 14429708439)) (lf 35738221977645) (lf 16980549813) (lf 1080949679992864796)) (node (node (lf 103914654638221) (lf 9933013012) (lf 103914654638221) (lf 103914654638221)) (lf 11953940565910645915652) (lf 116061638510497148122693696) (lf 8855473082258443518004)) (node (node (lf 88253503491431971867082756) (lf 846766897281597476) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 6241869851) (lf 3522871) (lf 738675004706947098)))) (node (node (node (node (lf 548899) (lf 15838666860) (lf 548899) (lf 548899)) (node (lf 11342766215) (lf 14764703814) (lf 11342766215) (lf 11342766215)) (lf 69825498701855) (lf 3162443)) (node (node (lf 1215988393071165446) (lf 846753699786244108) (lf 1215988393071165446) (lf 1215988393071165446)) (lf 93696104730989123072213014) (lf 132507057823917) (lf 1116985076229275688)) (node (node (lf 85232590831888008332066826) (lf 87968312459278) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 139100905971869) (lf 17114816699) (lf 7379508369780556333096)) (node (node (lf 86441664369572614550798358) (lf 107762474844186) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 1486246157188874250) (lf 3178765) (lf 9371900862525073948744))) (node (node (node (lf 4630618117) (lf 9126920200) (lf 4630618117) (lf 4630618117)) (node (lf 102266259734690) (lf 882808888440160316) (lf 102266259734690) (lf 102266259734690)) (lf 15504007331) (lf 3162463)) (node (node (lf 1220629) (lf 693631315811188748) (lf 1220629) (lf 1220629)) (lf 8120639541) (lf 70926084202605) (lf 7084261376612771282968)) (node (node (lf 33537051025429) (lf 990895278289027086) (lf 33537051025429) (lf 33537051025429)) (lf 12819325087) (lf 139104664527069) (lf 8855392010868080934952)) (node (node (lf 53328528777241) (lf 738678307201253408) (lf 53328528777241) (lf 53328528777241)) (lf 64327672045589) (lf 3375385) (lf 9372062992111659581512))) (node (node (node (lf 4764803079) (lf 693629115714191368) (lf 4764803079) (lf 4764803079)) (lf 103915460010125) (lf 1099004218327990436) (lf 3342701)) (node (node (lf 7822122132367603810436) (lf 846753700457709580) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12819341499) (lf 8121131109) (lf 8486258964412544385052)) (node (node (lf 88521223397517) (lf 693635713857699860) (lf 88521223397517) (lf 88521223397517)) (lf 1153027620231151800) (lf 70927023841345) (lf 8486403088396713525292)) (node (node (lf 6644080675) (lf 990879885126320160) (lf 6644080675) (lf 6644080675)) (lf 12618104422856248672326) (lf 3195173) (lf 9372063014101892137072))) (node (node (node (lf 7379454317793297612932) (lf 882780298453483528) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 1466515) (lf 8121098281) (lf 3391869)) (node (node (lf 18143619751945) (lf 9932275726) (lf 18143619751945) (lf 18143619751945)) (lf 68723839311917) (lf 991351) (lf 9150666010240467468316)) (node (node (lf 121506572181645) (lf 882786895523250196) (lf 121506572181645) (lf 121506572181645)) (lf 56630687899719) (lf 141304224751809) (lf 900825485033406528)) (node (node (lf 88255274414894044227608580) (lf 90167336026148) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 53332555767837) (lf 3350935) (lf 1112492472388780058)))) (node (node (node (node (lf 1335429) (lf 17180917811) (lf 1335429) (lf 1335429)) (node (lf 11745419399) (lf 17180917830) (lf 11745419399) (lf 11745419399)) (lf 12913288357932669026334) (lf 3293515)) (node (node (lf 88520417976457) (lf 5682263784414951669772) (lf 88520417976457) (lf 88520417976457)) (lf 1515671) (lf 138554573168812) (lf 131951059927136)) (node (node (lf 102815008792731) (lf 990882084149297166) (lf 102815008792731) (lf 102815008792731)) (lf 4362592315) (lf 70926889361469) (lf 9371756729744811786280)) (node (node (lf 87971601793174) (lf 129752707727386) (lf 87971601793174) (lf 87971601793174)) (lf 16174882961) (lf 3293453) (lf 1117002666804510792))) (node (node (node (lf 9463472261) (lf 74774172778504) (lf 9463472261) (lf 9463472261)) (node (lf 12483674274) (lf 107759522070596) (lf 12483674274) (lf 12483674274)) (lf 7315693605) (lf 3318163)) (node (node (lf 46731190542357) (lf 720652913575460876) (lf 46731190542357) (lf 46731190542357)) (lf 3825541145) (lf 17181843692) (lf 864774697781821464)) (node (node (lf 51131384569883) (lf 1062957271447273486) (lf 51131384569883) (lf 51131384569883)) (lf 17114325151) (lf 9335178535360133824700) (lf 1080956277062631464)) (node (node (lf 10625756967207516225564) (lf 120957017227296) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 14832804051) (lf 3195163) (lf 8855473100950141190230))) (node (node (node (lf 10134560903) (lf 738665110377365512) (lf 10134560903) (lf 10134560903)) (lf 1062952877763625100) (lf 135255434215590) (lf 3309935)) (node (node (lf 7822230220957885309060) (lf 882782499087351820) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 12819325083) (lf 7852564565) (lf 9371720694350722990108)) (node (node (lf 103914386186389) (lf 8117288049742616723476) (lf 103914386186389) (lf 103914386186389)) (lf 565315) (lf 70927023743073) (lf 8855473077860397006892)) (node (node (lf 15235063971) (lf 103365099356196) (lf 15235063971) (lf 15235063971)) (lf 16711852233) (lf 3326245) (lf 846751500763291656))) (node (node (node (lf 122891) (lf 882780301137838088) (lf 122891) (lf 122891)) (lf 33538661720085) (lf 7449976939) (lf 3441023)) (node (node (lf 10330428896601853558792) (lf 990873288056143886) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 106115557187757) (lf 2089207) (lf 864777996316704798)) (node (node (lf 8117288054694580748428) (lf 9445615752638705991700) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 12027736550504384708614) (lf 1157564758855909568) (lf 9371846814931498893376)) (node (node (lf 125905424130181) (lf 12617039932) (lf 125905424130181) (lf 125905424130181)) (lf 12839492374438441861148) (lf 3547567) (lf 90167940333604))))) (node (node (node (node (node (lf 155653) (lf 573491) (lf 155653) (lf 155653)) (node (lf 8412490009117514285188) (lf 140750105870396) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 16913244316) (lf 3293509)) (node (node (lf 1206988891270258698) (lf 74774173237256) (lf 1206988891270258698) (lf 1206988891270258698)) (lf 103915996881045) (lf 68726792429613) (lf 711654512695427100)) (node (node (lf 10268876937) (lf 738678302235164686) (lf 10268876937) (lf 10268876937)) (lf 103916399599773) (lf 17249018041) (lf 9371846796239801221150)) (node (node (lf 18144022454287) (lf 9445723839029763080212) (lf 18144022454287) (lf 18144022454287)) (lf 4899512329) (lf 3326211) (lf 8855464081656258527296))) (node (node (node (lf 1089541) (lf 76974940848136) (lf 1089541) (lf 1089541)) (node (lf 101716168319113) (lf 15838576734) (lf 101716168319113) (lf 101716168319113)) (lf 70925010313249) (lf 3539287)) (node (node (lf 1204243) (lf 8117234002149041668108) (lf 1204243) (lf 1204243)) (lf 2023615) (lf 69826438324327) (lf 1135033559599251558)) (node (node (lf 102265051635858) (lf 573454) (lf 102265051635858) (lf 102265051635858)) (lf 8523341871) (lf 139105067180253) (lf 7822320299542938452008)) (node (node (lf 18144022470681) (lf 84668704145434) (lf 18144022470681) (lf 18144022470681)) (lf 14430150867) (lf 3260687) (lf 8855473093253559795784))) (node (node (node (lf 11074117765) (lf 8117233999950018412552) (lf 11074117765) (lf 11074117765)) (node (lf 59927477723149) (lf 107759522267204) (lf 59927477723149) (lf 59927477723149)) (lf 125909316706469) (lf 3342691)) (node (node (lf 83418980840616371454885892) (lf 9395814412) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 12953526441) (lf 2056437) (lf 8855473066865280729112)) (node (node (lf 51129505521677) (lf 7382548494) (lf 51129505521677) (lf 51129505521677)) (lf 96718788228421268288241696) (lf 115457138711704186634616894) (lf 9150620980841263448104)) (node (node (lf 106113677893777) (lf 7231970441589584003104) (lf 106113677893777) (lf 106113677893777)) (lf 16443416773) (lf 3490079) (lf 1135043453861691488))) (node (node (node (lf 9740205143286557491204) (lf 9127575560) (lf 9740205143286557491204) (lf 9740205143286557491204)) (lf 434227) (lf 7584145449) (lf 3252619)) (node (node (lf 10671546515) (lf 1152998479011299340) (lf 10671546515) (lf 10671546515)) (lf 35738222026797) (lf 16712114357) (lf 9371846795140289593372)) (node (node (lf 88521223348365) (lf 120956211920916) (lf 88521223348365) (lf 88521223348365)) (lf 11953868501719538221060) (lf 70926621089857) (lf 8855337974269622157364)) (node (node (lf 55528088969251) (lf 129753378816036) (lf 55528088969251) (lf 55528088969251)) (lf 136353804779672) (lf 3424567) (lf 720657312225951764)))) (node (node (node (node (lf 548871) (lf 974942) (lf 548871) (lf 548871)) (node (lf 3154452519) (lf 129755526299716) (lf 3154452519) (lf 3154452519)) (lf 69825498701915) (lf 3227975)) (node (node (lf 94567664820356) (lf 1062924286232985608) (lf 94567664820356) (lf 94567664820356)) (lf 9002839869819446395028) (lf 13429788191944845590572) (lf 1026907586123563038)) (node (node (lf 6789122479188201341064) (lf 87965628104718) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 139101174472861) (lf 8255266875) (lf 7379472340983537303592)) (node (node (lf 52228882915343) (lf 90170288537626) (lf 52228882915343) (lf 52228882915343)) (lf 1646729) (lf 3211529) (lf 9372062987713613070400))) (node (node (node (lf 4630585349) (lf 630578722004631560) (lf 4630585349) (lf 4630585349)) (node (lf 101166412497032) (lf 140753327095916) (lf 101166412497032) (lf 101166412497032)) (lf 7181475939) (lf 3277149)) (node (node (lf 10403094675) (lf 6936669403027247153164) (lf 10403094675) (lf 10403094675)) (lf 4362543157) (lf 13503584177088541573222) (lf 5829873772398985314328)) (node (node (lf 18143888236557) (lf 901134) (lf 18143888236557) (lf 18143888236557)) (lf 12953575583) (lf 141304224653533) (lf 9150485872852442087464)) (node (node (lf 53328528793625) (lf 7231862355198526914592) (lf 53328528793625) (lf 53328528793625)) (lf 51132995624981) (lf 3195157) (lf 9150666034429723279432))) (node (node (node (lf 13221798021) (lf 84671522357256) (lf 13221798021) (lf 13221798021)) (node (lf 12684992653) (lf 7382745158) (lf 12684992653) (lf 12684992653)) (lf 1099008066820260036) (lf 3244397)) (node (node (lf 117110136316053) (lf 9396142092) (lf 117110136316053) (lf 117110136316053)) (lf 16711622809) (lf 1859795) (lf 8412426952121298173980)) (node (node (lf 51131384569877) (lf 84672327663636) (lf 51131384569877) (lf 51131384569877)) (lf 141300197744801) (lf 140204511772862) (lf 810742497369554988)) (node (node (lf 864779649745617040) (lf 882793494203629600) (lf 864779649745617040) (lf 864779649745617040)) (lf 1761367) (lf 3326241) (lf 9372026978707803340900))) (node (node (node (lf 92919001391241) (lf 7231970428395444469768) (lf 92919001391241) (lf 92919001391241)) (lf 1482931) (lf 8120999977) (lf 3539321)) (node (node (lf 14429642887) (lf 1152998479011495948) (lf 14429642887) (lf 14429642887)) (lf 35738221977629) (lf 16443547861) (lf 1144000075715575836)) (node (node (lf 121506840682637) (lf 140747421515796) (lf 121506840682637) (lf 121506840682637)) (lf 125358554284229) (lf 141304359002361) (lf 864793389479493690)) (node (node (lf 88255274414894044227608610) (lf 882795691616272420) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (lf 6376087579) (lf 3359035) (lf 10335182874)))) (node (node (node (node (lf 77978150488493595035746308) (lf 16577822828) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15503532199) (lf 770118) (lf 15503532199) (lf 15503532199)) (lf 52232909938719) (lf 3195211)) (node (node (lf 1215997189164187654) (lf 76972122292236) (lf 1215997189164187654) (lf 1215997189164187654)) (lf 1515699) (lf 139104127590573) (lf 1035937875122503752)) (node (node (lf 85232590957989897477251082) (lf 11006148622) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (lf 139100905906333) (lf 2072701) (lf 810740298346299432)) (node (node (lf 88521357615255) (lf 10335338522) (lf 88521357615255) (lf 88521357615255)) (lf 1974473) (lf 3195149) (lf 9371909869724328706120))) (node (node (node (lf 2483200005) (lf 74771488423944) (lf 2483200005) (lf 2483200005)) (node (lf 11678351522) (lf 103361475559484) (lf 11678351522) (lf 11678351522)) (lf 126459139874978) (lf 3211615)) (node (node (lf 15944596496403) (lf 9445426597056309575692) (lf 15944596496403) (lf 15944596496403)) (lf 4362543145) (lf 8657969263) (lf 711652310450946072)) (node (node (lf 51129237069845) (lf 103361475477518) (lf 51129237069845) (lf 51129237069845)) (lf 17114325179) (lf 139104664395965) (lf 8486466136592473571368)) (node (node (lf 53330676293661) (lf 103364830920736) (lf 53330676293661) (lf 53330676293661)) (lf 64327135043605) (lf 3408153) (lf 9372081006510169096264))) (node (node (node (lf 1543626759) (lf 693629116787933192) (lf 1543626759) (lf 1543626759)) (lf 130304812884133) (lf 1099008066820014244) (lf 3211631)) (node (node (lf 7822230220957885309074) (lf 8117414146134136815628) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 12685107355) (lf 8121131093) (lf 8855193845887406506012)) (node (node (lf 103914654638235) (lf 9445426601454356086804) (lf 103914654638235) (lf 103914654638235)) (lf 1153027620231151776) (lf 70927023808625) (lf 8855337969871575646252)) (node (node (lf 10699552943005363372067) (lf 87968312770592) (lf 10699552943005363372067) (lf 10699552943005363372067)) (lf 12618104422856248672278) (lf 3227941) (lf 9127223304))) (node (node (node (lf 7379454317793767399558) (lf 8117450172732132589576) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 1482805) (lf 7583899689) (lf 3416479)) (node (node (lf 31338296188949) (lf 846758097832804366) (lf 31338296188949) (lf 31338296188949)) (lf 68723839311901) (lf 1040503) (lf 9372026939125384740892)) (node (node (lf 121508719730837) (lf 8117450179329202356244) (lf 121508719730837) (lf 121508719730837)) (lf 12027736550504451858498) (lf 141303956250817) (lf 8486403099391829803072)) (node (node (lf 99517413531813) (lf 1062939679395774500) (lf 99517413531813) (lf 99517413531813)) (lf 68725987057693) (lf 3375425) (lf 10737836064)))) (node (node (node (node (lf 1204359) (lf 17180917879) (lf 1204359) (lf 1204359)) (node (lf 15503581351) (lf 14764720220) (lf 15503581351) (lf 15503581351)) (lf 12913288357932668993566) (lf 3342667)) (node (node (lf 9731940489) (lf 81373255860236) (lf 9731940489) (lf 9731940489)) (lf 1564851) (lf 138554371768492) (lf 136349106503776)) (node (node (lf 102814874558611) (lf 1062939679260966926) (lf 102814874558611) (lf 102814874558611)) (lf 4362592303) (lf 68727329235005) (lf 7379562412976084877352)) (node (node (lf 104464343359642) (lf 10335666202) (lf 104464343359642) (lf 104464343359642)) (lf 16107765904) (lf 3326221) (lf 1135017065582428232))) (node (node (node (lf 10000343173) (lf 81372987424776) (lf 10000343173) (lf 10000343173)) (node (lf 1417261) (lf 1153029265336877124) (lf 1417261) (lf 1417261)) (lf 6778560549) (lf 3342687)) (node (node (lf 46732801155093) (lf 9445453618654073847820) (lf 46732801155093) (lf 46732801155093)) (lf 12953526453) (lf 1007733) (lf 8486403077401597247512)) (node (node (lf 18143888187405) (lf 107759522054158) (lf 18143888187405) (lf 18143888187405)) (lf 1581121) (lf 2089087) (lf 1116985074618466344)) (node (node (lf 88521357598865) (lf 10738188320) (lf 88521357598865) (lf 88521357598865)) (lf 14295916741) (lf 3244315) (lf 1080989262411497568))) (node (node (node (lf 11208302727) (lf 103363220307976) (lf 11208302727) (lf 11208302727)) (lf 1433647) (lf 16510673062) (lf 3482023)) (node (node (lf 2080579607) (lf 882782500161093644) (lf 2080579607) (lf 2080579607)) (lf 16845856923) (lf 112434676557187076642734132) (lf 810733701276532764)) (node (node (lf 121506572230805) (lf 90169885884436) (lf 121506572230805) (lf 121506572230805)) (lf 581699) (lf 70927023743041) (lf 9371846805035894243374)) (node (node (lf 1368227) (lf 107763145932836) (lf 1368227) (lf 1368227)) (lf 16711852185) (lf 3391797) (lf 16577036300))) (node (node (node (lf 221195) (lf 9445615746041636225032) (lf 221195) (lf 221195)) (lf 64325524299797) (lf 8255283307) (lf 3277185)) (node (node (lf 10330428900450345598984) (lf 1062930883167813646) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 139101174472891) (lf 2023655) (lf 8855301933377975222302)) (node (node (lf 8117414157133615939732) (lf 990873288056553492) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1646665) (lf 3162371) (lf 1080969471202164800)) (node (node (lf 125906229502117) (lf 120958896275516) (lf 125906229502117) (lf 125906229502117)) (lf 12839492372788973043740) (lf 3178821) (lf 12616958003))))) (node (node (node (node (node (lf 286725) (lf 14764703795) (lf 286725) (lf 286725)) (node (lf 8412526040113556504708) (lf 13153910852) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 138553297895580) (lf 3342661)) (node (node (lf 9887652997285959254020) (lf 990866692194926600) (lf 9887652997285959254020) (lf 9887652997285959254020)) (lf 6936804533563976614036) (lf 13429788193594314408036) (lf 1144000076923781148)) (node (node (lf 101715631349897) (lf 10737680398) (lf 101715631349897) (lf 101715631349897)) (lf 139100906021021) (lf 1153058410315284664) (lf 1026907583170740254)) (node (node (lf 52229017165851) (lf 81371243200532) (lf 52229017165851) (lf 52229017165851)) (lf 1646789) (lf 3547567) (lf 8855473088855513284672))) (node (node (node (lf 872488965) (lf 7231754255613330292744) (lf 872488965) (lf 872488965)) (node (lf 101166412513444) (lf 901214) (lf 101166412513444) (lf 101166412513444)) (lf 12987084341976450695200) (lf 3178845)) (node (node (lf 1812111379) (lf 666609718046916620) (lf 1812111379) (lf 1812111379)) (lf 1368215) (lf 61030076833839) (lf 1117024658647875696)) (node (node (lf 102265185853586) (lf 14764703758) (lf 102265185853586) (lf 102265185853586)) (lf 8523341855) (lf 139105067180221) (lf 900812290893873192)) (node (node (lf 35736342749213) (lf 84669777887258) (lf 35736342749213) (lf 35736342749213)) (lf 14430134419) (lf 3293455) (lf 9150620998433449492552))) (node (node (node (lf 13221601413) (lf 666607517949919240) (lf 13221601413) (lf 13221601413)) (node (lf 12684992677) (lf 1153029265337204804) (lf 12684992677) (lf 12684992677)) (lf 134706081079493) (lf 3309929)) (node (node (lf 83418980840616371656237060) (lf 120955675049996) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (lf 16711688377) (lf 2007267) (lf 7084261378811794538524)) (node (node (lf 51131384602653) (lf 1062970465587003406) (lf 51131384602653) (lf 51131384602653)) (lf 11806492703664705601568) (lf 140754603163894) (lf 9371981909726180720680)) (node (node (lf 725166411895472272) (lf 846764695573987360) (lf 725166411895472272) (lf 725166411895472272)) (lf 14295802005) (lf 3178785) (lf 1144050653250650208))) (node (node (node (lf 9740205152082650513412) (lf 129751499767816) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 483379) (lf 8121016393) (lf 3375481)) (node (node (lf 14429642899) (lf 990868891218182156) (lf 14429642899) (lf 14429642899)) (lf 68723839311931) (lf 16980549861) (lf 963856088607408156)) (node (node (lf 103914654638229) (lf 9932881940) (lf 103914654638229) (lf 103914654638229)) (lf 11953940559313576148996) (lf 70926620958785) (lf 9371846808334429126708)) (node (node (lf 29140078370853) (lf 11006754852) (lf 29140078370853) (lf 29140078370853)) (lf 136353670561944) (lf 3473719) (lf 9932529684)))) (node (node (node (node (lf 286739) (lf 2023518) (lf 286739) (lf 286739)) (node (lf 11342766243) (lf 13154238532) (lf 11342766243) (lf 11342766243)) (lf 69825498701911) (lf 3293511)) (node (node (lf 94568470151309) (lf 666609712007069708) (lf 94568470151309) (lf 94568470151309)) (lf 9002857884217955877012) (lf 13429788193594314358828) (lf 900812294115098664)) (node (node (lf 1269787) (lf 990879885126008846) (lf 1269787) (lf 1269787)) (lf 103915996946589) (lf 17114833147) (lf 8486276985408123666472)) (node (node (lf 52228882882575) (lf 738675008666370074) (lf 52228882882575) (lf 52228882882575)) (lf 876611) (lf 3227913) (lf 8486457146985404858440))) (node (node (node (lf 1409392645) (lf 9445363544462503018504) (lf 1409392645) (lf 1409392645)) (node (lf 12550791341) (lf 17180917870) (lf 12550791341) (lf 12550791341)) (lf 106993846205060452603936802) (lf 3293533)) (node (node (lf 10403111059) (lf 693631313126834188) (lf 10403111059) (lf 10403111059)) (lf 3825639465) (lf 1974385) (lf 7084252369413516525592)) (node (node (lf 51129505521691) (lf 17180917774) (lf 51129505521691) (lf 51129505521691)) (lf 17114341567) (lf 141304224653501) (lf 9371846801737359360040)) (node (node (lf 53330676293663) (lf 738678306127511584) (lf 53330676293663) (lf 53330676293663)) (lf 64327672045637) (lf 3227925) (lf 9298239987019668127816))) (node (node (node (lf 1105927) (lf 7231817306008113594376) (lf 1105927) (lf 1105927)) (node (lf 15906349229) (lf 120953661800540) (lf 15906349229) (lf 15906349229)) (lf 1099008066820260004) (lf 3260781)) (node (node (lf 117110136283269) (lf 140746884644876) (lf 117110136283269) (lf 117110136283269)) (lf 1531963) (lf 9224480056518695862450) (lf 9371657643955939688476)) (node (node (lf 51131384569869) (lf 6936669407425293664276) (lf 51131384569869) (lf 51131384569869)) (lf 141300197728417) (lf 2105473) (lf 864785692898099244)) (node (node (lf 864779649611399312) (lf 8707745996286051516448) (lf 864779649611399312) (lf 864779649611399312)) (lf 52232641470535) (lf 3457315) (lf 9150666050922397696102))) (node (node (node (lf 7379382255801213173892) (lf 8117414143935113560072) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1532083) (lf 6778593321) (lf 3187075)) (node (node (lf 1253401) (lf 720657306387382286) (lf 1253401) (lf 1253401)) (lf 68723839311925) (lf 16443547829) (lf 8855473069064303984668)) (node (node (lf 121508719763613) (lf 846758098504220692) (lf 121508719763613) (lf 121508719763613)) (lf 116561655931012) (lf 141304359002305) (lf 9371846811632964010042)) (node (node (lf 88255274378863047984037892) (lf 882795693226885156) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1810525) (lf 3391803) (lf 10335739930)))) (node (node (node (node (lf 1106053) (lf 901171) (lf 1106053) (lf 1106053)) (node (lf 11745419427) (lf 15838576710) (lf 11745419427) (lf 11745419427)) (lf 69825364418591) (lf 3244363)) (node (node (lf 1215997190170861578) (lf 76973196034060) (lf 1215997190170861578) (lf 1215997190170861578)) (lf 1564857) (lf 138554573168868) (lf 1117002668415320136)) (node (node (lf 85232590957988797898440714) (lf 846766893925957646) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 9298023808194401697964) (lf 70926889492573) (lf 8486313014205142695976)) (node (node (lf 105014166282395) (lf 120956614574106) (lf 105014166282395) (lf 105014166282395)) (lf 1646737) (lf 3244301) (lf 1035937872303882312))) (node (node (node (lf 4630683653) (lf 990866690986328072) (lf 4630683653) (lf 4630683653)) (node (lf 12483674284) (lf 990899676335620164) (lf 12483674284) (lf 12483674284)) (lf 1876069) (lf 3244383)) (node (node (lf 46730922074131) (lf 87970325725196) (lf 46730922074131) (lf 46730922074131)) (lf 4362543129) (lf 8657969261) (lf 7379454317788934766616)) (node (node (lf 33537051025421) (lf 990899676335603726) (lf 33537051025421) (lf 33537051025421)) (lf 12819226783) (lf 139104127525053) (lf 8855401018067335692328)) (node (node (lf 53330676293657) (lf 107762877497376) (lf 53330676293657) (lf 53330676293657)) (lf 12544308438262509879316) (lf 3522841) (lf 8855473099850629562452))) (node (node (node (lf 2617368583) (lf 87970057289736) (lf 2617368583) (lf 2617368583)) (lf 130303739076749) (lf 7449927751) (lf 3244399)) (node (node (lf 7822230218758660702340) (lf 882782497476739084) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 16845873339) (lf 8121131061) (lf 9150341751067296202780)) (node (node (lf 121506840682651) (lf 87970862596116) (lf 121506840682651) (lf 121506840682651)) (lf 1153027620231119008) (lf 70927023808609) (lf 9371846803936382615596)) (node (node (lf 11208532131) (lf 990879886334459936) (lf 11208532131) (lf 11208532131)) (lf 135254360342678) (lf 3260709) (lf 9127780360))) (node (node (node (lf 7379454317793767399556) (lf 882780300064096264) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 33538930286629) (lf 8120770601) (lf 3359103)) (node (node (lf 31337759285257) (lf 882786895388639246) (lf 31337759285257) (lf 31337759285257)) (lf 68723570810925) (lf 974935) (lf 8412490003615593103390)) (node (node (lf 121508719730829) (lf 882786897133862932) (lf 121508719730829) (lf 121508719730829)) (lf 12027664485213765386246) (lf 1157564759124410560) (lf 8855337980866691924032)) (node (node (lf 125905692598437) (lf 1153011673151160356) (lf 125905692598437) (lf 125905692598437)) (lf 12839492374438441861204) (lf 3408193) (lf 10738393120)))) (node (node (node (node (lf 1335431) (lf 990895278289027123) (lf 1335431) (lf 1335431)) (node (lf 1384489) (lf 129757136912476) (lf 1384489) (lf 1384489)) (lf 70925010329693) (lf 3342675)) (node (node (lf 10805715085) (lf 6936642381429482881036) (lf 10805715085) (lf 10805715085)) (lf 1466535) (lf 69826572574827) (lf 139647641436256)) (node (node (lf 837756402579759250) (lf 90167335747598) (lf 837756402579759250) (lf 837756402579759250)) (lf 4362592287) (lf 68726792364093) (lf 864783493874843688)) (node (node (lf 104464343359638) (lf 140747824168986) (lf 104464343359638) (lf 104464343359638)) (lf 1728595) (lf 3162383) (lf 1144024264971386952))) (node (node (node (lf 11074084997) (lf 6936642379230459625480) (lf 11074084997) (lf 11074084997)) (node (lf 33538124849165) (lf 990899676470018116) (lf 33538124849165) (lf 33538124849165)) (lf 59930162274341) (lf 3375457)) (node (node (lf 83417800140907063963435012) (lf 90169349013516) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 12416622761) (lf 958515) (lf 8855337958876459368472)) (node (node (lf 33537319477269) (lf 1153029265336860686) (lf 33537319477269) (lf 33537319477269)) (lf 35738222010401) (lf 70927023726687) (lf 1134999473396383784)) (node (node (lf 106113677910161) (lf 129753110380576) (lf 106113677910161) (lf 106113677910161)) (lf 14832804037) (lf 3277083) (lf 1080990361923141728))) (node (node (node (lf 1122313) (lf 107761266884616) (lf 1122313) (lf 1122313)) (lf 61026049777679) (lf 6913040425) (lf 3359091)) (node (node (lf 5838675991) (lf 9445615748240659480588) (lf 5838675991) (lf 5838675991)) (lf 9224227824150620029082) (lf 16980582645) (lf 864776896805077020)) (node (node (lf 103914386186381) (lf 103364025614356) (lf 103914386186381) (lf 103914386186381)) (lf 811075) (lf 70927023611969) (lf 837768493180338228)) (node (node (lf 1859747) (lf 11006427172) (lf 1859747) (lf 1859747)) (lf 136353804878024) (lf 3522869) (lf 135800423710734))) (node (node (node (lf 1155085) (lf 990866690986786824) (lf 1155085) (lf 1155085)) (lf 93091568025198314593337380) (lf 1941613) (lf 3309953)) (node (node (lf 10268893321) (lf 81371242594318) (lf 10268893321) (lf 10268893321)) (lf 103916399665325) (lf 2023639) (lf 9371810767442782191646)) (node (node (lf 8117414155484147122316) (lf 81370169262100) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 4899528773) (lf 3227907) (lf 1116998268757999680)) (node (node (lf 125906229436549) (lf 12617236540) (lf 125906229436549) (lf 125906229436549)) (lf 12839492374438441811996) (lf 3195205) (lf 12617932860))))) (node (node (node (node (node (lf 155655) (lf 16577691740) (lf 155655) (lf 155655)) (node (lf 8412526040113757855876) (lf 120959433146436) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 138553297895580) (lf 3162439)) (node (node (lf 95118293082253) (lf 1062924286098653192) (lf 95118293082253) (lf 95118293082253)) (lf 9002857885867424759972) (lf 13429734148749317144620) (lf 900806796556959774)) (node (node (lf 10805780617) (lf 846764694902669326) (lf 10805780617) (lf 10805780617)) (lf 139101174472885) (lf 8523849851) (lf 1080950779504492574)) (node (node (lf 18144022421519) (lf 87971265249306) (lf 18144022421519) (lf 18144022421519)) (lf 13490495625) (lf 3383707) (lf 9150666030031676768320))) (node (node (node (lf 1409359877) (lf 630578719320277000) (lf 1409359877) (lf 1409359877)) (node (lf 92919873962120) (lf 17180917854) (lf 92919873962120) (lf 92919873962120)) (lf 1585337444088922144) (lf 3195229)) (node (node (lf 5570207763) (lf 9445399575458545303564) (lf 5570207763) (lf 5570207763)) (lf 2023591) (lf 69826438324271) (lf 1144046256412147824)) (node (node (lf 1286173) (lf 770062) (lf 1286173) (lf 1286173)) (lf 12953575611) (lf 139105067049149) (lf 8486403086197690269736)) (node (node (lf 53328528793629) (lf 84669778083866) (lf 53328528793629) (lf 53328528793629)) (lf 117661972979858) (lf 3326223) (lf 9298194951023394340936))) (node (node (node (lf 11074183301) (lf 8707529810309797806088) (lf 11074183301) (lf 11074183301)) (node (lf 11611185293) (lf 120952588042310) (lf 11611185293) (lf 11611185293)) (lf 134706081079461) (lf 3178861)) (node (node (lf 117110136283283) (lf 9396011020) (lf 117110136283283) (lf 117110136283283)) (lf 12416524441) (lf 2007251) (lf 7895918118056491204636)) (node (node (lf 33537050976269) (lf 120953661784078) (lf 33537050976269) (lf 33537050976269)) (lf 11806492703664705568800) (lf 1153061709118619838) (lf 9150666016837537234984)) (node (node (lf 864779649745649816) (lf 882793492593016864) (lf 864779649745649816) (lf 864779649745649816)) (lf 121510330671253) (lf 3211553) (lf 1144052852273938528))) (node (node (node (lf 92919001325703) (lf 9127706632) (lf 92919001325703) (lf 92919001325703)) (lf 417827) (lf 8121016361) (lf 3408249)) (node (node (lf 10671546503) (lf 9445723834631716569100) (lf 10671546503) (lf 10671546503)) (lf 68723570860085) (lf 16980549845) (lf 9371909845535072895004)) (node (node (lf 121506840682645) (lf 129752305074196) (lf 121506840682645) (lf 121506840682645)) (lf 97926681115941660810297348) (lf 70926084087873) (lf 1135006070466150452)) (node (node (lf 55528357437477) (lf 140748495257636) (lf 55528357437477) (lf 55528357437477)) (lf 6376104027) (lf 3506487) (lf 9933086740)))) (node (node (node (node (lf 548883) (lf 15838576691) (lf 548883) (lf 548883)) (node (lf 11745435815) (lf 140750642741316) (lf 11745435815) (lf 11745435815)) (lf 53332690001951) (lf 3342663)) (node (node (lf 94568470126724) (lf 9395355660) (lf 94568470126724) (lf 94568470126724)) (lf 516153) (lf 139104396091621) (lf 1035920282936459304)) (node (node (lf 32437673615379) (lf 1062937480237678606) (lf 32437673615379) (lf 32437673615379)) (lf 139100905971885) (lf 16980598971) (lf 8855211866882985787432)) (node (node (lf 52231030431759) (lf 103364428267546) (lf 52231030431759) (lf 52231030431759)) (lf 876635) (lf 3326217) (lf 8855392028460266979400))) (node (node (node (lf 2483134469) (lf 666607512983814152) (lf 2483134469) (lf 2483134469)) (node (lf 12550774947) (lf 882808885755805756) (lf 12550774947) (lf 12550774947)) (lf 15504023779) (lf 3342685)) (node (node (lf 14161240211) (lf 8117261023746805940236) (lf 14161240211) (lf 14161240211)) (lf 3825639449) (lf 7584211053) (lf 702645111196188696)) (node (node (lf 15944730714125) (lf 103358791122958) (lf 15944730714125) (lf 15944730714125)) (lf 12819325103) (lf 141304224522429) (lf 8486457129393218813992)) (node (node (lf 35736342732825) (lf 8707601881097975398432) (lf 35736342732825) (lf 35736342732825)) (lf 51132995510293) (lf 3277077) (lf 9372026963314640552008))) (node (node (node (lf 1006706695) (lf 693629114103578632) (lf 1006706695) (lf 1006706695)) (node (lf 15906218125) (lf 129749754937438) (lf 15906218125) (lf 15906218125)) (lf 1062975421309026468) (lf 3309933)) (node (node (lf 6641530511650192507012) (lf 7231970430594467725324) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 11585104751533025091634) (lf 8389599349) (lf 7379454319987958022172)) (node (node (lf 88521223397525) (lf 8117261028144852451348) (lf 88521223397525) (lf 88521223397525)) (lf 141300197695649) (lf 70927023841401) (lf 8412616112101741101100)) (node (node (lf 2617548835) (lf 882793495277371424) (lf 2617548835) (lf 2617548835)) (lf 52232641372183) (lf 3178789) (lf 9372026979807314968678))) (node (node (node (lf 7379454313395251101828) (lf 846751504118808584) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1466531) (lf 8121098313) (lf 3219847)) (node (node (lf 13745439023113) (lf 738671705165299726) (lf 13745439023113) (lf 13745439023113)) (lf 35738221912093) (lf 16443416757) (lf 9150620974244193681436)) (node (node (lf 103914386137229) (lf 8117414150532183326740) (lf 103914386137229) (lf 103914386137229)) (lf 125357748953220) (lf 141304224751857) (lf 1135009369001033786)) (node (node (lf 88255274414894044026257412) (lf 882795694300626980) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 68725718605909) (lf 3309885) (lf 846775146571595802)))) (node (node (node (node (lf 1204357) (lf 974958) (lf 1204357) (lf 1204357)) (node (lf 15503515811) (lf 901190) (lf 15503515811) (lf 15503515811)) (lf 12913153249393756520478) (lf 3260747)) (node (node (lf 9961448981879698046982) (lf 1152998479010840588) (lf 9961448981879698046982) (lf 9961448981879698046982)) (lf 1515687) (lf 131957302001836) (lf 1144024266179592264)) (node (node (lf 85232590957989897410068490) (lf 882795691481792526) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 1564735) (lf 70926889492541) (lf 8855247895680004816936)) (node (node (lf 855771900802187414) (lf 10335535130) (lf 855771900802187414) (lf 855771900802187414)) (lf 1974417) (lf 3260685) (lf 1080973869248675912))) (node (node (node (lf 4630814725) (lf 74773099036680) (lf 4630814725) (lf 4630814725)) (node (lf 12483657890) (lf 107758448328772) (lf 12483657890) (lf 12483657890)) (lf 7315693637) (lf 3277151)) (node (node (lf 29139004497941) (lf 7231844329804901122060) (lf 29139004497941) (lf 29139004497941)) (lf 8120705081) (lf 17248952557) (lf 8855193843688383250456)) (node (node (lf 51129237069837) (lf 107758448312334) (lf 51129237069837) (lf 51129237069837)) (lf 17114325167) (lf 9445872513900345131228) (lf 1035920280117837864)) (node (node (lf 10625756950164884652056) (lf 10737991712) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 12544308434414017740820) (lf 3162395) (lf 1080981565830070358))) (node (node (node (lf 4764852231) (lf 90169080578056) (lf 4764852231) (lf 4764852231)) (lf 130304812884109) (lf 16510673122) (lf 3285391)) (node (node (lf 7822230220957683957892) (lf 8117450174931155845132) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 138001394393243) (lf 8389566549) (lf 774704904257503260)) (node (node (lf 86322065875085) (lf 7231844334202947633172) (lf 86322065875085) (lf 86322065875085)) (lf 1153027620096901280) (lf 70927023808577) (lf 1135001672419639340)) (node (node (lf 1351843) (lf 87968312967200) (lf 1351843) (lf 1351843)) (lf 16711868617) (lf 3309861) (lf 16577003528))) (node (node (node (lf 106507) (lf 8707745983091911983112) (lf 106507) (lf 106507)) (lf 64325255864341) (lf 13282160192310947151912) (lf 3383707)) (node (node (lf 10330428900450345598996) (lf 81368558239758) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 95509714816837451367415836) (lf 2040055) (lf 810734800788160542)) (node (node (lf 6936696433977169445004) (lf 882786898207604756) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 12027736542807803314182) (lf 1157564759124345024) (lf 9150485886046581620800)) (node (node (lf 125906229469349) (lf 107764756545596) (lf 125906229469349) (lf 125906229469349)) (lf 12839366271999406669852) (lf 3522881) (lf 16577200160)))) (node (node (node (node (lf 1335443) (lf 103360401735731) (lf 1335443) (lf 1335443)) (node (lf 2751766537) (lf 14764851292) (lf 2751766537) (lf 2751766537)) (lf 53332690051105) (lf 3375445)) (node (node (lf 10805715081) (lf 7231790286609372577804) (lf 10805715081) (lf 10805715081)) (lf 1564839) (lf 62129856929839) (lf 1080990364070707302)) (node (node (lf 86871888846994) (lf 12616957966) (lf 86871888846994) (lf 86871888846994)) (lf 8523358271) (lf 114852675792889672658288700) (lf 8486367057400671240232)) (node (node (lf 104464276209814) (lf 7231970438291049119770) (lf 104464276209814) (lf 104464276209814)) (lf 5839167571) (lf 3211535) (lf 8855464086054305038408))) (node (node (node (lf 13221568645) (lf 7231790284410349322248) (lf 13221568645) (lf 13221568645)) (node (lf 59927477723173) (lf 990899677543759940) (lf 59927477723173) (lf 59927477723173)) (lf 130307497681093) (lf 3514795)) (node (node (lf 83418980732527781374738436) (lf 103363488743436) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 12416622745) (lf 1007699) (lf 9371846792941266337816)) (node (node (lf 51129505521685) (lf 120952453644302) (lf 51129505521685) (lf 51129505521685)) (lf 70922862567457) (lf 69827243663455) (lf 1144006672785342504)) (node (node (lf 88521223381137) (lf 10738319392) (lf 88521223381137) (lf 88521223381137)) (lf 16443482325) (lf 3293467) (lf 1117024657037197408))) (node (node (node (lf 40134926082057) (lf 9127378952) (lf 40134926082057) (lf 40134926082057)) (lf 61027123585039) (lf 8121098343) (lf 3391859)) (node (node (lf 10671562903) (lf 76972122750988) (lf 10671562903) (lf 10671562903)) (lf 1548349) (lf 16712114405) (lf 8855337961075482624028)) (node (node (lf 121506572230797) (lf 107762072190996) (lf 121506572230797) (lf 121506572230797)) (lf 1613893) (lf 70926889590849) (lf 864790090944610356)) (node (node (lf 1351717) (lf 120957285662756) (lf 1351717) (lf 1351717)) (lf 117661972889752) (lf 3359031) (lf 417806))) (node (node (node (lf 1206980094170578948) (lf 74773099495432) (lf 1206980094170578948) (lf 1206980094170578948)) (lf 93091568025198314593337364) (lf 68726792478821) (lf 86867861594142)) (node (node (lf 88520954912905) (lf 10334978062) (lf 88520954912905) (lf 88520954912905)) (lf 103916399665309) (lf 2039929) (lf 8486403080700132130846)) (node (node (lf 8117414157133615890572) (lf 81371243003924) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 40136939708425) (lf 3252619) (lf 1135012667535917120)) (node (node (lf 6641602578041397330052) (lf 129754989428796) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 16913244372) (lf 3227973) (lf 12617441340))))))
set_option maxRecDepth 524288 in
private def p18545 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe82339c14f151d17d62f685f48ce30f9c30d45e187d2044a1e6c149005a02121d5c14f0bc10e861d78368814f0eac1e680a7074119be52e83e90cde04422e6c5cd0cf119be00785e28cdb029408a466988aa0dda331c02500fd198655780968cb7013c0484657809e024a2f0c0ab01a1074e0e985e08c8b062c27a8643800e024231cc3590c8918c603b8aa68c3b01ec55545f980ee2afa2bfc0310afd038627e80e08a870d6457444f580f62aca1b1c35906c50d9e1ac836686d30d641b4436186b20d821b2c35906c90f4627a83d087a713d41e9450189e21402279c4f30a851506279854086f30d6c1bc411780f6045a08ac07b0229044e03d811286e70d6c1b9437786b60dda088c07b0221025603c809484fb098c13e409780f2025a048c07901210dd61ad83748be30c64528407f80ee01fa041c0770105021603b80848b6b17e42da45cd8cd21732009c5f1002517662f885d88b8317c42e045a78be2169a2f3c66f0bcd174633785d083a7196c0e946198ce619c22f6c6730bd9136e31c84da8c2f18e433e45ef8c7217ba30ac6570cf515f6331857c8c17198c30545e38cda178a2bdc66d0af5184e336863089b7198426d442d8c8610b21d0c61d07410e4630b83908c2318541c845e78c260e422f2c6190721178e30883908523179c14845e18bca0a422e6c5e30521160e2f0829083a717340e940138b06004a2bec57d002515ee2bd801296070d641c1843700562c0a531c07914c52c6601f836e8a8f13e42a34a7f89f629fa115c4fb045529ee1c18a7a8a8b13e42a2454b89f2152a2a4c4f90a910a26135828888af13ec22b445989f611621eac4fd07a92a762b78a9c962f09242d74b158752100231bc6570c6d08be00f822f02452c4e2fe858a8cb318e432c4b11807e0ef4587c38906d92c3602382029617143c11b4b0980f2162c2cf8063012203b40c081c4960f01645834aff81322bfa583c05b05512c1628983fe96070d94580c64b090d2bfe0b58afd8072022257dc3a915f5163e2f8858e95f70f2c07683de80eb055408f40738476096c119401580e6005403a4af9877a012c1b6465f8a3a0fe2260c0511599081e14884c10cbe1782100c2070032080257bc34f091517a614885f90bd116e633785b895eb007c06a4af38b16164e337859295e3012c1b7462b8c56195c30042dd84da0cc416e4aef84da0b72576c10703952bae0eb82368c7f01040ab80ab01ad170e31f85c295d300c421b857e8b5719bc2d54ae7818616b633185ac8b6f16dc33685c48b9717c42e54621806218840404ae5859a08e2327c03f07120dba310c5990c72193c53c45b38b661882571c1dd04712b5e0218ad695c3091c2d74adf83ae07fa56ec41d07f10d2e1a581ca81ff03fc0364adb802e048a542c24715092b4e02181d715a5166e2f8859a95b30ef42004ad7848e023a2e4c6570b91189e337862695ab0f042004ad3848e07fa568c16b01112b3e012808093e710dc21d89f28c8b19141b24acd804a0192565c2d302412aae0958ac1014a2aaa2dec6570b792b2601f8070958f2b0c040434f957a18b21a5c34b069e0aa2562c27104de0082561ca5909112a9e0188aa6878f01241e3836c958301dc016813b00fd2afe016808514b2121a55ec6390c9d2aee13580c9057e0a222cec0630b3a19b42c44ab9916a04dc4dc4ab785320a540cf461b8c360e422c6c6630b191926337864889c313842824ab58286265233bc5f30ceb19dc33a4a9995320d02282c4f705921412559c3eb03160442558caa501012abe2cf85fd8cde17f2556c53508052aae0888aa994ba1642553c07f06c62a962cd85f10c092a8e30586630b412a86081806c8bd719dc2f54951914a04ac4a84a9f89ee141226ec4f709b90d561dc84cc86570cac1aa4a9d89ee0b2426e45dd829622ba2c2c5850bb909fe131827e94fb13e42868544851b13ec53e419b84d60a320ccc1990542066a54dc5930cde171a29bc44b099214da4a6c94d026e25ba2fbc5850bed197627b84e3058214122d9c6730b65161e2c3865d09812a662fa85db8ce6176a2efc0f70b630a442ef85b089bb1374282428784d60a1a145c26b05152a5e0818070952b1424167c265059d151e28685468b5f075c11944538cae16ba142c26b0509113e272853909921132218c31b068e0a442ef85f2842f13ec10b843108b10d5e22784c508a50d4e1ab829506a52a4e3c087c10ac61f12548c167078e1002547c0ab023d2a360b58a8b808a02220b1c1631513010404446458c0611dc2c0c5810c892a1e12a8a858086022a325c64b0bff198c2ff4a83808205c40444a81808a0dba22dc04501150b0e16182c7039508ae109845a844f089c14b822a94ff086c53ec42f08b129b61c08a6c94f70d6421b802b06c915fe04085950afe17fc1b24a79886e121a53bc59714eb195c3154a7386b210f401b836494e300a410f806494df180c2ebc6390bad295e0178a57010301dc0404a6d80a20192535c01914d3093c045409380f2024a533c06f00da0b1c112465f8ce6197a303c66d0c0d177e33b85de94cb03c40db4a6380ae024a530c59114bf19b42ce4a5d8cda16da52dc5b90cde167a52cc64f0c72166252bc1ed0ba7165433185d294ab0c6413282e3059d294e18e81ad068d03861ea80e107c9294615582e10681) (ReplayFast.packedGroup 6 0x22a635c251011d299609f8a6498d30afc1424c3780ae19a20c3c6570416013c048802500c6036c1908c3680a7014c0c3809098cf040c00a4bdb97b6018a3bbc55d0eed2de60148b7898cb0e2c00a4c63885e115a630c63b0b4e0242118c231003e048a62fc3e90306044a62ec03901152e9e0288381174e29b20c9c15f15f902b60568193023d316e14181fe98b329dc0414c57888e11042664ac38a3a11e45614c5585a608d2629c53502da100a576c09f15d931461248aea989f095c0464c4d87d204b40884c4b80722c3a624c145083e0f9c32f4c478072092c0454c4580620d8a566c383009e2b32621c1d705a608da620c05106ed2c560938b14987f0d8c31583f4987b02745424b2f87f22cbc3174c3b815e0e9a157caa900fd03de15780f685630ac42804c3982be1002035c06b058e042a61bc2b90bbd30d609a864487bb0e2c08183e481c303841ee4c3380a20dfc0314af5803e006406a4205808e2bd41024c3182562faa593c037164d30be05284f4985b062c32d4c2b828e01fa614c23d010924e60b5808c922f05cc06944d389a614023d2c3390a911cae3958917086e246a395c43b087224e2393c7a50e56117c3934c27809e2f6c0324c2181963082612c03101011676027859d0125308e29784068c8b297452f864494df0d9453781f096e700c45b940e581ca008234ac4670d293086277828a983f090c12089d88ceb27fc11e89e28c7b19d431e4431841610c260ec057012d1bb623386ec8f4b11c423187a48e87118423784730e85306e0188ab106c5306602b804f10bd305e0278064982b04d40414c13808e033a2bfc3590afd304644785431241303e52d84f49567013c5598590981b05941a681c69817190c0884099807202640364c0982922fc453b83f6980f17f459e4c0580ae0dda073c0e701be01b216ec50f05b9300e0188bdc980314f420c4ac3958602125ffc05706e92ff628e83fa95d30fa45744bfb8c560fea5fcc5c10c5d2fde1b18bf58c560fda5f9c01f046d2fc6016814900fd2fbe028837497db04dc5f5c03100fd11fe1ac8031075e052403f85910b2a165c2f185ff14ea11fc1b445a981e204a405280bf0b52297c5ce464181560b4c09145b584361162213c20f044903ee07d84270b6a1902562c021158a08541544541864615025f4c16b08012f3e0178439179d2aee274850f15de0a541978b17050d0c7618e834286230c4455d40f7817603da16ec11905b92b761f38adc978f01e40c583eb178e02425eac02f048202022c0c35b17a911de23b85810c192f9e19c854a975b2eb45474be582aa10025f1c25b14c52f860208171011d2dc60138b7097bf00945eec14300fd2f6e559858897b315f42ca4bd78bb219425eac66908f218425e9c051169300945a44bd18a560ffa5e7c48714b202025e6c3e90bcd2cde0528b36979700b40404bc983120252038c01b00e12f1e2d3861a955f2abc1b24bb989da2ee25e2c50f15dd2f0e59483648bcb2af42f24bc1806e10f41b44bbf80ae0242308c60b0c21120624083f8977b05c456a4bbb854a06725dcc1fb050d2ed65da8362976f0ebc59e8bb58c562cca5d9c09704b608d25d8c6010c0a114c2c780bf000e018a009c0130c0a0d925d7c0a517212eb61988122967b00d459e44458312107c5c6443f887e11142664ba980a2009c1c08ba8975729d41c84ba996e22e9e2c48ba58c0e19a25d1cb33170a169c3174ba1804e013c5b88589173f297c5c34b9d8306196a07ec10901fa0aa233dc3e91722107c52e867a973713942264b99857e0a225b0cb6101092e5e08c82389627075c5894b33883e2cca5cac58b0b26198a5c9c5950bfe29ea5c8c18507d604425a4c13b16922dc25c7c3e903062aac0884b8d970a06de0db8b8b8b92168a5c4ca5f17092a5e01d8a96970f060c0484b85831202425c1c0ab00762e061e0810301a12dfe1be8b7496fb015c0c1812b16f70244530807e96f3087c5364b77809e018a5bac031086e2dce5b0807e96e303c40314aa386ee2a8c0484b6f846608dc1078b6d865e09825b5c2550086023a5b4c24f011d2a9655283a096cf16b42dd4b6583ba10ca5b1c18b01290dce22a837296c32a941b24b5f8b3e164c0404b5d89da066a5adc0a5025e13d25acc1ff0406111c1444b5785b6048a5aac38315992d4e58f809296a311245784b0d961a0a225a7cb1f14c503665518a6281a7036400b80d2962709241014acd804a087c5938b1315992d2e223844116952d360238203003e03425a5c4030802148c1aa4b4995e601fa5a3c149075e18c2592c59f0b42164c2fe858d164a2b3a5a2c18b01212d0e164822496830df459fc43b06c92cf61d7836296771644042451194c20212199c3330a22152a59cc5bd07212cde1f5861b0b82044259ac3bb0786133208ac3e902292cce1f383f696631814597c59b00fd2cb62c8807e96570dd45948362964310ec1be8b209653181c2fd4b2788760e0c1b24b2580620dfc2608b2383ce0d92590c36508aa17ec3038376963f096c58b4b1d865e2bba58dc6090b2601fa33cc0350cf12ba6052813302212afe15480e381c6039c0104ab394be0242555c5bd0b460242553c59f0bfa29ea528c3af006a16ec52e85ff0c4a0e8423fc47f07f519f600d806c878b0f141b6467b8c4a0fda33cc4870c96)) (q (ReplayFast.packedGroup 6 0x2c2e28283e481b72c2c5a040918572013c32b80910416036a67fc143029a241a2efc51915b9036e06d83210bbd33f60ed823899f7060c6264cf9827605044794c678716319a085c0df021533de136826f04710aee23c8437095e0aea67ac01d003201b2679c39114ea0fea678c07707d62ce45ad4cef860208da676c513080509a60b3826899d711e4257848497b7013c5ed4c5b8506316a668c147029a260a665c10102ce0f04668826898b7332c62d4ce9828e021227cc4f709f215e2310c479095e1882673c479095e2c0a218c14d0861339621e848a99c7164c2fe8b1486ab0efc1aa415985060562657c41f195d308e0b9840697fb05cc6114a7988f212bc53c4639886e18e23ecc031086e1f6231cc031095e0df431c463d82aa0482279c3af07ce2ff2134c3c1080d034e0808167080e071c13480d281a304041e080d089830dfc26040b5816a018a157c12b055e13ca2bfc43706fa15fa279c12b17211096279863d08493386081863e99bf040c1e083e499bb05b42034bf98bf629ea574ccdb17f22ba21a7c34f0919336e1f483af02660fda66cc84b15b6216a66bca1108aa287a181c5130752101a068c16701a10be611c823304b20be418181cc8adb15b42a34cd586520d42669c4f707c5334664580d2999f192c2454ccd88f2324a665c01f1825332623c85e2998f11e42f34bb1805603c459e83af027e2ec2656c32d0a9118fe1e0863e967f06141f58418964f2c9c2c541d983b210ca05ac0b50af52c9e2fe8b26966f01ec59b428583e60af41868284855300dc59f422384460884154491783ae245a644c4550f45317e63187a2922f091462d463f8506245a202c63f02ae2f846448404988f00340614c4382be2b5a615c6251891308655e848a982b01ec1f58b39175d2b6e12582d302ba2b6c0474bf5827e2fd20acc0ab02b2304a5fac3af16652e0603d8b808897112c27681fe97b3108c5e7c33f03712e3e1d78bf5167921461f483e710a12e0e0a18b3297030fac2f147df8b2a16342c88607195a1302009c0130fbd2d8e0eb8b40968f058420140d781560564023828301ad2d0611b8b1d0465047600f811c9643130c2648450961b1154580c4b30a7a1f3a561c4b30a7a1a9a218c24315850ace1598430957704b45c7466f80f619ba528c241179d207e01b8b208cf704b433d481d871e2942053c35b014d20160968c5e900700d461545a9804e16a23a1c24318291c9e3a187268fd300dc5a0442d86b22d1a1aec35d08590e8601a83a085a3093416847e5848a310a188c09b188d0c1e1808aba85772c041b24269860e0aea133c04506d9045e15f8c2080e713a41884013900601cc08b824d0a6a126c21a803106b201e4134826700ae004a3ecc37d06c9045e08b880284032c34100407380e620122bec37d0cd1045e3fd811700620d6403c826904ce015c2bd857d17b216442d08127028e020453180910fca08f412d8181151e2c5c3f4426582b62e0a08bc07300620d6403c826904ca099c6638127025e04d43f2881d103e062c1f581170b7616f42be85970b46013c3ec803b01022d8c11d825b0466007c5c04cc780f20d646634cc582aa100a3f9c1951595105e194826084c714d424d411587ce105a039c81506b201e440483e7198a098c08a838b0fe600c41ac807904d2099c00e804d0af615f42c885a1010201cc0494cc797b2015c401426384c61f92662cc03083e06242c88a5f0c26178c04a8bf3894e1062573c2d317e604723f5c49f01250456018835900f209a413387d3009e15f4131811517b21684093814d012206043f287eb15ce1fea600c41d18012aa60a7819510da0c9c0e347f38fe603fe04f80fe822b04dc5f68aa904d2099408a4bd984d2099c0188bd917d5004e1be801298f300b403f4ae7815631e2131c03104d2098c5f883af15cd316e0238c5a954b00c45528bf095cf05245738594962b311458a8bea8c630d643184cc3896e1262660c15b151d2ede09f8bb685a30b4411a4cbf883e0f9c6044cbd86fa2dca07fc03b01fd18e622a86389977016465cc3d507c532de1278c5c95fb026c57e4cb5849e24e2659c25b0cad2c260278b089963013c5c24caf87ce0fe25c9cb93180532b622e8c40880b2f840b88041015618fc068840509d20afc1238286975f04a45d74cab870a2a02654c43515e1329e22a8692994b0d6c649458187021602651c43506d50f160aa8ad8809301241c283c499430f9c1fd4c9f8752302264ec09d1271326e021808899330dfc5ff4c97808a0ef41b64c618312107c1f38c60992b01040474c9387ce178a648c3810cd1323e23c84af090d2e360c48b8c90db02ac08e451f8292051c43645098a12147a5ccc4ef01962e6233bc67709e532361e083fe85770aec645c4e9050d0ac626a82b0866f0cdc2a446639566198a2e9c5d303dd2e56012804f172a0192271c2bd09da07dc14542c18582138c1434c89861e1012643c52d0931321629a849898bb026c62e4c8387820f7a550c03b1541086e10d826089bf137c2824c6198c2105a640c5a70c7531fe184835298fb050c0414c7b82ea31aa299c53309992b2e0b08aca98f30b4c08e464182b2190263bc157151131d611d808e98e70274638c24b011931ae0218c6a98df0104125808e811302740444c6d813a058a128c04304a2) (ReplayFast.packedGroup 6 0x28841338a2707520aa433d899c855302245078d4d14420aa41c28a2713822a0421a826707522a2c093845b047601140ae8a03150a279c019827909e603b4078886900da0054496804d043a07c45c485ce89e700cc13c80c50b5a18a46248c8a8553270415484f310d203c4510892d009e34cc51344f394420224507803f070e026c1b688cd125a0ea46958a268553022450784f3055202246a68a0e965302245888a0e89e72c4443442a980ba0282044cbf710d20e0c04440b397a62ca41b3408989e6288405988cd17ee21a44968035055226745d089c102d60274044808d0086279c58485fd14e6322a154c0b3119a2fdc1548868816724b4059899d025e2fac2c88645144d02ce03e8d6509e6288405983a917c9336e2fe8b08816713cc5108bf710d2336c496804f00f200d41ac8383188a18c460d8ce30bf6051c059858b0af6280c60b81e10fca279a66dc4f314422fdc434892d009e00d41c1806380c6338c2c540bf814a04c405f4bf7944e336c5fb8a5d125a3434617899c9a1b13cc510838b1a96359404f8155020e2f941cd8403015a00541dc8d4699b713cc510812715fa23346b28147025e027c501899d168e0e2c08381cd0cfa34325fbc4f3144217ec5fb812715fa23340a3812f1406267450c8d0f19b52fde2fd84f314422fdc4ce8d4b119a35945f28a1907520df46224bf7814a2fdc6914cdb8fb228aa5fbc5bb0c16286449680570afa28b2279c035075e289c6b388cd17ee00e404d8afd024e336c6ac8169133a280c0528d690b7629742d68625018613cc13c8a2b150e279a6b4c0a51a4713d44964cdb944e27046918bb697ef289c6b388cd10d20f9c1d7803506b235ac59e85fb0c0229d46b68cdb1ad22fda6b6c60714be24b403c8c190bc628b450c837506ee129420780969ad70dfc50c4d698296267456d8a0288ff01dc1f3847e9acf348c2164d6593822334513813b006a01fc2c88a5f125a2e1402b8a189a870ebc65f4d2386fa28625b1ca03047608f46a189e70a462d8a65dc01f024903f600a806f00b603f226fc09f007e0db41dd8107002a351426f8cba992b095c64a4c8b849e28aa593cb27182d0aa664589e7043e0aa2645c38315ae055c0af815112d628845d889c0855300ac1c18d2319160aa41b189e716d6055c0af896b075e2882691c02b070628ac53d8c8b925a348c302456b857a322a1a4c1f305810d162b58a7c851f0d2414783449ac70b6c11c4d618cea22fa6afc0f116ed34ee2ab8d3a8c1b0df43064d5d86b62e02069c3c101a52b9e1268ae6814f0f9c0534bad81562eb26adc38515f135660a8808895372a6c5f54d5780f2297c2f1800b170933261ad8cc88cdf04dc0c1866f0b222f74000800315752c8e015858d0bfe2c8c60b4d5581b6126a226c4cb089912461cd84911501354e1238c5c9a4b2c6401f843506da122c1d48d249aa32bc4221c36d08862cd26a7cd490bf535361c28c969a97026c0c94d498c0e15f25cdc48f1735351e1ea8a9d07c5351601f838900d90d8621b847906b219242fe85e706c233aa33ec0170cf92bae1228aea9a87090c5154d41829a30a260fc017003601ba33acc1f0ce934fe00e801900dd34f619782369a77153c2aa877e9a730e8c1ea4d378872276a598c03116620da269ac03d04490ca604f810707160054107826106520cd45764d33827e1112698c05717450196032809116ed2bee2d0860b0b1a167c2fe837f1932311457d8b769a5f108429e86890f4a1a72696c3c102b7056c2004d2b9706050c5d1862f000234a62cd8bdc9a4f14ac201467b814a19ea638c14b09e502d601380b496a703c45c64a8980822da2469c17518e122ae0b78a88913b0094042478b82ba31aa2b1c9f7047a276a2adc5630f161df42ad87c48f1715642b3878a8ac7158c2b085530f011c06469889d026622aa36ec04f16a51ae63cb870108221eba356c13700fd04462dc8110853b14d466e426f82d2313a136c29d0536098467b41ab849a069e137826d046d068e0d381ab03461b720d3c6b9034e1ab2692c38f07f507be01981ee9a47163c60b4d2194b2122a68fc0a515752e460958b909a3b00c40428599157a29e25c8ca5d1702003c5c849ed828a27b246bc13f11ad2e9628c833f0ad1183615d8a7900022e9432342178456318c10b820289db13b430644eb83ba13aa68dc3a904cd34665948bd295e700940318af317953246295849497a701446484af5830a2ebc1f58af48db709e436d435d86fe2f4a0e8c1d106b9160602885809a2f00a410f8ba69a2b01442be8b2914f5344e028881e88ef11542578381043e10e423b8c4093db14741fe423182c208c22e6c3e713d913a6274819a867b0cf42e64bd797ae121a614c02f1851344620684aa8ba700cc09e8279017907be13c81ee87df051c13c85d301090d861f783608cab194c32a85fd0c160d94000866895eb16e43198418934304bc4d0494d929a04d40a6894e92df04ec0a1814112dd13b632c84aa860f126c287830689d7114427684eb15e90c1e1838aef060a033a687c535168d14ce2978b468a4f149c2994d0d85f6048a67fccff121a050449847ab8e4e1eac3d184670e51342e5e18c36989b015c40f46438306190c6264d09820218fa683c3c117f934161c5839a84630b4c1184d0381720d8a680c1370c89))) (q (q (ReplayFast.packedGroup 6 0x2bf46368d59024e25744c780a507d227e400e89fd13fe13d42de881d0721006e0e989f7003627ec104885b03c203d445f41e1803627ec03a8a0113f2247c104885b003a27fc23c89fd06b62a0c0c9895d182a263a0e9c385003627ec588885b077a01d464b8af906d622fc4ec839b13fa247c65883ff0b3e123c2c98bd513fd006e0e989fd03c2216c20f83e7123e01e44fc835b00ae00744ff801b117e050c5c2859f0b26189c2f3848118f9007603a88ab1401006e0f0885b15fa006c4fb82670752049c48f8d3113f1006e4fc801b12ba0df45db401b93f2247c0c481e70b46307412d83e703c2216c57e812718ba00e420f807518ee319c5508103131e006c00e805903e60ea41fb862514ba2b9440241f381aa0af40f982c1050e0f84105c4c707a9079e0f0885b15fa049c62e8039123e062420f807514ea18dc5fa8b33022a25741d483cb18ce2a8408183e100360d2406a41e1923e062420f81a100ea32c42cf85a30b2617245ef8a65117e257463b81990d0e01240f389f683a727f42b5838b10b5028e694862e80eb01d4051809b117d028e4fc891f03c227dc0e989fb00ea015c04f89b30146300a0f0c0750136027c4d988bf03a627ec48f8075007e0e1c1b683a91a5627f20c8c13f174501d64fc885b06c622fc0c8807513ee0144024895d07022d220c8c9f903a627ec1b188bf00ea27dc024895d070a216c48f87ff0ff603be1c08bf10b22297c5df8a63064216542c6860714ba05240278025172a2ddc1ba820b01da0ae407783cb0bd2160c14883df0c4617b42e183a903c206441e983e90cda12fc16741e187ce103c604407590b60d8c45f802503a627ec0f089b3123e26ac4c7896b17e2257403a89f883c30d8c45f81e110b50d8e42d809d136608262b589fc83a7074c45f809d013626cc42d8d4d13ee142c0f3c37f13f1074e0f38b1103a5079e03e885b03ce27dc48f80a1078a263c1c283c712ba296c4fe41e790b601f403189b303c30e0c40c41d393ee027c4d980f5923e00c44fc8b7d00ae263c132895d1582028e2c88a5f170a27f203ac075013e216a03ac3950ce62bec0c0865a80c722fc031896b135e263a031c8bf070600ac040823b17d6049c48f89fd00c616242fd8b77182e0d8c1b280ed043a0ea405c843503ce17d44ae406397d6049c015808106b2013c03c88010ffe1ff43fd8a5f185a196c4c78181031a063c5f280750c7a33042018ce300c6028c057850f12ba139c2c5857b099a03d460b81e1041210a40e949af923e164452f8c2d13f926ae012891f0d5a04dc2c8864513f925ae2ca85ff123e25ac4fd8383133b16542c6859114be068401287ff0ff610b45bb8091182d25ae5f283a907063112496c04f18c115ae2b5891f0c1e169c65848cd83122f6a455c8ab196e22fa455c8ab0cd227da455c03f070e0db41d4839b096e137c58889fd136634ac4fd486994c22e12334c05706fa207c33489d90c12183c2fe85a70fb22d3c4ff481b80622d7c5c2450b903222fc02e850b13f120664fc8819028615ac4fd8ce30c1120665f587df16e515ae2b589f88c3f216c1bf8c6d12ba187c2b586090bfa2cf465a89fa8c3f27fc42d837f18da257430f85fb0c0e15aa30fcb3d14e627ec4ec804315a117d65a689d88a17142c6a689f68a17216c2fa850b13fd17d6127856b17c22574307858f070201445bc8b7113b226cc2c3c09d150d15ae5e98a008a17216c68a8a0089e707cc2b544d989a21402215c20d0041101652a85f5068107c613c800483d7083c130400583e200140f543b593be087c43043778ece0b843bf42af855e26bc21d89cc855f10dc21c89aa855305bc64a40898112289a134c3830c6103460128b1b180902260448a18815304ac322859118610226044896b06b602a44668041145a09a45108171125a015c5b48a2b08f22f1c0684269811225ac05488cd18da2704516835b07ce107c134809b125a21a403c8057031232c42cf85a10b4601242f3860b0c6e283c20c837f09460dda134c08912d602a44668c6d138228b4020808b18ee22ac4ce8a0300f6322c07fc3e7199230aa068c99d07821012054c08912d6012450780a9144203444e0810101fe16442fd8beb17da05344ce8a0302b21fa44f340ff81a2270452f892d011225ac5df8181031619cc4ce40d181522884044896b0092283c601859114be03440c4892c81a32efc49640a9811225ac0248a0f0062206c40c83ed0782056c4ce83eb01a221a41bf80ff138204ac6188185055e18c45b98591015213641da8a5d1aba187c089842b0a16161a07fc0d110d202244b583c102b626740248a0f00620404134892d185a167c592859313ce020431f8b6281a302244b583c102b626740248a0f006200ec1c5892d16fa270407f801b01a102262798089141e0aa426fc38709be193a279cb0f1442022450783bd055213cc0448a0f161e2884496886904ce2f94466899d144e296e5ad8a5b18592c3e50c84f310d22c3c4668bf10b22181c5e98a2c961f0aa40448a0f008a0274045839b092212e2279c089070a283a154ca2709e6288459489c1055223344348b0f158113ce0448a0f171221a401f8387144e0db41d484f29713289c15488cd13822f7c587c59114be32c4496467b807e2c3a279c2a9119a32fc4e042a9938202245078d4d070a) (ReplayFast.packedGroup 6 0x1ec43bc879d058e1afc16184d50aca0adc333866b0bb617dc13e827f0162065c37181b3063a0d0c381831b06321d6c3b6869701be06ec035872d03ca082a0cbc66b0bee1ec416386bf0586159415b8a53051e0d042f8870303420c5c3b680df0232065a163c2c30aca0ac40da866b0bee0a3a161c565056e0b7c17582ed05c21b8c3d9876d05ba1c0c158866b0bee294a08bc4d308d61e443d081fb022d0a6e178829b0f650a86287876c85370b8c177876d0dc604641988480845b0c3c2794223977211ac3d0420b845a1d520e6c76d045a1d6a0e5c41d12a604bc45941c5929e04bc45741078f2e1c94231879481d300bc11e808081cf320420c409f896e125a04cc37d11bd01b6083809f07160d3400a80e7058609b414d8b0700da00f404c8cf506520be404f81070716005407382c30736072c1a6826d05362c1c036803d044a0a946a281c5096e10ac1a883d506120c2c26384cb08a2126a073c38b013e041c00a80e9058e0e6c21580e7096e09b467a834d06520c9c0e640e7854a34d407341cd99ea00541118b0701320be2074c0e904160e2c04f834b05420e6c2b980e9013e041c0e6838b19ea0ca45cb838b013e041c67a8329033e0c9e193823885430e2c074810705410d2e074838b013e041c00a8505054334e41f2429b853e0a6c15182a1069610ac1ea84c707462c2a215c3df09c20f8a193c32706622bb21a6c4fd19a508ae1d4842a825f04bc0a48995045611f409d812f130e17d40a381271096027c1a6801c845704ec09789870bea051c093884b013e08ac4ff834d820e0e2c0e6839b069a12e2115c09f0802100c27385350a461fc43f7810707160ee400a839b19ea1334115848f086517d609785f511fd187e29e84ed88aa13b45e945f5828e17d400e4527880610041dc85268beb04bc09d89870bea187c6ad89911326314c4cc8d151335187e2fa812715b2187a31cc535077a337230fc12f132204bc566898a8c3714d429784b88beb0524097899485931f143e3855f0f010a6614c829503390b1e16382c907c517b60b78c6a8bd3115463187cc8bbb032463445c387ce137a2dec3a91945141e23c850681b7036c24c45a982ae2a22114cc0f1859083e107856b04510446616818b07d60294088859e8b1308cc11a81dd05aa2cd22c1c2d515d515ee1c28b50842b0854130456b852a098229cc24f0465142e1208ace8a0f12bc52844df80f2178a18ec1a506390b161628a9e897f0cd455f40eb807e01d456440e581d6039207cc0dd01f112061828bc488df05d4627445f8a9a12cc29e8a7d0f5e1f3c23284690fa214143a4442b886a0b3a214c37f1881109623c861a880b04ac0c1868287c311545d386a108e21a7a1e9c53d15e90f1e1c2839a80c72e8403185a8822b107c08a4375830a0d8e29e84210e1105a60b48c72869305a4545432580b601ba190c3210daa1b8423986f086430c84367846f0da50c8623a84710dbd0b3e0188ab106d10ae602b857c8443088445b88d7113d0a4651e8975029223620eac03d03a90886110897302762722110c1430292255a0eac22103a90a1e411821f117904ce14381370266229a143c8e7025e260a108c50708220c94212420d803e08e2104c88d029622420f9c8f9028e24c20f3c01d029a04e445441e1828204d44c441d583aa080a0b1c16303c225340a489a083c3058c38041d38f2e118c3924187830e1eac393846508ea1d020cac19503a61b4422f86d283a711c437641958daa1bc423186ee830f1eac39387cd08d21d1a0b1c163030e226409c88a2830f04c42ee4163828e253207ac0f5020b041437284150dd50416208840f0dcd03d636486c7081a1b32077c50f162e14e203ac211085501a618d840480c70dec68d401d80ea006c4d9806313ee00740b1895d151605444c780a500f627f454689fb07ce049c22d8385123e12444fc8a0109ea27fc1ad847916710076077895d00c627dc03489fb117e27f400e885b003626cc1e2898f14b6247a077c06313ee01a44fd801b152226ca034c06313ee041445f89f900c627dc00e885b00361ffc3fd838501de247a031c01d10b60e0c00e801b136601d4034801b00c627ec00e885b0ffe1fec45f80f5123e01660158b95085a016403f40f580c627ec00e885b0056006c4d98075024e05244ae8101038a060448f899d184e2c2432d8081043a17f42d0823b188a0d9459183a9086a17d2031c01d003626cc03a8063117e01a630f89f880c701f400e885b0036018c4d940598b2a16342c88a5f030d007600e801b136601d40838c64803b27f407a88bf003626cc03a88010ffa007401e838b00b2039c111891f032a263c034839b096e27e44ff8a0106b619a423c89f719e20416024895c80b3247c02c806993f2280407a88bf003626cc33484df13ed01661c5801d0442087407a88bf003626cc03a88010ffa0e6c25b89ff140227e431c89f7020e351402c834a803b03d4034820f041a247c4fc801d04b208ca034c38b00d2006c4d98075044a0414036803f123e0e2c4fc89d913ee10ec07a801d06fa09646b083570e9d01a6034806700b6074c5a183e283a701a4033805b00b20f541d18b4307c903d607a89f7071201d400d89b3020e00545408d4500b6116c0fa8b4300b2312c1dd8cb881eb247c00d89b315fe27ec1ac803900f2)) (q (ReplayFast.packedGroup 6 0x2f4c522407397a6229202fc05f01b205f40fe8047007a07e4011844903be124c24784e5086a318c0c38073013221cc51f8a3517a611541c08935147a183c3d481070b4e104432d40998132037441a887d110a0df468540dd8706041c11683b306ce07942fd83c90746297c30380fb148e24fc06e865a81f72f4c5f78947149a103c32d409992e6210c1c1836512f634644c0405f82fa011c01e80430892123c02f809907ce03ec44f883f18c601dc4b8897706b60e045e984550c121e8c3d4849d0bcd03ee02f809901b205f40fe8047007a07e4011844903be124c272848f086a318c0c3807301f60df41c1884081f70d94083822d0bf60eb452f860703ca0f241d180dd01f606ce420882f186e212207dc65b016d037620784110f2502de47b8bd311f90266023803d0046112421a897512fa21144c2837d1a320d9202fc0d9008e00f4021844900be026405b8a370522236443a89370177290c22a80d0816f10d41d085fb0c0e10b446f88e9186e224a04cc05f09ca112405d83a902fa07f40fc804303be124c2478513086a0f9c6318187020e13fc1ed8073083a08b404c83a100d6180c26d80b70d6a1af423186ba8133144c04c88c102920fea04cc5130c5a18bc26d859b04f62fc4467852d11b901ae5fd83a080bf011c272844901b202ec1e4839d074605f40fe81f90086077c249848f086a318c0c381fb050a0f6c039806b0976017c239846104161c5438f87450e6609dc2b3831f081a19dc1a0405f813211a43e787690f0a1ee436182ad0aba103406e805f036a03ea04cc7490e821cd41b8840d146e2a9404c406b83ee083410587490e821c8438b873505560dc4206827d00d60f4205dc0d902fa07f402381f90086077c24984e5091e0e6c631818704d607ec13f83b1050a02ec1f881b2850b0a143de84690e710a1623984610e6d09fe13f847308c21cba13fc7b508d21cc205dc1f7041a1cc41f880ba83ef11cc230820b0e2a1c7c3a282ab0ace07da05dc20d0da61c5c05d86b7059606fc26e852d02fd083623487cf0ed208343c2426b820e07941d883f1036608b611687630ea61ca43d78775041b0ab42ae820c845b09ac23187510ec21ea43b982ad045909ae38587110e361cb4155822d8ace083617481f7863e2a6413e41e58f1a1c8c231878e8383107459741b3836601cc1f28321038205fa0d9c52d06160b1419040d9891e07940fc80d918c6061a06cc1e50a4614ac0fe8047007a07e402180230882112424984e5091e10d427b84dd05260a5c5a5835508b214ac26e8297058a14d406c81fb0366280c4fe81f708be0df451941b3841611cc234876905d206ca105c20b08c21c84174871684171c7c174871483f707ec38784610e1907ee23984690eb10366295839b01b207ec0508be5124228244af885d14b6264206cc52b09ba0b2c1ef83cb024e2dcc58f820b01b2117c2598c8911bd036644b88e3105a036464c41fb91b6237422f88d883ef280c4fe845f146107961ca8449007a110458b85b504b6005c21a848f0926010c02381a703ca0dec291852b02fa07e401181f718ae0d545a583a7024e0f2c0fd820d16e6089651d8a37158628e2106c25b041a182430785fd0b4e0d94111865710ea21ec5868878844724dc49e8b0d127508361b98bef17fe20e20fdc1fb0417229441588e911c222540278bff0c1e163c2d38d5f012e22e40c58be5116107ee0fd88e311be12cc29e8b010e92119c3e841fb88aa0dcc307858f0b4e07ec25987cf0bd215543de41fb905a229c4758897183a357c0c588bb17ca22ca0fbc2a3054e09820f2c52309ee07361ec8c5707ae0e9a0bec1f90882123c0be41bb808611244604197808623120bec50d008e010c00b834514fa2f9c2a583330a5a14ac092819702fa058c0ca41b38f060a343c24197853e116208bc20d024503f61338a81075210d41a783fa81f30e2401f836d07762c6421f80df85b632ec6b140cd90d22b02065c03f071203f2064c39f01f216cc1db40738ae20b12035c5850c4501a63d8877900d61d9406582bf00e61d5403482df17721e8406f87b305e61b8c06482850199037e15f82df17721e8411680cd88d61cb2034c0730eaa01ac3b280cb057e1ec4034822d061e088c396406980e61d543d8806b0eca01a433386190ef21e742b287b30aea133c50182fd061a1db437183f30a1101ce06587b100d61d94034866b0bee19942f587790f3a159406680730f6615d450180df0dc60bfc3b68319152901ce06680730dc6037e0d9828e819b0bc417787b300e61b8a065c7b100d61d94034866b0bee1de43ce8565056e032c06687550536294c38140cd8f3a1de435f81b50f6201ac3b280690cd617dc2b282b7068e0c6c18c81cc81971e743bc86bf036a1ec4035876500d219ac2fb8565051d01a63bc879d0aca0adc269879100d21afc0da850109a21e84065872d09c60af40fb80c7019a01d603a822481970adc28084d10f42133c3d984bd097613bc13584f108e2119c3d787a909f629fc217875b17360c6c15981fb068e03743aa85f30f2617ac1d18a5505421332034c779056e1e742b284d30f222e64065872d022e1d5423587a105be0adc28084bb099e119c3d987a9060229fc3b680690eb5032e3bc82b70aca134c3c880cb09c613643d0406b8f621e743bc85650562) (q (ReplayFast.packedGroup 6 0xc920d4c14703510c9e66485910799005e00f8016864300342e9431f831232c45c582ca863b0d4c00d877a86370bcc0a08a9a86332acc56742ed8a320bb214dc333066e08d2074c0e914ee0a6a18bca5f0fd6137a189c07714be178c24f8656861f1f0438384150f6d0bc62ad82f1061e15942ae87d0861f0bc42ad87890aaa1e1a186c24909310c2e58b81eb83ca07aa184c5490a8a0a542618a9e85cf0c2417386a50aaa1a9a184c69d0d36154c34c42e988462e920fcc07d03f1005e00b82e883b311040ec43058782308a180ccf70b1102ee1c080ba85fb00dc53740eb80b603aa17ac07908490bb60a68b2e85d30e94072406980d20ba469d877685d31e743cd854f0f31039607283d485cf15842ac86a885930b9c1648d3b0f8615443be42e785d2280a172c2e506ee1dba172c2e505da0b9c3b542e58eba0b943af42f18ab62a4c3df85570ef50ba617e82f10ece0ba43bf42f185ea0bc43af42fd8e961d5c176874c85f303c40278d3285e706240a082ca85df052c2ef42eb809e03ea171c5c70b8a16e452f8c0a844b0e8431582248383070448942e18382277a16ec1c113b902de13c8147016d070611e801c835309e404b81c103521652117c24d045d030e1d78279016f02dc06142d784b61982165c421179d0b1e58b85a717c5095e12b8c84830f06240c34283805a33a2115c49504560ffa129c02d027614445c2422183160882102c25305060812162c3af06fa2fec59e42c3848600720acc10102b10b06141816518250afe0a6801c857b075c01042b782a60b5c09042b384c6126c197853104c207ac14b820083ab092458b8c5103aa2db2158cc070c110a461268c5482b70f040ad8290855b00641b642ab9322257c42e8265140d0a8e0b68526854309e40a38002853f343c00e429b829a177a149cb111241036e64280da845b015c116429181a62adc665428f849e29ac6aa42859152330444d4263849a098a00dc01b011109fe0cc86f8801b00340f7427d8a3a0114133836f075210d457b89ec84f70b4c4fe419d847e04f40ce427781e22332038c01700e109c62898cae84d701ec5e6424b8262261a117c2d5046d04de09b8986845b303c5a2419b83360b042ee83bf07c90046008838d17ae07b2112c3af07ed088e28e80fc84432aac2f04215846e0cd410a41118262044204cc0290131084e0a6865e841b053c43641ad84260a320d4c5ad188d06960c5813716f5068e0d181ad03520694357420b87d21872104c171018a2f82101c24b08b5067613c80e3988e07ba062c0ab0082047c5d6819d045e038a060c1891a5d000e0628003018107ee02b8abb00062df20fcc1f902562ad20fccab9130d07de1698153023b047411c40fb828603ea0f9c43d1351036618980d883d300c45b041e5865e31420e0c033038107360158c32839700c41b241c5865a15b20e0c23d07dd06ee1c087de8367124422d419786b6331a0cac14517b1061e0c5898682fb112c101401b867e006a0b1c9b5132204a44af4133861e33ba091c3390a8d041e2b188c081f706245bd40ef80ae206a06ec0250b390366182823681772e54068845d16e502de00681e8815f00245cf4099843e0e0c5934097828e30a2039c1450bbd01ae13880af18ad017e02f8395091e124c02f81a700d614840be801700e615e427c81cc80e701cc035805f06f60364023803d0086008c2208449091e144c21a857108ae025c09388c51196026441283e111a902661b285fb0c02181c53a809907ce0fec1d7882117a6228204cc82917a6237a04bc44100be01ac224803d08ae15c4247849301b20dec039852d008e07e40218017032a058c08f81810b5e096c4628209012e167c2d085fd0c16026461b88db167a229204cc8a1167a235204bcc1d012e013c4134073816e0264039806b0a5a008c224801d029a01fc490859114be1b7205bc099007a112442e409980e6017c1bd842d086a017c1bd8b73086a008c02f837b06ca17ec52f84e501b201cc035852d008e00f40218017024e05340b1883d024603bc65988f280e701ac296805f06f60364023803d004611242498435013225cc42183650bf6297c0398b72813303642248a0700be0dec21a8b73086a008c02f837b06ca17ec52f849301b201ac2968047007a147c039c5af04b6195c0f9406b80be0dec06c8047007a008c289843500d601cc04c8365002617ec30086050bfa297c3038a750b36163c05d80dd17d6049c07d8149028602dc60b8b7716121f8c04840fb824e03ec0288bd3149a251c4c080cd1612275207dc12712f624fc09d8b0913a103760d980dd02922b7441b887f0572222206ec885106a30dc43e40bb872a017a04cc06b00e6017c06c817d008e00f402180230892123c289837b072a318c04c8225044602ec093822105222c245868593147e2fc44bb40bb81762c3451f83e70381026643a8879161a21c2039c1bb01b2065c02f837b004610d45e18047007a010c04c882100e6228204cc06b00be0dec02180230a260ebc46383e7083a30fa035c05f06f6036402380430046112428984350132237445388e7075e23ac1f3806b187e04cc0a581cb0fca280a04cc05f01b2011c01e80430046112421a809906f62dcc0998cd1140603743f281c481bb2a943f28952813325e4520887b029201fc2c886071476) (ReplayFast.packedGroup 6 0xb432b80dd0b3e164c2fe8d0317d50036036800d10cd041605b85bd000900360ed801d028e04140f6802d00f2306442f857b070a0d6c42b823d10c6025c006844d0b2203b44258a5f0c0e0f145318bbf10c20f9c64984a506f20f2c2078c9f07bd0416082885c83b7041442e81ed0c721f5c430838502922fc42c88a5f072a0ab412d8a63092106ae0d5824d07760ab40ed8b35087e2d940ee821a83b709341e18525045e0b540ed856b05150ab6126823306020ab20f6c33f056a0414036885d070a07b4221886083db0414016886510ba0f1457c812f03d9110e082885d08860b0c120826d0fae0c5442b4443895e11e40a4802d0bf210d457881ed83da215a18acaf10096160c221410580da0414430833f10be3064158c57d06fa0ac2082c315020a0a7e0978147053d04165f5859114ba297c18a806d10c62d6c4258155080202b46628d2710be0ee41ea8a7d020a2efa18ac06d067e219418a82c3003a051c68e431580da219418a859117aa2fac1f98856862b01b4432833f08f20d6452f886308fe2e04430831510950fce3f2812e876f0fcc3ec433f80da219a13ac275070a2bc213ac9c300da21aa0f6c24108720edc04241cf895e122207bc439043e07b40028061039e09d42d880f681cf06240738cb0844304e411042b580da21920e9c59f0cb618242c5838114da0cfc602821d081e074a0dbc189084206dc078896282bb057457e40c9995e0ad426b80c889bb26644de80a91445131e1be84c716ea19040fc44db8716040c01d83c119be320c32e801701a9136642f8acd13b913560a0866289a7288c50e886505d626f2268ca11136e217c1758a12899f050c05d44c7858615fa25fc057154504de0a18136897b28444c98d01142512ee09383a91661026604c898a893f02644ef449d89ca14da24dc3590ce1125e21e83570e09124e1be884e81cf107c073449190fe19144274485937a0be4511448192aa2a9c658402b805611c44dc447b87062dd223ac16b193511ce01589b708e30e0c13b446b91a60072234c95f08cf033450444658586206a231ca1114260ebc69542d380da22d208bc16105a6045a094c0a5025208b2230c9e10152262a125c13d0495117e10a801c88bb161c0a8445983ce231222bc3d7118911464c9896116b6284a226cc351675112e1ac8bc687330e644a841b583461aac0da86c488832efc52441b581da06d42194399827604a4458431d863a0e643b8416f82de31ba219c6b30df206bc3644431862205ea217c2790ded10ae4d38a4b111200945be41ff98a22c5c0eb81ff0651109604d8860843734f410d4215849a0b4c148821515cd105e006801c847312fc11c4093809e024c12d8b1714e226a220ac24104a50d1602383448107020c1dbca59191d06b63278387007e06b433d826f0d1a1a541d9426f876e005434783db08ca1a420dbc1b70cb509ae135859f170d054604e826f049e29ac22d808d046608dc0a88d3d04c62bba140c031162e0d1412d8435155e195a063c167008e09246288b1703ae2dbc1978adf04c20a0415282a7043210040638ac4865309246288b1703ae2dbc197832888231f9416143f380ae353a1f8c43d178208fc66740c38296030a18ec1a1063902de11e80b68183153406040c582ae0312185c37d0615030e01a80c2859315d416440b7805a02da07cccf701f10fbe1618ace87cb29f41ff43e1959a218a1ebc9df140e2b3443043d1896e0e6a1e4c9df0a0e2872008c479005201e421c84af043e122c00885e485432b342838a0a817b06046608186801b08f404b85990b2a175c2d682a10b7a003405e432198aa04ba05ec02f01790726247839a838b06240c1899682fb075c0be41318b56174419041238806048c0e281c8817f029409880bf16ce13d21dfc40314fa1e721dbc37b043a11d4234801507b61a821d9c64f070e318c34943b1886e29ec3018abd19da33aa185c4370ca90bfe185891683ff0bfc0f581fe84ff006c13f420992ca08244cb438d847e0ebc0a5838c869f057c2014303890a0c0c1b4431582c20d3a16ac22f05aa0c040ed841706290a3e043849884c72c84147420183ae0924131849b0a620802194c32916b10af602682bc859704f416542fd843e08fc13c82fc875b09044f0428384860a0a1d3c27315a50e96154801c8747147400e420b8306082a1d0c1dd04650e7e1d483fc8427090c109439d87ce355a1cac24d05220b4c11b801f03b6098419a8124871f10dc1ab838f0d96021c345438f86ae10dc37a438d8a3a10f45e0838d0c060e3c610438d97f62f021c4c45b06ef08ec07e41a9805a06a207ac01701e902f613c814701790bf621e82fc86e710d41a24351849a2dba1a7cacb03020b4c04a825b022d0d3658b81e504350d2e2898576868f0fa41f389a2868b0c2c589433d8b6e2992191c13d00ab2b6c00e4053883e0f9c62480530c4a11e46ab405383120f9c62481450c4a18bc52f86131aae172c5c28053012a106423d81b900aa1504191833c868718945c14341895e10c219fc38117dd0ce61be81e8866f1b5c20886d883c3020c19b812b03c2267a19bc8b703c2270a198cc350b221d0a072c3e501ca0f8a196cc710c562cf2072c3a301c90bae01282ea86530a5c130432592fe02ac4d24213829a3164109428d898e11320d6c28d035a))))) (q (q (q (ReplayFast.packedGroup 6 0x2de04b80dd016e193c04b800d019a26d407a89b6819b02dc3278097001a26dc06681d51351033602b8097001a207c4da40b7816e025c21a80cd01f203dc006811713720a7c65e4117801a26d207cc00d154a26d207bc00d019a03744da80f5876e26f2066c38b001a19ec58880cd13720d6c006807917e2164406e89bd08f2037e64989ba81bb00344df40cd886a15ec1d4800d016226a43fb81a90356007205bc00d012e26da041c61314be020a04bc097016e281405b809700ae119a05bc11f00ae0e1407b80b7027600b407a80cd17ba03ec5bd85990b22165c0c08abd14be29d4531826d101a096c07c80df1446047406e83ac819b015c0668a1a81eb047c02b80b701ea0e141368a1b10c22e14530812081eb047c02b8117005a2f7407d85910c0e03d4431411f816e0034092811f09a1049605b8a10823f19ec1d48d2b1425045e50b8117005a015c07d8a24823b0e1433d8d25166a147413d8ae2822f02dc50f40f7805a03dc105899300ae03ec4cb40f7816e265405b802d16fa2842070c3bd070a2c441b580a103920ffa05bc097027602dc04480e1141a285c5128b1100ae10845a9886681c3025c006807d01c228145098b1101420302070c02d00ae2df40668a09132e2c441de83851ab6218c20089e101e2058420b40b7816e015c04b80e1096e14ac5e88499077a08ec1298a0881c302dc02b8097001a02c403e846901772c441de83851ab602841b583ff073615bc14680e0816f025c5028b11077a356c60c8bd113ba284c20a8a14812f2b042c88a5f017602dc52e85990bae2af40588a1308a203345e4800904b6025c044831b022e007204bc25b142e14cc00e809713ba2c5c50a82c314f102ee56085910c0e015c06680570afa289205bc0b71582164430382b908c502de560859714ea164452f8a2503122fd422040ad896e324204bc23d087607ba041c41f07ce06241ce8bf3179100360068083144a02b450f8bf10b22297c32b825b0b2e29d42ca858d0b32175c0a48663031e06340c08a5b1336164c40b88150176013c0d0802d03ee00741778089012e28a423f851d0486283465083a901ee0db402589e4812f12dc0e98a16810702dc041800d17e216442cb8a750c0e05243318181015a03d404b8bd3097902de041800d016e2fc42c8860701e904161ac82f481eb2f4c50940b7810600345f885910c0e297405880b717a6114205bc083001a2fc42c88a5f0cae096c0a48663030200b40fb801d068202dc006808317e216443038bd3142902de041800d17e2164452f865704b60524331818103ee00742cb8a750b2a16b42cc85ef0bae02ec58b84b707a202d416e89dd016e047408f833301e902de13c81bf038602dc00b8125059a0ccc1a582f6816f0f7c1d4821f016d02d61f38a5f0cae181c331804f00f20d6c6528313094a0de41e5840f07ee1ba41d481bf07bd025e04482ef083a14f400e8153056e15143754083801a02d432d81810cae096c05680bb1436296c4ca81f7012e28741f782c30b322af40418a79140d020e00680b50cae096c056865b0302286c52d899503ee007405d8097143a0b0c0a38a1d079232a40414097803a017458b89df05c2025c13c85990b2a175c2d6849f140e0ed408240b5801a02b42cf859302aa281c401801d17d604bc1ca80b482ab167c2c9826d015a02ec00681219436201c52d899518f2051c00e8395143a142c18a89de81bb012c6a840b5805a0e0c21680dd143a096c15d8b7504760c8416140ad815a289405a8d5b015a00345098d1713c102d605a80ad141102d609080ad001a284c1ac804f00f20dfc06e8a23163e0a7c4f08beb172a18c405a8b72824302b40068a251a2a284a056c0ad0242331428983c5001a00b45068155140a0e040f6415594160a8423c84af13b6104456340ad82422f941d4800d015a14cc00e814704d102b60de812117ca0ee41d48155015a331405d800d14fa022429e81db09720a7c1cb868483b70f541c18359009e31143c987af0f3a17ec2048316837b04845f283a9001a2b341c1822f053e18c2090c00d14b604bc09083a9077a09a44c84121825e003452d80bb0162266c0de8beb0b22297c32b825b08020ffc0b6851302422f4400e808907ca2c5c29e898b0336264c13c837f0ec906f60068a5b133606f423e8b05024106f64cc89910af6262c68b8992824302ec0068a5b133604844c88d5b06d6262c4cc84350482142c23c8d208243003452d8999001a04bc5f585910c0e29742cd866306b2296c4cd80b105ea104c64c845081a311e4257861e817702ec1bd800d02420e140688a0c8243076c093812f028e2f94662801d0fe614cc30d854701120f6417382f1037a0bec09041db8176076c1c28a0c83b702ec006802d00fe16443038bd3070a281205dc1db06f6003410d8acd045e037412d823116ea02ec50a4231824e04bc0a383b113fe278c1228230845f28a44f2854316ea0fcc161421b86f610b450f837b085a287468a8a1083b70dec006805d00fa0e140ed842d01ba096c10d8b1708ad086e006837b03b6037412d81e380ba0a7c05d8b1709b102d62c8859503c6163405a41db83b60e141bd81ed801a281461b8d170c1e276c2d386dc81a328145038455029203420edc38506f6076c506842d143d076e1c28a0d001a285c14f80ba81bb) (ReplayFast.packedGroup 6 0x319c1c583c119be0e6c54e83fe80030174006806d00fe06240328049141a00640a18d2b083e037404180010b8a18946308445019206e200cc0190092282c006807f0312016450383eb02560b8c1e080fb17a20074179808880e32c5c01081eb00e10066009800d003201fe4aa80491369006602e80650092006450683eb066211e46ab801d0cde16445038bd519c2276a032c00d12be19ec58883a91a56258a00cc00d00920aac4c88a0d07ce0374695841f005e0ea410989db01ae0072009c00d01ee00640328049002601fc50489b505d6016203fc01300fe006407b804f0122025c4c3810708c9025e0488359002603dc07a807f08f20194024804f1a5a025c2e18bf8812f26e41eb841110350246009807f00ca006407b89bb132e34b45c98a1a8027024407b80f500fe01940248019001a0164009899502ce0ec2009c065012201fc07b80f50026025c1618319030219ca04bcd2d02b20f22048c09100ca00644cb80491412025c0ac810c812f03dc07a809900fd0246032807f0026006407b80f5004a025c0808049012226443f282a113b502460b283e708f201e41ac849b0722169c30a865b030230340e38089067614f42588515083a15a203fc0650092004c00c80f71446282c4cc8d2d01562874269811f0202053c5548b570a96190403e801d0cea09640a6833706310196009800d12ce03dc07a807f00ca0064006894b12b602444b187e50133009404bc341003902461e28be50fca257c1d482c318360dfc4b0407f81ee03d4006807d12ca255405082eb0312198c4b181270282100c00e80c10a5e0222032c0f50026003428389668027006407b80f5001a01f40098049070a15ec4a5896512b604744b182eb072a255400e814d1a8203a42c88597011229d425b83d1016a258202cc99112be34b4503401381a6026403f8d2d00b2053c0488a1b0026053410a89fc8027202c02c81a1002603dc5f5859307060192048c0d3013201fc0558d2d012e02441eb409780b2026403f814f08be0f9c03f809900b2053c1ac80f701ea01e40a68beb0cc616442cb818114be324c1898a75041a195c25385df0666022425b86f280b3026403f8d2d01ee134402c8a1b099e26ea02cc37f0026031c3fa89b9012e0162063c2eb0312335c25f407f813203dc006896500fe25541758cb10312258c2cf86631a1e164c2fe80c680ff0e0c0d0800d0fce004c01280650b2617f403f8c4507522f944b18097829a025a032c025009e00342c5859f00c9031e0a0896f162a0dfc4b640998132006407b801d132e031c4c3818709a9031e3f6800d1296004c0d0838302422654063815a824301f40f380588133006407b800d12960bfc04c4107801a252c4c382eb02422652069c019132203dc012800d01a602042c88a5f0cb606044af8a09031219cc4da40d381ee0094069807f0b22297c32b825b05222c7c2b140d381a6049c10a40d380fa041c00680d312bd04761e280e081a702ac048c04700432c5c0eb81e5004208641304019803202444fe813501ee00344b2804914122fac2c88a5f0cae034c5118b1f021b0f844f040d3812203dc00c89fd026a00344b2804908f62822048c01901ee0034616859f0b260fbc04880d312ce03660248a0a81a703dc00c8091185a167c2dc859307d6062c006801d026a049408982cd18a2256c02489da812330b42cf8593023a2faa00cc0d301ee00642c88a5f185a00340a38965101620240248a090122284a069c0f70032164452f865b03022e74616800d12ca26ec68480d2803303dc01286ad001a00644b180d90202059400c80f7004a1ab4567810d0476316c160801f16dd051e6168a1a821b01241eb40d9803203dc01286ad021a01f4050819901b201244dc8c31140d0366086800d00fa25640bc84048033051c0908153070a0ef41b68401003203641ff4153801a257c0068c3112a9051e006816d028e356c6848153155a259a0a9c0f7009e03d4006847912ca112c4af414782da03dc56a804f001a256c28589670c722d544af4125847a04d444e411787ce300207bc85f01ee045c024885c81ef03d407b83b710c903de07b885d022e015c07a881f0afa0df430485fd039610d41a28856822f003441d40f7801a012441d40f581ee287c07a83c1022e059c200411790ce03d469681170856275a08bc117024305cc56a4117822e062c331811d826a007208bcd2d133503ee29a830481ef00344b481171336219c07b811d141a03ec0908a2917aa2792090c5950bfe29ec51440fb90ce03dc5128a0d009e009407d89bf023f056408f82bf17d5047e0a7859114be196c0c08a8e823b219c0278a25004a03ec08b80f7001a047451c89a5064a274c08f8b5513e1047e080804705820eac51983a9029a0dcc598411d90ce289408b80f7023a28341bf804705010476506804f023a2d544c6411d86fe013c01280fb102a2b344d887f9029e01640a6821513d1045e4338025009e06945124091804a1ab42ca858d0b22297c00681cd03f6024426040f9809225a207bc04901eb00344b440dd97ba020c2c840cd8586347205bc42107a5025e1ca801c801b003404b89bf001a025c4db80cd016e025c0068bd31a2e183c4d489b90b4e356c32b89b504b6078c07a40cd816e025c0068bf10b22181c5e989b6816f025c05b800d10a9)) (q (ReplayFast.packedGroup 6 0x219c04d8c67144a25a409f83e7083e2edc23682248107020c008800d144a0f9c20f82f901ce32c44b4853b0b3e168c31385c902de00740a28c49032a32bc0dc8a290112144c19d84b70aed020e00881a100e101362188afc808f354c1c7401f86fa007c2be4011808e01340418099015600440498a15009e003463689670562282a049c00d008a0e141b78c63001a027450a8381194d00460558083001a027423c84af002201141a4838506de116c5458d59086a08ec09384870c8e181c5e98347074603f2008c479001a027403c809300220d640058a7b0a3a17ec64989fc802300345428079016a28dc51789eb07ce004205ac4770b9a1602055c00d02d2020c04c80b5001a02746368a25145200744b48a0d07ce14740a580aa816b00346368383144a28a400e832d12d1020e006845d0105027e1c281b28107027c1f3800d013a31b404188491106222c0b4886f02961474162887901570e141e3845b095a0dda041c09f001a0274636808310be015c055884713fe0ac41a4887681570f9c006809d08f202ac42e80af86920072041c09f07ce003404e8c6d00f202bc4408841095e14740a5808310e20e141c440af87ce003404e8c6d00f2015c05a884708f202bc0558127151620fa05ac05700f2052c43280af88aa0f9c23c84af0a3a33240cb86250c12194c1fc8d1106f1027e006809d18da21fc422888900ae0ac443a804506920e141e3845b151635644fe81b3095a08ec09388510446221a04cc45d0019024e0b4800c80e721544da8d15136d013602389bf009a01e442a89b70b020f9c4dd404d937a26dc02689bf17a60e04307858f0b4e024a026c855008f011c03689bd196e0032023c06d071600340238435150201341ac835b138d0136006838b008e10d4540806d00f2013403989cb087a354c4d6407388f20e2c21a8a8108fa317411d806d01360174649864707360abc25682510912147413a860d13890136006838b008e10d4540806d139e10f46a989b0808f01b40268047137d01361ad89b6808f11e40068c5d047601e464780df0c8d00360398001001a230403f804700f20132006c057001a01b400080490cf60ea404c88b9114a06444744099808e003402b800100f202441f381970b3e2e14169400b8016192c53d400d801a011e00080471191003603f8001118602441f3800d0025011e02380918002231a039c0011185011e00088c3012215ec0008073008e23040368823009e01fc15882ff11350246039806d00fe000404880890a7a107411382870e7e0c2453e8cad0e761cf42af871c812301ac023c073034201fc00082d31186208c0238d171179011e000804701121f6c0104047883a01fc29e854d00e606841f383ed00020b4c00e85190122230404c83f507f20bbc1d48459113604041d58aa9008e152411382870e7d026603f86250c0e000404f4091803a01242bd889b117a09e411382870e2613a439e407380fe02d40c480910132045c319862700e6007204cc001118601fc04880b5013202bc1f6800100ae1f6c044801d0042051445e80c70092207c46040c7917a007444d817f16ba1b6a048c06b0112093405a818907ce01fc00081170c6618ec2dc85a7072a22a4461812d19f6044c02b8090816b000445a406b896e01aa04cc09907ce01fc00088b50112062429e811701ce18d4411860b0c9e230404fc2b91185026604f824900fe000445a88bd1186062402b84550132207c411864f118102be000841f116901ae1268c86804312dc58b8c5104920c340f2809f0a5a1484577805f00d60082055c35b00f2184415c4099870212fa041c3e706b211e404c400f86b21794041400b886e33aa003c0070016003c003c3e908f209ac17a80070b8233ea054cc49073a189204ccbab18e1003e0078aba812f0e842664091859a043c5d94083847e339203fc001119501361be82b9003f0d8430440138002208a008c51d047e0042006c0790b01002607c8a0c8003004c000804d0012007c02b800d12d2207c4ad401f801200344b04009803e00240368001006201fc50b89b714220374509401f801201fc00f806d00020074041814d028226e2041c05700622fac5bd85911a9201c203fc3c117a2136a00fc009020600ec026806d00020d7c12680fb0c8207e45f5859114be298c12d823305a208d400f84eb060d01c65128189137d016606784bb01a901360268009071600f601e802103ae09241948351183e2b7c09983970619013601e800902060e2c038400980b2013411d8009058601fc48b81d716dd01fe02c804d00120194120806d000211844d440658c820b0a004c06d00b200044de806504ca28740048c0280cb01b426e8000809b01340008c2500131644303800900020ae450a404d80121884000400980da00040048059020628a412082c313ca18fc2638a16801326fc0008059007600240328c250b2a17fc0264065801a02a4077881b064a0af44f8404d94961f6452740098002077c4f98059020600ec000804d137e30941678a570b3216441d48009015e175c40d800504e6035405589a6809b08744df8059000230942ca85ff03960dec54b804d10361fa4525405980da0004018800d12aa259c4b08b7d00ae252c02c824105861f944ad4059801a206c4b24001801a000402c804912c901660008a088033) (ReplayFast.packedGroup 6 0xa442a89b5049e26ec5f089550022004c04e8d1708e501c602d801103be004c6a68071005101be02d8029002600440ef8d4d00de01c6237824f14d6023429c823702be098c58e406f802602744df4069800a218202dc05b000a218402fc029196e004a02dc037002201360028d17142100e60028a1a806f001450f4029800a28740098029142a219404d806d03262a0c51189bd133204a44b34029942a004401480131a9a28a4505837f14462ef44b38277137a2fa41d4843b0165004e00088c90002231c008801300da208c014804f000a231413687db006e0a8c31c829d1a1e132c26284c911820ea4454843b0706062c1b3824d05ae025a01bc001002601b400881df044e0a1c4638823000a2314465815b003a226c13c8111115233142958a7d09d2022429e87188027000445a807f002600044638189006e0d4c00d8089084214f437c87a50f0100de0088001000a231407088c1006e0624009801d0a5612dc6488bd1118610d41d483c10932226c11d813d04f22efc2cf85ab0ba2038a009c0050002004c47288b901f6343c45288b107320294470822d11d1004e00088b5000a000446280fb1a1e226c45488c7016e01ac04440118022004c021803904aa013463d8be10651013600288070042001454384250b0e26e45b581270112286c002831f074a06da01cc039142900f60eb803d02fa083c119403d89922d0201cc0131aa6001450e801308ea21941c08a29137a115425f8ba9030606241044013800223240028001118a00e425b80130716136c01e40138026000402688ca80a709242d78c5103ae0aca026c005049216bc62881a706660cbc1a681eb04c2076415282a7052e0084100844716962a7c01c8393091e32341ff81ff07520ee41aa802303fa0f542c182db07c633541648177033e03b40d0804d08aa0e043d486ff00d208443d3404d8002237c46888a1017e22b201cc249034e16bc628832f04c20a9c0f5829704022d2c0eb80db061a34b402f81fe8023004400088bc8023278c0088d4d003d0046008801f800a277a008c01102a226a2008ccb713c200445de895a8023276c01a847110ad003601a837f04ed002604d8d04800b00145098005001a282402b8005001201e400f82b9103e288c30782c713c10036004800500ae115400683851502318c024896504ce00441f68d1f1752265c431809b18ba05741d9826f013e00740fa8a230a3a113c351400f88f212bc27640078082055c062808e800b002400881a107ce107c0c48007012a169c00282f50d0200e433f4005801e00240088189000a001c04a85a30c6e0f9c20f84190b42182c2d3800d013601e443282f912ce0124505849b094610a450a400f8022062400380950b4618dc1f3841f083214ec2e4859f0c4e0134044800f028a01ac00e400f896e107c0dc833b04e215da003c04d011209b400680050136004420f825b000e00740a2800f0fa61f5c3ea805310ca093c25b8539046a306424c81dd059a143c5c28c610a2614a411084cd0b3e0f2c4258c3b0c4e0e7a007c011000e00740a2804d0112062420f83e70012068400683ed00f20be4073892d196214ec25384a909420f2c2d3849b0152016c00780490b52282a007c04d01120034002809b0022107c4b3800f096e0e145408c630f79016e0cc86c9061e05ec25b80d8800f0034002809b0022062420f83e70012068456d81990cfe016c17a80070b4e32c4425405b809a0224035800d02de001404d801110ca0be44b3404d801a001404d801103120f9c004853d022e039c319863b0b72172c2d381950c86336201cc33517760982002c0110312107c0d0800d000a007456d81990d11003e0558010800b00440c48009001a01e4038800f000a087404982df150a09b420f81a107da31741c58afd007232dc0378d3f002a319c11d805b0212177402680831416204c4b380cb04f20b6411c86f68107107c04c4071801a2a14004801100f201c442b8cb713ba03fc4f140718022068400682f900e2020c4ad40058022003400780050127029c0498a6900820114055c85d05f2257a053c009002211e405440058022107c004800d00f231741c58cb70476001404cc47901fe09f45024005801a317411d8011028a062420f83e70012282c50a8811101e0124625864f12ce0ea421a8279000a173c2ea85d914be184c2298a75014e307420c811500060ff412e825f094e12a429f83cf01e6146c0e88206801f0f9c004800d00f2003c04c8cb7189a285204cc2df0022068400683ed012629a41278a6b0082023411b817b023201c2049c01103420034432848500e2259c041cc770331003e23c851d001d01c60088189083e1a22004c01103420034004808310ce01c4512809b18ba107c0498a0d013225a463b8199015627941278497145102ae00680831aa6219a04cc00d002200240418867144a024c5068a1718ba08ec20f81a100e22ba45fa899b0c5a1894314815d0bae297c2d6801d183a030c12d8ae113c9024e57e812718ba08ec04d80491896193c4b483a9086a2ccc31686250bae29745d7899b15b62a1400e81f113c90026008800901262834024896905f22892004c0930012004409f80b10126068400683ed141a219c5128385013631741f3809f04760e6c51484ad01fa147402a804c81270874008800d0106))) (q (q (ReplayFast.packedGroup 6 0x30545c088f10c8e00646838a7901360b0c447400d800212dc491837d0d71002e0008b11124201b44828d4b0a6634b44478cf9019a24a429584b7015a1264491843504760ce2003c001000a022458889210002248c22a805b06fa24a425b8c5f0159001600089270a9a14f40368905084200140cc88ff030a02dc38488f107820f92002c00100da24146968d4b11e2223c09d800514fa15241998545195a2d1c14a84c3003a0a2417240058dd605841a9801b0f01000e49280018002001c0018005177a2592002c001000e000c0028d4d141200440148a12800f0004048400580022892001c0390003001c005804f000600440028001118a232c0248d2d08f2230422588a8800f002c001801118da0124003817117c20f0405e823b080e196c289859f0c92003450684af091a091c69b400d800631b400380bd0016196c2cf85fd14f60042003c003009231b4005804f0022001450f8a0708f20d645e380071329002e0058003177a002c0018049008200440028425143e281c00a808a8017001400088c50002208c0018d2d00020124058801100da066414288c111960d6423c8bc700ae230a001c06f0006008c6a5800b1a9a21740378003001a3534005802302be0044502847715ae276a006c0270017007c00180230a6601bc6a58013002200740058867142e00341bf89bf08ea0bf44f2400b8056004403780030046007c299801d08f201fc1a785131a96002c42b402b800601bc6218023800601bc008847d1a9a008c0368c5d15fa06640c3823b024e011c037802315fa049c00980031a9a01b41c58199030e05d40158c2f0b76182c2df8659001212b4008801d141a281423c805708aa12ac1bc840d1aa6066c21789da8057264457e812718ba354c11d801108fa0e3a011c06f00063534008802b006e0274568893902d6008c11d804d13220ec44cd404d802221344298493057500de0158987005601bc0018d4d002601844c8402b80de000c6a68013002200ac01b886710ba215423c8078806f353404e893904760044433885d0c1a217a015c013014a0fac0c5806f0006353432d82290222167c2d385fd005611ac04e8163020a0042015cd4d002229ec506401f802600ac01a801106b2007c001806f009a11e401b80890962018c0c3898701062cdc5c0801d024e191c2fd8c7b03e60c0a031c04d000600dc008802b06be007c0378d4b00e500de037803715fa0224210804d0a7a062400f800300c60d3c53e83630dd60a64195810b0f0206bc360406380de00dc57e80110056004c026847906b23054030c84b001a264a01bc04d003e000c037817506a600da026c02b003e000c037804d03120224210806118ba2bf46a58c7f02ea09fa030c01310ce003450b404d803e26fa01bc0110036022400e853d0a2e10843c08a7d0efd00ae013806f00562bf40018d4d003e004c04489b510ba02dc210804f01e226441918b8c805701bc0018d4d003e004c0af8089136a02dc4c84027800601bc6a68a0c803f000c0378027003e0274546847502d6004401b801113de291423e839b08020d5c09183d9087212d43e487cb0aaa1eea00fc027003e013c037809d00062b44011816b08ea2a34008847d005627d44f8837f009a10041ab843702460ea425a87bb0f961034595404d802200de23e84b88057004423e84b9003e000c037809d15a2008c0b5801107360dec66d8a72804f007c037800302d600441d8806f003e02740018a8d002202240688a04803f000c037809d127208ec568802302d611d457f8a8d003e217400880270c1a2162013c01108f210f4013837b0736100425683a9090e192c5e040278576004200fcaff10cd000e0018005004e007c01b804d137200140368860804f000c0378005187a26e2001c03700060684037801300220014503802b10c2317400ac23b0c1a2842001c06f008a06841c2826700c6000c57e809b02f6009c00a810907b606b40338a6700ea109c08d8cfc802b01bc04d8385008a005467a867d01d62d0c072402780de354c001c06300de0e1413383a9195610d40098069009e009c0788cb100e2167c2d085ab0b1a018410e8ad7024e0e9c0014071800a277c038801c80c701bc0098005010e018c56d8994810f01a4188806e8107261c1258b3680ff30e41a783a90a260fc203cc359182901c6008823f01e232c4098859e80df004c038807f00f2020c00088c3000222d404484210a7a0044258818900de11e45df80c10b4a168c05086590b9218dc1c584ab0596106c00e837102c20efa041c001116a22a405b808880f301c4037801108fa02ec009807f0022000446188c10053015c01a802880e30004465800100da01bc46188230022000468a84771182356c45e406f800a0004462405b88f2115418584aa805315f421b837d1785004e000889b002600a423a8d5b12d2016c4af40298026256c4b48d4d0052257a02fc3850629016e00884811076317411d860d12c100a66268960802700144b14011802206840098071072e016c014825700be0d4c044806f14fa0bc4298801b0106057c03c8299153d020e009802900b601c41cb806f14fa00440d0825706a6006c0448199038a1bf437c85590df501e620083db034606d435881b1086501be147840280bf14ac6938087198500460098071013a016c0378d4d00be) (ReplayFast.packedGroup 6 0x339c0118061006e01e2005c00500fa00046968049001619442cd8c2503c1002e23c81ce8013066403a8063004e0dd4044400780860252002c0010782016c0b88400800300040018021004e0014003800b00ae013c046806d001211e4045807b00b5002e014802100da0f9c005805b15fa01140938b8f044a0034004837d012d00360108015087a354c009400b875e052400580b11a86011a005cd430125001e0138005010e00a4010806d0086016c01683af0095001601380010006001c00280830016016c0218009012d002e00c8073004219ec1d48cbe800f0014003802100ba01c2003c0010005001601c826d07520004002805b000e008462e82470002001c0108afd024e026c0368cab086a010c059804f008e004c00a8033166618b431485d70b5a0674101807e800f010c020803d01310016000800700da0244010804d000a01dc1c2857b15e20264631845507021604007840b0f29001e1d48001007e002c0ef800700060d6c1f3841f001a3024027400d9706189420f83e700ee3334604808c800f0004015808b008e024c0168341000d002e03b835b0002002c006802b0116011c04983e704820c9a006c001000600041ad800b005e028a005c0770016004c008800d199a0d0a01fc385007e0dbc1d480010892000c0288067197e0032028c3a9005e012e1f380a301160114604403f800200fc0258091004200140264039800219ec048802100820e141b6804b000b345c0054001803e00040268d5b1622024468b806e800300a40008095000a00d604e805a800b000404a800500c600d4056807d0706027a01ac23b00c6021c04a8027193a00d402d82c3048201bc3f2812f00ea2cb41f58a5d0cda0b345754001800a010c02d808700720244031805118a6000400e88030b2a014c00f85ff086a0dfc0e540518086016c00f837f00a22f2c5798c1b017206ec0f4403980da018c002c08700aa00a40028091009a01a401c805a80d30fb401e8094800b0e2c1f6800480ab00a41f6805500bf0e2c002c00500990156021805b012200e61ae801e806f2e445964021804e024402680b500b6008401c8054800f00dc006800700bd01561f3807700520154055859080ab0124043808f04da0a0c1e6801d0482017c037403980ee0d646668bf8804b0e5403a4021804a02440268095004200e417f801f005202bc043403980de007c6898028804b02440268095004e00841c2857b044e01ac126829b011214f4037801f043e0e043964021812202d402d8025009a008402a8069043e2e9c01c4055816a016c0a68091009a02d402d8021004a000404280550b21008605b8095011e008205bc089012202d402d8027003a10741f3802505d902d602680b38086002404a40b187ce11e403b83590062126c6668cf30b3617ec042848306d102be02882b0814f00c4012885c81430224026853d004d01ee03b814317d6166c24d4045808a01ec0508089003e01340368091011e010c02d8bd30c12164c0358021003a350403740a180f6028402d8095014e02b6036809080e301b403840a780ee009c1f3804d0b02007a050c095013b0024026407b804e107c0314045883a009a021c04d008a01bc021857b0051010e0218003008a01bc2c38063150e093c62e8091011e0e0c5d88087055200840448353003612cc211831c808701140378b6b0086093c5f081fe808b093c00f8c5d1a2e0242004c0a1008a00f4004807b012201bc3c585ed00ea021c053802680f700240488045007a00740138c490c4a01563038bd3003d011603d8055008a3564031405580c601ec636808700523564021803d00aa0e34037407b807a11e403a807b07d202740318c6d015a147409c808700520d641d78cf2815b05a400e409d80ea018c04e80af007a147423c809d08b608ec0568489095a0f1a056c03d07d201ec32380ab9992007a01ec003015a05d40af80ab1a9a0284004847908fa00a403784af1606010c11d803c815b02ac6a680a108f200a403784af1606010c63a40ab80120242050c009012211dc00f4009862200241c38a81086a099c1d48afd024e317411d8479000a007428e848b0c9a29d41fd83e7004d0026188800915fa02840ab8086814301b401380630156028400f807500f603fa050c02918ba08ec3068038801300a462e823b015611e423e8009095a19e46a980a081570e2c00240a98f5a12743cf40a381462e0a053c41f175e061419e400180020702052c00119fd0286000872a813f000460840998002251204bc001128102560008928812700044874091800220c2047c0010fc1023600088fa811700044764087800223c2041c001128501fe000893280f300044804075800223fa039c00111ed01c6000883280df0004489406980022452033c00111dd018e000890480c30004484405b8002223a02bc00111e9013e00088fc809b0004495404780022442020c001128d00e6000892e806f0004483402b80022432014c0011241009e00089268047000449b401f8002248a00cc0011215005600089488027000448e40118002246a006c0011205002e0008918800f00043ee40058002000c0028293000212b425784b312520224295839b0136223c24c823b045500160028089000e14ec000892700da002c47f819900022c44490835900da2414006892908f2)) (q (ReplayFast.packedGroup 3 0x9c174801d167e0092002c001009200a4002800307da0004005800d004201b401d81030716026c02d8031014a2fac2cb8a75012a12dc022802707ce2cbc1fb85130752125424c83dd07be10d4281801717720162006c005000600841c5839b096e0252005c00500d60252002c03500020124002802880130df400f40058002001403680030012019409b8b7f003d002601880810b322af453c804c800b0084001c003000200140b38ad4800b000c002804d000234b41e0809517a20022002c04d0006000469683c1000a2ff4004c3e5001100160018005000234b41e080490586002c2898407024e017c23c8091014e) (q (ReplayFast.packedGroup 2 0x8ec001802107160004081803b00da001402480290112013403180310966050c013800b003e0df422a8bb506ca0ea4007400b8c06002c2fd400f80c6000421a843b00de081410b835300361dca006c003004201b40028001009200a4044804d00c600c42598143010a16642c8800b8c2e184c04484230142) (ReplayFast.packedGroup 1 0x14003847d000600841c5800107da012425c8029011210dc28a84b5001202a2003c00b000e016a005c095001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18545 : (runProg 6 (evenMask 217) (s18545,get4 s18545 0) p18545).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4227 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [58] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6175 := (m.poolC false [9, 15] [58] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [58] 0 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 23] [58] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6395 := (m.poolC false [17, 54] [58] 0 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 29] [58] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6475 := (m.poolC false [23, 46] [58] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6487 := (m.poolC false [23, 54] [58] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h8 h24 h38 h52 h85 h88 h102 h103 h104 h108 h112 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u97 := (R u103 (R u101 Z1894 101) 103)
  have u109 := (R u103 (R u101 Z1895 101) 103)
  have u117 := (R u103 (R u101 Z1896 101) 103)
  have u69 := (R u103 (R u101 Z1897 101) 103)
  have u39 := (R u103 Z1958 103)
  have u99 := (R u104 (R u103 (R u101 Z1985 101) 103) 104)
  have u111 := (R u104 (R u103 (R u101 Z1986 101) 103) 104)
  have u119 := (R u104 (R u103 (R u101 Z1987 101) 103) 104)
  have u71 := (R u104 (R u103 (R u101 Z1988 101) 103) 104)
  have u40 := (R u104 Z2011 104)
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s18545 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z6452 u24 24) u88 88),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z931,(R (R (R Z7641 u24 24) u88 88) u119 119),Z931,Z931⟩,(R (R (R Z2377 u102 102) u109 109) u112 112),Z3637⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R Z6853 u99 99),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,Z1347,Z2762,(R Z4395 u112 112)⟩,⟨⟨(R u108 Z604 108),(R Z7058 u71 71),(R u108 Z604 108),(R u108 Z604 108)⟩,Z1533,(R Z3075 u44 44),Z5273⟩,⟨⟨Z724,(R Z7281 u119 119),Z724,Z724⟩,(R u52 Z1828 52),Z3326,(R Z5737 u112 112)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z6714,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z1018,(R (R Z7677 u24 24) u88 88),Z1018,Z1018⟩,Z2445,Z3708⟩,⟨⟨(R (R Z400 u71 71) u88 88),(R Z6908 u99 99),(R (R Z400 u71 71) u88 88),(R (R Z400 u71 71) u88 88)⟩,(R u91 Z1388 91),Z2815,(R Z4895 u8 8)⟩,⟨⟨(R (R Z668 u69 69) u109 109),(R (R (R Z7108 u24 24) u71 71) u88 88),(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,(R u27 Z1570 27),Z3186,Z5369⟩,⟨⟨Z777,Z7347,Z777,Z777⟩,Z2086,Z3385,Z5778⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z6755 u99 99),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1114,Z7758,Z1114,Z1114⟩,Z2574,Z3764⟩,⟨⟨Z482,(R (R Z6972 u24 24) u88 88),Z482,Z482⟩,(R u91 Z1424 91),(R u57 Z2929 57),(R Z5041 u112 112)⟩,⟨⟨Z685,(R (R Z7142 u71 71) u99 99),Z685,Z685⟩,(R Z1628 u24 24),Z3233,Z5408⟩,⟨⟨Z815,(R (R Z7433 u24 24) u88 88),Z815,Z815⟩,(R u108 Z2156 108),Z3449,(R Z5849 u112 112)⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z6823 u24 24) u88 88),(R Z162 u8 8),(R Z162 u8 8)⟩,(R (R (R Z1199 u71 71) u88 88) u119 119),(R u52 Z2653 52),Z3848⟩,⟨⟨(R u91 Z548 91),(R (R Z7007 u99 99) u119 119),(R u91 Z548 91),(R u91 Z548 91)⟩,Z1501,(R u121 Z2975 121),Z5154⟩,⟨⟨Z707,(R (R (R Z7229 u24 24) u88 88) u99 99),Z707,Z707⟩,(R Z1733 u38 38),Z3281,Z5612⟩,⟨⟨Z884,(R (R (R Z7507 u24 24) u88 88) u111 111),Z884,Z884⟩,(R u108 Z2273 108),Z3574,(R (R (R Z6124 u24 24) u71 71) u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R (R Z6473 u24 24) u88 88) u111 111),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u27 Z938 27),(R (R (R Z7647 u24 24) u88 88) u111 111),(R u27 Z938 27),(R u27 Z938 27)⟩,Z2383,Z3644⟩,⟨⟨(R (R Z295 u69 69) u102 102),(R (R Z6876 u111 111) u119 119),(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,Z1356,(R Z2777 u38 38),(R (R Z4777 u8 8) u112 112)⟩,⟨⟨(R u108 Z611 108),(R Z7072 u71 71),(R u108 Z611 108),(R u108 Z611 108)⟩,Z1540,(R u57 Z3112 57),(R Z5297 u112 112)⟩,⟨⟨Z733,Z7297,Z733,Z733⟩,(R u108 Z1859 108),Z3351,Z5749⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z6726 u111 111),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1040 u88 88) u116 116),(R (R (R Z7685 u24 24) u88 88) u119 119),(R (R Z1040 u88 88) u116 116),(R (R Z1040 u88 88) u116 116)⟩,Z2488,Z3745⟩,⟨⟨(R u1 Z424 1),(R (R Z6920 u24 24) u88 88),(R u1 Z424 1),(R u1 Z424 1)⟩,(R u91 Z1393 91),Z2824,(R Z4902 u8 8)⟩,⟨⟨Z672,(R (R (R Z7115 u24 24) u71 71) u88 88),Z672,Z672⟩,(R u91 Z1584 91),Z3195,Z5378⟩,⟨⟨Z783,(R (R Z7399 u24 24) u88 88),Z783,Z783⟩,Z2117,Z3412,Z5782⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z6762 u119 119),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u85 Z1128 85),(R (R Z7785 u99 99) u119 119),(R u85 Z1128 85),(R u85 Z1128 85)⟩,Z2586,Z3811⟩,⟨⟨Z497,(R (R Z6979 u24 24) u88 88),Z497,Z497⟩,(R u91 Z1429 91),(R u121 Z2939 121),(R Z5066 u112 112)⟩,⟨⟨Z689,(R (R Z7170 u71 71) u119 119),Z689,Z689⟩,(R Z1632 u24 24),(R (R Z3262 u111 111) u119 119),Z5414⟩,⟨⟨(R Z827 u112 112),Z7447,(R Z827 u112 112),(R Z827 u112 112)⟩,Z2168,Z3472,Z5857⟩⟩,⟨⟨⟨Z177,(R (R Z6828 u24 24) u88 88),Z177,Z177⟩,(R u57 (R u27 Z1270 27) 57),(R u52 Z2657 52),Z3861⟩,⟨⟨(R u91 Z557 91),(R (R Z7029 u111 111) u119 119),(R u91 Z557 91),(R u91 Z557 91)⟩,Z1511,(R u121 Z2979 121),(R Z5174 u112 112)⟩,⟨⟨Z711,(R (R (R Z7236 u24 24) u88 88) u119 119),Z711,Z711⟩,(R Z1737 u38 38),Z3288,Z5643⟩,⟨⟨Z904,(R Z7520 u119 119),Z904,Z904⟩,(R u37 Z2285 37),Z3579,Z6237⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z6483 u24 24) u88 88),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u91 Z970 91),(R (R (R Z7654 u24 24) u88 88) u99 99),(R u91 Z970 91),(R u91 Z970 91)⟩,Z2392,Z3661⟩,⟨⟨(R (R Z322 u8 8) u39 39),(R Z6890 u71 71),(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,(R u27 Z1377 27),Z2792,(R Z4796 u8 8)⟩,⟨⟨Z640,(R (R Z7080 u71 71) u119 119),Z640,Z640⟩,Z1545,(R u121 Z3144 121),Z5342⟩,⟨⟨Z747,(R (R Z7333 u24 24) u88 88),Z747,Z747⟩,(R (R (R u37 Z1888 37) u38 38) u39 39),Z3372,Z5760⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z6736 u24 24) u71 71) u88 88),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u85 (R Z1089 u69 69) 85),(R Z7695 u119 119),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,(R u121 Z2529 121),Z3750⟩,⟨⟨Z459,(R Z6930 u119 119),Z459,Z459⟩,(R u27 Z1398 27),Z2861,Z4926⟩,⟨⟨Z677,(R Z7122 u71 71),Z677,Z677⟩,(R u91 Z1591 91),Z3201,Z5386⟩,⟨⟨Z790,(R Z7409 u119 119),Z790,Z790⟩,Z2136,Z3432,Z5787⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z6774 u111 111),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1138,(R Z2591 u116 116),Z3817⟩,⟨⟨Z507,(R Z6983 u99 99),Z507,Z507⟩,(R u85 Z1475 85),(R u57 Z2948 57),Z5083⟩,⟨⟨Z699,(R Z7186 u119 119),Z699,Z699⟩,(R Z1654 u88 88),Z3268,Z5468⟩,⟨⟨(R u1 Z840 1),(R Z7455 u99 99),(R u1 Z840 1),(R u1 Z840 1)⟩,(R Z2191 u44 44),Z3489,Z5870⟩⟩,⟨⟨⟨Z191,(R Z6839 u99 99),Z191,Z191⟩,(R u121 (R u91 Z1296 91) 121),(R u52 Z2665 52),Z3874⟩,⟨⟨Z576,(R (R (R Z7041 u24 24) u71 71) u88 88),Z576,Z576⟩,Z1515,(R u57 (R u27 Z3003 27) 57),Z5187⟩,⟨⟨Z715,(R Z7248 u99 99),Z715,Z715⟩,Z1773,Z3303,(R Z5710 u112 112)⟩,⟨⟨Z909,(R (R Z7537 u99 99) u119 119),Z909,Z909⟩,Z2342,Z3613,Z6252⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z6489 u24 24) u88 88),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z979 91),(R (R (R Z7659 u24 24) u88 88) u99 99),(R u91 Z979 91),(R u91 Z979 91)⟩,(R Z2406 u39 39),Z3668⟩,⟨⟨Z390,Z6901,Z390,Z390⟩,(R u91 Z1381 91),(R (R Z2803 u102 102) u117 117),(R (R Z4885 u8 8) u112 112)⟩,⟨⟨Z647,(R Z7089 u71 71),Z647,Z647⟩,(R u27 Z1554 27),Z3174,Z5351⟩,⟨⟨(R (R Z772 u71 71) u111 111),(R (R Z7340 u24 24) u88 88),(R (R Z772 u71 71) u111 111),(R (R Z772 u71 71) u111 111)⟩,(R u104 Z2056 104),Z3378,(R Z5771 u112 112)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z6746 u71 71) u119 119),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R u85 (R Z1094 u69 69) 85) u117 117),(R (R Z7739 u99 99) u119 119),(R (R u85 (R Z1094 u69 69) 85) u117 117),(R (R u85 (R Z1094 u69 69) 85) u117 117)⟩,(R u52 Z2554 52),Z3756⟩,⟨⟨Z472,(R Z6944 u119 119),Z472,Z472⟩,(R u27 Z1402 27),(R (R (R Z2907 u88 88) u116 116) u119 119),(R Z5005 u112 112)⟩,⟨⟨Z681,(R Z7134 u71 71),Z681,Z681⟩,(R u91 Z1598 91),Z3209,(R Z5399 u112 112)⟩,⟨⟨(R Z801 u8 8),(R (R Z7428 u24 24) u88 88),(R Z801 u8 8),(R Z801 u8 8)⟩,(R u108 Z2144 108),Z3443,Z5828⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z6797 u99 99),(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1147 u88 88),(R (R Z2642 u116 116) u119 119),Z3824⟩,⟨⟨Z511,(R Z6996 u111 111),Z511,Z511⟩,(R u85 Z1487 85),(R u57 Z2954 57),Z5101⟩,⟨⟨Z703,Z7196,Z703,Z703⟩,(R u37 (R u1 Z1666 1) 37),Z3272,Z5499⟩,⟨⟨(R u65 Z866 65),(R (R Z7501 u24 24) u88 88),(R u65 Z866 65),(R u65 Z866 65)⟩,(R u108 Z2263 108),Z3496,Z5985⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R Z6846 u119 119),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,Z1324,(R u37 Z2703 37),Z3883⟩,⟨⟨(R Z589 u44 44),(R Z7047 u71 71),(R Z589 u44 44),(R Z589 u44 44)⟩,Z1528,(R u121 (R u91 Z3038 91) 121),(R Z5261 u112 112)⟩,⟨⟨Z719,Z7256,Z719,Z719⟩,(R Z1791 u39 39),(R Z3315 u112 112),Z5716⟩,⟨⟨Z925,(R (R (R Z7634 u24 24) u88 88) u99 99),Z925,Z925⟩,(R Z2353 u38 38),Z3620,(R Z6395 u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z6457 u24 24) u88 88) u99 99),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z932,(R (R Z7642 u24 24) u88 88),Z932,Z932⟩,(R (R (R Z2379 u102 102) u109 109) u112 112),Z3639⟩,⟨⟨(R (R Z271 u8 8) u38 38),(R (R Z6854 u99 99) u119 119),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,Z1350,Z2771,(R Z4751 u8 8)⟩,⟨⟨(R u108 Z606 108),(R Z7068 u71 71),(R u108 Z606 108),(R u108 Z606 108)⟩,Z1534,(R u108 Z3097 108),Z5276⟩,⟨⟨Z726,Z7282,Z726,Z726⟩,(R u52 Z1834 52),Z3327,Z5739⟩⟩,⟨⟨⟨Z35,(R (R Z6719 u24 24) u88 88),Z35,Z35⟩,⟨Z1029,(R (R (R Z7679 u24 24) u88 88) u111 111),Z1029,Z1029⟩,Z2451,Z3724⟩,⟨⟨Z406,Z6911,Z406,Z406⟩,(R u91 Z1389 91),Z2817,(R Z4896 u8 8)⟩,⟨⟨(R (R Z669 u69 69) u109 109),(R (R (R (R Z7109 u24 24) u71 71) u88 88) u99 99),(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,(R u27 Z1571 27),Z3192,Z5373⟩,⟨⟨Z778,(R (R Z7365 u99 99) u111 111),Z778,Z778⟩,(R u121 Z2093 121),Z3386,Z5779⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6758,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1115,(R (R Z7761 u111 111) u119 119),Z1115,Z1115⟩,Z2577,Z3774⟩,⟨⟨Z484,(R (R (R Z6973 u24 24) u88 88) u99 99),Z484,Z484⟩,(R u91 Z1425 91),(R u121 Z2931 121),Z5047⟩,⟨⟨Z686,(R (R (R Z7143 u71 71) u99 99) u119 119),Z686,Z686⟩,Z1629,Z3234,Z5409⟩,⟨⟨Z817,Z7434,Z817,Z817⟩,(R u108 Z2157 108),Z3465,(R Z5850 u112 112)⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R (R Z6824 u24 24) u88 88) u111 111),(R Z163 u8 8),(R Z163 u8 8)⟩,(R u57 (R u27 Z1258 27) 57),(R u52 Z2654 52),Z3854⟩,⟨⟨(R u91 Z550 91),(R Z7008 u99 99),(R u91 Z550 91),(R u91 Z550 91)⟩,Z1502,(R u121 Z2976 121),Z5156⟩,⟨⟨Z708,(R (R Z7232 u24 24) u88 88),Z708,Z708⟩,(R Z1734 u38 38),Z3282,Z5613⟩,⟨⟨Z887,(R (R Z7509 u24 24) u88 88),Z887,Z887⟩,(R (R u108 Z2274 108) u112 112),Z3575,Z6175⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z6475 u24 24) u88 88) u111 111),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u27 Z941 27),(R (R Z7649 u24 24) u88 88),(R u27 Z941 27),(R u27 Z941 27)⟩,Z2385,Z3645⟩,⟨⟨(R (R Z296 u69 69) u102 102),(R Z6881 u119 119),(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,Z1357,(R Z2778 u38 38),(R Z4778 u8 8)⟩,⟨⟨Z612,(R (R Z7073 u71 71) u99 99),Z612,Z612⟩,Z1542,(R u57 Z3123 57),Z5317⟩,⟨⟨Z739,(R (R Z7308 u24 24) u88 88),Z739,Z739⟩,(R u108 (R u104 Z1862 104) 108),Z3352,Z5751⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z6729 u119 119),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1041 u88 88) u116 116),(R (R Z7686 u24 24) u88 88),(R (R Z1041 u88 88) u116 116),(R (R Z1041 u88 88) u116 116)⟩,(R u57 Z2493 57),Z3746⟩,⟨⟨(R u65 Z437 65),Z6921,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u27 Z1395 27),(R Z2827 u39 39),Z4904⟩,⟨⟨Z673,(R (R (R (R Z7116 u24 24) u71 71) u88 88) u119 119),Z673,Z673⟩,(R u91 Z1585 91),Z3198,Z5379⟩,⟨⟨Z784,Z7401,Z784,Z784⟩,Z2124,Z3413,Z5783⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z6767 u24 24) u88 88),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u85 Z1129 85),(R (R (R Z7789 u99 99) u111 111) u119 119),(R u85 Z1129 85),(R u85 Z1129 85)⟩,(R Z2588 u116 116),Z3813⟩,⟨⟨Z501,(R (R (R Z6980 u24 24) u88 88) u119 119),Z501,Z501⟩,(R u91 Z1430 91),(R u121 Z2942 121),Z5067⟩,⟨⟨Z690,(R (R Z7176 u24 24) u88 88),Z690,Z690⟩,Z1642,(R (R Z3263 u111 111) u119 119),(R Z5436 u112 112)⟩,⟨⟨(R Z828 u112 112),(R Z7448 u111 111),(R Z828 u112 112),(R Z828 u112 112)⟩,Z2170,Z3475,Z5859⟩⟩,⟨⟨⟨Z184,Z6829,Z184,Z184⟩,(R u121 (R u91 Z1284 91) 121),(R u52 Z2662 52),Z3864⟩,⟨⟨(R u91 Z558 91),(R Z7030 u111 111),(R u91 Z558 91),(R u91 Z558 91)⟩,Z1512,(R u121 Z2980 121),(R Z5177 u112 112)⟩,⟨⟨Z712,(R (R Z7237 u24 24) u88 88),Z712,Z712⟩,(R (R Z1759 u97 97) u102 102),Z3291,(R Z5656 u112 112)⟩,⟨⟨Z905,(R Z7522 u99 99),Z905,Z905⟩,(R u37 Z2291 37),Z3589,(R (R Z6245 u24 24) u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z6484 u24 24) u88 88),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u91 Z971 91),(R (R (R (R Z7655 u24 24) u88 88) u99 99) u111 111),(R u91 Z971 91),(R u91 Z971 91)⟩,Z2395,Z3663⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R (R Z6896 u71 71) u111 111),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,(R u91 Z1378 91),Z2797,(R Z4863 u8 8)⟩,⟨⟨Z642,(R (R (R Z7083 u24 24) u71 71) u88 88),Z642,Z642⟩,Z1546,Z3158,(R Z5345 u112 112)⟩,⟨⟨Z751,(R (R (R Z7334 u24 24) u88 88) u99 99),Z751,Z751⟩,(R u104 (R u103 Z2043 103) 104),Z3373,Z5767⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z6739 u71 71) u99 99),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R u85 (R Z1091 u69 69) 85) u117 117),(R (R Z7703 u99 99) u119 119),(R (R u85 (R Z1091 u69 69) 85) u117 117),(R (R u85 (R Z1091 u69 69) 85) u117 117)⟩,(R (R Z2537 u97 97) u117 117),Z3752⟩,⟨⟨Z460,Z6931,Z460,Z460⟩,(R u27 Z1399 27),(R u52 Z2864 52),(R Z4930 u112 112)⟩,⟨⟨Z678,(R (R Z7126 u71 71) u119 119),Z678,Z678⟩,(R u91 Z1592 91),Z3203,Z5392⟩,⟨⟨Z793,(R (R Z7423 u24 24) u88 88),Z793,Z793⟩,Z2137,Z3433,Z5788⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z6777 u119 119),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1139,(R Z2593 u116 116),Z3820⟩,⟨⟨Z508,Z6986,Z508,Z508⟩,(R u85 Z1481 85),(R u57 Z2949 57),Z5084⟩,⟨⟨Z700,Z7187,Z700,Z700⟩,(R Z1656 u88 88),Z3269,Z5469⟩,⟨⟨(R Z852 u21 21),(R (R Z7459 u99 99) u119 119),(R Z852 u21 21),(R Z852 u21 21)⟩,(R Z2193 u44 44),Z3491,(R (R Z5981 u24 24) u88 88)⟩⟩,⟨⟨⟨Z192,Z6842,Z192,Z192⟩,Z1307,(R u52 Z2666 52),Z3875⟩,⟨⟨Z577,(R Z7042 u71 71),Z577,Z577⟩,Z1516,(R u57 (R u27 Z3012 27) 57),Z5189⟩,⟨⟨Z716,Z7251,Z716,Z716⟩,(R Z1786 u39 39),Z3308,Z5712⟩,⟨⟨Z920,(R Z7564 u119 119),Z920,Z920⟩,Z2345,Z3614,(R (R Z6301 u24 24) u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z6491 u24 24) u88 88),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z980 91),(R (R (R Z7673 u24 24) u88 88) u111 111),(R u91 Z980 91),(R u91 Z980 91)⟩,(R Z2407 u39 39),Z3670⟩,⟨⟨(R u104 Z392 104),(R (R Z6905 u24 24) u88 88),(R u104 Z392 104),(R u104 Z392 104)⟩,(R u91 Z1383 91),(R (R Z2804 u102 102) u117 117),(R (R Z4886 u8 8) u112 112)⟩,⟨⟨Z650,(R Z7092 u71 71),Z650,Z650⟩,(R u27 Z1558 27),Z3177,Z5363⟩,⟨⟨(R (R Z774 u71 71) u111 111),(R (R (R Z7341 u24 24) u88 88) u119 119),(R (R Z774 u71 71) u111 111),(R (R Z774 u71 71) u111 111)⟩,(R (R u104 (R Z2063 u102 102) 104) u112 112),Z3380,(R Z5772 u112 112)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z6752 u24 24) u88 88),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1095,(R Z7740 u99 99),Z1095,Z1095⟩,(R u52 Z2557 52),Z3757⟩,⟨⟨Z475,Z6945,Z475,Z475⟩,(R u91 Z1421 91),(R u57 Z2915 57),Z5016⟩,⟨⟨Z682,(R (R Z7135 u71 71) u119 119),Z682,Z682⟩,Z1606,Z3211,(R Z5400 u112 112)⟩,⟨⟨Z808,(R (R (R Z7429 u24 24) u88 88) u111 111),Z808,Z808⟩,(R u108 Z2145 108),Z3445,(R Z5839 u112 112)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z6818 u24 24) u88 88),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1148,(R (R (R Z2645 u99 99) u116 116) u119 119),Z3830⟩,⟨⟨(R u27 Z518 27),(R Z6999 u119 119),(R u27 Z518 27),(R u27 Z518 27)⟩,(R u85 Z1493 85),Z2972,(R Z5120 u112 112)⟩,⟨⟨Z704,(R (R Z7203 u24 24) u88 88),Z704,Z704⟩,(R u37 (R u1 Z1672 1) 37),Z3273,Z5550⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R (R Z7502 u24 24) u88 88),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R u108 Z2265 108),Z3564,(R (R Z6056 u24 24) u88 88)⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z6847,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,Z1326,(R u37 Z2708 37),Z3890⟩,⟨⟨(R Z590 u44 44),(R Z7050 u71 71),(R Z590 u44 44),(R Z590 u44 44)⟩,Z1530,(R u121 (R u91 Z3040 91) 121),Z5264⟩,⟨⟨Z720,(R Z7259 u99 99),Z720,Z720⟩,Z1818,Z3317,(R Z5734 u112 112)⟩,⟨⟨Z927,(R (R Z7637 u24 24) u88 88),Z927,Z927⟩,(R Z2354 u38 38),Z3632,(R (R Z6449 u24 24) u88 88)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z6469 u24 24) u88 88),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z934,(R (R (R Z7643 u24 24) u88 88) u99 99),Z934,Z934⟩,(R (R Z2380 u102 102) u109 109),Z3641⟩,⟨⟨(R Z272 u38 38),(R Z6872 u119 119),(R Z272 u38 38),(R Z272 u38 38)⟩,Z1354,(R Z2774 u38 38),(R Z4767 u8 8)⟩,⟨⟨Z608,(R (R (R Z7070 u24 24) u71 71) u88 88),Z608,Z608⟩,Z1536,(R Z3100 u116 116),(R Z5292 u112 112)⟩,⟨⟨Z728,(R (R Z7285 u111 111) u119 119),Z728,Z728⟩,(R u108 (R u104 Z1855 104) 108),Z3339,Z5743⟩⟩,⟨⟨⟨(R u1 Z36 1),Z6721,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1037 u88 88) u116 116),(R (R (R (R Z7680 u24 24) u88 88) u111 111) u119 119),(R (R Z1037 u88 88) u116 116),(R (R Z1037 u88 88) u116 116)⟩,(R Z2458 u44 44),Z3742⟩,⟨⟨(R u1 Z411 1),(R Z6915 u119 119),(R u1 Z411 1),(R u1 Z411 1)⟩,(R u91 Z1390 91),Z2819,(R Z4898 u8 8)⟩,⟨⟨(R (R Z670 u69 69) u109 109),(R (R (R Z7112 u24 24) u71 71) u88 88),(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,(R u27 Z1572 27),Z3193,(R Z5375 u112 112)⟩,⟨⟨Z780,(R (R Z7368 u99 99) u119 119),Z780,Z780⟩,(R u121 Z2106 121),Z3388,Z5780⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z6759 u111 111),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u85 Z1126 85),(R Z7768 u119 119),(R u85 Z1126 85),(R u85 Z1126 85)⟩,Z2584,Z3799⟩,⟨⟨Z485,(R (R Z6976 u24 24) u88 88),Z485,Z485⟩,(R u91 Z1427 91),(R u121 Z2932 121),Z5062⟩,⟨⟨Z687,(R Z7160 u71 71),Z687,Z687⟩,(R Z1630 u24 24),(R (R Z3258 u111 111) u119 119),Z5411⟩,⟨⟨(R Z825 u112 112),(R Z7435 u99 99),(R Z825 u112 112),(R Z825 u112 112)⟩,(R u108 Z2158 108),Z3469,(R Z5851 u112 112)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z6826 u24 24) u88 88),(R Z164 u8 8),(R Z164 u8 8)⟩,(R u57 (R u27 Z1267 27) 57),(R u52 Z2655 52),Z3858⟩,⟨⟨(R u91 Z554 91),(R Z7025 u119 119),(R u91 Z554 91),(R u91 Z554 91)⟩,Z1504,(R u121 Z2977 121),(R Z5165 u112 112)⟩,⟨⟨Z709,(R (R (R Z7233 u24 24) u88 88) u111 111),Z709,Z709⟩,(R Z1735 u38 38),Z3283,Z5616⟩,⟨⟨Z894,(R (R (R Z7510 u24 24) u88 88) u119 119),Z894,Z894⟩,(R (R u108 Z2275 108) u112 112),Z3577,(R (R Z6185 u24 24) u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z6476 u24 24) u88 88) u111 111),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u91 Z964 91),(R (R (R Z7650 u24 24) u88 88) u119 119),(R u91 Z964 91),(R u91 Z964 91)⟩,Z2388,Z3649⟩,⟨⟨(R (R Z297 u69 69) u102 102),(R Z6884 u71 71),(R (R Z297 u69 69) u102 102),(R (R Z297 u69 69) u102 102)⟩,Z1358,(R Z2779 u38 38),(R Z4789 u8 8)⟩,⟨⟨Z618,(R Z7076 u71 71),Z618,Z618⟩,Z1543,(R u121 Z3132 121),Z5322⟩,⟨⟨Z742,(R Z7318 u119 119),Z742,Z742⟩,(R u37 Z1883 37),Z3353,Z5756⟩⟩,⟨⟨⟨(R u1 Z40 1),Z6730,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u85 Z1070 85),(R (R (R Z7687 u24 24) u88 88) u119 119),(R u85 Z1070 85),(R u85 Z1070 85)⟩,Z2511,Z3747⟩,⟨⟨(R u65 Z443 65),(R Z6923 u99 99),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u27 Z1396 27),Z2859,Z4910⟩,⟨⟨Z675,(R (R (R Z7117 u24 24) u71 71) u88 88),Z675,Z675⟩,(R u91 Z1586 91),Z3199,Z5381⟩,⟨⟨Z787,(R Z7406 u111 111),Z787,Z787⟩,Z2134,Z3415,Z5784⟩⟩,⟨⟨⟨Z88,Z6769,Z88,Z88⟩,⟨(R u85 Z1130 85),(R (R Z7835 u111 111) u119 119),(R u85 Z1130 85),(R u85 Z1130 85)⟩,(R Z2589 u116 116),Z3814⟩,⟨⟨Z505,(R (R Z6981 u24 24) u88 88),Z505,Z505⟩,Z1447,(R u121 Z2945 121),Z5072⟩,⟨⟨Z691,Z7177,Z691,Z691⟩,Z1648,Z3264,(R Z5457 u112 112)⟩,⟨⟨(R Z829 u112 112),Z7450,(R Z829 u112 112),(R Z829 u112 112)⟩,Z2181,Z3483,Z5863⟩⟩,⟨⟨⟨Z189,Z6833,Z189,Z189⟩,(R u121 (R u91 Z1293 91) 121),(R u52 Z2663 52),Z3866⟩,⟨⟨Z565,(R Z7038 u71 71),Z565,Z565⟩,Z1513,(R u121 Z2981 121),Z5183⟩,⟨⟨Z713,(R Z7239 u99 99),Z713,Z713⟩,(R (R Z1760 u97 97) u102 102),Z3294,Z5671⟩,⟨⟨Z906,(R Z7526 u111 111),Z906,Z906⟩,Z2329,Z3591,(R (R Z6247 u24 24) u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z6485 u24 24) u88 88) u119 119),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u91 Z973 91),(R (R (R Z7657 u24 24) u88 88) u99 99),(R u91 Z973 91),(R u91 Z973 91)⟩,Z2401,Z3665⟩,⟨⟨(R (R Z324 u8 8) u39 39),(R (R Z6899 u71 71) u119 119),(R (R Z324 u8 8) u39 39),(R (R Z324 u8 8) u39 39)⟩,(R u91 Z1379 91),(R (R Z2800 u102 102) u117 117),(R Z4865 u8 8)⟩,⟨⟨Z643,(R Z7084 u71 71),Z643,Z643⟩,Z1548,Z3172,Z5347⟩,⟨⟨Z753,(R (R Z7337 u24 24) u88 88),Z753,Z753⟩,(R u104 (R u103 Z2044 103) 104),Z3375,(R Z5769 u112 112)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z6742 u71 71),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R u85 (R Z1092 u69 69) 85) u117 117),(R Z7735 u99 99),(R (R u85 (R Z1092 u69 69) 85) u117 117),(R (R u85 (R Z1092 u69 69) 85) u117 117)⟩,Z2541,Z3753⟩,⟨⟨Z463,(R (R Z6934 u24 24) u88 88),Z463,Z463⟩,(R u27 Z1400 27),(R u52 Z2870 52),Z4942⟩,⟨⟨Z679,(R Z7131 u71 71),Z679,Z679⟩,(R u91 Z1596 91),Z3204,Z5393⟩,⟨⟨Z796,(R (R Z7424 u24 24) u88 88),Z796,Z796⟩,(R Z2140 u44 44),Z3439,Z5807⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z6781 u24 24) u88 88),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1140,(R u52 Z2600 52),Z3821⟩,⟨⟨Z509,(R Z6992 u99 99),Z509,Z509⟩,(R u85 Z1482 85),(R u57 Z2950 57),Z5085⟩,⟨⟨Z701,(R (R Z7190 u24 24) u88 88),Z701,Z701⟩,(R Z1657 u88 88),Z3270,Z5472⟩,⟨⟨(R u65 Z859 65),(R Z7477 u119 119),(R u65 Z859 65),(R u65 Z859 65)⟩,(R (R Z2222 u99 99) u111 111),Z3493,(R (R Z5983 u24 24) u88 88)⟩⟩,⟨⟨⟨Z193,(R Z6843 u111 111),Z193,Z193⟩,Z1318,(R u52 Z2667 52),Z3880⟩,⟨⟨Z579,(R Z7043 u71 71),Z579,Z579⟩,Z1518,(R u57 (R u27 Z3015 27) 57),Z5216⟩,⟨⟨Z717,(R Z7252 u111 111),Z717,Z717⟩,(R Z1787 u39 39),(R Z3313 u112 112),Z5713⟩,⟨⟨Z922,(R Z7566 u119 119),Z922,Z922⟩,(R Z2350 u38 38),Z3615,(R (R Z6303 u24 24) u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z6509,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z989,(R (R Z7675 u24 24) u88 88),Z989,Z989⟩,Z2438,Z3706⟩,⟨⟨(R u104 Z394 104),Z6906,(R u104 Z394 104),(R u104 Z394 104)⟩,(R u91 Z1384 91),Z2808,(R (R Z4888 u8 8) u112 112)⟩,⟨⟨(R Z665 u69 69),(R (R Z7093 u71 71) u119 119),(R Z665 u69 69),(R Z665 u69 69)⟩,(R u27 Z1559 27),Z3178,(R Z5366 u112 112)⟩,⟨⟨(R (R Z775 u71 71) u111 111),(R (R Z7342 u24 24) u88 88),(R (R Z775 u71 71) u111 111),(R (R Z775 u71 71) u111 111)⟩,Z2064,Z3382,(R Z5773 u112 112)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6753,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1112,(R Z7754 u111 111),Z1112,Z1112⟩,Z2560,Z3758⟩,⟨⟨Z480,(R (R Z6947 u24 24) u88 88),Z480,Z480⟩,(R u91 Z1422 91),(R u57 Z2918 57),Z5017⟩,⟨⟨Z683,(R Z7136 u71 71),Z683,Z683⟩,Z1618,Z3219,(R Z5401 u112 112)⟩,⟨⟨Z811,(R (R Z7431 u24 24) u88 88),Z811,Z811⟩,(R u108 Z2154 108),Z3446,(R Z5843 u112 112)⟩⟩,⟨⟨⟨Z141,(R (R Z6819 u24 24) u88 88),Z141,Z141⟩,Z1167,(R u52 Z2651 52),Z3833⟩,⟨⟨(R u27 Z522 27),Z7000,(R u27 Z522 27),(R u27 Z522 27)⟩,Z1496,(R u121 Z2973 121),(R Z5141 u112 112)⟩,⟨⟨Z705,(R (R Z7227 u24 24) u88 88),Z705,Z705⟩,(R u37 (R u1 Z1678 1) 37),Z3274,(R Z5591 u112 112)⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R (R (R Z7503 u24 24) u88 88) u99 99),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,(R (R u108 Z2270 108) u112 112),Z3570,(R Z6112 u71 71)⟩⟩,⟨⟨⟨Z247,(R Z6850 u99 99),Z247,Z247⟩,Z1329,Z2753,Z3891⟩,⟨⟨(R u108 Z600 108),(R (R Z7051 u71 71) u119 119),(R u108 Z600 108),(R u108 Z600 108)⟩,Z1531,(R u121 (R u91 Z3041 91) 121),Z5267⟩,⟨⟨Z722,(R (R Z7260 u99 99) u111 111),Z722,Z722⟩,(R u52 Z1821 52),Z3321,(R Z5735 u112 112)⟩,⟨⟨Z929,(R (R (R Z7638 u24 24) u88 88) u111 111),Z929,Z929⟩,(R Z2355 u38 38),Z3633,(R (R Z6450 u24 24) u88 88)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z6472 u24 24) u88 88),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z935,(R (R Z7646 u24 24) u88 88),Z935,Z935⟩,(R (R Z2381 u102 102) u112 112),Z3642⟩,⟨⟨Z287,(R Z6875 u111 111),Z287,Z287⟩,Z1355,(R Z2776 u38 38),(R Z4774 u8 8)⟩,⟨⟨(R u108 Z609 108),(R Z7071 u71 71),(R u108 Z609 108),(R u108 Z609 108)⟩,Z1539,(R u57 Z3106 57),(R Z5294 u112 112)⟩,⟨⟨Z729,(R (R Z7295 u24 24) u88 88),Z729,Z729⟩,(R u104 Z1857 104),Z3341,Z5747⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z6722 u99 99),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1038 u88 88) u116 116),(R (R (R Z7681 u24 24) u88 88) u111 111),(R (R Z1038 u88 88) u116 116),(R (R Z1038 u88 88) u116 116)⟩,(R (R Z2460 u40 40) u44 44),Z3743⟩,⟨⟨(R u1 Z415 1),Z6916,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u91 Z1391 91),Z2821,(R Z4900 u8 8)⟩,⟨⟨Z671,(R (R (R (R Z7113 u24 24) u71 71) u88 88) u111 111),Z671,Z671⟩,(R u91 Z1580 91),Z3194,Z5377⟩,⟨⟨Z781,(R (R Z7390 u111 111) u119 119),Z781,Z781⟩,(R (R Z2112 u97 97) u109 109),Z3390,Z5781⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6761,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u85 Z1127 85),(R (R Z7782 u99 99) u111 111),(R u85 Z1127 85),(R u85 Z1127 85)⟩,Z2585,Z3810⟩,⟨⟨Z495,(R (R (R Z6977 u24 24) u88 88) u111 111),Z495,Z495⟩,(R u91 Z1428 91),(R u121 Z2933 121),Z5065⟩,⟨⟨Z688,(R (R Z7161 u71 71) u119 119),Z688,Z688⟩,(R Z1631 u24 24),(R Z3259 u119 119),Z5412⟩,⟨⟨(R Z826 u112 112),(R Z7444 u99 99),(R Z826 u112 112),(R Z826 u112 112)⟩,Z2161,Z3470,(R Z5852 u112 112)⟩⟩,⟨⟨⟨Z175,(R (R (R Z6827 u24 24) u88 88) u119 119),Z175,Z175⟩,(R u57 (R u27 Z1269 27) 57),(R u52 Z2656 52),Z3859⟩,⟨⟨(R u91 Z555 91),Z7026,(R u91 Z555 91),(R u91 Z555 91)⟩,Z1507,(R u121 Z2978 121),Z5171⟩,⟨⟨Z710,(R (R Z7235 u24 24) u88 88),Z710,Z710⟩,Z1736,Z3284,(R Z5636 u112 112)⟩,⟨⟨Z896,(R (R Z7511 u24 24) u88 88),Z896,Z896⟩,(R u37 Z2278 37),Z3578,(R (R Z6187 u24 24) u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z6481 u24 24) u88 88),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u91 Z967 91),(R (R Z7651 u24 24) u88 88),(R u91 Z967 91),(R u91 Z967 91)⟩,Z2389,Z3651⟩,⟨⟨(R (R Z298 u69 69) u102 102),(R (R (R Z6889 u24 24) u71 71) u88 88),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,(R u27 Z1363 27),Z2790,(R Z4794 u8 8)⟩,⟨⟨Z630,(R Z7079 u71 71),Z630,Z630⟩,Z1544,(R u121 Z3138 121),Z5323⟩,⟨⟨Z744,(R (R Z7332 u24 24) u88 88),Z744,Z744⟩,(R u37 Z1885 37),Z3359,Z5757⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z6731 u71 71),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u85 Z1073 85),(R Z7688 u99 99),(R u85 Z1073 85),(R u85 Z1073 85)⟩,(R u121 Z2516 121),Z3749⟩,⟨⟨(R u65 Z450 65),Z6926,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u27 Z1397 27),(R u52 Z2860 52),(R Z4914 u112 112)⟩,⟨⟨Z676,(R (R Z7119 u71 71) u99 99),Z676,Z676⟩,(R u91 Z1590 91),Z3200,Z5385⟩,⟨⟨Z789,Z7408,Z789,Z789⟩,Z2135,Z3417,Z5785⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z6770 u99 99),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u85 Z1131 85),(R (R Z7846 u111 111) u119 119),(R u85 Z1131 85),(R u85 Z1131 85)⟩,(R Z2590 u116 116),Z3816⟩,⟨⟨Z506,Z6982,Z506,Z506⟩,(R Z1469 u21 21),(R u57 Z2947 57),Z5078⟩,⟨⟨Z698,Z7182,Z698,Z698⟩,Z1651,Z3265,Z5467⟩,⟨⟨(R u1 Z833 1),(R Z7451 u119 119),(R u1 Z833 1),(R u1 Z833 1)⟩,Z2188,Z3488,Z5865⟩⟩,⟨⟨⟨Z190,(R Z6837 u119 119),Z190,Z190⟩,(R u121 (R u91 Z1295 91) 121),(R u52 Z2664 52),Z3868⟩,⟨⟨Z567,(R Z7039 u71 71),Z567,Z567⟩,Z1514,(R u121 Z2982 121),Z5184⟩,⟨⟨Z714,Z7242,Z714,Z714⟩,(R (R Z1761 u97 97) u102 102),Z3301,(R Z5691 u112 112)⟩,⟨⟨Z908,(R Z7529 u119 119),Z908,Z908⟩,Z2335,Z3603,Z6250⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z6487 u24 24) u88 88) u119 119),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z977 91),(R (R (R (R Z7658 u24 24) u88 88) u99 99) u119 119),(R u91 Z977 91),(R u91 Z977 91)⟩,(R Z2404 u39 39),Z3666⟩,⟨⟨(R Z326 u39 39),(R Z6900 u71 71),(R Z326 u39 39),(R Z326 u39 39)⟩,(R u91 Z1380 91),(R (R Z2802 u102 102) u117 117),(R Z4867 u8 8)⟩,⟨⟨Z644,(R Z7085 u71 71),Z644,Z644⟩,Z1553,Z3173,Z5348⟩,⟨⟨(R Z771 u71 71),(R (R (R Z7338 u24 24) u88 88) u111 111),(R Z771 u71 71),(R Z771 u71 71)⟩,(R u104 (R u103 Z2047 103) 104),Z3376,(R Z5770 u112 112)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z6743 u71 71) u111 111),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R u85 (R Z1093 u69 69) 85) u117 117),(R (R Z7736 u99 99) u111 111),(R (R u85 (R Z1093 u69 69) 85) u117 117),(R (R u85 (R Z1093 u69 69) 85) u117 117)⟩,(R u52 Z2553 52),Z3754⟩,⟨⟨Z471,Z6936,Z471,Z471⟩,(R u27 Z1401 27),(R u104 Z2899 104),Z4948⟩,⟨⟨Z680,(R (R Z7132 u71 71) u111 111),Z680,Z680⟩,(R u91 Z1597 91),Z3205,(R Z5398 u112 112)⟩,⟨⟨(R Z799 u8 8),(R (R (R Z7425 u24 24) u88 88) u99 99),(R Z799 u8 8),(R Z799 u8 8)⟩,(R Z2141 u44 44),Z3441,(R Z5819 u112 112)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z6794 u24 24) u88 88),(R u1 Z101 1),(R u1 Z101 1)⟩,Z1141,(R (R (R Z2641 u99 99) u116 116) u119 119),Z3823⟩,⟨⟨Z510,Z6995,Z510,Z510⟩,Z1483,(R u57 Z2952 57),(R Z5095 u112 112)⟩,⟨⟨Z702,Z7192,Z702,Z702⟩,(R Z1658 u88 88),Z3271,(R Z5492 u112 112)⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R (R Z7481 u111 111) u119 119),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,(R u108 Z2257 108),Z3495,(R (R Z5984 u24 24) u88 88)⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z6845,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,Z1323,(R u52 Z2670 52),Z3881⟩,⟨⟨(R Z588 u44 44),(R (R Z7044 u71 71) u99 99),(R Z588 u44 44),(R Z588 u44 44)⟩,Z1525,(R u121 (R u91 Z3029 91) 121),(R Z5240 u112 112)⟩,⟨⟨Z718,(R Z7255 u119 119),Z718,Z718⟩,(R Z1788 u39 39),(R Z3314 u112 112),Z5714⟩,⟨⟨Z924,(R (R Z7633 u24 24) u88 88),Z924,Z924⟩,(R Z2351 u38 38),Z3619,(R (R Z6304 u24 24) u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z6513 u111 111),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u52 Z1005 52),(R (R (R Z7676 u24 24) u88 88) u119 119),(R u52 Z1005 52),(R u52 Z1005 52)⟩,Z2439,Z3707⟩,⟨⟨(R u104 Z397 104),Z6907,(R u104 Z397 104),(R u104 Z397 104)⟩,(R u91 Z1387 91),Z2810,(R Z4894 u8 8)⟩,⟨⟨(R (R Z666 u69 69) u109 109),(R (R (R Z7107 u24 24) u71 71) u88 88),(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,(R u27 Z1560 27),Z3181,Z5368⟩,⟨⟨(R (R Z776 u71 71) u111 111),Z7343,(R (R Z776 u71 71) u111 111),(R (R Z776 u71 71) u111 111)⟩,(R u57 Z2067 57),Z3384,Z5775⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6754,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1113,(R Z7757 u119 119),Z1113,Z1113⟩,Z2573,Z3763⟩,⟨⟨Z481,(R (R Z6971 u24 24) u88 88),Z481,Z481⟩,(R u91 Z1423 91),(R u57 Z2924 57),Z5020⟩,⟨⟨Z684,(R (R Z7139 u71 71) u99 99),Z684,Z684⟩,Z1622,Z3225,(R Z5402 u112 112)⟩,⟨⟨Z814,(R (R (R Z7432 u24 24) u88 88) u119 119),Z814,Z814⟩,(R u108 Z2155 108),Z3447,(R Z5847 u112 112)⟩⟩,⟨⟨⟨Z161,(R (R (R Z6820 u24 24) u88 88) u99 99),Z161,Z161⟩,Z1168,(R u52 Z2652 52),Z3835⟩,⟨⟨(R u91 Z544 91),(R (R Z7004 u99 99) u111 111),(R u91 Z544 91),(R u91 Z544 91)⟩,Z1500,(R u121 Z2974 121),Z5153⟩,⟨⟨Z706,(R (R Z7228 u24 24) u88 88),Z706,Z706⟩,Z1712,Z3277,(R Z5601 u112 112)⟩,⟨⟨Z883,(R (R Z7506 u24 24) u88 88),Z883,Z883⟩,(R (R u108 Z2271 108) u112 112),Z3572,(R (R (R Z6121 u24 24) u71 71) u88 88)⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),(R (R Z6851 u99 99) u111 111),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,Z1330,Z2758,(R Z4227 u112 112)⟩,⟨⟨Z602,(R (R (R Z7056 u24 24) u71 71) u88 88),Z602,Z602⟩,Z1532,Z3052,Z5272⟩,⟨⟨Z723,(R (R Z7263 u99 99) u119 119),Z723,Z723⟩,Z1822,Z3322,(R Z5736 u112 112)⟩,⟨⟨Z930,(R (R Z7640 u24 24) u88 88),Z930,Z930⟩,(R (R (R Z2376 u102 102) u109 109) u112 112),Z3635,(R (R Z6451 u24 24) u88 88)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18545 ok18545)
