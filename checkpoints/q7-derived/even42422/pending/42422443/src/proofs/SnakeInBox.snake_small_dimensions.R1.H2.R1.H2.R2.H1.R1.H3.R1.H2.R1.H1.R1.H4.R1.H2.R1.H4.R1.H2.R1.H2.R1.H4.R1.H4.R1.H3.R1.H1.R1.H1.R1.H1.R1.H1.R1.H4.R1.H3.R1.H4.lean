import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s23754 : Store4 := (node (node (node (node (node (node (lf 1204359) (lf 131953878499386) (lf 1204359) (lf 1204359)) (node (lf 132503030849709) (lf 140749501956224) (lf 132503030849709) (lf 132503030849709)) (node (lf 1135030266232471708) (lf 8781641049076476379150) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 139105067180221) (lf 9445723872015111913552) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 101715631349909) (lf 9150359765465805717532) (lf 101715631349909) (lf 101715631349909)) (node (lf 1531963) (lf 1112510066856788028) (lf 1531963) (lf 1531963)) (node (lf 9076870068535266394278) (lf 1153049057888829544) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 141303419248833)) (node (node (lf 8191210140627843104910) (lf 8855301938875533361192) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 35738221944865) (lf 990869992474640398) (lf 35738221944865) (lf 35738221944865)) (node (lf 69826438291503) (lf 108862389141536) (lf 69826438291503) (lf 69826438291503)) (lf 3211601)) (node (node (lf 128104447402121) (lf 8855301948771138011194) (lf 128104447402121) (lf 128104447402121)) (node (lf 1630351) (lf 1062970467466182748) (lf 1630351) (lf 1630351)) (node (lf 2056403) (lf 8707854098070271393852) (lf 2056403) (lf 2056403)) (lf 116558702215196))) (node (node (node (lf 92369178402950) (lf 17047289982) (lf 92369178402950) (lf 92369178402950)) (node (lf 483379) (lf 1062947927880466446) (lf 483379) (lf 483379)) (node (lf 53332690051105) (lf 10738630688) (lf 53332690051105) (lf 53332690051105)) (node (lf 2089087) (lf 129757942218856) (lf 2089087) (lf 2089087))) (node (node (lf 837756402579759250) (lf 8855301932278463594524) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 68723570860085) (lf 135805659545710) (lf 68723570860085) (lf 68723570860085)) (node (lf 136904835916005) (lf 103364428267546) (lf 136904835916005) (lf 136904835916005)) (lf 3244303)) (node (node (lf 123708011454621) (lf 8486285994806401679404) (lf 123708011454621) (lf 123708011454621)) (node (lf 141300197728417) (lf 130851816931438) (lf 141300197728417) (lf 141300197728417)) (node (lf 62129856913457) (lf 103365904662576) (lf 62129856913457) (lf 62129856913457)) (lf 3318163)) (node (node (lf 163834346553388) (lf 9372026958916594040896) (lf 163834346553388) (lf 163834346553388)) (node (lf 6107619411) (lf 9933275150) (lf 6107619411) (lf 6107619411)) (node (lf 7852433461) (lf 14765555804) (lf 7852433461) (lf 7852433461)) (lf 136350046027806))) (node (node (node (lf 14161240211) (lf 136354877866086) (lf 14161240211) (lf 14161240211)) (node (lf 93696104730989123072213014) (lf 1112497969947000858) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 9445746397716005126304) (lf 108864805699654) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 70927023841377)) (node (node (lf 88521223397525) (lf 9298167905236374257692) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115557138589) (lf 16577708126) (lf 106115557138589) (lf 106115557138589)) (node (lf 9150666052579048063144) (lf 114359544709146) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3162411)) (node (node (lf 15369347241) (lf 8855392013067104190508) (lf 15369347241) (lf 15369347241)) (node (lf 15302557893) (lf 107763951796272) (lf 15302557893) (lf 15302557893)) (node (lf 132507192107185) (lf 114361021104176) (lf 132507192107185) (lf 132507192107185)) (lf 3457393)) (node (node (lf 129754989985965) (lf 9298240000213807661152) (lf 129754989985965) (lf 129754989985965)) (node (lf 134704470204565) (lf 96766553096206) (lf 134704470204565) (lf 134704470204565)) (node (lf 2089207) (lf 1153049061110055016) (lf 2089207) (lf 2089207)) (lf 98967589650476))) (node (node (node (lf 10268893331) (lf 900812294920142876) (lf 10268893331) (lf 10268893331)) (node (lf 4362543157) (lf 135802840809520) (lf 4362543157) (lf 4362543157)) (node (lf 134705812644037) (lf 990906277163663440) (lf 134705812644037) (lf 134705812644037)) (lf 70926084087873)) (node (node (lf 18144022454287) (lf 7822176178857304195102) (lf 18144022454287) (lf 18144022454287)) (node (lf 4228341791) (lf 1062977067421630568) (lf 4228341791) (lf 4228341791)) (node (lf 13429788191944845590572) (lf 8707908122574102265882) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3522875)) (node (node (lf 11745419427) (lf 9150422825756193669166) (lf 11745419427) (lf 11745419427)) (node (lf 114912455598217) (lf 127556503273576) (lf 114912455598217) (lf 114912455598217)) (node (lf 9445818464107209818288) (lf 891820490975920188) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 3416479)) (node (node (lf 8781505959783715618958) (lf 98418102960176) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 104576584825608357357961242) (lf 1153029266276876302) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8523833403) (lf 8781641079862801956934) (lf 8523833403) (lf 8523833403)) (lf 131953073193006)))) (node (node (node (node (lf 9597689991) (lf 13423345728) (lf 9597689991) (lf 9597689991)) (node (lf 106114751766697) (lf 1112477078420455438) (lf 106114751766697) (lf 106114751766697)) (node (lf 69825498701911) (lf 846761402273595418) (lf 69825498701911) (lf 69825498701911)) (node (lf 141304224653501) (lf 8781695128555888640080) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 828750302635278484) (lf 7084333436405832597532) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 138001528627387) (lf 108864805953606) (lf 138001528627387) (lf 138001528627387)) (node (lf 1908841) (lf 87971265249306) (lf 1908841) (lf 1908841)) (lf 9482770506746634698944)) (node (node (lf 53328528793629) (lf 1117002670025932840) (lf 53328528793629) (lf 53328528793629)) (node (lf 96718788228421268288241696) (lf 1071934785767456782) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16175194343) (lf 9445669802431304302624) (lf 16175194343) (lf 16175194343)) (lf 3342673)) (node (node (lf 12416524425) (lf 9150539925943575281722) (lf 12416524425) (lf 12416524425)) (node (lf 1071978771065127054) (lf 1062971566977810526) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 1728691) (lf 13289160774) (lf 1728691) (lf 1728691)) (lf 131951865233436))) (node (node (node (lf 109962438312073) (lf 139652339056726) (lf 109962438312073) (lf 109962438312073)) (node (lf 1466515) (lf 98416626663450) (lf 1466515) (lf 1466515)) (node (lf 70925010313297) (lf 107763951894576) (lf 70925010313297) (lf 70925010313297)) (node (lf 115457138711701987074490430) (lf 140753461313646) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 102265185853586) (lf 1026930676673052700) (lf 102265185853586) (lf 102265185853586)) (node (lf 35738221977645) (lf 16577511494) (lf 35738221977645) (lf 35738221977645)) (node (lf 136904835915977) (lf 8781496940485470027802) (lf 136904835915977) (lf 136904835915977)) (lf 3162395)) (node (node (lf 1008911880453079196) (lf 900818893063749676) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 141300197630113) (lf 10335879194) (lf 141300197630113) (lf 141300197630113)) (node (lf 70926084186217) (lf 13154779184) (lf 70926084186217) (lf 70926084186217)) (lf 3391845)) (node (node (lf 7315267629) (lf 1035953272043389028) (lf 7315267629) (lf 7315267629)) (node (lf 117661972979858) (lf 1071938084704993294) (lf 117661972979858) (lf 117661972979858)) (node (lf 16712114357) (lf 15973515374) (lf 16712114357) (lf 16712114357)) (lf 95668786282536))) (node (node (node (lf 99516339658901) (lf 138555109113976) (lf 99516339658901) (lf 99516339658901)) (node (lf 1515671) (lf 1112510064575086618) (lf 1515671) (lf 1515671)) (node (lf 15504023779) (lf 122058945232990) (lf 15504023779) (lf 15504023779)) (lf 70927023808577)) (node (node (lf 121506572230805) (lf 9150611967044938924060) (lf 121506572230805) (lf 121506572230805)) (node (lf 139100905971869) (lf 16577822828) (lf 139100905971869) (lf 139100905971869)) (node (lf 9150666052578913616040) (lf 120956614574106) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3178801)) (node (node (lf 125355869667490) (lf 8855446056262632734764) (lf 125355869667490) (lf 125355869667490)) (node (lf 21878325319) (lf 1044931879700856880) (lf 21878325319) (lf 21878325319)) (node (lf 141303419347177) (lf 8781587024572645507120) (lf 141303419347177) (lf 141303419347177)) (lf 3506547)) (node (node (lf 7449485359) (lf 8855473108646722584676) (lf 7449485359) (lf 7449485359)) (node (lf 1098999269653250196) (lf 103363622961166) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 13872528070710259515496) (lf 8191291226307494019142) (lf 13872528070710259515496) (lf 13872528070710259515496)) (lf 116559775957036))) (node (node (node (lf 10671546515) (lf 9150341751067296202780) (lf 10671546515) (lf 10671546515)) (node (lf 8120639529) (lf 12013928496) (lf 8120639529) (lf 8120639529)) (node (lf 16443613413) (lf 1153035863749296208) (lf 16443613413) (lf 16443613413)) (lf 141304358969537)) (node (node (lf 86441664369572614550798358) (lf 9150539910550412492830) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12953575611) (lf 1153049059969204328) (lf 12953575611) (lf 12953575611)) (node (lf 139104396091565) (lf 8117360113933724549152) (lf 139104396091565) (lf 139104396091565)) (lf 3408193)) (node (node (lf 15503515783) (lf 9298023799943902789678) (lf 15503515783) (lf 15503515783)) (node (lf 936859236700815496) (lf 13288669254) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1007715) (lf 108864268189756) (lf 1007715) (lf 1007715)) (lf 3383707)) (node (node (lf 35737416622125) (lf 108863664750662) (lf 35737416622125) (lf 35737416622125)) (node (lf 68725987057749) (lf 8560181040999756775438) (lf 68725987057749) (lf 68725987057749)) (node (lf 17114816699) (lf 8781650087062056714310) (lf 17114816699) (lf 17114816699)) (lf 102266661453876)))) (node (node (node (node (lf 13355835527) (lf 138551351017536) (lf 13355835527) (lf 13355835527)) (node (lf 864788446912544936) (lf 107764153171982) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 52232909938719) (lf 10335977498) (lf 52232909938719) (lf 52232909938719)) (node (lf 139104664395965) (lf 127558113624156) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 32437673631771) (lf 900822190524940316) (lf 32437673631771) (lf 32437673631771)) (node (lf 1126003273486450842) (lf 2023620) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 66528037642343) (lf 6936768489915630878746) (lf 66528037642343) (lf 66528037642343)) (lf 3383707)) (node (node (lf 10625756967207516225564) (lf 9150611973642008690728) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 141300197744829) (lf 103364026236988) (lf 141300197744829) (lf 141300197744829)) (node (lf 1144046262788341934) (lf 129753110380576) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 3424599)) (node (node (lf 128104984289417) (lf 1080973874617516096) (lf 128104984289417) (lf 128104984289417)) (node (lf 22549495889) (lf 1153049057083523176) (lf 22549495889) (lf 22549495889)) (node (lf 8121131109) (lf 1071965576119566406) (lf 8121131109) (lf 8121131109)) (lf 92369580261406))) (node (node (node (lf 18119770127) (lf 136354475212896) (lf 18119770127) (lf 18119770127)) (node (lf 1387172460931489842) (lf 1466516) (lf 1387172460931489842) (lf 1387172460931489842)) (node (lf 12987084341976450695200) (lf 1044931880506163248) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 9445881521099734106334) (lf 8707908159957497610334) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 4093878299) (lf 8412670146501176623132) (lf 4093878299) (lf 4093878299)) (node (lf 68723570745373) (lf 1112518863621029958) (lf 68723570745373) (lf 68723570745373)) (node (lf 132506789388489) (lf 990899680496549914) (lf 132506789388489) (lf 132506789388489)) (lf 3490077)) (node (node (lf 1859747) (lf 9297996777246626889772) (lf 1859747) (lf 1859747)) (node (lf 9445602264933595480224) (lf 1071941382837223450) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 62129722499121) (lf 1062957276011003952) (lf 62129722499121) (lf 62129722499121)) (lf 3178861)) (node (node (lf 4094042157) (lf 1117019164847833190) (lf 4094042157) (lf 4094042157)) (node (lf 186924762046546) (lf 8559982882616152113166) (lf 186924762046546) (lf 186924762046546)) (node (lf 16443547861) (lf 1062970471492714588) (lf 16443547861) (lf 16443547861)) (lf 123156577386536))) (node (node (node (lf 810733705035423890) (lf 6346391615862070296604) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 1466519) (lf 1112516661644951578) (lf 1466519) (lf 1466519)) (node (lf 64328745951333) (lf 140750642905216) (lf 64328745951333) (lf 64328745951333)) (lf 70926889590897)) (node (node (lf 121508719763613) (lf 9150620974244193681436) (lf 121508719763613) (lf 121508719763613)) (node (lf 9298023808194401697948) (lf 1112516666074136668) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 909419) (lf 130852219371546) (lf 909419) (lf 909419)) (lf 3391797)) (node (node (lf 1368103) (lf 9150666019036560490540) (lf 1368103) (lf 1368103)) (node (lf 127007083520135) (lf 12617580604) (lf 127007083520135) (lf 127007083520135)) (node (lf 141303419347121) (lf 129754184122416) (lf 141303419347121) (lf 141303419347121)) (lf 3424633)) (node (node (lf 97318524477583) (lf 9150666050922397696102) (lf 97318524477583) (lf 97318524477583)) (node (lf 1108007568553951430) (lf 891820487888912398) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1153058410315284712) (lf 122059079008326) (lf 1153058410315284712) (lf 1153058410315284712)) (lf 136350985551916))) (node (node (node (lf 14429642887) (lf 6641602571436743295004) (lf 14429642887) (lf 14429642887)) (node (lf 16711622837) (lf 1044933531652653104) (lf 16711622837) (lf 16711622837)) (node (lf 1892455) (lf 17181081728) (lf 1892455) (lf 1892455)) (lf 141304224751841)) (node (node (lf 122606352326811) (lf 8264925063722461151272) (lf 122606352326811) (lf 122606352326811)) (node (lf 12819325103) (lf 1153051258992459884) (lf 12819325103) (lf 12819325103)) (node (lf 131957302001836) (lf 8117414157129253093408) (lf 131957302001836) (lf 131957302001836)) (lf 3211591)) (node (node (lf 1333122667527872550) (lf 8486529190285791756334) (lf 1333122667527872550) (lf 1333122667527872550)) (node (lf 1044949476249731208) (lf 14765064284) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 2056437) (lf 114361826410556) (lf 2056437) (lf 2056437)) (lf 86871887822876)) (node (node (lf 62126769446959) (lf 135804451094620) (lf 62126769446959) (lf 62126769446959)) (node (lf 12839492374438441861204) (lf 9445669792535699652622) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 70926889492541) (lf 122059750096976) (lf 70926889492541) (lf 70926889492541)) (lf 131953475846196)))) (node (node (node (node (lf 92919001325703) (lf 15436677222) (lf 92919001325703) (lf 92919001325703)) (node (lf 1080969475564880040) (lf 990890333842407438) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 1144037465621446814) (lf 1153006176935346202) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 9445872513900345000124) (lf 127558247841886) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1270064574955225115) (lf 9150422815860589019164) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 35738222026797) (lf 127556503625832) (lf 35738222026797) (lf 35738222026797)) (node (lf 62129454227497) (lf 8191147086930162090010) (lf 62129454227497) (lf 62129454227497)) (lf 3293453)) (node (node (lf 106113677910169) (lf 9298275998224501112872) (lf 106113677910169) (lf 106113677910169)) (node (lf 106115557171377) (lf 120956212281436) (lf 106115557171377) (lf 106115557171377)) (node (lf 62129856946257) (lf 8707854082677108604960) (lf 62129856946257) (lf 62129856946257)) (lf 3277149)) (node (node (lf 7181131821) (lf 9371954901322555981888) (lf 7181131821) (lf 7181131821)) (node (lf 16175079633) (lf 720657313769455630) (lf 16175079633) (lf 16175079633)) (node (lf 8389566549) (lf 999913479639646288) (lf 8389566549) (lf 8389566549)) (lf 116558836432926))) (node (node (node (lf 10403094675) (lf 131956697071716) (lf 10403094675) (lf 10403094675)) (node (lf 16443154581) (lf 806241100657721370) (lf 16443154581) (lf 16443154581)) (node (lf 141302345375905) (lf 12617678908) (lf 141302345375905) (lf 141302345375905)) (lf 9408965512754617893054)) (node (node (lf 6241394717) (lf 9371909845535072895004) (lf 6241394717) (lf 6241394717)) (node (lf 103916399665309) (lf 16577593424) (lf 103916399665309) (lf 103916399665309)) (node (lf 136905372803273) (lf 1071964473789366298) (lf 136905372803273) (lf 136905372803273)) (lf 3326241)) (node (node (lf 12148121763) (lf 1026930677746794540) (lf 12148121763) (lf 12148121763)) (node (lf 125358554284229) (lf 999887087334047776) (lf 125358554284229) (lf 125358554284229)) (node (lf 70926083956785) (lf 8117459201921619902512) (lf 70926083956785) (lf 70926083956785)) (lf 3162479)) (node (node (lf 12685025453) (lf 8486529217773582450784) (lf 12685025453) (lf 12685025453)) (node (lf 117112149942421) (lf 87970459942926) (lf 117112149942421) (lf 117112149942421)) (node (lf 1040503) (lf 1071978770259099742) (lf 1040503) (lf 1040503)) (lf 136350717116456))) (node (node (node (lf 954862087519273109) (lf 9297870667660967264284) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 1368215) (lf 16577200160) (lf 1368215) (lf 1368215)) (node (lf 15906676963) (lf 1044943975134068806) (lf 15906676963) (lf 15906676963)) (lf 70926889525313)) (node (node (lf 990895282853224602) (lf 9372026939125384740892) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1564735) (lf 1044957171353976926) (lf 1564735) (lf 1564735)) (node (lf 68727060930661) (lf 8707854079378573721626) (lf 68727060930661) (lf 68727060930661)) (lf 3522869)) (node (node (lf 11342766243) (lf 7084360467899201519662) (lf 11342766243) (lf 11342766243)) (node (lf 110514274869385) (lf 108864805601350) (lf 110514274869385) (lf 110514274869385)) (node (lf 132506789224625) (lf 8560280138883256778800) (lf 132506789224625) (lf 132506789224625)) (lf 3187075)) (node (node (lf 855780697969049742) (lf 9372081028500401651824) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 9076798001593970114710) (lf 999906878946000910) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153058410315186360) (lf 140750776959046) (lf 1153058410315186360) (lf 1153058410315186360)) (lf 102266258800686))) (node (node (node (lf 88520954929301) (lf 8264916049926136627228) (lf 88520954929301) (lf 88520954929301)) (node (lf 12416524441) (lf 891816092325429308) (lf 12416524441) (lf 12416524441)) (node (lf 131407277777123) (lf 1071977667526246492) (lf 131407277777123) (lf 131407277777123)) (lf 141304224555201)) (node (node (lf 105014032031887) (lf 900822191330246696) (lf 105014032031887) (lf 105014032031887)) (node (lf 17114325167) (lf 720654014831919118) (lf 17114325167) (lf 17114325167)) (node (lf 69826572574827) (lf 13154648096) (lf 69826572574827) (lf 69826572574827)) (lf 3195211)) (node (node (lf 11879653543) (lf 9298276001523035996206) (lf 11879653543) (lf 11879653543)) (node (lf 1958097) (lf 15973023854) (lf 1958097) (lf 1958097)) (node (lf 2056439) (lf 129754989428796) (lf 2056439) (lf 2056439)) (lf 98966515908636)) (node (node (lf 11216124826914795126824) (lf 129754385678444) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 139103322218709) (lf 129751902421006) (lf 139103322218709) (lf 139103322218709)) (node (lf 114852675792889672658419772) (lf 140751448047696) (lf 114852675792889672658419772) (lf 114852675792889672658419772)) (lf 116560715481146))))) (node (node (node (node (node (lf 1335431) (lf 136351925076026) (lf 1335431) (lf 1335431)) (node (lf 106114751783081) (lf 98416223961102) (lf 106114751783081) (lf 106114751783081)) (node (lf 138553499295900) (lf 8560289127390813863950) (lf 138553499295900) (lf 138553499295900)) (node (lf 139105067049149) (lf 8781650092559614853200) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 101715094446217) (lf 9297933718055750565916) (lf 101715094446217) (lf 101715094446217)) (node (lf 4094124059) (lf 1044938479656304700) (lf 4094124059) (lf 4094124059)) (node (lf 9076843046387410583718) (lf 6936696432321592819738) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 9482770506747171700960)) (node (node (lf 8191210140627843072142) (lf 1026930677478359080) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 70922862567473) (lf 999877191729397774) (lf 70922862567473) (lf 70922862567473)) (node (lf 13503584177088541573222) (lf 114359947362336) (lf 13503584177088541573222) (lf 13503584177088541573222)) (lf 3244369)) (node (node (lf 12416589993) (lf 1035937877941076026) (lf 12416589993) (lf 12416589993)) (node (lf 1958111) (lf 1071977666720940124) (lf 1958111) (lf 1958111)) (node (lf 2056371) (lf 8781641074365243818044) (lf 2056371) (lf 2056371)) (lf 123155772080156))) (node (node (node (lf 109961364447366) (lf 123159530176596) (lf 109961364447366) (lf 109961364447366)) (node (lf 1482931) (lf 1112518859862933518) (lf 1482931) (lf 1482931)) (node (lf 70925010329681) (lf 999887088139354144) (lf 70925010329681) (lf 70925010329681)) (node (lf 70927023726687) (lf 130857453863016) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 86871888846994) (lf 9150449837458353291292) (lf 86871888846994) (lf 86871888846994)) (node (lf 33539064438813) (lf 140750643159168) (lf 33539064438813) (lf 33539064438813)) (node (lf 128108608659625) (lf 8117414153830718210074) (lf 128108608659625) (lf 128108608659625)) (lf 3260687)) (node (node (lf 123708011454617) (lf 9150368781461153497132) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115288670369) (lf 140747421581440) (lf 106115288670369) (lf 106115288670369)) (node (lf 70926084202577) (lf 8707709976285125509168) (lf 70926084202577) (lf 70926084202577)) (lf 3342687)) (node (node (lf 1417261) (lf 9298276011418640646208) (lf 1417261) (lf 1417261)) (node (lf 14430150867) (lf 990873291412176910) (lf 14430150867) (lf 14430150867)) (node (lf 16980582645) (lf 14899773534) (lf 16980582645) (lf 16980582645)) (lf 138549069316126))) (node (node (node (lf 7748434236364146507923) (lf 136355548954736) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1515699) (lf 12013748250) (lf 1515699) (lf 1515699)) (node (lf 1153045214564843680) (lf 114362363838544) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 70927023841345)) (node (node (lf 103914654638235) (lf 9371954881531346681884) (lf 103914654638235) (lf 103914654638235)) (node (lf 139101174472885) (lf 15570722920) (lf 139101174472885) (lf 139101174472885)) (node (lf 8855486620552901755048) (lf 8117504225823265783834) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3195179)) (node (node (lf 15369412777) (lf 8265105209906579554348) (lf 15369412777) (lf 15369412777)) (node (lf 1630279) (lf 11812274224) (lf 1630279) (lf 1630279)) (node (lf 132507192074449) (lf 8117504237917893689392) (lf 132507192074449) (lf 132507192074449)) (lf 3482023)) (node (node (lf 1433647) (lf 9372026976508780085344) (lf 1433647) (lf 1433647)) (node (lf 1098999269653364932) (lf 8117360104038119899150) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2023655) (lf 1071986466840494188) (lf 2023655) (lf 2023655)) (lf 102266124582956))) (node (node (node (lf 10671562903) (lf 8412471988117571960860) (lf 10671562903) (lf 10671562903)) (node (lf 3825639449) (lf 891811144321777712) (lf 3825639449) (lf 3825639449)) (node (lf 16443580645) (lf 1044949472692207696) (lf 16443580645) (lf 16443580645)) (lf 141304359002361)) (node (node (lf 52229017165851) (lf 7895981169550786134046) (lf 52229017165851) (lf 52229017165851)) (node (lf 8523341883) (lf 1112518865902731368) (lf 8523341883) (lf 8523341883)) (node (lf 13429788193594314358828) (lf 9445777885523826507802) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3178813)) (node (node (lf 15503515811) (lf 9297996778346138517550) (lf 15503515811) (lf 15503515811)) (node (lf 128106595131529) (lf 129755526529132) (lf 128106595131529) (lf 128106595131529)) (node (lf 9445818464106941382832) (lf 13154877500) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 3441021)) (node (node (lf 1071961176664227982) (lf 135801498304560) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1810525) (lf 108861181181966) (lf 1810525) (lf 1810525)) (node (lf 8255135803) (lf 9445723866517553774662) (lf 8255135803) (lf 8255135803)) (lf 136351119769646)))) (node (node (node (node (lf 10134560903) (lf 123158187999296) (lf 10134560903) (lf 10134560903)) (node (lf 132503030833321) (lf 806241099852414990) (lf 132503030833321) (lf 132503030833321)) (node (lf 53332690001951) (lf 107762475499546) (lf 53332690001951) (lf 53332690001951)) (node (lf 141304224522429) (lf 9445777915210640457808) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 828746454143238280) (lf 900815593455075356) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 138001394393243) (lf 135802975191110) (lf 138001394393243) (lf 138001394393243)) (node (lf 62129454243941) (lf 8117288053041151606810) (lf 62129454243941) (lf 62129454243941)) (lf 9482770504547611443392)) (node (node (lf 53330676293663) (lf 9298167911833444024360) (lf 53330676293663) (lf 53330676293663)) (node (lf 96718788228421268019740704) (lf 84672328564762) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 17114734831) (lf 120957017227296) (lf 17114734831) (lf 17114734831)) (lf 3375445)) (node (node (lf 15637881001) (lf 9150611983537613340730) (lf 15637881001) (lf 15637881001)) (node (lf 1712209) (lf 1153043559525384286) (lf 1712209) (lf 1712209)) (node (lf 9224480056518695862450) (lf 990900782826750022) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 136349911810076))) (node (node (node (lf 17985536028) (lf 125359358771296) (lf 17985536028) (lf 17985536028)) (node (lf 11363716799950966136882) (lf 98418103058480) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 53332555735073) (lf 891809493175287856) (lf 53332555735073) (lf 53332555735073)) (node (lf 141304358985919) (lf 9445732885811436437596) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 1286173) (lf 1035937875927810076) (lf 1286173) (lf 1286173)) (node (lf 68723839311925) (lf 1112510067527876678) (lf 68723839311925) (lf 68723839311925)) (node (lf 136904835915945) (lf 891820488694218778) (lf 136904835915945) (lf 136904835915945)) (lf 3195163)) (node (node (lf 1008911880453079192) (lf 8855247897879028072492) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 7121298999747529801888) (lf 990876589544407066) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 62129722695761) (lf 990899681972944944) (lf 62129722695761) (lf 62129722695761)) (lf 3359079)) (node (node (lf 499757) (lf 1080989268317175908) (lf 499757) (lf 499757)) (node (lf 1744981) (lf 6936669404126758780942) (lf 1744981) (lf 1744981)) (node (lf 16980549861) (lf 17181474944) (lf 16980549861) (lf 16980549861)) (lf 102265856147496))) (node (node (node (lf 117108525703317) (lf 139654620758136) (lf 117108525703317) (lf 117108525703317)) (node (lf 2023609) (lf 999897533902471194) (lf 2023609) (lf 2023609)) (node (lf 15504007331) (lf 127556503371880) (lf 15504007331) (lf 15504007331)) (lf 70927023743073)) (node (node (lf 121508719730843) (lf 9298185919634883772444) (lf 121508719730843) (lf 121508719730843)) (node (lf 139100905906333) (lf 15973376110) (lf 139100905906333) (lf 139100905906333)) (node (lf 7449976939) (lf 122056126218266) (lf 7449976939) (lf 7449976939)) (lf 3211569)) (node (node (lf 125356406538402) (lf 9150593961442522431532) (lf 125356406538402) (lf 125356406538402)) (node (lf 15503794375) (lf 1062946278210371632) (lf 15503794375) (lf 15503794375)) (node (lf 132507057856721) (lf 120958090969136) (lf 132507057856721) (lf 132507057856721)) (lf 3252619)) (node (node (lf 61026184060943) (lf 9150621013826612281444) (lf 61026184060943) (lf 61026184060943)) (node (lf 1761367) (lf 8117414147233648443406) (lf 1761367) (lf 1761367)) (node (lf 113643749955258445950943288) (lf 8560226107782356140102) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 123156845821996))) (node (node (node (lf 14429642899) (lf 9297915703657241051164) (lf 14429642899) (lf 14429642899)) (node (lf 12953526453) (lf 16577331248) (lf 12953526453) (lf 12953526453)) (node (lf 15906676933) (lf 15570468968) (lf 15906676933) (lf 15906676933)) (lf 141304358904033)) (node (node (lf 88521357615255) (lf 8855473070163815612446) (lf 88521357615255) (lf 88521357615255)) (node (lf 12953575599) (lf 1153057309863182440) (lf 12953575599) (lf 12953575599)) (node (lf 139104127590573) (lf 8560081971703559094304) (lf 139104127590573) (lf 139104127590573)) (lf 3440961)) (node (node (lf 8486285992611741450374) (lf 1026930677881012270) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8560226109437932765320) (lf 1044943974328762438) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 811091) (lf 8117459208518689669180) (lf 811091) (lf 811091)) (lf 3408255)) (node (node (lf 62125695688749) (lf 114361222889552) (lf 62125695688749) (lf 62125695688749)) (node (lf 53332555767837) (lf 8781541969884674048014) (lf 53332555767837) (lf 53332555767837)) (node (lf 139654890217658) (lf 8781695123058330501190) (lf 139654890217658) (lf 139654890217658)) (lf 105565196386356)))) (node (node (node (node (lf 13355901063) (lf 139650862661696) (lf 13355901063) (lf 13355901063)) (node (lf 8855301943827497320616) (lf 891811142040076302) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 69825364418591) (lf 990876590349713434) (lf 69825364418591) (lf 69825364418591)) (node (lf 139104127525053) (lf 129757136912476) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 50029859676187) (lf 7822257242551085383708) (lf 50029859676187) (lf 50029859676187)) (node (lf 1126004372998078618) (lf 120959433859164) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 62129454243881) (lf 882802294323019802) (lf 62129454243881) (lf 62129454243881)) (lf 3178765)) (node (node (lf 10625756967207516225560) (lf 8855473075661373751336) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 106115691323553) (lf 108861584375878) (lf 106115691323553) (lf 106115691323553)) (node (lf 1974385) (lf 130852622024736) (lf 1974385) (lf 1974385)) (lf 3490139)) (node (node (lf 128105521160329) (lf 8855446067257749012544) (lf 128105521160329) (lf 128105521160329)) (node (lf 184725470445649) (lf 1071986462813962348) (lf 184725470445649) (lf 184725470445649)) (node (lf 8121131093) (lf 1153030369412382790) (lf 8121131093) (lf 8121131093)) (lf 94568603549726))) (node (node (node (lf 148437157003279) (lf 138553498501216) (lf 148437157003279) (lf 148437157003279)) (node (lf 12685090997) (lf 127555362521192) (lf 12685090997) (lf 12685090997)) (node (lf 12987084341976316379168) (lf 1071953478270435376) (lf 12987084341976316379168) (lf 12987084341976316379168)) (node (lf 9445881521099734106302) (lf 8781695136252470034526) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 6241361947) (lf 9150539909450900865052) (lf 6241361947) (lf 6241361947)) (node (lf 95509714830349899919622172) (lf 1112519963132674118) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 132506789388457) (lf 999906879751307290) (lf 132506789388457) (lf 132506789388457)) (lf 3440927)) (node (node (lf 11611218083) (lf 900825490133614636) (lf 11611218083) (lf 11611218083)) (node (lf 9445602264933327044768) (lf 846764700003172384) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 70926084153425) (lf 1071964475265761328) (lf 70926084153425) (lf 70926084153425)) (lf 3195245)) (node (node (lf 59927477755949) (lf 1117024662405972080) (lf 59927477755949) (lf 59927477755949)) (node (lf 186924762103893) (lf 8707556835206096961550) (lf 186924762103893) (lf 186924762103893)) (node (lf 16443547829) (lf 1071977670747471964) (lf 16443547829) (lf 16443547829)) (lf 125355600674856))) (node (node (node (lf 954848893111279762) (lf 7895918118056491204636) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 1564839) (lf 1071955127940530202) (lf 1564839) (lf 1564839)) (node (lf 13134604257418583777378) (lf 936857584076980294) (lf 13134604257418583777378) (lf 13134604257418583777378)) (lf 70926889590881)) (node (node (lf 121508719730837) (lf 9298194926834138529820) (lf 121508719730837) (lf 121508719730837)) (node (lf 9298023808194401632412) (lf 1112518865097424988) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1941613) (lf 140747824168986) (lf 1941613) (lf 1941613)) (lf 3424565)) (node (node (lf 3154452519) (lf 9372026947921477763116) (lf 3154452519) (lf 3154452519)) (node (lf 127008023044231) (lf 990895281242079292) (lf 127008023044231) (lf 127008023044231)) (node (lf 132507057660081) (lf 130853695766576) (lf 132507057660081) (lf 132507057660081)) (lf 3449251)) (node (node (lf 131403519221927) (lf 9372026979807314968678) (lf 131403519221927) (lf 131403519221927)) (node (lf 1108007568553951382) (lf 936856484162699278) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9445854497302812360888) (lf 127556637229126) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 138550008840236))) (node (node (node (lf 7895918115861830975622) (lf 6862963500321660567580) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12953526441) (lf 1062947930162167856) (lf 12953526441) (lf 12953526441)) (node (lf 57731273482311) (lf 999920073488187484) (lf 57731273482311) (lf 57731273482311)) (lf 141304224751809)) (node (node (lf 88521357582479) (lf 8486285992607378423848) (lf 88521357582479) (lf 88521357582479)) (node (lf 12819325087) (lf 1153052358504087662) (lf 12819325087) (lf 12819325087)) (node (lf 138554573168812) (lf 8560136014899087638560) (lf 138554573168812) (lf 138554573168812)) (lf 3227975)) (node (node (lf 1333122668064743462) (lf 9150620984139798331438) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 22146793562) (lf 14899282014) (lf 22146793562) (lf 22146793562)) (node (lf 2007267) (lf 120958896275516) (lf 2007267) (lf 2007267)) (lf 92369446043676)) (node (node (lf 35737416605737) (lf 122057804283998) (lf 35737416605737) (lf 35737416605737)) (node (lf 12839366271999406669852) (lf 120955809267726) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 70926889361469) (lf 127557308317776) (lf 70926889361469) (lf 70926889361469)) (lf 138550545711156)))) (node (node (node (node (lf 110511187370119) (lf 16107765872) (lf 110511187370119) (lf 110511187370119)) (node (lf 1080969475564863656) (lf 999897533097164814) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 1843297) (lf 792721505279934496) (lf 1843297) (lf 1843297)) (node (lf 9445872513899808129212) (lf 129757271130206) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10404369013426501156891) (lf 9297996768450533867548) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 68723839311931) (lf 135805256892520) (lf 68723839311931) (lf 68723839311931)) (node (lf 66527500738601) (lf 8560081968405024210970) (lf 66527500738601) (lf 66527500738601)) (lf 3326221)) (node (node (lf 123705863954585) (lf 9372080988917983051816) (lf 123705863954585) (lf 123705863954585)) (node (lf 106115557171361) (lf 122055723909214) (lf 106115557171361) (lf 106115557171361)) (node (lf 62129856946225) (lf 9445723845626832846880) (lf 62129856946225) (lf 62129856946225)) (lf 3342685)) (node (node (lf 163831125229612) (lf 8855464081656258527296) (lf 163831125229612) (lf 163831125229612)) (node (lf 132506252353737) (lf 107762072797198) (lf 132506252353737) (lf 132506252353737)) (node (lf 8389566517) (lf 1044949475913433168) (lf 8389566517) (lf 8389566517)) (lf 117658348077086))) (node (node (node (lf 14161191059) (lf 136354743648356) (lf 14161191059) (lf 14161191059)) (node (lf 9002857885867424759956) (lf 846775146571595802) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1153045214564942032) (lf 990895282047385660) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 2105473)) (node (node (lf 51131384602653) (lf 8412724189696705167388) (lf 51131384602653) (lf 51131384602653)) (node (lf 139100906021045) (lf 1112516665268830288) (lf 139100906021045) (lf 139100906021045)) (node (lf 132506789159081) (lf 1153029267082182682) (lf 132506789159081) (lf 132506789159081)) (lf 3408169)) (node (node (lf 15369347235) (lf 1035937877001551916) (lf 15369347235) (lf 15369347235)) (node (lf 14228717765) (lf 1044923083607834656) (lf 14228717765) (lf 14228717765)) (node (lf 111225898279995991999184944) (lf 8191246178216592326704) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (lf 3211631)) (node (node (lf 15906250925) (lf 8855464099248444571744) (lf 15906250925) (lf 15906250925)) (node (lf 134705007206597) (lf 8117288046444081840142) (lf 134705007206597) (lf 134705007206597)) (node (lf 974951) (lf 1153043563551916126) (lf 974951) (lf 974951)) (lf 138549740404776))) (node (node (node (lf 1237015) (lf 9371657643955939688476) (lf 1237015) (lf 1237015)) (node (lf 2023591) (lf 1112510064977739808) (lf 2023591) (lf 2023591)) (node (lf 15369789637) (lf 1062958373643583558) (lf 15369789637) (lf 15369789637)) (lf 70926621089889)) (node (node (lf 990895282651873428) (lf 9298275991627431346204) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4362592315) (lf 1112518865231642718) (lf 4362592315) (lf 4362592315)) (node (lf 13429788193594314408036) (lf 8781641055673546145818) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3359031)) (node (node (lf 11745435815) (lf 9150395804158429397038) (lf 11745435815) (lf 11745435815)) (node (lf 114912455614601) (lf 114362363740240) (lf 114912455614601) (lf 114912455614601)) (node (lf 141303419117745) (lf 8781641067768174051376) (lf 141303419117745) (lf 141303419117745)) (lf 3219847)) (node (node (lf 1071961176731410598) (lf 98415821258766) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 6376104027) (lf 1044942875219787790) (lf 6376104027) (lf 6376104027)) (node (lf 8523849851) (lf 8191345269503022563398) (lf 8523849851) (lf 8523849851)) (lf 105564793733166))) (node (node (node (lf 84122774184073) (lf 8412490002516081475612) (lf 84122774184073) (lf 84122774184073)) (node (lf 16711622825) (lf 12617932860) (lf 16711622825) (lf 16711622825)) (node (lf 128108608643271) (lf 1153042460819062876) (lf 128108608643271) (lf 128108608643271)) (lf 141303956250849)) (node (node (lf 7010483411371519295630) (lf 7822257249148155150376) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 17114325151) (lf 846754804398522382) (lf 17114325151) (lf 17114325151)) (node (lf 62129856929839) (lf 990899680899203104) (lf 62129856929839) (lf 62129856929839)) (lf 3293515)) (node (node (lf 11342766217) (lf 8855274923874838855732) (lf 11342766217) (lf 11342766217)) (node (lf 1712271) (lf 17180983424) (lf 1712271) (lf 1712271)) (node (lf 2023635) (lf 130854501072956) (lf 2023635) (lf 2023635)) (lf 102265050841116)) (node (node (lf 11216124835161333678124) (lf 135805524836460) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 139103322218653) (lf 130851414065166) (lf 139103322218653) (lf 139103322218653)) (node (lf 114852675792889672658288700) (lf 8191345275000580702288) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 123157785346106))))) (node (node (node (node (node (lf 1335443) (lf 138550948364346) (lf 1335443) (lf 1335443)) (node (lf 132503030849705) (lf 806229005224329230) (lf 132503030849705) (lf 132503030849705)) (node (lf 138553297895580) (lf 8781695092272004923406) (lf 138553297895580) (lf 138553297895580)) (node (lf 141304224719085) (lf 9445732879214366670928) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 101715631349897) (lf 9371720694350722990108) (lf 101715631349897) (lf 101715631349897)) (node (lf 94905178124558541550665754) (lf 1112516663926652988) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9076870068535266164902) (lf 882793498229866522) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 9482770506747171700928)) (node (node (lf 8191210140077751713934) (lf 1035937876733116456) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 70922862567457) (lf 1044913188003184654) (lf 70922862567457) (lf 70922862567457)) (node (lf 13503521126143666995246) (lf 8117504229121800667168) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 3260753)) (node (node (lf 11879653513) (lf 8412670162993851039802) (lf 11879653513) (lf 11879653513)) (node (lf 1826959) (lf 1153042460013756508) (lf 1826959) (lf 1826959)) (node (lf 1859795) (lf 8707908141265799938108) (lf 1859795) (lf 1859795)) (lf 125354795368476))) (node (node (node (lf 109962438189190) (lf 138552693194836) (lf 109962438189190) (lf 109962438189190)) (node (lf 1532083) (lf 1071955127135223822) (lf 1532083) (lf 1532083)) (node (lf 53332689952801) (lf 1044923084413141024) (lf 53332689952801) (lf 53332689952801)) (node (lf 115457138711704186634747966) (lf 130857722298476) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 102265185861787) (lf 954873082634993692) (lf 102265185861787) (lf 102265185861787)) (node (lf 68723570860077) (lf 140754065850496) (lf 68723570860077) (lf 68723570860077)) (node (lf 132506789404873) (lf 8560136011600552755226) (lf 132506789404873) (lf 132506789404873)) (lf 3326223)) (node (node (lf 864779649745649816) (lf 9371729710346070769708) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 141300197695665) (lf 792718205939744794) (lf 141300197695665) (lf 141300197695665)) (node (lf 70926084202545) (lf 891820490170613808) (lf 70926084202545) (lf 70926084202545)) (lf 3490145)) (node (node (lf 4094042157) (lf 9372062987713613070400) (lf 4094042157) (lf 4094042157)) (node (lf 14295916691) (lf 999880490666934286) (lf 14295916691) (lf 14295916691)) (node (lf 16712114405) (lf 15570862184) (lf 16712114405) (lf 16712114405)) (lf 139648580960286))) (node (node (node (lf 99516071190675) (lf 138554572243056) (lf 99516071190675) (lf 99516071190675)) (node (lf 1564857) (lf 16577151002) (lf 1564857) (lf 1564857)) (node (lf 1153045214430625952) (lf 1605780) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 70927023808625)) (node (node (lf 121506840682651) (lf 8486529180390187106332) (lf 121506840682651) (lf 121506840682651)) (node (lf 139101174472877) (lf 16577790056) (lf 139101174472877) (lf 139101174472877)) (node (lf 9150634525732254580904) (lf 8560226083593100328986) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3309867)) (node (node (lf 15369412781) (lf 8855401020266358947884) (lf 15369412781) (lf 15369412781)) (node (lf 179227241136199) (lf 990888684172312624) (lf 179227241136199) (lf 179227241136199)) (node (lf 132507192074417) (lf 8191291214212866113584) (lf 132507192074417) (lf 132507192074417)) (lf 3359091)) (node (node (lf 4228259887) (lf 9298276029010826690656) (lf 4228259887) (lf 4228259887)) (node (lf 990909030104334484) (lf 882808890587578382) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2023639) (lf 1153052359644938350) (lf 2023639) (lf 2023639)) (lf 105564659515436))) (node (node (node (lf 10268893319) (lf 8486258964412544385052) (lf 10268893319) (lf 10268893319)) (node (lf 8120639541) (lf 1112497971423395888) (lf 8120639541) (lf 8120639541)) (node (lf 15638241477) (lf 1062963871201722448) (lf 15638241477) (lf 15638241477)) (lf 141304359002305)) (node (node (lf 52229017165839) (lf 8264916051025648255006) (lf 52229017165839) (lf 52229017165839)) (node (lf 4228243487) (lf 1071984266676387944) (lf 4228243487) (lf 4228243487)) (node (lf 139104396091621) (lf 882802294725672992) (lf 139104396091621) (lf 139104396091621)) (lf 3350935)) (node (node (lf 11745419399) (lf 8265006131814288850990) (lf 11745419399) (lf 11745419399)) (node (lf 128107132035209) (lf 130855038156910) (lf 128107132035209) (lf 128107132035209)) (node (lf 9445818463007429755056) (lf 1044942878306795580) (lf 9445818463007429755056) (lf 9445818463007429755056)) (lf 3539325)) (node (node (lf 1450033) (lf 103366106611772) (lf 1450033) (lf 1450033)) (node (lf 68725987057755) (lf 8117459183229922230286) (lf 68725987057755) (lf 68725987057755)) (node (lf 17114833147) (lf 8560289158177139441734) (lf 17114833147) (lf 17114833147)) (lf 138550143057966)))) (node (node (node (node (lf 11208302727) (lf 131954281152576) (lf 11208302727) (lf 11208302727)) (node (lf 132504104607917) (lf 846775145766289422) (lf 132504104607917) (lf 132504104607917)) (node (lf 69825498701855) (lf 891797398547382298) (lf 69825498701855) (lf 69825498701855)) (node (lf 139104664527069) (lf 9445804936808404729936) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 828750302635278472) (lf 8412499009715336232988) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 855787295844221082) (lf 135803646279760) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 66527500755045) (lf 8560009910810986151962) (lf 66527500755045) (lf 66527500755045)) (lf 3318163)) (node (node (lf 53330676293661) (lf 8486529186987256873000) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115691421873) (lf 87970863448096) (lf 106115691421873) (lf 106115691421873)) (node (lf 16175194287) (lf 122056528871456) (lf 16175194287) (lf 16175194287)) (lf 3391829)) (node (node (lf 15637749897) (lf 9298194943326812946490) (lf 15637749897) (lf 15637749897)) (node (lf 184725470445649) (lf 1062977064535949416) (lf 184725470445649) (lf 184725470445649)) (node (lf 2007157) (lf 999907982081507398) (lf 2007157) (lf 2007157)) (lf 138548935098396))) (node (node (node (lf 1171471) (lf 126458870415456) (lf 1171471) (lf 1171471)) (node (lf 11363716799950966136882) (lf 103366106710076) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 70925010313249) (lf 936845489449074736) (lf 70925010313249) (lf 70925010313249)) (node (lf 141304358887647) (lf 8707908158857985982556) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 2214830107) (lf 1117002669220626460) (lf 2214830107) (lf 2214830107)) (node (lf 68723570810925) (lf 1112516664597741638) (lf 68723570810925) (lf 68723570810925)) (node (lf 128108608430249) (lf 936856484968005658) (lf 128108608430249) (lf 128108608430249)) (lf 3277083)) (node (node (lf 1008911880453062808) (lf 9297969755648862617644) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 9445602264933595545776) (lf 999883788799164442) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 70926084186193) (lf 999906881227702320) (lf 70926084186193) (lf 70926084186193)) (lf 3408231)) (node (node (lf 7315365933) (lf 1117018065336205412) (lf 7315365933) (lf 7315365933)) (node (lf 186923151433810) (lf 882790198889627662) (lf 186923151433810) (lf 186923151433810)) (node (lf 16980549845) (lf 999920076709412956) (lf 16980549845) (lf 16980549845)) (lf 105564391079976))) (node (node (node (lf 117110136316053) (lf 139654889193596) (lf 117110136316053) (lf 117110136316053)) (node (lf 1564851) (lf 1112511164086730778) (lf 1564851) (lf 1564851)) (node (lf 126459139874978) (lf 129755526627436) (lf 126459139874978) (lf 126459139874978)) (lf 70927023743041)) (node (node (lf 103914654638229) (lf 9371972895929856196636) (lf 103914654638229) (lf 103914654638229)) (node (lf 7084401006900703232156) (lf 16577839214) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 8255283307) (lf 127553684439066) (lf 8255283307) (lf 8255283307)) (lf 3309873)) (node (node (lf 125356406571170) (lf 9371954890327439704108) (lf 125356406571170) (lf 125356406571170)) (node (lf 13490512007) (lf 1071953477465129008) (lf 13490512007) (lf 13490512007)) (node (lf 132507057856689) (lf 122057602613296) (lf 132507057856689) (lf 132507057856689)) (lf 3375481)) (node (node (lf 4228243471) (lf 9150666049822886068324) (lf 4228243471) (lf 4228243471)) (node (lf 52232641372183) (lf 8560136005003482988558) (lf 52232641372183) (lf 52232641372183)) (node (lf 13872528070710259515448) (lf 9445669823322025230406) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 125355869110316))) (node (node (node (lf 10671546503) (lf 9371702679952213475356) (lf 10671546503) (lf 10671546503)) (node (lf 12416622761) (lf 1112510066051481648) (lf 12416622761) (lf 12416622761)) (node (lf 16443547845) (lf 15838904428) (lf 16443547845) (lf 16443547845)) (lf 141304358904001)) (node (node (lf 88521357615247) (lf 900814494748737576) (lf 88521357615247) (lf 88521357615247)) (node (lf 12953575583) (lf 1071986465699643500) (lf 12953575583) (lf 12953575583)) (node (lf 138554573168868) (lf 882808891795537952) (lf 138554573168868) (lf 138554573168868)) (lf 3547567)) (node (node (lf 1384489) (lf 1035937877135769646) (lf 1384489) (lf 1384489)) (node (lf 1044945627757707400) (lf 1153030365385850950) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 111830139851395718072385586) (lf 8560181066288524214332) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 3441023)) (node (node (lf 35737416622121) (lf 1466504) (lf 35737416622121) (lf 35737416622121)) (node (lf 68725987057693) (lf 114358739402766) (lf 68725987057693) (lf 68725987057693)) (node (lf 2072701) (lf 9445777909713082318918) (lf 2072701) (lf 2072701)) (lf 13423247412)))) (node (node (node (node (lf 13356032135) (lf 15034024032) (lf 13356032135) (lf 13356032135)) (node (lf 1080961229026328744) (lf 1112497969141694478) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 12913288357932669026334) (lf 1044919785878257690) (lf 12913288357932669026334) (lf 12913288357932669026334)) (node (lf 9445872513900345131228) (lf 130856648556636) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 50031738724379) (lf 8264979100320919928860) (lf 50031738724379) (lf 50031738724379)) (node (lf 1548349) (lf 135804451586140) (lf 1548349) (lf 1548349)) (node (lf 66527500754985) (lf 96767358402586) (lf 66527500754985) (lf 66527500754985)) (lf 3195149)) (node (node (lf 106113677910173) (lf 9150620980841263448104) (lf 106113677910173) (lf 106113677910173)) (node (lf 141300197744817) (lf 114359142514768) (lf 141300197744817) (lf 141300197744817)) (node (lf 62129856946281) (lf 8191345248612301635616) (lf 62129856946281) (lf 62129856946281)) (lf 3178845)) (node (node (lf 8560118009301034123400) (lf 9150593972437638709312) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 184725470445649) (lf 1153052355618406510) (lf 184725470445649) (lf 184725470445649)) (node (lf 8121131061) (lf 13960249424) (lf 8121131061) (lf 8121131061)) (lf 95668115193886))) (node (node (node (lf 95668115988614) (lf 139653010145376) (lf 95668115988614) (lf 95668115988614)) (node (lf 12416622741) (lf 135805256499304) (lf 12416622741) (lf 12416622741)) (node (lf 123710025212065) (lf 107764757200956) (lf 123710025212065) (lf 123710025212065)) (node (lf 9445881521099733975230) (lf 9445804950002544263272) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 51131384569883) (lf 9298113862040845713436) (lf 51131384569883) (lf 51131384569883)) (node (lf 106115557187765) (lf 1153030368271532102) (lf 106115557187765) (lf 106115557187765)) (node (lf 136904835899593) (lf 1044942876025094170) (lf 136904835899593) (lf 136904835899593)) (lf 3178785)) (node (node (lf 12148088995) (lf 8265006130714777223212) (lf 12148088995) (lf 12148088995)) (node (lf 9445602263833815416992) (lf 10738532384) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 70926084153393) (lf 7674737344151785357360) (lf 70926084153393) (lf 70926084153393)) (lf 3309933)) (node (node (lf 7315267629) (lf 1135039060915486832) (lf 7315267629) (lf 7315267629)) (node (lf 121510330785989) (lf 6936696425724523053070) (lf 121510330785989) (lf 121510330785989)) (node (lf 16443416757) (lf 1153042464040288348) (lf 16443416757) (lf 16443416757)) (lf 126455112319016))) (node (node (node (lf 954862087250813074) (lf 8264852999531353325596) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1564823) (lf 1112492472791433248) (lf 1564823) (lf 1564823)) (node (lf 128108474425541) (lf 13288767558) (lf 128108474425541) (lf 128108474425541)) (lf 70926889590849)) (node (node (lf 846764701413228692) (lf 9150666010240467468316) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 9298010295745849426076) (lf 1071977669606621276) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 68727060930667) (lf 8191345245313766752282) (lf 68727060930667) (lf 68727060930667)) (lf 3473717)) (node (node (lf 6912548903) (lf 9372062976718496792620) (lf 6912548903) (lf 6912548903)) (node (lf 1035945575462789254) (lf 1062952875280138300) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 141303419314385) (lf 140749300564016) (lf 141303419314385) (lf 141303419314385)) (lf 3473785)) (node (node (lf 105015240155279) (lf 9298276037806919712880) (lf 105015240155279) (lf 105015240155279)) (node (lf 1108003719927611542) (lf 13154500622) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1153058410315284664) (lf 129755660517446) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 139649520484396))) (node (node (node (lf 1253401) (lf 900814493943431196) (lf 1253401) (lf 1253401)) (node (lf 12953526425) (lf 1071955129416925232) (lf 12953526425) (lf 12953526425)) (node (lf 61029942616135) (lf 1044956069761974364) (lf 61029942616135) (lf 61029942616135)) (lf 141304224686305)) (node (node (lf 105014166282383) (lf 9150368779262130241576) (lf 105014166282383) (lf 105014166282383)) (node (lf 17114325179) (lf 81373391028238) (lf 17114325179) (lf 17114325179)) (node (lf 138554371768492) (lf 8707709967489032486944) (lf 138554371768492) (lf 138554371768492)) (lf 3293511)) (node (node (lf 10920940896786848227366) (lf 9298194936729743179822) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 1712327) (lf 15570370664) (lf 1712327) (lf 1712327)) (node (lf 2007251) (lf 122058407919676) (lf 2007251) (lf 2007251)) (lf 94568469331996)) (node (node (lf 62125695672361) (lf 127555362422888) (lf 62125695672361) (lf 62125695672361)) (node (lf 12839492374438441861148) (lf 122055320911886) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 68726792364093) (lf 129756331606096) (lf 68726792364093) (lf 68726792364093)) (lf 105565599039546)))) (node (node (node (node (lf 110512261111943) (lf 16644636792) (lf 110512261111943) (lf 110512261111943)) (node (lf 1466419) (lf 1044933529370951694) (lf 1466419) (lf 1466419)) (node (lf 53332690051153) (lf 107762878152736) (lf 53332690051153) (lf 53332690051153)) (node (lf 9335178535360133824700) (lf 130856782774366) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1270064576834273307) (lf 9371783744745506291740) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 33539064504365) (lf 135805525327980) (lf 33539064504365) (lf 33539064504365)) (node (lf 66528037642281) (lf 882808891392884762) (lf 66528037642281) (lf 66528037642281)) (lf 3162383)) (node (node (lf 123708011454623) (lf 7084333445201925619756) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115557105825) (lf 127553282048104) (lf 106115557105825) (lf 106115557105825)) (node (lf 70926084202601) (lf 9445732852826087604256) (lf 70926084202601) (lf 70926084202601)) (lf 3162463)) (node (node (lf 163834346455084) (lf 9150666030031676768320) (lf 163834346455084) (lf 163834346455084)) (node (lf 131956429430984) (lf 891794099609845774) (lf 131956429430984) (lf 131956429430984)) (node (lf 7852564565) (lf 1071971073677705296) (lf 7852564565) (lf 7852564565)) (lf 123155906297886))) (node (node (node (lf 10403111059) (lf 139653278580836) (lf 10403111059) (lf 10403111059)) (node (lf 516153) (lf 1112492472388780058) (lf 516153) (lf 516153)) (node (lf 1013431976714698912) (lf 1044938477575929916) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 70927023841401)) (node (node (lf 6241624093) (lf 8855446047466539712540) (lf 6241624093) (lf 6241624093)) (node (lf 139100906021037) (lf 14765416540) (lf 139100906021037) (lf 139100906021037)) (node (lf 136904835670185) (lf 8117459189826991996954) (lf 136904835670185) (lf 136904835670185)) (lf 3424553)) (node (node (lf 15369412771) (lf 1080973873275338796) (lf 15369412771) (lf 15369412771)) (node (lf 15302459589) (lf 1062937482117349408) (lf 15302459589) (lf 15302459589)) (node (lf 132507192107241) (lf 8560181059691454447664) (lf 132507192107241) (lf 132507192107241)) (lf 3285391)) (node (node (lf 130304812916909) (lf 8855473106447699329120) (lf 130304812916909) (lf 130304812916909)) (node (lf 121510330671253) (lf 8707583856803861233678) (lf 121510330671253) (lf 121510330671253)) (node (lf 974935) (lf 1062977068562481256) (lf 974935) (lf 974935)) (lf 139649252048936))) (node (node (node (lf 5838675991) (lf 6346436651858344083484) (lf 5838675991) (lf 5838675991)) (node (lf 2023575) (lf 1153019921635999776) (lf 2023575) (lf 2023575)) (node (lf 130307766132933) (lf 1071965572898340934) (lf 130307766132933) (lf 130307766132933)) (lf 70926621089857)) (node (node (lf 990895282853224596) (lf 9372062967922403770396) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 4362592303) (lf 1153043562411065438) (lf 4362592303) (lf 4362592303)) (node (lf 13429734148749317144620) (lf 9445723842328297963546) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3359035)) (node (node (lf 11342766215) (lf 9297969756748374245422) (lf 11342766215) (lf 11342766215)) (node (lf 128106595147913) (lf 1605768) (lf 128106595147913) (lf 128106595147913)) (node (lf 9445818464107210014928) (lf 8781650074967428808752) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 3375485)) (node (node (lf 1071953480082833550) (lf 135799216603150) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 6241869851) (lf 1062957273729302542) (lf 6241869851) (lf 6241869851)) (node (lf 8389615707) (lf 8560280150977884684358) (lf 8389615707) (lf 8389615707)) (lf 13423198254))) (node (node (node (lf 88520954929289) (lf 8486276978811053899804) (lf 88520954929289) (lf 88520954929289)) (node (lf 16711622809) (lf 16577429564) (lf 16711622809) (lf 16711622809)) (node (lf 131407277777063) (lf 1044957169273602142) (lf 131407277777063) (lf 131407277777063)) (lf 141303956250817)) (node (node (lf 8191075032088930599054) (lf 9297996775047603634216) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 9371810785588751483038) (lf 107761670094862) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 62129856897071) (lf 999906880153960480) (lf 62129856897071) (lf 62129856897071)) (lf 3342667)) (node (node (lf 15637749927) (lf 8855301945472603127860) (lf 15637749927) (lf 15637749927)) (node (lf 1827015) (lf 999920072682881116) (lf 1827015) (lf 1827015)) (node (lf 2023603) (lf 140750105870396) (lf 2023603) (lf 2023603)) (lf 105563585773596)) (node (node (lf 11216124835161333661736) (lf 130853897306222) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 139103053717661) (lf 140747018862606) (lf 139103053717661) (lf 139103053717661)) (node (lf 141304224768237) (lf 8560280156475442823248) (lf 141304224768237) (lf 141304224768237)) (lf 125356808634426))))) (node (node (node (node (node (lf 10872832134) (lf 139650460008506) (lf 10872832134) (lf 10872832134)) (node (lf 132504104607919) (lf 806232303759261710) (lf 132504104607919) (lf 132504104607919)) (node (lf 1826911) (lf 8781713106670514438158) (lf 1826911) (lf 1826911)) (node (lf 141304224653533) (lf 8707908152260916215888) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 6789122479188201341064) (lf 6862972507520915324956) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 105016045559963) (lf 1071960077420576828) (lf 105016045559963) (lf 105016045559963)) (node (lf 9076870067985174806694) (lf 7674566195271317061658) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 9482770506747171569856)) (node (node (lf 1318945) (lf 1080973873006903336) (lf 1318945) (lf 1318945)) (node (lf 70922862469153) (lf 1062927586512699406) (lf 70922862469153) (lf 70922862469153)) (node (lf 13503584177088541573166) (lf 8191291205416773091360) (lf 13503584177088541573166) (lf 13503584177088541573166)) (lf 3293521)) (node (node (lf 15637815465) (lf 8486457139288823463994) (lf 15637815465) (lf 15637815465)) (node (lf 1958031) (lf 1044957168468295774) (lf 1958031) (lf 1958031)) (node (lf 1859763) (lf 936857587298205766) (lf 1859763) (lf 1859763)) (lf 126454307012636))) (node (node (node (lf 900812294652502150) (lf 123159664394326) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1466531) (lf 1153019920428040206) (lf 1466531) (lf 1466531)) (node (lf 70925010329633) (lf 1062937482922655776) (lf 70925010329633) (lf 70925010329633)) (node (lf 115457138711704186634616894) (lf 140753327095916) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 102265051635858) (lf 1008916278163537948) (lf 102265051635858) (lf 102265051635858)) (node (lf 68723570860061) (lf 1112503470458011718) (lf 68723570860061) (lf 68723570860061)) (node (lf 132506789404841) (lf 8707709964190497603610) (lf 132506789404841) (lf 132506789404841)) (lf 3408153)) (node (node (lf 1008894837821505688) (lf 6862999537914772619308) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 141300197695649) (lf 846761401468289050) (lf 141300197695649) (lf 141300197695649)) (node (lf 62129856716849) (lf 936856486444400688) (lf 62129856716849) (lf 62129856716849)) (lf 3514795)) (node (node (lf 401453) (lf 1035945575461994582) (lf 401453) (lf 401453)) (node (lf 14430134419) (lf 1044916486940721166) (lf 14430134419) (lf 14430134419)) (node (lf 16712114389) (lf 15839297644) (lf 16712114389) (lf 16712114389)) (lf 94569274638376))) (node (node (node (lf 117108525670547) (lf 139654083887216) (lf 117108525670547) (lf 117108525670547)) (node (lf 1515687) (lf 990890334647713818) (lf 1515687) (lf 1515687)) (node (lf 6913040483) (lf 120959433605212) (lf 6913040483) (lf 6913040483)) (lf 70927023808609)) (node (node (lf 103914386186389) (lf 8855464061865049227292) (lf 103914386186389) (lf 103914386186389)) (node (lf 139100905971885) (lf 15839158380) (lf 139100905971885) (lf 139100905971885)) (node (lf 9150666052579047833768) (lf 8707800036183045177370) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3326251)) (node (node (lf 98967590600866) (lf 9371909854331165917228) (lf 98967590600866) (lf 98967590600866)) (node (lf 21878194247) (lf 999895883427070000) (lf 21878194247) (lf 21878194247)) (node (lf 141303419363505) (lf 8560226095687728234544) (lf 141303419363505) (lf 141303419363505)) (lf 3391859)) (node (node (lf 3288719375) (lf 9372063005305799114848) (lf 3288719375) (lf 3288719375)) (node (lf 1098999269653364884) (lf 7305757407988951777294) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2039929) (lf 114362497499206) (lf 2039929) (lf 2039929)) (lf 13423181868))) (node (node (node (lf 14429659287) (lf 8855193845887406506012) (lf 14429659287) (lf 14429659287)) (node (lf 4362543145) (lf 936847140595564592) (lf 4362543145) (lf 4362543145)) (node (lf 134706081079493) (lf 1071971070456479824) (lf 134706081079493) (lf 134706081079493)) (lf 141304358969585)) (node (node (lf 52228882915343) (lf 9371720695450234617886) (lf 52228882915343) (lf 52228882915343)) (node (lf 8523341871) (lf 1112519965414375528) (lf 8523341871) (lf 8523341871)) (node (lf 132507057823917) (lf 96767761055776) (lf 132507057823917) (lf 132507057823917)) (lf 3375425)) (node (node (lf 15503581351) (lf 8486367060699206123566) (lf 15503581351) (lf 15503581351)) (node (lf 1044949476249747652) (lf 140750642806912) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 958547) (lf 1071964476071067708) (lf 958547) (lf 958547)) (lf 3359103)) (node (node (lf 26941189365801) (lf 13154803848) (lf 26941189365801) (lf 26941189365801)) (node (lf 68725718605853) (lf 8191246159524894654478) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980598971) (lf 8707863110767084290118) (lf 16980598971) (lf 16980598971)) (lf 139649654702126)))) (node (node (node (node (lf 13355786375) (lf 136352327729216) (lf 13355786375) (lf 13355786375)) (node (lf 132504104607913) (lf 1112492471583473678) (lf 132504104607913) (lf 132504104607913)) (node (lf 69825364451415) (lf 936833394821169178) (lf 69825364451415) (lf 69825364451415)) (node (lf 139104664527037) (lf 122060555403356) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1269787) (lf 9297942725255005323292) (lf 1269787) (lf 1269787)) (node (lf 1126004373065261234) (lf 1605811) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 57731273498665) (lf 8707583863400931000346) (lf 57731273498665) (lf 57731273498665)) (lf 3547567)) (node (node (lf 10625756950164884652056) (lf 8855464068462118993960) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 106115691421857) (lf 96766956470320) (lf 106115691421857) (lf 106115691421857)) (node (lf 17114718439) (lf 127554087092256) (lf 17114718439) (lf 17114718439)) (lf 3490133)) (node (node (lf 101716705222793) (lf 1035937878343729216) (lf 101716705222793) (lf 101716705222793)) (node (lf 22549364817) (lf 1071984263790706792) (lf 22549364817) (lf 22549364817)) (node (lf 8389599349) (lf 1044943978355294278) (lf 8389599349) (lf 8389599349)) (lf 139648446742556))) (node (node (node (lf 18119639055) (lf 131956428636256) (lf 18119639055) (lf 18119639055)) (node (lf 1387172460663054386) (lf 135802974797894) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 70925010214945) (lf 11812372528) (lf 70925010214945) (lf 70925010214945)) (node (lf 141304358887615) (lf 8781695135152958406748) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 51129505521691) (lf 1135017067730141212) (lf 51129505521691) (lf 51129505521691)) (node (lf 68723570810909) (lf 1062958375723958342) (lf 68723570810909) (lf 68723570810909)) (node (lf 136905372803301) (lf 13154598938) (lf 136905372803301) (lf 136905372803301)) (lf 3326235)) (node (node (lf 1368227) (lf 900822191598682156) (lf 1368227) (lf 1368227)) (node (lf 9445602264933595545760) (lf 1062934183582466074) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 70926084186161) (lf 1044942877501489200) (lf 70926084186161) (lf 70926084186161)) (lf 3424615)) (node (node (lf 892973) (lf 1080990367828803686) (lf 892973) (lf 892973)) (node (lf 1531287651155091538) (lf 7305604285601620901902) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 16980549813) (lf 1044956072983199836) (lf 16980549813) (lf 16980549813)) (lf 13423149096))) (node (node (node (lf 117110136348821) (lf 8855211858086892765208) (lf 117110136348821) (lf 117110136348821)) (node (lf 1466535) (lf 1044933530176258074) (lf 1466535) (lf 1466535)) (node (lf 1876069) (lf 130855038255214) (lf 1876069) (lf 1876069)) (lf 70927023611969)) (node (node (lf 121506840682645) (lf 8855473069064303984668) (lf 121506840682645) (lf 121506840682645)) (node (lf 9298023808194401697964) (lf 1044956071842349148) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 893035) (lf 129752707727386) (lf 893035) (lf 893035)) (lf 3375413)) (node (node (lf 125356406571176) (lf 9298194935630231552044) (lf 125356406571176) (lf 125356406571176)) (node (lf 127008023060679) (lf 107764757102652) (lf 127008023060679) (lf 127008023060679)) (node (lf 141303419347153) (lf 127555160834096) (lf 141303419347153) (lf 141303419347153)) (lf 3408249)) (node (node (lf 7449468943) (lf 9298276031209849946212) (lf 7449468943) (lf 7449468943)) (node (lf 12618104422856248672278) (lf 8781496933888400261134) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 13872496543863466164280) (lf 120959567364166) (lf 13872496543863466164280) (lf 13872496543863466164280)) (lf 131952938975276))) (node (node (node (lf 14429708439) (lf 6420241642551826022428) (lf 14429708439) (lf 14429708439)) (node (lf 12416622745) (lf 999897535378866224) (lf 12416622745) (lf 12416622745)) (node (lf 9003074085041039229124) (lf 15973122158) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 141304224751857)) (node (node (lf 105014166282395) (lf 6641611585233067819048) (lf 105014166282395) (lf 105014166282395)) (node (lf 17114341567) (lf 1112519965682810988) (lf 17114341567) (lf 17114341567)) (node (lf 1135039063399366828) (lf 103364830920736) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3162439)) (node (node (lf 10920940896786848227366) (lf 1117002670428586030) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 1044949476249747592) (lf 13959757904) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 2023669) (lf 8781541995173441486908) (lf 2023669) (lf 2023669)) (lf 3473791)) (node (node (lf 62125695688745) (lf 2023560) (lf 62125695688745) (lf 62125695688745)) (node (lf 68725718556701) (lf 8117504219226196017166) (lf 68725718556701) (lf 68725718556701)) (node (lf 70926889492573) (lf 120960238452816) (lf 70926889492573) (lf 70926889492573)) (lf 123157382692916)))) (node (node (node (node (lf 7305658333200028598407) (lf 15302459492) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1080969475564880044) (lf 12013649934) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 140202833862815) (lf 1071941383642529818) (lf 140202833862815) (lf 140202833862815)) (node (lf 9445872513900345131196) (lf 140752253354076) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 50031738740763) (lf 8412553052910864777244) (lf 50031738740763) (lf 50031738740763)) (node (lf 35738222026805) (lf 122058945486942) (lf 35738222026805) (lf 35738222026805)) (node (lf 66528037642341) (lf 8117360110635189665818) (lf 66528037642341) (lf 66528037642341)) (lf 3260685)) (node (node (lf 123705863954589) (lf 9150666016837537234984) (lf 123705863954589) (lf 123705863954589)) (node (lf 141300197744801) (lf 1212552) (lf 141300197744801) (lf 141300197744801)) (node (lf 70926084202605) (lf 8560280130087163756576) (lf 70926084202605) (lf 70926084202605)) (lf 3195229)) (node (node (lf 3959808045) (lf 9298167925027583557696) (lf 3959808045) (lf 3959808045)) (node (lf 16174948553) (lf 693635716005183502) (lf 16174948553) (lf 16174948553)) (node (lf 8389566565) (lf 990906280384888912) (lf 8389566565) (lf 8389566565)) (lf 102265185058846))) (node (node (node (lf 10134659219) (lf 126459138850916) (lf 10134659219) (lf 10134659219)) (node (lf 12685058197) (lf 130853897404526) (lf 12685058197) (lf 12685058197)) (node (lf 141302345474209) (lf 891816090245054524) (lf 141302345474209) (lf 141302345474209)) (lf 9445881518900173848766)) (node (node (lf 4093911069) (lf 8265105201110486532124) (lf 4093911069) (lf 4093911069)) (node (lf 139101174472891) (lf 13960110160) (lf 139101174472891) (lf 139101174472891)) (node (lf 136904835899561) (lf 1062957274534608922) (lf 136904835899561) (lf 136904835899561)) (lf 3277089)) (node (node (lf 15369314467) (lf 8855301941074556616748) (lf 15369314467) (lf 15369314467)) (node (lf 125908377215173) (lf 990879888079290400) (lf 125908377215173) (lf 125908377215173)) (node (lf 62129454063665) (lf 108863462883376) (lf 62129454063665) (lf 62129454063665)) (lf 3342701)) (node (node (lf 7315365933) (lf 8855401042256591503444) (lf 7315365933) (lf 7315365933)) (node (lf 121510330785941) (lf 882793497424560142) (lf 121510330785941) (lf 121510330785941)) (node (lf 991351) (lf 1062971571004342366) (lf 991351) (lf 991351)) (lf 131952670539816))) (node (node (node (lf 954862087519248530) (lf 8412426952121298173980) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 2023615) (lf 12013797408) (lf 2023615) (lf 2023615)) (node (lf 15638241507) (lf 990900779605524550) (lf 15638241507) (lf 15638241507)) (lf 70926889525345)) (node (node (lf 990879889489084564) (lf 9298239962830412316700) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 9298023808193998979228) (lf 1153042462899437660) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 68726792478765) (lf 8560280126788628873242) (lf 68726792478765) (lf 68726792478765)) (lf 3506485)) (node (node (lf 6912598055) (lf 6862999539014284247086) (lf 6912598055) (lf 6912598055)) (node (lf 128106595147973) (lf 1071960074534895676) (lf 128106595147973) (lf 128106595147973)) (node (lf 141303419314353) (lf 8191345257408394657840) (lf 141303419314353) (lf 141303419314353)) (lf 3506553)) (node (node (lf 131404458762415) (lf 9372063014101892137072) (lf 131404458762415) (lf 131404458762415)) (node (lf 1108007568553853078) (lf 990899679691243534) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1121531563521933496) (lf 130855172161606) (lf 1121531563521933496) (lf 1121531563521933496)) (lf 98967723868206))) (node (node (node (lf 1261038684137005078) (lf 7822194192156302082076) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 16711688377) (lf 135802840907836) (lf 16711688377) (lf 16711688377)) (node (lf 108203214782563847118798886) (lf 1062970468271489116) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 141304224686273)) (node (node (lf 87421577519247) (lf 9297942731852075089960) (lf 87421577519247) (lf 87421577519247)) (node (lf 12819226783) (lf 693632417067646990) (lf 12819226783) (lf 12819226783)) (node (lf 1957999) (lf 936856485370658848) (lf 1957999) (lf 1957999)) (lf 3162443)) (node (node (lf 1333122668064800809) (lf 9371981913024715604014) (lf 1333122668064800809) (lf 1333122668064800809)) (node (lf 1827025) (lf 15838806124) (lf 1827025) (lf 1827025)) (node (lf 2007219) (lf 127555966140476) (lf 2007219) (lf 2007219)) (lf 95667980976156)) (node (node (lf 62126769446953) (lf 135805256401000) (lf 62126769446953) (lf 62126769446953)) (node (lf 12839492374438441811996) (lf 127552879132686) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 114852675792889672658419804) (lf 130855843250256) (lf 114852675792889672658419804) (lf 114852675792889672658419804)) (lf 13423296570)))) (node (node (node (node (lf 110512261243017) (lf 16913072252) (lf 110512261243017) (lf 110512261243017)) (node (lf 434227) (lf 1112516660839645198) (lf 434227) (lf 434227)) (node (lf 70925010329693) (lf 891800697082265632) (lf 70925010329693) (lf 70925010329693)) (node (lf 9445872510601273245884) (lf 140752387571806) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1270064576834289691) (lf 8265006121918684200988) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 33539064504349) (lf 130855038509166) (lf 33539064504349) (lf 33539064504349)) (node (lf 132506789404901) (lf 7305757414586021543962) (lf 132506789404901) (lf 132506789404901)) (lf 3211535)) (node (node (lf 106113677893785) (lf 900815594528817196) (lf 106113677893785) (lf 106113677893785)) (node (lf 141300197728433) (lf 129752305303660) (lf 141300197728433) (lf 141300197728433)) (node (lf 62129856913489) (lf 8781695102167609573408) (lf 62129856913489) (lf 62129856913489)) (lf 3211615)) (node (node (lf 1342130966965370924) (lf 9298239982621621616704) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 5839167571) (lf 936830095883632654) (lf 5839167571) (lf 5839167571)) (node (lf 7852564533) (lf 1153035866970521680) (lf 7852564533) (lf 7852564533)) (lf 131951999451166))) (node (node (node (lf 14161207443) (lf 131956831289446) (lf 14161207443) (lf 14161207443)) (node (lf 466983) (lf 107764153270298) (lf 466983) (lf 466983)) (node (lf 1153045214564941984) (lf 1071960075340202044) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 70927023841393)) (node (node (lf 10478164998020239958042) (lf 9150593952646429409308) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 106115557138605) (lf 16577691740) (lf 106115557138605) (lf 106115557138605)) (node (lf 9150666052579048063176) (lf 8707755000186771390490) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3457321)) (node (node (lf 12148121769) (lf 1117002670294368300) (lf 12148121769) (lf 12148121769)) (node (lf 125358554284229) (lf 1071944681372106784) (lf 125358554284229) (lf 125358554284229)) (node (lf 141303419363565) (lf 8707755012281399296048) (lf 141303419363565) (lf 141303419363565)) (lf 3309935)) (node (node (lf 15906349229) (lf 9150666047623862812768) (lf 15906349229) (lf 15906349229)) (node (lf 134705007206549) (lf 882802293517713422) (lf 134705007206549) (lf 134705007206549)) (node (lf 2040055) (lf 1071984267817238632) (lf 2040055) (lf 2040055)) (lf 95669054717996))) (node (node (node (lf 5838725143) (lf 6862945485923151052828) (lf 5838725143) (lf 5838725143)) (node (lf 9076653869361316282518) (lf 107764153450544) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 15906709733) (lf 13959856208) (lf 15906709733) (lf 15906709733)) (lf 70926620958785)) (node (node (lf 1302559) (lf 9372080982320913285148) (lf 1302559) (lf 1302559)) (node (lf 8523358271) (lf 1153057309192093790) (lf 8523358271) (lf 8523358271)) (node (lf 13429788193594314407980) (lf 8707863086577828479002) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3506491)) (node (node (lf 15503532199) (lf 7084387489496965791790) (lf 15503532199) (lf 15503532199)) (node (lf 128107132035269) (lf 122058945134686) (lf 128107132035269) (lf 128107132035269)) (node (lf 8892402629997261095088) (lf 8781695110963702595632) (lf 8892402629997261095088) (lf 8892402629997261095088)) (lf 3391869)) (node (node (lf 1071961176731410574) (lf 12013699208) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 6376087579) (lf 1071964472984059918) (lf 6376087579) (lf 6376087579)) (node (lf 8389615675) (lf 8707854103567829532742) (lf 8389615675) (lf 8389615675)) (lf 123156980039726))) (node (node (node (lf 88520954912905) (lf 8855211860285916020764) (lf 88520954912905) (lf 88520954912905)) (node (lf 9150449853405299277976) (lf 990895284127760444) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 9076870068535266394310) (lf 1062977065341255784) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 141303956119745)) (node (node (lf 8191210140627843104918) (lf 8265006128515753967656) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1581121) (lf 9530572814) (lf 1581121) (lf 1581121)) (node (lf 69826572574767) (lf 1071964474192019488) (lf 69826572574767) (lf 69826572574767)) (lf 3178833)) (node (node (lf 97318121824393) (lf 1035937877538422836) (lf 97318121824393) (lf 97318121824393)) (node (lf 1958087) (lf 1044956068956667996) (lf 1958087) (lf 1958087)) (node (lf 2056419) (lf 8560280145480326545468) (lf 2056419) (lf 2056419)) (lf 13423050780)) (node (node (lf 106114751783085) (lf 135805659054190) (lf 106114751783085) (lf 106114751783085)) (node (lf 123160135106716) (lf 8560280120191559106574) (lf 123160135106716) (lf 123160135106716)) (node (lf 139105067180253) (lf 8707854109065387671632) (lf 139105067180253) (lf 139105067180253)) (lf 126456320278586))))))
set_option maxRecDepth 524288 in
private def p23754 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16f41e745b78b6e17322e5c5b70b95173e2db85ce8b7316e431346298b7218a2312c5b90c491c9e2468e3c8463087c118422f843e08ba376c0c112311b961128ee88dc31bb437046c78dca1b1a357c6e50d5d1a9637286a486e71d6c1b943e18e4e0f82387c7270e1d1ac639386b08e731d843a347298ec21d7a38ec7610e511bce3a586f28def1d6437b47138eb21ce237cc7590e3915b63a4856c87c31c4c1f043738df20dca37dc6fb06e51bde37b83729d6b16fc75a4ea585ce3b02750c5c31d493a461d38ec49d1b09ec75044a189423a42739c5c31d1930f63368c3c9cdf16fc7374e698b7e39a22ecc5bf0bb139c62df8e709cd7170c7354e3b8b8639ca318c5c10c610a4e11282928c73170431c46338b8218ca2ebc5bf0bad174e2df85d28ba316fc2e846378b8218da021c229008508ee111823a8907170c24144878b86121a23fc5c308fd26f62e189bc8903170c24044858b86121236dc5c51c750f462e283d087b317141ec43d38b8a0f4a1ebc5c507ad15f62be8ed8896f12dc36d408184be0204788c23500a10eee1dd846d06811cfe0e88e848e431c8439f4f0f86de0cf2283c6230a0d3c1e03f8f069e1b0c8c784c00b1e113c2e18981d704313c26006825e9e0f014c00080209dd706440144c878316097a07bc0f704bd064e0c9825e8d1702dc0588c868d131a24775868a8d571d6c3554f058992131c22484869e070edc2c54cf1831a053a641cc83015a02e46514c8399e202cc64146958eb61a5253fca7f1502097a66ac3071af9246e05880bd19a924660768edc92172464485864712353c0600480209df70bb477d8102991702dc05e80b119153bfe2f98e129dfb204c4058647101d3bee124832a8ea700140a4472f8ea61cba3a3c7470ad93be600181489def000c0a34ef58d0221fa779c44f09b93bc61f98eef8e2e1c02399c7330eb61c0273ec0631cf91c463a98710851f089414746b98dca1ae2386c00303820522353c6a70e193bb606783fe9dd7168c30e4ee98bce0a3a773c27506553b9603f80229dc70d84764469b8dca1a6a39ec0b100551ade39e86b69dc31b2c0fd46c18d821d6436447178eb61c5a1eac5c507a902ee05d83f49dbf02dc0154edd8072028a76dc39503fa1b343834ed9849e161c24046ad8e7a1ab276bc1b904213b562fa81b7017a137c720802a9da70c5c193825e9da308a411380069d9f383c2158d0c9d9b0a0c3e146cd8e421b32765c709071d3b261de833a81e703cc07a825e9d8f10ac1ca47358e421cd2762c06b07a51bae2e082f50dd518d62e086349d8709ec0ca4ec18bb616e431f84ff0c493afe111804904de08ea674c0b319d10416124824502093af621a84028dfb1bf41b94ebb8d361b94384476785de0cb22eac5bf0ba91d0e3a187669d73137c34f8eb78eb61cca72bc5bf1cad3ad613e8e569d670bbc33683329d6302e464b4285844202441424eaf84420a123b4c7690ecd3ab62df827b0ba53aae1ef80e701313aa609083308d431bcc3a586a08da71d4c36946dd8ed21b72753c0b318153a960af84829d470bac7514e8b8b7e09ec7454ea382b6080c0ec4ea18b7e12dc2e94e9f8b7e3a2a74ec15b03b108ae2db8265045530ee2c086188b5716ac61d4c3d84e60bbc107832c8db302f461e468f8d1e1b62116c21f04593a6e2e085e50c613a6611182c304d616bc11d47438ed21d3235fc7430d7d1d463a987509d2f16ac30c47558d7e1d0c3aa4c3b89ca185a115c5cf04560406368874e81fb03f412a8100981330240598c3a9d2b16bc30c4d1799ae02b468b4e93889211ba748c5bf0b4a3a3412385d28e8b16fc2d482710ba51a9e3b086a68d231a443a2856c9d1f1b443534e8d8892120a368c7610da11bae2f486348d7b1bac3a986bc8e571da43954e8b8b46174a3a0c7430e813a262c1825e83bf06bc26784de83bb077412981de9d0f033c0964e85825e05aa30fc225051e15e412f461b8c3e15c430d4291844a179c14846e78b8a019c1d183d28db716fc2d28e70851b0894146424185ba0c2c12086db0dcd39b62df8e6c9d07170c0b1844b09010cd62b88581078d0cc619a824506613a064cc89c30cba271a4eac99d13aa190c4eb4e7f819e0ef41ff45b18b6211ba49ac9350c92253213cc279032939f613a8119011939ee192831504bd39e613981951cef094c19645d984ee17621e4c5bf04f617621e2c3c50aea0f2273ac5710b020f0a739c15f090939c613d85d69cdf09f42ec4e6d84fa175a735c16708921202734c5a50ba1399e3ac86c09ccb09ac1974e63817a17d401583f51cc31a5c38cc73d0e311b16070802e8d1b1a343624e5f80fe0142361c75b0d8539760e580309c8700c472186c29cb70ddc21f44e18bea138272cc4d10392067272bc5a30ba939560c880248ddf1d643774e5380060092728c51b09b9393e26784dc8db71da436d4e4d85d6078a725c185004939260c680249c8f11d449d469d8eb21a72722c07d04bd1aa63ac86a89c871d6c34f4e418e6a1c8434c4e3f87d216642fd47258e4e1c924e8c5c302be097a48bc137000d245613a811f0111122e24589d109322452245c48b091e245a71ec48b136526f60af84809377122c2238452937326f44dc8491137526f624b848d137938ee03383d29c73111c23b4e378266001a2e4c5b70b91) (q (ReplayFast.packedGroup 6 0x1a943915045817200aa821c1f904ce07ea820c1b1017a00aa81fc02309760082308c6110b15004600880069d573ce434e8eaa9f7f3ce47df81f885670c0c159503d8cee04b281dc00f00493bbe77783f4a073112423f42b38be60aca35ac0e102221ad434e8032a06f00f407580a2a06b08dc0a35033819a0c8416b503182f604bc0a3502f830a086a816c46908b2162a815c37106ea0db2814c26f009a022a813c2c50c35409628c839281330f740578098a04706a429884cf0726408639984dc93770d8c19e45cd9376173280fc45f09dd40762d683c69ff3182427745679ff200aa1d9c3571e850eb61d9856707593e0e13180768027004c7c1501b8706121a80cc16f0b9f1d542e743af873e0eba80bc28f014d1c16382838e865f14e41ca427584ea0cba80ac06707a9404e12a82450119404629383909eff029c7bf80a2a01f00140a549ad8d6e008214cc2990fd524c60698058882f164c2db42fb882e0bec31b43d387aa0df41e9492d8fe2203414b8800921326b448484911209249e0dd84f290e306bc0d58d84855f088c1578927125a0a9c4384927855e0a8414f8882855f08941118931124e0abc4395009844a088c804406581a20b4a030c06500c2001a806c0cf077a015a805c7b3093a20e2804c0d10642182c1684eab8dfe0e42354c6a91d55401e34a87010721401629f84f280d701ac0035003892a20727f5c14b0ae608ea3b5c5db1fd617ec16ec7290ed505d616e81ed02a605d2120c1ed02a609027d5c5951f5540063478764919f125446749b18dba1d724d6c49d092626c24d5c0171da1240e48189ad1356126c4d949ad893212744d64903920e242424b89029fff14dc1c84ffd89961bda7fdc53107253fe673083f286e70f6c1b94ff780da018c0114ff58c4610527f9c0c501453d367228f4c9fe3133c0d0417584ce05d235ec6370c6209142b885d4861716442e44161800e3b440b0825e82eb05d435e830a9fdf0b9c3124fed800605327f5c5db0c4926a64d48909120a123448149a99fd6126c24a89a89fd726c424789ac9fd314c41c84fe79fc20e427f2c5e50c693f8e28f83909fc33f240184fa9883a0e32397c9190a3e3f0c1c84711885215ae291838c879f1cbc38884770ad60f3a4ddc15703391b5628c83908d7f1afc36a471d9f523b7235dc9bb0e3a1aea786c3c11e193f7e75d8fc69fbb0f747814faf8d86133c0d78faf014d02563618695099e06bc1b9802b012a06827edc0c101e23b727ecc5bf09813f5e23287589fab11743ac4fd3830e3f460dd821a9f9f11747994f678c0e3d9a7e6c3b50b153f2e194821a9f931a943844fc788560e3a7c4c46b1f113f162358f0e9f871bcc38143f79dde0fda7e0c3dd06e53efe34e86c89f7b0df43734fbb84de02227dcc69d005d3b160c4817b1c6e00dc12f46fb9d8a1bea7dbc5ed09e91cd639a86fa9e07133c37b43bf877e3c0a7b7c3631edd3ed60e580329f67133c0d4819c9f63133c0ce4faf850206827d6c0a71efa028a7d5c2650b9517a60e7803085eb17a417a86329f530bcc05346a381ca10843514fa79d6e39427d2cf311f021a9438d4fa388ca052a7d0c3591d913e7e12f80831e0101be03783d69ca3132c72841938302064a7cec3df0ded03e601c8007025e097c07c81d500693e6e137823a9f330bc41474f9780121d7a7cac0091c950e9e1d383d49e6310847984f9381923e4601c80a69f1f12ec2784f8d827a001a7c5c0e307be026207bc0f901ed3e260dd814e9f0f0ee423646ad87ba038435680989f0b020c78446b78006052a351cf81021e1adc3514f83802a097a7c0c0e5005d3dfe179828e9efb0bcc3724f7b88d63cd27bcc46b0eb13dde1ac83bd00a6015c0318f7584de02327b9c41f07e13dc63038e569eb316a47ac4f6f88ba0cf27b6c0031ec53dae07380329ed304d40034f67886e100a7b2c47506893d8e0a3814908d208ea7b0c5510c0e13ca7afc46b037606141a0814f029216d4001802100fe021411d4f5d89a21bda7adc4d106e511ee098847b08993d6613885d48e5b00ec1d444538e5a1c742294f5785e21b9279ac1bb1e693d5634e8f389ea713b42ff87470b153d46282873b1e9f1b0c72c4f4d82fe00827a5c6050b153d2630384ec9e8f1a4c34e80309e8b0d647a1c46b06791d260dd87489e833ce434f8f3f8d2a00aa79ec46b06813cee22484809e73071c0184f378cc6186279ac54109e13cce29e84f08e9315040c282151e16086c0e98e450e913cc61ed83f29c8b02147224f2f8dde0d22796c12f03c53cae2a6845f09e13ca62d686189e4f153422e84f09e4b0d6400780228d5b1ab4351802e9e47071c790869f00613c8626783729e3f3c2401046c78d8e1bf278ec18704351d1e09887469e370ca409240558002000c784823502960cdc02a4f19865204aa39cc7390e593c5e0608edc9e2b064410c4f13825e001a786c3b90b153ba619485470431189e060862688db116c236858a9db301f40bf4ec58e421412760c00f06b2009271ec3db0ded38e61ee809c923311d41a447618692141437ac7210de91d7e0c280208eb70c4c7864759877a0d023a5c3571d911d2678680208e8f115c23cc4790899189e01c8052831f17a417a828e812f025c37b417f82fe063c12f422b8b2a08aa2e6c5bb1c7111de2dd8476879f) (ReplayFast.packedGroup 6 0x435e1c090d6a327088c11381469e3b0c7c78e5191a132037c017518f83ae097a8c6c0b71621462e01884fd0691462605b80b916a5461e020858a9efb42647c98f7d227144b6111912ca30b0e0c6f245b1846e455c81a8005026216c402b51838372032c3a980a2a2ff155c8bf5181837240d28bfc31f042545f629683948c43188477e86490c9e20c28bdc3fd0c3945e60c290d4a2ef0dec1b351758652155c78a51058ade15e42e09104998702f40588cc2a2e708a411280a8a2e31d1449b89530c92254280cc26920313b5e18e8ed6a21317bc884516f81be02928b6c00300450d56007835485fb03bc17e49f593ee27d412f475f8eb61d7a28bc4cb0a2e136a36cc6d918e945ae2e0851087e30f6c1f85163846e458a8b4c2bb014d459e0028056a2cb0e447e48032a2c7445481a51618bde37ba8afc0cf1e0d457603f8eeaa2b71d6c8175159810203bc84c51098a2e44228abc1b92175450618e9140a2ab003c72551539da239128a8c00f06cd453e0968063025145362ad9144a1bb06e486e514b86e2206a8a4cb01017a2bea8a3c4cb0a3213728a2c439073940ee1ae903a9d0f01fc74351439c8a3c7a8a0c1b9043544fe23185af029d44f60eb862f0a2105860b28160a277032c20150eb846e43aa89cc0c908090efe01c8f9321923e2c14583bea0ef108483b51378012392282ac28320a944d605880ad19e944ce06280a4856f0ba415b86e4a263033c200512f818a336a7c5c131000d1a9e119825e875f02b47c5407780ee1a9c1d7512d84d6097a895c0950e010e5621783948df7132c37d512989961412893c38116d144966ac8d3908ea356a891c5c50b821062890c13f00b1447e26886fa8327064c7228028a23b0a0c439511b81da3fca88ccf9b047616bc20050cb810a432a88bc2eb065904ae0798387006a04ac17581daa20f037c84c46c19cb21b048835115800a0142889c6810661444617786368adb107485e838c87c30f842b6510f9e421c02886c42b1a951136098844ca217133c0d484de8e730e8439c4b39883a2ce2884c4cb09bd441e0e481a503f53e460558f9088a7111c2298476a20b18743424f1181063c42881c3dd1ff944063988e671f6543fe0e487e0a1fb0aac08050fb8446089c0a550e788ea439a2c3c223044e15dc2c3846f029500de03d803700a542a629c90a8a1f306240bd825e91e3031c05341e983e607a447850f780c6097a797cf2f0dfd01ce03d803700e543d62128ecea1e70bc40ed50e789a2439a876c18921d924c611b89309c9f06a472750f187ba02bc1f94c8782fa321a877c03d015143b611a8146a1d700e40638050a1d308dc04450e783921412810d0212189044605b8110a1cb0c1408850e380123b42870c8371072124441d50c381ba430c06c50df87ba02cc1fa50dd846e033418e82d699b703b40524ca9995202c405e8cda995332a40598d82a1b7075407a8034965b0f741ed8b2c971710742148b8aa1b301fc7804d1d883a10a468e50d7801243561b38024a1a706f47a04f3181723cc2868c3db1eb9433e2a6901e81370f7c071809aa19b08a411280a680d301a403180509c5710942178e2aa197062401050c98072031c11b8056a18f002477250c5884a0e4a861c03901513f662e18fd8a18301ec78050bf8c46211a85ece3d0dfd42ee11b814e85bf190416f424184ce0902356c0af0d593dde7bb8ec8a0c73a6c83150ab837642aa72ac3651ca9040613281008e7b06dc39e50598a9a3f4a115c1bb1e55087e10f822a9eaf0bb47ab504f84ca4162171c2e3209d3a463388eb49d1b171474845a58b4a3a3285cc4d1034142de30984f4a16b212c4098655109942ce18e821aa163003c1ad8e4aa15706442a6845f029e3cd40a4812f026213bc30390b1000642aa858c35d090e3d6426050aba156009a857c0c5080542b62f68404a1573ad426450a9860e07ea853c18d0051429627f8414a14706fc27850a180fe189a84fc2211c7126f622484a3137910d621a83fea13b10a41c9509b88ca0cfa84cc0c91db9425e1ac833ca12b0d8419e509381961012848c0c3050e03bc0504ed9a122008c76c8024a12300340058e4502fe00a2847c0f10186028a37bc3e70ded423603f875ea1171a8472e508984fa1752843cec7210b3aec822508386c63952840c5371fcd41fe23a883ea0fb3d5437f507b808a001a83cc41d071d41de1ed83f48bf71a443ae85faa0eb169c2e8507386be41c6232833c8673113c19c470587e61c64382506f86b20cea836c425071d0f461d183d0a0d7132c28a84dc9f5714ac1c84f57823209d215ec2bd1ead040682c81011f5541a601c80a0a0cf0054789506580ce0222831c6370dd60bbc16950618bbe17ea82fc5970bbe13642fc4c839916320a7cdc5b5009a3e6a82ec2690b95416e3b187510b6d41662ca822ca0af19cc13b8e568dd3012404440d580920352367c18502911a3e2d185d08b73177c75742f985f218da184c5db0b710b7e2ed82df0d9e1b4434787690dd21d942dc8309084217ea82ace6703353c762ab8f1ca0a73f247b5460b8c16100a828c25903c5413e2f085b8a09b1504493504b834e06ac69050478b52411a824c2710475411e13885d6982330440568c209e83184c2794767834e3d02334c2770cd21d9a391c5a71cd91a8635089188d4b))) (q (ReplayFast.packedGroup 6 0x3f5c61b8b5503a21c0434a8b6303463c9a5aacb811f8e1c0434a8b630d0e2d5261bc6d50e021a540d78b6380561a1c8c44b4f81a610120d6c065035a2bbc3978b60835b103c577822b035a01945b141ad8a320d0c0328187035a0a540dc823722ae0da40d78489127a24a4257821f127d06b60328b4f035a146460ac0b71813401c0154aef80ca2d6a558ce3b20723a0c0a44aa784563f1254ec0ad19612a360db8d62948306e40c382371481296622e91b09483015c00290348d0f061c23291568ad73b243ac846506dd145e1379118894b146428f8b8c881f019458b43e18b2e0f8217dc1b91e3909763888733221107467e38b7082df01945b7410f885e15aa07fc03911e103de42382fb0f3d026e2f78516810709a40b74065870e01945668083013603dc03281851f2e0e1c07f913b1c4903fe03280f9870e31ba041c0830716026c07b90d6813701941c381d1153e026a07bc38500123b4404180651f2e06141c38c6f00f603e4207803501fe381c28983910e020254668408380ca0e1c1bd8df680cb020c1c08aa9010609740878ac9030a03dc004908d010615ec2bc856f04ae3cf40dd846b1ebe0f1c3a9831d0c26446c1498064821f043c1c580830702061400490d504562a7212ec009094a420c08785190716134c0c280f71f2e020c2e085bf070e097423a81af0e7e070c01a8c09023604642ae86870bda077c39886ef1231097600484a521062b14041410f81063e5408783611571043e041837b151903de0418381049609747ca81851f2e0024252908306c2022489d8a5915622a9c0d780f70e021a543618095217200ac0878a4094b33e5c0c284a50106092c12e808922762b240048f95010612948418361049609747cb80891572296428c86d50e021a5475b8f65035e41148a391ad15a11cfe26585050e761b0c7d844a59522020a087c2811f21020e041810f03a33e5c1c08009211a432c86d8185070e420c8a9873f03a204bc81c847f1dae3faa087c083151e026e7cb83810012436c0c28e45094a0dec86a40839f2a020c08783591a023e5408780091da20d64841808315de06147cb809b01ee1c0462a8695070a01ec07c840f006a03fc1768211034606ec0dc8c8f005503de7f18dd281372bbc004810f1da23e541ac8083030a3e5c36a87010d2a3adc8e686d50e021a5475b81af0056451c05580b7183e113c7d78c3703721d4a041caef1f2e0614004810f2106463404191cf0716343c86091351a21020e8c68009021e3b448418aef071606147cb80f7070a01ec04180f9081e00d407f82531c0e0bb42898211037606e47b2809b19c20a0c6c240f795de043c07b872f070a00248418e1881ef2bbc8c6810f0716101c83687010e0e1bfc39086ef09a23d6c8688f9d182a11d428f80f6982b002484181851f2e31fc60a8c751e7a06ec2358f611f36053a8e7c3851a19463608780091da2420c57781851f2e1b5438086951d6e46348e6c38500f603e4207803501fe0bb410881a3037200ac8a38c83235b113c3ac518d8a323d94635410fa1c6043c577838b21af061486b822b1b4d043e0878aef0a320e44380869502260e140d78095005632cc055917780723eba089c3851891043e5778cf90a323e5c03a81850012109486287090d723114207803501be043c08980b705fe08440dc8d6295df3e54577917706b20dec6e3517795de0dec1c08d86a2773cf40dd846b009a053a577caef06f60e146f8440f830a103a2c3d1930376161a89acf3d037611ac0a790b71f352bbe1bd8aef18be03e466083df1eb61bc448c40f99f2e020c03d80091da203e2577caef00120dec8418df295df0d0c7ca8aef091245da577cd9515de36927b0c1bd0c223d8422150c1a182340a207c1d103aa103a860c51f1a16304c7d44f9f859e0b3430980d69ecb0e447e189189d13019c1eb4e318886270a715c733228d12960c28f971f2a002439f81d1094a3022703c00903aa00d417682189bf702e48d64aef86ca3e52576caed15de097a61dc5751875304e86886fe9813002401a81190431140e60480b1017a304a207d0c11f3d03de281840f1ec9026e7038ae31c6203dc8368ce10e0202b4355809a8c23184c89d46038c0618426c0c42b1c5510b62168dfa983f307c0568c0c99b315e47444bcb926a252a5ddc0cd046e0b325dad18d161926be5da8bbb016e2f2a484c3b70076014a483c909136626bc24a89068efb1e243be864d0f1d329e65380b1017a3362653cca701663602647d135194e02dc64751cb83061d4a8e4c513205d471e123808a8307060c0bc825e9a331dcc24787868133038404c4cf599ea02dc05e8d1899eb33d405c8d80a38b084c8dec247237945a60a7875322d1470e0d58d7896ab06ac5aa435b801e0d6c77251c1817a2d428dfceb520ae04b28dec24503c546ee01c80c1014d46e612d81e2a36f40ac1ce4435819e10d25dac0b9017a2ed28dac1bb09e146ce1b484c8a36315340de84f0a35f06f47fc475f80fe1d7a8d6c0ad19b146ae01c91a9818201428d3cd190166323a8d1c1872345469615d8056a2a301fc01491510041468e22f9156a34315ec1e14ff587be039c7fa519f8d3a46427c2c0251f0a00a28cec27d0111466e8c9821504360bac73d8274a31f074c8c75199818e3b728cbc5c30b7e131a8cac31f0435) (q (ReplayFast.packedGroup 6 0x18b40fd83910e02040411482cf0d6a025451d462d820214b42958aa30cf62ba2167c101099e08a41c88ed50e021ad404a8689148d07ee08084d30022160c2bb822504460c740fd81b901a2185416740f18022040419485470c5a284433d8a1d0a5603c450286c7141a07ec0668a028d8f06bc1128223050626044bd82ab03be1cc47338ff081e304040088a110cf6287429584cf059a03c450c856d143518b6008862d0d8e1b24380867b147e0b340788a9320f22a5a364c10104521ad433d8a3e8d8f040431680950d3e00bc07383830cf62a5a04bc4cf012e3fc2049c0950d3e133c0d7802b005e024404986c71fe119ee0c38e048c5b040431687010dfe19ec04a868980220b341118229147e4034514467b9d6e1a5408082290cf61a2435ac695035e00ac0558fae8d1304045238a4f035e133c295802b0dee137a33dc095020118b62a38011065204042698583071e3eac20d8a990cf62b3c83c8ad90c5a1a240fd80cd146519ee008822304524034519466f844608a403f91a88203040454746678aee162411182290786015a1abd01105bf3d3c38040f1844a08a407842dd8376061c22f814e859b031486641fb844a088c18e81b90599042e3fd87ef054220ca080cac7021607ec127802d04a23d0c16e824f04863c7408081bb03290b761ab89aa85b71fdc3f6829710110b46248849d0f690b2e0f182108217042c50b41fb9e86040400e8ed08217438c4f64101844e088c235814a81e303c4054401185a2004408090e313f1004608090e3002206d41218251044608a408587010d2a00ac0558b6313bd042e7f480108203285c00881c70022069c00882d11eb600440f282d1049e09340ec87bf03820a5411187d70fc20404165863b02161f7c33d86750fc61f942c78265209e1b443a785b6821707ec14a801103ca1efc11287d904461f5c121842b084a042c3ed82c51d661f943f38cd105ba0b8a085c1fb0d961a5408542cb820207ec365869500220794127824d03b2090c19987db02160b2a0fdc6c90d3a00c4503410b821a00aa080c01103ca093c12681d90fc20b443df81c104a207ec0fc816d02020b2c16d90a90856042c56b8d8501f50b6e00881e507160b442b2824f049a0764113822314ba197c3f184af02950b2e00882db060e0b2c50342db8022289c165d07d072504061c5801103ca0b44127824d03b2088c3eb87bf03820a543f0904303f6040427b82250fb20b6c31d82df05961f7c335867b0cea1f9c3f187e50bb6189482786d30ed90b7e7f38a06859718ec27b8011044a1f640fd82db052a1efc11187d7049a0944086842b02161ddc08182cb0c5a1f943f3859b0ed504062af8561091218ec08087e30cde199c33d87e50fce1f7c2cd82df04590e560e487ea821707ec085879485a30b4400881e5049a090c1998f270d2a1c044f986b514ae08941118f9d0c263e52168c6b50c120b441128223072a0b3c17f8acb13e63c9c34c86cd00223e440e481fa872b06fc35a42d18d6a27cc168853f1f2206fc3e742d19f3e27cc52b8f910022079412682430666089411186b50c260b44055802b0d2a1c04862839507062b721cacf9100561a5438089f3072a295a7cfca5713e63c9c34a87011f3b0e4c763842f15ad3e5e00c80069e4f1ad47c8801103ca00ac05581bf1e4d3e560df82ce93e7144c4f98abd0d6a2d560df8f4093e73e4452b90851f8e295a22ec45d09d91fae0e38a248d6b004452b8a7b060207947ca824d04860cac127822704461fac87181d90d6a1f6c27584e9029620340c68537038e28723f5c01114ae29ec18081e51f2a0934121832b044a088c35a87eb0fea13a4406829f1f2200ac34a87010022295c0f2906d16aa0e0c4f94f9594f6004452b8f9103ca0934121832b06021f127c8c1a700213d960df8f1c99e306fc22f8cf09eb714c45634f27849a090c1128223059a0b5430483329dbf41f47f446b5844a088c065c7eb0fea0a84408408f838e4202008ca690022295c0478a170d6a032a703cfb90dfd032e0658a43815a1e4e01580e11eb51ad60d181af02de27e2065c9ed01961a4c35a90cd01563c9c01546b582de06e40d18edf1475032e34e8a43005d023e52b801114d2032c50b80ad01c2023c0b781a31ec1023e05680e11c0e0934128808f01f6089411187710f2e0a0c4f281bd01a63e7c3c982ff063e065c500842f0d69381e50b86ad152606ec78e4a439486037c8b940cb94d2004452b82251c0e032c7c98a42819708941148a031452433405580cb015228b406f81ab1ec300ac7adcfb90d25381e70389db14323f1c3808695208a3c9e0d1816e9c0f2af47e380b90e021bfc34a869d0056068c0178e071e3b089c111846b029939060dd816e9c0f089411480df01c202a451f4e05844e088c7d1416f830a464a008ca5714d20e2c1138229070e004403289fd02de27a2700c3ab1e79361606590cc99a3166c8304c378ff61fbc14b880a96c702340284b5593c2149c4fe4b4f9c82451a478c6950e1706bc015428b80720a2c478469186ae41c21d8c6910e160ec2207ce01084238120e8c06502de2cd20d6d1030dfd05be0d6840f068601940b781d1169e1cbc7e28b8c969f146436a87010d2a3adc5a781af1eca41145bf4b4f8a32132c1de8759089e451c26d81b70bda2d3c5a841d180ca) (ReplayFast.packedGroup 6 0x23ac146907b00360d44242890d870e005a475c26d02fe262c1378e99139e0a9c6bc85291afa0ca4044472784da3afc2d9883a856306147ba8143041e09b4137822306262744870426d891205fc7cd826f0446113c158820f041206140bc890d02460c4c08c811f065227441368cd9224618d439385c50ade0db4546848d092e26e447589d3081a2b021b6c34106d92a36244837506e23b4479e8616921b0ac40c28f748563113c7cd83410561238e1ac808c85633b342278489056204e4106848b11c641ec146801b06a2005c1bd836a91c739447dd42b1889e3b34728848905620d3c0a4812f0916170c8cd434f8d020e6c221837d06cd0ac62278149025e3b34728817f05623d5c13a825705de466c1a7804912290d3e2278ef90ea63e2c0a48f9b04de028468c84891d060d3c2a0890d0832323c76c8a8d11c53b666ba80b719f9243620c88531aea36ec4868cb29a330ffc6418d18921b0a0c44e42b19ca2113c0bf8f9b044639ec2e1856f09163afc33b840110aa24341588a769ceb09bc111823b011615bc722812f0d9d39462278e751ca13b464248ed1100620c442582a70c8235f2768c41910a6220444c82a51ae93b3640e849b0f5d3ace430849b115939d61068ef91f360d0418984891cea01fc83d902b025e44b42e189a89ceb0834189826f047615bc896812f0d9e022a728c11f02320c4c227817f04de122c2e1912d025e05a41468007014a272e11d857500851c9e3938818921b2204246887c91fb3b3466448b791a2123c434489d912a2264323889c856322dc15282b110be126c44c48b7916e0a8c435849b11b522de4c6848f11f91dbe4658897054a21ea146c1630519122e3b7848b139a24344e5428f84de088c009907a851b05a483d417f85d209bc11188b7051a0a3c2bc817f1e1239f2715c3ef07da208a3aac0830b1e1d52280c59709b2114e280845282ff09bc174828f0ae208ec0bf907a94b708342ab8547207205223aac7550b910b9e13482e694ab059483d48b995a22b8c42d8a84916f38ac75f485b836e17d4441485590aa2a0405b8a5a90ab02e405e8a54851b39441748edd0519214e4298855116e104c4614855881a102c45c485390aa214c204885a9ca309bc174823b1c5715c41474d859a461e0c1f487809a471e3441283eb1065347643c888307d221da30fc26f0476021c2d986ce82ff04bc30f415d84de088c12f817f0da205660ae815920f5338e2f0876903923fba668c3911f860d1a373c37d0dcd1c7e07283db08561a7c380871f006642947634c918ba239a42d184ec984b41f47fd4b4f81ca3ed24e4c9c9169e2eae6b1836316a1272634984d313912d3e21580b3005606d46778b511872457469049c99fba35e2489c02f068e102c1c746299ae2359429583910e02243c35a80391869172e1b3802880df01bc74680a885cf13fc32282e70b961d0c31443f788560fdc7e34911969e00aa487cc9d22560e42486c49312211dbe3b7890d121e1234489490d893612544e4476f893a124424b890c86a73a34003835300e20f5a3a0c7410edd2d8e6be828319c51c6e0fd871a813302647e34ae985da0cb24d8ce2b2049251e1d280a6928726c475748e7894e38ea136c22304da097a472c8e51af217bc6b948e58be23bfa471c8e312862394209894c91c7251c471840911cd251e205840d128d1b9e00783591e4a009437389bd06a92b768368fc91f012b661c18d7495af3e047e490c4959f0d64007802694a706ac5294aa3820e43d254cc42b1a390e9e13b83a68e3b00e438e422f8b4208ba54bc551235d01ce0058072952706ec8674a5d88ca063419f814f1f36009a313c3ab1409046e1de90991cfe046c3134a0f81be3fca506cc9100ca2eaa236ca0f141a11b2529c1af034e348a527cfdb1939291e2329096947f003c724409981321c0239ac4cb0e6a394251ec5850ae60f1a48cc3650aaa451237ac9190dea28ce28a847522512866377834693b3324c69680e7177d27560008024934742d44d189d513b228624d1c6450c9a18fc4d149d98cba19244ec4a198c8a18f44cf49d98caa2762503c20304e6445a502c0b91f49280e01c8f769333266484940998d5602624f9c58b07720ea24efc69f0de21c044ef49ed877a10d24efd18b0721271e3049004934b149c1c9444b82c6112c241499981a600e48d28f928d7f0ef48af40559db201fc846818500a912be11680bf0d621b5a1d3c67d095e174a1a7c067069e02341d384830036058c00342638caa43f20b9c22d0d7e05ca117c263045d0f0e1e280391e2226641e18f09134a01ec789825e934b0f1401c8e7521d6405a4ccc56f23410f0e2c48577078525ee0598a3c91b311ac84a47eb91b2235432388bc8fcb1f943f589950c9a271a3f5c64b0cc226923f2c65d0cb619144cc47d7846e053237bc6f71c2e10746fc47ad8c7a20423b5c62110691bde20f84231bdd1b4e70f8df10852383a368c259238d1b2661280b918e91b1e35b80268d5f11ac0a446898c0e4012167c7b70f5a07c43d44227834e41120fdc6af013903c60fd8101142219ec50e80f1144a133c1678227044606bc4ed81850296113c26e87310dde18b448c8a128c5b0d648aa41fb81e207ec167c1010a3214ac54f867b15c907ee080822907223f9c38081cf0d6a025452940f181e2)))) (q (q (ReplayFast.packedGroup 6 0x224c0438579008a117c05580831f36100430b832910ce3e32449c26f030e22442d9823b027a0a8c10a82eb14aa44b2448c2a304463f6444884c102923d640978e7a91232244151c0ab1f360a8c09183ff054605fc08c88930a0601fc45380bd01662c9a453c2a302fe0464449850300fe22965a980b11655224e05580a490cf006c04642a381563e6c1518867080b1014641486784de022431fc0ab02fe011405342a3815605fc74c8045014e02ac09c82a31f3613161ff8c8285473a64043c08304de121483d408381f607940bf8f9b010e0834103820f0c7e3afc26282a31eea0ca47ac80828547083c103820d03ca392c77c83a70107173c4338893114a020c3e482a30ff122963e882a31005224e3ec82a30f7d219e3d382a30f55054e0a990188b9f1dcc3c087770f16020e0a9808304d2164c2e747cd816202f466b44c581f613146bb84651ac51316043820d041e03ec0a4812f1ca613143e6912c8ffb1f7c3fd81970f9513162df84c48d1735fc65281af01661dd2262c5c3098a2a1231fc0870b6608e4107820d04de3be4725808a8b6f229c4568653115d131e43b8893054a22d213ac68b1ae105e66b88dfd016a3312043c1790b5203ec11c8087098e24542db812304e916de0bc856f0b5208e4111826f098e021c07d863f0626060c2db89d5011516de07d81790ade16a411c8087098e18fc189912d1e26088c0bc856f0b6608e42d48f9b01f6021c263863f062644b40c18329073a15cc00681650b6e3be40dd88cf115518fe48a82758d921dfa043c0fb02fe09bc26389150a2e048c0438065030a275413680a3114905e6137827504760ca47ac8ebf02460464189804501f605fc7cd87fd1dda06ec263823b20d218fc097817902923e340b282148c7f273c8968cd915d62b445288619016618fa3fec26f04ea08ec1948f59098e05fc75f811920d20c4c02280fb10ce186c3fe81ff040623448968ad114a202cc45c48d1825e05947c681488ffb09d4194826f04763d642638123073a01fc18980fb1f36233c45585c30ff9233e11185c1119d22ae2638511044621c445588cf830608540a2833f16c122ae5758ad115ce2aec12e8ae290cf09d475f8123104f3e6c1ff427584de09d404644c7830e132426381451121104e41a882708261e7213ac26f047609d40bf8f931d7e03ec7cd8867114b20f43bf486986aa0dfc741486784de21a40c28867098e22460b3821490d3175482b867f0801219e0c29197044605147c284c9062a175241ec83d194a02dc646483d816202b46794275907a09d23f5c45f099109d60bf8ebf04ea09bc11d898b0efd1d563f582a51132221c3aa885e8fd7217443788810eab054c3aa463f8fd6219c32b863f1185219e46d865b1181216e45288af07d2229a2d5c2830b5520f6137883d030a023241ec0fb107a465c562485580ca023241ec26f04460c5411d8f851ee916ae0d5887281f7122482380fa88df22bc44882a510e90e661cc846f10ca1244433446f893a233a1ccc86911aa124c468426d85da26e207dc4891f36273413685ab01f63cf42a9826f0b6608ec022837106a3006c7c642d19c2e06ac68e42b180fe0dc207dcf9b139a09b42d98ebf073216ac07d83ff06a211bc7ab826f047605fc168820d0562088c41e89cf20d2186c42a8d7d1c4e385c66980b510b52156834885511ca242c24a88d3129e0a8c4c648559af223946508d73035e02cc441483d9eae41a4106825b04a63a1478483ff0c362dec4728b51107a06dc8e1483d910602f447e446f8b6609bc11d84890b8611bc18987fd851a44b2237c44904ea094c24084830a8211ba07dc5ab04da04f42d989cd0562122413783290aa203ec2248a5b08df238c23740fb84da16cc75f83991f36273433b84010cda0ca418a85ab04de08ec02282d1056205fc04680650036029c7428c8301f644b4340c5c52246214c56045ab82fe0b444e6820d06a20ac434085aa8f9b0c4c8094681891209b4224834f0b6f170c0b4912d09060c4c00790128b5716dc2d586808d9f218424a88aa8d03260c24a88f88b6f23b424a893a8b57065c3ee439984da16cc75f826f047601140bf89cd1f36088c1a78399090b006c24243998d02048c13a8489011a003c1cc83d50b0216142d58405088a154c19d846e87330bbc12b848906760e6423784e50b6d0e66340857f08b2185c1cc8405088916de1d485eb0b150d3e13785b3047601147c6426d82fe0b444e6820d06a20ac413684891f36088c77c86cf0092052409789cf107a16dc091868104ea1f341a0834e8f9b392c80945b790561ff432384890bc21f34431888d116209a424a85930b6e23143a68e830ed213dc7f747cd841a21546be82a30f9921561948e7b0cee100442a49cf8b820bbc896461f84de08ec2b782231eae046473d812f0c3d1b3e137808b04de08ec2b789cd041a1b3c097912d062602224e6c2d105620854136814520160d42168c3510562081c0b382d1093a1c9e24a883e85a30b443db435185620d4410381670e4e122a0b3c2eb0b86059c896472786a2081c158848904de088c39387b9108623ae24988408e4f170c8c78e6a86a305fc401872706a223ac3e849b9814e03ea4c5c2ed062641a464148eb832e1f8a242c12301190d46158826d091204e40a281bb041a2324481848b139a) (q (ReplayFast.packedGroup 6 0xb64168830a86130c2446f430b83b609bc044831718e10c2636788c1074e236a16cc40501aa3e6c20082b103b609bc04683171b0a385a168c13901aa41ec00d877e82a703ec1378087028a101406a82b103b60bb412b89cf1f36088c2d4823b027204fc2ea8ed30cfa411c046903b05a23a24429815285a30bb420c907b202a006c2c2901b0985054e2008e0f20f6006c42d40fb810e101406a82b103b6061c4e7804302fe048c31f83310c7619fc3bb8f9b05b2051407d8153119a22c446388c91d4a1da43a141538f120b640a280fb0f1e3a943b6875106161e2a07dc89b11be223c46588d711b6178427f86250eda1d441854087880a03541588187139e010c0bf8087089e054c18482d101f6048c31f833109de18ec25a8a53110a21fc27f8ea509b21d0429d40fb9f36131c184840101f612d41f485ab192d12d644d819711050b460bf81870562101406a8043139e021c0a981a505a10e9e323851685a30ac420280d50ee9054e7cd8d2102a60b444418877110a21cc43788810bbe18f46be8ce30eba38fc82f877285a3069c69042a58f1a1e3c31e878a82a73484227826f0b521dd40d48d7909de19f42ea4087880a03541588187139e010c0bf80871a42054c2d482a502860e9c0d3886f10ba07bc43f42a5912e22340cb887a82a734847cd87850286069c4418877110a21cc437888110ba166431e8ce30e9a4172043c40501aa0ac40ed89cf02fe3e6c137876f098e16cc11d815302460c5c89880fb1eb20a94374808705a1054e0bf81430562101406a815308de0b8e25a904682a7010c1988f9b02fe0ac420280d5098e076c17682d9030e273c3b48152854b226446d82a51101054e31d830905c61d5446d886b02a6220a3aac63b0eaa1dc4428888510ba10340f787739dea21e23b8c2a503ce217a184c887111e0a9443742e386120b8c44382a5111d1da62c9859911b50b8e18482e311320a9446d42e38b92054c3a6885f10da1da417143099106221444083090e871d0c2e4415383ce054a37bc269082d0b9e3bb878f0c3e1e243b98785092e0b9a374c3e91c2e1b4e329864111b91b3e4608859081a237a07dc89501f62302364c6cf11591a2e3c2878b09361dca202c26f080a047c37446818912120c4d4463f8246444a30fc7830ee210343c745178b921d0c17144c59d6622a2202c17f03b60bb405242b183b60bb40bf826f01560ac4091840520d20222202cf9b00860ac409183310cf202ac20242b18156076c176817f1f360ac428b90690989173e5518d0a8aaf04c42c545179f760ac605581db05da05fc1588275814a09d2209c0ab1c56348a1f5c0bd1a410ac60bf89cf030e076c176831705623d6403f80ab20d23e6c20983850832145c1f585570b8e3a542c0837d07a9171e05588051a460244664455787da155c15388030aeb194c70b455787da35f465186530122200a28bc04506fa005c00381390ff9104e055906906da07fc36d85750b02186420987fb10461e74419809107de0a9c651441387d61034403884d01220a9c65043eb8f321e843d283eb0c8e385a0ffc41303fe1e94204879a86db246c6ba42b18156209a136cd7d1aea108c6b842078162332a0ffc40b081a20a20edc26f00860cac896856f047605fc08c811f20d2048c4e7868114fa02c4522418780860bac0c1c1d9070e076a0b2c2eb02ca44b20b5c26f008a272a0aec6f70da503ee1528878810f191c46f40838c7a230a024d1b706e1010e0b585c7008601141368087010603ec0f28f9b04de012409e81450286001c242801b011a39f418985cf008a081c0b2815d139e1a02024c16b0b8e010c1368049010e020c07d81e502fe3e6c1378223030e060c0ff82b105d6173a158c893225a0ac4522911d14f907fe09a907a8307006c77c808d0626060a0c3c5c7008a09bc104820d0272061c003801b011a07fc189912c83ff0114833828d09820db20b5c0430472020c13782230a2e16fc82384b5097a175425483291cf602340978893003607fc0b5451784da021c3c541879fb22b120c1c187158a060a158c893225a06ac53e404384de022c024826f047615d402185b30106006c04483131cea0a3e09c800684db012406ac11f01a901260bf826f051e0114024906902322154136428f84de0a3c04442a380ca2f6a147c17f0232047c052408781f605fc137822301560a8c043828f056208ec30f88af0d9215bc2d98313030622aa158c63f051f021c15180fb107a048c1898275008a0a3c0ae8a85016229420aec26f225a05740b08214851f03ec043883d024609d403f811906260a8c055808302fe3e6c13782b1027a0ffc448828f06de154c28b42b181f6021c41e812304ea020c7cd8397107a0d041584517994e1f3434542758156145c2814087854602ac041817f1f3609bc0c380870a9a12c42ac85571eae22ac45388af008a1d6413a8123062601fc20083690b5e185c8338cd884eb021c2ab80ab054605fc0c3808309623d5c45588a7115e1d642ac854d04ea144c647890f016e02c464248af84de145c091808891571d4c05048a784de05fc04385571eae224404184b1030e0a8c6418313225a224e0978148912302ac2b7823b20d222444bd8a80912302f40588a48810f061c44884651126021c433ca77017a2a52043c26f030e224409e85b30476) (ReplayFast.packedGroup 6 0x309a0b5c7d30eea0fbc3e44159824603ec009831f1cb6111209ec2ed05d600d208cc01500260afc08c87c68107005400982bf0f8e004c16082c3010604660d780fb0086004c11b8c76811b16a42df801304de088c82385d506420c44044808d225a06047c2401b802609bc09e4015802609bc00a801302c20c3c08c812302b20afc16082b50586007c3a988930142273c00d912c82cf1f4c3e880830aea1f2a0b0c01304de43a20acc01304de0c84874415381c2381a0a8c237002503ee137801301f604f609190e881f7004c16082c3080240a400982bf01f604d60bd889281f7004c16082c3056a088c4e780fb02320c3c72283212266006e891801a81f7004c16082c3080209bc02680888087004c16182bf09e9006e2df85c503fe293456f80430035035654e8cfa810f345c0598ccc8107104c6c24045816631ea021c043008a02443c186530f19011640286530ff5010e3ce86530f45006e3c5880301221e8200cc26f002b08dc045401384de0064009815902f6022a009c26f00860064129832b023e0464091832d02fe3e6c111801b010616bc74c8665025e011483480131a42021c06a80fb002a001a06ac0b11931021e690843507d602c406a401384a60cac03f8119023e41a4097832d0cee19cc332812304b6021c003801302d2144407d813508320f5421a85810c3a3cf41bb83690fd6241c0bc881b0a4e32a209ad069040e35d207dc4071d1207fa043c25304b60582041c01b04de010c00c82530656047c08c8123065a05fc7cd8401010616a4334867d047641a407d8087027a104c09a413d825e295209ac135054e328c04887950f2207bc3cf41358f5620040f787d8810f09bc021801904a60cac097811f02463e6c200825b02fe3484153907b02ca05a42888413100e20043ec84ff1ab5020e13780430032094c195811f02463e6c200817f0106021c402817f1006006c0bf87ab04de010c00c82530656048c0bf87fb02fe010c137801904a60cb4195810702320fbc3cb85990c761bdc3a6874f0eae1cac3948725086610c42068d4b04de010c00c8253065a18ec0a8817f100e19b4400849d0a6207bc29385f70fb215a40b384770ffd021e041826f00860064129832b00360cb431d811901f60fbc2cc82a70bbe021c3b1875d0ea21b7409e8135008609bc00c8253065604643d0413d85c20a1209ac6f7082e08f475780910f2103ee13780430032094c19581190f46006c0bf804304de0064129832b0232047c0918f9b080203ec83485c681f705fc021826f0032094c1958119023e048c13a40d5814a325a041cf9b104a09bc021801904a60cac08f81231f361004411801b04de010c00c8253065a18ec195811f023205fc7cd83ed010623a44c482e101220a9c2ef8eaf19461b84834876504761634043408380360fb413780430032094c196863b065604640bf8f9b0b1e020c13480d50936125407d905b010d03ee7cd826f130a261c2d9828d0475035631d83ed0b1e41743a787290ff2021e15390608107238447d82e101220a9c2ef894320c1006e13780430032094c195811f1f361e0413780430032094c195811f02463e6c04385ed0802020c00d832d0c760464083817f0ed2035433687830f160fa42e4874f0eae1ca439284330ef61e242ef85f70a62352a06ac7830f1617b43b48152810f020c00d8043003205fc137825306560464196811f02463e6c3c686650f060c2425a4083803609bc021801904a60cb4195811f02a2096c0bf85a90cd219f4339823b025e411c146907b02ca020c171878d0f121ddc3c787850a021e1a041c4c3028a021a00dc489208e006c13780430032094c195811f0d15006e244826f00860064129832b023e16cc09e823b008a01fc8239067003641ec0b486c9072e0dba00dc489208e0a341cc4019810612248238083080a05ac02180190035021e430846f111621d40f38d208033122413c80191ed1006e041840501aa0ac400d868a8093012445b88c880930124431848d10c9012624a849b1189006e7cd80430092020c244808701f60d3c00d834d072e0dac79e855e81f710140b5837f1f1a006c486408784de16cc11d81450086012431f80870106122420280d505623e6c19d86c91d263cec802833100fe16dc16c40498106101406a82b105a20ac420280d50106240c1cc84891f3609bc1a08049047615cc240837f0905012604380830912273c021826f0092121483d834b08950126341833100fe0122043c04301063a640438489026a09e400c907a810f061c0ed82b1080a0354041804301f6021c168830b05da273c173878a85a312240a183991ce611241bf8480810f010c07d8e990106101406a82b11f3619dc198808709ca0ffc30d40879f361224137807f032a13141cb834106e1020e13780830b5e0b44043830b880a03541588f9b06131e042c9878a85a319cc2ea4035801200d2043c043010603ec043840501aa0ac40ed82ed139e05fc3c181538c3e0c2c3bd40fb824619e419840878562101406a878a81073e6c0bf89cf03b60bb4158840501aa021c0a280fb02a6020c44b8857119a22c446488bb081a1da41d3408382a603ec20280d50562076c17689cf02fe3e6c26382d1113a0c243698083117d131e2c8859d116512d63bd861f0f160c2e1d3878e85a30ac4202808701f6))) (q (ReplayFast.packedGroup 6 0x169c8444193845e3a3c7c140718b524122035c07100d5061e1d183d283033a6c27940238046003400581928047008c01281811c8905fe26886fc82f3125c40e4155951e0236534808d00ca05bc518801b06c23b241bb833b075605cc55e8229044a0944126810301520e7420d8a5702aa1c5434e817914361b145254179940a285a0b9c07f030a00a20b7cab700ca03c2046ca69011a19ec5614155817208941148f3107e60f740548a4a811b29a40468187049e09441ba89aa811b0e041bd848900362adc1b781010a56206a00dc101035e040400d808d0cf605e40aa408d82aa0dec0b984d3011a157431d8155003605bc1008381041608342be806502fe0e140f0819f13d211d42c4825107b20044083821d044a088c4c78905134e25b44bf8983037216f41208297079a35d20f0c24f049a090c12889f4833f006c0aa806507020dba0bcc06513cd05be00d815500ca093c126824304a227d40aa8381011a15f400d815500ca05fc0b78e4713d105be0b7801b02aa01941b741738036055403289ea82df0dec0aac01b03c205bc0bc808d003615642be8375048615dc2ad85d3049a160c319855302fe0804106815514422bc45708aaf08ea073c4b389770c9225ca0aac15502fe006c105817903c215642bb855b0aa6160c0dc90fb0b0e185c1b0819f02e6160c2c481cf08d9067e0e78a2682e717c440f415582fe132c00d820b041a08040bc81e1011a15642be83750b06156c2a985130aee088c0dc90fb0b0e185c2278361067613743988e670e2605545198ab514f217c40cf820502e505562bb85830c2e090c2e98a8302aa05ca102c29712b905e60bc8ab683c305e44f5817f003602342c18577049a090c11282230ab2154c2ad86330ba607844ed8a01040a080410681b913ca185c2f881cf12d2257414b8962840b05fc00d9193040a083c0e7891d124a192449141e18036154c563417981e2006a04bc7310e2628ca00dc26906f60234157808d003629d404b823d04d2144c0f08a710aaa355453984cb04c61cc40bc84dc84c7132c389850706ee29ba0f0ca7514e60dd437a8a62812f006c046824f049a078413485830aee090c2a5854f0afa29c43198d550ba60abc158401b849e093404681e104d2160c2bb824304a2098c00d8489072a025c1338aed0a9e18cc2e982b115e5099e04b808d04d208f4131801b04ce0dd41ca8489049e09340f0857704860afc557854f0ba609d41b08a88857f12242bb824308ea23cc4908ac70a9e139c2e98971093625ca04bc513047a025c134826306ea006c11e824f049a02340f08a13072a02345128475124243ec22784e7144228cc7d3873a84cf276c133826300361224127824d011a078413485830aee090c4fe89f90396153c31985d314020ac613a839b0fbe1f8c32387e684cf08f4046851313b627f40bc84cb09ba1cc434e8e5c84c702342be849f047a43ea0bfc08d159505ce2c18577044a088c4ac895f05420a7c4b4917b1111055611282230562099c0aa895d12c625e44ba82970b2a05fa0aac267044a088c131897312c2256c0aa829b0b3605ca131c225044619541318d7d0536255a158c8ef11ea098c47b417f82aa05ca00dc23d21f6464c273844f04d2144c15890730036144c0bf8da6856328740bf8ae0855f0e5453a81cf141509d64b6891f12de139c246896a847b0ac4046826904ea093c1ba816d049a0784289823d055e050415f8a751416298c23a81cf12410afe0a0808d072a1efa157c513011a09a40b682b10486093c0ca909514be42541579095153d08f65388ae5047a2872158c08d031a27f41348375011a12ec0c6824f049a07841288229002e0ac41ca8e370f7d0ac61278251002e08a450581cf1c6e247a157c23d142109d6253857c84d30234134810109a6157c0c689e704d2023408084d30abe12ec8384269956e29a404685130022040426985610abe09a480482cd04ea033c5168a29200e1cf213ac011011a040426985610a2629a42af82692012088c1148275201a004414689e684eb04042698a37145a132c13a84df0bda0704157427580220b3451481010e6e1a6c39e426994620404008824f049a090c128827504d202ac06680c1150e29fc51d89c900563aec4d2428d844608a472f427584ea040456a8285899e3b5213ac10104d202ac0bc891084d33814333423d83963efa046c387142e02340e38101040f133c0edce430339025e0bc817e811b02344f0808d06f20e1c07889ea811b0de40808387011a025c1bc8387030f03c455b409794ce282c53880111f561c0437f86c30d3a28ac017866f012e28e20bfce4f1eaa1cc20bcc44f21f5058672787331f5505463dc87b5091a1eca046c08d0a8a0e1c5348a170a263aaa046c543156d006e7028a1080331fcc14b8804802b20c4419863d1069004e00980190036004c16082c3080600540b0807f028616cc0098223011a05440bc8167801a0092046c01302c201fc18e8c2f0026023400d816106420afc16082c3034e059a0bcc337078905ae393884282b318f43de40fb85de18d2046c01505c6023200ac0152052004c15f8015009a16d407d826f044604d40448151861e391408cc57b078d020e62380b91839010e6fd91a6802b004c16182c1057e04640b5808302460054021815902a21dfc05c8c1b036a) (q (ReplayFast.packedGroup 6 0x3a65ff806516fd017e017803106920d1c172815700be03a41e786b28b673dec1c18cb28b5701fc8908f068b530e1c5df45a7a17a41e22d0cedf168916765d690eb178905fe05a817e8b37079c4b2446d9ede07042364599837e42ea2cbc3831a590596001800b02ca051a2cac38717b50fd61338b72876301945c1439f873e0fd42cc83b08b1f32e42938c928ab7156c6144301860235541828d208b1b2f547b78bf6869f149c1a74589a33a11ba2c1c7010dfe1b0c34e8ff1005e0a048b7434583b2144205dc5f5017508862dd85bd0689068611081a08b0307247d945078756141a2bbc3831a990c061808cd48ab714e462845078bda0fda1e9c3d31a0113e60c284f8882306e48ca43d38b020f4c67c8b3500ca343c2ad8f7b0b06141c2958fab045e33443808f210aee10441c18c228a0f33e41e985810a0e156a2c2c1ab0055160e5de852b1f5606bc3808c09012a02ac64491771731156e687872f1a2513e60dd8f3d08d60ed427a85ff09f113fe1b1819108ca052419f814b03723e6a12ec1af04b90f4e673858309fe33e42c283d30ab616242c68f3d077a3aac5cc45898ab616242c6ceab177916260d383911812308437f869d00223ce42358a09135e161e0df830b09e9161613785870b0a081c57c45879ede3f3c57c81bf16661d9c05e8bb51faa2cda2c2c26f1679160e1c384ff99ce13fc29885830b0333e41078b3489ff33e459a8ce70b0213fc2c1c3910e021bfc37783490b0611d468945838d8601dc68f45819ede344227fc53709fd09be1b18465031a15f4853833f1ca61adc026826f00c115f61b18e48838b1b0c75b910b012a3c847d88ff107ce071405f4577812a093c6444575a06a0d9c72945699532346a11fc3cd047e0b5a2b0c1bf203d156e29b8d0e8aaf06ec22f8a930ea63eb22aac1a5039213447a8454f89f63c7a2a5c18500ca06ec2a6845f20b2085409a8e4c844b0f6c11243d389a60f4a1efc52707bd027e0e3809e835b06b436a43df83963f9a1e9c38b07a5027e14183df01ce3dac34f86ab013d15260c785108a873ce47e4907885bf069416f453b8d521bfa0fdc3db083a0fd20bfc3dd050607ec0bf45178b8645aa283cf7b1a2114062ee8597088e1ce2277c46b09dd13fe68f852719d50dbe7e7836e89f701ec00944f98292053c09885b50b15128e01c800682bf057c2518e7289c72d7426fc06517a90eb6321864910910ad67be861322710a7e4008789053e1fc2118c5a104620ad41d6416989563ab20b1c16302d2001a26cc9071cd6240a263c8390936210a262c9031ce6241a04bc09720d512ee25d80ad1d6112ee6748c888973070c7f341e18556078225acf2f0721129e05b81b700550dce072837281332cbc5c08b3d01322c1a24ac24b04ae0cb21a6c45f069907862cd81e1200217e212cc5e50b463cda0cac24904b206520b8c6bb02e10a36146875e85ef034417b447b88ae11ea242c23d1a410fce2d183f288ef0d8419d446fa32e3c12236c36314b911262df9104888b39043a4443581ce322215ac70f0dad09ae174826b056a0cb2219c4b920e910c661a80b1181510661618e6486670bac0ec423f85aa0ba419941779ae20a0c656417182ee08fc0b844018802073c0e48bbe84c3091c73b41e184c2078220bc5370a4e38d21eac00f00160f521e2c3c5075110567bf8229008240b211dc247047640c2075c0eb21dd104e2998d54881b3a9c62344058b8616fc48343f38ce608121f6c7af07e6206a1f4c3e907da2534322894a880334cc0e38bde87e7127440e43ef9afa06c46aa43ed8c96196c4aa43e992a2254c323894887b31f3c3d381ef0f7d0bfe7418f3b029507de17f851303ee0b3a1e9cbb91a223b7c6814243848a091c121824b04923d321e6d0ed000a3c421d3c1890052394c1378146874706bc0ce439b9a9e2fdc0328b74873335445fc806516ed0e5e174832c841309cc104832c817f16e405f86b10dbd01e603c8012872b11ac278438d8896001a1b9c3db08561c7c1b984fb09f200ce01986a508290d3e18181a50d810d362a485fd09d9081e0da81c7040d0d2e8298fa8867302dc11e432b8c1208dc0df9032863f06fc2774311837e42da185c6010c1e3cf423583b90aae0b32184c9bf138219544c942f7886e182a173ce6920ea0d02171c53d09e50b86304854909dd0b661de899885a309ac139814a859b06fc3eb42c187b617bc7b942bf8b5e08ea158c253048a0652157c02f1f923f1a133c41d07b61c1211ec2671ae22d44032823d1aee358c5d59070804715140c88f0b004509d60d781cf040d099e6b183791af60dec5e4907304ce2d42134c3ab0671099e8588d771ad2098e35085e884a31c0434a8226849b003c1ae8026847b2f241268d690e5e35ec11e8cef15ba2b6211ec72f1af62d441c582511af214ac7d5823d1fce1c040e18eb7030a3ba46be81df012a23946509099187109463978d7b16a229f453d8748849b09346b1424f80721ad2126c62d16a109061d183a510d2001a11ecd7101be08be0178fc91f5508b601d80d3046e0edc02b42259de20e32111c3bd0eb2113c85684e2843b11d40e4873e80c30184044420f86c641c2105c35f067901de0d38e58807b00f48e5405d80ba110c21d810707c601da102c2770ba5080617b90f683c3166c155822c833f) (ReplayFast.packedGroup 6 0x6ec0c2844521aa092c7b6454980ca0a8c5f08bc50a661a0a076c0ed0b1a0abe1a1857907a62b742ce86ad0a823f1c56e82af0dfe037c34e86ef0b6600c41a48039038615222c6c0ed0af216322cec3831b5916361a1857d87a62b741c18c4881db01940cd80ed068615e41e9806517ae15040dd8065030a0e2c1a18bdb1f8e1c0434a802b03562f148ab8237206a11a4818800306ce009c73684c4833701945cd40ed89121632047c101033603b46a8859d0afa04040cd80ed068616a4107808f0bbe35e405880b707a6046c66745df877a083c1a182d9126201fc1e980ad0cfd023e0478c7e8b5316742be8101033603b42fb869b046e16a42ef469b9af202f470945df8bbe0d0c05c80b307a601fc875867f811e33822fbc101033603b463645df811e38b22cec101033603b42ce8d508b8b11940c6870d08d916a62328363031a1adc012459d8ece15f22c3cfc1033238e22bec57d0202066c0768e2484631de411887808afb04040cd80ed0bbd15de11b86b70af911e61458f0d219103b67b780ed08f2354c0478e2288f33dbc23c8f79185e11ac33d8f79038e3f847ff83910a72320223cc4790b0e34842bb80bd1a9515de2c38d4b1e7a0eac13385768b0f11e47b787671eaa1bfc7ff85859c2202f46bb4479837e0e5428983910dfe1a7479c8c2f14d608fa076c0ed1ef211e4637455b8a6e302223cc387174103b607685c51aa50c2e05e8584847f11ac2c340ed9ede0d0c11f830b034e11e41e9855b015632a40768c01017a2f3a076cf3d01da00d43768cdb066a3e622adcc09005614dc34d85f71d9511e623c8543817202dc6c14479981214dc711430b847e3dbc235838b05c706fc2ce84f0847f08fc1c382cd070e0b8c1ca81a3181214dc2c642e38a260a02166cbf3017a2f2215ac4ed09ea094628981a3181108fe2358343047e0e1c12880cd059a08dc03f911484a306fc1ca851307221c0438b846b09ea17b479e83ab07060942140c1a7181109465d183f1174908fe23581bf09ea17b479e83ab07a6189411f8387174508fe55f830a8337369c128823f020234a415a802d08be06341718401034e1d9c79c869f0d86313c0cd85990502359c7c980b119710b8e22f818d0a7a1d1c7ec84ed0bfe18342c5845f0cf61d9c055907d07220e3c20d83ff076e156a15ac2b50b5234ca15acda9031a0b8c22f853d0e8e3ccc33d8fd909da0e1c0d185ff0c1a2f145f0858b0a7230240588479175a0edc15a42e388be184c0df859905c6313a18fc0bd017202cc6bc83d3189a170c65b425184a2370c6d88d3106860e1c5ee85431b6e1d9c05c80b307a631347ed8cb684a334a411f825108be06341a1831f07a619fc6d985430ece1a942cc8c4e8cff0d0c11f831f07a609446d085430cfe1d9c352c0bd016635d45278c348d4314e4604467f8a7a117c0c681bf19e215842cc82c922d210343b34251831a0d0c33f8bdf1b6609441e990d908f119fe24483870b190c7e6d0825184a23f1a11fcda71b4a0c7c11f8d288b2b0e4460486ff01621a748c88c92847f14dc0478343047e0f4c2ca84788b2f0d9c863459587160d0c1b390c717a911e623c8c4e847f08fc2ca8c351ace16540838063193a069c0568c088b2b06c460a423f820e36a40df8613200a11e411b80d3047d11e61c38b9a80c70e0c031431f863e165c1a1859507a60c7c33f8daf1a5e11e46e08c4b0656359434bc0bd0ecd11e683e84788cff023c6998d2b185219fc2998d5507060cac6968d210cce02f4345c1ab1e7d19fe614802d07221bfc34e802f0cfe348405e86838356302233fc07f21d60e0c4ec467d9a42170e03f90ea8b2b0c7c2ca8d33011e36fa2cbcd31011e36f22cac31f0b2a36bc69780b90ecd16562ca808f1a55165656e8fc70e021a541138596863f04041c58343063e0f4c2ca8bdf154236fc69980090a6e3ffc86a90cb0e0e05b40bd80f30d9a00d40e181a703f116762e184f48b2b16541c38bd7177e14dc5cd807f034e302405e80b30b390c7e6d2831f0a6e34a218fcd291b4209441c8406d8c260c7a034d03501a608dc8b340638192426401c83870e3a040c036806300d243ac1478f8d1f5a13d2266d15721920a2c7c3439f8d561c5c7e084cd015e43c41ee909f073d18760df861c8af306ec2a08445030a15bc2bc8fcb22821864279467b8a7e3d2233bc3bb068211347e643f1883a0fc227fd08306c6000c27f8eea8ce70ed479e466f89f23f1225cc38b0686061486a875b205e12e4108466d83763d7c0c28669a1663b5c25cc5130971054623a8151106e126c420454988e246642a480a88ccf1a7c3788701122518fe1b38c291682431c5df45f98bf22fca31acb7900ca2fea319cb5700ca2f3a312c0b907ed187629f8ff887630ec4600461b8bfe3f32307c6451041182e21d882e89ab02e434986970d2a38f438c870120ee135476345f980ca2dc22a2ce2307063862011c54503ca05540c89197004517de6028e2f070a107471945f58bfa1a122f0c6c300ed177638b90de88f314e484e4005800a11e21f0c4dd0bba0e841f043e58352133c2988f23184a3ce41f28eb88bbf0e1c5fc45c987b610747778fa88b8f0f7c5c945c5870e2f02089c1131735155623a85548b8718242b145b988560f4a2dbc531221e0e4229dc53b20f10f3e6148f6f1861))))) (q (q (q (ReplayFast.packedGroup 6 0xd0c1e9821100c603e406980b9015a08c411cc2d9192908c653484bb14da08e45e140d381f208dc14a834307a6084412183e3077a034c118424380c6010c121852b0735090e031834307a6443402180ed0725084603180430422348425386950e023eac69742118486018c0218d2f045e080410880df01c202ac00080a31925090e03180431a5e3eac3808bbf0d2a002410884a71a4108460318a6114d203e410080b9015a34ac1df8c928403010c29581af181107f605e8d6282c308dc066805080c7018c2448043099e06d42988391096a16dc04787010dfe16ec75b86c30dde393c88581a10b9a14041a34087870636a2031c043040e03e4043807f00c602ac100838b068605840fe8e110eb20ef402c814321b22fda0fec59717b505860318087020e010c29882111f55021e0318201008603e410381fd06860f4c05b80110156010c0b08243010e35fa121c759077a113c1ff841b2045021e5ff8ad1010e08e6004823580723e2c23c41fd80860d0c1e980b7015a00440b08a9b1b5e2f6c6b28cb500120efa0b0c4cf036a14c47d58161096a16dc38087070dfe111c228848f0b763adc36186cd0dde07f47f8910b03420d1c18385e3074217ea100c043036a14c48438063040208460a8870084033fa402140f9985e311410780f882e3081c5f940f98086081c07c4151836a1b0c75b910b1fe20a9c0e240f998d62e8439780f88227018c02180dd01db23c438040dd9f56353a06bc6950e023eac1cd40638086012629881b51811010e031820f0092010c3978e2080c7369c024c04900c6035c0768343071642ac0c28f790b520f4c02180dd016e1cbc6b240dd8092018c06b80ed21563de406e40ed9ef20e2c1a1854881af018c02184f70a96018c0dd818503ca012402184f706862ac406b8f8908d63cf411b8239046a0eac02785d71ebe0f4c07680b701721cbc6bf40ed8e5e03b40d5887b10fa302442e88810b2205c2076cd7f0c4a17b415a40d780c606ec024804301ae03743978daf017a359206ec06300861cbc1518d650d16277a06bc18507160d0c2ba406381ae01240318f791a51018e0318f6f00861cbc0478d4e80c70124021806308be06342cc80dd011e03a61f58d2a81bb117c0c6859909ee0d0c0478d2b1a4213440d585a7005630240bf8d2d0d2a163c3808fdb1f8e0f4a034cd59017202cc05e83d30cfa326a031c0430e5e023c69740498686010c27b80dd00c60124080838b00d219bc3978a3481bb010c06b872f079d035e021808f834e0d5a024c04309ee0d0c02481850376018c558808f1f1211ac823818502a231aa047c343008613dc024806300d31cbc625404980923dbc0348c6a809301240218069188e312c22f818d068602e405e83d31852103461a8527037e13443a9856d211e3122034c72f0085012602184f706861cbc0248c6b00c706ec032818508be153416e8a93029204d489f8e990262084c24381e3098209140388a970ba9012602180491e7a3dbc1d5872f079e31d480882670dfe31f434e83851cba2e9a024c0431852311c29384d10ece15b4089404382020d0c047804900c6035c0218da7030a1afc1de83d300d202dc6bc404381560614080834301ba010c1e9807f1e0e00a419b91570d35010e08380b919ea010c56984cc81bb0c7c6d84063811e04040248e250202023c024818503ca0d0c06e80d700c61afc1de83d3073201a46bc8f7d0b1a333a034c1b900d10376080808f00920d0c03180d701ba0f4c5648185211a01543ad81d71e16094410840dd81ba040404780491c25037606b8063011e04040248065030a3f1c38086950056037456e86ad238604040478049030a455c22d838319be2b6c23c40dd8d56288c0d58d7922ae116c23c85871765035e0478101009231b2031c08f0202369c024c38b0686018c7bd8f6f01ae01240c281bb00c611ac77c8f7b1f120d0c06e8237211a150c1e940dd809202ac0c280631f123cf42da81bb08d63be409a87531ef60d0c07483c707a615ec7af824300423b5c18e90b31c8a0bc4100851321220b4c09483910bda106c3808c790bba305a024c0631ede3dec1c583430092035e566866e809306140318f891ede411c7bd834303762ac479e83ab08d63be406b804f211a01241e98e2f1f6e189206bc1bb030a018c7bd83431ede2ac47c4846b0ea6019406b83d30cda2ea206bd047020e388c24580490a26037406b82b9072202a45d480df1c0d018e0c2838b068603b403184b9215616742d483d3016e15246b3459d81da018c6274557816e30fa25cc0ed00c602ac0c28c4f0972468c2ab8ca8897303b403181bb00ca0d0c5ef8db3154202e425c83d2855f16a41e940e9817231e2031c1bb030a0e2c1a1854101d242ac7a082af0b520f4c03180b7015a3272157c1bb0a823d04855838b068611141e980b7186903a62a0838b068615e41e980b901d20abc2ce457d83760f340c29157046e15f22cec343071615042bc83d3017203a456e838318e503a605581bb00ca06144d78ba32346455c11b83cd01d215f6234903106ce175c2624549a15606ec0c2857481db36a40dd818507160d0c2a080ed21561a247a085490afa16a42ce83d28b5301fc2e5459d820e2b740318383196635d42c6c1ab0f2515f607690ab03761a242a08f410a920e2c1a1857d088b) (q (ReplayFast.packedGroup 6 0x20434a8701000240445bc838715fd044e79e846b1e1e0ee41e089ef16f62de43a3834d0b1503fe2988b42815b06fc1ca408788d601b2001c10100062c7a040c06300020e2c1a18081010e1c2c06a80ad07a615ac07c86ed229103e659480b3114902b62b59188810f020404381af01aa02b41a1838b0002018c1e9856b01f22d1405984cf1652169c7ed8b4681f30a542988391038a1c02056c063000202e40568b2905b22dc206ac001162d021e385808180c600040438081010603546bc80bd01622e0458f811b1651035600080630102020c04380d51ef22dc400091c081ab02ac5878af5162202f458c8f67070e2c8c1a78b208107412c0154081810e018c000838b0686020c06a8b07163e15ac5c080b301010356080806300020e2c1a1846b037e035411f8f0f13c63f3c04789fe81ab018c7a1800107160d0c587808f06de2c82001c1a307163f140018fcf047e27fc04789e2810f0404031800106860f4c06e80d5010e020c37980b9015a1c0c594838f20da0e1420d8b7d0c222e2206ec3d30716412c0158bb5016e46246bc8fd51f89021e1a183d300020e2c080806301aa020c05c80ad16520e14043834701f2037458f40f9815a2ca405c80ab08d606fc7e28fcf05c2418c22187d50c221f2c2048b7c810f2ca4043800301bb0b645c04083810600aa06ac9dd160e08fc57a408380c600041c583430106021e0d18f4308d63f140018f8f0b31020e0d38b4a81031bb4594407b870e18d2031c00116b9014e5a285391709010e5a2853716fd000e0d38b0e8003000c00084ff00c50006041800300c607940aa8043068601ec1e9807f211a4574000800d0016058406a80530156020404380b11522456465740818086018c001834300f60f4c041908d22ba01fc000816101aa014c0fe80ab001600340f2815510ce021c04080b10e3a32c206ac1e502aa06140d181b71df229dc258915a80a7014c001808300c60d0c03d83d3211a07940aa80430056302434985130a5a1a7401881c322ea3c54552875a810f020c1a1807b07a601fc031908d0002058411e407b80f6021c05b8d62810f01ec041804300c6021c029823d036e129c3c98693233e32ba043c0431b4206bc015908709aa14640438da280f7041c041800300c607940aa81850372455c11b845708c640c406e80ab017229048b183cd00f603541168a9101db180c2c5825f05120b5206ac0ab01aa03fc14383c281bb018c02180dd09c6000c03181850372010c6d581af099e45fc0e181da81bb03b48be40838006018c27f8c4480d309d46d4405389be018a001c063030a0d0c03480030106037407c805307a61afc2c240538156041c05c80b7107a35fc01c8759077a3b24029835100ad03e60418003015601a4031818500860d0c7d586ff0dde03e4117834901be11c408983d300fe42347838029024a3c6c19b90751df20834245411381ba000c19c806281f30374041800300d2018c0328185068603e41e986bf059903e60f28065020e02dc05689af141a0ef47be40dd8006020c0318185015606e481a806922ae08dc8b383371ca5020e63580dd0106000c021852b1f5608bc3978fe70e020b9407c81af0d863adc790809503be3fc41f380bf854e02fa07cc0b715ba2b642ab40dd80c601945d0408398d6020c001806300860d0c2958fab19a23f9c25a87010b7a070c2398eb70d86034c1e980b9015a2b5c0d784cf0342077c1f08f2081a7061476b408380c601945d380630372000c0558065030a010c2958fab0e023adc0d784cf012a13745cb844f0ea63eba001c06303ca05540c280430686034c041800301ba044c1e9807f211a03e40158c090d261a54289852d0d3a1c04018802f071e070c06f841b04323c64575875a8227020c00180dd008603e401586930d3a3e042a28519181103e600180dd0086134c43840dd80c6010c2958c09036e08f2001c08301a6018c0c28043068606e481a8003211a0f4c10081af0f2600ac349869d005e037c8cc8ccc81af3f7c25340d3840231aa041c06303ca035a034c06300860614269838b068601a406980ab010618a405b82ae810706e42d840698086018c0c2838b068601a4069808301ba43543148431000202f46258c47141e08ba041c0d300d2010c031818506860f4c0418c11016e312c61a852b1f5608bc38080df035e133c75b8ef3230503760318185037219a2069c043035e00ac34a87011f563692034c19b00c701a407c806306c6119419f818d01a611b435b804d214d034e232818d0aed018e0318d2880d3018c6a7811300d203e40698063008614ac06e8d21036e02f405882110546352a108c5951a55037603480430a563eac380872f045e044c055802d01f2034c03f8063046e43ac02c80dd077a08c206ec9d9070634ca034c0d300c603e41a182391a420374058821104a201a408d8c9a84a303e406e80d30686010c03182391a4202f405882110a5612d412882a382363252128cbc3070e449211cc0f901a601fc0318043068608dc06690eb00b2037410883bd00d214ac7d5870104633adc0ef8f21012a0f9c64b4211871618fa06ec06301af010c0d780d70055034e03180f900860d0c1e982110462348406980dd0dfe1a74089802f0d8a037c11c80ab1dba12ea121c43d0f0508c60318043094e1a5438080dc81a7) (ReplayFast.packedGroup 6 0x212a127c24f1ae10a264218649108d09ae42288430caa2032051c0a3014a09ac8074211851208420bcc81b02f2205a156c98112fa0a844cf42ab9ae20cbc69042a98852108c6d642a79ae23b6c69042a386120a8c4e2865d132d0a8e32c86570ca2265214ecd711a4209b429c89c0853742d41d687ad101d049e0938ae9025905663dd81590f710a6640e863d10410a4e2fa8f4b0d090a26144829d05310a263f482a90fe9097e6b8855b1a41032e406880f0c8a204a017c02f098e127424c883a8033032c00c829b05561fa212ec7cd1aed094605e80b119b9093e05e8c6084731f9474089bf0c92264a118c7c70fda0ab414e881f0dca1fda117cd810ad106960d29078845b0da416d4225887a2054111cecf083a173a110c42b1671085e31d843a84231f043e182970f89083607280b701fd08064178651106107f66928f6f1a7901ce7fb807282ef2f440fe8d24816b35c45e981771a4e367c6cb8cad038e02d20fecd611956027c6c641fb8a6e104a0edce730a21071620e822482cb06140b29178834b1c0438b83f0816b069405a82b320aa1b8a0d0c07f0eb20ef406786bf028601620cdcf09007e001a0b5ce6103f5044e7d684ec800b14f406280dd000a3eb2084c31101bb031406e84ec810742840608f1701de0f0a02fc05f1ef6020a07fc42721c903c632d88a28103039421a405f8102017c04180011ef2317a06ec60d0bfe461c7d6409d8162303a049c2451fc902060008b6e80bf00046a08081012602741c3800100be1d9c05e845f1ae206342cc409d810200046218f6f162902060408093800237ba040c09d010200045ad40818002366c0788081012615e40008cf70d5a32b407f8d7102121a4c34e8f8101b904260d5904481ff15041a180c70af903c60008c4281bb0e0c6cc4081810203560008d268127024c04ecf7b000202046a0409380020e1c5e94081800237bc04080010126026634b8d708127020c0008f65157208fc62f408380023652040c001070e2fb203dc0ad1e523cf2031c9c71ec5017e0008bec80a705ac24e88ea80870dac3d740318296112c245402f8f6e1ecc24b87b8800709d45c7400180c600041c583430102000403d8003005e1c0434a8083006100be001802f00021b545bc400380f6010c4ef800300c600040d0404380860e3c06a802f00f600b400180f100022e0c0898b928087000c031800107160d0c3808aa7038900c637f869d00f600bc00085e9164100be031800107160d0c040803109ee01ec0008043071e3eac02980d5035e024c041802b0d3e1bc4333802f0212017a041c1af012600ac05591771651014e03d80010105010e018807b00021c0437f869d005e037c0218695035e024c01580ab1dba2ca2021c7010d2a00c403d8001163202740d78b0b005602ac2c140318006018c7bd80dc800700040218031033600c4021800300f6018c00087011d6e014c5a6872f161e3f5c5a4405380920f7c0da85310156088c59040318086000c03d8063000203fc7bc80308087000404c80430132000c03d80010e021bfc34a869d005e037c0ed8b0f2132014a0edc07b1dbe02660318003077600041c58343020202641c8851303b6278c5a5846b1f8a19cc7a941db8722018c000853901ba11ac33d8f79164503760008b768133018c001807b00021bfc34e80991ef203720cdc3910daa14c45a64003800601ec000819b07be2d0a0cdc00116f103fe2e38b4a80632c841ef8b0e800700040018031008703fc1c84031800601ec00087010dfe1a5434e8031005e037c021819b0e16093c07c419b838e4664029c0931649010e001807b0002168400083e5161d000e27b80010202000c1c8838f01aa010c3a38b7700c6000479e811313e2014c1a68f0c8227018c000838b068610a408940438202018c000838b0686010c214811316963ffc5c6408387061a543338b72800701ec000806306861c0437f86950d3a00bc06f80030336020c07c8f1703ab2c4405e8b1883371bfc34e807b00c600040cd846501ba06b60df8f328337018c000838b06863c3c23580dd9e722d2a04cc07b0dfe1a740008f39161d000e016838b07a6037400180991e8606fc1b74099a3320262001c003208a2c6203dc07b00c600041c58343010315ac06a407b833602040d686d500f6000457f41ad83360204031800103fa07544ee8b011612132c28c81ad15ea3b5457b819915f507560fe87010d2a066c0408001071607541d881d103b62d4c39e820d1655076e031800103b507560fe86ff0dde1c0434a819b010200040ea8201035e00ac07c820d8dda0352100c38b06860f4c0e884a70c6507560cd808100c6000410081d50d0e0bec590825d16450756040831d0372066c269838b041a033486e8bbb0bce07548bb829283ab075407a8217025219d42ae420d80022c843978b1c840308840cd808100c600041c5834307a6074421589ff16421a1c0cc834706922e3c5988473073d07f63808695033600041a18387160206bc267809515ea41142d38af707a63f6c58141db93e2025459581991631066e04081e50732018c0cd8080834306840e2cb810d2a2c7c4fd809d165e06641858d78833300e40f2808d037208dc23c8f8b08b63fb204ec6ab0d2a02cc1ee8fc10056066404e41a180c6066e000838b06862a9a040c0011686))) (q (ReplayFast.packedGroup 6 0x114825831b0a1610ec0ae8bca808b017c1bf816109a6040400a80f109d2052479e80a3029e1d142d7859905920aec615843b02ba0f1c4a3850b0a1a078443c894b126a01120f0c1e90b3623fa0a4c37f09a6017c080801501e213a4051816103c20d9c0a48131026a053c3a286811ba507861b587af03c22022078c0f1069109f63a28e9f0d6e09f401040f182c2028c269805f06fe040400a80ad1bb23cf483a85ad07321d641fe83f901e20e6c15f82451fca08e4136804306de31621cdd00f0062044c1ab8d6c8733186421d815d0bca08e21cbc02f071f37746e581a51bc90d261a4816101460dfc02f84f1037e364c6b08d8f1a4a0dbe1a883031336267424d89008693134c080868f002905862a08fd081470e0c269805f06fe040400a84e509d611ac0518e8b0286058415086eb071d05860b0837f0146134c02f8101002a3a2c272846b0c26110411783478466364a0b0c37f0146057c0a184d300be040400a834709ca13ac2358161069217fc545819b06de0e3e1088d6086df1bac1788510852f412c14b8d60869313ac234846b0c3235842f3821082c3017c1bf84d3020200541a380a3026e11ac30083491f2e0584620434989a604042358a8b205a00ec620419b833640b2150c0cb1b25028e1bf846b06ce028a0f9ce730689028e02f837f09a6040400a84e503e60a8423580a2868f0dfc2698101002a13941c381f3068e0ac40af8fe51d3a14421a3c1f306fe134c02f8101002a1394150846b04090a8674f84a1048e09147f2834683e7134c02f837f0202005427284eb08d60a840c2821303a60d9c272818508d607ca150c2a106fe134c02f8101002a3a2c2358d8f06d60dfc0af84e5064f206c40e849110310a8602f837f08d60dac2698101002a139427582a0802b0e0c00a42ad8d6e432a155cc9f016635aa0c4c1891e123b12150c21303a607ce73484c51b1d078640b814f0f8e1d140f9881d093634f200ac0150a7e078427641db84a60bbc17581da83c311ac1bf82ab037606fc15681450282017c6b081e1064e0d9c014881f0fda3b9c15082e90fed0c9e00a82ab055a11ac0a081e106fe0d9c29f837f00be0c9c2028aac864f0c9c18b837f1e1243520f0c05f06fe0aac0df846b1ac205142698019031e0d9c0f042b5828213b2156c0150a7e13b41bf805f08d62d6214dc36705350aae80280148337062409b819b21f10a6e01283a71e1109de01d8f6284e301c4138803b1e123e32102c36b01470fb46c74015870e0052021cd35084634ea00ac349037e0814826837f00be376414d8331008611ac3ac82e7002a106c13690af0569005602f837f037e30ac2768331002a3aa408e82ab01460d5c28582a481470cc4051913305d20822021c349037e413402f837f1bb20a6c19880431a4a35841a882ad04ee0d9c2ec881f0ca62072156c12306ce1764014881b187a0a6213bc82f002a1d1413b839702150a6e02f837f209a0d2415684ed06de0b9c14d436f80be0dfc0df8d251ac20c0c1b38808856b0d5c15a8dc686af02c460642ad837e11ac0a284e71b2634941a8835704da0c0c156899f0dd619044d043579b260d4473489a30dd60ab415543518a6a14e46e5429b8a160a6a102c349037e0814826837f00be0d4479e8f4309da10cc21d815d06360056285801486a3364c1548d611a4a0c0c6c585f3102220cc1988121017a1e32050c051201e0282155cbc720fa0aaa1a7c3eb1a710d3605e8d8a80a3403c0284349840a13d2154c2a91b0d0816826837f00be11ac2348349037e139c0a08d931b1e34946b08535060620343db820504c239cc02943498692142c279434980be0dfc2358e691b260d9c14c42ad86060ab2199c3330a210d1e288838703b10c6e1f783488087010c276850b00be0dfc7e2836b1b260a643a285d906fe3f141b58346808711a41bf8fc506d6413402f84d3069a1bac28584f30a1e0c6c40d81bf0282051440c82050086124c00c8d6c869b0d343a2820503c102860508502869b0a645b643499b9a378c6f68d7d03f60d0a1a3c4d303c3207c3f688211012176c32181e0868702f460442998532207a18dc81f103a206c3288dcd1bda14dc6aa416583763dec1bf8164861708c46b043098a7a09fe22f84ec813f2ff4669809f1c3d08ce40588310cba20ba117c22f06120c2c2168d0681c308cc5ec8cfd01c232ca119c081176e038c5d64085831208cc18d808504fd0ce60f58d54866f01f400990311c8909ae13583370cb219744244337901e1944408432f8e8a0f240a741eb8f9607ac3ef431f8cc2196c407422f845e103c68443119dfa18843b5865f10950c2e213841f1a090c262178a9908463452078c30901e2235432f88a081e319840784309917e22f432e889e85f71d14756814e808b011460c421f90561fbc418882d091a087a0fac1f5083e10a46a242b385660f62172c78d0f1619443c441f59aae108c6a141e7859e0f640f381f50fc10b4e823868485670acc3db81e70fc10806169820085c3210c423863d10890b764e189c10c86264a16ac80b105e193441a42d3859a211c3208844859b196c325884a857320bc418849d0f610ace0fa81eb0f5108061008832852f24cc4948297125d0abe3d781f510350a766b88d211afa09b429c829d137e18f44e140cb81960a26144865d0c9a) (q (ReplayFast.packedGroup 6 0x10c1168d7c809f03c42d1805f06fe005402285bf0e8e14f4269810104b2358408b85fd0ce2162c0928129025e08b4038803b01b201bc053804f0e59036664580fd01b2187a097c6e504aa0bcc1eb81fe82530da41128dc8824b00543a384d300be0dfc08085bf01e2168c29e804504b2045c2fe858b0ce2358422f8369098611f40238125045a04e4038803b06a60a3c3968017009e453a092c6e505220954077804107ae3c5c1e2411782ba364c07dc43b05a903c6184801480870b54136804306060b3c40680db83de1f6a056c071201e24b403180a70152045c61b80a38cc2192c40940638a06036c3be4047802a117c7994045802a117c0d6403f9eb2395c0c5814e806302cc606401f824a3a44094401d802a14f47e94015870e011400f853f08d63cf41d584d300be0dfc08080150c0e00c42f68383003a011c1c7401d8062134c02f837f0202005400f8607008a199429f83831e7a018c1e882b71e860eac1ca86790c0a18242f68ea3003a145c01f82ed062e07fc86180a51b92376c1b680a280c70dfc7e2804580be0dfc6e9837f003e14fc2698101002a00c41f9836702f2017c1bf8367003e134c080801500620fcc2fe86090a7e13ac0ed8063008a04bc6e9404787e600ba022c4d302022a2c0cd403189a6017c1bf8101002a007c29f8609008a02b407880fb00621814303814d1e7a3d0c1ca801d07060eac2f6838f026604fc8258e37074a0f1c25180470522056c4968161069e14dc66141618f16125c3c2415b8556097a01fd0f91c6e062401f83c6829b017c1bf801f0a7e01140f080fb815a134c0808015003e181473840f189a6017c1bf8101002a007c29f8031015a03c40228fc506d6058a078c2b1032a198c13d8ec313a2056c28840ad815a007c29f804509a6017c1bf8101002a181c2f6838301e23cf41d5839681e3017c1bf801f0a7e01140568d8f06ce240a056c387008a134c1bf8101002a007c331853f0062181482385d70296091c122844b0689028e1fb83d280f735d41338d70808b0dfc022815f0286007c29f84d300be040400a84eb08d617f43048a8b1ac212dc031819b0c5e1444178821080c711ac0f4404586fe11ac1b3805f06fe134c0808015003e11ac29f86091b1e13ac2fe812f00be0dfc2698101002a007c235853f006218246c785fd151640b402284eb00c6094c739904b127a23b4249893a80c713ac23584d3020209c43728296808b0dfc00f853f09a6017c080801509d611ac018836b04060abc69240318376007c29f84f1003e00c4269805f06fe040400a866507e606ec7bd85fd0c1214fc0d281611516007c269837f02020054332853f034a0c9418a81bb0bfa40b40b28f090a220e34225803b00c500c679a81bb003e14fc81784d300be0dfc0808015003e182429f803102be44f40a18f7b06d606ec18540318376007c29f821a803f0e1c1c180a31e8611ac79e8f7b09a6017c1bf8101002a01141f9807b1f8a184c3ac83fd07f23a646ec801f029e13a4018401f866209cc00f81268063412c018839b1b961a8469e407b86fe028c7bd804509a6040400a807b09d210ec0ae80ad20961f2a056c4e908d60fcc14a82c3029a112c10f407b9ef601ec056857f0bca0984241833281470e1c1c1837f01e2011407d81f306ce0dfc269805f020200542748f350c26412c1f985090146363a101c36b0f8d07ce269805f06fe040400a804501f60fcc0f0c36702c705e46c740fb89a60dfc080801501e217fc02280fb0c2613940ed816304c207ca0b1c4d300be0dfc080801501e217fc02280fb09ca13ac30983f3034a05840f085a908890586269810106d6363c097c405098a241c8168247025e09dc0b140f18706134c02f837f0202005402281610406081407884e90412412c6c98d6105521f2c7548d8b017a1dd2104c4d300be0dfc0808015008a2d64101820501e213a4161814d06ce45b41048441045e2052104c12302ba2052078c4f1037e281c10482ef01e21442102c20300be0dfc2698101002a01140b08b59040a13a477c814f1d3213ec010420587e613c40df82611b1e122c01884830afe3a52101c05f06fe134c0808015008a05845ac84e503b62a2c101827303361804196420389a6017c1bf8101002a139402281db151613ac14d8b5883d30dac2728b6b064e057c1f641618a8206ec0b0857909e207860c281bb0a820114269805f06fe040400a81db1fca10640a3844b0a222a2c0b24161837615042788541008a134c1bf8101002a076c7f28161034b057c101851082c30dfc2a084d300be040400a804507e60812022c383008903c675085730afe1862051c939127e123449d404589a6017c1bf8101002a011474580a301e23cf40b085ff07f2376418885c10a1e19da0b0c0f109a6017c1bf8101002a3cf41d585ed0293373c6e381a51ba103c605180f11e6a134c02f837f02020054309816100be0dfc05180f11e6a134c08080150c2605220b0c4e91b2635846928351060620320a4d04b1b26358469283030f8903c621d80f109a6017c1bf8101002a01147458d930a160c42078c04500be0dfc2698101002a10ec7458d9302ba08ca022c0a309a60dfc080801501e213a40a781490d5e112c02285ff0c261d6433b824b057d0116269805f06fe040400a80f109d2028c0a7874502c2) (ReplayFast.packedGroup 6 0x18c02182890196106c090811d02463a6415b8159049e02840b680e90a720a7c153406383ba3a6c2d186190bce415c2df806301d60bf4643806d015900fe02b8017000a0774009845f000a3a6c21d815d007e20bc021833880af005c00280131d3601e402b81bf09d6036c79e804708763ca4021815d0bce20bc41588310ff646ec24b8b6281b7001474d80db022a0fcc15b8e79008600bc090811d20d209743c480411b35045664880ca80af0e5400b800500263a6c06d814d00ad01e600b8005002601e40df84eb1876045408bd01d1e7904560ee8e9b01b6053406585a31d16186403685e7015b02b46904079802e00140ee80131d3601e4023843b008635540ae81eb105d01e600b800500f2004a06dc1dd01b3355406d8d9e80f3077474d811500f20fcc00e80d8822b07746318c6900a610043f0407983ba01e406cc0db1aa901e674d805781b2032a01dc0cf121200ec1db807900ad02960d58952808b030c0524017802e117c8da4017837613c4009815b022a06ec002804507e6005c6e0837107da26f41934045802601140a2861302b604546be81bb000a04e46e081170286084208bc1bb205e056c002821306e2045a0adc1bb072904560dd84f10026056c1f98313008a184c0dd8005002e04546b8816302860dc411841639b360dc41f640178626061400b91b90429045600281152295056e00981bb000a3a6c09c80ca828b184c2ff82910dca031412b8414808b06ec1ca815b028a06ec009804509e105863f087cf032e200200bc3130646005a022cd9f1afa3a5c62885e723760944022415b828a06ec18e902f16cd053621d83f3008505160098145000a05320acc78b0f1219143c7414d87e6052674d801c828b004c0028e9b0376047c09cce8b238a3a7a097cd9b0a3a367208fc15d087608e208ac5330a4636fa06ac0d51a4903c62918d5281b7371406d90fe802709fc00940db8a4e3712036c2cf00da07dc06d406d901a07b43f0401381e200141c4806d124e001488880130bb213cc08f81150225047e00782b50042047c0918402822b0dc414c406d80da249c00281139b3e35540478dc480db01b4135410b9dee432a00bc185002d007621d80428027004c00e40f188d613b2054c0011c1a382c8458bf080a7147429a8d48808314e40fd85231abd007600283888027007400280a922221764020800f09e606ec865815d08760cb414e825505d2004c09f810a80270084009810a8083001400e80a90bb213cc0dd8e790082014c0174041a2222e440218041054a047412e8f170db1014e27981bb0152007473c8261000a07742ec911108d6051479d805306e2241c3ee881b103213f471a40538086056402082a50246014c36c91ab04b902a6276800509e601b40dd81dd020e05040ae843b05461f7c40587b1057205d2036ce6909d9017e31b8631048a15c42e94047a0ea3cf2022cbe11b7636d429d8cba808304841004031819a01fc8b1401d837e13ca00bc3371e3d00161c38004802b00c462b400589a6040400a87470a7a001479e8f7b08ba16b400c861b0706005429e801d000b0e0c00a853d08be010411580171e9213b41bf84d300be040400c806d066200140bb404380860b344218647108d010e41a88310c8a20ba020c3830086005422f853d002e03c4851837f00be0adc02384d30202006430287470bfa162c0bb804101520114089404781e2005c15b8043002a117c29e90a306fe017c1988047031a05dc0418e99201e02a408a8112808f005c078812f00be00541bf853d1b26011c7518511095612b4099c81b0c1e2072097c2ef1fc9011e1bf80150a7a011c1b487ea8253148487341259c8213e208bc48909b101be0d4806e81b339a419740a79eca08fa011c3630045024e22c844c80df146c10e404f899e0e8a023c01720ae03c2022c1151df5010e1158014802f00543a3853d09a6040400b8f7b1e7a11742d68043076a17fc2c5801984b60062021c383002a14f400b801d88ba17b479e83ab00be0dfc0a440178706017c1bf8015002e007422f867b0a7a063402184c10a1e0a82021c01508be14f4276867b215601140498f70803b0e0c02f837f002a007422f80430c3a03c482585ed1b0e362c6b08d8d069a05ac015404380be0dfc00a853d00860e0c0ae843b068d010e00a845f0a7a010c023825909d9011e00a8017003a117c29e80f1008b168c0c68f590baa3ad412382450d8e076425485108087117c29e81bf007e158200ec017002a06ec29e902e802f0e0c00a805f06fe117c29e801d002e19ec6c980cb002a0dfc22f853d06d2143c25f4017808a017c1bf8d61002e013c1bf8047027e08b200cc25703b2145a00bc01900860074022801506fe1d1c22f853d09a60404027817d0dca063c148825504ae0a4c2788041002e38da027c01d002a117c29e837f2365010e00c805f06fe00540228d61003a14f46c980cb0dd6179474a892d063e10ec119401980be0dfc00a80451ac2007422f853d203e09ac6c98685031e006409f91b2803b005422f853d003a062c2768f71002a117c29e805f06fe0114023801d095613b409f84bd04b2358428882bd05b5007602f837f002a007402285bf0e8e117c29e84d302020da4261847d01e2168c027867b0bfe3dc47ac858b0492091480783d71fca1b940ec83a907f2)))) (q (q (ReplayFast.packedGroup 6 0xf6c05c84210acd02de739815f02cd02d61038bee815b2dbc1b191370153081c5f640a19a9a37c470d80011ba20e0405040a58282425a051c917159d028676f8bf4813f081c5f3403386fe00ca03cc0011ba101d621e8223105d01c688581c7220101b60dd84ee80af425c019c6e720dd007602b80710066007202bc05700d901c600e845d000a015c31d807900ea0b8202fc63b1382017c038863d0bb226fa02bc057000a14e407840338066085a03cc63b1921017e31d89c322223a6c02f4075a22209aa038c63b00e1015e0dd805680e30b7402fc05f0545015e1ca801c80670fe479e401d80ae007400980050066380c6838d450a4a0c1c020c1c9034e17847704033803a015c01980130c7600146dc852300820cc4180880c80832d540204057803a37c400e8033000a015c038863b002601e46ba8305085e36e408787090d723124883811080e3007400980051a1a01c46ba8305085e36e4087870916be1ae403280e1022101c68698057803a3664020c01d002618ec1178441000a01c470e40338026343400ec03300ae007400980050c76110c03a40338c76004c221801d00ae18ec2138033000a367431190d31ae20c14020812f21562d6a019c01d00ae004c31d84410066001403ac4270c76349c6ce8525060e188c020403380ae00740028d9707b63674311842715de2f4c07281cf0065015e0098d03003b004c00e85390c76110c036401d803a015c00083811a49015e009800500ca2d940e8838116b10076009801d00ea027c31184230c76001402b8bbf19ca20bc07280f680af188c21180130c760014050805707261bfc38486f90d72028c5e28b9b016e03fc06f909901c1028e311863b1fea083464e8c351f260bd47184057800a33b40dd80568143188c21180130c7600140de81811c61027e0028cff15ae2f7a045c35d147d01e6221861080eb148c299801d000a34cc6df90ab16c90076009863b0882007421180718a4620ba00ec005003a34cc0328b64803b004c31d844108460074417406d884620ba00ec0130a66001467f8bdf1a6636cc6df8001017236445b281910d4601d41264013803a3664009801d00020e046e84047a196014a00ecd95008e004c31d80050a4600748888e9b00c60e0435e8369136626d432a8990803b007402340638c6e0be407a803480af06040524047808e007a029c13d0659011e002801300020e046c840138c76134c0808012808707743f04041938644444c9402f8bc21c0200fc0051bed007629190be802f0104029801f1a8d004e0178013003a005c0c68f6f1b3e00046c9835d049a3ad43f54017802e00bc6aa801d000a044c7a280a91bb100be00e8017000a004c74d8047005e01fc03185ff0c26183406789090086162c816813109e216ac1fc8e8705a2049a021c495019500be00e8005005e063481d8388805f01b40098063003a011c00b80051d36015c74c82b707c6041c002804307f20fec08e8f3d02b200bc42187f1100220e414f879f0b22099404884ae80db004c0318017000a077422f846b09d60514017816080c7004c00e8047000a052202bc00500263a6c00e80cb008f011c02b818d1cae3d6415640579d1609f2023c45f09d6169474f8745021500fe324893680771f9411c803b0cbe193c4eb403b84721f944d08647133900be020812e803f1494704401d802e001400e803f1ef2044c00e803f0026183430985ff002e00140ee8e9b003e00bc023803b092a162c23d8388808f011c065402f9ef2183402b8062803f007401f8f790026183430985ff002e00bc00f803b092a162c23d80d4803f004c00b801d007e00bc7bc80051d36032c7ac801e805f184c30685ff000a3a6c03183f30076125473c902d005e353a031c5d1019500fe009801d0c1a184c2ff8017000a077474d803f08be018c7a18f3d076a0ff41fc91bf008635540368e99092a162c33b8131095a052a036c06d025a453c0c5808a80c700fc22f8013003a184c00b800500c635546be8d9f0002364c038849508f6042404f40718c2635f46aa845f03ba01b40c582bf08f601c44968527172901c630982910dca095c06e4063802600743098017000a3a6c0318e99056e415c02183fb023a0564899807116a20a7c29c809c80e33484616829f0a4630ca031c03f002600743098017000a077474d80cb00e2007c023c06d0316395a00fc00500263a6c00b80cb0b7e117c00e86131a42035423d8109052224b405182d507f6395c082801e807f004c00e86130bfe005c00281dd1d3600fc2358f3d008e0ff41fc80431aaa018c74c8261092a39e417f867680c701b409686d104f100fe009801d0c26005c00281dd1d3600fc27580631aaa367c6be841700f20fcc74c82b71cf2200414f802f018a2d8a03cc06d027e0ac4372892c80c7001474d8057022900fe309803f1aaa0fbc15987cf0f7e39e40f887c4807f1834309803f05f6032c74c8e79029d00fe3098145007e015e1f98371026500fe0658e8b0e8a079c1088d20803b005c009800500ae117c01f81bf00c600743488388803b00140ee80d9000a3a6c00e84890b4618642f391bb016a415c00281dd1d36134c03c81f501f501e62d1853900da20e442387e1027e05a43f8883f0b3e055c2294063802600fc0df8c3b0346015c22f8017000a045c0ee80d91d36) (q (ReplayFast.packedGroup 6 0xe1403182e0800f004400c85f10bda001c297810500be18ec10782e700b6034475e840301a218ec00082e104d60b94375811d10021e7c899803a80330044082863b041e0b9c00c838500c600fc29781b501b2211201fc0190012432c008863b070a018c082820f05ce014c0654019820a00cc00c403b812203da00cc0070002047a003c011020a017c31d820f05ce001c2f685f11ae2034475e84030152002403189a3061e048c08e8021006a05ec0c140078022041402f863b041e0b9c1dd807101a20214003800f07023c94760909720de01f40bd81430282245c22d83b50dce08a400c80ec800f01c4008810500be00ec090863b070a018c004820f05ce04642978107036a03ec04e83f90682001c421803f058a048c4a0892b128a213c2c9826500b900fe31d838500c600fc06885ab18bd03663e782c501950276085894880770044082820f0c760b9c0388119083604841c2806300760b140d483e880e3041402f820f002218ec173852f108a0eec30b85e50bce35c418181b3022a002489790cb00a600ec49b83fb07f216ac04e88a080bf004402f80d9002218ec08280710a5a2114088800f06b23b94093411180be038c03840d98bde352a038cd4100bf041400880d900e217b42f7805f070205c202fc0110c76044c2978111021e0e1421d838700bd043e000810280e3004431d810500e2003c1ac8ee5024e0462038c0110c7603642978111021e14bc0008070824f41bc2d683350c29047e008852f00e1044e1b1811280e301c45f140d980224584008852f020a18ec08c80d906c61a3c0d48121070a057421d8949204e047c031c38700c503660088105023214bc31d81a9024200241c290c7004a057421d894901b238dc19f83a52039048608a8010823314bc42241179cde3d641e48e6913590456297807117d9044e0c68465213613247ac819f0d8d0446214802e821f0e14305410b858a00ea082cd291b4e365400080110a72081c082863b17a20e141c38d8d00c642fc6c8410587022f52028c23700a103ee31d82c7058645c201fc03f12a503ae0008be280230414075837d002103ae07580fb000a023c03a40fb81f60412084c001070a2f8a07dc0eb002203ec00880eb070a0df4000820717c5041600880eb06fa038a081c20717c903fe05e804881f700041be8dd481ef2ebc1038cbe81eb00146ce40eb9a8200441c28bed01d603946fb40eb87060042070c07f01d502d66ff80b51a8502b60bf8c9480b700046b4402f8002373a008c05b00220384017800500ae000407a8dd880eb00046eb402f8022016c7a280e1005e34dc00080e0805f00bc00080051e8a023c6f4402f800200bc0568c54805f00047b780051e8a01d4017853707261c042f083930e021a540008ab31bc241040538d6e805f00046f5802f13490386070801100b637e407ac46b1e9103860708d4081e3371c056cf6f06b241bc84b8467015a0f1a070c0e10022016c7b780051bee37cc29080e517da0e046e38475107e40e423f8a3d0681038603f805b00223dbc0028df71be614840728bed07023c046e38e3b20fd016e02d8d950002038202dc01100b603c46aa8f67019e30a2078c011000a2f54041c0e51b51016e6948011000a016c5fa80e51c39016e6ca80110106311403f800100b63622041cc45000a2f546d08da51b52072c29b834b010632ba072c5e10d3e397206fc001188100de0648036802300445a1801101be039469440ef8172421c2e484d70ad903ae066812c81cb00cc071c0011a6d022e000808b1a6d037e0088d4081570f6c20e8e62802300446d380ab0002004406f80e18702362206fc011040e2f5206ec42519f102ae0088d9480d72be40718af680b7063412640379dba1c7401b8102804f0d8c84d83ab031a11940008ddf083a0f6c62d807f004e1b1c77c8237034601ac6bc40118156004402d80d580023752055c03300222dda052c3930e020e041bf85e10dfe1a7479c8c06814715bc08c40a1800201d620e8dce8023016c00080a3015614c405080a507a6431438086950d562b5c1d784a7002201d45ce8baf05b22f1a008c3d30a6243143808695094e06d435583af210e0004008800901aa0e1c29890c50e021b0c00081b5099e408403b844f0eb2317206acaab18ae32f411a8d6a814b06d402d80ab0a623b0405287ce8147028402d80ab014606d4083853101aa000420d841d1b9e39fc62a40a3836a041c29880a301ab3fec06e870081470e0420e81710146081c5fe40a386b20cec1da833d07763e84523800f05ee070411d837f1e760d5474686db014502ae02d80d5000214c403a80ab0ad62c4a055c05b01aa14c403a80a1036a037c7fd87010d2a00ac05586ab01c20ebc594837f01ca03a6501909881cb178459040e1961a1d6422789b106fe2cfa06fc4251669035606a8b7a81bb1a540a8802a81ab035421b8e7f162d035602d80d50836036e7fd87010d2a06d401581070a62054206ac05b014214c45b8841d105d02b6007824080b7016c6fa406f817a02cc6bc8c650b86331a02dcb6f006602b402d406b817a159a02dcdc71be602a403780d4800f0f5c02d8e891d1a0f441e5806b1f1a04ec0d480071256064c42740d9828206a449e404581de0a1c022403386b200cc19e40d5870e37da003c941136e04ec7468006818b) (ReplayFast.packedGroup 6 0x149c29b8b8e804f071c0e48bfa804b03746d1401180020e2c0028dd680072d74013837f00222dc458b800307022bfa001c74b0006009401c8f7917262cf45978b8d02a63f8a012c0030e96046c4f68f7917262cbc5c484a501ce073c8b240038e9600940018039819203a2012c74b0236000e0018fab004a1c02008c0111685004e05783dd002500460088026806b1cc40ef401988d60062013c00116d1007e289801e80232d741c08010803f3cf4283806c8023004400f4025812a2ca200fc37f16f100461be8011004a007c52c868716362c3458f851901dd007e012801f01fa0f8c110838b087a1e745b9808100d5007e0128221002200d4063801f01722cd2012c691004e0044012803596e62c7428f8034804b1a440128b2d004e2dd428f83931eba1bfa013c41d16e50096066831d09ee00e414590910c722bfc012827513f60662012c0250a3e009c5c58b73006b304c1c94027837a18242a882d305ad00964fb8198803f0f8c1c582210485004600f801116ee0df41f181d5004a147c3488b1c804b01445b9401f804a007c5a8837d16ee0ecc013851f16762c141b98b86804f088405e83930d161c02008c01116a1007e00f8025802209d457d401f803e2ddc1be83e301f238041fa401f96ee3f6c1d98f3d07562dd45a88b730a3e02f40e2401d84ea2f8a00ac0010029006e1c58014803306e4022803d211d004e00980ba802b00146ea401385061c6a008c4cb0a323b52004c017041e004a003c01b000e004c01d80e2800f001c009803b002e3dbc02380170022004c7b7818d08ca001c1c280b50032007c5cf400780360044009818d002e119400c803b002a001c00b8013001200ec00d8011031a119400c8001173a005c0098f6f003a081c70d401d8036005c009803b1ede010c013401b802e004c7b78007001202d46a0801f17d90066066801c80130d8c0048024802b000461540138026005c003803f0abe00647a280e28027001c009801105ee001c01f855f002e3d1402480190002001c01f855f0026005c008801b0a2600d400a82808093001c01f855f00260cac008403f86fe001c008801305ee00fc0718018807f0dfc1c38019000a00fc023c0d5040e042201fc019000a00fc0008c5b0032000404f80438142036a01fc387000e004400c800100fe033411b80590756170c002851301ee0e0c000803f1bbe379c05981c4807f043c05980488033350400c80070abe004400b846b05c500d62e182f701860c843048f3d08d606fc051813505ae011481b86a680330e1c00c401f840e01bc3b34019800a02a46fa4011802e001c0088009006a005c00f800700260064617803f00220e0402d803f003e001c0098437002e010c2af8607215e00441c080190a26011c000803f9a8235c400f80070026005c0218011070200642898c5318ce15546314019886e01fc0678019007d007e0088009002e001c00f803586c6009601284b31375007e0088017000e010c2af801f1a8200d461740519c02071201acd4b0dda34841c2851307d63cf41d581c5015a357200fc0110702001c00f803500b6144c0d88c09000202f462b4035803e005c0088381070a010c003855f0dda00d40008d730556380403d403587021bb428981b10002302405e80b11979007e00b8043000e157c2898d71003e03c46f985551bed007e021801700220e0400390d911ce157c03f80130012006c79e90cb012605ec1dc83c11572162c00f80f30bfa19ac01a90f30bd5010e1c380118022010c01dc0171ede0dfc01d4043802e004400380431e8a157a021c37f0023004407180111a8100ee00b80070abe00ec567807d0066127c84b403386b20d540c3906e802300440198016807712cc84b40118022005c7b785c48023001c28980170022157c01d8043002610dc30390af007e00046b48001008f06c41ab8c088087001c01d80011ad2144c0d880010686373a01dc017000e00442af80130076181c21b8c5f007f0ef4898403b97da02646f74011800e00140098017002200fc01d80d50002081c5ce403f800200fc5e382071af100fe0008dd5000203fc0814011800e004c00b801118be00ee21b8e7e8023001405a8d7100762fb46e38383002237c201dc0051be9005e00b8d28805702fc7f8401d80fe014200bc01d070200746ca80070056005c06f402b9b2a00742cb80de803f43640bd8009219604aa00ecbd501062f5400282071b4d006633a903c802f002403f903e80271594002856280230f6c0da80bd1cc600ac7b0869308162862003c011002e001c00280568023005c003801106fa004a00bc0171a6e00046a08017800e005c00c8385002200741c280788033006407580168033001c002802d002200647b780170002375c0e5803a802f001c00280110c7600647b78017003e00fc0438f791ae20c0c5cf8009008e203201fc01f000e0014008863b00323dbc00b8bed070a0574305403b800a18ec00b8042803f001c072801e8033001c0028011002600641c28539000207743f081c703922faa00cc0070022004c1c28bed000e039407a4007800e35440038105007600647d08c6c803300440038019007600fc29c80a4807f10a4709403b8032001c06a40199bea001e08280330032001c07140199a82001e0828033003217b4008852f020a18ec10782e7000e))) (q (q (ReplayFast.packedGroup 6 0x26c0178d55090a10e476980e08037005c00d801f06c24254072803511b2069c01b8c6f000231b201bc07f005205043e340359a26000446c8d10803f0154041401b802e007c018800100aa236400d40319b5231bc23b8ee30756281470a401b9b4e006c6368da71dc6384a00fcb4f0d3e1b0c0e581a709a2067200bc03d000a00d2003c017000e03945a1400780562d7400b8275000e2dda00bc017003e2dda017c4cb036e1382002cf6f0062001401c8f4504c600ba01ac041000a09d401c403380720016000800480470ddc70e401f80922de200cc3791c49005e0008b788013009400480650055002600e80390046146c0da803d002e0024015820f006207242f086cb0e7607e4094816d003200ba00bc023003a06d401c801f0012005c82286990d1a1602011c385007a010400e803f0012005c79e83ab034e031400f8f7900750026004802a801f00dc673400180020de402d400180020de40154001800201541bc800f00a601541bc801f004600c426983db006a00cc028803a801f0de4011800f007500de6a58a051a9900061bc802b035e000400b84cf003e06bc82286931c7a014a000c017148600041c18055005a00ec1de8036800b0014020405b840e007201ac5291e0617bc01a405586f200f2022ce3d0e620112029c383007d008e011800880a3151c19481e502aa06142088f0b08920152022c5ef0a52136a00dc62708ed00560f28155030a06ec2a98059042a086c0288015061a014c00d400b832207940aa800b1d820112010c36109121ebc801802080b3061410d821505d646f40f1825b0a9e40c2028c2eb237a014202bc71d1f09002e1af833b0772082c22a84610ab2064472a8375073a0ddc01489d5232e003400583d513e610fc7c2846f0c5639ec74885eb05e20862029c00d03c501460c281bb1e5a3d8a027c36102e5012e1ba800880930de4002404786ca4572022c35f032215648418029001a002c2c4400180023302020c0011be900fe0008df0807b00046ca403b8002317a01cc0011bed00ce0008df8806300046f9402f8002371a015c00116dd00960008bec804342541b090391031003e00781850d7e16a2007c00f2119000e0678002803f00046f7401d8002350200bc0011a05001e2a9815a800300041c0801e80070a347434001805600c401080e500060004045803103763cac000c0071b4a005c28f8001003a00ec1c9837d0049005e0038cf90062001c1c58003002e0614002854b005e3112010c38b000a0082018c031000e369a018c01f00620e040154031803e001c0184025820e001c012403186fe01a2017c00700060e2c8a8402b800e2f52010c0071b51007e000801d800e362200dc185004202240dc818500ca091c12283190595005612a9050800f0074003838700022f8c00e8015000e0dfc015801b003e000469b800100723092015c383000d007e1c58003003600241e9801d86fe001a00dc0030c5a006a00ac38b002a001a00dc001000e006c003837f0006000400e820f1ba50076001862d003e06e40018185003a00042958fab0e023adc26781af09ba302422791570ea61ad460f401d8002122400f8003071605bc00381850372034c00e803103ae074c08b8085145e450a00fc0030c5a00ac0008003000e007c6b6802304dd007e001802b0002007c00381b701ae02ac1e98023230900ae2958001003e0a146b4401f8006007c1e98001041e374c00080070a5600ac34a870107260e0c01c402b8002129c6b4401f803e17e40018065003e06845d0401f8006001c01180011ba614ac08383910e023adc36181af03be013c0e680950056302200ec5470821001e01f800680333e848379097159e116c00c400780ea0004003801d1ef200fc019801f005d00e62128dd08067000c00e803f000e2aa4092401986b2006401c906500ce091c240803280730d5401c8f3a803b00fc6ea801d007e007c01e8d370716000c00483d3035e26c4488810d008100f600e803f000e007c2278759005f0e4438086c300ee30aa00ec03f1baa00fc0018065003900667de8868800f000401f8dcf00020064000803f000e000c032801f071600242dc83d307261c0434a86ff044e43441c28d3a803f149c28c803d1a7d001e01f802f000e011200cc03f1bad001e00f80030716001c02380191ebe000a00cc047003e01241c58003000e0064001871117fa06f418e8551205d00661c58003003e001c02381bd063a472438086ff0e0e1c8401f8047003e01245f1838b0006001c26981011ede13448688fc1003211d428281c301a5006650f8c0300322ec2024c38b0006007c0038047037a0c748e4803b0721007e023803f003e0f4c000803d1d8e012469b82df1ad1012607583d3000200f476386ff0d3a397453280a7185500f600185270a3e07f200fc03f07a6000c0238f6f007a007c0008bc717d2147c0d59086803f00fc00f83d2807b00fc1e98047003e000450a80a71739007e05c801f0079011e01f8075007e0354000803f0039011601f807480873d1c822403f80ae000a01ecec700771bfc34e85e88073091c030401180960cea001c039000600441038afe8073000489340118072035401c803d002100e65bb838100760e2c0028039007a000c7558b08807b023c001403b8766000c1c5800515fa03945b240398006) (ReplayFast.packedGroup 4 0x138a019c001176100c60008a1e805f00045f1402d80022ee2012c0011741008e0008bfa804300045e6401f80022f5200ec00117ed006e0008afe80130e1c0008008803300040048387002f0004012401580022fd2007c00117f100360008bfc800f00045e0400580022fca001c7150e62026c13482c08003001c001803306f20004689800300660de4018802280030004001803306f231bc0238e23000a38942678da9212a0d847718377089e453470a8e1d008a38a2002c001000600cc1bc8c6f03ca0554016855303760162001c003007a09d40028040800713dc000800d039e000c007909508ee0d84771844f06ea002c81c88d9030a00a472980110e4601340a381a3037208f400b86c9002a02f46e740179a1e010c70840158d92025c67a400f800613dc000802d04ea00546d3400389a2073c0068001008e0d6c0078da51b1211d40018dab0a3a1d82001ca9100fe10e4194800301c204b46d08d63018205fc657400f801a013c000400d988a000427b837506c211dc0c29073005231ac39180208003003c019800d001e00040248022800300640008022801f00340728d4d06ee0072006c407002e006c6948c2f06c2425423b8ee3089e0eac6a5800f07b6012c77283d100e6003400f88d91aa1007e1bc8d53185e29ac0aa8ffd0e62)) (q (ReplayFast.packedGroup 3 0xca003c01f002e003c0038037036a00541ed8019212a113c39a8034803b04dc729401b86f2005a00cc01b06f600aa001c3db1ffa000a000c41b007200641bd803b007a00fc00e855300020e7200ec37b07b60dd41bc800d005e009c00e89190035009e003802308ea1484013911e807f00641bd8039001a00641bd803b0036246401d801900720dec1bc8375007a00fc1ed800f004600bc00380410a2a11d401386fa808300641bd801c807f00348a6800180360d84000403d80320dec01b8014807700641bd8037002a00641bd8421005900e601b841f007e107c1bd8014806f0e141bb8016806b0de401140018002) (ReplayFast.packedGroup 2 0x4004837b0003007c000801711b20062000c01f0002001401280171dc60062000c017000e003c00c801b0046007c1b08001006e453400a80030019000601680b9002e4254012836106f20dd41f1800b016e11dc1e0800103ca02340c2801d005246040088e6d0d9200c401080570026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23754 : (runProg 6 (evenMask 217) (s23754,get4 s23754 0) p23754).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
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
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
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
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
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
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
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
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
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
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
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
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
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
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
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
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h2 h6 h8 h21 h36 h38 h44 h72 h82 h85 h103 h108
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u3 := (R u2 (R u1 Z3 1) 2)
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u9 := (R u2 (R u1 Z5 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u4 := (R u6 (R u2 (R u1 Z36 1) 2) 6)
  have u10 := (R u6 (R u2 (R u1 Z40 1) 2) 6)
  have u18 := (R u6 (R u2 (R u1 Z41 1) 2) 6)
  have u34 := (R u6 (R u2 (R u1 Z42 1) 2) 6)
  have u70 := (R u6 Z247 6)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u102 := (R u103 (R u101 Z1889 101) 103)
  have u97 := (R u103 (R u101 Z1894 101) 103)
  have u109 := (R u103 (R u101 Z1895 101) 103)
  have u117 := (R u103 (R u101 Z1896 101) 103)
  have u69 := (R u103 (R u101 Z1897 101) 103)
  have u39 := (R u103 Z1958 103)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s23754 := ⟨⟨⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4845 u8 8) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1231,(R Z6026 u4 4),Z1231,Z1231⟩,⟨(R Z2378 u109 109),Z7161,(R Z2378 u109 109),(R Z2378 u109 109)⟩,⟨Z3193,Z7807,Z3193,Z3193⟩⟩,⟨⟨Z603,Z5099,Z603,Z603⟩,⟨Z1447,Z6512,Z1447,Z1447⟩,⟨Z2642,(R Z7289 u10 10),Z2642,Z2642⟩,Z3310⟩,⟨⟨Z774,Z5369,Z774,Z774⟩,⟨Z1620,(R Z6742 u4 4),Z1620,Z1620⟩,⟨Z2824,(R (R Z7454 u44 44) u108 108),Z2824,Z2824⟩,Z3690⟩,⟨⟨Z1025,Z5659,Z1025,Z1025⟩,⟨(R u103 (R u101 Z1997 101) 103),(R Z6871 u4 4),(R u103 (R u101 Z1997 101) 103),(R u103 (R u101 Z1997 101) 103)⟩,⟨(R u121 Z2940 121),Z7720,(R u121 Z2940 121),(R u121 Z2940 121)⟩,(R (R Z4759 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u72 72),(R (R (R Z4867 u8 8) u36 36) u72 72),(R (R Z188 u66 66) u72 72),(R (R Z188 u66 66) u72 72)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6158,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2439,(R (R (R Z7195 u10 10) u44 44) u108 108),Z2439,Z2439⟩,⟨Z3211,(R (R Z7827 u44 44) u108 108),Z3211,Z3211⟩⟩,⟨⟨(R Z665 u69 69),Z5144,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1507,(R Z6564 u34 34),Z1507,Z1507⟩,⟨Z2675,(R (R Z7346 u44 44) u108 108),Z2675,Z2675⟩,Z3385⟩,⟨⟨Z819,Z5426,Z819,Z819⟩,⟨Z1648,(R (R Z6762 u4 4) u10 10),Z1648,Z1648⟩,⟨Z2866,(R (R Z7636 u44 44) u108 108),Z2866,Z2866⟩,Z3756⟩,⟨⟨(R u21 (R (R Z1067 u5 5) u17 17) 21),Z5749,(R u21 (R (R Z1067 u5 5) u17 17) 21),(R u21 (R (R Z1067 u5 5) u17 17) 21)⟩,⟨(R u57 Z2076 57),(R (R (R Z7046 u10 10) u44 44) u108 108),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u57 Z2956 57),(R (R (R Z7748 u34 34) u44 44) u108 108),(R u57 Z2956 57),(R u57 Z2956 57)⟩,(R (R Z4781 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z450 65),(R (R Z4895 u8 8) u72 72),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u27 Z1377 27),Z6260,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2485,(R (R Z7248 u10 10) u34 34),Z2485,Z2485⟩,Z3267⟩,⟨⟨Z698,Z5176,Z698,Z698⟩,⟨Z1538,(R (R Z6636 u44 44) u108 108),Z1538,Z1538⟩,⟨Z2695,(R (R Z7370 u44 44) u108 108),Z2695,Z2695⟩,Z3517⟩,⟨⟨(R u82 Z922 82),Z5477,(R u82 Z922 82),(R u82 Z922 82)⟩,⟨(R (R (R Z1763 u66 66) u97 97) u102 102),(R (R Z6819 u4 4) u34 34),(R (R (R Z1763 u66 66) u97 97) u102 102),(R (R (R Z1763 u66 66) u97 97) u102 102)⟩,⟨Z2889,(R (R Z7660 u44 44) u108 108),Z2889,Z2889⟩,Z3829⟩,⟨⟨(R (R Z1145 u70 70) u85 85),Z5848,(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,⟨Z2163,(R (R Z7111 u44 44) u108 108),Z2163,Z2163⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7765 u34 34),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩,(R (R Z4800 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u91 Z541 91),(R Z5078 u36 36),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u27 Z1395 27),(R Z6456 u34 34),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2581,(R Z7266 u10 10),Z2581,Z2581⟩,Z3284⟩,⟨⟨Z726,Z5199,Z726,Z726⟩,⟨(R u27 Z1565 27),Z6690,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2778 u38 38),Z7392,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3596⟩,⟨⟨(R u91 Z973 91),Z5529,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1857,(R (R Z6844 u4 4) u34 34),Z1857,Z1857⟩,⟨Z2909,(R Z7688 u34 34),Z2909,Z2909⟩,Z3875⟩,⟨⟨Z1199,(R Z5982 u4 4),Z1199,Z1199⟩,⟨Z2299,(R Z7136 u34 34),Z2299,Z2299⟩,⟨(R u57 Z3118 57),Z7785,(R u57 Z3118 57),(R u57 Z3118 57)⟩,(R (R Z4822 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),(R (R (R Z4849 u8 8) u36 36) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1238,Z6112,Z1238,Z1238⟩,⟨Z2388,(R Z7177 u10 10),Z2388,Z2388⟩,⟨Z3199,Z7813,Z3199,Z3199⟩⟩,⟨⟨(R Z614 u108 108),Z5104,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1477,(R Z6534 u34 34),Z1477,Z1477⟩,⟨Z2647,(R (R Z7300 u44 44) u108 108),Z2647,Z2647⟩,Z3314⟩,⟨⟨Z781,(R Z5379 u36 36),Z781,Z781⟩,⟨Z1629,(R Z6746 u4 4),Z1629,Z1629⟩,⟨(R u103 Z2838 103),Z7467,(R u103 Z2838 103),(R u103 Z2838 103)⟩,Z3696⟩,⟨⟨(R u82 Z1029 82),Z5677,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R u103 Z2009 103),(R Z6875 u4 4),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u121 Z2944 121),(R (R (R Z7734 u34 34) u44 44) u108 108),(R u121 Z2944 121),(R u121 Z2944 121)⟩,(R (R Z4764 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u72 72),(R (R Z4882 u8 8) u72 72),(R (R Z193 u66 66) u72 72),(R (R Z193 u66 66) u72 72)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z6170 u10 10),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2449,(R (R Z7228 u10 10) u34 34),Z2449,Z2449⟩,⟨Z3236,(R (R Z7832 u44 44) u108 108),Z3236,Z3236⟩⟩,⟨⟨(R (R Z670 u69 69) u109 109),(R Z5151 u36 36),(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,⟨Z1511,(R (R Z6576 u44 44) u108 108),Z1511,Z1511⟩,⟨Z2681,Z7351,Z2681,Z2681⟩,Z3441⟩,⟨⟨(R Z827 u72 72),(R Z5433 u36 36),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1652,(R (R (R Z6772 u4 4) u44 44) u108 108),Z1652,Z1652⟩,⟨Z2870,(R (R (R Z7645 u34 34) u44 44) u108 108),Z2870,Z2870⟩,Z3776⟩,⟨⟨(R u21 Z1099 21),(R Z5774 u36 36),(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R (R Z2112 u97 97) u109 109),(R Z7051 u10 10),(R (R Z2112 u97 97) u109 109),(R (R Z2112 u97 97) u109 109)⟩,⟨(R u121 Z2976 121),(R (R (R Z7752 u34 34) u44 44) u108 108),(R u121 Z2976 121),(R u121 Z2976 121)⟩,(R (R Z4785 u8 8) u72 72)⟩⟩,⟨⟨⟨Z497,(R (R Z4901 u8 8) u72 72),Z497,Z497⟩,⟨(R u91 Z1381 91),Z6272,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u121 Z2516 121),(R (R Z7252 u10 10) u34 34),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3271⟩,⟨⟨Z704,Z5180,Z704,Z704⟩,⟨Z1545,(R (R Z6644 u44 44) u108 108),Z1545,Z1545⟩,⟨Z2699,(R (R Z7377 u44 44) u108 108),Z2699,Z2699⟩,Z3545⟩,⟨⟨(R u82 (R Z932 u66 66) 82),Z5490,(R u82 (R Z932 u66 66) 82),(R u82 (R Z932 u66 66) 82)⟩,⟨(R (R (R (R Z1788 u3 3) u33 33) u36 36) u39 39),(R Z6825 u4 4),(R (R (R (R Z1788 u3 3) u33 33) u36 36) u39 39),(R (R (R (R Z1788 u3 3) u33 33) u36 36) u39 39)⟩,⟨Z2896,Z7665,Z2896,Z2896⟩,Z3840⟩,⟨⟨(R u21 Z1152 21),Z5853,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R Z2169 u108 108),(R (R Z7121 u44 44) u108 108),(R Z2169 u108 108),(R Z2169 u108 108)⟩,⟨(R Z3073 u44 44),Z7771,(R Z3073 u44 44),(R Z3073 u44 44)⟩,(R (R Z4804 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u91 Z550 91),Z5085,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1403 27),(R (R Z6466 u44 44) u108 108),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u82 Z2585 82),(R Z7271 u10 10),(R u82 Z2585 82),(R u82 Z2585 82)⟩,Z3297⟩,⟨⟨Z747,Z5282,Z747,Z747⟩,⟨(R u91 Z1580 91),Z6698,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2794,Z7428,Z2794,Z2794⟩,Z3615⟩,⟨⟨(R u91 Z982 91),Z5540,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R Z1866 u108 108),(R (R (R Z6849 u4 4) u44 44) u108 108),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u57 Z2923 57),(R (R Z7698 u44 44) u108 108),(R u57 Z2923 57),(R u57 Z2923 57)⟩,Z3881⟩,⟨⟨Z1203,(R Z5994 u4 4),Z1203,Z1203⟩,⟨Z2341,Z7141,Z2341,Z2341⟩,⟨(R u121 Z3144 121),Z7789,(R u121 Z3144 121),(R u121 Z3144 121)⟩,(R (R Z4826 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),(R (R Z4857 u8 8) u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1248 u72 72),(R Z6130 u34 34),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2395,(R (R (R Z7181 u10 10) u44 44) u108 108),Z2395,Z2395⟩,⟨Z3203,(R (R Z7819 u44 44) u108 108),Z3203,Z3203⟩⟩,⟨⟨Z621,(R Z5128 u36 36),Z621,Z621⟩,⟨(R Z1498 u85 85),(R (R (R Z6544 u34 34) u44 44) u108 108),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2652,Z7332,Z2652,Z2652⟩,Z3341⟩,⟨⟨(R Z801 u8 8),Z5405,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1636,(R (R Z6753 u4 4) u10 10),Z1636,Z1636⟩,⟨(R Z2854 u117 117),(R (R Z7471 u44 44) u108 108),(R Z2854 u117 117),(R Z2854 u117 117)⟩,Z3719⟩,⟨⟨Z1034,(R Z5713 u36 36),Z1034,Z1034⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u39 39),(R Z6880 u4 4),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u39 39),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u39 39)⟩,⟨(R u57 Z2948 57),(R Z7739 u34 34),(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R (R Z4768 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R (R Z323 u3 3) u5 5) u8 8) u39 39),(R (R Z4886 u8 8) u72 72),(R (R (R (R Z323 u3 3) u5 5) u8 8) u39 39),(R (R (R (R Z323 u3 3) u5 5) u8 8) u39 39)⟩,⟨(R (R Z1332 u10 10) u18 18),(R (R (R Z6206 u10 10) u44 44) u108 108),(R (R Z1332 u10 10) u18 18),(R (R Z1332 u10 10) u18 18)⟩,⟨(R Z2458 u44 44),(R Z7234 u10 10),(R Z2458 u44 44),(R Z2458 u44 44)⟩,⟨Z3258,Z7843,Z3258,Z3258⟩⟩,⟨⟨(R u6 Z679 6),Z5159,(R u6 Z679 6),(R u6 Z679 6)⟩,⟨Z1520,Z6592,Z1520,Z1520⟩,⟨Z2685,(R Z7356 u34 34),Z2685,Z2685⟩,Z3456⟩,⟨⟨(R u82 (R u65 Z866 65) 82),Z5452,(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1656,(R Z6777 u4 4),Z1656,Z1656⟩,⟨Z2875,(R Z7649 u34 34),Z2875,Z2875⟩,Z3810⟩,⟨⟨(R u6 Z1109 6),(R Z5780 u36 36),(R u6 Z1109 6),(R u6 Z1109 6)⟩,⟨(R (R (R Z2141 u10 10) u34 34) u44 44),Z7064,(R (R (R Z2141 u10 10) u34 34) u44 44),(R (R (R Z2141 u10 10) u34 34) u44 44)⟩,⟨(R u121 Z2980 121),(R Z7756 u34 34),(R u121 Z2980 121),(R u121 Z2980 121)⟩,(R (R Z4792 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z506 u66 66),Z5058,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R u91 Z1385 91),Z6280,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2552,(R (R Z7256 u10 10) u34 34),Z2552,Z2552⟩,Z3275⟩,⟨⟨Z713,Z5184,Z713,Z713⟩,⟨Z1549,Z6660,Z1549,Z1549⟩,⟨(R u37 (R u21 Z2716 21) 37),(R (R Z7381 u44 44) u108 108),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3564⟩,⟨⟨Z936,Z5503,Z936,Z936⟩,⟨Z1801,(R (R (R Z6832 u4 4) u44 44) u108 108),Z1801,Z1801⟩,⟨Z2900,(R (R Z7670 u44 44) u108 108),Z2900,Z2900⟩,Z3860⟩,⟨⟨Z1180,Z5863,Z1180,Z1180⟩,⟨(R Z2217 u108 108),(R Z7128 u34 34),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R Z3099 u108 108),(R (R Z7777 u44 44) u108 108),(R Z3099 u108 108),(R Z3099 u108 108)⟩,(R (R Z4810 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u91 Z558 91),Z5089,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1424 91),Z6478,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2594,(R (R (R Z7277 u10 10) u44 44) u108 108),Z2594,Z2594⟩,Z3302⟩,⟨⟨Z754,Z5333,Z754,Z754⟩,⟨(R u91 Z1590 91),Z6706,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R (R Z2802 u102 102) u117 117),Z7438,(R (R Z2802 u102 102) u117 117),(R (R Z2802 u102 102) u117 117)⟩,Z3644⟩,⟨⟨(R (R Z1012 u4 4) u18 18),Z5572,(R (R Z1012 u4 4) u18 18),(R (R Z1012 u4 4) u18 18)⟩,⟨(R Z1870 u108 108),(R (R (R Z6863 u4 4) u44 44) u108 108),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u121 Z2931 121),(R (R Z7705 u44 44) u108 108),(R u121 Z2931 121),(R u121 Z2931 121)⟩,(R (R Z4751 u8 8) u72 72)⟩,⟨⟨Z1210,(R Z6008 u4 4),Z1210,Z1210⟩,⟨(R Z2350 u38 38),Z7151,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3173,(R (R Z7798 u44 44) u108 108),Z3173,Z3173⟩,(R (R Z4834 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨Z175,(R (R (R Z4863 u8 8) u36 36) u72 72),Z175,Z175⟩,⟨(R Z1252 u72 72),Z6146,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R Z2431 u109 109),(R Z7187 u10 10),(R Z2431 u109 109),(R Z2431 u109 109)⟩,⟨Z3207,(R (R Z7823 u44 44) u108 108),Z3207,Z3207⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z5135,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨Z1502,(R Z6554 u34 34),Z1502,Z1502⟩,⟨Z2660,Z7338,Z2660,Z2660⟩,Z3378⟩,⟨⟨Z809,Z5415,Z809,Z809⟩,⟨Z1643,(R (R Z6758 u4 4) u10 10),Z1643,Z1643⟩,⟨Z2862,Z7476,Z2862,Z2862⟩,Z3746⟩,⟨⟨(R u21 Z1051 21),Z5737,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R u103 Z2045 103),(R Z7038 u10 10),(R u103 Z2045 103),(R u103 Z2045 103)⟩,⟨(R u57 Z2952 57),(R Z7743 u34 34),(R u57 Z2952 57),(R u57 Z2952 57)⟩,(R (R Z4775 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z437 65),(R (R Z4890 u8 8) u72 72),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u82 Z1353 82),Z6246,(R u82 Z1353 82),(R u82 Z1353 82)⟩,⟨Z2481,(R (R (R Z7241 u10 10) u44 44) u108 108),Z2481,Z2481⟩,Z3263⟩,⟨⟨(R u6 Z686 6),Z5171,(R u6 Z686 6),(R u6 Z686 6)⟩,⟨Z1532,(R (R Z6604 u44 44) u108 108),Z1532,Z1532⟩,⟨Z2690,(R Z7360 u34 34),Z2690,Z2690⟩,Z3475⟩,⟨⟨(R u82 Z914 82),(R Z5467 u36 36),(R u82 Z914 82),(R u82 Z914 82)⟩,⟨(R (R Z1759 u97 97) u102 102),(R Z6788 u4 4),(R (R Z1759 u97 97) u102 102),(R (R Z1759 u97 97) u102 102)⟩,⟨Z2879,Z7654,Z2879,Z2879⟩,Z3818⟩,⟨⟨(R u82 Z1132 82),Z5838,(R u82 Z1132 82),(R u82 Z1132 82)⟩,⟨Z2152,(R (R Z7075 u44 44) u108 108),Z2152,Z2152⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7761 u34 34),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩,(R (R Z4796 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z511 u66 66),Z5071,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R u91 Z1390 91),(R (R Z6324 u44 44) u108 108),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u82 Z2574 82),(R Z7261 u10 10),(R u82 Z2574 82),(R u82 Z2574 82)⟩,Z3279⟩,⟨⟨(R Z721 u70 70),Z5189,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨Z1553,Z6674,Z1553,Z1553⟩,⟨Z2764,Z7385,Z2764,Z2764⟩,Z3570⟩,⟨⟨(R u91 Z964 91),Z5510,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1848,(R (R Z6839 u4 4) u34 34),Z1848,Z1848⟩,⟨Z2904,Z7674,Z2904,Z2904⟩,Z3866⟩,⟨⟨(R Z1195 u85 85),Z5871,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2222,(R Z7132 u34 34),Z2222,Z2222⟩,⟨(R Z3103 u108 108),(R (R Z7781 u44 44) u108 108),(R Z3103 u108 108),(R Z3103 u108 108)⟩,(R (R Z4814 u8 8) u72 72)⟩⟩,⟨⟨⟨Z592,Z5095,Z592,Z592⟩,⟨(R u91 Z1428 91),Z6498,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2621,(R Z7281 u10 10),Z2621,Z2621⟩,Z3306⟩,⟨⟨Z764,(R Z5353 u36 36),Z764,Z764⟩,⟨(R u91 Z1597 91),(R Z6733 u4 4),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2808,(R (R (R Z7446 u34 34) u44 44) u108 108),Z2808,Z2808⟩,Z3663⟩,⟨⟨(R u82 Z1016 82),Z5584,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨(R u103 (R u101 Z1987 101) 103),(R (R (R Z6867 u4 4) u44 44) u108 108),(R u103 (R u101 Z1987 101) 103),(R u103 (R u101 Z1987 101) 103)⟩,⟨(R u121 Z2935 121),(R (R Z7715 u44 44) u108 108),(R u121 Z2935 121),(R u121 Z2935 121)⟩,(R (R Z4755 u8 8) u72 72)⟩,⟨⟨(R Z1224 u8 8),(R Z6018 u4 4),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2367,(R (R Z7155 u44 44) u108 108),Z2367,Z2367⟩,⟨Z3180,(R (R Z7802 u44 44) u108 108),Z3180,Z3180⟩,(R (R Z4840 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4846 u8 8) u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1232,(R Z6102 u10 10),Z1232,Z1232⟩,⟨(R (R Z2379 u102 102) u109 109),Z7163,(R (R Z2379 u102 102) u109 109),(R (R Z2379 u102 102) u109 109)⟩,⟨Z3194,Z7810,Z3194,Z3194⟩⟩,⟨⟨Z605,Z5100,Z605,Z605⟩,⟨(R u21 Z1455 21),Z6518,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2644,Z7296,Z2644,Z2644⟩,Z3311⟩,⟨⟨Z775,(R Z5376 u36 36),Z775,Z775⟩,⟨Z1621,(R Z6743 u4 4),Z1621,Z1621⟩,⟨(R Z2827 u39 39),(R (R Z7461 u44 44) u108 108),(R Z2827 u39 39),(R Z2827 u39 39)⟩,Z3691⟩,⟨⟨(R u82 Z1026 82),(R Z5667 u36 36),(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨(R u103 (R u101 Z1998 101) 103),(R Z6872 u4 4),(R u103 (R u101 Z1998 101) 103),(R u103 (R u101 Z1998 101) 103)⟩,⟨(R u121 Z2941 121),Z7721,(R u121 Z2941 121),(R u121 Z2941 121)⟩,(R (R Z4761 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u72 72),(R (R Z4869 u8 8) u72 72),(R (R Z189 u66 66) u72 72),(R (R Z189 u66 66) u72 72)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6160,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2443,(R Z7197 u10 10),Z2443,Z2443⟩,⟨Z3219,(R (R Z7828 u44 44) u108 108),Z3219,Z3219⟩⟩,⟨⟨(R (R Z666 u69 69) u109 109),Z5145,(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,⟨Z1508,(R Z6566 u34 34),Z1508,Z1508⟩,⟨Z2677,Z7347,Z2677,Z2677⟩,Z3386⟩,⟨⟨Z822,Z5428,Z822,Z822⟩,⟨Z1649,(R (R Z6763 u4 4) u10 10),Z1649,Z1649⟩,⟨Z2867,Z7640,Z2867,Z2867⟩,Z3757⟩,⟨⟨Z1095,Z5750,Z1095,Z1095⟩,⟨(R u121 Z2093 121),(R Z7047 u10 10),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2973 121),(R (R (R Z7749 u34 34) u44 44) u108 108),(R u121 Z2973 121),(R u121 Z2973 121)⟩,(R (R Z4782 u8 8) u72 72)⟩⟩,⟨⟨⟨Z455,(R (R Z4898 u8 8) u72 72),Z455,Z455⟩,⟨(R u91 Z1378 91),(R (R Z6266 u44 44) u108 108),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2486 u108 108),(R (R Z7249 u10 10) u34 34),(R Z2486 u108 108),(R Z2486 u108 108)⟩,Z3268⟩,⟨⟨Z700,Z5177,Z700,Z700⟩,⟨Z1539,(R (R Z6638 u44 44) u108 108),Z1539,Z1539⟩,⟨Z2696,Z7371,Z2696,Z2696⟩,Z3519⟩,⟨⟨(R u82 Z924 82),Z5481,(R u82 Z924 82),(R u82 Z924 82)⟩,⟨Z1765,(R (R (R Z6822 u4 4) u44 44) u108 108),Z1765,Z1765⟩,⟨Z2891,Z7661,Z2891,Z2891⟩,Z3830⟩,⟨⟨Z1148,Z5849,Z1148,Z1148⟩,⟨(R Z2164 u108 108),Z7112,(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7766 u34 34),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩,(R (R Z4801 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u91 Z544 91),Z5082,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1397 27),Z6458,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u82 Z2582 82),(R Z7268 u10 10),(R u82 Z2582 82),(R u82 Z2582 82)⟩,Z3291⟩,⟨⟨Z728,Z5214,Z728,Z728⟩,⟨(R u27 Z1566 27),Z6692,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2779 u38 38),Z7394,(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3598⟩,⟨⟨(R u91 Z977 91),Z5530,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1860,(R (R Z6845 u4 4) u34 34),Z1860,Z1860⟩,⟨Z2910,(R (R (R Z7690 u34 34) u44 44) u108 108),Z2910,Z2910⟩,Z3876⟩,⟨⟨(R Z1200 u85 85),(R Z5984 u4 4),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2329,(R (R Z7138 u44 44) u108 108),Z2329,Z2329⟩,⟨(R u57 Z3124 57),Z7786,(R u57 Z3124 57),(R u57 Z3124 57)⟩,(R (R Z4823 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),(R (R Z4852 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1240,Z6122,Z1240,Z1240⟩,⟨Z2389,(R (R Z7178 u10 10) u34 34),Z2389,Z2389⟩,⟨Z3200,Z7814,Z3200,Z3200⟩⟩,⟨⟨(R Z615 u108 108),(R Z5105 u36 36),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1483,(R Z6536 u34 34),Z1483,Z1483⟩,⟨Z2648,Z7301,Z2648,Z2648⟩,Z3315⟩,⟨⟨Z787,Z5401,Z787,Z787⟩,⟨Z1631,(R (R Z6748 u4 4) u10 10),Z1631,Z1631⟩,⟨(R u103 Z2840 103),(R (R Z7468 u44 44) u108 108),(R u103 Z2840 103),(R u103 Z2840 103)⟩,Z3707⟩,⟨⟨(R u82 Z1030 82),Z5695,(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨Z2011,(R Z6877 u4 4),Z2011,Z2011⟩,⟨(R u121 Z2945 121),(R Z7735 u34 34),(R u121 Z2945 121),(R u121 Z2945 121)⟩,(R (R Z4765 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R u6 (R Z271 u5 5) 6) u8 8) u38 38),(R (R Z4883 u8 8) u72 72),(R (R (R u6 (R Z271 u5 5) 6) u8 8) u38 38),(R (R (R u6 (R Z271 u5 5) 6) u8 8) u38 38)⟩,⟨(R Z1329 u18 18),(R Z6186 u10 10),(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨Z2450,(R Z7229 u10 10),Z2450,Z2450⟩,⟨Z3241,Z7836,Z3241,Z3241⟩⟩,⟨⟨Z671,(R Z5152 u36 36),Z671,Z671⟩,⟨Z1513,Z6580,Z1513,Z1513⟩,⟨Z2682,(R Z7353 u34 34),Z2682,Z2682⟩,Z3443⟩,⟨⟨(R Z828 u72 72),Z5439,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1653,(R Z6773 u4 4),Z1653,Z1653⟩,⟨Z2871,(R Z7646 u34 34),Z2871,Z2871⟩,Z3784⟩,⟨⟨(R u21 (R u6 Z1103 6) 21),(R Z5775 u36 36),(R u21 (R u6 Z1103 6) 21),(R u21 (R u6 Z1103 6) 21)⟩,⟨Z2117,Z7057,Z2117,Z2117⟩,⟨(R u121 Z2977 121),(R (R (R Z7753 u34 34) u44 44) u108 108),(R u121 Z2977 121),(R u121 Z2977 121)⟩,(R (R Z4787 u8 8) u72 72)⟩⟩,⟨⟨⟨Z498,(R (R Z4902 u8 8) u72 72),Z498,Z498⟩,⟨(R u91 Z1382 91),Z6274,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u121 Z2529 121),(R (R Z7253 u10 10) u34 34),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3272⟩,⟨⟨Z707,Z5181,Z707,Z707⟩,⟨Z1546,(R (R Z6646 u44 44) u108 108),Z1546,Z1546⟩,⟨(R u37 Z2703 37),(R (R Z7378 u44 44) u108 108),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3546⟩,⟨⟨(R u82 (R Z933 u66 66) 82),Z5491,(R u82 (R Z933 u66 66) 82),(R u82 (R Z933 u66 66) 82)⟩,⟨(R u103 Z1797 103),(R Z6826 u4 4),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2897,(R (R Z7667 u44 44) u108 108),Z2897,Z2897⟩,Z3854⟩,⟨⟨Z1158,Z5854,Z1158,Z1158⟩,⟨Z2170,Z7122,Z2170,Z2170⟩,⟨Z3074,Z7772,Z3074,Z3074⟩,(R (R Z4806 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u91 Z554 91),Z5086,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1421 91),(R (R Z6468 u44 44) u108 108),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u82 Z2586 82),(R (R (R Z7274 u10 10) u44 44) u108 108),(R u82 Z2586 82),(R u82 Z2586 82)⟩,Z3298⟩,⟨⟨Z751,Z5303,Z751,Z751⟩,⟨(R u91 Z1584 91),Z6700,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2797,Z7430,Z2797,Z2797⟩,Z3616⟩,⟨⟨Z985,(R Z5545 u36 36),Z985,Z985⟩,⟨Z1867,(R Z6852 u4 4),Z1867,Z1867⟩,⟨(R u57 Z2926 57),Z7699,(R u57 Z2926 57),(R u57 Z2926 57)⟩,Z3882⟩,⟨⟨Z1205,(R Z5998 u4 4),Z1205,Z1205⟩,⟨Z2342,Z7143,Z2342,Z2342⟩,⟨(R (R Z3155 u109 109) u117 117),Z7792,(R (R Z3155 u109 109) u117 117),(R (R Z3155 u109 109) u117 117)⟩,(R (R Z4827 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z129 65),(R (R Z4858 u8 8) u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1249,Z6134,Z1249,Z1249⟩,⟨Z2401,(R Z7182 u10 10),Z2401,Z2401⟩,⟨Z3204,(R (R Z7820 u44 44) u108 108),Z3204,Z3204⟩⟩,⟨⟨Z622,Z5129,Z622,Z622⟩,⟨(R Z1499 u85 85),(R Z6546 u34 34),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2654,(R Z7333 u34 34),Z2654,Z2654⟩,Z3372⟩,⟨⟨(R Z802 u8 8),Z5408,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1640,(R (R Z6755 u4 4) u10 10),Z1640,Z1640⟩,⟨Z2859,(R (R Z7472 u44 44) u108 108),Z2859,Z2859⟩,Z3739⟩,⟨⟨Z1035,Z5734,Z1035,Z1035⟩,⟨(R (R (R Z2035 u8 8) u38 38) u39 39),(R Z6881 u4 4),(R (R (R Z2035 u8 8) u38 38) u39 39),(R (R (R Z2035 u8 8) u38 38) u39 39)⟩,⟨(R u57 Z2949 57),(R Z7740 u34 34),(R u57 Z2949 57),(R u57 Z2949 57)⟩,(R (R Z4769 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),(R (R Z4887 u8 8) u72 72),(R (R (R Z324 u5 5) u8 8) u39 39),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨(R u82 Z1344 82),(R Z6218 u10 10),(R u82 Z1344 82),(R u82 Z1344 82)⟩,⟨(R Z2461 u44 44),(R Z7236 u10 10),(R Z2461 u44 44),(R Z2461 u44 44)⟩,⟨Z3259,Z7844,Z3259,Z3259⟩⟩,⟨⟨(R u6 Z680 6),Z5162,(R u6 Z680 6),(R u6 Z680 6)⟩,⟨Z1524,Z6596,Z1524,Z1524⟩,⟨Z2686,(R Z7357 u34 34),Z2686,Z2686⟩,Z3463⟩,⟨⟨(R u82 Z910 82),(R Z5454 u36 36),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1657,(R Z6782 u4 4),Z1657,Z1657⟩,⟨Z2876,(R Z7650 u34 34),Z2876,Z2876⟩,Z3811⟩,⟨⟨Z1110,(R Z5783 u36 36),Z1110,Z1110⟩,⟨(R (R (R Z2143 u10 10) u34 34) u44 44),Z7065,(R (R (R Z2143 u10 10) u34 34) u44 44),(R (R (R Z2143 u10 10) u34 34) u44 44)⟩,⟨(R u121 Z2981 121),(R Z7757 u34 34),(R u121 Z2981 121),(R u121 Z2981 121)⟩,(R (R Z4793 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z507 u66 66),Z5065,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R u91 Z1387 91),Z6286,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2563 u18 18),(R Z7257 u10 10),(R Z2563 u18 18),(R Z2563 u18 18)⟩,Z3276⟩,⟨⟨Z716,Z5185,Z716,Z716⟩,⟨Z1550,Z6664,Z1550,Z1550⟩,⟨Z2753,(R (R Z7382 u44 44) u108 108),Z2753,Z2753⟩,Z3566⟩,⟨⟨(R u27 Z941 27),Z5505,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1811,(R Z6833 u4 4),Z1811,Z1811⟩,⟨Z2901,(R (R Z7671 u44 44) u108 108),Z2901,Z2901⟩,Z3861⟩,⟨⟨Z1181,Z5865,Z1181,Z1181⟩,⟨(R Z2219 u108 108),(R Z7129 u34 34),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨Z3100,(R (R Z7778 u44 44) u108 108),Z3100,Z3100⟩,(R (R Z4811 u8 8) u72 72)⟩⟩,⟨⟨⟨Z560,Z5090,Z560,Z560⟩,⟨(R u91 Z1425 91),Z6482,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2597,(R Z7278 u10 10),Z2597,Z2597⟩,Z3303⟩,⟨⟨Z755,Z5335,Z755,Z755⟩,⟨(R u91 Z1591 91),Z6710,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R (R Z2803 u102 102) u117 117),Z7440,(R (R Z2803 u102 102) u117 117),(R (R Z2803 u102 102) u117 117)⟩,Z3645⟩,⟨⟨(R (R Z1013 u4 4) u18 18),Z5578,(R (R Z1013 u4 4) u18 18),(R (R Z1013 u4 4) u18 18)⟩,⟨(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u39 39),(R (R (R Z6864 u4 4) u44 44) u108 108),(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u39 39),(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u39 39)⟩,⟨(R u121 Z2932 121),(R (R Z7712 u44 44) u108 108),(R u121 Z2932 121),(R u121 Z2932 121)⟩,(R (R Z4752 u8 8) u72 72)⟩,⟨⟨Z1212,(R Z6010 u4 4),Z1212,Z1212⟩,⟨(R Z2351 u38 38),(R (R Z7152 u44 44) u108 108),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3174,(R (R Z7799 u44 44) u108 108),Z3174,Z3174⟩,(R (R Z4836 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨Z176,(R (R (R Z4864 u8 8) u36 36) u72 72),Z176,Z176⟩,⟨(R Z1253 u72 72),Z6150,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2435,(R Z7190 u10 10),Z2435,Z2435⟩,⟨Z3208,(R (R Z7824 u44 44) u108 108),Z3208,Z3208⟩⟩,⟨⟨(R Z642 u5 5),Z5136,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1504,(R Z6556 u34 34),Z1504,Z1504⟩,⟨Z2662,Z7339,Z2662,Z2662⟩,Z3380⟩,⟨⟨Z810,Z5417,Z810,Z810⟩,⟨Z1644,(R (R Z6759 u4 4) u10 10),Z1644,Z1644⟩,⟨Z2863,Z7478,Z2863,Z2863⟩,Z3749⟩,⟨⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),Z5739,(R u21 (R (R Z1063 u5 5) u17 17) 21),(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,⟨Z2054,(R (R Z7043 u10 10) u34 34),Z2054,Z2054⟩,⟨(R u57 Z2953 57),(R Z7744 u34 34),(R u57 Z2953 57),(R u57 Z2953 57)⟩,(R (R Z4776 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z441 65),(R (R Z4891 u8 8) u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1356,Z6250,Z1356,Z1356⟩,⟨(R Z2482 u108 108),(R Z7242 u10 10),(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3264⟩,⟨⟨Z687,Z5172,Z687,Z687⟩,⟨Z1533,Z6616,Z1533,Z1533⟩,⟨Z2692,(R Z7361 u34 34),Z2692,Z2692⟩,Z3509⟩,⟨⟨(R u82 Z916 82),(R Z5468 u36 36),(R u82 Z916 82),(R u82 Z916 82)⟩,⟨(R (R (R Z1760 u66 66) u97 97) u102 102),(R Z6789 u4 4),(R (R (R Z1760 u66 66) u97 97) u102 102),(R (R (R Z1760 u66 66) u97 97) u102 102)⟩,⟨Z2881,Z7655,Z2881,Z2881⟩,Z3820⟩,⟨⟨(R u82 Z1134 82),Z5839,(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨Z2160,Z7076,Z2160,Z2160⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7762 u34 34),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩,(R (R Z4797 u8 8) u72 72)⟩⟩,⟨⟨⟨Z512,Z5072,Z512,Z512⟩,⟨(R u91 Z1391 91),Z6328,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u82 Z2577 82),(R Z7262 u10 10),(R u82 Z2577 82),(R u82 Z2577 82)⟩,Z3281⟩,⟨⟨(R Z722 u70 70),Z5190,(R Z722 u70 70),(R Z722 u70 70)⟩,⟨(R u27 Z1554 27),Z6680,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2774 u38 38),Z7386,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3572⟩,⟨⟨(R u91 Z967 91),Z5518,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1851,(R (R Z6840 u4 4) u34 34),Z1851,Z1851⟩,⟨Z2905,Z7676,Z2905,Z2905⟩,Z3868⟩,⟨⟨(R Z1196 u85 85),(R Z5958 u4 4),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u37 Z2278 37),(R Z7133 u34 34),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 Z3106 57),Z7782,(R u57 Z3106 57),(R u57 Z3106 57)⟩,(R (R Z4815 u8 8) u72 72)⟩⟩,⟨⟨⟨Z593,Z5096,Z593,Z593⟩,⟨(R u91 Z1429 91),(R (R Z6506 u44 44) u108 108),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2623,(R Z7282 u10 10),Z2623,Z2623⟩,Z3307⟩,⟨⟨Z771,Z5354,Z771,Z771⟩,⟨(R u91 Z1598 91),(R Z6737 u4 4),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2810,(R Z7447 u34 34),Z2810,Z2810⟩,Z3668⟩,⟨⟨(R u82 Z1018 82),Z5594,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R u103 (R u101 Z1988 101) 103),(R (R (R Z6868 u4 4) u44 44) u108 108),(R u103 (R u101 Z1988 101) 103),(R u103 (R u101 Z1988 101) 103)⟩,⟨(R u121 Z2937 121),(R (R Z7716 u44 44) u108 108),(R u121 Z2937 121),(R u121 Z2937 121)⟩,(R (R Z4756 u8 8) u72 72)⟩,⟨⟨(R Z1225 u8 8),(R Z6020 u4 4),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2371,(R (R Z7156 u44 44) u108 108),Z2371,Z2371⟩,⟨Z3181,Z7803,Z3181,Z3181⟩,(R (R Z4842 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4847 u8 8) u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1234,Z6106,Z1234,Z1234⟩,⟨(R (R Z2380 u102 102) u109 109),Z7168,(R (R Z2380 u102 102) u109 109),(R (R Z2380 u102 102) u109 109)⟩,⟨Z3195,Z7811,Z3195,Z3195⟩⟩,⟨⟨Z608,Z5101,Z608,Z608⟩,⟨Z1470,Z6520,Z1470,Z1470⟩,⟨Z2645,(R Z7297 u34 34),Z2645,Z2645⟩,Z3312⟩,⟨⟨Z776,(R Z5377 u36 36),Z776,Z776⟩,⟨Z1622,(R Z6744 u4 4),Z1622,Z1622⟩,⟨(R Z2829 u39 39),Z7462,(R Z2829 u39 39),(R Z2829 u39 39)⟩,Z3692⟩,⟨⟨(R u82 Z1027 82),Z5674,(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨(R u103 (R u101 Z1999 101) 103),(R Z6873 u4 4),(R u103 (R u101 Z1999 101) 103),(R u103 (R u101 Z1999 101) 103)⟩,⟨(R u121 Z2942 121),Z7727,(R u121 Z2942 121),(R u121 Z2942 121)⟩,(R (R Z4762 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u72 72),(R (R Z4874 u8 8) u72 72),(R (R Z190 u66 66) u72 72),(R (R Z190 u66 66) u72 72)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6162,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2444,(R Z7198 u10 10),Z2444,Z2444⟩,⟨Z3233,(R (R Z7830 u44 44) u108 108),Z3233,Z3233⟩⟩,⟨⟨(R (R Z668 u69 69) u109 109),(R Z5148 u36 36),(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,⟨Z1509,(R Z6568 u34 34),Z1509,Z1509⟩,⟨Z2679,Z7349,Z2679,Z2679⟩,Z3390⟩,⟨⟨(R Z824 u72 72),Z5430,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1650,(R Z6767 u4 4),Z1650,Z1650⟩,⟨Z2868,(R Z7643 u34 34),Z2868,Z2868⟩,Z3762⟩,⟨⟨(R u21 Z1097 21),Z5751,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R u121 Z2100 121),(R Z7048 u10 10),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2974 121),(R (R (R Z7750 u34 34) u44 44) u108 108),(R u121 Z2974 121),(R u121 Z2974 121)⟩,(R (R Z4783 u8 8) u72 72)⟩⟩,⟨⟨⟨Z488,(R (R Z4899 u8 8) u72 72),Z488,Z488⟩,⟨(R u91 Z1379 91),(R (R Z6268 u44 44) u108 108),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2487 u108 108),(R (R (R (R Z7250 u10 10) u34 34) u44 44) u108 108),(R Z2487 u108 108),(R Z2487 u108 108)⟩,Z3269⟩,⟨⟨Z701,Z5178,Z701,Z701⟩,⟨Z1541,(R (R Z6640 u44 44) u108 108),Z1541,Z1541⟩,⟨Z2697,Z7373,Z2697,Z2697⟩,Z3524⟩,⟨⟨(R u82 Z927 82),Z5484,(R u82 Z927 82),(R u82 Z927 82)⟩,⟨(R (R (R Z1786 u33 33) u36 36) u39 39),(R Z6823 u4 4),(R (R (R Z1786 u33 33) u36 36) u39 39),(R (R (R Z1786 u33 33) u36 36) u39 39)⟩,⟨Z2892,Z7662,Z2892,Z2892⟩,Z3833⟩,⟨⟨(R u21 Z1150 21),Z5850,(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R Z2165 u108 108),(R Z7118 u34 34),(R Z2165 u108 108),(R Z2165 u108 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7768 u34 34),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩,(R (R Z4802 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u91 Z546 91),Z5083,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u27 Z1398 27),Z6460,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u82 Z2583 82),(R Z7269 u10 10),(R u82 Z2583 82),(R u82 Z2583 82)⟩,Z3294⟩,⟨⟨Z733,Z5215,Z733,Z733⟩,⟨(R u27 Z1570 27),Z6694,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2790,(R Z7424 u34 34),Z2790,Z2790⟩,Z3613⟩,⟨⟨(R u91 Z979 91),Z5535,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1863,(R (R Z6846 u4 4) u34 34),Z1863,Z1863⟩,⟨Z2911,(R Z7693 u34 34),Z2911,Z2911⟩,Z3879⟩,⟨⟨Z1201,(R Z5986 u4 4),Z1201,Z1201⟩,⟨Z2332,Z7139,Z2332,Z2332⟩,⟨(R u121 Z3132 121),Z7787,(R u121 Z3132 121),(R u121 Z3132 121)⟩,(R (R Z4824 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),(R (R Z4855 u8 8) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1242,Z6126,Z1242,Z1242⟩,⟨Z2392,(R Z7179 u10 10),Z2392,Z2392⟩,⟨Z3201,Z7817,Z3201,Z3201⟩⟩,⟨⟨(R Z616 u108 108),Z5109,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R Z1494 u85 85),(R Z6540 u34 34),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2649,Z7303,Z2649,Z2649⟩,Z3326⟩,⟨⟨Z793,Z5403,Z793,Z793⟩,⟨Z1634,(R (R Z6749 u4 4) u10 10),Z1634,Z1634⟩,⟨(R u103 Z2842 103),(R (R Z7469 u44 44) u108 108),(R u103 Z2842 103),(R u103 Z2842 103)⟩,Z3708⟩,⟨⟨(R u82 Z1031 82),Z5700,(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨(R (R (R Z2032 u36 36) u38 38) u39 39),(R Z6878 u4 4),(R (R (R Z2032 u36 36) u38 38) u39 39),(R (R (R Z2032 u36 36) u38 38) u39 39)⟩,⟨Z2946,(R Z7736 u34 34),Z2946,Z2946⟩,(R (R Z4766 u8 8) u72 72)⟩⟩,⟨⟨⟨Z300,(R (R Z4884 u8 8) u72 72),Z300,Z300⟩,⟨(R Z1330 u10 10),(R Z6190 u10 10),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2451,(R Z7230 u10 10),Z2451,Z2451⟩,⟨Z3245,Z7837,Z3245,Z3245⟩⟩,⟨⟨(R u6 Z673 6),(R Z5154 u36 36),(R u6 Z673 6),(R u6 Z673 6)⟩,⟨Z1518,Z6588,Z1518,Z1518⟩,⟨Z2683,(R Z7354 u34 34),Z2683,Z2683⟩,Z3446⟩,⟨⟨(R Z829 u72 72),Z5441,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1654,(R Z6774 u4 4),Z1654,Z1654⟩,⟨Z2873,(R Z7647 u34 34),Z2873,Z2873⟩,Z3786⟩,⟨⟨(R u21 Z1104 21),(R Z5776 u36 36),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R (R (R Z2139 u10 10) u34 34) u44 44),(R Z7058 u34 34),(R (R (R Z2139 u10 10) u34 34) u44 44),(R (R (R Z2139 u10 10) u34 34) u44 44)⟩,⟨(R u121 Z2978 121),(R Z7754 u34 34),(R u121 Z2978 121),(R u121 Z2978 121)⟩,(R (R Z4788 u8 8) u72 72)⟩⟩,⟨⟨⟨Z501,(R (R Z4903 u8 8) u72 72),Z501,Z501⟩,⟨(R u91 Z1383 91),Z6276,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R (R Z2537 u97 97) u117 117),(R (R Z7254 u10 10) u34 34),(R (R Z2537 u97 97) u117 117),(R (R Z2537 u97 97) u117 117)⟩,Z3273⟩,⟨⟨Z709,Z5182,Z709,Z709⟩,⟨Z1547,(R (R Z6648 u44 44) u108 108),Z1547,Z1547⟩,⟨(R u37 Z2708 37),(R (R Z7379 u44 44) u108 108),(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3550⟩,⟨⟨(R u82 (R Z934 u66 66) 82),Z5493,(R u82 (R Z934 u66 66) 82),(R u82 (R Z934 u66 66) 82)⟩,⟨(R u103 Z1798 103),(R Z6827 u4 4),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2898,(R (R Z7668 u44 44) u108 108),Z2898,Z2898⟩,Z3858⟩,⟨⟨(R u21 Z1162 21),Z5857,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨Z2188,Z7124,Z2188,Z2188⟩,⟨(R Z3075 u44 44),Z7775,(R Z3075 u44 44),(R Z3075 u44 44)⟩,(R (R Z4807 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u91 Z555 91),Z5087,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1422 91),Z6472,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u82 Z2587 82),(R (R (R Z7275 u10 10) u44 44) u108 108),(R u82 Z2587 82),(R u82 Z2587 82)⟩,Z3299⟩,⟨⟨Z752,(R Z5317 u36 36),Z752,Z752⟩,⟨(R u91 Z1585 91),Z6702,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R (R Z2800 u102 102) u117 117),(R Z7434 u34 34),(R (R Z2800 u102 102) u117 117),(R (R Z2800 u102 102) u117 117)⟩,Z3620⟩,⟨⟨Z989,(R Z5546 u36 36),Z989,Z989⟩,⟨(R Z1868 u108 108),(R Z6855 u4 4),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u57 Z2929 57),Z7701,(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z3883⟩,⟨⟨Z1206,(R (R (R Z6002 u4 4) u44 44) u108 108),Z1206,Z1206⟩,⟨Z2345,(R (R Z7145 u44 44) u108 108),Z2345,Z2345⟩,⟨Z3158,Z7793,Z3158,Z3158⟩,(R (R (R Z4828 u8 8) u36 36) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z130 65),(R (R (R Z4861 u8 8) u36 36) u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1250 u72 72),Z6136,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R Z2406 u39 39),(R Z7184 u10 10),(R Z2406 u39 39),(R Z2406 u39 39)⟩,⟨Z3205,(R (R Z7821 u44 44) u108 108),Z3205,Z3205⟩⟩,⟨⟨Z628,Z5131,Z628,Z628⟩,⟨Z1500,(R Z6548 u34 34),Z1500,Z1500⟩,⟨Z2656,(R (R Z7336 u44 44) u108 108),Z2656,Z2656⟩,Z3373⟩,⟨⟨Z806,Z5409,Z806,Z806⟩,⟨Z1641,(R (R Z6756 u4 4) u10 10),Z1641,Z1641⟩,⟨Z2860,Z7474,Z2860,Z2860⟩,Z3742⟩,⟨⟨Z1040,Z5735,Z1040,Z1040⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),(R Z6883 u4 4),(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,⟨(R u57 Z2950 57),(R (R (R Z7741 u34 34) u44 44) u108 108),(R u57 Z2950 57),(R u57 Z2950 57)⟩,(R (R Z4770 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z347 u69 69) u72 72),(R (R Z4888 u8 8) u72 72),(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨(R u82 Z1347 82),(R Z6220 u10 10),(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨Z2465,(R (R Z7238 u10 10) u34 34),Z2465,Z2465⟩,⟨Z3260,Z7851,Z3260,Z3260⟩⟩,⟨⟨Z681,Z5163,Z681,Z681⟩,⟨Z1527,Z6598,Z1527,Z1527⟩,⟨Z2687,(R Z7358 u34 34),Z2687,Z2687⟩,Z3469⟩,⟨⟨(R u82 Z911 82),Z5457,(R u82 Z911 82),(R u82 Z911 82)⟩,⟨Z1658,(R (R (R Z6786 u4 4) u44 44) u108 108),Z1658,Z1658⟩,⟨Z2877,Z7652,Z2877,Z2877⟩,Z3816⟩,⟨⟨(R u6 Z1111 6),(R Z5784 u36 36),(R u6 Z1111 6),(R u6 Z1111 6)⟩,⟨Z2148,Z7071,Z2148,Z2148⟩,⟨(R u121 Z2982 121),(R Z7758 u34 34),(R u121 Z2982 121),(R u121 Z2982 121)⟩,(R (R Z4794 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z509 u66 66),Z5066,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R u91 Z1388 91),Z6308,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2570,(R (R (R Z7258 u10 10) u44 44) u108 108),Z2570,Z2570⟩,Z3277⟩,⟨⟨(R Z718 u70 70),Z5187,(R Z718 u70 70),(R Z718 u70 70)⟩,⟨Z1551,Z6666,Z1551,Z1551⟩,⟨Z2755,Z7383,Z2755,Z2755⟩,Z3568⟩,⟨⟨(R u27 Z945 27),Z5507,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R Z1815 u97 97),(R Z6836 u4 4),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2902,(R (R Z7672 u44 44) u108 108),Z2902,Z2902⟩,Z3862⟩,⟨⟨Z1182,Z5869,Z1182,Z1182⟩,⟨(R Z2220 u108 108),(R (R (R Z7130 u34 34) u44 44) u108 108),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R Z3101 u108 108),(R (R Z7779 u44 44) u108 108),(R Z3101 u108 108),(R Z3101 u108 108)⟩,(R (R Z4812 u8 8) u72 72)⟩⟩,⟨⟨⟨Z565,(R Z5092 u36 36),Z565,Z565⟩,⟨(R u91 Z1426 91),Z6486,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2600,(R Z7279 u10 10),Z2600,Z2600⟩,Z3304⟩,⟨⟨Z758,Z5337,Z758,Z758⟩,⟨(R u91 Z1592 91),(R (R Z6731 u4 4) u10 10),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R (R Z2804 u102 102) u117 117),Z7441,(R (R Z2804 u102 102) u117 117),(R (R Z2804 u102 102) u117 117)⟩,Z3649⟩,⟨⟨(R Z1014 u4 4),Z5579,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R u103 (R u101 Z1985 101) 103),(R (R (R Z6865 u4 4) u44 44) u108 108),(R u103 (R u101 Z1985 101) 103),(R u103 (R u101 Z1985 101) 103)⟩,⟨(R u121 Z2933 121),(R (R Z7713 u44 44) u108 108),(R u121 Z2933 121),(R u121 Z2933 121)⟩,(R (R Z4753 u8 8) u72 72)⟩,⟨⟨Z1214,(R Z6014 u4 4),Z1214,Z1214⟩,⟨(R Z2353 u38 38),(R (R Z7153 u44 44) u108 108),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3178,(R (R Z7800 u44 44) u108 108),Z3178,Z3178⟩,(R (R Z4838 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨Z177,(R (R (R Z4865 u8 8) u36 36) u72 72),Z177,Z177⟩,⟨Z1254,Z6154,Z1254,Z1254⟩,⟨Z2437,(R (R Z7192 u10 10) u34 34),Z2437,Z2437⟩,⟨Z3209,(R (R Z7825 u44 44) u108 108),Z3209,Z3209⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5137,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨Z1505,(R Z6560 u34 34),Z1505,Z1505⟩,⟨Z2665,(R Z7343 u34 34),Z2665,Z2665⟩,Z3382⟩,⟨⟨Z813,Z5420,Z813,Z813⟩,⟨Z1646,(R (R Z6760 u4 4) u10 10),Z1646,Z1646⟩,⟨Z2864,Z7482,Z2864,Z2864⟩,Z3750⟩,⟨⟨(R u21 (R (R Z1065 u5 5) u17 17) 21),Z5747,(R u21 (R (R Z1065 u5 5) u17 17) 21),(R u21 (R (R Z1065 u5 5) u17 17) 21)⟩,⟨(R (R Z2063 u72 72) u102 102),(R Z7044 u10 10),(R (R Z2063 u72 72) u102 102),(R (R Z2063 u72 72) u102 102)⟩,⟨(R u57 Z2954 57),(R Z7746 u34 34),(R u57 Z2954 57),(R u57 Z2954 57)⟩,(R (R Z4777 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z443 65),(R (R Z4893 u8 8) u72 72),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u27 Z1363 27),Z6252,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R Z2483 u108 108),(R Z7244 u10 10),(R Z2483 u108 108),(R Z2483 u108 108)⟩,Z3265⟩,⟨⟨(R u6 Z691 6),Z5174,(R u6 Z691 6),(R u6 Z691 6)⟩,⟨Z1535,(R (R Z6630 u44 44) u108 108),Z1535,Z1535⟩,⟨Z2693,Z7364,Z2693,Z2693⟩,Z3510⟩,⟨⟨(R u82 Z918 82),(R Z5469 u36 36),(R u82 Z918 82),(R u82 Z918 82)⟩,⟨(R (R (R Z1761 u66 66) u97 97) u102 102),(R Z6790 u4 4),(R (R (R Z1761 u66 66) u97 97) u102 102),(R (R (R Z1761 u66 66) u97 97) u102 102)⟩,⟨Z2886,Z7656,Z2886,Z2886⟩,Z3823⟩,⟨⟨Z1136,Z5843,Z1136,Z1136⟩,⟨Z2161,Z7079,Z2161,Z2161⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7763 u34 34),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩,(R (R Z4798 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u27 Z522 27),Z5073,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1392 91),Z6346,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2579,(R Z7263 u10 10),Z2579,Z2579⟩,Z3282⟩,⟨⟨(R Z723 u70 70),Z5191,(R Z723 u70 70),(R Z723 u70 70)⟩,⟨(R u27 Z1558 27),Z6686,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2776 u38 38),Z7387,(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3589⟩,⟨⟨(R u91 Z970 91),Z5519,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1854,(R (R (R (R Z6841 u4 4) u34 34) u44 44) u108 108),Z1854,Z1854⟩,⟨Z2906,Z7680,Z2906,Z2906⟩,Z3873⟩,⟨⟨(R Z1197 u85 85),(R Z5960 u4 4),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u37 Z2285 37),(R Z7134 u34 34),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 Z3111 57),Z7783,(R u57 Z3111 57),(R u57 Z3111 57)⟩,(R (R (R Z4816 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨Z596,Z5097,Z596,Z596⟩,⟨(R u91 Z1430 91),(R (R Z6508 u44 44) u108 108),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2627,(R Z7283 u10 10),Z2627,Z2627⟩,Z3308⟩,⟨⟨Z772,Z5361,Z772,Z772⟩,⟨Z1603,(R (R Z6738 u4 4) u34 34),Z1603,Z1603⟩,⟨Z2813,(R Z7448 u34 34),Z2813,Z2813⟩,Z3670⟩,⟨⟨(R u82 Z1019 82),Z5604,(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨(R u103 (R u101 Z1995 101) 103),(R Z6869 u4 4),(R u103 (R u101 Z1995 101) 103),(R u103 (R u101 Z1995 101) 103)⟩,⟨(R u121 Z2938 121),(R (R Z7717 u44 44) u108 108),(R u121 Z2938 121),(R u121 Z2938 121)⟩,(R (R Z4757 u8 8) u72 72)⟩,⟨⟨(R Z1227 u8 8),(R Z6022 u4 4),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2374,(R (R Z7157 u44 44) u108 108),Z2374,Z2374⟩,⟨Z3186,Z7804,Z3186,Z3186⟩,(R (R Z4843 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97),(R (R Z4848 u8 8) u72 72),(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97),(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97)⟩,⟨Z1236,Z6110,Z1236,Z1236⟩,⟨Z2382,Z7170,Z2382,Z2382⟩,⟨Z3198,Z7812,Z3198,Z3198⟩⟩,⟨⟨Z612,Z5103,Z612,Z612⟩,⟨Z1476,Z6526,Z1476,Z1476⟩,⟨Z2646,Z7299,Z2646,Z2646⟩,Z3313⟩,⟨⟨Z777,(R Z5378 u36 36),Z777,Z777⟩,⟨Z1626,(R Z6745 u4 4),Z1626,Z1626⟩,⟨(R Z2830 u39 39),Z7463,(R Z2830 u39 39),(R Z2830 u39 39)⟩,Z3694⟩,⟨⟨(R u82 Z1028 82),Z5675,(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨(R u103 (R u101 Z2000 101) 103),(R Z6874 u4 4),(R u103 (R u101 Z2000 101) 103),(R u103 (R u101 Z2000 101) 103)⟩,⟨(R u121 Z2943 121),(R Z7733 u34 34),(R u121 Z2943 121),(R u121 Z2943 121)⟩,(R (R Z4763 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z191 u66 66),(R (R Z4876 u8 8) u72 72),(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6166,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2445,(R Z7199 u10 10),Z2445,Z2445⟩,⟨Z3234,(R (R Z7831 u44 44) u108 108),Z3234,Z3234⟩⟩,⟨⟨(R (R Z669 u69 69) u109 109),(R Z5150 u36 36),(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,⟨Z1510,Z6572,Z1510,Z1510⟩,⟨Z2680,Z7350,Z2680,Z2680⟩,Z3433⟩,⟨⟨(R Z825 u72 72),Z5431,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1651,(R Z6768 u4 4),Z1651,Z1651⟩,⟨Z2869,(R Z7644 u34 34),Z2869,Z2869⟩,Z3763⟩,⟨⟨(R u21 (R u6 Z1098 6) 21),(R Z5763 u36 36),(R u21 (R u6 Z1098 6) 21),(R u21 (R u6 Z1098 6) 21)⟩,⟨(R u121 Z2106 121),(R Z7049 u10 10),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2975 121),(R (R (R Z7751 u34 34) u44 44) u108 108),(R u121 Z2975 121),(R u121 Z2975 121)⟩,(R (R Z4784 u8 8) u72 72)⟩⟩,⟨⟨⟨Z492,(R (R Z4900 u8 8) u72 72),Z492,Z492⟩,⟨(R u91 Z1380 91),Z6270,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u57 Z2490 57),(R (R Z7251 u10 10) u34 34),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3270⟩,⟨⟨Z703,Z5179,Z703,Z703⟩,⟨Z1544,(R (R Z6642 u44 44) u108 108),Z1544,Z1544⟩,⟨Z2698,Z7374,Z2698,Z2698⟩,Z3525⟩,⟨⟨(R u82 (R Z930 u66 66) 82),Z5487,(R u82 (R Z930 u66 66) 82),(R u82 (R Z930 u66 66) 82)⟩,⟨(R (R (R (R Z1787 u3 3) u33 33) u36 36) u39 39),(R Z6824 u4 4),(R (R (R (R Z1787 u3 3) u33 33) u36 36) u39 39),(R (R (R (R Z1787 u3 3) u33 33) u36 36) u39 39)⟩,⟨Z2894,Z7663,Z2894,Z2894⟩,Z3835⟩,⟨⟨(R u21 Z1151 21),Z5851,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R Z2166 u108 108),Z7119,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨Z3052,(R (R Z7769 u44 44) u108 108),Z3052,Z3052⟩,(R (R (R Z4803 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R u91 Z548 91),Z5084,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1399 27),Z6462,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2584,(R Z7270 u10 10),Z2584,Z2584⟩,Z3295⟩,⟨⟨Z739,Z5221,Z739,Z739⟩,⟨(R u27 Z1571 27),Z6696,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2792,(R (R Z7427 u44 44) u108 108),Z2792,Z2792⟩,Z3614⟩,⟨⟨(R u91 Z980 91),Z5537,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z1865 u108 108),(R (R Z6847 u4 4) u34 34),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u57 Z2917 57),(R Z7695 u34 34),(R u57 Z2917 57),(R u57 Z2917 57)⟩,Z3880⟩,⟨⟨Z1202,(R (R Z5990 u4 4) u34 34),Z1202,Z1202⟩,⟨Z2339,Z7140,Z2339,Z2339⟩,⟨(R u121 Z3138 121),Z7788,(R u121 Z3138 121),(R u121 Z3138 121)⟩,(R (R Z4825 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),(R (R Z4856 u8 8) u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1245,Z6128,Z1245,Z1245⟩,⟨Z2394,(R Z7180 u10 10),Z2394,Z2394⟩,⟨Z3202,(R (R Z7818 u44 44) u108 108),Z3202,Z3202⟩⟩,⟨⟨Z618,Z5113,Z618,Z618⟩,⟨(R Z1495 u85 85),(R (R (R Z6542 u34 34) u44 44) u108 108),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2651,Z7304,Z2651,Z2651⟩,Z3339⟩,⟨⟨(R Z799 u8 8),Z5404,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1635,(R (R Z6752 u4 4) u10 10),Z1635,Z1635⟩,⟨(R u103 Z2849 103),(R (R Z7470 u44 44) u108 108),(R u103 Z2849 103),(R u103 Z2849 103)⟩,Z3713⟩,⟨⟨Z1032,(R Z5712 u36 36),Z1032,Z1032⟩,⟨(R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39),(R Z6879 u4 4),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39)⟩,⟨(R u57 Z2947 57),(R Z7737 u34 34),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4767 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R (R Z322 u3 3) u5 5) u8 8) u39 39),(R (R Z4885 u8 8) u72 72),(R (R (R (R Z322 u3 3) u5 5) u8 8) u39 39),(R (R (R (R Z322 u3 3) u5 5) u8 8) u39 39)⟩,⟨(R (R Z1331 u10 10) u18 18),(R Z6200 u10 10),(R (R Z1331 u10 10) u18 18),(R (R Z1331 u10 10) u18 18)⟩,⟨Z2455,(R (R (R Z7231 u10 10) u44 44) u108 108),Z2455,Z2455⟩,⟨Z3246,Z7838,Z3246,Z3246⟩⟩,⟨⟨Z675,(R Z5155 u36 36),Z675,Z675⟩,⟨Z1519,Z6590,Z1519,Z1519⟩,⟨Z2684,(R (R (R Z7355 u34 34) u44 44) u108 108),Z2684,Z2684⟩,Z3449⟩,⟨⟨(R u82 (R u65 Z859 65) 82),(R Z5444 u36 36),(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨Z1655,(R Z6776 u4 4),Z1655,Z1655⟩,⟨Z2874,(R Z7648 u34 34),Z2874,Z2874⟩,Z3787⟩,⟨⟨(R u21 (R u6 Z1105 6) 21),(R Z5779 u36 36),(R u21 (R u6 Z1105 6) 21),(R u21 (R u6 Z1105 6) 21)⟩,⟨(R (R Z2140 u10 10) u44 44),Z7059,(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩,⟨(R u121 Z2979 121),(R Z7755 u34 34),(R u121 Z2979 121),(R u121 Z2979 121)⟩,(R (R (R Z4789 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨Z504,Z4962,Z504,Z504⟩,⟨(R u91 Z1384 91),Z6278,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2541,(R (R Z7255 u10 10) u34 34),Z2541,Z2541⟩,Z3274⟩,⟨⟨Z710,Z5183,Z710,Z710⟩,⟨Z1548,Z6658,Z1548,Z1548⟩,⟨(R u37 (R u21 Z2710 21) 37),(R (R Z7380 u44 44) u108 108),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3563⟩,⟨⟨(R u82 (R Z935 u66 66) 82),Z5501,(R u82 (R Z935 u66 66) 82),(R u82 (R Z935 u66 66) 82)⟩,⟨Z1799,(R (R Z6829 u4 4) u34 34),Z1799,Z1799⟩,⟨Z2899,(R (R Z7669 u44 44) u108 108),Z2899,Z2899⟩,Z3859⟩,⟨⟨(R u21 Z1164 21),Z5860,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R Z2193 u44 44),Z7126,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R Z3076 u44 44),(R (R Z7776 u44 44) u108 108),(R Z3076 u44 44),(R Z3076 u44 44)⟩,(R (R Z4809 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u91 Z557 91),Z5088,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1423 91),Z6474,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2588,(R (R (R Z7276 u10 10) u44 44) u108 108),Z2588,Z2588⟩,Z3301⟩,⟨⟨Z753,Z5327,Z753,Z753⟩,⟨(R u91 Z1586 91),Z6704,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2801 u117 117),(R (R Z7437 u44 44) u108 108),(R Z2801 u117 117),(R Z2801 u117 117)⟩,Z3642⟩,⟨⟨(R Z1011 u18 18),(R Z5548 u36 36),(R Z1011 u18 18),(R Z1011 u18 18)⟩,⟨(R Z1869 u108 108),(R (R (R Z6856 u4 4) u44 44) u108 108),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u121 Z2930 121),Z7703,(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z3884⟩,⟨⟨Z1208,(R (R (R Z6004 u4 4) u44 44) u108 108),Z1208,Z1208⟩,⟨Z2348,Z7146,Z2348,Z2348⟩,⟨Z3172,(R (R Z7797 u44 44) u108 108),Z3172,Z3172⟩,(R (R Z4831 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨Z139,(R (R (R Z4862 u8 8) u36 36) u72 72),Z139,Z139⟩,⟨(R Z1251 u72 72),(R (R Z6142 u44 44) u108 108),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2418,(R Z7186 u10 10),Z2418,Z2418⟩,⟨Z3206,(R (R Z7822 u44 44) u108 108),Z3206,Z3206⟩⟩,⟨⟨Z634,Z5132,Z634,Z634⟩,⟨Z1501,(R Z6550 u34 34),Z1501,Z1501⟩,⟨Z2658,Z7337,Z2658,Z2658⟩,Z3376⟩,⟨⟨Z807,Z5412,Z807,Z807⟩,⟨Z1642,(R (R (R (R Z6757 u4 4) u10 10) u44 44) u108 108),Z1642,Z1642⟩,⟨Z2861,Z7475,Z2861,Z2861⟩,Z3743⟩,⟨⟨(R u21 Z1044 21),Z5736,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u103 Z2043 103),(R Z7037 u10 10),(R u103 Z2043 103),(R u103 Z2043 103)⟩,⟨(R u57 Z2951 57),(R Z7742 u34 34),(R u57 Z2951 57),(R u57 Z2951 57)⟩,(R (R Z4772 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z434 65),(R (R Z4889 u8 8) u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u82 Z1350 82),(R Z6226 u10 10),(R u82 Z1350 82),(R u82 Z1350 82)⟩,⟨Z2477,(R Z7239 u10 10),Z2477,Z2477⟩,Z3262⟩,⟨⟨(R u6 Z685 6),Z5165,(R u6 Z685 6),(R u6 Z685 6)⟩,⟨Z1530,(R (R Z6602 u44 44) u108 108),Z1530,Z1530⟩,⟨Z2688,(R Z7359 u34 34),Z2688,Z2688⟩,Z3472⟩,⟨⟨(R u82 Z913 82),Z5460,(R u82 Z913 82),(R u82 Z913 82)⟩,⟨Z1752,(R Z6787 u4 4),Z1752,Z1752⟩,⟨Z2878,(R (R Z7653 u44 44) u108 108),Z2878,Z2878⟩,Z3817⟩,⟨⟨(R u6 Z1115 6),Z5792,(R u6 Z1115 6),(R u6 Z1115 6)⟩,⟨Z2150,(R Z7072 u34 34),Z2150,Z2150⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7760 u34 34),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩,(R (R Z4795 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z510 u66 66),Z5067,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R u91 Z1389 91),(R (R Z6322 u44 44) u108 108),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u82 Z2571 82),(R Z7259 u10 10),(R u82 Z2571 82),(R u82 Z2571 82)⟩,Z3278⟩,⟨⟨(R Z719 u70 70),Z5188,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1552,Z6670,Z1552,Z1552⟩,⟨Z2762,Z7384,Z2762,Z2762⟩,Z3569⟩,⟨⟨(R u27 Z954 27),Z5509,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1847,(R Z6837 u4 4),Z1847,Z1847⟩,⟨Z2903,Z7673,Z2903,Z2903⟩,Z3863⟩,⟨⟨Z1183,Z5870,Z1183,Z1183⟩,⟨(R Z2221 u108 108),(R Z7131 u34 34),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R Z3102 u108 108),(R (R Z7780 u44 44) u108 108),(R Z3102 u108 108),(R Z3102 u108 108)⟩,(R (R Z4813 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z588 u10 10) u44 44),Z5093,(R (R Z588 u10 10) u44 44),(R (R Z588 u10 10) u44 44)⟩,⟨(R u91 Z1427 91),(R Z6496 u34 34),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2616,(R Z7280 u10 10),Z2616,Z2616⟩,Z3305⟩,⟨⟨Z761,Z5338,Z761,Z761⟩,⟨(R u91 Z1596 91),(R Z6732 u4 4),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2806,(R Z7445 u34 34),Z2806,Z2806⟩,Z3661⟩,⟨⟨(R (R Z1015 u4 4) u18 18),Z5580,(R (R Z1015 u4 4) u18 18),(R (R Z1015 u4 4) u18 18)⟩,⟨(R u103 (R u101 Z1986 101) 103),(R (R (R Z6866 u4 4) u44 44) u108 108),(R u103 (R u101 Z1986 101) 103),(R u103 (R u101 Z1986 101) 103)⟩,⟨(R u121 Z2934 121),(R (R Z7714 u44 44) u108 108),(R u121 Z2934 121),(R u121 Z2934 121)⟩,(R (R Z4754 u8 8) u72 72)⟩,⟨⟨Z1219,(R Z6016 u4 4),Z1219,Z1219⟩,⟨(R Z2355 u38 38),(R (R Z7154 u44 44) u108 108),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3179,(R (R Z7801 u44 44) u108 108),Z3179,Z3179⟩,(R (R (R Z4839 u8 8) u36 36) u72 72)⟩⟩⟩,⟨⟨⟨⟨Z187,(R (R (R Z4866 u8 8) u36 36) u72 72),Z187,Z187⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6156,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2438,(R Z7193 u10 10),Z2438,Z2438⟩,⟨Z3210,(R (R Z7826 u44 44) u108 108),Z3210,Z3210⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5141,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨Z1506,(R Z6562 u34 34),Z1506,Z1506⟩,⟨Z2674,Z7344,Z2674,Z2674⟩,Z3384⟩,⟨⟨Z815,(R Z5421 u36 36),Z815,Z815⟩,⟨Z1647,(R (R Z6761 u4 4) u10 10),Z1647,Z1647⟩,⟨Z2865,Z7484,Z2865,Z2865⟩,Z3752⟩,⟨⟨(R u21 (R Z1066 u5 5) 21),Z5748,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u57 Z2067 57),(R Z7045 u10 10),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z2955 57),(R Z7747 u34 34),(R u57 Z2955 57),(R u57 Z2955 57)⟩,(R (R Z4780 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z447 65),(R (R Z4894 u8 8) u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u27 Z1364 27),(R Z6254 u34 34),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R Z2484 u108 108),(R Z7246 u10 10),(R Z2484 u108 108),(R Z2484 u108 108)⟩,Z3266⟩,⟨⟨(R Z694 u10 10),Z5175,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1537,(R (R Z6632 u44 44) u108 108),Z1537,Z1537⟩,⟨Z2694,Z7367,Z2694,Z2694⟩,Z3512⟩,⟨⟨(R u82 Z920 82),(R Z5470 u36 36),(R u82 Z920 82),(R u82 Z920 82)⟩,⟨(R (R Z1762 u66 66) u97 97),(R Z6791 u4 4),(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨Z2887,Z7657,Z2887,Z2887⟩,Z3824⟩,⟨⟨(R u82 Z1139 82),Z5847,(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨Z2162,(R Z7108 u34 34),Z2162,Z2162⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7764 u34 34),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩,(R (R Z4799 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u27 Z531 27),Z5076,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1393 91),(R Z6454 u34 34),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u82 Z2580 82),(R (R (R Z7265 u10 10) u44 44) u108 108),(R u82 Z2580 82),(R u82 Z2580 82)⟩,Z3283⟩,⟨⟨Z724,Z5192,Z724,Z724⟩,⟨(R u27 Z1560 27),Z6688,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2777 u38 38),Z7389,(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3595⟩,⟨⟨(R u91 Z971 91),Z5521,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1856,(R (R Z6843 u4 4) u34 34),Z1856,Z1856⟩,⟨Z2908,Z7683,Z2908,Z2908⟩,Z3874⟩,⟨⟨(R Z1198 u85 85),(R (R Z5962 u4 4) u10 10),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u37 Z2291 37),(R Z7135 u34 34),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 Z3112 57),Z7784,(R u57 Z3112 57),(R u57 Z3112 57)⟩,(R (R Z4819 u8 8) u72 72)⟩⟩,⟨⟨⟨Z602,Z5098,Z602,Z602⟩,⟨Z1446,Z6510,Z1446,Z1446⟩,⟨Z2641,(R Z7287 u10 10),Z2641,Z2641⟩,Z3309⟩,⟨⟨Z773,Z5366,Z773,Z773⟩,⟨Z1606,(R (R (R Z6741 u4 4) u44 44) u108 108),Z1606,Z1606⟩,⟨Z2815,(R Z7451 u34 34),Z2815,Z2815⟩,Z3689⟩,⟨⟨Z1021,(R Z5612 u36 36),Z1021,Z1021⟩,⟨(R u103 (R u101 Z1996 101) 103),(R Z6870 u4 4),(R u103 (R u101 Z1996 101) 103),(R u103 (R u101 Z1996 101) 103)⟩,⟨(R u121 Z2939 121),Z7719,(R u121 Z2939 121),(R u121 Z2939 121)⟩,(R (R (R Z4758 u8 8) u36 36) u72 72)⟩,⟨⟨Z1229,(R Z6024 u4 4),Z1229,Z1229⟩,⟨(R (R Z2377 u102 102) u109 109),Z7159,(R (R Z2377 u102 102) u109 109),(R (R Z2377 u102 102) u109 109)⟩,⟨Z3192,Z7805,Z3192,Z3192⟩,(R (R Z4844 u8 8) u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23754 ok23754)
