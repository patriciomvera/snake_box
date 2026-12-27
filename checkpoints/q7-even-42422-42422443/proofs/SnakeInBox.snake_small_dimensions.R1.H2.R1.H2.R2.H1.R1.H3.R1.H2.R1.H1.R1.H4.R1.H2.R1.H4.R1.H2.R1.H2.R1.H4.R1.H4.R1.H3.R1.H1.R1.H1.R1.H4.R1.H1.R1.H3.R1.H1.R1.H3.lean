import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s32011 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178801) (lf 57349) (lf 57349)) (node (lf 8191210140077751713934) (lf 806222408020246540) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 16980123805) (lf 8191147079233580695564) (lf 16980123805) (lf 16980123805)) (lf 13134604257418382426148)) (node (node (lf 92918464454789) (lf 3178861) (lf 92918464454789) (lf 92918464454789)) (node (lf 15503532199) (lf 1112518860668239898) (lf 15503532199) (lf 15503532199)) (node (lf 1026937276696404100) (lf 6493947549655459119124) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 140203907735783)) (node (node (lf 14161207443) (lf 783720902826508332) (lf 14161207443) (lf 14161207443)) (node (lf 61026184060967) (lf 14899634270) (lf 61026184060967) (lf 61026184060967)) (node (lf 1531287650685304852) (lf 10335420442) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 2023655)) (node (node (lf 85232590831888008332066826) (lf 1080987067146305576) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 16443154597) (lf 7231862342004387381256) (lf 16443154597) (lf 16443154597)) (node (lf 16980336797) (lf 8191237171017337569328) (lf 16980336797) (lf 16980336797)) (lf 141303419248833))) (node (node (node (lf 1335443) (lf 3522875) (lf 1335443) (lf 1335443)) (node (lf 88521357598865) (lf 9396215820) (lf 88521357598865) (lf 88521357598865)) (node (lf 8523341883) (lf 9445732841830971326476) (lf 8523341883) (lf 8523341883)) (lf 13208400242012121219110)) (node (node (lf 9887652997285959254020) (lf 3252619) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 97318121824421) (lf 16577200160) (lf 97318121824421) (lf 97318121824421)) (node (lf 876623) (lf 90169885884436) (lf 876623) (lf 876623)) (lf 1153054011731837104)) (node (node (lf 86321931657363) (lf 131955757809750) (lf 86321931657363) (lf 86321931657363)) (node (lf 16040452263) (lf 1071986465699643500) (lf 16040452263) (lf 16040452263)) (node (lf 1761367) (lf 90170691190816) (lf 1761367) (lf 1761367)) (lf 17114816747)) (node (node (lf 15944730714125) (lf 1080989266974900276) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564839) (lf 9445615746041636225032) (lf 1564839) (lf 1564839)) (node (lf 53332690001951) (lf 1071964470836330564) (lf 53332690001951) (lf 53332690001951)) (lf 3178761))) (node (node (node (lf 13221568645) (lf 3539273) (lf 13221568645) (lf 13221568645)) (node (lf 1368227) (lf 12013649934) (lf 1368227) (lf 1368227)) (node (lf 35738356162593) (lf 8707556835206096961550) (lf 35738356162593) (lf 35738356162593)) (lf 1958123)) (node (node (lf 96217938927759) (lf 86871082819614) (lf 96217938927759) (lf 96217938927759)) (node (lf 15772115117) (lf 1071955128611618852) (lf 15772115117) (lf 15772115117)) (node (lf 1941709) (lf 1071938082557263892) (lf 1941709) (lf 1941709)) (lf 2056439)) (node (node (lf 10671546503) (lf 1080973871932833816) (lf 10671546503) (lf 10671546503)) (node (lf 97318524493969) (lf 7231763262812585050120) (lf 97318524493969) (lf 97318524493969)) (node (lf 14430052505) (lf 1153009474127659040) (lf 14430052505) (lf 14430052505)) (lf 16980549869)) (node (node (lf 10805813389) (lf 9372081019704308629600) (lf 10805813389) (lf 10805813389)) (node (lf 12416622761) (lf 6493893502061884063756) (lf 12416622761) (lf 12416622761)) (node (lf 1843297) (lf 17180917840) (lf 1843297) (lf 1843297)) (lf 3358995))) (node (node (node (lf 10134560903) (lf 3359063) (lf 10134560903) (lf 10134560903)) (node (lf 99517413499043) (lf 1062947928283119636) (lf 99517413499043) (lf 99517413499043)) (node (lf 17248559265) (lf 8781442890692871716878) (lf 17248559265) (lf 17248559265)) (lf 139104396091565)) (node (node (lf 97316510998665) (lf 774704907478728732) (lf 97316510998665) (lf 97316510998665)) (node (lf 11611185293) (lf 1071964475467087940) (lf 11611185293) (lf 11611185293)) (node (lf 1513262256791076936) (lf 90170288537626) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 7852433461)) (node (node (lf 10805780631) (lf 1144046257217454108) (lf 10805780631) (lf 10805780631)) (node (lf 434227) (lf 6051225685288554807304) (lf 434227) (lf 434227)) (node (lf 8255168603) (lf 8707745998485074772004) (lf 8255168603) (lf 8255168603)) (lf 9408965512754617893054)) (node (node (lf 105014166282395) (lf 806234502379896840) (lf 105014166282395) (lf 105014166282395)) (node (lf 16845856923) (lf 693631313797922828) (lf 16845856923) (lf 16845856923)) (lf 1859683) (lf 3522845)))) (node (node (node (node (lf 286727) (lf 3375413) (lf 286727) (lf 286727)) (node (lf 53328528793629) (lf 806232303625043980) (lf 53328528793629) (lf 53328528793629)) (node (lf 1135012671697354924) (lf 882782498147827724) (lf 1135012671697354924) (lf 1135012671697354924)) (lf 125909316706469)) (node (node (lf 7379382255801213173892) (lf 3342701) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8486285992611741450374) (lf 792721503333777440) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 117661570236550) (lf 8707556838504631844884) (lf 117661570236550) (lf 117661570236550)) (lf 140203773485287)) (node (node (lf 15944596496403) (lf 131953073455150) (lf 15944596496403) (lf 15944596496403)) (node (lf 61026049777679) (lf 1071978764487606323) (lf 61026049777679) (lf 61026049777679)) (node (lf 14295916693) (lf 122056126218266) (lf 14295916693) (lf 14295916693)) (lf 16712114361)) (node (node (lf 120407194837147) (lf 1080962878158569516) (lf 120407194837147) (lf 120407194837147)) (node (lf 466967) (lf 8781388844198808289288) (lf 466967) (lf 466967)) (node (lf 16980287693) (lf 11811815472) (lf 16980287693) (lf 16980287693)) (lf 9482770506746634698944))) (node (node (node (lf 1409359877) (lf 3440961) (lf 1409359877) (lf 1409359877)) (node (lf 88521223381137) (lf 1112519959240359948) (lf 88521223381137) (lf 88521223381137)) (node (lf 12953575611) (lf 9445804899425009385484) (lf 12953575611) (lf 12953575611)) (lf 1108016365720846502)) (node (node (lf 918820095555379332) (lf 3187075) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 97318121808009) (lf 1112496871106445348) (lf 97318121808009) (lf 97318121808009)) (node (lf 876635) (lf 792714903646765076) (lf 876635) (lf 876635)) (lf 140753663525040)) (node (node (lf 6641530511650192507012) (lf 131956831551590) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 131403384938639) (lf 5903588682303826657288) (lf 131403384938639) (lf 131403384938639)) (node (lf 1827031) (lf 96767761055776) (lf 1827031) (lf 1827031)) (lf 2072701)) (node (node (lf 88521223397525) (lf 1080973874617188416) (lf 88521223397525) (lf 88521223397525)) (node (lf 2023591) (lf 1071931485487497224) (lf 2023591) (lf 2023591)) (node (lf 105784551419033653416149022) (lf 8781650085962545086532) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3178765))) (node (node (node (lf 11074183301) (lf 3293515) (lf 11074183301) (lf 11074183301)) (node (lf 29139809902627) (lf 1112518859862933518) (lf 29139809902627) (lf 29139809902627)) (node (lf 11806492703664705568816) (lf 720654011073822734) (lf 11806492703664705568816) (lf 11806492703664705568816)) (lf 68726792478821)) (node (node (lf 783713206245908614) (lf 1008898681950724136) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 128655344107682) (lf 1112511165563125808) (lf 128655344107682) (lf 128655344107682)) (node (lf 6376005711) (lf 129752305074196) (lf 6376005711) (lf 6376005711)) (lf 2056403)) (node (node (lf 18143619768329) (lf 1135039057694261272) (lf 18143619768329) (lf 18143619768329)) (node (lf 132503030849681) (lf 8781289765007005958152) (lf 132503030849681) (lf 132503030849681)) (node (lf 16711852233) (lf 130852622024736) (lf 16711852233) (lf 16711852233)) (lf 2089087)) (node (node (lf 1286293) (lf 16576544819) (lf 1286293) (lf 1286293)) (node (lf 12953526425) (lf 78074720927756) (lf 12953526425) (lf 12953526425)) (node (lf 70925010214945) (lf 130856782774366) (lf 70925010214945) (lf 70925010214945)) (lf 3277077))) (node (node (node (lf 11208351879) (lf 3211615) (lf 11208351879) (lf 11208351879)) (node (lf 6641602578041397330052) (lf 792718200235491354) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 141300197630113) (lf 8707745986390446866446) (lf 141300197630113) (lf 141300197630113)) (lf 9298240007368015970476)) (node (node (lf 792713258540826760) (lf 756691608480841758) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 15906218125) (lf 122057803939920) (lf 15906218125) (lf 15906218125)) (node (lf 184724396580936) (lf 7231916395095520575514) (lf 184724396580936) (lf 184724396580936)) (lf 16980549861)) (node (node (lf 10805780629) (lf 6641602572536254922782) (lf 10805780629) (lf 10805780629)) (node (lf 1482931) (lf 8707556831907562078216) (lf 1482931) (lf 1482931)) (node (lf 12765696389844703002650) (lf 11006509092) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 70927023841345)) (node (node (lf 122606352326799) (lf 98415418146824) (lf 122606352326799) (lf 122606352326799)) (node (lf 12953542829) (lf 6493974566855176880140) (lf 12953542829) (lf 12953542829)) (lf 7181492323) (lf 3326241)))) (node (node (node (node (lf 548883) (lf 3522869) (lf 548883) (lf 548883)) (node (lf 53328528777241) (lf 882782500765073420) (lf 53328528777241) (lf 53328528777241)) (node (lf 1135012671294636188) (lf 8781532961585907662860) (lf 1135012671294636188) (lf 1135012671294636188)) (lf 134705543946405)) (node (node (lf 7379454317793767399556) (lf 3309935) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 26940786663433) (lf 87966299349024) (lf 26940786663433) (lf 26940786663433)) (node (lf 1646665) (lf 7231844334202947633172) (lf 1646665) (lf 1646665)) (lf 8855513644349823500462)) (node (node (lf 29139004497941) (lf 1144013271063314484) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879702695) (lf 16577822828) (lf 11879702695) (lf 11879702695)) (node (lf 2007253) (lf 130852219371546) (lf 2007253) (lf 2007253)) (lf 8389615707)) (node (node (lf 837756402579759250) (lf 8412724198492798189612) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1515699) (lf 8191147077034557440008) (lf 1515699) (lf 1515699)) (node (lf 1135030266031145116) (lf 8707863098672456384560) (lf 1135030266031145116) (lf 1135030266031145116)) (lf 3195139))) (node (node (node (lf 2483134469) (lf 3195205) (lf 2483134469) (lf 2483134469)) (node (lf 8265006124671624773776) (lf 1112473779885522958) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 12819325103) (lf 81373390077966) (lf 12819325103) (lf 12819325103)) (lf 7449960547)) (node (node (lf 1171471) (lf 3416479) (lf 1171471) (lf 1171471)) (node (lf 828759099802173604) (lf 135800692539428) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1925325) (lf 882786896194338836) (lf 1925325) (lf 1925325)) (lf 1007715)) (node (node (lf 7822230220957683957892) (lf 1135043455203901560) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 26941189365801) (lf 76974940848136) (lf 26941189365801) (lf 26941189365801)) (node (lf 14967038103) (lf 8191237162221244547104) (lf 14967038103) (lf 14967038103)) (lf 17249050875)) (node (node (lf 10537361557) (lf 1080989267780206656) (lf 10537361557) (lf 10537361557)) (node (lf 4362543157) (lf 8781650052977196253192) (lf 4362543157) (lf 4362543157)) (node (lf 122610245099679) (lf 140750642741316) (lf 122610245099679) (lf 122610245099679)) (lf 3293453))) (node (node (node (lf 1105927) (lf 3244369) (lf 1105927) (lf 1105927)) (node (lf 55528357437477) (lf 806234503185203220) (lf 55528357437477) (lf 55528357437477)) (node (lf 17248559295) (lf 8191093037137563779086) (lf 17248559295) (lf 17248559295)) (lf 1639378441399517284)) (node (node (lf 927837191354310790) (lf 131956428505099) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 59926672416805) (lf 1062946276330856496) (lf 59926672416805) (lf 59926672416805)) (node (lf 6375989263) (lf 6051252716781923729434) (lf 6375989263) (lf 6375989263)) (lf 9224480056518695862450)) (node (node (lf 10330320810210796666888) (lf 1080956280014962716) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 132503030800529) (lf 6493920521460625080328) (lf 132503030800529) (lf 132503030800529)) (node (lf 15101141145) (lf 8191147092427720228900) (lf 15101141145) (lf 15101141145)) (lf 141304358887647)) (node (node (lf 52229017165851) (lf 806222407751811080) (lf 52229017165851) (lf 52229017165851)) (node (lf 1531963) (lf 6493920523659648335884) (lf 1531963) (lf 1531963)) (node (lf 17248821471) (lf 130857722298476) (lf 17248821471) (lf 17248821471)) (lf 3490073))) (node (node (node (lf 1122313) (lf 3375457) (lf 1122313) (lf 1122313)) (node (lf 8412526040113556504708) (lf 1112496870435356698) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 55531042054213) (lf 1062927584633421838) (lf 55531042054213) (lf 55531042054213)) (lf 69826438324271)) (node (node (lf 1204243) (lf 954849992085504030) (lf 1204243) (lf 1204243)) (node (lf 11879686285) (lf 1466448) (lf 11879686285) (lf 11879686285)) (node (lf 14430150867) (lf 8707655920994969059354) (lf 14430150867) (lf 14430150867)) (lf 16443547829)) (node (node (lf 101715631349897) (lf 1080987066475216926) (lf 101715631349897) (lf 101715631349897)) (node (lf 1482805) (lf 6493974564656153624584) (lf 1482805) (lf 1482805)) (node (lf 1794203) (lf 122056797306916) (lf 1794203) (lf 1794203)) (lf 70926889590881)) (node (node (lf 122606218076303) (lf 999897532694511624) (lf 122606218076303) (lf 122606218076303)) (node (lf 16980074677) (lf 87970325725196) (lf 16980074677) (lf 16980074677)) (lf 15504007331) (lf 3309861)))) (node (node (node (node (lf 1204357) (lf 3522871) (lf 1204357) (lf 1204357)) (node (lf 10625756950164884652056) (lf 999897532962947084) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 4362592287) (lf 1071933684510752780) (lf 4362592287) (lf 4362592287)) (lf 1099004218327990436)) (node (node (lf 1155085) (lf 3391859) (lf 1155085) (lf 1155085)) (node (lf 31339370061833) (lf 999897534305124384) (lf 31339370061833) (lf 31339370061833)) (node (lf 13490495625) (lf 6493992585651732906004) (lf 13490495625) (lf 13490495625)) (lf 132507192107185)) (node (node (lf 83417800140907063963435012) (lf 1135012668878323776) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 97318524477583) (lf 16577839214) (lf 97318524477583) (lf 97318524477583)) (node (lf 16443416725) (lf 6493992592248802672672) (lf 16443416725) (lf 16443416725)) (lf 8523833403)) (node (node (lf 981886983952621714) (lf 1135039059036438572) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 2023609) (lf 8191237149027105013768) (lf 2023609) (lf 2023609)) (node (lf 1826911) (lf 140749300564016) (lf 1826911) (lf 1826911)) (lf 3514795))) (node (node (node (lf 4630814725) (lf 3342661) (lf 4630814725) (lf 4630814725)) (node (lf 10699552943005363372067) (lf 882803942785318926) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 17114325167) (lf 6493947546356924235790) (lf 17114325167) (lf 17114325167)) (lf 16846266603)) (node (node (lf 9961593105863866925062) (lf 3408255) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 828759099802157192) (lf 12013830180) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 128657491869900) (lf 9445615752638705991700) (lf 128657491869900) (lf 128657491869900)) (lf 2023669)) (node (node (lf 10268893331) (lf 1080950782188306456) (lf 10268893331) (lf 10268893331)) (node (lf 1369129474381430824) (lf 5460875831733246869512) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 14430150809) (lf 999887084515360800) (lf 14430150809) (lf 14430150809)) (lf 17249050869)) (node (node (lf 1286299) (lf 1135039062526099552) (lf 1286299) (lf 1286299)) (node (lf 4362543129) (lf 140746616209416) (lf 4362543129) (lf 4362543129)) (node (lf 9371954918371161194654) (lf 1071978764487606352) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3244303))) (node (node (node (lf 1543626759) (lf 3375445) (lf 1543626759) (lf 1543626759)) (node (lf 88255274414891845003001860) (lf 81371847065620) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12953526433) (lf 7231916388498450808846) (lf 12953526433) (lf 12953526433)) (lf 132507057873125)) (node (node (lf 88520417992841) (lf 783709907710230552) (lf 88520417992841) (lf 88520417992841)) (node (lf 1450157) (lf 999906881429028932) (lf 1450157) (lf 1450157)) (node (lf 1695887) (lf 6493992588950267789338) (lf 1695887) (lf 1695887)) (lf 8389566565)) (node (node (lf 88520954929301) (lf 1080987066340999196) (lf 88520954929301) (lf 88520954929301)) (node (lf 8855234388183685070992) (lf 81372987424776) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1117015867253129368) (lf 9445525689442251440164) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 9445881521099734106334)) (node (node (lf 52228882915343) (lf 806229004821676040) (lf 52228882915343) (lf 52228882915343)) (node (lf 12819325083) (lf 81373255860236) (lf 12819325083) (lf 12819325083)) (lf 2105569) (lf 3277083))) (node (node (node (lf 9740205152082650513412) (lf 3457381) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 6912548903) (lf 1112511164086730778) (lf 6912548903) (lf 6912548903)) (node (lf 125908377215173) (lf 129751902421006) (lf 125908377215173) (lf 125908377215173)) (lf 13503584176538449985582)) (node (node (lf 10134659219) (lf 774711504548495400) (lf 10134659219) (lf 10134659219)) (node (lf 15906218149) (lf 135805524607056) (lf 15906218149) (lf 15906218149)) (node (lf 981902380739747986) (lf 8707745992987516633114) (lf 981902380739747986) (lf 981902380739747986)) (lf 974951)) (node (node (lf 6789122479188201341064) (lf 1080958479843557416) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12416622757) (lf 8707583853505326350344) (lf 12416622757) (lf 12416622757)) (node (lf 14698569883) (lf 130852890460196) (lf 14698569883) (lf 14698569883)) (lf 141304359002361)) (node (node (lf 8191075032088930599054) (lf 16577003528) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12953493677) (lf 90169349013516) (lf 12953493677) (lf 12953493677)) (lf 59930162520101) (lf 3457321))))) (node (node (node (node (node (lf 548869) (lf 3211569) (lf 548869) (lf 548869)) (node (lf 1318945) (lf 1112467182681440268) (lf 1318945) (lf 1318945)) (node (lf 16980025517) (lf 96766418878476) (lf 16980025517) (lf 16980025517)) (lf 13134604253569890156580)) (node (node (lf 110510650499205) (lf 3195245) (lf 110510650499205) (lf 110510650499205)) (node (lf 11745419427) (lf 1071955127940530202) (lf 11745419427) (lf 11745419427)) (node (lf 1026937276964839556) (lf 7231817312605183361044) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 132507192058031)) (node (node (lf 14161240211) (lf 1026915282704957484) (lf 14161240211) (lf 14161240211)) (node (lf 34637904994319) (lf 14899142750) (lf 34637904994319) (lf 34637904994319)) (node (lf 12544308434414017740820) (lf 1062934181703188506) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 2023639)) (node (node (lf 85232590957989897477251082) (lf 1080989266169593896) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 16443154581) (lf 738665111048454152) (lf 16443154581) (lf 16443154581)) (node (lf 16980386005) (lf 107763951239216) (lf 16980386005) (lf 16980386005)) (lf 9482770506747171700960))) (node (node (node (lf 89070240841860) (lf 3350935) (lf 89070240841860) (lf 89070240841860)) (node (lf 106113677910161) (lf 16577036300) (lf 106113677910161) (lf 106113677910161)) (node (lf 4228243487) (lf 129751768203276) (lf 4228243487) (lf 4228243487)) (lf 1612353544697692198)) (node (node (lf 95117487743109) (lf 3408249) (lf 95117487743109) (lf 95117487743109)) (node (lf 92919941079177) (lf 1062947929088426016) (lf 92919941079177) (lf 92919941079177)) (node (lf 647179) (lf 8707601874500905631764) (lf 647179) (lf 647179)) (lf 132507124990128)) (node (node (lf 86321931657349) (lf 131956428898400) (lf 86321931657349) (lf 86321931657349)) (node (lf 12819226767) (lf 5239505895649074839560) (lf 12819226767) (lf 12819226767)) (node (lf 1540295949585891350) (lf 8707601881097975398432) (lf 1540295949585891350) (lf 1540295949585891350)) (lf 17114816731)) (node (node (lf 18143888187405) (lf 1135039059573309492) (lf 18143888187405) (lf 18143888187405)) (node (lf 1564823) (lf 999873890375827464) (lf 1564823) (lf 1564823)) (node (lf 69825498701855) (lf 1153029265336959044) (lf 69825498701855) (lf 69825498701855)) (lf 3211529))) (node (node (node (lf 10000375941) (lf 3162443) (lf 10000375941) (lf 10000375941)) (node (lf 1859747) (lf 16577052686) (lf 1859747) (lf 1859747)) (node (lf 70922862583857) (lf 6051252710184853962766) (lf 70922862583857) (lf 70922862583857)) (lf 1925347)) (node (node (lf 113811198713999) (lf 98965710725172) (lf 113811198713999) (lf 113811198713999)) (node (lf 102266259734690) (lf 96762392371248) (lf 102266259734690) (lf 102266259734690)) (node (lf 1679501) (lf 1153002877057892372) (lf 1679501) (lf 1679501)) (lf 2023651)) (node (node (lf 14429708439) (lf 9371846792941266337816) (lf 14429708439) (lf 14429708439)) (node (lf 132503030849705) (lf 8190993954647226564616) (lf 132503030849705) (lf 132503030849705)) (node (lf 16711868569) (lf 122056528871456) (lf 16711868569) (lf 16711868569)) (lf 16980549869)) (node (node (lf 1319069) (lf 1117024664285020260) (lf 1319069) (lf 1319069)) (node (lf 12416622745) (lf 7231763265011608305676) (lf 12416622745) (lf 12416622745)) (node (lf 70925010329681) (lf 1071986461069115472) (lf 70925010329681) (lf 70925010329681)) (lf 3178773))) (node (node (node (lf 11208302727) (lf 3359067) (lf 11208302727) (lf 11208302727)) (node (lf 99517413531813) (lf 1112518860265586708) (lf 99517413531813) (lf 99517413531813)) (node (lf 106115288670369) (lf 882783597659455502) (lf 106115288670369) (lf 106115288670369)) (lf 9298240007368016167116)) (node (node (lf 97317584773261) (lf 783712106733486108) (lf 97317584773261) (lf 97317584773261)) (node (lf 15906218149) (lf 1153029268759904324) (lf 15906218149) (lf 15906218149)) (node (lf 1513262256791076936) (lf 8707601877799440515098) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 16980582645)) (node (node (lf 10268893321) (lf 6346436652957855711262) (lf 10268893321) (lf 10268893321)) (node (lf 483379) (lf 693629114774667272) (lf 483379) (lf 483379)) (node (lf 6376087579) (lf 8781532974780047196196) (lf 6376087579) (lf 6376087579)) (lf 2105473)) (node (node (lf 122606352326811) (lf 1112485874110955528) (lf 122606352326811) (lf 122606352326811)) (node (lf 12819325083) (lf 84671790792716) (lf 12819325083) (lf 12819325083)) (lf 6913040483) (lf 3178785)))) (node (node (node (node (lf 548871) (lf 3391797) (lf 548871) (lf 548871)) (node (lf 53328528793625) (lf 806234502648332300) (lf 53328528793625) (lf 53328528793625)) (node (lf 1135012671697354908) (lf 8191237151226128269324) (lf 1135012671697354908) (lf 1135012671697354908)) (lf 134706081079493)) (node (node (lf 7379454313395251101828) (lf 3162479) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1384489) (lf 882793492458659872) (lf 1384489) (lf 1384489)) (node (lf 126457663258758) (lf 8781343814799604269076) (lf 126457663258758) (lf 126457663258758)) (lf 131407411994799)) (node (node (lf 46730922074131) (lf 864790094165835828) (lf 46730922074131) (lf 46730922074131)) (node (lf 61027123585039) (lf 15838576691) (lf 61027123585039) (lf 61027123585039)) (node (lf 14295916741) (lf 8707863086577828479002) (lf 14295916741) (lf 14295916741)) (lf 17249018041)) (node (node (lf 120409073885339) (lf 1080969475228434476) (lf 120409073885339) (lf 120409073885339)) (node (lf 417831) (lf 9445471630853560107016) (lf 417831) (lf 417831)) (node (lf 16980222109) (lf 1062946276331094064) (lf 16980222109) (lf 16980222109)) (lf 9482770504547611443392))) (node (node (node (lf 2483101701) (lf 3506497) (lf 2483101701) (lf 2483101701)) (node (lf 7084274890716363292816) (lf 1153019920293822476) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 12953575599) (lf 6493920524759159963662) (lf 12953575599) (lf 12953575599)) (lf 1925227)) (node (node (lf 918828891648401540) (lf 3219847) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 101716168319113) (lf 90165322604580) (lf 101716168319113) (lf 101716168319113)) (node (lf 12175328519692063621130) (lf 96766955749396) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 958515)) (node (node (lf 7822122132367603810436) (lf 136355549151352) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 131404458745999) (lf 7231754255613330292744) (lf 131404458745999) (lf 131404458745999)) (node (lf 1761431) (lf 8707655924293503942688) (lf 1761431) (lf 1761431)) (lf 70926889607277)) (node (node (lf 88521223397517) (lf 9150593972437638709312) (lf 88521223397517) (lf 88521223397517)) (node (lf 2023575) (lf 1152996279988125704) (lf 2023575) (lf 2023575)) (node (lf 105785658228184424664121374) (lf 9445732872617296904260) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3195149))) (node (node (node (lf 13221666949) (lf 3342667) (lf 13221666949) (lf 13221666949)) (node (lf 55528088969251) (lf 1112473780288176148) (lf 55528088969251) (lf 55528088969251)) (node (lf 11806492703664705568800) (lf 87970459942926) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 59930565189677)) (node (node (lf 927828394321764486) (lf 131952938418187) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 128655344124066) (lf 11811577904) (lf 128655344124066) (lf 128655344124066)) (node (lf 7449747535) (lf 130851816718356) (lf 7449747535) (lf 7449747535)) (lf 2056371)) (node (node (lf 18143619751945) (lf 1144046256949018648) (lf 18143619751945) (lf 18143619751945)) (node (lf 97318390276241) (lf 9445372551661757775880) (lf 97318390276241) (lf 97318390276241)) (node (lf 14295834777) (lf 140748226822176) (lf 14295834777) (lf 14295834777)) (lf 70927023726687)) (node (node (lf 1286285) (lf 2023475) (lf 1286285) (lf 1286285)) (node (lf 16711688377) (lf 8781289767206029213708) (lf 16711688377) (lf 16711688377)) (node (lf 1585337444088922192) (lf 140752387571806) (lf 1585337444088922192) (lf 1585337444088922192)) (lf 3375385))) (node (node (node (lf 1171591) (lf 3277151) (lf 1171591) (lf 1171591)) (node (lf 8412526040113757855906) (lf 792718204798894106) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 9445602264933327044768) (lf 8781532962685419290638) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 9298226494919463764140)) (node (node (lf 792721505079378060) (lf 774706006990356510) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 11879686309) (lf 122053777408080) (lf 11879686309) (lf 11879686309)) (node (lf 5839167571) (lf 792718202181648410) (lf 5839167571) (lf 5839167571)) (lf 16980549845)) (node (node (lf 101715094446217) (lf 8412490003615593103390) (lf 101715094446217) (lf 101715094446217)) (node (lf 1532083) (lf 8781343808202534502408) (lf 1532083) (lf 1532083)) (node (lf 1827035) (lf 1062939679261327396) (lf 1827035) (lf 1827035)) (lf 70927023808609)) (node (node (lf 122608365609119) (lf 74774777298952) (lf 122608365609119) (lf 122608365609119)) (node (lf 12953542813) (lf 7231844329804901122060) (lf 12953542813) (lf 12953542813)) (lf 15504023779) (lf 3457315)))) (node (node (node (node (lf 548899) (lf 3359031) (lf 548899) (lf 548899)) (node (lf 53330676293661) (lf 1112496869495832588) (lf 53330676293661) (lf 53330676293661)) (node (lf 1564735) (lf 9445615748240659480588) (lf 1564735) (lf 1564735)) (lf 1099008066820260036)) (node (node (lf 106507) (lf 3342703) (lf 106507) (lf 106507)) (node (lf 31339370061861) (lf 98417028759584) (lf 31339370061861) (lf 31339370061861)) (node (lf 44535120437257) (lf 720657309608706068) (lf 44535120437257) (lf 44535120437257)) (lf 9372026984762365821102)) (node (node (lf 46731190542357) (lf 131953878761530) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819243183) (lf 15972810803) (lf 12819243183) (lf 12819243183)) (node (lf 1745045) (lf 140747824168986) (lf 1745045) (lf 1745045)) (lf 8389615675)) (node (node (lf 981871590655615122) (lf 1080987067414741036) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1564857) (lf 96766150443016) (lf 1564857) (lf 1564857)) (node (lf 1135030266031079580) (lf 8781650074967428808752) (lf 1135030266031079580) (lf 1135030266031079580)) (lf 3227907))) (node (node (node (lf 4630618117) (lf 3227973) (lf 4630618117) (lf 4630618117)) (node (lf 8265006124671624741008) (lf 806234502782550030) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 12819325087) (lf 8707529813608332689422) (lf 12819325087) (lf 12819325087)) (lf 8255299691)) (node (node (lf 25840603750407) (lf 3539325) (lf 25840603750407) (lf 25840603750407)) (node (lf 792726454291169416) (lf 999889283538378788) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1794255) (lf 8191237155624174780436) (lf 1794255) (lf 1794255)) (lf 1007667)) (node (node (lf 7822230220957885309060) (lf 1144050654458658936) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 35737416622121) (lf 8707493781512778776584) (lf 35737416622121) (lf 35737416622121)) (node (lf 15101255893) (lf 107762877497376) (lf 15101255893) (lf 15101255893)) (lf 16980599021)) (node (node (lf 10537361557) (lf 1144046260975550548) (lf 10537361557) (lf 10537361557)) (node (lf 3825639465) (lf 9445732839631948070920) (lf 3825639465) (lf 3825639465)) (node (lf 140202699579551) (lf 9445804930211334963268) (lf 140202699579551) (lf 140202699579551)) (lf 3326221))) (node (node (node (lf 1006706695) (lf 3260753) (lf 1006706695) (lf 1006706695)) (node (lf 55528894308389) (lf 882803943187972116) (lf 55528894308389) (lf 55528894308389)) (node (lf 141300197744817) (lf 90169483231246) (lf 141300197744817) (lf 141300197744817)) (lf 1639370194860933164)) (node (node (lf 79724190736521) (lf 131956428505155) (lf 79724190736521) (lf 79724190736521)) (node (lf 59926672416781) (lf 1062946277069520944) (lf 59926672416781) (lf 59926672416781)) (node (lf 7449731087) (lf 6493974574551758274586) (lf 7449731087) (lf 7449731087)) (lf 2007157)) (node (node (lf 10330428900450345598996) (lf 1080958479038251036) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 132504104607889) (lf 7231790284410349322248) (lf 132504104607889) (lf 132504104607889)) (node (lf 1117015867253227720) (lf 96768029491236) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 141304358887615)) (node (node (lf 18144022421519) (lf 1112467182413004808) (lf 18144022421519) (lf 18144022421519)) (node (lf 1414164371814629402) (lf 7231790286609372577804) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15101321377) (lf 140753327095916) (lf 15101321377) (lf 15101321377)) (lf 3162395))) (node (node (node (lf 40134926082057) (lf 3440993) (lf 40134926082057) (lf 40134926082057)) (node (lf 8412526040113757855876) (lf 84667764465690) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 11953868501719538221060) (lf 122055320911886) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 13503584176538450182222)) (node (node (lf 1812111379) (lf 1008893187614048286) (lf 1812111379) (lf 1812111379)) (node (lf 15906250925) (lf 974928) (lf 15906250925) (lf 15906250925)) (node (lf 14698586323) (lf 882790194729222170) (lf 14698586323) (lf 14698586323)) (lf 16443416757)) (node (node (lf 10805780617) (lf 1080989265498505246) (lf 10805780617) (lf 10805780617)) (node (lf 11363716797751741530148) (lf 7231844327605877866504) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 14967070931) (lf 8707863092075386617892) (lf 14967070931) (lf 14967070931)) (lf 70926889590849)) (node (node (lf 122606218043535) (lf 9127223304) (lf 122606218043535) (lf 122606218043535)) (node (lf 12550774941) (lf 9445453618654073847820) (lf 12550774941) (lf 12550774941)) (lf 1053968771944571042) (lf 3326245)))) (node (node (node (node (lf 1335429) (lf 3359035) (lf 1335429) (lf 1335429)) (node (lf 10625756967207516225564) (lf 1112511163147206668) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 8523358271) (lf 1152998479011381260) (lf 8523358271) (lf 8523358271)) (lf 9003074083391570215076)) (node (node (lf 1206980094170578948) (lf 3473779) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 10920724719606218145828) (lf 10737836064) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1646729) (lf 7231862348601457147924) (lf 1646729) (lf 1646729)) (lf 141303419363505)) (node (node (lf 83418980732527781374738436) (lf 1144019868133081152) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 105015240155279) (lf 17180917811) (lf 105015240155279) (lf 105015240155279)) (node (lf 16443416773) (lf 7231862355198526914592) (lf 16443416773) (lf 16443416773)) (lf 17114833147)) (node (node (lf 1286173) (lf 1144046258291195948) (lf 1286173) (lf 1286173)) (node (lf 1564851) (lf 107761266884616) (lf 1564851) (lf 1564851)) (node (lf 69825498701915) (lf 999906875724660804) (lf 69825498701915) (lf 69825498701915)) (lf 3547567))) (node (node (node (lf 9463472261) (lf 3375433) (lf 9463472261) (lf 9463472261)) (node (lf 11208532131) (lf 1112496869630050318) (lf 11208532131) (lf 11208532131)) (node (lf 17114325151) (lf 7231817309306648477710) (lf 17114325151) (lf 17114325151)) (lf 1941739)) (node (node (lf 9961593105864873598986) (lf 3441023) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 11745468579) (lf 11006828580) (lf 11745468579) (lf 11745468579)) (node (lf 1679557) (lf 999880487445594132) (lf 1679557) (lf 1679557)) (lf 2056437)) (node (node (lf 10671562903) (lf 6346436649659320827928) (lf 10671562903) (lf 10671562903)) (node (lf 1369129474381414440) (lf 5682236760618164142088) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 15101255881) (lf 10738073632) (lf 15101255881) (lf 15101255881)) (lf 17249050861)) (node (node (lf 10805813397) (lf 1144046261780856928) (lf 10805813397) (lf 10805813397)) (node (lf 8120705081) (lf 8781713103371979554824) (lf 8120705081) (lf 8120705081)) (node (lf 9371954918371161129118) (lf 1153043558988234832) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3260687))) (node (node (node (lf 2617368583) (lf 3391829) (lf 2617368583) (lf 2617368583)) (node (lf 88255274414894044026257412) (lf 135799618797588) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 17248559289) (lf 8191147080333092323342) (lf 17248559289) (lf 17248559289)) (lf 139104396091627)) (node (node (lf 97316511015049) (lf 810731505474502680) (lf 97316511015049) (lf 97316511015049)) (node (lf 11879686285) (lf 13154803780) (lf 11879686285) (lf 11879686285)) (node (lf 16040845519) (lf 7231862351899992031258) (lf 16040845519) (lf 16040845519)) (lf 8389566549)) (node (node (lf 84122774184073) (lf 1080989265364287516) (lf 84122774184073) (lf 84122774184073)) (node (lf 8855301943827497320592) (lf 8707529810309797806088) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1117015867118911640) (lf 882795692287361060) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 9445881521099734106302)) (node (node (lf 52228882882575) (lf 720650710592782344) (lf 52228882882575) (lf 52228882882575)) (node (lf 16845889723) (lf 9445399575458545303564) (lf 16845889723) (lf 16845889723)) (lf 1843361) (lf 3326235))) (node (node (node (lf 9740205152083657170950) (lf 3359079) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 11342766243) (lf 10335182874) (lf 11342766243) (lf 11342766243)) (node (lf 1026937276964864197) (lf 130851414065166) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 13503584176538181550126)) (node (node (lf 10403094675) (lf 900812294115098664) (lf 10403094675) (lf 10403094675)) (node (lf 130303739076749) (lf 130853897093200) (lf 130303739076749) (lf 130303739076749)) (node (lf 1744981) (lf 8781532969282489057306) (lf 1744981) (lf 1744981)) (lf 974935)) (node (node (lf 1269787) (lf 1080969474959999016) (lf 1269787) (lf 1269787)) (node (lf 12416622741) (lf 8781370829800298774536) (lf 12416622741) (lf 12416622741)) (node (lf 16846119067) (lf 140748495257636) (lf 16846119067) (lf 16846119067)) (lf 141304358904033)) (node (node (lf 8191210140627843104918) (lf 1062947927477813256) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 16980123829) (lf 8781388846397831544844) (lf 16980123829) (lf 16980123829)) (lf 64328745918533) (lf 3359023))))) (node (node (node (node (node (lf 90119) (lf 3309873) (lf 90119) (lf 90119)) (node (lf 18144022470681) (lf 806229005090111500) (lf 18144022470681) (lf 18144022470681)) (node (lf 16979959965) (lf 8707655913298387664908) (lf 16979959965) (lf 16979959965)) (lf 130307497681093)) (node (node (lf 92919001391241) (lf 3244397) (lf 92919001391241) (lf 92919001391241)) (node (lf 15503515811) (lf 738678303241830432) (lf 15503515811) (lf 15503515811)) (node (lf 15503909065) (lf 693635711844433940) (lf 15503909065) (lf 15503909065)) (lf 140203907735727)) (node (node (lf 7748434236364146507923) (lf 131952939237420) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 61027123601455) (lf 16577708126) (lf 61027123601455) (lf 61027123601455)) (node (lf 1745107) (lf 1071941381092147226) (lf 1745107) (lf 1745107)) (lf 13872528070710259515448)) (node (node (lf 85232590957988797898440714) (lf 1117024660258488360) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 9002839869819446395028) (lf 8191093033839028895752) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15101173917) (lf 8707746005082144538672) (lf 15101173917) (lf 15101173917)) (lf 9482770506747171700928))) (node (node (node (lf 1089541) (lf 3375425) (lf 1089541) (lf 1089541)) (node (lf 123705863954577) (lf 1062947927746248716) (lf 123705863954577) (lf 123705863954577)) (node (lf 8523341871) (lf 130851279847436) (lf 8523341871) (lf 8523341871)) (lf 16040911075)) (node (node (lf 95118293082253) (lf 3424633) (lf 95118293082253) (lf 95118293082253)) (node (lf 97318121824393) (lf 1071955128343183392) (lf 97318121824393) (lf 97318121824393)) (node (lf 745539) (lf 8781388850795878055956) (lf 745539) (lf 745539)) (lf 1153054011731837104)) (node (node (lf 117110136316053) (lf 131956697333860) (lf 117110136316053) (lf 117110136316053)) (node (lf 16040583343) (lf 5460866824533992112136) (lf 16040583343) (lf 16040583343)) (node (lf 14967038163) (lf 792721500716531744) (lf 14967038163) (lf 14967038163)) (lf 17114816699)) (node (node (lf 1279039888305635348) (lf 1144046258828066868) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 2023615) (lf 9127460872) (lf 2023615) (lf 2023615)) (node (lf 69825364451359) (lf 122058944790596) (lf 69825364451359) (lf 69825364451359)) (lf 3227913))) (node (node (node (lf 11074117765) (lf 3195211) (lf 11074117765) (lf 11074117765)) (node (lf 1351717) (lf 1062927584633184270) (lf 1351717) (lf 1351717)) (node (lf 35737953509409) (lf 6493974567954688507918) (lf 35737953509409) (lf 35737953509409)) (lf 2056427)) (node (node (lf 96217938911367) (lf 16107307019) (lf 96217938911367) (lf 96217938911367)) (node (lf 128654538801314) (lf 98418102501424) (lf 128654538801314) (lf 128654538801314)) (node (lf 15906480269) (lf 122055723565076) (lf 15906480269) (lf 15906480269)) (lf 2023603)) (node (node (lf 1253401) (lf 1080987066072563736) (lf 1253401) (lf 1253401)) (node (lf 106114751783057) (lf 78074452492296) (lf 106114751783057) (lf 106114751783057)) (node (lf 15101239497) (lf 8781650066171335786528) (lf 15101239497) (lf 15101239497)) (lf 2072821)) (node (node (lf 10537312397) (lf 1135039062794535012) (lf 10537312397) (lf 10537312397)) (node (lf 16711622837) (lf 639588118269378572) (lf 16711622837) (lf 16711622837)) (node (lf 53332689952801) (lf 1153051255569743952) (lf 53332689952801) (lf 53332689952801)) (lf 3195157))) (node (node (node (lf 1122439) (lf 3490139) (lf 1122439) (lf 1122439)) (node (lf 95119098552453) (lf 1112477079225761818) (lf 95119098552453) (lf 95119098552453)) (node (lf 141300197695665) (lf 8191237152325639897102) (lf 141300197695665) (lf 141300197695665)) (lf 9298240007368016167084)) (node (node (lf 97317584773257) (lf 810733704497758236) (lf 97317584773257) (lf 97317584773257)) (node (lf 1417357) (lf 1153057307447263300) (lf 1417357) (lf 1417357)) (node (lf 184723389923400) (lf 8781388854094412939290) (lf 184723389923400) (lf 184723389923400)) (lf 16712114405)) (node (node (lf 88520954912905) (lf 8412471989217083588638) (lf 88520954912905) (lf 88520954912905)) (node (lf 417827) (lf 8191047997842755108872) (lf 417827) (lf 417827)) (node (lf 6107586587) (lf 9445615761434799013924) (lf 6107586587) (lf 6107586587)) (lf 70927023841401)) (node (node (lf 88521357582479) (lf 882803942382665736) (lf 88521357582479) (lf 88521357582479)) (node (lf 16845889723) (lf 8781343810401557757964) (lf 16845889723) (lf 16845889723)) (lf 7181475939) (lf 3211553)))) (node (node (node (node (lf 286731) (lf 3473717) (lf 286731) (lf 286731)) (node (lf 53330676293663) (lf 882782497342382092) (lf 53330676293663) (lf 53330676293663)) (node (lf 1135012671697289372) (lf 107761535320076) (lf 1135012671697289372) (lf 1135012671697289372)) (lf 134706081079461)) (node (node (lf 7379454317793297612932) (lf 3211631) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 26940786663461) (lf 882803943993278496) (lf 26940786663461) (lf 26940786663461)) (node (lf 126458200129670) (lf 9445426601454356086804) (lf 126458200129670) (lf 126458200129670)) (lf 140203773452463)) (node (node (lf 46731190509587) (lf 131953476108340) (lf 46731190509587) (lf 46731190509587)) (node (lf 11142112670088899641358) (lf 15839158380) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 14295916693) (lf 8781650062872800903194) (lf 14295916693) (lf 14295916693)) (lf 1153058410315284664)) (node (node (lf 102815008776339) (lf 1080980470344876076) (lf 102815008776339) (lf 102815008776339)) (node (lf 417815) (lf 7231916385199915925512) (lf 417815) (lf 417815)) (node (lf 1135030266031145164) (lf 1071953475720052784) (lf 1135030266031145164) (lf 1135030266031145164)) (lf 9482761497348356702400))) (node (node (node (lf 4630585349) (lf 3547567) (lf 4630585349) (lf 4630585349)) (node (lf 8264866511433774596240) (lf 1153057303689166860) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 12953575583) (lf 7231790287708884205582) (lf 12953575583) (lf 12953575583)) (lf 7449976939)) (node (node (lf 918828892453732493) (lf 3375485) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 101716705222793) (lf 98417297195044) (lf 101716705222793) (lf 101716705222793)) (node (lf 1695949) (lf 8707655917696434176020) (lf 1695949) (lf 1695949)) (lf 1007735)) (node (node (lf 7822230220957885309074) (lf 138554572406908) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 8781505959783715618958) (lf 630578719991365640) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14967038163) (lf 8781442900588476366880) (lf 14967038163) (lf 14967038163)) (lf 1711438235534573684)) (node (node (lf 10805813403) (lf 9298167925027583557696) (lf 10805813403) (lf 10805813403)) (node (lf 9076653869361316282518) (lf 122054918258696) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 105785658228184424395685918) (lf 129755526299716) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3244301))) (node (node (node (lf 13221798021) (lf 3178833) (lf 13221798021) (lf 13221798021)) (node (lf 55528357404707) (lf 1112477078823108628) (lf 55528357404707) (lf 55528357404707)) (node (lf 96718788228421268019740704) (lf 6493992582353198022670) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 68726792478765)) (node (node (lf 927837190414786694) (lf 131952938606636) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 1417261) (lf 12013928496) (lf 1417261) (lf 1417261)) (node (lf 5436465167) (lf 140747421515796) (lf 5436465167) (lf 5436465167)) (lf 1859795)) (node (node (lf 31338296188949) (lf 1080950782456741916) (lf 31338296188949) (lf 31338296188949)) (node (lf 132503030833321) (lf 5903624711100845686792) (lf 132503030833321) (lf 132503030833321)) (node (lf 16711852185) (lf 8781713116566119088160) (lf 16711852185) (lf 16711852185)) (lf 115457138711704186634747966)) (node (node (lf 1302559) (lf 806221308240166920) (lf 1302559) (lf 1302559)) (node (lf 12416524441) (lf 9445372553860781031436) (lf 12416524441) (lf 12416524441)) (node (lf 1585337444088922144) (lf 8781713150650979549278) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 3408153))) (node (node (node (lf 1237127) (lf 3318163) (lf 1237127) (lf 1237127)) (node (lf 8412490009117514285188) (lf 1112485875318915098) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 565315) (lf 9445615749340171108366) (lf 565315) (lf 565315)) (lf 9298240007367613317292)) (node (node (lf 792721505079378056) (lf 810734804009386014) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 97318390243469) (lf 135804584968272) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107603027) (lf 8191147086930162090010) (lf 6107603027) (lf 6107603027)) (lf 16980549813)) (node (node (lf 10268876937) (lf 1080958479172468766) (lf 10268876937) (lf 10268876937)) (node (lf 1466531) (lf 9445426594857286320136) (lf 1466531) (lf 1466531)) (node (lf 1794259) (lf 1071946878650286116) (lf 1794259) (lf 1794259)) (lf 70927023808577)) (node (node (lf 87421577519247) (lf 135798813491208) (lf 87421577519247) (lf 87421577519247)) (node (lf 16980123835) (lf 720652911562194956) (lf 16980123835) (lf 16980123835)) (lf 15772459235) (lf 3195173)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424567) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 53330676293657) (lf 98415686582284) (lf 53330676293657) (lf 53330676293657)) (node (lf 4362592315) (lf 999876089399083020) (lf 4362592315) (lf 4362592315)) (lf 1099008066820260004)) (node (node (lf 122891) (lf 3482023) (lf 122891) (lf 122891)) (node (lf 26940786647049) (lf 87968916832288) (lf 26940786647049) (lf 26940786647049)) (node (lf 180325276262408) (lf 87970862596116) (lf 180325276262408) (lf 180325276262408)) (lf 9372022478413690945710)) (node (node (lf 46732801155093) (lf 131954281414720) (lf 46732801155093) (lf 46732801155093)) (node (lf 11879702671) (lf 15973376110) (lf 11879702671) (lf 11879702671)) (node (lf 16443416773) (lf 8781713113267584204826) (lf 16443416773) (lf 16443416773)) (lf 8523833451)) (node (node (lf 981886983952629915) (lf 9371954890327439704108) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1515687) (lf 8781442887394336833544) (lf 1515687) (lf 1515687)) (node (lf 1135026967093543068) (lf 129754184122416) (lf 1135026967093543068) (lf 1135026967093543068)) (lf 3252619))) (node (node (node (lf 2483200005) (lf 3260741) (lf 2483200005) (lf 2483200005)) (node (lf 8265006124671490523280) (lf 1112479277443743758) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 17114325179) (lf 8781316789903305113614) (lf 17114325179) (lf 17114325179)) (lf 16040960235)) (node (node (lf 9961448981879698046982) (lf 3359103) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 828755251310133384) (lf 999897534573559844) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1925327) (lf 107762072190996) (lf 1925327) (lf 1925327)) (lf 679987)) (node (node (lf 2080579607) (lf 1144052853481914492) (lf 2080579607) (lf 2080579607)) (node (lf 1369121227842879528) (lf 8781280757807751200776) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 14430150857) (lf 8781532972581023940640) (lf 14430150857) (lf 14430150857)) (lf 2072827)) (node (node (lf 10537361549) (lf 1080989269256601686) (lf 10537361549) (lf 10537361549)) (node (lf 3825639449) (lf 129751499767816) (lf 3825639449) (lf 3825639449)) (node (lf 9371954918371161194702) (lf 14898937936) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3162383))) (node (node (node (lf 1543577607) (lf 3293521) (lf 1543577607) (lf 1543577607)) (node (lf 88253503491431971867082756) (lf 81369229582356) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 141300197744801) (lf 8707601871202370748430) (lf 141300197744801) (lf 141300197744801)) (lf 1639378441399517228)) (node (node (lf 88520417992845) (lf 702645114417414168) (lf 88520417992845) (lf 88520417992845)) (node (lf 59926403915789) (lf 107764152664132) (lf 59926403915789) (lf 59926403915789)) (node (lf 1827023) (lf 7231844337501482516506) (lf 1827023) (lf 1827023)) (lf 8121131093)) (node (node (lf 10330428900450345598984) (lf 1080966175619760156) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 7084346957107568115856) (lf 666607517010395144) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 1008923978503880856) (lf 8707655926492527198244) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 140204578824415)) (node (node (lf 34636831121423) (lf 806225706286743560) (lf 34636831121423) (lf 34636831121423)) (node (lf 1414197357364863026) (lf 666609716033650700) (lf 1414197357364863026) (lf 1414197357364863026)) (node (lf 17248821471) (lf 140753461313646) (lf 17248821471) (lf 17248821471)) (lf 3195163))) (node (node (node (lf 9740061028098481635332) (lf 3514795) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 2751782947) (lf 98416626106394) (lf 2751782947) (lf 2751782947)) (node (lf 11953940559313576148996) (lf 8707863079980758712334) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 13503584176538450182190)) (node (node (lf 5570207763) (lf 1026907586123563038) (lf 5570207763) (lf 5570207763)) (node (lf 130304007577741) (lf 2023504) (lf 130304007577741) (lf 130304007577741)) (node (lf 14295916691) (lf 8191237158922709663770) (lf 14295916691) (lf 14295916691)) (lf 991351)) (node (node (lf 12416458905) (lf 1144046257351671838) (lf 12416458905) (lf 12416458905)) (node (lf 11363716797751741530132) (lf 720650712538939400) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 16846151899) (lf 8781650068370359042084) (lf 16846151899) (lf 16846151899)) (lf 70926889394241)) (node (node (lf 122608365592719) (lf 12013600776) (lf 122608365592719) (lf 122608365592719)) (node (lf 16980074669) (lf 7231862344203410636812) (lf 16980074669) (lf 16980074669)) (lf 1876069) (lf 3375401)))) (node (node (node (node (lf 1204359) (lf 3391803) (lf 1204359) (lf 1204359)) (node (lf 10625756967207516225560) (lf 9395658764) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 4228341807) (lf 122055186694156) (lf 4228341807) (lf 4228341807)) (lf 1099008066820014244)) (node (node (lf 1206988890263601156) (lf 3506547) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 10920724715757726105608) (lf 12013797408) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 13490495625) (lf 738671708118220820) (lf 13490495625) (lf 13490495625)) (lf 141303419347121)) (node (node (lf 83418980840616371454885892) (lf 131954818285640) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 131403519221903) (lf 17181335680) (lf 131403519221903) (lf 131403519221903)) (node (lf 14295802005) (lf 738678305187987488) (lf 14295802005) (lf 14295802005)) (lf 16980599019)) (node (node (lf 18143888236565) (lf 1080987067548958766) (lf 18143888236565) (lf 18143888236565)) (node (lf 1466535) (lf 8707745983091911983112) (lf 1466535) (lf 1466535)) (node (lf 53332690034719) (lf 13153992772) (lf 53332690034719) (lf 53332690034719)) (lf 3358983))) (node (node (node (lf 10000343173) (lf 3408201) (lf 10000343173) (lf 10000343173)) (node (lf 1351843) (lf 98415820800014) (lf 1351843) (lf 1351843)) (node (lf 9371810785588751483038) (lf 693632413309550606) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 16040943843)) (node (node (lf 87420906365063) (lf 3539327) (lf 87420906365063) (lf 87420906365063)) (node (lf 12550791341) (lf 16577232932) (lf 12550791341) (lf 12550791341)) (node (lf 15906480325) (lf 9932767252) (lf 15906480325) (lf 15906480325)) (lf 2007267)) (node (node (lf 10671546515) (lf 1080956279746527256) (lf 10671546515) (lf 10671546515)) (node (lf 97318524526737) (lf 5903597689503081414664) (lf 97318524526737) (lf 97318524526737)) (node (lf 15101255833) (lf 1062937480238071840) (lf 15101255833) (lf 15101255833)) (lf 17249050861)) (node (node (lf 10805813397) (lf 9298276029010826690656) (lf 10805813397) (lf 10805813397)) (node (lf 3825541145) (lf 9445804897225986129928) (lf 3825541145) (lf 3825541145)) (node (lf 9371954918370892693662) (lf 15838576720) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3293455))) (node (node (node (lf 9666265043505212620807) (lf 3490133) (lf 9666265043505212620807) (lf 9666265043505212620807)) (node (lf 88255274414894044227608580) (lf 999897533499818004) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 12953460897) (lf 96766553096206) (lf 12953460897) (lf 12953460897)) (lf 139104396091621)) (node (node (lf 97317584773263) (lf 131951597060120) (lf 97317584773263) (lf 97317584773263)) (node (lf 15906250925) (lf 16577495108) (lf 15906250925) (lf 15906250925)) (node (lf 14966972559) (lf 738675006653104154) (lf 14966972559) (lf 14966972559)) (lf 8389566517)) (node (node (lf 10268893333) (lf 1117024659453181980) (lf 10268893333) (lf 10268893333)) (node (lf 8855301943827363070096) (lf 8781316786604770230280) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 1794139) (lf 8191237164420267802660) (lf 1794139) (lf 1794139)) (lf 9445881521099733975230)) (node (node (lf 88521357615255) (lf 806232303356608520) (lf 88521357615255) (lf 88521357615255)) (node (lf 1532059) (lf 6493947545257412608012) (lf 1532059) (lf 1532059)) (lf 17248821409) (lf 3375389))) (node (node (node (lf 9740205152083657170948) (lf 3408231) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 11745435815) (lf 12013748250) (lf 11745435815) (lf 11745435815)) (node (lf 954875284611965060) (lf 140747018862606) (lf 954875284611965060) (lf 954875284611965060)) (lf 110621361574202983892762670)) (node (node (lf 14161191059) (lf 1026913083681701928) (lf 14161191059) (lf 14161191059)) (node (lf 15906218125) (lf 135805658841168) (lf 15906218125) (lf 15906218125)) (node (lf 46734814781461) (lf 9445615755937240875034) (lf 46734814781461) (lf 46734814781461)) (lf 2040055)) (node (node (lf 17044376608787) (lf 1080980470076440616) (lf 17044376608787) (lf 17044376608787)) (node (lf 101716973625493) (lf 9445453616455050592264) (lf 101716973625493) (lf 101716973625493)) (node (lf 15101288605) (lf 8781713118765142343716) (lf 15101288605) (lf 15101288605)) (lf 141304224751809)) (node (node (lf 8191210140627843104910) (lf 1071955126732570632) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12953428125) (lf 9445471633052583362572) (lf 12953428125) (lf 12953428125)) (lf 64328745918501) (lf 3408175))))) (node (node (node (node (node (lf 155655) (lf 3326257) (lf 155655) (lf 155655)) (node (lf 35736342749213) (lf 1112473779751305228) (lf 35736342749213) (lf 35736342749213)) (node (lf 864793395117523100) (lf 8781442889593360089100) (lf 864793395117523100) (lf 864793395117523100)) (lf 130307497681061)) (node (node (lf 6198790635083801870468) (lf 3309933) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 15503581351) (lf 792721498770374688) (lf 15503581351) (lf 15503581351)) (node (lf 126458200178888) (lf 84672327663636) (lf 126458200178888) (lf 126458200178888)) (lf 132507191861423)) (node (node (lf 1220629) (lf 1026916382216585262) (lf 1220629) (lf 1220629)) (node (lf 61026184060943) (lf 1062971569863491678) (lf 61026184060943) (lf 61026184060943)) (node (lf 14295916741) (lf 1153006175592775706) (lf 14295916741) (lf 14295916741)) (lf 17249018101)) (node (node (lf 85232590957989897410068490) (lf 1144046258022760488) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 466995) (lf 90169080578056) (lf 466995) (lf 466995)) (node (lf 16980385949) (lf 999895880608383024) (lf 16980385949) (lf 16980385949)) (lf 9482770506747171569856))) (node (node (node (lf 872488965) (lf 3408193) (lf 872488965) (lf 872488965)) (node (lf 123708011454623) (lf 1071955127001006092) (lf 123708011454623) (lf 123708011454623)) (node (lf 8523341855) (lf 140746884644876) (lf 8523341855) (lf 8523341855)) (lf 16040911015)) (node (node (lf 774704907479523460) (lf 3449251) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 101716705222821) (lf 882803944261713956) (lf 101716705222821) (lf 101716705222821)) (node (lf 876611) (lf 7231916391796985692180) (lf 876611) (lf 876611)) (lf 140753663541424)) (node (node (lf 117110136283269) (lf 1144039659342381156) (lf 117110136283269) (lf 117110136283269)) (node (lf 16040452239) (lf 5682227753418909384712) (lf 16040452239) (lf 16040452239)) (node (lf 1761491) (lf 8191147090228696973344) (lf 1761491) (lf 1761491)) (lf 9372081034554964132026)) (node (node (lf 1279039888305635340) (lf 1080989267377553466) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1368215) (lf 1062924286098538504) (lf 1368215) (lf 1368215)) (node (lf 105785658228184424664186958) (lf 8707863109667572662340) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 3326217))) (node (node (node (lf 13221601413) (lf 3260747) (lf 13221601413) (lf 13221601413)) (node (lf 24741763391523) (lf 1062927585371848718) (lf 24741763391523) (lf 24741763391523)) (node (lf 70922862469153) (lf 7231844330904412749838) (lf 70922862469153) (lf 70922862469153)) (lf 1941613)) (node (node (lf 113811198828687) (lf 16107307075) (lf 113811198828687) (lf 113811198828687)) (node (lf 128655344124076) (lf 135801497845808) (lf 128655344124076) (lf 128655344124076)) (node (lf 1695823) (lf 8707863083279293595668) (lf 1695823) (lf 1695823)) (lf 2056419)) (node (node (lf 18143619768341) (lf 1080989265095852056) (lf 18143619768341) (lf 18143619768341)) (node (lf 132504104607919) (lf 8707502788712033533960) (lf 132504104607919) (lf 132504104607919)) (node (lf 16711950549) (lf 129753110380576) (lf 16711950549) (lf 16711950549)) (lf 2072813)) (node (node (lf 10537312397) (lf 1144046262049292388) (lf 10537312397) (lf 10537312397)) (node (lf 12953526441) (lf 8190993956846249820172) (lf 12953526441) (lf 12953526441)) (node (lf 70925010329633) (lf 129757271130206) (lf 70925010329633) (lf 70925010329633)) (lf 3227925))) (node (node (node (lf 10134610055) (lf 3162463) (lf 10134610055) (lf 10134610055)) (node (lf 125906229469349) (lf 738675004706947098) (lf 125906229469349) (lf 125906229469349)) (node (lf 141300197695649) (lf 107761669537806) (lf 141300197695649) (lf 141300197695649)) (lf 8855504637150434525356)) (node (node (lf 720655664502898824) (lf 131951865495580) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1941677) (lf 122052099571763) (lf 1941677) (lf 1941677)) (node (lf 184724396580942) (lf 9445471640749164757018) (lf 184724396580942) (lf 184724396580942)) (lf 16712114357)) (node (node (lf 101715631349909) (lf 1080956280149180446) (lf 101715631349909) (lf 101715631349909)) (node (lf 417811) (lf 84671522357256) (lf 417811) (lf 417811)) (node (lf 8255135771) (lf 999889283538616356) (lf 8255135771) (lf 8255135771)) (lf 70927023841377)) (node (node (lf 105014166282383) (lf 74772159815688) (lf 105014166282383) (lf 105014166282383)) (node (lf 16845856923) (lf 9445426597056309575692) (lf 16845856923) (lf 16845856923)) (lf 6778806307) (lf 3277089)))) (node (node (node (node (lf 286739) (lf 3506485) (lf 286739) (lf 286739)) (node (lf 35736342732825) (lf 882803942651101196) (lf 35736342732825) (lf 35736342732825)) (node (lf 1135009372759752860) (lf 8707745985290935238668) (lf 1135009372759752860) (lf 1135009372759752860)) (lf 130307497435301)) (node (node (lf 7379454317793767399558) (lf 3285391) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 22542605918217) (lf 1112496870838009888) (lf 22542605918217) (lf 22542605918217)) (node (lf 126458200178822) (lf 6051252713483388846100) (lf 126458200178822) (lf 126458200178822)) (lf 9372026984762366017742)) (node (node (lf 46732801122323) (lf 1116991673299042356) (lf 46732801122323) (lf 46732801122323)) (node (lf 11142328850567662002214) (lf 15838666860) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 1745093) (lf 129752707727386) (lf 1745093) (lf 1745093)) (lf 8523849851)) (node (node (lf 120409073901723) (lf 1080981569856520236) (lf 120409073901723) (lf 120409073901723)) (node (lf 93696104730989123072213014) (lf 792708306576998408) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1008926177527169180) (lf 122057602613296) (lf 1008926177527169180) (lf 1008926177527169180)) (lf 3162371))) (node (node (node (lf 1409392645) (lf 3178821) (lf 1409392645) (lf 1409392645)) (node (lf 8265006124671624773784) (lf 806225706689396750) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 17114341567) (lf 666610815545278478) (lf 17114341567) (lf 17114341567)) (lf 8255283307)) (node (node (lf 918828892453707908) (lf 3391869) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 6789194545579406164104) (lf 90167940087844) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1794253) (lf 8781442893991406600212) (lf 1794253) (lf 1794253)) (lf 974931)) (node (node (lf 7822230218758660702340) (lf 139654084034686) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1450033) (lf 8190984947447971807240) (lf 1450033) (lf 1450033)) (node (lf 122609976631447) (lf 882793493264105504) (lf 122609976631447) (lf 122609976631447)) (lf 17249050875)) (node (node (lf 10805813403) (lf 9371954901322555981888) (lf 10805813403) (lf 10805813403)) (node (lf 1515577) (lf 8707863076682223829000) (lf 1515577) (lf 1515577)) (node (lf 140202833862815) (lf 130855037943876) (lf 140202833862815) (lf 140202833862815)) (lf 3260685))) (node (node (node (lf 7231862348606289805445) (lf 3211601) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 29140078370853) (lf 738671706172063764) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953575585) (lf 7231862345302922264590) (lf 12953575585) (lf 12953575585)) (lf 68726792429613)) (node (node (lf 927837191354318991) (lf 1144031961552699459) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 26941055082509) (lf 16577331248) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449862223) (lf 8781713109969049321492) (lf 7449862223) (lf 7449862223)) (lf 1859763)) (node (node (lf 31337759285257) (lf 9371657643955939688476) (lf 31337759285257) (lf 31337759285257)) (node (lf 132503030833297) (lf 6051198663690790535176) (lf 132503030833297) (lf 132503030833297)) (node (lf 16711950537) (lf 7231916400593078714404) (lf 16711950537) (lf 16711950537)) (lf 115457138711704186634616894)) (node (node (lf 18144022454287) (lf 1112466082901360648) (lf 18144022454287) (lf 18144022454287)) (node (lf 16711622825) (lf 5682263784414951669772) (lf 16711622825) (lf 16711622825)) (node (lf 1843423) (lf 9445804944504986124382) (lf 1843423) (lf 1843423)) (lf 3424537))) (node (node (node (lf 1368199) (lf 3342687) (lf 1368199) (lf 1368199)) (node (lf 8412526037914533249156) (lf 882803943590625306) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1613893) (lf 9530114062) (lf 1613893) (lf 1613893)) (lf 1957999)) (node (node (lf 792721505079361672) (lf 900806796556959774) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 130304007577765) (lf 655411) (lf 130304007577765) (lf 130304007577765)) (node (lf 6107619411) (lf 96767358402586) (lf 6107619411) (lf 6107619411)) (lf 16443547861)) (node (node (lf 12416393365) (lf 1080973872335487006) (lf 12416393365) (lf 12416393365)) (node (lf 1466515) (lf 6051252706886319079432) (lf 1466515) (lf 1466515)) (node (lf 2056411) (lf 1153011673150914596) (lf 2056411) (lf 2056411)) (lf 70927023611969)) (node (node (lf 105014032031887) (lf 999873890375589896) (lf 105014032031887) (lf 105014032031887)) (node (lf 12550840477) (lf 8191075021639542636556) (lf 12550840477) (lf 12550840477)) (lf 15772475619) (lf 3227941)))) (node (node (node (node (lf 1106053) (lf 3473719) (lf 1106053) (lf 1106053)) (node (lf 10625612834976808796184) (lf 135799081926668) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 4362592303) (lf 9395896332) (lf 4362592303) (lf 4362592303)) (lf 1062975421309026468)) (node (node (lf 221195) (lf 3359091) (lf 221195) (lf 221195)) (node (lf 31338833158153) (lf 135800424103968) (lf 31338833158153) (lf 31338833158153)) (node (lf 1646789) (lf 8707583860102396117012) (lf 1646789) (lf 1646789)) (lf 141303419363565)) (node (node (lf 46732801187861) (lf 1116998270368809024) (lf 46732801187861) (lf 46732801187861)) (node (lf 16040468655) (lf 15972884590) (lf 16040468655) (lf 16040468655)) (node (lf 14295802005) (lf 9445804907121590779930) (lf 14295802005) (lf 14295802005)) (lf 8523833435)) (node (node (lf 981886983818403986) (lf 1080989266438029356) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1515671) (lf 882780299124572168) (lf 1515671) (lf 1515671)) (node (lf 1135030265628426396) (lf 130853695766576) (lf 1135030265628426396) (lf 1135030265628426396)) (lf 3326211))) (node (node (node (lf 4630683653) (lf 3293509) (lf 4630683653) (lf 4630683653)) (node (lf 1335331) (lf 1112485874513608718) (lf 1335331) (lf 1335331)) (node (lf 12819226783) (lf 6051225688587089690638) (lf 12819226783) (lf 12819226783)) (lf 15906726115)) (node (node (lf 9961593097067773902854) (lf 3383707) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 828759099802173576) (lf 11006271524) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1925339) (lf 8781532965983954173972) (lf 1925339) (lf 1925339)) (lf 111830139851395718072385586)) (node (node (lf 5838675991) (lf 1080949682676662296) (lf 5838675991) (lf 5838675991)) (node (lf 1369129474381430828) (lf 9445363544462503018504) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 16711868629) (lf 9445615759235775758368) (lf 16711868629) (lf 16711868629)) (lf 17249050869)) (node (node (lf 10537361549) (lf 1080989269927690336) (lf 10537361549) (lf 10537361549)) (node (lf 4362543145) (lf 130851011411976) (lf 4362543145) (lf 4362543145)) (node (lf 8265145767599913156766) (lf 1062971565098647632) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3211535))) (node (node (node (lf 2617319431) (lf 3342673) (lf 2617319431) (lf 2617319431)) (node (lf 88255274378863047984037892) (lf 98416223453204) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953526449) (lf 8781388847497343172622) (lf 12953526449) (lf 12953526449)) (lf 1639378441399468076)) (node (node (lf 97316511015053) (lf 756688309945958424) (lf 97316511015053) (lf 97316511015053)) (node (lf 11879686309) (lf 135802840023108) (lf 11879686309) (lf 11879686309)) (node (lf 1958095) (lf 87971265249306) (lf 1958095) (lf 1958095)) (lf 8121131061)) (node (node (lf 10330428900450345582600) (lf 1080969474154692636) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 8855301943827497320616) (lf 8191020976244990836744) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 1117015867253227672) (lf 8781442902787499622436) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 140203773386943)) (node (node (lf 52229017165839) (lf 693629112828510216) (lf 52229017165839) (lf 52229017165839)) (node (lf 1564859) (lf 8191020978444014092300) (lf 1564859) (lf 1564859)) (lf 15101321377) (lf 3244315))) (node (node (node (lf 9740205143286557491204) (lf 3391845) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 3154452519) (lf 135800021450778) (lf 3154452519) (lf 3154452519)) (node (lf 11953940565910645915652) (lf 8781650056275731136526) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 13503516619794991923246)) (node (node (lf 82814444134824463330082835) (lf 131951999713310) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11611185293) (lf 129754385449040) (lf 11611185293) (lf 11611185293)) (node (lf 14430134419) (lf 107762474844186) (lf 14430134419) (lf 14430134419)) (lf 1040503)) (node (node (lf 12416393353) (lf 8412490009113151242280) (lf 12416393353) (lf 12416393353)) (node (lf 93091568007182266614972436) (lf 87970057289736) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14967070875) (lf 129753378816036) (lf 14967070875) (lf 14967070875)) (lf 14167680482238421270592)) (node (node (lf 7010483411371519295630) (lf 9127780360) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 16980074653) (lf 738667310071709708) (lf 16980074653) (lf 16980074653)) (lf 59930162520133) (lf 3408169)))) (node (node (node (node (lf 1335431) (lf 3440955) (lf 1335431) (lf 1335431)) (node (lf 88521357631633) (lf 12013633548) (lf 88521357631633) (lf 88521357631633)) (node (lf 4228341791) (lf 8781650055176219508748) (lf 4228341791) (lf 4228341791)) (lf 1892455)) (node (node (lf 1206988891270258698) (lf 3539315) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 10920724719606218145800) (lf 10738393120) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 745551) (lf 8191093040436098662420) (lf 745551) (lf 745551)) (lf 140753663541484)) (node (node (lf 83418980840616371656237060) (lf 131955623592020) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 11745419407) (lf 17181892736) (lf 11745419407) (lf 11745419407)) (node (lf 16443416725) (lf 8191093047033168429088) (lf 16443416725) (lf 16443416725)) (lf 16980599003)) (node (node (lf 18143888236557) (lf 1080987067951611956) (lf 18143888236557) (lf 18143888236557)) (node (lf 1466519) (lf 8781532959386884407304) (lf 1466519) (lf 1466519)) (node (lf 69825498701911) (lf 1062957271447371844) (lf 69825498701911) (lf 69825498701911)) (lf 3383707))) (node (node (node (lf 11074084997) (lf 3424585) (lf 11074084997) (lf 11074084997)) (node (lf 15235063971) (lf 9529876494) (lf 15235063971) (lf 15235063971)) (node (lf 1581121) (lf 84671925010446) (lf 1581121) (lf 1581121)) (lf 16846282987)) (node (node (lf 96216999387271) (lf 3309953) (lf 96216999387271) (lf 96216999387271)) (node (lf 12550774947) (lf 1062947929356861476) (lf 12550774947) (lf 12550774947)) (node (lf 13758931085) (lf 1062930883168305172) (lf 13758931085) (lf 13758931085)) (lf 2007219)) (node (node (lf 14429642899) (lf 1080958478769815576) (lf 14429642899) (lf 14429642899)) (node (lf 106114751783081) (lf 6051171642093026263048) (lf 106114751783081) (lf 106114751783081)) (node (lf 16711868617) (lf 1071944679627030560) (lf 16711868617) (lf 16711868617)) (lf 2105597)) (node (node (lf 10805813389) (lf 9372063005305799114848) (lf 10805813389) (lf 10805813389)) (node (lf 8120639513) (lf 5903597691702104670220) (lf 8120639513) (lf 8120639513)) (node (lf 9371950412022486253726) (lf 15972810832) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3326223))) (node (node (node (lf 9597689991) (lf 3539285) (lf 9597689991) (lf 9597689991)) (node (lf 95119098552483) (lf 12013699092) (lf 95119098552483) (lf 95119098552483)) (node (lf 17248559281) (lf 8707655914397899292686) (lf 17248559281) (lf 17248559281)) (lf 132507057823917)) (node (node (lf 88520417976457) (lf 711654512695427100) (lf 88520417976457) (lf 88520417976457)) (node (lf 1417381) (lf 1062957276212330564) (lf 1417381) (lf 1417381)) (node (lf 16040714383) (lf 8191093043734633545754) (lf 16040714383) (lf 16040714383)) (lf 7852564565)) (node (node (lf 88520954929289) (lf 1135039057962696732) (lf 88520954929289) (lf 88520954929289)) (node (lf 1466419) (lf 9445399573259522048008) (lf 1466419) (lf 1466419)) (node (lf 6376087635) (lf 107763145932836) (lf 6376087635) (lf 6376087635)) (lf 9445881518900173848766)) (node (node (lf 88521357615247) (lf 738665109102297096) (lf 88521357615247) (lf 88521357615247)) (node (lf 2056379) (lf 7231817308207136849932) (lf 2056379) (lf 2056379)) (lf 17248821409) (lf 3490077))) (node (node (node (lf 84122371432581) (lf 3457383) (lf 84122371432581) (lf 84122371432581)) (node (lf 11342766215) (lf 16577151002) (lf 11342766215) (lf 11342766215)) (node (lf 1026932878649892996) (lf 9445804900524521013262) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 132507192090799)) (node (node (lf 10403111059) (lf 131952670801960) (lf 10403111059) (lf 10403111059)) (node (lf 1433647) (lf 14898937907) (lf 1433647) (lf 1433647)) (node (lf 64327135043605) (lf 999883785980477466) (lf 64327135043605) (lf 64327135043605)) (lf 2089207)) (node (node (lf 85231410240267290920763402) (lf 1080981569588084776) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12148056213) (lf 6493992579054663139336) (lf 12148056213) (lf 12148056213)) (node (lf 14698586269) (lf 882802289357127728) (lf 14698586269) (lf 14698586269)) (lf 141303956250849)) (node (node (lf 8191210140627843072142) (lf 1112519958971924488) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 16980123821) (lf 7231916387398939181068) (lf 16980123821) (lf 16980123821)) (lf 59930162274341) (lf 3440943))))))
set_option maxRecDepth 524288 in
private def p32011 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3b8e1be83ac9dc30cdc10d82ff039a034276fc57703293b7612182ca9db71d5c2dd4ec9808a3b2276bc6411dad3b662b58ec29daf0b843e44ed5847a0b0a769c23d04d139360d58e4d015109761b8825c9c9b12bc0c944a38946127c7264ed182ca0222767c019032d3b360228ec1847a3b023d9c8230f653b2e287858e9d930b8405747e7911e1f9a763c6410d253b16289858e9d87190425c4ec185c209a275fc0cf01a23af602f80ee9d7715ac3a885d10b753ae61938eb78c821f2275ac05f01a6032a759c0fb0be13ac602f80d901953abe0138e9a9d5b0f44755c64105953aa6013809c9d37128474a45bf8e061bfc2df4e498e061bfc2da4e2989620c7c12082c495cb08f40114887873a1b3c31447398dfe1c2c71444678976130426484cb099a128c250849f0b8212b439c85c915ca31946d48d3100d63a146d384c31816119c25688871cf9391e0e18234910f077c67a81cd0986302c25780d9043e2e64013809d0f621ea443688a9110e1f4c32a87290b22144c7248cb298d303745a0c31d0199119e25882cd05a60b546c084671ab92b962e084b1095e12b47238ae5003e01940358b411d3631a462380270a5216dc0e681e318763aa416682d3058a0c5c62c4ea9895e02743d887a910da22a444387d30caa1ca47508c2d1c9306847264e47895e12b429485b71c8e07a42618bea9c8f130c5e14ae58b822b9425784ad0a5216dc0f48c6699ab1444384855695cb12bc2568c471a6a2a3c54685291c1e16dc2da848f093607340f981f503e21d54312862716e60eb466a802715ca1b4428887090aae05bc64881a11c912b96257850509f203c407e8c910342391a39cc7390992132c26684a3093e170425784ad18da2b8c5728db31b56130c0358c131d5234dc2948e0f0b6e16d4247849b039a07cc0fa81f10eaa18943138ba1075a33f4013819f1d46026c65c87a90a2605bc45485570fa61c240c086d101e213e2754c06b095a07a47424ea7804e01e2752c3dd03293a8e0cf8e7301e639123ecc88f0fb13a8628981c90b213a7611e82ca9d2714a42da47399d26132c26685c11d391cc639887390da13a7e032849909153a7625784ad0a5216d43a88e9b00d6383c24b8dae9d3712ec6354e998e16156274bc23d04d93a56746809c9d2712ec7414e9182d2145c0954467863a1f2222ac45508ce0eb2747c36f06da008a746cde10ca93a2e19286929d1339c46ee472788661c9a743c0cd0d062472742c32701a13a0e2648da49d030a2c19d4e7f8e521952342c78d0d0a1e1a73ec3270199201643688049cf707a42db4e418066390273cc4c5015d39de02584bb1ceb147423e4dff898237fa739c093005e068c04d4e7183ca079c1d6426584f20992737c86d110d16f625f80ae8b7316f425985b89cdb12d425b85b69c4b1bfc21a8e248ebb1bfc3ae4e6b808212742404e698a261652733c0770f6b1ed445487a09ccb0e5c1c982009cc7174c2c9484b909612aa730c831109d397e0198e5d813a396e2718e598f66208c42b47a591421e9272bc7b71cab22ac4414e279c4e0dd2729c397072607da45ac8b711691c3637e83cf0e1939462b181d90301393e1d1846a9c9b03cc0c04e4b9c7e0272418c8ab106139260798e47813639160c08e439bca1ea2720c09b08e638fe3d98823107138f60b68088903722dc40d4e3b87820ada641cc9117a6067c6414c8b833e322a44bc89706e938e637e870c9c6f05cc0444e358a5216da719c173045d38c628286d09bdf10e4348481185360e3c6f787f48ddb1bb41c2479b8f3620421bac36106e938be37f871b0eb1216e458885a8ff322543fc48a59052229c45241fd887607da0fcc1f9074607f2716c2190fcb1eac45587e48f9f229c3e7487f912a21fa715c6fd0dce0f1438648978f9a054a3cfc79f112e1ada3e6c80b0f9938a61ca83930eb61b1c3144e27904e202e458880a9c4b1c943ae48138f3e204c1c7487b916e21ea711c71b0da1388637883848fa305cc04647998f321f4270fc36b0dfe1c94368438586d20e1270ec16d0119107620e87130245386e128829a90c322dc4304e198e361d6a70bc63b0f9138562ed8169104b06f411a47c9847a0b12144c23b0511187644787c88be315c40c9444d8d8e185220bc417089a0e3c6f78824850b1c0414285f10c51185e30b86bd0c39384e07d81929c23070402380a888cb1bbc30943cd879a0ada229c46508a60eb2707c5290911383617d84c5008a02aa705c885106722844194e098986010c0e380a89bb7011c6ed4e07808e12fc05542b985da02aa159c2b3072a0ae2702c2870bd618a2701c031059e0274401c3350f5622ac4014ddf819603340458089028610dc1e68dde8f2b02743d68795106611d2700c46d0bfe00e423a4dff8c7612e26fec635097137ee0b281289bf320dc3f8c86d0fe10f661ec81e1032137de18380b88fdf00c43f7809d8126027205cc095017137d618a80cc9be7022c0448df1879a0ac26f7c8b7102537b6154808a9bd71ea46f4c8a90f69379e0af83ac9bcb22a43e94de38faa22ac3db4de1910e21b43d847ef84ae1eb436dc8a10fdd0f5636d872c82470d8c1ea41218242048c0114ddf8e020a041d64ddd89be03426edc4bf08fd376614086289baf01b4247462187621122132c5e30c41097e12f82650045) (ReplayFast.packedGroup 6 0x1d27eac54d04693ede2688fb69fa700841364fd18c6a3d527d5cfab00ed04ce1b8812d826600640964fcf85c609b27e6c2cf052a3f2e7548f1b1d4d3f2631d82dd05893f1e00487ee9f77130430686071f753f160ef80d09f8715e43684fc1864e385a7dfc7411e4212e27dec04904da00840954fbb9e42164c2c787331c613e560d08f949f733c6c04d4e9180963a427dbc1d9016d3e760208f9c9f6b1cec3314fb39bd60282392c0cd043e034221ac4350e4a1d827d8c5eb0c5121b6300886d102d3ebe43f838e9f5b032c03383ac90cf134c43344ab8fb212aa7d5cf5d08e53ea624b8dda9f4f0c5470b4de78a0e1454368417182e2379a7d2c8390f66026a7d1c25108e93e8625e860b0cd61bac2414f9f8082145c7a24f9d893201940444f9b8ea216d27ccc13d0282008a7cbcde9016d3e5607981809f27176c2c94f91803a02227c7c2db04e53e362fa847e9f171bbc30a4f8980ca008a7c3c53909113e1629484869f073d7423a4f8182e6023a053c045014d3dfe79d8086814f0b84053486780a637da413c86710f9207640e88269efb136403582ff01a13dee11d8022917b208445e4f798c4a17ca308c01b0589182630486110da11b963728f778bd618527bac7510f11057e0af82a49ee7224433b4f718082019424c808a9edf03cc0c24f6d8c3e1d243394f6b804e026a742c06b1d093d0e25d804b0a3a120a79cc56311293c4e18883ac9dd7014c05b416785a63aa20acc15902ce0eb276dc4d709113aee02980b89d4712d41624e8789b201ac73e4e5189b201ac0684e4581f604aa720c09d000202e271ac1d910ea001c05b4e0f8c5a0c1c33c4ddf839a38d2152c2a5055a0eb2572c4d900d6032a45fc563030922de02987a91bd202e2453c4d5114d22c625d8f24915f019457248ab87a222a626f8ee4914f15ac71a48a1804e3ce244fc4df1d0d227602f8dde9137024c7204899812e3a8a3cac0330f2922560178e44911711b47a1487989be3c4a43bc4db1db521d604b8e5084cb1be4132470589aa383a311c6f90c4511ce236847288ef11b423b447588da11d21e9c36307a51bd637a87048a471bec291474f8dee1d3a3a6c6f70e99061e04b818682ff025c0bf4185812e06120c1c0970305060604b81808177025405d437386c20dca1bbc36106ed02d604a80b4816f025405b4621882a188204dc0930135027e049809e8143024c050482d89be3baa411c4db1d75208641688208fc320b43f04791914e1e423cbc8230f2d1fce41187f28fb7208c3ed47bf90461efa3f5c8ab0fd5005645580148fdb22ac3f6481590ea205242ec87510b91f7e43a87de8473225411c486d912a21e2433c8b11131219645888ae90c722c443b481d916220722b4c8b70ad103de45b80f680bb22dc02e47fb916e1fea424c86d117d1e4e45087928f3b22a43ce478f91521e3a423c8a91115211645488668d6f227c35b4843913a1ada40bc89b0d6d15a64318568902b21942b444ab908e12aa3f5c84509551f0642484aa8f3b210c255438f902e0e3a3c8c815071d08e63f5823881ef1f0407b405d8f3a017200ac79100291e5e3cb80148f271e4c00a478f8f1e0052792c04108fd386637f8e189c0b1c0470247598dfe1d623b0c6ff0ec11d6e37f875a8ebf1bfc3af410586de04126ecc7011bb118a63808628910f137c79246c58d8a221a70bc2e31c2d3da627d858e911f037403584d91be921ae447886a9c8b024c0d080f31c8a02827b3c021057e065a7b2c2d70f913d8e0728f6180ca059401e8f5f893602227aec8310f453d6e16b826c9eb3013425d851b0c22120a7abc5db1d953d5626b84b89e4315bc7904f53892e39da572c03f15c93b2e25d8eca9ea3135471a4f4f895a12cc2c7428986320a227a6c7290b213d2e18c83ac912321b44484f498e9619e273dc4dd0ad6174c73d4249849204625a0c4df16813d1e02084bb0a1e3d1624e847c9e6b059479a4f4380660b542ff87949e8302543d187b700ee02dc0a281cd04593cee0308f3a9e7f038c26181c11e7b0b6c0564f3181be3cc279dc06307593cd679a812a9e733a9c03b83bd10213cde39485f50cad384625d80e31c211ffe1c78815114e1ffc1874f35803a021a799ce0b0ca53cc62618f2f83823cb601d80a88f4f208c3d34f2b89763842794c1af0be102462e184e6811f023c00b80909e4f12ec287804d08f909ce3208317058909ae139801b04d53c96034832901993c8e0f683ac9e4315b43684819871e20b440c47d591561f5278fc2e11d713c76010812e9dbb190c76e4f1b8f461eae45587aa9e3300740654f178e461d7278ac32307593c4e3a9832b0d253c461938ddc9e1f06dc0fb47d38fa6046c45487c29e1b19143684f0b85c23c2611e82c89e0f190416348079046201a782c4f10da13b162e78ec49e07029447b489991321ada780c0fb02613bfe00f826c9dcb0c9c3208ee49dfb073475f4efb9dee1b42441c8831156213a3e2c4fb0b29142e25d850a80fb22ac3e2407b80fa000403d450b8a16163277cc43b0eb9142e28d850b1dd120fe453883e8f8f22843e34ef78c8612e277ac6451de13bce12180229de3190c3684eef842e1f8e3e988a90fc53bb602f80d301993bae1938ec69cc715ac73147e990ae208c3f44ee989723b9e31f863d0da13b96165801f01a1)) (q (ReplayFast.packedGroup 6 0x165c2c984c317f242dc83682cd034244e22cbcabd157212cc2ae85711e42122c6708625012e44d46bc45918b2212bc2cb513b8066024c23687ab106241b404e847508e6066c166864b09f61fac2ae85630b2a44e68908ce0a0d706748355137833e0b4c04f418f896e063c16551358c5a1faa892c7ab1bd2449404d51338112022c13e9054a0f300ec83c51318e9616aa79ec1cb1e793a3674680a0a25f0c5422e835aa25b18ec164512b9cb2139a894c02700a63aec05b8ea700ee108c09a833104ee2282893c7b10f7a0274892c001016d448e39f84610b2214dc3c3878d0d021a8a7a6c033013a1eac42787ad106612bc23984e909ca13ec2e08f4d1d35448625884af07ba447e0cb8021059144760cd81a3033e328488b8ce0a237130c5fc84c11aee12b425884af221a357c019809d05a6354c166809b0336174c22e85912236066c0e681e903c6314c67080b70176068402982ff19422e1c163816507e204b288dc22f0462051407280dd170e408c62951199cc211ca836c03301351f0e0a5819d01e6046c3e18de91bca41b2160c017003a15c40db84b9032e0b04057511781f6205e1ee81968ff31fe440b5079898a41e288ac4df1dd919b624d808d0a861222332c665096219b2889c683050e18a2141c0231d1e0a0c1d6471f826a082c0aa471d8e3a1c7c25c4e758096125c73a5111884a1d32887c32b03ce033a886c4bb0971442e26181c10b1d442623684930f29441e3208f64a20b01ac26c80cca2071c3c3a651018836112a87fc4190895112636a876d0891054e08a8152914b1bd4452844a8c9319243ce50fd8942214427250fb899a139486480b8a1f318d4334471b8e361d72856c09503b2158c85680b6a1ef038c05650f58ad6136c25c50f39e421ccc2c650f1806243be16a809ca1db0bb405750eb88761d82862c5d9218943a62c785970aba1ca486fc79d1102195215cc045057141f625a8e6d0b6a10ec3ad4e13a0fa384a300c29b21be1802873c0dd03d208ca872c56b2181438e0d790e18ae2163a86fc8630fed437625b858e88931bd44528448a1b717447cd50d98086071c05750218052408286bc5050a223fc286ad0c709c5404e0e09012a1a715c40cb416182ea05841d64f9b89b63e6a868cf970f41433e0ef822c8f271e4c3d650cd89ba07a406550cb9f2e2132864c7bf10ad1fce3f98888a18f1e9c42b4fb9804e3ee2862c73b0b19430e72c809aa18313742db50bf804e42f632990bb9bc2027285cce59013942de017809ca00f401c3684207840e0cda85ac335017620066f48800a16713440eb80ba9bf337e423a50b1803a0232857c57703fd42b63df884a9fc719047f1425f85560a8c12f90ab81f20eb27b9c16f02551f067b987c0a15311d441b88390fe21e9c12b90a7801201e2852c2d10c5a427482e50a39bf2095a850c0d705b642820f9c1f30195428618a80ab019a12c400f82c4a13f20c423a50738aea41ca84ece6f0f81426e01c85ff08ed426629584889d8b15ac0e38ec4a0cb145c83250979d6a10dc7764ee989ae3ba284ac3070175424e24d889d89b20194245889d09114246032849b0e09417e01d905e9bef134c6fb508f898606dc054508d8ad614a484484b9211717bc24750898a5218a424750878b26163c375871d0da142162b585290b9e123c34485b4a10703cc81f508189221c1283fc1cd1dd541f62198196a0f721142d4507981c20bd405550778af615e483ac6050c161b42839c645097141c6069889ca0df22443de506d80a640ba835c02900a640843d187a10faa37a48175069839e3baa833c50f20cb125c23e5063897e3b22830c2db015d043e087825aa0bf038416d80aaa0bb17fc812505b893239da82cc5cf0b19415e26086669beb017c6fa505582ee058c1d650538f5639ca828c6e90c29413e2b58dfe9e97032c7a580cca09b0ca419583ac9f9f08f47e7504b839a0f440bf4f15863e3c52824c1f303ea0eb27a5c4371e9537d606d8df4a08f06cc07d8196a08b1e8c3d58f6a8a5f14bc27c504390120dca820c563113140fe0e88563030140f62ec858c849309243c74fb983463ee4810503b86563afa791c06700d20eb22b3c1ef1e4515962b2856710bb140442e88429ceb12f473a47e38fc6086281cc16f02ba0eb281bc1cd016d40d63f387ba9c3b00f470e4e4583663912819c03f0112023415480eaa06301bc1d6502d89a240b2817c1cf0947128c05b502d83ae02da815c0fb205300f4289816d0255149629284f8a04f02dc6f5809aa04b18b43294f5b847a3d6a811c05300ed3fd67fa809aa043052c03b501f858a0b2413e901d88620cb280bc4c5202d406e162801b015d406601d80df0151405e17480aea02b0ba40565013898a038c17a80aca0230b3c04e500f848617ca806c1d91129402e18882c4a01313440ec80baa00f04a4379812aa00b07a426e8eb0a0070364800c05f1cfb137c73e4fff8a2604b27fec5db04593fee2ee85929ff3137c6344ff7813a3fd671f84749fe71edc3d5809c9fe318e431b86d09fdf13047ed4fed81e6068443a4feb848618627f4c69d0e7619a212ec4fb08e209740964133826609527f3c6390c6e379a7f2cf210da218e425c4fe3864e0b2a7f0c5f508e93f7e3f588689fbb12f425c4fdb8cce19ac39d86a69fb30a2c03c4fd78f6a) (ReplayFast.packedGroup 6 0x8407f9199a20607fa818c06d2061465e25f847ca1c306dc870519589863b228c9c56b09aa16d28c8c0470905435602984cd21aa01da8c7c05710254636010801b025d3c760248f1d04e1462e11e82709cb70b3485c47b59cb6026a1e6c053099a3bac3da83cca313067c836518780d61364244518589262ed28c1c49708f5460624984e2a2ff132c272517d8ae245ee2ed910aa2f31334271517783b23baa8bac04505c202aa8b9c4bb08f545c626181c1015904e609c8104a2cb1d1c3a28612a287072409646f58daa1bd2807c43b0ebd3eae6298c670bfe31e27c1c4c3039602ba733c609009a120a562c05321a201e22cbc0f3005e165c0c2468583861032041c73f010504960168f830799028e09280a2810745bc562808322e212dc230878d0f0e1a1434b86ff0d0214447908127201e0b1416f86168107020c562c50f22dd25960de851d009604c2041c6bf06d60db425b82c90d9e455404143cd892600b403b40bd80660272041c6bf06d602f418b839d010625940b983cc955b133405c496586da12dc1b582c905be25924e8c0531cce02e24b2d1430ad60e7c2b8839b0d7e0dac05e832704020c5c041817312ca274451cc9f509262b6a4e8c08302e627440288a391d1d28ce519805313c128e635f839106d6070c8b249d181060dac35f80bd062e450c2b5839f0ae20e6c193820105fe05144b28a3913a22ab427d916e955b2ab47d549d1a1f6274251cd0fb14712ab6016802b154d259657b89e915aa28f45748a75155a2b1414a81d90bfe25928b8c0830a9a45ba190c321064a0eb28b7c1c322db1cfc2c8516786d20dac0e184610e7e102a8aac61305c618628a1c73b22a938d62ff8c0c90a737946f484d11c691f663ec88529feb1eac42784e49de71a5c87c40838386020a28dc0331fe90aee4198474824f0db41218f20817b0aec8a140838106049c2b6857108c21cfc16f82e5046a08bc2c880d9017a079477986f30a3e146c2058105009e0afc0114ef38e7e164417282df064e0aec8a182bf1de5457e312848e9de715b42b8850f0a26041402780229c3f1c2c1d645978fb21ebc05042bb896e12cc0a0c7010dfe1a52093c3270ada12dc25982c5058e007c1b68243019a3774111873f082216443798f211c3e1bf43c340a38de60e12041c5970ae215ac04180a3024e10cc15f8f990401049e05180830b2e459c2b8856b22be08041d58141027a450c15d80228147020c2cb85710ad6118439f8411081a16441b486f3086608041d58141027a3bcc79040838ad615c42cb8e650036020c13984610e7e104411a8591024e1bcc0518385007e03a2041c2d905ca165c2b585710036440c1008143002e12cc230823501d2020c244516b97f217fc61151699e42459e39b85110b214596230873f081616440938384a2c7225461840b580a602d2881c43708663aaa45cc8b50dee109488886b31025219638791030e5a219445c51618a223c82438c8b510e1457e1d284372285457626680ba814712bc76480a3070a10428adc4cd09c9456673084e4a2af2d6465a84931979455625b84af0d2e198a8a9c0331c9611ca8a8c7010dfe1a3a8a7c05300f1453625b84af015e006c164514b80da122a8a4c05321f5451e02481288f2b11b43ca5145a01221d66f18874a2873aac76e836d1e41450679d808c890b12142ad45858b0a12ec6af513f893e139a89dc62d09961e7289ac0531f2e1ea2891c1ad224144760e685210b5916162c28d689dcb0b4c32a4ddf80d61c122cbc461045d161689185851a424474650846d095a13042618597035e35dc5fc819b19c2024c83680f30f5237946ef8d710ac63fb43ce8f95030a314c31681cd1dc9377e2cb819b09862fe4891906d0f56213c6ef51238b0a348425684cd0992132c6298d711af23a160f48e848b0b447465084af0b0a17042e285c91ae235ec2618bf91ce61eac4278ddf09963a846bc4ddf9e9a13922c2c58519c206e42cb4585a23a3284891849f099235c425784ad0986165c2c28bf91bbe2262891d11d1942448c6b884c317f239cc3d5884f1e9a138a772c3d11dca35e2891d11d1942158c0e8889909862fe283dc5c50ac6074483d87a8a23b07242cb511b80ca12227a6c49318d342445c34597895e130426184bb1ad235dc5fc8d5f012600cc2368c690b2e44ec2728f4d0b12213c4268851226a1eac4188de90f4a33848368475223a192c69087eb2236158c6b8459798d235a42608d770b2e35ec25d8d5f09862fe401984af09262e1c8488d710b86139c42787ab20da027416991351aa6338488e81a11a423d8c6504c699ad213342648c531ae201ac8408d69099a314c03584cb1af213046bb85971af612ec6af84c317f212bc2568f4d05a6354c6348d210b9244742748e5920d9165e6b484af0b2e13242658d711af21744750c5291f35165e26084bb1abe35dc6b484af095a44fc2488493170e176403290910912122c6b8873f1d42164465085110a72165c891884f09cd44fe39f913b8976357c2618bf9006613046bb8d69095e44e4272906d109e21344288831227637a43d284731ae2447427d911b1a4144f629b8488a2731eb43d58833109e11cc27184fb0b8216423fdc4cd1dd50c3e14d830f0ff61fd2891c5c50b8634846bd912308d2039411a5135859a44822cbc46d0f56))) (q (q (ReplayFast.packedGroup 6 0x1492762c4c31d89419602590649e673ccc23a50d989864362910c4c324413a8e31d8ea2a32f011c8cb5191897e4642051c3c301454a7623a929b9cc2456a3e2c5c10b251e4e019846d06ce0d943c78793105e066c3e28476926724cc4f9885715dd24ce173863b01620d7c49984c10e8e19a433585f515960a0c032929d253600fc70b8ea3115e183430383df07ae0cb41d4823b23aa3c841f784f50b294a6e173863b0e8e130433585f512664a6a94ec4c10c760d7c26b8f550ada15bc55b8e1723aa1a0c381848ea5372b2c1418ab6a51f378c0c3428380660a0a499c2e70c7613043a386690d3a1a64589929b14f64a3c58d8a9b01ca11740e18e6308222bfc2178e2b0e96246e499891b0ee624d294dc1b907ba46fc1a3840ca5334a54272522d898248b2947c36706c6067c94752978ae23d5294ace6108e94a4e0d9902aa52304ec0ff528f839e41b4721817ea51b1354827528b8ae206bc2c9528983c23a92943c57109f64a162ed858ea507171c3a585aca503111c19b527f88560cb2937c74702e1404631d87470cd50a0e80882cf0f621fc493741dd89821d1c0d4c63b0cd1057e07d815f08ba06a488b83dd05b212dc88382c9080e0b1c0ee801f00360dec1415271809249c293ec6f10c2549ee18b91be8f270d9c1b280330f2641b26f7cdef0d1d48f601f923ca4f300f407d91f1004549de2f58dd8a4eb05cc7235273893638728eec04923b949c61bf8f7b02b2451a937c36506c200c412d4f69a36e3da4836526d88da226a42bc4cd08da02541b3836500a6124c01684e50f2e215a15cc4bf057116f602385bca4d70d9c1b0814b02313ace0d98eb2a4d312647925267809a419a932c56f20e94166168905c87b315ac82c41718ae206e42ca415f835a0f62031c0630112057c045406380c601840b882a5011d498e16c83d706260b0a930c63b07ae0b1a768c03d1da137b601f8deca4bf0c1c701525da0aa023271bc05f01b238da3eccee30fb2420a92dc4d5097149660c984b30195495e06a82e922e11f0626787c0a4ab37ac8bb52539e3601ea7a0c0531e81492603b842304ee04d44504e7b8a5239ea771c4c9249121767bd8ee28f3f014c81647158f3e22b439645e58b561794275871510b9420e0ce90829cdb13642b585cf0a5212e473685b50b1a42140fa8e189683035c5a04f8589aa14a47c28f6d0b714946035919ea49f14cc244524d8ae206bc7ab524b8c760b127a2c0411e89419e25d9066a1c3130c87050a3a14611d2924c5c509c5491e023850f232d49162948554917b134405b474d80be036c5a04719859e0282210c4210e32048c45e874ca20f03ec0c84f7b80de3dea217c75f1c4a10bc2064713862e441a37ac7130e590efe1df86f4a487050c1005241827607da91fc1c3246948f6154826ca47710e43af5239899a44d689a8f6aa3e71c3c3cd88b30e59202e4058372a1df134c8f94e3f806643bc71f909a8e671ccc8ea52378e621e1a91ac73f0b2548ce829884ea08b009c029904500f148c62fa851a8f23016402d8790a45f0be4335522d8e8e19a2726c1df03563934054801d095a032a899c437226538f601e8e3ca4570a1c19652298f7e21ba400c0bb10020cda913c1cb0b2544561939114a44b00fc1bc82ab04d10ede19a83b7066d488e1728f82a443072c764521f836e02ba90ec0312021486e1668eb8902f15c440b5219891e14d424552178e8a1b4290ac19f01353a962b881b91d49484e1d68f1507ae0b0a88bc1b1222d463e02a918ea42301ac011520f8a56189c1d6520d85fe3b5a905c867060e48228bbc4d122ed48264008334a40f0b9405652059dce43d2901c1cb0986010c17280aea403431c27451a1829646828ffc6410d29474e035885523a622442548672a3fb13547c251f3a3e602e28fdc529232547e60728f80a3ef12c4164461185b618420e9c05903a602da868d0d100ed47d6029802709ca213c42688510f5637a43d28f6b016e01dc0cd81cd028a08ba780c0490a260dfc7804eff802e3bfa8f9c7bd112219e28f8c01f050a122a8f7c03f1eb547b6032848aa3d70b0c8f4c021032d479e266805309ca431c03c51e589ca431c75351e3833200841614e4788ba391a8f0c4c3036e3cb28efc0ff03ba064a8eec37f04d1476e16f87c884770a8c11d8268a3b303e40ad812e86bb0aa4072835ca3af0be431d91b2a3ab183430386d0a3a7136442a884d112221142d585a7039a1484068848f05fe187c33d51d181a2089406651cf8992139a233c4e508ce13a28e6c46108ba1a9a8e5c4cb099236a28e4c315019e12d4163441f86c6107c40c51c784f247162f18622a387137c03586250915470626584e6a37f0f7416350a18c1a181c7904ea385c63c22436c62d0c6621b245dc8bb0e9d184606b83150c2202ac00b801b1d460332308c315095a12c430890a0a02b131480a51bd807612fc7a251bb805a124c23951b99dda425c89951b7806611ca8dac0532252094475351b3847a0f7416451b1898212dc32d8594a35f1ca432851ad85a602728d5c4a105aa194a7b4c19b1ed146a639487c4a34f0b4c74d51a582c208ca8d1c5770a5a040c27c51a1852a01ea8cfc4970e0938ee1368271050238ea8cece43013543167218182871315ac0abc4c12189054e1da815282a3055c1c48150a337) (ReplayFast.packedGroup 6 0x217277ec49b09b23bf2965d2cb1ca210b421d8786a59710e42158786a59300fc24d84d900be12242959091047a3afa4bbc9771f8713647e152c79ad241646df52c59d5a061a961c06b09261244561918b16ed25de4bb8af108de28e402f8e8f0076287a86fc62d21bd406e26181cb05ca406a960c1b71d914afe09d80ff0be1487e261921e86530cac1949054a14b11b485252bd888e171c10d52bb837217648b652af847a4aba95cd13b10994ade2e784c30ad6072c2c752b5836e15c42ca52b38c5a1b6a958c9df10994abe1ee82df058540ee0bb90550ace40ea3e9c14b2106067407987d2a55b07442b185a88db7025c2b184ab2105003636d800d04ad3b3e17283dd036a44848a68ecf015d4aae07d81b1228d4a7e2b88194a37317648b049df812e277a71dc5ff05a2194a4bbc4d9092211bc035848b253e46e460b8e3b056611bc30b8dbd1b122e946b482d10bfe0a5417289769c770b84022823d1d7238ec2f592772553184c3788268a3734a7c24891b9182d4a8e1ee81fa9d7f008c0c6c3271d563afc0c6910303f54a7e248806b0916187c244852109263bf45988b77176a2e4c56187050a5613242e2918b109e21544268e551122211494f8b8705a217fc82c8653176e12a419385a925430734728529f80d60b84022823d1d72008c5db862d0cee0bfc94bd2971ca13bf603584890a4246e46118bf11806424460e918b099217144278855109a39544488845253e45ac5fc82d120b2194c61284a9064e3bf42d4529fa1223074264806b091214ac245861f115e0b7c11e8eb9184a18b433b82ff1d7e4a5e1619295886606340fd51b980be034c01d91b8a0e301ac2458489113a41c401f8bf8a49f130c94b5215a2c2163c3a28f20a2c3164c8b08590a08f15c482351cf80be00fc7474dbb9b76330c8418d069fa700647e951b186d20db41384fd980a23f6477f41f380ce07ca89fc37f037642e622e84109fcb12bc25b86689e9703740358ae503ca3d2a7e1c7010e0601ac2474f93898219948d8866a9a2f34342e18d169ebb00cc78ed0b909c916be2d785b30aad3c66380848e96130bcc9164acb89823f92561c70517592ace2608663096e163253dd2951dc5293e5aa8b6321062e8a51fc4c913bf158c3ce49cb86fe3c74135814513930a2c03d49338922377a3e5c14b2042001c08c4793854e28fa35ac56303a2060a355c63b062a0b1a1c6c36906d6103a1c5c36f06d6065a1c3c4cb19950d9e249804904d609c41458021228e04c40a284fb00f63d748dd43658bbe08ba19ec4dd03e2032c19e80d080bb0b9c02e92a086c7070c2b88f9286c315c488b435f835e077c78c85f0850703ec0d8804904b30dfc098405d86c63eb42fa825906be017456189c905062aac306860709821d1c0e18f210b26177489f41558af63f0a02ec36304063eb42fa89330d6a0e341c3836707161aac1b28361006611b40498acb050613043a381c30f26398c55992990922124c53d89cb0f521eb43c787c71066017423b87cb10b2055428081a10231272e2608fad0bea0a0c1b1825906be00cc04d81a113be44fc4e585dd1f75277e4ef8a4f00be03647684ab3899613245598eb9161144fe31d8fc10d4e19a2565c25915950d8e7d68aef0bea24cc35a838d070e0d9c1c586ab06c60d941b0803308da024c3c991cf0f521eb43d58de50f1e1f1c419884f08ee11d4249805d14f61f2c42c8501034204640bf818502aa082c89f51cf8066026c53d819f15351e4e2fa8747098200cc04981b90ae205c43c9859309f601442e084771066214427484910c763a948df80c7249d462e2e291cea0af11cc730ce6109d1404601081909f5b13048084fa7895e12dc3354df980920dfc8c5425984b24a8258dc7470b292a16895809a94e7149c3684a6789ba07a40674a3f86f209aa488d23309d1243e7388fac921714142ca42b58e06050c1d642598c760c547d382c5003e096434c869d14ce032406684ad0966137431d82c7086a0b141208243147e11bc8df8a7306c22a6c22e8355056a0f041e7890b1222243c3b68b1a94e710cc10181fb072e0ad41aa83ed07d619ac30c86ef0b29299e31d8315058a007c06e8a9b25460d9c1b18033033e026c3d48de502fe40fc0e680d109ba2bfa1acc35906b60f1c15a42598c760c54162801f04b24a7c066425981ba0c5431d91bf058e3e9c12c835707da13043344259947e0a2c82b85f504b2299c555425986ca0d840198df904b22a4453987f1033e1ec404d4a6793be2a145338493033e146a6fcc36506c200cc12c8df90fe2124c3d889db242a275a6fcc36506c237e2953c78f0f414a9626087470386398a6fccdf904b13d262678f48a53f12b494f4a3f926628fc6fac4d91be94a8e18a91bf14f54a864998a3ea53f18ec18a8669058e0fb41ad51f386fe09aa031c0e500c5428e01c90a2a15b1d9c8f9444989a242b21ddc3bb089140be0ce902ea0e300ec838442f9c5e10ba720c4cd1c81466e8cd81f88583130c160412589260492336c0650cd940362b1900c8b2f06842cb508989aa4222842c4d5210949ae014926a8f8700a43e140838bba020a07bc36701ed08e61b28238a4c30b9c93051d9807a476211dc03f0475393606a8e4ca3670b7c8d9515f89ae457a8b7c5dd22dd3cf62618f3ca21f137c88745258ae6)) (q (ReplayFast.packedGroup 6 0x17242744e4d86d60db475547c1812e158c3e04e29807e38da0d5c1ab1c9921de26789de8787174c2b58876810f021c71483c2a0e313740f480d0a08746cc1ee81ad096e0652043c087182d3bbe31686769d5b115411841ab802e006406a81df03564962043c3c31c52021a492c617124938a606a82e522e1223638186ff0b71079606a8e7c810f0f0c0438c231d5a132460184931c5212440f28eac86bf1fac44641e589b211b45988a1f184a0364838835f20b207944404ead892201ac3828c1c9c5301ac5988d2781b239f2043c087180528fe0ef8ea492ef07a4455c3271ca1021e04383c3184601ac51f8977099222aa4bbc46d09ca21544268891115625dc69382ff0bb6288c50f8c2503ca18b47a48323063e077c0d7857123be309c0b08455045d349e45584e5109e20c48dd84fb109a176c23681e503be06bc7a780d092ef22ac272884f106246ec27d87d5064e137c6ee80cd0e4a07340ef822112ee2f645f180490256158c962497797c6158c0798187047a3ab2455ce7b18391de6247868d0b71021e0438b308eef104415e840a888b1bf42ac4087878603642ed8173038608d4230808708de185c354916b124907965f192dd1849021e02f83c301b205cc01f80870546176c23781c3045a079c0f2803f1446287c97243c392ee0f0c3bb87791b12111469d47d781f2008a3e9c7290b2111169018ba5115638a45b8922115562abc6b38c9d088a3b3c66e4445829600b43e99083033a13fc3eb8d270f4a1f1c222844120421f2c8c790429c5336dc9108d6b1c52480c65f4e29852a052c03d87a30faa420c7678d029a4f07447779082915722ac6de922125ee38a2669c32720352e461ef86d091572e946de8b711d8a48844558c9c96e300b470085ff05a20a5441c90a30f4e429a455c14b115620e43d3807b052a35a2455ce011ad114960e688aa8a131424292485d8a264b3a404c04910b91de660b8777878625dc404877725fe1de4421c4cb1b2d1de63bb930125fe2dc423692210ef24c146938d2d1a3218b4700882f13be3b3c669477989ca2dc44278831237613ec3bc4815902a210a5b8cb71172a489c5c88ee3109e20c47009302a44f132c316856b244e4c0e9108b7ea44f130c70085ff106e20cc73788510ca2138439485c1244d4bfe3bb8d290eee4c0498192ff1e3e4c1601692eb14f6363a97fc06b25fd481639b9204a6071ddc5c9477989863b143bc53018eee365284bc627091d1dde910909721fa1ddc69050e581f607ea292c0fd0a49425e3bb8d46a10b17d484b4e7f81f2484a3bbd221260243f43bb917f1dc635c487e806b09864c12736d0d9210a0b3473f4777a4424c0442787d510624c0c3bb91bb09f643f47368d711d9e42368418ce09cdb041c03584c3260a19bc3bcc56b09b201ac29485cf1cda42348c990e50b1a0e9c1ca877902f216ba982cfd91af14c0e87e920319414c0691087772602130c771917f09b2371c76c8dd0a60300b442788510fda20c43d291bb09f64c04981829500f601e40a28009199243640e382cd02654c0e9018ca2a60321443d2814b25fa01ea97fc4c31fb14bf614a8d76a5f708fc2f952f99e2a4a5a977d17f1ba14ade1078950909315742dd477796ee48845da90fd10921ddc9018b4e90933b8c8bf84e9170a2e242e085c90ad63a845c54777806e43f442788550faa20c4424847309f64bdc5c492b725de2e14394873f0b8a2e2c223874b0eed4bde193864120354bbe26192b702e22e148418b60a3ff01ac294848ea22b18b432a4e978bea3a5a84bc28b1d2f01141708e96a10b130c0e385949fb3421487a4f3382620084138410b82161e3a404cfc3180620244bb8c23147f43f45fc480997e213644bb88091e660f0c0778c2325b20bfc612917f10a21e9442a884f106200b423a85f5147e132c31688910cee187c065848f028600b423a85f525a20b7c5ec814b00f60a2c135836906f23c5251fc02d147d3cce1e18efd81de441251fc2df1fb120261e18b308f37025c51f472da4d61f2c1b988090f36463c45986ad0e590f0e76083c29ddb0b940554ec18076488a1e1ca2307853ad626f86ff0e020c9c8ff43c39dfa362477e897725ee0f0c97c4e299a7e3ccc68e43c3a22a3b0401d80d300be0b8411e80ab1c5212b484b8eb51dda008c09e83c29d8336fc7998d68878700ec9778ec10786021a972d2e125c91a563a48694a58b008407892c49fbf025c2b18fdf25594be677e8c16a5ef3bf46de4f338c5a3cca97ace6f0cad4bce2ff8d209d8309f401d82ab25dd0f0e1e18ec0a5e317fc96952ef9d1e0eb2976c0ff00453cce01c85ff05a23cca137c36906da09ba958cd511aae3364771862d25614bae2ff8d529e5b034c26181cb1e594ba68bf8ee31b994b9e2e28dc6a5cb021c82a836906da1afc367861304dd056e01e815b01f204aa971c05f1e2105ae0b5837b2285451e07c9146a5c30aac15183ac8a3f147c36852df8362065a96ec62d13bd0a7640987f505394b6e11e92daa52b04f494a52db85be477296cc2df1d714b5e31591da9dfb017c77e80d300763a3c84952d58ace3aca87ece01007217fc168883321fa3cca969c62d1e653bf650f8efca5a30b7c6fc52cf86fe450a966c1f5065639420c6c4d9115e0c9c11e8e51027a063242ec1b31d6603ec09881ed03de) (q (ReplayFast.packedGroup 6 0x3d412f806b09b2122c382861f060246b43d887a90f5622446f2884f060a166a2e6c74f10e217322cdcbb7175a132c316913b031b06348e0430589b2124403584890a561c142458fc3175a189c51c84c909ce17042e18bb908aa0c1434686830ef21e2a182c49109b201ac24586270e0a2eb47e18e51220a3a240e681df04421c2c5b3855b0ac63e542899156860312448c2825f806638a406c8173011e0a2c88282ff1c0635dc1698187900646b207ac087010a00cc0c391ad0f56213c07a92c283e7132c77740f5810e061c042849101ea136402f848b091242447e18033235a1eac42787ad10661ec473782d304be2a746908d4325e638ec82c909b0992195c3158d4909f6139c39491c30c4e17042e183271a9607cc728425f89b2017c245848921223f0c01991ad0f56213c3d688330f6239bc169918b160235c42ff8e3b20b2426c32b91ab0c56372427d872909ce470c31383270b8217247288dcb03e707cc2ad92cb20a907ce31385270a563f0c38587070ef20eb479086d10d021c9a07ac0850922136402f848b0c3e021c0198187235a1eac42787b111221ea404c809308da03d48488d430992139c9648d490c5a44ec0c6c59b0ce503d60438033030e46b43d5884f2316473c01f8245010a124426c805f0916187c244852b21223f0c3d888911cde1ea41698493012611b45818aff24b21a8c8f88dc90046132c3168ee5227640948e086770ce61ca436c84710bee17042e482ff0e9203d46e58e51252e1e0c66287890cda10b412f414782da217207ac62d235a1ec47378ee50e221eb43e3880505a6068c07a811b042a05340a3833706760c14180829c81eb03d40798814830f02142498bb5031a021c042849100be061c16682cf09b24244244852b1f8613648f88b0d1aee489497c88ae830f021c0198186831b02142498087006602645da8187059e42440c68d76830f02743d5884f2122371c8c58d46810b021c0c387391b2a1bec4218087030e1ce46ca80850066139442787ab10623dac23a92eb0bea07cc2f0891d834233ba37dc88b231e137c0198f5d013a13243d5884f09d2170437d8d8e810b02140c38b9290db132c7ae47798a4e14ac26c806b0a7e1c2c383848b1dce189c43c83ac8e73021c0428187013203bc7438843010e061c6ca888b0066139442787ab1062026c23a85f50e72068c69447399aa607ce9688caa830f021c0c38033235a1eac42784e905a6454c27291a70e52170427d833903e51bee03587788673070c2c841f3810e061c01991ad0f56213c27482d309ca469c39485c10992131c8bf87b1100a021404c80ef1d0e441417f8337087e1dd46e4910515ca10dc7e1806b03e614a424791930d462c546ea82870f1a1ce41d64187810e021419c86fb030e250c1678d76830f01ac5da92fd10da0b3419386411ca241c48df82c7039a371c68783d10992158c27291e5109e001c3ea81868df70ce40428087123a1bec0198943192e026c97782cd109e214441887a5006611d42fa91b709f6272c2f08ca3999206846874c97923a1eac4278e7b1b9925be32282c4928700cc4b746fb80662eec8bf884f0f5620c404d84750bea1bea48ed21b10db13640358033013a3d743d584c9109e13a42e08dc70ef307a4294877920e11bee9688b5b03422da42f0c1df20850ce604380850066026407783391f864414743896f00660b3c55f8d7d1a460c7c8bf884f0f5620c404d8e73236e067c65184fb19c64b541bd816f22850ce60438033010a250c04c80ef220a25bc1668ae5039a136403586a3176a0ce43d687ab0f4a20cc42791b708ea45fc6e684e509f617d46a681f1093e272c68a8899070d0ce648e82ff048a00cc04d8cad099645fc42788551062201444891b708ea17d436f83390a82123c490861f050e18a437d84eb161619dc2f0886c867313ec0cd82ff11ba044c66788ff067209f415b83c1041e0d9c64b4ccf85163ef46644cad8066026c6a68e73033e333c68a8513050525be04e87ab109e4bba4a1c085010e250604c886581de3a1a042c08501b2126c88283270d462472042c087010a00cc84888651286222c24d84d900be122c30f846d1282355c6a88d190996171477192b120ae474c27d874b257635624a0c087010a00cc84888651286136424d805f091214ac7e1803f239e227435191f11a52250442784e51dc6132c6c94943a12202640c6888b00664bac6a88a7b1a3121966958d91195a430c7714085a122021c019896f05a6222c8d687950f621eac2fd8805109e45fc27284e9234e13246e487290b82136424d805f091214ac848848b1f86227c6b88d43160200fc2e48dcb20560a2c97080850676104c3a9821510ca250a815c49b0916189c336808d20aa11443a9878692df40ac04390910936136402f80331b9a213c3d5921d013625bc6918e73033e328c93c8ce292df424481584d90936017c244852b12dd37368bf84e5135313246e6496fa39e00fc44e80871f86136435191f11a8e250442792e8928300fc01987ab1062027404d8475059a17d413692e1010a25041078205135210b44b7502b810e424492c8dc70992139442787ab243a348c019921d013639cc0cd819f194640ac6875259810e489e84880990319463e1668eb99d72354a853c5f50f2932b60cd819f034633c48158caca147) (ReplayFast.packedGroup 6 0x1eac20bc84f22b50d466e6846908de0d4416684170922124c51c89f9047a498c2ef890122ae1cfc8b781c30d0a42e4288850507be0f741bc86d116ce40c432181a101e62b0c7b282ff2289240611e926325b605a40dd9271054e0a84117813d0759105e019915b109e20c46ac437d806613348ad8857109e21544268851106222446f487a508ea44a432588a5162d0d466e68713048a00cc266846904060cbc049846f08da02743d887a91cde22446f48b130922124c51c8bb713e627dc3169025222a44ec2ef85f508e21ca42ae82d7082e24041a883491dfe3d9456184b506f9240616b872913f2240417f866c9203240405d8311062607348d244178ec61e343c4898b131a153429b8749127e263c33c83b9026e0c2420b4b13813a1eb43d287a91bd213343bc8b13176e2c5c0298ebb016e492403c4dcd9b9a35346ecc88b18a537366a680330e26356441988511b7745fc63d4d5988e6355e27d916e9a9b124c5a24d278bea37e2691c033168a31ec68cc4930ef105560aa8198904f1c5c4134ccf89f632b688c84e4904b05944124c97859a00cc5b8d14905fe0d5c14591e695ef07347cb40b5839a0bfc05a49cb839a08ba450c13508460c2445049c785fe0b5c1ab49c38f5620c47b449b19eaa1a4c87a856f1df105be0b785190ab5250e2c689418a2238c2481c06b0911229637b86f90ce522762b881b90b2521c61bf92aa90870b2c76e8f0c902b068404d48038c5a42f23e0c4cb22b11de62658f1c82670024099474f89f6174c1e74725852a494c90e459b86c23402220c0f902610ebe25891b286fb122c30f818c84bb07242c8411f85160dc41354087839245b2042c0851b12021c019859b235a1ec4737811f05a640942fa83af010a11020f3c8771a01047e2cd8087010a079c08f83af174a36fc65e8327006646b43d6883309b236fc7428db502d22bc43d48de50f621fc4169806b1ca21c940e681df1a02158c12e8d6900920df49628f7a84bb2dc484d829504b90df60b48fc31ce20df47ff43af810e00cc2cd91ad0f6220143a782d3010a047c448862d1cde3b9439483af05fe0cdc21f866f0d4639ec6da84cf1e9219e46e087490bbe1e221d7c107075d1d3e0428dbf0b36021c042811f020e0b4c19383ae8e5b06bc94f472788c206b411743af80d6394483883ae8ceb394482582c2823f136403581e7010a021c019809901de2b9488281cd05fe36f416991ad0f6239bc39390250bea2e9469d811f088332f433792d1258d047e01991ad0f6239bc16990250bf620141db83370c5a3b9482c87af0fce1eb43e387a511224a04220814b03460864396849108e2122c08f861f06e642b433a472d834600cc3968fb88e4f02143938dbe8e73144c2ec84848e4f021c0f389408df703e487246d78bb6144c2c8466d847a0b7c0e182c50962164a2b3c85b0a010f3e0de8590878f0ffc11743af839a077c15f410b821601da15fccbd1b6a3ce468042818bc21e520f3c087010a0afc80280d91ec2126c7148ae5039a077c2b381e702e6023c26c805f09160a04101846f0c2e0ac41d783cf078e0f0480086a31bb21b1c3b085e1138e270c4d889a10eda106c36b88a48acf36dc65f8d6b1a060b3c79c42bf810a0afc69d453da04a22243d991ac8653159c72842bf810e126c26c805f09161224293852b2122021401982bf0d8a0ca40a2817702da14e429e91ad0f6239bc96384d900be122c36291f11f8600fc01181050a873c54957453d9f8636dc65f8e730f521ebc6f287e72106340c78a8e51039a087495d8dc4865300cc6de91ad0f6239bc9638033235a1ec440282d309b2017c24586c523e200fc44e808d00460a2c6ec83351efa030494a8edc81eb067c8ce80f4857f021c26c849b00be1224293852b091642447e180850066026423791c30c4e19b40a2817702da150c29e832905a646b43d487af1bca1f9c91386171b6a1bec73e807f1d1e3afc1d6903b057e22a40e6821d087610b491b8dba8df705dc24d84d900be122c31382b1212236d42f08fc312061d3c03f86fb1d1e40ea194c16d0936136402f848b0c4e42447e1809915ee36dc65f83292076394468181cd208119b645580870066166c8d687ad1066021491385e108ee13ec169849b09b2017c2458627091214ac8488fc30e4e1ce40fd83270cda08dc00d836d011a159c14583c10fde463464e474f9c3a32f239cc3930562023400d91028e4f0734042909109b2126c02f80870b360b4c01991ad244e36d43d688330bc211dc27d87af0fce1ea46f2848b0c4e3f0c0d192bd0df60c9c336823700360db4046856705160f3c3f7855b0bb235ba37dd0831a0119b61ee8eaa8c6708fc011421d8b8e111c10e45e18bfe35a22cdc0851b79158631985610f39097e2b8819881eb067c81f4085810a124c07a825f172506363168093013a1ec43d487ab112244ec427818c84bf03d4042849108da017c12f84d92122122c30f859b01b23ac488281df05fe36546c78d9719de18b43e0459b810e021407a825f092236542cd85e10f56213c8c58d288bc3136402f84c9091214842368d971a5218b42e28e731fbe32ac93c8cee8b3742446c7425f80be03d40438d951a4e097c8488d8f006634a404e83058f560c06427918a84bf0b3416a8eb881eb021c0428493092200cc049846f08da))))) (q (q (q (ReplayFast.packedGroup 6 0x4244072817318e6023c2e185db136e0d344c84803900636fc4808379092237344018ba50c5a200c480835d06f231bc2ed8994900724041bc84910926200c6e68bb690070d7401988030bea132c1bc849312020d741a8864700660b5c41a869f177202743d887ab1cde213c88a84e70eea11744c5490185b224024fcd2f50f6124061ae83510c8e240434f864708de185c4cb85ff170e0394482490186f2124c7444583854e0a84855435d85aa0b341bc835d0b0612443898b8704e605cc072865180ca006c0444583892612ae3898d6886bb160c22e82d5059a0de424883510c8e00cc237846d0d3e349c1ae91571bf22edc5a289f913ea18b426989010c8646cc5b384ab0ca22eb26fcc58306f211bc16683510c8e1a7c22e82d51a4e0d748ab849318de36fc029862d1b7e134c5788af5092200cc23689010c8646cc68084490ca236d2693c6470d3e35a46bd8d7909262e1c072909106b635c4189874b0ebe24ba328c5db038608f4931845d034203cc04d87a91bd2379432882ff062202ec0b089ca8ca308f43e482c3096a1942255c0930ac612ac7f64d2380ca12325c8c0e51bd924062ed81c308ba217c85c8f0d081a1bcc2828b9090bf1cd43a28f210da214142938f4f09f20074244458386f20b3416a81bb08ba12441a886470d3e348c1bf913f06ba101c1b58583092627e442f458386fe06ec22e8af502d224042c1812c9a4712446b48493170e01940728ed090bf05a40dd86d70a26217c8a18b138486190c539c3f10591217e0b481bb0bb61b5c28987450e6a29cc2aa4835855247ba30ec7291e190de67c0837906a200cc389861d05d61174122832f0c8e1a7c1ae8b13174a2bcc5778ebf1b7d18767c08713047a0bac1bc8d2706a2191c0198c7d186231ec31692d30bea070c3c9923d1bf2348c30e8e8c8acb176c0b980e51c8d0de61bc8d271f020d4441a871308ba0b34101832f0c8e1a7c1ae85649093228404d483793f227d41d64565848a00cc6df8cbd15e62bbc5d284d31142026c2b281a105fe4abc68048358e26117416682450c8e00cc049846d22b60df434f884f109a0d743d58831176e2d6404d84732276066c0d084fb0aba2d9c2ed91210b1d14c68188531091d19461e883df02fe06143ad81cd10911876394871308ba42e42068e2b07ba1a7c7be89570ee625721bcc45d059a349c7c0803308da30c43898c7b0c5a217c23a8837105e20d4737861d0ca21ca40e1868521720f741b88379187e37e40798877023a31cc27d85d30671217e7c0823d059a17d491e885f18dd37e611e9263148629040cd81a1187e4abc2b891df1e25217e5a28f810e26349c6188a43148200cc6dd884f10a21eac41887a51ed611cc089807b0516217a693cf811a4e429c1758df89a4f3e0438980331f023ef469384751066214441b8e6f059a06ec1bf90b90e52456c6df8ff78c5a1942693c2cd1a4d3ef67de8f809fbf06f436b4fbd9482290c11e92db03760dfc93182a7054205648a383ac816b014c8118ea7028a0a2c11580b506a93e5e02990d09f0337647cb87951f0217827cbcf8105aa35a27c0c033012611b4266888b0b0a263c8ad884f109a1eac418809b08ea11cc0cd864b09f61e742ae92849efb30f40d08c2e9dcf024c742d2b922fd217e2ed81c3047a00cc23a84730bea13ec1358f0d07e23b9c258864324291f863898e848acb00cc049846d13a23aec3db87ab1062026c23a84730bf617dc32581130fd6295452c84ed0aca14040d287e110bd3da6418884d10a211d46f487a523693d863d187b722513c362ed83389dff17048bc4ef986d20dac2034eef899a456c86480ba9dcf0b5c1644edf9d523c6c8114ebf91423aa275cc2eb23e53ac62fa8ff69b9b03941548f80938f1bf437f878a86a30d4407285dd24e90d461a889c71b993a262f08d691b7e0b54743c62d217d37365d285e1006635a416a8ea90f5a20cc6ab8476962f0b545c349c7962e0d444e38ba51b9a177c34d80531b7e18b44ca82cd15e22bd42ef846908da1cfc3428e8707ba15ac68084491b6926566df84d300a61244049846d1d521ec43d488911bd21e7405c80b705fe073411e82d71f0a0b0c6da84350b3a16944ca4dcd8d3637320f1c1e3035a0f7476f4e87847a498c3368349062205847234e8589a64b6c6654dcd848a0cbc0198aef174a2bcc6df88a11b9a0272450c4d300a61ea43d68de90f4a02dc05c88a100ed271e58b8351138d38c601990ba9c3b135c3c687890e161d4c8188489241e122a64bcc970469271e23489c7059a38742488af515e208f438992630bbe1cfc342878d0f121c2c21a8e1fa0621c1270ec9c71b9b0b34234846d22de1cfc27d913f0d0a226c65e83dd1ab3068468049c788d2024c23689c709222e9475480530bbe1ea46f487131b7e18b4269879d1d7602dc17f82d71eca0d5c32182a10c5247f46da859d1325271e2348033174a3aa402987a90f5a37a43d2807905161c4c6df84d3138e02e264bc13b04612c5e637835188d237341a88b1705aa2e1c249837d0d36325a58bc35100663734197809d0f6239bc58b8d5909262edc82e8b869ab300cc4458b12962f00cc04e87ad106611bc34d89f70922124c51c89f9170e426c2ef84d709f60c5c32086910d26189c3a981610aaa156c2958e1e93ef00cc4c7c09d131b) (ReplayFast.packedGroup 6 0x66c166803308ba4a6c05a8ba482fb093469d8b771a4209443a6415f9896117470a415981b600cc23680990126039c0dd845d02b2093423a851b105e20e44198de90f4e21444e5929b15ea35a45d2815f00a6453c68082470f1e05f43a384c1016e398c2688db493972ed46de8053204613348bc80b7028a17044e5424d99a209323e2c747098230bc1c084b709f61f1482b4cd18bea322e1668fac8e9b00cc8f3424d81b600cc2368093176a2c446de8d77099a0934128904502be1d3468741598132039c16680db006631e46378a430c762c2434c815918f531fe2fa8c2f8e8e1304335498d84a241120acc1bb08ba3be41a4917f058e0b1442783d70482090c41881588d8737a475d415982b211cc27d86c290b31d2c4c347e189a6158c0ec91308e9b014c562807902fa4a9a361c12d07063be4790874d081a16541ef84b10da21b0c162474d825a0e0c39a83f10da20b0c361c0fd003604aa1c0c7471f250a0621981fe81b711bc32380f705020bac06d86c285030e0414080f70d861d341c0803311161de46bc46c38d8603dc1c090a710691b0e1c080331116314c4c78d6882730da41b6826881b7036c09c438181ee37d43f0413985524b6c154803f106a08f4931922504d20da41c086130d861b342f68f7f1e76008c8d981388fc321644c68c8b185e03dc1548033106a17d423a851b105e068c0cf8de919a21f8463f8c8499a300cc94e4c2f81ee00cc38988350bea11d428d883303462144617917f1869322e42c80f706a200cc6258d3b106a17d494e4c7fa55e3a940e68b1785fe02ea4c6c0f710b20aa496d485985aa21644c68c531ad232840d18848931b0b5416683511a3a310c64788490336068466885711d4a0f740e6819700420b0c436c2ff1ddd216616a835118a634846b48849033e0d8467048498066205e4c6809a8ff306e440b47d780920bac1bf81c91e651e560cf81a316ce0d845ac456785b2159a35cc23d24c64b6c150823d00924b6c15383ad20621f5a33ac3dd237e0b0c25b91e889570c5c7554465987e0d8461843798ff20a6a07bc0f706f22e92220cc9d06c233721bcc0f706a200cc69d888b1ad20de43ca809d0bea1eb43d287c705ae4b4465e81a3023f052c08f437d85163ae21bcc0f706a234ec4458d6915e20cbc3238033059a12ac6df823d06f231bc18a8f65255e190c680837d033e32f4220809a86f32bbc579805310923ee40cf859b197903de07b846506f200cc3bc8713176d119607b888b170d0de61a8803308da2c5c0498b770e262edc31684cb09ca213c3d587eb013639cc2ae819f16b2445c5b3428980d60a84313828881ef03dc1bc91090bea21b41a8871305ae35240ca92d119950de6019809d0f56213c436910911160d446bc92f321463b8c26b8d7b1ae21a6c1aec7510291082e775820b22f1052618b8ec681ef052407b430d80920dfc75c91dd004208fc2328130832b00cc0d1814b1ce6146c3d685f50f4a1f1c08fc07b023e1f2a0a4c2cd032a0de4166823d05860dac7b286430e260d74323830d255e0df41668ccb029234440d1844181e61ea46f2867486fb08f4237804925a20dfc96d85f508ca184c15082a70a361ae4909819b08810de638982cd032a0d74445837d00660de46dd92d11c8e213a1aec3510e2600cc6a4917f255e213c66b87ab10623dac23a81a10bea4b4464a419586a20bfc8a4819505fe4524389831506ba0de661892331b750d7618a871305fe452401992d106fe4b6c2fa833f08ea146c419819b10a210448bf90a30e7e31fa0cac315189503de6458dd901622164166832f06f2339c1ae80f7237e0f7428d84b7033606521bccdd901622164166832f06f246fc1ee84b70c820b0c07b80210a36066c0cb4ce784e6007c6ee43799bb202c442c82cd11160cbc01981cd06ba137c32082731d6a299c163824107a20de423a851b14f620cc0cf885119be428c8248ce708ae1a6c39f85d11ee90de61bc8ce11d86067c2ae90c51ed50d76445803301ee11d428d8833033e21448bf8ce481ef03dc1ae4dd990b200cc6ec8e89840a456a645c88b05fe452418a8c5290b3222c1a88d208ffb0bac0dc8fd30be1159e88b84b7237d109618a8e50861b02c419780f682933dac7398c8a81ef00cc049846d1dce45fc4278855109a21443d5883111221e947b58e7308ea11cc0cf85fb09da03dc02b8567061903de03c80770292140442c885b01ee0c3413a878e861b132c316887d0ffa47140f98673084a0c32723c8311fc10816266884f109a21443d58de90f4a3dac7758205204538c609d817894cf0dac1b682ca911b0c74401c0dd22091e4e18a835a8637200c34f41e985d61e4a034c0dd14ce0c6c2eb81e9111a433403484dd02c2243c23190e69bf307cc448885522fd353631583151ec9349e06e831514cd0d46447835089c3170c27048039ff2007c139461d9c62195a1bcc5ff0b090d762ff8d7886a3200c389837905160d442f0880306ba35a43f7823712010de61bc84910c3a47e41a88ba48c3b0d442f0835d1ad238c475487ad106618724c8c31705b20d5a480c2d904e50d461ae8033120202743d5884f0f5a20cc3d88e6f099a0de42498351132226562ff861da13613ec30e865693232e1c6bd9091012235c2480c64708de185c1bc835d09220d447d58c7d1a9a)) (q (ReplayFast.packedGroup 6 0x18a203bcdf5126601dc03e8b2b16a639cc03587ab109e462c8bf9081173101f66fa8b591bea01ac59880db1ce612443d58301158501de03b8cb500ee24cc2658c0d09b239cc3d5884f09ca462c2488da50a52240a03bc933099618b4323866f1bea0cbc2368493005a03dc6dd84e517b228845fc884f10a201ac0a588310f4a01ec03b91bb08ea0a2c00284fb09fe13f42fa85f70fd6157403e819b033a2f8c0f487fd257607b419e817903de1a7c613875f1296307203ec4cb09ca21443d2884f00fa39541bc811f0e221f2e1669114849f094c1279024867b0cf40f88fd303250de68108057029601ec3e5926b06f124ce60b8d9d0c5a37d423680f7126632f46da84cf0db63eb66808f93862a3e0616c8250848f149c1234f7f804e1de27bec1c90b293dd616a87789ed312cc2ca40878bb2021a7b0c4fb232d091e081824686f30ecc1bc4b0f961e1eb279ac57703e24302332c69d0cc93cce3a387969e27130440b4f01909e4602778c5f5235d2ace28785d90d3a1cec0ab8ab31ddf15b493246658e761992773c31505b20f741614c3d83a2420c2b18c3c9dbf137482749118a1e00c404984bb0c5a0b5474680a10e521ec43d48e6f227640942ae85f50b1a11ec2e08b7716b212444884ed198261d2c6054ec79bea2e9275fc2d9237d09462b881b904a1252e3a5894a9d733fc46174eb58082127471b4eb187ba1aaa3f9c7f30ca51f6e3ed90829d13010474746ab85ba1aaa437c19f060a026a38ac49d1c7917f60e68f388bf317f42fc87148fb74ab43ed886e9cc317242734e479bb22f4c01a8bf49bb300c40178c9a9107220c8124a6394c629841d64dbb98461f063e08e0099cf00e49784cd1862a3f22651c03f027130f63ea88690b552c5e25485aa961f20cc23b4b0b88d2177411a49f7839240a24e8c19f034632223cbc0330f5620c404d847508e6066c3cb44099c4210224e5c5d90e761e224c6c143091d226e42a88910ce521b62898156909304ec0fd48178e8e2272300c735242d105e895809c821b0dfc024810c86c706ec3a386d6854f019493942a180a64082126d0af032d08ae189822a848f141427c422b854e0a841d6410d88ea11cc2fa84fb1e650426289808680c7091c086810900c6159411584171a76068c28d85f50c0108ae019822b1979091e0318109021a0d8c02e80db00660cbc40b8849174a34ec12681a3048d212601984cd131e456c427884d10a21eac4188de90f4a39cc23a8b77153e46d240bcb59192a3a2465e436381b60cbc20b84c1174a32f4126824703421d1c1b18d00882f00cc115c98f22b60b3442787ab0136066c115410d80c630c40868c4b082e39cc3d5884f18de3b8c8488c728f8b11d423987978bea13ec7c9441780c630c40848033168a043462581a3029639cc28d87ad0bea1e943e3807b0f96094c62982ef023d0436637806318620424260803305e61d1c0e187c50bea146c0d085db113a30fa084c06301b631e406d8dbd01b633241978109176a105c06d87ab1ce615946a34109999213345878b0b006627dc3ca8247059a460465181090b8215c408642bb8206065a126c03308da02748a987ad05761b7c04e87ad0f4a1ea4049824c848f00cc23682468f2b00cc7b4884e84a30f748f5424d9dbe014c8a783bd0216092c12642478a36226c04d87ad0f4a1ea436f809300a64114811810b04a21e52086c10d08e50426029803308da024c41c88310f4e3d84811914f048e04243cb410d80a6066c019846d012613ec089810d0b1e408c4e884b10f460bfc00a823705891e560a7824c8e9b20c408984728e1b15c40e183dd0d0a065c39a87450042040c77882c884eb019424d808d0e1a156a031c06300663ac413a86018c760b7461745e78bae4912232c1d118790df625b859486cf132c63b427580c6036c13a89f71b7909d606d8c78849b09d42f3860082b70904165412b89a23e5a05ac2430276401a031c0b5049a018c019812b02b60d9c0cd81b1013634043d48853212236d21b3c15b059a11b4232889b0a360d6e27d85f50701056e0e483668257036c0198dbd099a07241b08d0f033e026c3d59139109e1cfc8bc85c91ba5018e12680b5007a0b3406d812b1b7a2bc457a8d3b037603940b2845d046a0df40ad835b0626018a0adc0e50376059422e8235007a0d0c9308063854a018c2a2815a86fb059401e8f350a8a023a095c37d0255166e189926086fb00cc0cd8816825704ac1b3c2cd04574a6c01984750bea1f12095c03d059a036c0198b11161a351c0dd80e502ca117411582350b8245e4427883108e613ec0ad812b054a0084931422b81ca059422e822b06aa0734436424d859a041c06d824d016a3d8c62542098bea057e7308474816b02d41b38209174a057c2cd851b208a17d41be459b8336067c7808d0082bf35a40af8465833e166a104c84904121e521b3c0b5059a041c06d824d98f218ec1268c7f0a3509360cf8464841313340198205230205f610482111f2d057e4c6851a82b337a458b40b5859a00cc05a824506fe05646258d3b16ee2a7c54d84cd1ec21eac418809b08ea066c2fa836682b30dfc16680db037644fc3a38245059a00cc5da8b0b161e36f463c8367099a17d484f8f60816b00cc0ac815f02fa11d428d883310a202d48ad8d3a816b20e43d3882f1bd2) (ReplayFast.packedGroup 6 0xcdc10984e68b7702fc1cd839f1412280426687d7017637a442684e7127216ea3ebca01039e1f5a49cc3e103ed240e85683728fd3137c4818ddc84371fa410d49039d7a033a475c2cd0c351ed6173861b86da0dac89640bf817e01fc197861b0076017c747461b85ca0ae205fc2e500fe0cbc05f82b885ef124c87e40bf83ce0e441ce807f065e0bdc15780bf06da0e7c1b78085151a2b7c55389e505a20a540358023008605e4529814b12750bde022807f065e0e741c8836d06d20bdc176c2b704d1056605584b11e1502fe03f832f02b20b9405f805f05730e741cd836d06d60b0c1648641065909ce4fe8295158102fe0ac836d06d6381c16180bf01d906d630a8dda81ef1b3c35f836d06d20bb402282b90c2609c203fcacd01ee2a74481807e82b3011c747407f80fe2902040c517232d01fe26681b504e6073c0cf923900fe020424881590f6a39cc83689d51cee27920acc2cd06da0dac0ca806502b20b0c74482ff154e02ec6f5906c82b30b341b6836b0062026c3d481590585020626681b504e6073c0cf834f24720e6c1cf817b03ee0264031808101ce279424b88ee869f213c892884c81033b8c7a3909115b101fe1cd839f04e605ec0fb81b5033e073c266809f0f521eac6f48de510a6213c05b8007030215743da807f09c6018c2e08f471ea22b6203fc1b504e6067c04f87b5099a073c3d48de9016e000402880090f5a20cc42991270fe20e6c1cf817b03ee3a3c0208e8f00fe0204475834d11ed01fe36786bf1d1e00fc30d849106d201fc47688f5069e23a203fc6cf0d7e3a3c01f861b09220da403f896b12d2258c1a7c253143101fe747807f007e00f4248834f127228645128adb13e2297a512c705160d28663828ab493e317fc84d811504b51ed613981cf036a067c3d48de5099a37a405b80070302157402887ab109e214c91c839b073e05ec0fb809901ce27c484084cd09c6018c47784970f692816266838b0336027c3d48de9016e0734502427394fa09cc0da838b033628643d48de90c420dac1b78053247240b40e681990aee2c0250cc19b1ce63dac0d889d484e709cc53e8a0586d60dbc12f427387360e7c84881fe836b287c13981b5071629f20dac1b514f9272e0da838a92eb130c82f494b80761782139c273068b0db41b583691e7a072c1788407068a0b0a499c84d238112ae1b6836b095516ee2e085c5114e2862139c39b073e05ec0fb81cf099a0db41b582d904e60b0c1648a2705fe12d431584b701761ef46f48891109a19e4273918b0e9217042dd8a1892071d7c56647d7839a0dac1b78a01140a075c0cc857714310e2e1cd839f06d60dbc0c890af07151d7e1b6836b05ba44b237dc2d703291b2e17f8eaa8d73124c03141958552328a07bca9d01ee06549288b008bdf1cfc1ec41958d9603dc56686b91bea0db41b7806b0046013c37d875f0ad606544f28a0f14a61ed473981a3029617bc3d784cb0fce2b8410c831d254106566fa836d06de01ac011804f0fae06543fec0db143d06566fa8a2513f6298416b81948ebf27c456c8a5d14321d7c0ca82ef160d1bee6fa8a388d731b2c07b8acd0df62b64507806b21022b642b5806b0f6a0db46fa89e506d6411c537819f1ed61eac42784e309961ae457047b58d9e0e742e085c915c614a47cd90888df70dac1b686fb0f6a1ae43fe489b89823f423fec36d0ffa334458347fd80d61b3c1ce90888df70db41b587d7144a004437d47d786da33423dacdf51472036a3afc9f106f22862365c611159903de566839b073e16643af81fb01ee035c57240f787360e7c2cc81fb1bea0db41b78a7d01ee1ed40358025004503de0e883050b321b2c1cd8ae501ee394418e83450ec2289c0088a250fae272c51547d78e9625d2182c19f060a3daa3dac86f13991d7e566836d1dcd1bee51386b9863a3aaa310c39d07360e441cf88368bdf00bc3da45e186da0dbc7c44533836e0c32240c05f1d110ec61d88e270c410f860dc830c871b0144011430d8ae20e2a0f3c1cb0e8e0bf41c6408785aa43c403bcde12049004603b801100d6136431684cb0e0a14a42e78491091e464c272861f0e92226a03bc01100ee19bc18681e71bea2cc42658c1d0b8a0f8442688450a263e4c2408bdf03a2158c2d580871da11206316846d10ee2f8a186c66f03ce19bc6fa848109fe213c3d590f1170e01ac26c86470a2607243eb82eb10ba0c3493b848b0a82123a27fd18b175912061bc8fc31f2611048e0884f0f563dac878819f19b629bc35c44418b8a3692002c005001644ea1f0d18b22fe124c60543798926036a008c0111d8d079e025806b09b2079a0f6c0fb07c24b7a008c011182d03de0f68ae4802301ac6fa8011233e03dc382401180d6136403b866f0022012c0f3c517092e120424591f11f62381401183a10df63942008c0770022067c7d64011804e18b404d87a91bca0de46da801103cd0de62898fc30c5a191c33781b3208e0de41b584350bb220246da869f0c2e25844ad874b0bc2368a008c46d002240fc67943799f86041c0bd81b3208e16441b5872910123a3416a844081ef124407b8d9c80ef01dc035919f00ee136424b89030a5601ac24586470cde12ec2878f2722e617ac7d88e05067b18541d08e510dd207be0b881fa83db0d24728411f8b2614cc2ca407d8bde))) (q (q (ReplayFast.packedGroup 6 0x7442f24a19853a35c40e081c7036e34848468ca093f7011c4ee410b8052042a374c29d1ae20dd4374880f812235ea374c9fb0926357c14e8d712316348428ac50f22dd0a7614e8d530dd214546298d691bea2e1c5128d7701ae2fe41bc893b1abd14566b485150162203c50c4a6180ca297e2f5848a901f3d346af856b101e1ba250cc51517f215ac058829d1aa61ba40318d5f101f3d1c2e78ecb01ce087c7a845159ad23b146508515053a354c37480e1170e00a40718d21029635a41ba902321aa3e5c3d285c9039a21446bd917f104635e2274c3070c8235e214ecc69144a0cbc14e805100a6203c629429d944a35dc2b5829d17f20cbc374858514be137406a80851a42357c274910d109e2144761862b1caa1e9450c9021194214747364a5f80e235a42b5829d17f20cbc37483750b0a314c07681c10ba6297c2c784e521f613ec4278307106235e48dd84db0c8244346af4a5f9ad2145651284911e9a357c8cb8ddb0a2a3ddc8fe4a339d9e2fe2274c32f144a0dd46b480851abe13942748a18853b28cc63441d583a602e405d8335076e016c0ea829c9467289404c832f0dd201c45198d5f14a702140744a3380e2026419786e924a203a2512c63b0b0a282626a856b097128162bb925a93bb0bf47c147df8086405a374c9dd17f21f7c6bc85850dd2357c0198d691e9a28246708a2520da02740cd819f059a34845028e6301b61d1c6bb4a259ad21ba46af8f4d0fbe35e43d5884f22fd28262b5911714111ba626a8a090096161428b84830ad612e44f886e90b0a3df45044a198b0a12448cf91fd002e01bc7d8847e9413282416689dd17f2328401787df1af235a449d8d5f212234645c34a09994224ec6af9091170e28242498d689413357c2b589dd17f200bc3ef8d791ad2281406d80631aee13746ff4a059aa62fe41ba917f1e3a213c1698f331aed22863d48de910ce22824fdc37509c927c631d86430c2927762c289698396481a4b1c3750b0a02ec05b830700a6354c82f8b869277467c00b906686bb136c1ae49298c823d523efc56b09b6161476144e98ad635a41ba84e70b8217247508d7a86eb0dd462984cd1ad10dd6274806b06ea35a42658d790fbe2e1c4948bf91682203a3efc58504ca357c3ef8499238524a66b4806b1aee24a4407c085101d24a60358379101f467c6af47dfa4d23e2c7a2437586ea13a66b884c91ad10dd66b48585099613a46bc41a586ea06943ef880e86ef0ed408a837692231d9448c45f38c6e17ca481c549227923b625d90f491cb033421b80ca91b7130439d8ef291af13647a544f789ee04fc08248bd808a43b243fc5d924690e3602988bc849f0654520838d099a0e741cd8391073e20dc029824f0f5237a446180b8849f01fc7b5819b049d0e362488dcd00fd0656520807f017e0d4443f836d06d60654553838d21f6235617f82d905850e360288e89146506568ad884d1bd2133403f80bf06a20e3416b889f032a0bfc75d89e4871b0e34461c2ff113f0db41b582d705850e36026915b109a37a4266836d06de0e3405c487f806202fc16a898f1481203603584d9091519fe0de81691ffd16ee3ea81808b63133475d44e98c6a43d2240c7470671031617c80c488cf124c8bf90c910cd103e14a8e0286e70db41b7921085d706bc18642738c6a130487a42659bea0212127c36b06d21174175840683130dac1b482f10311037e06f84bf1e5d085685b809f14a2066c6fd42138ebe2c320c4c45d080d048617f8e4c818b0dac1b487470386103a05fc7b5161901fe1ce839b07220e7c03f832f017e1ed42dd8085018a2a8c56f848101de27ec0908e8f009a012c55f82af14c605e414a814b11ad048603585ba818b01fc19787b50b76021406281210902473c553412180fe24ec169832f0f6a16ec042836906de048442787ab013e42dc754809d033627544f280250a2e04c2090c0bf00fe0cbc07780c512761ed42dd8085049e45fc27484e508ce132426384a105a60e6c1cf806b220a2b9474782ff004a02748d387b11cde201432983b7066e0cd436c812104e6227c24782650cfe12e42d88a9903f6150410a821303122352132c369121a24a41b9826510fe203244fc3690d061a344868903125d09ce035889f0915093e05f807f065e03bc49d82d30f6a16ec042849100d6441426c848b1d1e0bfc30f8025013a1ec44028891066a07cc49c812184e6013457040c580fe16ec05f832f018a3bf403f832f0f6a16ec0428120818b01fc19787b50b760214062812189022b6a062c07f12760bfc7018295243a1ec41698805066e1eac4278e6f048a0cbc3da85bb010a02fc1b6836901de27744f2832704e647041278213042a083447688db11ca230c48880c502410bb6197839d07220db41b482cd05a2282c02682ec927702fc50f493986da0dac7f145bb817e01fc1b6836b0b760bfc49c8a01060e3aac5134939948216ec17f87b500fe0db41b5830712720b4c7558a67154a18ac25884b71276027489b8001140a2a0a49dc4cd06de1ec43d58e6f109e194c32a915b09ce1ca42e0858d0a1e2b8424985ff13fa22bc560493986da0dac7558b208faf213c42687ab1bd239022ddca9d00fe0cbc15c82cd0b76290426687d71c8202ec3d887ab100a213c19b820d09cd1f5e3db87bd1bd21eac402884d013e) (ReplayFast.packedGroup 6 0x11aa774c0ef04ca03aa773c2cf015d3b962ff8d94953b133454e4ed1810a3612763c03b1f053b1601d8e789d7b12f42414ea189263d722e6c70f0b46109c2e64e8d896a3a72744c02105953a062b8858c9cdb12b47b44159808a0562734c06f09ae425a3b8c77112bd0df6258837c9c9b0b5c76a4e439662124c60b47839a46122426b8284849b1bf437f8782832309340c8427f81b62ed213dc27f04f539062488f609c7b01940b98f5e9c6b158c14e4205804e0812441c88322fd38b639d8fde8257075c0954e279bd640b270dc0331fe640b2709c01b1f1d034e01d80d30155383e0eb8a32862f0c5c783427b84f6008a0acc2e102b11c8639087588dd317fc3744dfd84fa0cb26fdc04d047a3d9416b896f0962190c3048e670da21bcc1384defa5a24abc0824de389be37f26f0c5dd1bbb1cec2c84dd98b9e15ac29487051ea2464c6e6c06d03f901de03b809e9b7712c486e4d7b8c760b1a6bcc02b00e9113635d844c9aef4bcc6a34d7183ae073c68442af87420e4c1574d6985d24362562c1d9158907160e283009abf190447642819d66411c0d98a19050134860cf8d209aa700cc4374933a27624ca690c8530f52462268ccfed1bc645da670c8832381328e0b98ffc994317fc0434c69a06e3e12374c2d50dd113d628883d8833300840cc410f801e043a195c32b1bb913ce27a84f3032d314e00f8e251d552fe613b83311c352e661b483c107592e1e1f3884296a73b8c864902c9683011c17490171c0e07040764b2185b6436258dd02d2192462a589c06b220a41c40774b0f80821264032808c960f0a540574ae38bfe02ba3f1c1d10fc5203e3b6880e902b00bc40a4ae186e6424a0b7c70902dd235e7e188d695bf134c7074ab98ba62ae211fc607047d06260df8188958703ec70940f79c1a03da1bbc6e106ed091e2bc8246952700cc6ec43c383d60f0a4fdc64113f5092603f8a92806b00d41244ac1837649c255fc4cf23a52af625b908693771c8425c499d933a48ec4dd47e58fca41b20efc1df01ba2b9255dc04720cd2ae62b5910a956f126c71e4ab5899a014c8659180910f221c887890e8fc7420c2e2819d02961f8a553c4ad1f0d17ce015829500f108fe11f86250be506ae34e873b1fca06aa552c4c3154707047644a9d89ca431c8114a9981fa1822546c02d0f4a20cc7d1914e9507124c6734a6f8c5a42748124a678d1e37bc78b4a63887e3a02283c50708f928ce2699094944b1a0c7024a1980da03fc24481430be127ee16c927a93ef00647c849df85be3c224e1c031013926b671a8bf492c710c41644817886e0cb2407c7650ed626b21ddc41b07751ba60198b0f01411a2e0198fa508ed19d690480b8815f02bc6b445bd80de01f22c2d0530f6d15ee1668f3289d3116411a43758d160a1c03e430185ca16f20f6c57b03d90a760178f951c8620520eac1a31c5a39ca0d5c73b1ff502be14e8d710cea34843748bf903562e1c1808ce123c2034c62981d70b0a00ec0db80af059a03846a98375156e2aec8c58855109a20146f481d512c613a49278d788dd306ac5c3830119c24a4c650829d1ae219d46908f471abe0dd4374826518a6075c0d1834f23151ba60d58b871e8e357c01986751a420c0467085710b0a1d1c374884f0f56026c739819b1cd23282374c29d1ae219d48c58d208ceb06ac5c38f471abe0c046708571053a35c41ba8585157a2ae479885db035e2fe42c9858f0e52144428286750f621eac737884f1dd235e43748d770e76203a374c3510c5a3b946a946758bb616147a38d5f1e622fe40198565102e354c8d68d7686030c045fc81ab170e19d469081730bb61ba40d08ca1007a144c33f916f070609d2374c6751a4206ac5c38f471abe0c045fc829d1ae2158c83687a91bca214c62980d90dae32847ca81cd15c91b5e70a81bd0cfe0fec36b467586022fe40d58b871e8e357c019829d1ae2158c0e880f5113203c44fb8ca086030c046bb81ab170e179601d89dc860306ac5c38585060234840df901886030a746b883010c8e0a746b88563012e06ac5c383750b0a1f548418ca11f3e357c23682650fd6314c315918b109a37a480482ff203506ae14e8d7106ea1614374884f109a1f546f485e50356348433a8ce1060a420c8348bf91942314c4ef90651abd19d60d58d210dd2213c3d58a331ce60d8465041ab8bca35dc374884d1bd2213c3d58375138633840d58c5300a602e417f8a33004e02747b582cd033619d20d5c1ab03be2fe4013809d235a0b346a983dd01ba47224e1c5e50dd221346f4829d1ae2270c5fc917718a603544ef8f2b1abd277e308808493871ba442787ab0b0a2af455c8027013a3dac40a82cd033632842ed85130cfe1b5c58992148bcb1ba442787ab0bca2fe401389df1a42270c670881506c632824e1c9df1a421ba442787ab0bca2fe47b5819b0b0a176c2b88f571abe124c4e149df8dd2213c3d585e517f20a746b88585060a39cc6708ca10cc3144c93745e593f6357c249802d0dd2213c418847309f621346f487d5053a35c450c85e51a42176c2c890e10e7633848bb8d7b18a6170c06a91710cc2248a2f2c6e9109e1f5450c89fb1abe124c016883108e613ec23a846d053a35c41ba8585156e2aec2e285e519c215c458d45e58dbe2134422884f0faa158c956908313be)) (q (ReplayFast.packedGroup 6 0x33ec264897719e919b60d181a119ae00bc0cd832f01ae0b64441866d0e7e22fc45b845d0bb60c6c0318c3b118713340298a9d22b605144268af7045d22fe22e88b7117e03743c948bf80c62dc461d466d910622dc336888d00c633da45dc71319b519b645f8cf919f622ec2ed8f750ad601a466d866d18760bfc8a448bf81b634542658ccf1e1922ee22e868514e233e467d91cb1e1a1444282917f1eea213466d8de907be1b4432187c905fe0c5475d8c3a9107117426082f30e8e4a940d590b90d0a38944448e2b110622de2498cf69107220c8bf884f0f2e33d467e85db0b861d2c458c9bf13821dcc4d748898d3243e2441ccfb1a1a345c3cb84c91e0122061cb839303fd21f6249802d215121d6120831f2495218e2e387e0908f10b40ff467b8e963d2433d84a90c3e169c2908d22906f15ac91f4807899a3d02401c2f51cf11ffe00090ca8ffb0b4c8128881111237a43d98df7000246b23e6c1b30ae23acc56181fe8f870b4414a920a8ebf3f4c79446fb899a124c8ac46e783b245dc2b1928e8ceb21d48bb42b784fa19d415b45bba2ee07642b180f30b761eda367ce0510191436169850d1a8d186e32283df13bd143616782cd1916143430780ae8a1b34cc0578ea307a2186c31d85f5154234ec8d983df19ae4754286906d0a361ea42498de516ee22bc84880f1117e350a286ccd703423254098c0fd009207241bf850d02611b2e26883070e9619ea343c8e503f519d61c9832c8c4f01bc313848a8c270ba492540d3898a0ba40694005860e22044448e6f000a211c403885515be0cdc3b791c08a7b17d429e429780ca126c6f6428fa3ce43ec2728a9d051e0a5c4268de9016e108c09a87fe8bab18d434c8b088b9b0b5475444aba266032a054c04501510e763b385cc86ef0f2c71c4373a56e24f20a9c3770f9a054a1b6c5750b690dae37383c5070909be0e5901484d700640c94213899a132c5e540d7832a2b6c06b82131599079e100822c831318b4269884a81af2bc4566807f06a2035c0c4826a81af2b3413780d70c2209bc566807f06a206d407b89cd03ce282c54182cd225d079e56681e704df2b3403f8351036a062450089cd00a6124c3e090fb1186282a0c4c07f03122b320dacacd06da0dac13782db036909be566826f017e287c1a886ca84df065456d41c5929628520cacf47159a06540e28315100601fa0e2c1c5013212ac05f8afb111e09ba0cacacd0d9606540d6845d05b23be2127cdeb0719065656686cb038a2bc4127819506d20dbc4b2837314fa02fc0d08a2f14a224ec878925514b90dce4ec81a113a9065656681c5049e0dcc0ca809b0f5237a424880bf0c8e1b3c35f839d07360e441cf8a7d148220dc30a84cd00a6214c05b8b01039a175c3828f51002e12bc23f45498baa3a4a2a2c19f039e237a1b9c027006227821a2c5490a8a1e320e2c345038a28521a6c74b18790716023894b06e606244f48a3d0492272c53a834d038a295a1a6d06b1c821f0a1a2c6fb00fd09ae2558a2683cf0c5444f413985a202ba07bc1e701ee04e41668f090d45079e47580f682730d1409c80af01ee02fc16a8a1e836b47dc82f41398ebe03dc16686cf0d7e0db41b583690272184c0da826a827303dc166836d06d604e207bc0bf0d0e03dc6fa867503ce2bc43088a390ffa283c7bf89e481af035c06e826f802209220f3c0f703ce1b1424b880c8273013409c4215916e3aa209cc139036b0d0c16140f795e219d4343807f017e08540da826f01c603dc51c8adb19ce02ba137c1b5042a1a1c7958a1e836b218c33a80bf0d0e21f40da826f0bea220a137cfa914160134137834d236106d605f864700fe1b3c35f8491143e038c07b81b490fb093c0574863842a19d42658687073a0e6c1c8836d073e0dac43189c30f5237a4520883711aa3aea431c07f0d0e1bee7088a1e842b19d4343886310fa085450f8195092229040188041017e0db41b5809d0f621ea47378de9204a17d479284b11d1e014455682ff0595085602080bf0df606541278491042a1ec473790250bea22c237dc6fb141521f6431868715b602fc03f8351143d218e798807e8ceb079c58a45a5860e134c33a441b8926479a002c4cb0c5a220442388a51112201c6f4830715be37dc05d8337076e106c00285a50f221c5c45d4603899618b44528de9060e2b7c6fb80bb066e0edc387841b000a16943c888ba8bc7471c2f1887d10c6180a343c1e7017e191c35141e78d0e079c58684ab17f21a1c1ce839106da0dac15b8acd13ea2bc403f8f0b01aa290402984cd1e5e3c1c7794f2f86d23b32785c36b02b21b3c35f8f070c2a02bc47e85ff1f522b6a5fcc94b0d0d1b2e03f8af08d0f24e45208af117f2287c1b6836b0d96456c2488eab0d061a1c8f646cb86da0dac36587d697f3287c05f8af112723c2c1b6836b13ea29040b3805317f21ea2795ca3903293c2e2558acc84df01341374f0992720ae2783cb070c413bce36586749c97133433a4bf99bd21b2c556421580fe0da41b790f104291f4e3d8895d1cde13ec3e9865694cb124c0168053099a139487d8a9d23ce213413b83bd1bd22fe405b87f51027108c09a8812949b124c54e412580a604924aec0331c9611da3b8c9590ee225724f8c9f1058d292e525819f03422932525ca4b034629921a3c42b068e) (q (ReplayFast.packedGroup 6 0x30862e485c518413ade31d82e7185d0d360dc834c9d5f18d47da4e9789863b62749c5c912453a3e0428c7894fb130c53e4e898b9217146e54e79975a3d1c6d24e6ba1ae1632727d2010be5390e42788310f89373e2e485c51b9d13d63a084f48f8b1d1c17e89dd039600943e24e4185b20f748f14e3ba0be33ba713cecf19ed387661b826519b512ae02f84aa9c3318445a4412b829604aa708c019216137b67678d1087e70fcc7554267893a01041334dd989b641ca6acc2dd11b50f7e1ef82c88fe7136c76142678a2e05b4735808f13ee099c097432387ae0c8c163472f87ae0c9416f8ed48b1f0fbc766435d8d360d72253d1b922d21cbc4a0858e84af0c1c87d40138026129c3f982569a4707644b64d179bd23eda125c2f11c263e0a03cc02b109e213442888310f4a11d423980790496042a68ac043038e41824e6d049139934362b590da851f014c266802b051d33e68f384cd05163a5c94c4ced850a3342470c0e711c10d7e1af8f488de71bcc1e0838499cf143405e4c8b8dde3c125fcc1c721b215c45fc4c8385ca381a62dcd81187b021462d4bf981f6010c0c98ac303fe3d9c7cc476d8ed21db449844038806450a5e5d13b0f512dc68648e0e962b068c2e28a84961b430c528475d9e2e26ec3ae496592ca1e3257bc06509ae126c2444abd87ba06b480882ca95432c1c6c747c9858a1f247f5470f8e1e4442541c4610f192a063a9869294ff0b941644a7d839621fa002c62d000a194a2a9c7030aa529e62208d32949b00b452647ff89ca1ffc6564a73a136382c71d4a71810a30223c2c6fd0dfe1e12535c0851b3d12ae25580cc94d310c4751427d84fa49fa40bc27d102d14c625b907c873f0e7c298434d8c760d3248ec1c3123920de1798fe88f07174441b42ed80ca1e0a0cac2ed032925a6019847491ab135c46a48a7898625a2371c5cf114d0dde37183768c4f135c31348a1804e22824d8c4d71361271e4e38e1c8e1b0bac3864531872e14c252ec4b1157906ae26081aa85db0b4c1764a5189963982520c0311ee9004610180108ac3133c2b04a3d810a03b236ec1d919ad04de09b86dc94733b241b54a318062105a517d2a904d9289e2018a72944710ec70c4a0185e23e0a4f0c3971c9d220e25d850f23051cce2b8889a833318ec1ee82e703320b221a6c3dd05ce447a0afc883183a288c50f85f50c1e1ccc30d91d505f230345ec8037069a309446d8c27182e170c0af84911c86149c4f0434d8c1e181c8b28a230c1a287c79084c111063074399861b17b2133c8eb8be3128216340ab8f0d0b82309c1a68bf09107288c50f860f0c0e186c8ea84c122ca14141ec47339446183c6068a1f0bea051c598802d11062fc45008c1714f61ccc60e4a0b8c0e18343079155035128060a3860f1c8630324fac5c902bd220e0b480491446287c1bf81bb025203f444147338a261304284873307b10dbe1b7810323a9138626484e089f3005c00c852709f212cc24445538dfa154a4f4cc5d00c6319a2d2c3a10ea618a20cbce89032d061e16985a5060e00040c349e5864a19041eb82ca912f389c739477d847a0b7c912406180c24bb236ec3b502221b7444b43778efa0dda4f0c4d72235054e09b815293bf143c2c849d99fea027a4ead031091d273679180d08d1f320c0d08beb033a2f7a0d2c1110dba0692143c68f050e1a4a333c4bd0c1e199a4e5d0731df5151e3c285470f111116381844493871c4c7e080849383377c6ec49bf806646b24d7c2f91d711c762b7871d0b29105e26684169107186c8ea431b8a1e3c320d0c31b0342220c5b3491d8bba48d2441c1a11106340246ac49b0c4a47b2441c883034606842b28cd69107068c0d08cd7005e041c0cd8883123a235404289af05a646b43d887ad0f5630fc7378833109e13340329091093626542738d09015e22bc2e184f71a26122425684b310fd26be0d088831a1d25de895921c91ab068446a49658d021e1a4a5c4c90b86243e89591ac9107066c0d081a319ae220c46acf4719ed220e3a38647017e13040178883092229fc2ed91610b2618dc25991ed0c4a17ac1738fee8f3b37a4316879d001637da274c90f02c213a218dc31b1ab1230e8b092150a0a180245fc2ff116f0b7c75b43398e8e143c19c48078c760b9c91644878e061c0424347939dde3e9a336d1ad1bd637da18dc1a30342335c336850f1e1a1d1c394819b1eae15bc2b6856b100e12ec017879306360b3c16980bf1502399c671431b834200bc403819b0346335c3368f570ad6143c78687290e8e1e4c2b7856d0976035c18d8cf114da0b547338cd88f273c742648eaf1a150c6e2ed845d1186143c786874722de3d5c2b7856d09760b3418d8a311882399c16a8c368637117406e831b0f25201e33684910976068c0d08cd703363d5c28785db1e4e12cc23e859122e6005c3a3874514be1852336c1a1116e19b40d181a119ae00bc0cd880719ee220e32380bf254a1d1c26085db0672164c27d9153059a3e9c65684c914f233b47dd82cf19bd1e5e42782cd0f2d201e0d181a119ae176c33680710132068401781a319ae220c074819b100e22fc5358a6919d230e42668f411062299423a48bf805e06841698cf918821bec8dd81131539201e0388099110603a404e87ab100e30fa441c08519d233e41698f7f1e3a) (ReplayFast.packedGroup 6 0x170434380ee8ddf132432380bf11b61e4c0488db08d0f087c8b046198992169c2608de30ada15bc32380bf1f8618d430c857d859a0b3c2be8d828c3300ac78e43418c8e02fc2fa907506820a546c145a7899200ac31a8c7f09923a822bed075185d0f062ea8fc304e613046f1856f0ada2a841e084698c8e02fc6d28405a0ea220a1e0c27306cb124c0158d8f243a0b3c3928fcd0f62454c0a280090fe213ec12a8371022a450c66243419f8e3f2a195c84f0f564622191c46906c90afe4fd8cf682df14842d3416b892e23ea066c34101a603341a08df509be191c7e1816b200e09cc19583c100660afc05f8cdd1ace03d4079816f19390afe13980cd1b6a0cac0b58323059e0d0413990071f8603346fa84df15e234040e8816f057d0c8e195834111363d1c2ae8273200e05ac10180cd1bea18d46758d8703a210141668c2f064e4b8c3e483230dde1bc40fd889923b232a2202c16b0682401c0668df519d609cc6c381d106562b3444d855d1f86137c44a816f19510f067a380cd1b3905be44d856d09362354153816d0c4e2b2c15883c102de15f47ff432b819a305a0b5c341019a400c69d40cd815e0d040698647017e0d0402f8df509be18647e1816b019a080c34390910936235476d86270a42149c2958709243a0b3c3d887a90f5e1eac40288450fce213c3ed819f161e2b2c1958dcb0b921012195c5110c6a1a5c43c85d903f60caa3edcdf52122017c24d8edb0a421c2490e87ab109e462c684470999de363c8c484c920f51a1e0b580cd00e24244343921d0f56213c8c58e788d0f0d0402f861902d6033424d8edb0a4200c46fa868709921714384809b0f5221149568cee8e1301c40d0819f1e8e329a343d0911e8e3602066d09102d60d047e186190c8e02fc02f8df509be1f6c90e82cf0f56213c24d88d51db6189c293852b019a335c6a184c915961444343832b039a07ec79c8393192a0ac4153432b80be37d43f4832b209a4154384855a8d0f170427340cb8d0e032a066c05f0936137c06c8173019a023c17f828b1c05237e79c8ccc8fb70d046fa90031a5105ae84888df06823f0c30c8647017e017c6fa8c1d17c613242e2889b0ade126c46a8edb0c4e250429087db17b20a9c0b582b091bf0d048018bf08c33401c1a0c5e504e60d0463787330c32237c1a08c63982e34046908db491e7135c6ac8f708c33186413988f28c33237c39983410c3217540758df119e6067c60448f3868223cc7a38d5a91e71ccc1a084d71e8e318c6798c091b3600c442987a901420b3416788db1ee235fa46fc3410c3234ea1a0c5e50c32237c1a088f30e66312c26b8065187e46243d487ab108a213c587904f18e52c3e26485c51dc64ab424885211db523ce46f8bc886830d0446fc27311e63bcc39984c10c3218d40fc8f9d1ae217540758f550aba2c3c0cf8d211132237c0e48cc4961f34245878ab70346321a7f5cf1d18ff4a641668c7e961f17145874f9d91e61ccc30c8cd71a861b742b1829d192a17540758ab691e709cc39984c10c3218d40fc8bf1183a2f8c6b885c50baa03ac4798f550afa237c0ce8ab717b13d162ec89c69de709cc7798f45099a1ccc0578d7100623d1c6d28cf701ea067c00390269de701c47794f4589ae413c7a287330c32335c6a18d330dba158c82d829d19293d1630c8f4717d5379e3d5884f231631ca55bc065156d0d061a08c66961f00cc2668a8487cb00f47f5434180ca126c76d852b09ae121c46a8647017e186425e8f4524d2379c37785391f3a2c3c075834107ca0a920eac1d703a9186631a8f4711aa13043a390150d7e03dc30c8662a02b070c26b85db0936235424388c2a023344c4298dca9ee31a6416e83171c4a05226f8c4991f3a3dc43138df087bf0b9c1ef427b84f60ac2803c4c10ae2378a800c60d0da13ff631a8bd699a718d46694ffb85fa48b27fcc2e903b91b760eb86dc9fe709cc6da4fb3805e068c7d9902c9dc30b9c47c4405888e3b821e3c405078d3fae07d80229fd341dc25c4fe1974a2c1c6c44fd3960e300a7c3c5d91f0d3f0631c89409f7b360c0428c5c9f6b070c227822e93b30b4c4ec4fada5c238427d4c4b10a0d05960b28870906b057c41a4fa5898249ba1c4c5050711147e2ec8922826304c414181ed0a3d3e8e8ea8bd785f230ba54cc23d0c364b4454c802286db379c3aa836c979f2f3c0ec8bd69d5f130434b8eae9f3f22fc87d4f238c723c8a7cbc63725f51a562e288450ac6074434a879a9f2318ec17391be9f1341d423d4ddd8bb237727c3c73f13bd33a66c2834d19d1329e6748ca725262e327c2c56b0ba6070c7654f7fa22e2d6a7becda5060a33da4f8c7931bfd0f9616e83e513e13dde259891c8b2f49340d045258ac6165c2928f389c3b4a4c70e43398bb60ce27bac5c3082d3da601882cf082d3d861698f1c9c27384c8304f5f8b8636027aec63d128113a62ed84e89e9b3b246264f4b81062472768c63d1185317e7688c5e837f06fc8314f3d837e0c02799cec916fd3cbe7648c549e5709cc5d64f259d9202ba791c57509713c5e90690fa9e1700fc11e877d255e018478a4f09805a29ea2dfc3ab074a07dc2df4f0589be3b0a780c27318391a562d5862b0d293bee25d8ed89df31f8c5ec434d8ae20d32779cc0d1ddf3d1c5984ecd8ae237fa75cc5f51d6d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2244422855888370554010841a82df1364035874b0992170c426816f157e211417f861f1ca24474247416f89b201ac2e184cf0e9621544268abf1122211430f8f49091e12a40b744439bea360a146c4931cbd076e18384cf0e960174167921d24be1ec43d48293051a20144488de9066e1b2c33c8a3308861be42f4862303b63eba33dc4912531093e1278ea88c8b45dc31ad2290fc118361598fe111fd06a617981a8857706b415d433391fe245419989088bc3385c2eaca691bf90f86491892b0ed624ba194cfc3065104c61f081308ae7124c784441b8d92106a2a4c6ff0d3113d626a8548873f13541cf43df8c8a0f7a19fc4c109e909f619f827c847f15cc11f45a78c0e3e5a12ec51304b91566267867a831b13240c6452f812a1e7220dc6c1170d0ed67e18808873303147f741a5876a06920c4c09503110d1e44f8dfa84e735dc699423f820214ba066c5db019908ce016841a828303ac49140cd82e61562062c0cd018a00fc2f0814083cf126c7a2414189ae031403286b9019a130411f86351f7e3d542b7856d23aa48ba062c273019a18d406280f705f248b2062c0cd0982169c06680c50466135c31a82f9245a079c1cc83470281079e31a81e717ad08ce32380bf0982033411985a78d2e3abc39d8a0a8467175406280cd047e18d45eb87472442183407786f10b4d03160628ffd0199079e306823f0b4d03160668733098208fc31a82f90baa1d1c91080c5245a08cc22784590fb603a40e185db101e3c34461854b0756079a119c0cd018a070c91087470baa0be43068733098208fc26b868504660e941ed8f2112164752119c5db03861d1c26084810b263c841d58fc3090e152c10080e904651f46032849b0fa1119636e8465189122264448c651a62073c67a48898dba311c0e88c3a910f135c03286b90936189c92e477380ca1ae424d877290fb00b401b80331649203e26b8627090e1dca3edcfc309ae113c22c888704463944341904d0a5627523ecc7091b811f265f381a119191d96495892f0eca24b23b9d03121320eb2378c6fd0dfe1bc458f476d925a24ac3b989148ebb2e4c694814b1955045631381148e4b13dc01147099b62124c5dc46f192361db448889168ddf10ec3ae45198a3204b2375c8b1101e26f43b489aa8d731c0c78c46639ebe36622d9cda50b8636c215ac06b0cc62032143c2b5248616cc1434271847a0b8c1384693887610dc34946998dd6388a32fcc2717721ae46d84115856a40c476d40cd819a045432380bf0cbe18d426b82fd1f063fec1378747002e006c66980ed0c261a0c245848f0a6a3c32331c535091d197e2628fd109ae09cc31a869905ea22248a888db1f7e189453346199b1e32ac69487d919dd16e60298b528afb07ac3ab85b889c30ba47d3420988761c6a08ac0af0412305c10480cd0baa1d1c7f082b3022a1384074889b1dc20b3c56382cd11d61e4a270c115127213046f1856d0ade3f0c20244699e3602821b8c06b220a3f140774115841236741048c17019a04541048ba4822b08242ea87331b12340490e87a91bd204542348c6e822b033410485d515ea2bc439984c109ae18d40358de304e615bc08a84912386461c7df894109c1045606682090baa362490e87ad10661e943d887f1059e3f8401c91b71d4e01ec27d8009028a09541b88115228632f2234d1771fe5082610480ae868333648bb8c4c841303341048b3100621ccc26b82090c8e02fc06683410922121c2ea84690afa197c3a38b9b0c320b344f84619892239dc26487330c8e02fc04e87ab109e186434b84e70b862db45a5900d16bd186626b8491090e130431a86190cc51a1e2b7856d0809197e5a28b9316ce0b3c690900d16ee0d8c5ac457d89ae0d0424884870c8e02fc260863523863efc6f1856f101a11a426485990baa00c439980cd0afa198c6178e5b0d0d15f6248918700d6121c32380bf19161386786852b01de032a234c0cd04123caa1e0c8f911fe197c4414341841203342ea83411e5600c426b8647017e13243a38f1d059a0b3c4f189f117190d0631a8f2b006213247f5420989ae0d0432380bf041212442498487181a220c833850f0c16181427c8aca84130f042648733068200ac066820909c211a415980e91fa623ec24b857c88d311a41e046198c1618142d3cf21113515f65e18ac517bd13861a082091f8613046f1856f0ada191c05f8405181908261e08341041211a62cc88f284133f4c0158635180611a416688db184e30bc2e1820888d31324015887d0bea3abc61385c309c232b4727884f10a213ec00487ed0f4a095403d8371022a05148a18bd887830d0478043658e8e1e4a1a0c5d507820d9439984d70682124424984871136191c05f84690afa34648bb87b70f5648746c18e77195515f62b6856f080a33da234c56d0ade101463343418b4e1ccc2348341113511a65218acf00a63f321a0c56d0ade191c05f86350afa15b42b784c900563aa41a08e5d0f523abc2e18de918fa45dc68943658baa0d9426b84c10c6a12e4139856f0ada2c14234436584e62a841b243c18baa135c2608647017e18d47e18de307821864248849323863efc37782cd059e1e4c6c146ef89ae191c05f84c10c6a3f0c2ea83c10c3212448e18fbf0926378c75487ab109e0b9c37746879f861a0c27391051ca2) (ReplayFast.packedGroup 6 0xcce01d8885037e021451e833303f2119447b4333801a22140df8229010a0ccc16687f907ba4abc39f81b91d4a03fc206842b03fd0cce01d8885037e34ec0eb8332884f2b0c94888708667305c1278ba4855f3a94157813d0ff10abe0ff8847055e0cca0dfc03b001a22146e081bf0fd10cce21b8332837f1dac4558427007e02148ca81b708ca07e478181be91571dac0428065093640cc45581b9093601942b892bb154e21fa455cc631a751dae042876b0a29228e03285d911aa135c35c84a6910b22140068dc1114622ac5528c1691570acc30b8fe115c6260a451c099112b294c26748859b821fa44428f31112a305a0f0c2a30bba06bc2b891df25c211540f08e32912b00fc3e8828b030e459c2288dbe910b2b8c7988041182e355c4ae487990ce43248e04865847a407a424cb71238120ae0168699092642148f34229947a3f84159861704511fa60428c6e8fb706748a2478b88da1f6c707476b8c2e2b8c0578d3b05ca3b3c16881d703f225aa399c00d1b391bce01f8ae08de3407c25a807d23d91b561ee840a8d93233446589328d23294c44f460d92ee243c0138b808a2b3ba444f422995c623f2006cabb1e8e08a400680ef24ce1452114c00d20ce143c44184970bb6013428a80e9101a17ac37290510ab608a42c845a59056440228ac2b311fe2c1c5da400d95760032009c6dd03f223da006cf47002600ec0068515184e03bc2ec89230b3f17145f845158076004c00680ef0a2a13242cf8b7d0b8a243c01290668b3f13240138549921e17146a5451f8b8a147a28ac2d3120a01fc24b8515110617647c3873f0bea248c0cd83fd138e171403b8b7a8a2b125c169890500fe13240b380270f62243c73785c10a1e3d4c4418f870e7e4aec2fa83fd138e4094364400d807614549338549166e2ff41688a2d1456125c833924d0a1e220c2ed801700362f9c2fa8563001a30a426b862713ca122c0b086e50ab5154615988fe8a930b4c9338515007615245c5921d0f621ea47378de5249a3d4c4418b6d16be17d42b18fed112a40945a581cd11562ef22a4c2d302ce1ec4737850f11063cdc786454183763a42281c2df132513ae1768022899f17740e1846104223f548b740139b7a004c28a8dc0893310d420543bf809a2a62108c5dd0e7e2a0a09fc0ed1905004e69d8f47002604fc70382e10c1904fe7a3801308de00ec923850f24420acc7f0813f077e438424c893d0422072c4a844998a8225fc2cf85a1130e259c21d8848877f0acc7f08981027f25f429d85510a9e25fc49e898509d61b541df88a310b6140c0a5813f05a22e0a0dfd21f08ca07e44b6413f92fa24f44bc8113014a2542009cf4701de499c306400d899e0a540158013001904ce0a28132801b4094537800d1109028e0518e7d105a0c9c62940a38c8239f41938879003e019c3f492a31d55023605186f30119010616882d317ed00ee6c78dc7007601046da813f1b4a2eb404282f7092631cc057846700a63c5c6e4413f8076010446d8db48077371c01d813f037e04fc6da804100760acc5d680af15420b4401588ff01aa31cc029920b23ce392c6e4849105fe135c3208ddb232e23cc348413f827e36d40208c1d175a0b4c0b387b11cde224424c80e90de11266026849700d6461c40685270a56187c60e82d3047a008c96c8dc9204a07cc2fa82ff1bdd04fe02082b30076372c60e8bad015e2a8470188ff05fe03a4728821f1f0d010601d8f310081037e44f8da48083371c01d8041007e126c3e88e3705160aac24d8dcb1602307463981871b92135c32088d5101e04fc8f640418082126c01d8dcb1b4a2c0460e80af0bbe2b8c6508dc90ed61ca423089c6808300ec06f8db5007601046e3413f8b4a3a2a020c0411b962c145808c1d1d6a019424c8c730a9222bc399813f0fa20a2c15592e1030e372426b864106422a02399cedb091237242568f8d0ff9152675a8c730932019457f8b01160a2c0c02080af1ed248742e087b10f5220144488de900b2372426b86271db63a7c31281730fa2149c29582b108aa1c2c399878b0a92121201dcdc710ca36d44758d43007636945d68085147a124c0168c7319f2227a01dc865007623ac6d2808518e6242c21382e1243e07e46b8896c921736945718617015e0b4417289969213125c47dcddb232e2034479c5eb1f1523ae55d886590ca371a46dcda5183a2eb4042803305a6124c4c78c7290cb307443288da8a87051c3be854309ed114624d873f03ce116c228880e91b70b4c6d28ee91163241416f889f95c62492432cf4701de219460e889b1b9231cc5d68187092e3c9c583489b892e4414367c6cf110521966da8f47183a21946a18c73175a135c26681670f5219046f4910d20d215c468448659e8e219233bc2d31d41109e1668ec6800b0b442ff8004876f0c1c0f941098bb2042213ccd5d09262e1202cc2d30c5a0c1c26987fd030e37dc56f8a33076e19dc13c91c700b2109c7d7480985a61bc23f0ca330fb71efc0c4479d892e461a3b5c03305a627e48d647338932271a378c2df12091b2e15982e512f10dde3b5897b06ee2612364cd49176e34443f18cca8d3300b434c421b8b92073c10d8a508d8300cc586469989264a6234bc4c10e8e0bcc5848fe51cd519e6290861f091917a639087590e4612e22acc855109a)) (q (ReplayFast.packedGroup 6 0x59410384e7109e1eac114825d1826284c23082df0e19097616990b6845315c41148cb8840f170417581c305be46cc89183dd0ff212d43218dbb251613cc00e86b90c0104de970888681ff1324273884d1bd2213c3d5890f216e0004648902d1859034625a901e80ef03fc79680ff0112004c006803b09920ebc06880770b8a462c42787ab181a25dc89b8cda80ef01fc23284c91a6e2fac209873f0b82114412e8d3504e61a3c03b40d1875e119426485710932232c46682070b8a462c4278855109a395440280d1095628445068bf518221b2467091150ac204da255c90f222e2a4a068c1b908ca254c482805f09be03440608250840f1194264820689330ebc0dc857108ca132488b8f6707ba391c10385c5121e3f8c60889ad19c1081e3fc80190ae2445c72383dd1d4a06e403f8d37151e2fac209873f09b23c742e0889d092212c425580c1032d0346068896d05fe081a209cbeb12ee346a1d7c0d9118a231c8018a3f075e35946098cfd1b6648742b18bca875f070c2ee873f08c20844412878906d6126207fcec10112004c006803b08ca0ebc03f80eb120a112c0bd857103723d9c75283dd0ff2244c08180ff03fe0e94209843707a63b7442188210c021b4c45986f51259112e0fc888911ed056e0ad8ea4875f132422583af09d635946098cfd18da36cc90e85630a5e1ea2275c1c30bba1cfc23082110f1210d42058fdf06d5112e264844b22ce1142232c2d105a62fd21d7c4c9075e112e6098d65084f16cc4bb43af8ae2070c39f84610422445c21341bf8ac607643f0413181f618cc09841378abe17e2044c7330027004c7478089026e06fc009803b075e2ed221fc1a31efd0ebe249805316a6351a09bc1bf0026022409b41e1a2ee338a09bc1371ba6130c5da84671e96374209bc8951ba502260098e8f007606fc00980bf026e07846e980850112176426183af1d91022601f8ee900ca126c55b80891992351c6118421828a0a762e281d483c3374c2ee803f02e6126c3e8844503c210847988c231a1e158c14e8147199110860ec8d0e875f06dc36e81f912e217146a3415ba3361fe209bc0131ba606fc01d8013017e04dc2288d471ba205462e28848826f374c79885dd099202bc6118039059e487478e87b10f5212444028de902e604dc2288dd0826f0c1c5199009039a056c6874013802604dc26183af03823b2401d81bf002613240a88ae30d322ee20a8c00d026e004c0a84403a2ee33921a2cb6125ba2e220a8c0850566185c571889f130603b478381c10bba45bc23082110e7e130c1a28513138e151c51c8498802702140098c7d026e488400981bf026e00ec042800d02a2171430b8ae30bb226da0a8cf311895004e09b9221002606fc09b8f31098600ec0068d4b0b8a075c8c58849109a37a48ae82ff0c2e2b8c6ea89730c8226c2009c03b010a06fc09b8013001a0542009cf3123c2004a0a8d2210bb23cc426181510b8a075c4b881f9077315c40db887e82a33cc403f84c30c2e2b8c0578a9b05a200144cb8d49014a228a09bc1bf0076021409b83b9084205442018bcc82a300ec0df8137077210840a88b3717e610ae0298b1a82a302140a8442189920b4c019890f1d4210562e28b76877306fc04281371dd2003401d83b9082a2fcc5e685c503ae212447b8c29233622bc44f4415899200cc2a44403977e17142ec8140877306fc04281371dd200ec006815105a622c20a8c5d90b3e050209bc1bf00761324042800d02a204dc52984cf077104de0428c7d026e2f24169803f08c21cfc3c2916722de17740e18e330a26073461887d11e72078461f43b9969619dc5e64151837e05441dc8a530806202459b849308ce014c7cf8c28880722541dcc151037e00ec1dc84c9028e309c1698033013a3d843d48491080640440d08ccc880705cc2ed8445038600fc175857123be4a2497087d08773118439f87850bba1e248b791670422070c01f8173068a38cc29b870b0876450479d92e1027a13aa1c2cde9012a2f8c2b181d9201222bc89d82ff258a30920d2ce3324860e6c52e869282b706bc794822f14c638420a8c1bf007602140068691034a04dc22581c300e205cc215815b120a254c49f896d1cca088c4c581510f920e14376898911be04445ed41518772080c0838fdf02a208243cc85a51335056e0e1842b02e6176c22584c9080610fc227845907d20ffc400859105fe13ec28285111dba1ffc2488445163a3bd4461815b095a1dca201c1730806070c21585db0896025410184c908da38cc1c2872907ea082420a87c911be309a20ac41512aa25842b190df08410e162ed81c31c66399421584c90b2213ec28887ff070a124420583d7248638e406644039fbe144c201413784221cfc8b781c3040605cc28985370c2e2b8c1b58947136a27144ad8137134110ae0ec8d12834b0694215844b85a20b4c5fe442b9d4a06949498173035e05ec10183dd015e10ac4738223082910ae2ff8617184e33344a3811312b910564ab893712aa0ee420a844b103a0f4a213c36b0da90696108873f035e05ec10181732526185c571836b138a251c4ad81a513410ebe51e88a68667109c75941bf837e36f2114c3af123906fe3f48885037e28f401d82291a822eac3cf87b70f56059c4538c1a845322140df8a3d001a08a419984c322e9) (ReplayFast.packedGroup 6 0x265405740139b123cc400940d185be070c2b8904307ba0aec8d9870d0c86089c52e408d8342254a020c57107f23a92009c013008229ac638404180260234130876305a6070c13a8c6f0bb605cc04280d9200a01046588cf31b3617f4651408d94e22f12020c0d9219d004e6de9091012a02c413083e90026285450b8c09182a11b426885db038602345f0856300821ca4786850501a23064183862d06bd03460e185db0936424403284d71db6235431381a50a56104a020d091093601940b98123059a010401f88af047a1f4427b848915ee0342091cc1517c2158c5ea8a1521be0f1c60c822f09ae3b6c3208e650d260a1a046c1c30bb642440098c1509a2302450b8a15093601940b9820302f615c494491df035a048c3948f0d251612b44818771034e1f7440d81731d4a1fe4046822313ed06b60208fad0ff1048e0bd81c30bb630542688bd51812285c0b98203078e08d41f681a70fba206c046c1c302e6176c11781cd02f60f743fc870d1c220b7c14590b522d6185c18183d3134d004e848809502e601c416985db038602340d68123197632c464284d108da02f400985630c921ea20d6c2091979023624d81730bb6070c032857104ba1ca4786928b09620fec65881ad07ba3a943fc91b3032e088c00c808d0eed0fee169844b002509762b881c30bb60b4c0b98cbd04ba00bc1e387a91d2a3a6c1178de90c560fe60e683dd089e02ea1f4c2610ec609d60dd8173070600f42ed851304e9048e0d0812311cd06b60d682d311ba24144738111121a0fe42ed8234878f0f1c1ff83fb127e254c0888988878f25244cc895f02220fe44d141238e560b4c12e81a10f6224dc4ac8953100a1dd44ab83370676088c1f48303077a25344aa842b024508263b182d3034225644af895307fe0f1c4ab82090ede2582227c2ff032d112e8d98ae287db06bc3b1895907da257c3ba876712ae25841118e25253d0fb60d7876325121c6c4b0876f12ae088c1f6929e8857207c3e7871e8827116422783ac877312248f8872484c342441304383870614621d7d28b03410d9e0188718855f13341b34261900e00ea0b2c5e11f9d01de6c585c518be0abc6c2403b801a365403b8abb001a360c042803b001a01dc0b28d891a523ef46cc81d70bb2171410381f912e1081e26183b882cb01dc79e8165007600346cc80771b0636241038261154a00b42648ae32531098626181c104c22e543e08f3284c3130c7a5420789262e4a03bc00d00ee300a0c6c5b9178101de0c6803b00ee00346cc820704c10ae6427884d0f5637a473990f105720c143cf8c3906c230aa15ccb8d16fe2d448c4822916cd0abe0eb8ab484c31cfc08485d904c212ec287849720ce220c81e8f27002e12cc24584890dca14ac242878d08b605e2130cd290b8a08ec108c75d0421081e0c68077007600346cc82071e8e08ee0428d82842332ac69481d518b9081e2ec8d290b8a0502100d1c11cb243c20c6c165001a36648b782110182240c267806b01d105960068d99018208448b78065120504ee16a8a30818312b47bb40a38e021232044c4931e8101de0068d8880271f4c05e400d801a004c6d68013001a00ec03b80890146030409d8d371742488c767804319fa1f8c65c413b8276462c42785c509920b9439f8a7d0bb2157446888d31372264c32687ea82772dcc9108d1b052a0b4436541298bb2129a060c00d002602240518d2f1d9e33cc9108d5b05a2072c91182e5008632c40ce895281470224009800d1b62177439f84610f12130c48e81c105ca020c21a914c811301dc009800d007602240b280ef0146304c28f8bea814700ec006801300ee02240b2820101de1324169890509b201ac57280a3019604ec0a1813d230e12444ec8f6103361a3c01280270062008c09482611701028e01d800d002601dc044816505a6080407788c7099203041b0860d0146391c2e28d351e3a0634248861f1019080610080ef08960b4c48282df055d08065f58b2b08562f0a0b2c0890076132403b8013001a05941038ba11826009c1698200840f45bc10884d900d6240a07fc5dd01fd08063848f1c82cb022403b8013001a00ec074816504022e846098cfd18da49540b342018386177439f84610462325c3c4843b0401059607484c9099e2e846098c6d02ce1ea46f4907f1d49016640288911bd2016207fd16f04221534393407780ee488403b808900761324009800d02ca01fc10384e7109e1f5407f8fc305720ebc5ef8beb210608ec5e943af9f861324273884f0f5601fc169809f0d1e08ee1bf805f007e08f416f877d004608ec73f42b99f8601fc78540c185be4abc75280c1120903fe075844b045203fc5e18beb1092056c60840ff85a603fa114c1b90ae20cca103c07f007e17145f58d37151e2a2c0a3849b08a20b4c0328c911a6a0974017862d0f621ea474a88051122180c623880d230e0a1429585430045059603b816501b21bca0b2c077007602242648013001a059410384e7109a37a41148bc317be402417f8307116e3042114c2d305be24144c985dd044a33f46918c6c840f070c01f85c1040e304c507916f0e7e1184108845100ca05cc3e88547045e240c21a88171d19081e16981c305be186c15c89530342051c65c916f0e7e11842288e3321d6151a0b2c077011200ec2648013001a))) (q (q (ReplayFast.packedGroup 6 0x125c441850f0856013440691870bd639447d8852b20a20e840f7443d899626a21b2cfc309b237fc16e8364886f132c542442b892e1b3a0c9c93b03250816102915a884f00743fc422b9eb608ac7b241ad8c5a014c26680270b9a0b543d887a9082e22446f485c118d1064e06b81ad01ae12ec204850f20ce125c4418f270032005c27c841307fe31ec2fa80271d0e0b546218193186e21bc628441388260ffc6e48053092e419c00b850f09f2006479388831ea6009c25d825d03260f6c36e87b7204e1eac0d090f11949104e44185f520ce006424b8f271ea618b485f82d507fe104c64f8d1f03461fe491c81cf19bd104e0298b1b191e1fe468c8cd6881b068c542440b897614747a18ef10b2904f675287f9062604f2204c0d7092e143c83384f9002e00644418f5309760ffc0c983f887ff419c00b8883092e143c25d81fe87f7143c83384971106176c1e9c4f907a5028e38180a283ff070c2ed855311863d3c52f41938ae206e40b8819321a610cc0ff83ab028618042f5848c87f32fc45f18ef918390fb621a842f0e7a10321e9c6050c16143c25e855321e641d20d6c3e9035a308c1f680e7097607e41e985c10a1e419c24b8883002e006c0269263089a1d841fc869f11ee24bc2d18dc687f31cfc22f8787207a1b94259848a87db070c1e985c10636143c83384971106154c7a7801714be217a1e9c02704ba2a1427381a1109a37a47a98c89198e45dc61941ad85b2097425e81ad004e0ce475b874707a617041f6819b1ed61eac42784e50922143c2a987930b190fb625e85930b2212cc3c98479090d0f4e25e8a850336143c7a9859514961e4a0d6c4bd0c7620dc75b833907a6143c8338497003613e47e483df20ea0bfc5018a29140e286c0d68a2c827b04f40ff43e98ff2006483343db8dba0e321e9cc2117de170c5f943c782de29421d2c1a70d021c2c91b4393980e05bc600408189b201ac24b9187055e03bc023808107710e16173836e86eb12f431c8fe71f110dbe1ba8e051fb50db60628d948247133409142b7809a385c30782e3047a0adc13642b19666004459441eb856207aa1b5c60b0c0a006c27c83df0da108065a38201167d0aee24384bd0c160aea1afc0f30cea350a17cc2dd0c7601343078e1705f2199a190c4970a0d0be61a18f5a83d7125c26a919f0a52175c8fe8487002e01bc7d8862908fe1b1c2578f510b6a07ac3ad8e1f02c23a6215dcff11fd10ac626d82b1092e121a158c4970c4e135c2eb852923fa15f4312816106da179a0c5cd4905b6190418b8e1303163d52157c4d900d614ac29480ca855742046d242a38e2602ba143c7131ab909d672084b71579098e16e8d7a833333dc84083051b4905563da82e70c763e441ee82c900420904121832d24fe0e941c98437033205542578743081219aa130d0591cae28ca030c23d1d4600fc1f3806106de4b847e74235915e0f8c27b41a5931e3c74091c4cb18c1004e0918013034e08d40d286a2846b031411a425d89920aba11ac4c10e76177407b82f9254a473448e8685086a15bc2b68fa70f0e1bf48ea41238026048c35181a701ee05cc2ee849b088a130439d81c31d6e030453091608247048c009422f85a62572091c123034d089e8488da482f7170c0bd422385a6016404e41a588c2019426b86b9007e03dc24d88d515ee38f43e891ed2226149c29592e10d020692104cdeb1465048e07b84d7093647b43408683024506b631a9008834f1aa406286a680b31ec402c87a8834b177c39889650e0e1b441ed843d043e102c131840c8247019424d8edb0e0614ac31384550bbe149c26b848b11aa05cc39889650e0e1c2c368877305620f6c153808f087a0dac10f840a8027201c00940d985a62412009cf470025023626684c9178d004e798808d1b2a023409180d9002609843b181a5088631620d2cbff007e2b3403880b1099a424424d87d11b02198c15582a309ce213c42687ab1bd2069404e90b700023edc6534123811a0364601826500263ef40198261007e2b34848849b0fa2363c15582a30b86069420b40d9811a360c0468c0304ca004c130808d18ba00cc05782d52122105c2e18d8e811b02346d6808d184602341328123017e004c1308e8f007e1f4415182ab0936424406c81a5859a08f4378872f101d061e19088b68247023400982610246303c6b09091030e369a091c08d0246308a0c3c4c90b8625da091c013011a098474790911dce03660198417019b170c6e3408d81b202340098261024605cc5098a0f0ec6424424d8c0b0b86070c2ed827512b225145e988af01a2044427b899f1c560332091c2610026023406c90911816170c30b89ad0245037e017890e81b305cc009808d04c2061c06c9091093638a4632894b005e217461640d9a122069406c8ae101be00944a541a5989e3194018894a830f05cc046801304c2069c01f909109361f4414582ab030e176c0d28ad91b52203c32084d70d263ed20d2c2d30349069e26687632122109c057417b8ab2139a046c08d04ca004c130909102f62f2424d909102e611b42ed8445099a287c60e85c301a2139c427884d0faa0e120d2c5c30a0505ee5718617183a170c091c5db136d023600982610066252c16987632122048c5808b05038609d466282df01a20232091c2d3017a1eb441987b11cde) (ReplayFast.packedGroup 6 0x43641b68c9501fe011445e921f03360d7c66b40ff80da0a3c86c836d192a0cf46a3836d21b2130c2498309031600b42368cd701e60f7c3d0882f204611cc700811301fd0f7e02980951bd21e3c1ed82371f1e35121b6c4c3038243da0d6c1ad06d90e26337807c86fb052c526433d851e035c2b584c30fe60cf21b6c5cf0ad63d447ec8dcd06210cf679f807c851f01b4249806317920cf4036849303260cf4036828f0982014c046802d0926176c2728cad109a13ec6f490e306fa3072151c4c1016d0a3e036836d184a124c5108a1d051e0a8a1becfb717c50db61848c22867b01b4249806306790d9651183d8867b0cf49468c2286a70314612434187861b8c29485af1cd2058219ec06d067a0de45e4433d867a01b41bc83410e2630921a0c06d067a0de42498a21143a0a3c057433d80da0de45e483098c5a132c249917f10aa2244452884d1bd21f040298233149a215c87d8eeb026a0ef418583091021082e0358ae5055e032c24782851f31049626684930bfe3804092882f106637a4428820a811313340168493106620c44288eff01110c8e81085008583223c5f840819eb2135c25d8641047a3b0c2b7856d1e4218247bc406d80da02045c942bb8c76385c702839885634a346c0408180da360c55d8080844b0aec1dc413b8c8e2422040c06d0276020410fc4bb00d619041938e7d1e0a3c440778083034e26c2040d267010108461718398810304ec0368fc309b212ec06b88830856125c1b891051ca220340408225043e17ac1fd905122c104ee55d806d027631741b6926700a6300c6af8211092239dc6c78cab16363464694924d19dd08460138053099a3c7427291e721f60b3416a884d15420bfc6f48251068104ee036813b18b908062fa8882827724ec03682010276035c6ca8d8f1ea60fec69485c5042108060368c028277102406b841280fb06b403e406d80da04ec5cd41a9911e4a341be413b957606a409d4127824e240209dc0d700da04ec10082c106ca08041588f5316722d244e98b3d005e068c5868ab316950b061fd8201856212ec24b850f110624ec79382c1040220348c3852b08563ec42f5833c84032d2459e8b430b8a0802160cb4501ba226a158cb2305620d9459942b1966a191c44782b08277035c036813b07fe0c8c7a984cd092e419c28788831276005c012801b09f2028c1608b5b16f22c545d743239666273c24b90670a1e0dac44142c187be41d209dc06d1ea60b04191849712763c9c09d8353082a39e21a9c02f099a2a1420b81a305aa2dba09dcb57169e2d342e2813a86472cd431682c11ea62c941f48b290162039c2668b27039e24ec59781f911821b6a160c0d707fd0afe49d8bb0850f2c8c1588b34801737a45b0834500163eda0ccc4c321ea37642e7863d12824382036c06d049601b4308819883bf011c500419980da035c55d8c67099a3cfc0cc8d3506463bac6f4884d1cc236cc1038d35098633ec03e8da90fc6345465b41999d9e06620d6c1b70ae2091c26184d50a52173c50282c11c92422c52e41999e7e133403e88891dd637a44268a79238101f626184d50a5215ac2df86e3062212e4729843b13aa07dc1d3807c81ff323c2dd8d1e80db01b40ef838901ae03fc0628dad06a622340358d3313f6066422082bf035a0b54264828686a70c74728888d00d63f0c29492cd03e2420473490490a52457c73483111a1a1d5469983530d1e3dac3d5884f214636c21a9c5cf0a1240e466a86d0857f009c7418e5c835b009c2718e5d109e0b543d58f6b033e22ea07fc1df00da0e2463380ff1a6606b491c819f057d03fe0628dad18ce0d4c26680271d521ea46f48eeb039a1b8c6d28f7522ee197c67b869b01fd0e260d4806c86a70b5415141df80da30340d4d067003624020c9cbc9183a16e45f8406d81ae064c0368c0d1b5e3f0c0d481df04560d4a1bec4d900d610946688eb10b360a144c681fa86af1a742ec869686a7130426c8fc3004e34cc7be8571048e12e431b86391fe225043a0815706fa066c5868db08457130426c856b067e1b8c1888f2309723fc40fa83890eb5077e69980111b5906a606e8d2711ae077c5728463039a38546d28cf71c6a32d205bc73b0d3a06a2036c19301ae303405b8c6706a634cc03684c1035a48e40d1819f196a198467b41ad839a075c3718da480db014c1028b1b09220aac6d28add1b5a005c037806d23fa06b47d8807d045602ba1a9cc6b1a6a0c8c91c81a3033e32dc1b08cfa864707340eb86e31b510c462e791fa816f064c6d780d70326303405b8c670982176c17992a50e8e070c789859303563f9418887d91b4a16cc3228cf68623014c265802722fe2a748fa884d028a0d4c6f49037045902de26583570922319c6d68add016e02bc11e861b01a2498c2228cf70c86476c17f83111d7605843db885d0f56205465a40b78c5a014c2ed84cb004e173416a81ad0f521ecc20b8e951b4a37a42d9872922ee02dc67b81cd0b4216742d181af253e0c8c0c48591086a14e44674357889645fc42787ab1ed60d5c6278a3b01a208f40d09263185a2b042c192da86af45fc4268de9004e132c78e82cd23ce0a2c2d882ff08ba47d41ab85dd0d3d11367ad927d1da5112e5208dac888b070c2ed885f12823c320f7c24310bd064e0c980d724a20d9425d888f20ce)) (q (ReplayFast.packedGroup 6 0x1a6427285ff109a37a40b0805302fb08cc5268eeb21f609dc1de8423061d058623781e90926139442686990bfe021423680d7178228dc61e8c4d1d42192c3cd80d11871055e23781e91b32124c6028c5f15a62b446c885c322f21e54146414188de07a46cc8085005a124c352815709ca0694427884d10a20b343d58de90f4a41b40cd8141111610bc49786f702c2215c8944161810a30f43a58c60828311bc0f4849309ca21346f482cd10a21a642fa8c5f1b2245dc1c68233151a33c40e6828b0ebe3552091c06900da01e42b581230282130c3f98085037905062e7806d00d201e404280891b32048c0d381410b9234a20a9c085150e2a245328c44824715ac06b85d30246136c724815309862ae46ec8f5d0971054e2e9856b00d201b403c8085005a124c0a984fb237620bc6f28513195a078c7a8849f099a07345e08c2b1f2a30e20a9c06d00f201a4529856b0ba6048c26d8e490786080c044846f01ae36542948311034e227c73489210682247c12281611c5623740a9890c8247174c2b58069011201b403c8085005a124c0918cad09ca13ec4278ab90f56055c836819b0b223d445118310811301a40368079010a00b4249846f011203b40be8e09031607a465684fb0bb2438430c41f18d4600ea0c5c06900da01e4042808902fa130c06b856b0ba2062c0f884db104634343a890f51c92050c27885370c7a48143c38a5d085a3c3a0f8c06d00d201e4042808902fa06f606b807c831715ac0be84c30ba2163439b806900da01e4042808901ae13540f88e49139505f6034806d00f2021404480ed0ec600b4249846f02fa07a401d818d195a139434c8ea109f6213c3d5906d03361cfc2c8877f0ef61e0403b864f123224d41dd893080ef34ac03b8d9082fb06a4044806900da01e4042802d0926048c0ab81bd09f646ec936883310a246040c5817d1a5a0c2469541bd8ba206f48b641f189aa15ac29691a3047e464c0fe85b6837b01b4034807902ae0214091826c81131d8c034806d00f20214016849308de035c2ee8089038206f40f4803b195a139434c84fb109a17d4870910b1b7616446f4873703e23c843518ee50c4a4bec5718d5483e328dc564917714d906f62618782811301a40368079005a124c237808903d2355c656408980da01e40348a5322de13ec04481a98a523432044d1bb10662144042849302ae49b40cd8089031745fc6304157810a301c6028309178101e603c80c500d2062a03cc06d00d20314946807903521a642fa8493005a32b427d873b09c2055a0d4c069018a4a3403c806d092606a40de818d03e2062a0c6cc01031a2fa20f8c73b018a00b424984e50f2e06920dec0c50316094c06280790982177439d928b037a30045e88bc103e22f720dec1bd04db066c1364253818a38b40c541bd805a124c2ee873b199e16420d4c069018a4a3403c806d005a124c0de80ef0352333c2ec873b220a01ac26c84c1018a3a0406582af070a375a0dec069018a4a3403c806d0512301c0de8caf0bb6062c260873b075e09b20dec069251a03141448d93180e01e4036802d092606f41298d990b860a346568699059a0d6a144c069018a4a3403c806d005a124c1448d9922fe32b434c884f072613ec2fa87ab017a41b4166819b07010a260628079005a124c66780c500f237740cd8c0304db124c7fa906c84a7177439d8ccf079d09362b584c106221b8c436851306c907c6016849322ee03cc0ec87b70cea1d341e641e9899a132462d41a9818a062e353880680f3132c2648d9280d301e43088068824b1a7439d86650bb219a47f2824d0b1a17b47e040ff95c6195a034c07900d203140d4406980da01e403480ff024a308c6e383051f26343a092c20301ae0de4008818b024a15cc61285f515c60fe418e828903d20ca20c5c18b024a15cc4e18ae2831700441bc802d092611b460f85731dc617fc427884d17f620c46a684730f3613ec1da8be4824b0de460e40ff81fe223c6a34119838613647e184e881ff0de4160406980f2035c0348fc3062a0b5c11e8f651c9a25bc25886430b9e250446183f707b101a603680ff00d201e4092818b084a07c44e8906d0f5a1f1c3d284930a3600b466480af1a1e052c079811904a601ea0c5c125184503fe16c80fe824b00b42498379002230941ae916b13ea309a07fc079084a07d47e180d7039203fc18a8fc309ba47fc14282c50962190c2e788c281ff072418a84dd0ad624047618021003609044e6837b08ae3dcc2c4841080d301e403680d700d203fc0348d4681ff0de45f8407980da0a3c19e807901fe04942498c731c863b8a092d013189503fe14782db00da0a3c19e807901fe43640928c3102960114249823d18e615cc77185f510a209b43d289c8824b03fc092857308de3eaa092c4c3092631d462887c118ee072c70940ff85b60db46254079867a0a3c036849300a603fc17a90d900f22d4c1be8cc480f3133441582f521b2404c64a8ecf2026014c2668095005a124c2368cd7149a1394656884d00f2044c4298d1e81ff0cf4147806d01fe0b6c029849316a643640928045243e062c8358d088317014c2498b5319890496029849316a600b40c5814b054241ac86a87a30b8220c423984fb21c2342c0928cde8317014c2498b53198e049464f40ff851e0b6c147833d0986) (q (ReplayFast.packedGroup 6 0x1fc249917f109a119c337846d186e01f443b8c5080af0cbc042846718f10156249802d099632b427d917f10a21e94427832f010a213434c846700aa0bdc0e084c322f615742b8846d1d0a025c7648c3680ab1b7c27d87ed0faa0cbc04281c1157231d402a917d188101562618a47148a13ec016846d012e21dc2b185610c623cbc14a85f300f6001c02b8055021a30cc27e8113029e1adc0c0841f0309043686c82cd0265034608680d1019601e4197808504222ccc5918b29045228cc3de8de91122213456f918b0e920c445974229839a075c3718b2e837b144c0de4213860e0254265846d22fe095c7428df910aa000402d8891253232b456f85fb0bee471427688268423032c03c832f010a043406884cb08da024c019821105a618b47b091ad121e12443d887a9100a22446f4913b114a1574109830700b228cc19b820d13b5084e2658b3d0b9217145a58b4309ea3db48fe4211819604345da4209a312073c104410d81a2132c065849300d2119c8bf832f109e02143d58831021a2f220dec571036603ec0248ac31ef63dcc72292bf075904361978085005a124c7508f6b1ec2339c90e82cd033639cc62a810d18650346065808901a22cc410184cb006608440de82d30c5a46b44878e950f621ea44488de915be0e7451942118196081619780851689034619780850926119c8bf884f0f5608145e482eb08ce00b4249832f010a132c7b0921d1492034462a4205892645fc42787ab09961a642fa8467065e02145e48467005a124c197808509963dac7b0921d034231549688c32837b2ed4065c0c50422032c26589dd0036009400b81cb0e8e131475b88070c2617d451292990922122c24684b3023d055e0628eb703d217d433d880c82a70ba40d540dd8c2201da065c0c501ba2edc03c832f040a03bc06e80c5099613040ab8b2902a621344228747251a2cbc2e28849164613640358ae503d2123c0e68521028616a4065855d0372047a0a9c0dd040a055c5948647017e45fc8c5849102a62cba0abc4cb040a191c05f8747037a12440a9803301ba0d341098157150a067c5b3415382a62702109c0dd16ed084606e8bb6840b031406e8bb701ba2cc43a380c5037a12440fe849103861d1c2608079065e191c05f80c508de0b9c75b834d0356028c2ed83630b263eec02784b3077107f640681e985ce3adc43a8fb0837b00cc8bf87970ef106ae31d801f00de0b2480e924a81bb01a41978493018a13040d580dd04de072c3e2874701da20cc731885104ba13920d5c1ab00d2124c0628edf01ba35a492b92210f8a20e441987a710a2139426483871a8a46846ba40dd81ba0d4c0d5c4cb1d721a620c6c63b05d20e62099c2950be604cc03d417d8c7608420b0c2e31d46385c7e7827110ea10c45cc40dd80d20cbc24980c501ba06340b082cd059e062c0be834d1d6e06849184161892600b44c7818d02c103760348647017e03147e184d9031a0374167822b035613240f481bd0a1907a601684930bb632b427d8480837b3ae42b941ab9aea3adc0d2d0a11bfd03760c68647017e3f0c062822b1d42132406e418d805a124c8bf87790af6213a0c5c493099a456c119884d06621b0a0becc3518ae4b6c31d886482c3031463d40dd818a372203cc08900ee01a403680d700f20374598412385fe3e0206ec12302c22ddc06e8bad168a34844fd8b6681bb03740198bad0b8a05f4084840d16b105f62e280dd006605f45de8bbb16923dd46908a8505aa2dac0d18b8904522d720bec5c501ba00cc049846d1aa605f4499862d194247042ae8a85109e21540cd81a316ce1eac448809d059a062c7a482ff04a1062e5af8333171505f62e28b690ae210fc21b416180662ddc5d684c90b8a2a140cf8f9316cd048e59880c50066048c5bb8b45175a17146908b671f4a144c5ac8bb7034610da091c4c105e603145bb8125175a2edc1e38bb880f3022403b806900da035c2b583110a52173c091816121b605f4073807908de12443ec91fd16ee1724340892282fb01ac840827f1661058609185cf02c22cc403184911382109c38241618a5202c40358f35050e420406d8b7917762da4195917e8247173c2b580c502a613043a38123049a27042c6887d092213ec03182131959048e062812281bb133406e408980ee3cfc04440dd89922d0a044c07700d201b406b80dd1662031404440dd9662037404481c308ba11bc3a392a505e606ac1f690b90bb6197c7158bad0b861baa06ec0dd09b201ac88288e5063204620a0c07d0281055e2e28bac82a71304502863709aa0c44123833f0dfe2b2a0a0cb39168e4acc5a141239f8608aa044c351176901e60318b3080ef2e4c034c06900da00b4249846f00f2021409181e9011201dc34c8cad09ca1b7c2ff884d10a237a43d28141031a054c02988570466293477590fb04ee0ef414d87f50fee204c42d86af06462a220a9c46f03d201dc34c85ff010a072c0b0414180da11bc0348079024607a4249808900ee139434c80851d42054c10282b918790226036846f00d201e409181e9011236640428493028207040ab869909ca17fc4268de902c2014c184817c82c3130c7a641578382130c016849308de317c6c885c322f22ad442781d9106233c49438472828301b4237806900f2048c0f480890926294c0a0866f02ae) (ReplayFast.packedGroup 6 0x14403c8abb173901e602880bf0152031402380788153002c041c0051735014605f800b176a014426c8fc3000a01b41978083012f06940be4083800a01b40628b9f09962cac5c08031059e3c74040c49103f901e624b91870a4e39d425e806b09b2089423f40558e8e047a005c00b15760152034c6a31e96069a02ac0051b5a002c02a800500da0cbc17480c502a6131431d81cb245a09bc80d86a701da0dbc06092191bc1015600582e9018a0014036832f09b201ac43a818d1f62203415a848f0a76072c3a385908017002c61180550016001403680bf065e01a4074807909ae1904476910d0ae22c440408077034e020c6e38d0f060a351a044c2b3160e05aa03cc00500da0cbc03480e900aa002c351926700ef0cbc583855080d30154034800500da0cbc10f406989b20154005800500da0cbc35184bb00d210f400687630bd201e4933807680f303344bb4077865e2c1c1598d7310b235f2034d25100ab002c0028dac8017001403680bf065e031400580b101d2015415b8b07056623fc35384970bb2143c83383d3110501560028c0d000a01b4062805301620cbc6d7830710f2095c2078491015e0b8c70b8a69035648ac840848b0b66030453c400b817e002c02a80511791015625e80c5000a01b4197805101d20adc58382b311fe1a9c946873b07820b341678a3518a20d343c98c37123a0c1462140518c763f0c26c86871fb9002e05f800a80830014606400b8016001463380c509b201ac88288e51bfe0c7c2b881e9091e0464157400b800a01b419780e909b203bc062880703d21a9c15a916e800b01dc034804109860cbc0058005019611bc91088a705ca2b8c30b8a3d176e02bc7a582d1034e265a020c05100ee0cbc266800b00d201543208079034e0224084887d16622eb45ac82d3137e105c2e2900d0f522ddc5b38de903860102044c077065e01e40d381a900a901e6034807701960cbc529800b08de227c16f80d9166101de02a8077049601e2034c0cb00162ed202ac00b000a2eda028c0cb0016081403b8079049601e403b800b000a3862005c0cb092601a4197800b099a015451e8051011208cc2728295109a37a477581cd012e0f6c6b884cd1056347a04bc1b70ae209ac847408989860cbc042856b0fe601fc03e405180a20cbc04284930326124c26684e5109a37a47758057839a1b8a02ac0690016032c002805500ae133424984e5109a37a40298aad05fe08cc14a802d0df611d48dd84fb0bb6438404b8ed715c6022204bc4cd092613944268de91056100c6ba40899dae19046b9924f03c1015e034800b019601541978a53149a133424984e5109a37a47758135039a08cc0298aad060621443d2814505320a4414a885700a21bec8dd802d08ea025423680570bee176c36b822d035e2f3c085823914420e3a02bc05118450156034800b0df646ec27d84cd01960cbc24985d71572294c52684e5028a21346f48eeb039a070c1164051899a00b4249818b1e39002e0658069065e014451e800b00ae0cbc042802d092601542618e091862312c6398a7b0fc62b8c61f81b70151015e034832f0196014451e8085000a173c2b5832f0a5231ec6258f9b18fa069c749405180d2002c17b80510382130c7924051800a124c016806901960cbc042800b00a2015602a84c918e501567b08bc880a30cbc042802d0926135463d8e9703c61b8c5e481cd1ec20b4c0288c3f093e458a028cf6105a6469c8a987290e9d002e0658069065e3a3a002c0cb0996034402a800b065e021406e805100ae28f408683070986382400281b7211e02a40568019059a17c486981cd11020af413088011c62238c5b7820f11b1001606884c30016043419780cb00ae28f48ba800480af034426181c11d92002c06e862d022603442ed90e109f629cc2618571012e015c1838051065e0154065846f04f2022448e8b8a8227025c0689221000b001402b800b00a2037402a846f08da09e40df8b60800b002c02880dd00aa001413089d703b227ba04bc0cb00160cbc042805100aa2d0c06e862d01a2132c26181c1012e2cec2ed90e109f629cc089409789860cbc04280970ac64294089405181a2002c19780cb00a2021403f838880af0374005830700aa37e437c89f304250146005814101a22ae427d80570922014406e41418016037431680d1157213ec53981c10986032c197808500aa044e7648b3e80a31c148fe80510c3e37dc83783b6821b032c005832f010a01545a240898cde1d8c2e1874b0d4a267202bc4cb04ae0004656400b81a23b3c068807705e243640e5922109860374316805701120154265866f08da043404a8113028207e40a78181109e213472a88310fd6157453e842f030a002c2ff909b23523fda0c2c05508de2d9413c8b571766073c2ff819d04363fdc3b4894e8303053c0a0805509fd053e044805516ed050606880570cde035c044807c8227034491080dd00ae035c0448055099619bc236917f0f8221341a2807d17090436068807705e2436402b80d701120154265866f019611b459e81411675037606580551769015e06e80d080ab034426580cb092600b4034917f065e213c6568e5509f6015451e8057098604340db92b5015a1ca43e5410d81a201a419780cb00aa28f4261917501a201a419780cb00aa021402b82f70c5a))))) (q (q (q (ReplayFast.packedGroup 6 0x26046809d01b612442668351006600040da807115c602bc04382d521e21ec43d487ab0fe237a4422884f014e074c73080050152386c0eb85c50012016c8ae87ef04b60ecc14f87f510c222e42d685ab09de148a054c00100ca036c24880a31b96372434d84d715ee189c0a4852b0ea6114c1528990814f0b54043800100ca028c6a48af70c4e42442958d431eea352c34d845315ee149c46a873103cd0276002808d0016027405790f101071eac4278082813b002c04e8d3280a3130c2b88050813f19cc33c85ac811b015c000807904ca001404680a7013e0cbc0098c1d17922fc40eb918b02a221346128de9117e02ea053c00100f20994002800b0c2e45ac04f832f00263ba402386a3015e43f45f88491183a2f240eb862700ca2bdc47a8df30a56006c8cc409f9806024c03c800104ca0014046846d013a2f245f880950b8a462c0eb884d1bd2211405d82ff05b209445f18563255a24cc2908af7184902762b280008127001460e407980ae01e2044c001065e004c03dc00b1a6501e60058c0c80db002c26484cd18c901a64ba800080af3b040004051836e164a023c00b0a2901060098d46805714ac1528886804b0b641eb831680173d1c0004005a1220006002800100562e6a001c74b03e1000600184c900562eb425d8003098e3b640004003800200140368041001602641978647092e135c24384bb20ce143c4418f5312763c9c00b802509f23b6c245890f0a56189437285c120a218542ad86bf03fe03bc0bc83c9074a1db401d4001800a01b4020800b05a600048338883004a14f2000c00100560014036832f0016191c4fe804716f607ac0014047800200ac2e282be8007011c5d840018056000400184cb099249445d8400380020014036804100160b4c015890f12ee139c028802f109e2154254855d0f56395440288910ca6195404f86d9033601a402b82ff1eae0014036804101320cbc77e4001800a01b4020800b05a6024c0158079109e21343d58e551bd242dc04e809f0002000c03d893316921334015800b000a01b403c82d30126213c3d5809d000624cc5a487d705fe026405492d70fd501ee0cd84a90aba01a46fb840b167101a62058b5c80af0014036800b05a60cd42f181f280a30014036800b0082243c017800312ee024c015893313fe27f45c48b5d00d60efa023c5c303e10106020804700562cc2023c00500da0cbc79e813e8083125c015800b0c8e01045988f1f11f501060158047166100ae015800500da0cbc02880e9001601040b387a91bd2009c169806918ce2b7456d8053131e105c2d883070ff612442e08daf039a189c26b80571b4a29e42d98fb719ee06bc50c8eac80af0014036800b0082059c3d48de900a201a463380570ff501460288fc309b2002c002806d0082059c3d5884f004e0b4c034802b065e191c56d807b1b4a13244a5918b1e3a36c401d8d330922461c40686270d0644147288371039a39c41108cf71e721c2c39c8cb480f701ec028c00500da002c034832f0c8e1a8c6d78041004e0014036800b05a601a40288778808301a4015804080f71364015800500da0cbc58991ff0d1a0c42034c02b000a01b4005832f0c8e01ec04480e90976499c197806900ed0246351880881130014036800b01120244169802702ce3c743d884a11cde08043294091897601ac03d802b143e143c441849703fd02262488f2700d60224248880d230e136403d800b000a01b43238b07015e380c17f91051ca24744110850f11061b942424089892212ec03d802b143e143c0ff888280f7499c015800500da0cbc077800b0c8e0acc58380af00ee0b4435181a711f2135c320807b092212ec73b910d21ea15c41fc8e0305fe419c7c3801b07e501ee015800500da0cbc07780888057488403d84c3157600ac002806d065e0acc58386411e96176c87a81a70b66260203dd221000a01b4197807b01da01fc2618abb0056002c32382b3160e185c47e8fab04e6014c58d81ad1b4901ee035802b03ca01ea041d18b1b4901ee002807b1a66130c56d8fc300d600ac26b806d00160cbc91081cb05662c1c05782d11fb2369453c84c9231621544268805066a0cec17f84471b621764094873f113a2324312869519ed01ee0158f1f0276002a015c00b0c8e0014036832f0d46130c0158abb00f6020c0488aa301d9020e005800500da0cbc32382b3160e185c4c18fab0272482a03dcabb010500ae91080470016191c002806d065e1a8c15980771b5e0354028917f109e215442887ed100a1e94583807b028a02bc05382d10056071c2898132808f002c3238046814f2c1c49e80af05a200ac2f9897906760024052837304aa25440888c948123011419780a702b20b8411e80ab0962407c2c7405180d60014036832f0016191c84082ab00a200ea041c0051b5d011e26c806b008e12fc24b906511f64b041dc4051899605bc048400b80a2002c5da405180a2002c060800500da0cbc5a0808281830314028800b000a01b41978083056e02fc0058083251a001403680c501822cd45c48bb1243a1eac42780c523160fec5bd40c1817e002c02880c101064a345d6800500da05441fd8b768183020c062928d04ba00140368b3f16862c8c4bb85c507f62cf2054c00500da2d2459a8f69171101e627391c1099a2d22028c00b000a) (ReplayFast.packedGroup 6 0x22028c051006300c4020c00909820004002803f0162191c05f80c51d46385c171823d0576175453482690b4e0cb440383ef075204a40d34031800a00040a380550162010403184910012191c05f84c1000a0bbc092800120f200c41018065212240cc0a2807b0b921b040438a5080f7333414e8dca80ab00c40048647017e130400282ef024a020c020800105521334273884f10aa21343d58891108a39cc153803101061334005800119720194848849b012232ca020c001001241e441a800480630004002803f01620024062803101320104032849b00aa01a607585e101150106000801301ca001401f8e3c806302c40188001002601040758009000a017617d8ec6808300040188013000a00247068bf0806300040049079006203945f84031800a0a5c000400580620104002805d013e010403d8031000a017403f8009018a002c6b180691b5101fe0588203013203ac2668009018a00046c98ab703ae462c0538cae80bb015c018805186a60022018c07b0082080c26680b100120004028809901d600c4019805d011a001455b8d8f0b8a348454281a3069a320202ec051006200cc058807b0082080c04c80eb099a0024000805d04120544848834d19bd01760009091156e354458a8c988063014403d80410012002c02e808d00621714158405d8082002c0008d4f2122028a028c00900021794020805102a2024a028c07f08da0024260807b008213340008c03000a019424d8d8f0b8a075c8c5805d109a1d2c6f48d9922ba1cec2ec867100a21e6c71d407f80f6010400480010bca0004848807e814705446ae408d9ed2487416787b10f5220146f480a8806300c403d8041099a0024323800b12ee2a140cf8ce880ff002c5ff8151181501ee03d808d00fe00040209091013f00240628dc91a4202761a68d10811b01fc000800920f20d4a03fc07f00f6023424880410066002426084cd016e02742738a85010f067c000909100ca1334004834d1ae234240438d12813b00048488009098202dc744407f8012130400090790082133405b807f09ce21544268891108a0194946849b184e3074048c1d7008f1d2c023407f80024244610407b8002002483c8041099a0314005807b1822358c01890911b521714542819f069a33ea03dc04100f601fc00484c10062080c26680b10016000405b808309ce2a140cf800500ca126c1a68cfd19ea2224043c74b00b9020e00580010b8a17248488daa80ff010426680090c8e02fc005800115520194848849b1aba17140eb918b00ba1d2c1ab8d6480f70104000800920f2002c0438c130b92019426690910936302c0eb874b14a2017642a884d11222114023cb17013d0106020807f00f602bc02a800900ba00040238d29153e143492f830719ce0a4c3d887a9100a37a419b8a331bee424420c87911a8620a40ed90fe80ab01fc03d8033008202342488009099a03146a482dd000242446a18647017e13040928d4b0106170c17f8a851f92066c8f882ed0966015203dc04100f502360588062810f0a8c004407f80ae01045f8406da3f21944000801300120b747e4834303b9011e00480c51a910106000800d8aca004a004c009001a011c19780411d1d01a62e28f6880830004023832f0026003403480991dd22adc002804100124b9c2668041001a01a40198a85034601fa034c05700d901060048001008e0cbc0204047801236540348047000200341328009010e31e40009091001a002466480899b8e34849498d0e810f00040068265001231e403480471ce61ea46f48001212200340048dc71a42075c687812322b901a603480091b2901a6034806c810705ec00040478012351c0008565008d01fe0048cc880db00246114047801200040098d2a801b00240058dac80130234036800d008e000413280090132019403f9091093640cc0b68c311bce39ca03fc001011a01b40068265001202bc8488de721e101b6000808d001a011c13280091895011e0008351002500360468047001201b404192d9011200048488083010e002c0468047001201b47e1805f065e1a8c6d4800d2316252c427802f0f5601fc65b4083810e000400590910122020c043808d008e00240058001243a44dc70e8c9a8123023404380012122002c0418e72811300040468047001201b40439091065e002c33786a3001a0f1c6d240878112011a036c001065e004c04c800b01d6311c8488ab718ca01b461685c501bd01fe000803f001644dc0988cfa808f002c00080471bea08ea023c00b18ce002600080470162023404c8009065e004c03f8065093640cc051817702c6061c04680090002011c0588099065e004c0758090808f0234004809d137e1ec473784cd00663d8424880b101320cbc000801301d60b4c005861715c6011c07f80af045e021c32986a3034e18bc26b876323da0f543408683115a249c48388b50e1d02a61838a33041a0cda04ec0b1011a0264004832f0002004c0758ab700121334046800b1526243c04e85c50016089c000409d80160024000832f002634ca004c08d0162026400080650012027400980eb1a52424424d8ab71b1e40cc2108caa814f068c1a7409d80020024154803f00160b5c457844d09360a9c70886cd0c86058c8d98104801300240008013011a02bc69490f10f564244427918b1b1d)) (q (ReplayFast.packedGroup 6 0x1eac10881b7013e025c2688d19049e176c06e81cd035e1cb412b822d046210a42488175101d02fe05f809706a2029a05fc053017d005601281c5031a00c404f84c3005a11b40298095043a176c046821109ae055c06e80f322ee112437387b70c560f4400a823714fd08762618071011a084404b879f0256087426b87b70fb21f542ec908302ae037211ac4c31dd908760a581d70f3e40d410e41c5814e092c018415783da438431f8f5c826f175c26181c11da209c205fc897013d022e76080308057185c00082b311f90096051814102fa022c30b80650056026424d909115ee189c295802500263ba46f98019003606340098ae3016202fc002815305a6403466b83dd2332097a05fc09900263ba405891990ff235c447a4025865e035c012402b8116028c0a0817d0c2e00ac57b852b0936189c84880651d8202fa090cd71047502fe57180130162055c77481ab1be6075c00d919911e900ae0e2802595ee135c03286b91202009400d802a81171c4c09b80a30132135c058801300ca1ae4045813909362bdc31382352065022e04580130162019404c849b2066189c57b84d70d7202fc11a408b807e0264058801301d6019424d808b05162bdc819862709ae1ae413b89bf05a61ec44028335024208d213bcaf7002602c40328099093640cc31384d70d722b3411ac23520a904de05184d700ca1ae40e2803f15ee14ac09b82358c820c9411a8e9c84e70b3c2348d7882cb02c40b24271898643d2136cae3028109ae16a871300f109a628680de84a715ac26d8e49232616dc3ab868904a607da0f6c571097107562a28b66836f00c404f82d31f6506c644c849f204d016606f81b703aa05bc09f805919cd0646707813080ff06b4019807e82cb01343078164827b0c1c2868214816b0b641ee9117036212dc1c582c9003602d207dc13d1f0102d616c80fb222e159c0f681b107ba12dc2bc83130322441c16483ab0169097606e8d21013d08a67b282d70451095e0138f4084ab3b3c0554233846606b2105c4d9041501de038807682ab475c0aa41998a660662120c2412015094e1d1839e84a312f47f441339c5e1d64391858c822305ac08681110266088a123c1a1013508fe75f84b71c8101fe041807f043e088c0bd423b8dba054a11cc0530b9a027c06e8d170f5108ce0bd8351029d03960728056845f05041a8817c84570e9c314914a8453190c11e8a2e844b0a547eb4061915e3a8c1f18060800300047f041c580020712110c001149d087e00089e6843700046e14213800236fa108c00115e1083e0008af2841b00044f64205800229da100c00115f107fe0008c1883fb000457441f380022baa0f5c00115cd079e0008d3e83cb000452b41e180022bea0edc001155507560008a90837f000455741b780022a520d6c001165906ae0008bec834b00045f041938002306a0c6c0011979062e0008afc830f0004576418580022a5a0c0c0010b9505f60008dbc82f700045d34179800235aa0bbc0011b6d05ce0008dc482df000469e416b800232fa0b3c0011b15058e000849482c300046bf4159800236320abc0011829054e0008d3882a300045d1414f80022e5a0a4c0011b3d051e0008d9a828b00046d141418002367209fc0011a5d04ee0008cb08273000456a413580022b5a099c00114b104c60008cba82530004660412580022d52091c00117a9047e0008cc28233000452d41138002324a088c00114a904360008ca8821700046d04105800236e207fc0011751037e0008d2481bb000468040d98002350206ac00119e5034e0008c8481a3000468140cd80023412065c00119b903060008a74817b000467f40b78002341a055c00116c502a60008cea814f00046c440a380022e9204fc0011b69025e0008d3a812700046e0409180022bba046c00115e9021e0008b74810700045c7407f800227aa03dc0011ab501e60008d6680db00046b7405d80022e0a02bc0011a3901560008c9c80a300046b6404180022ac201cc001181100c60008c168017000450b4009800231ba002c00100263492000c0390012031402b8c250002001463d8df5002635240058daf006202f43d59091109e462c6e44031807200240628057184a001463d80011bea365c26c8b19059e00c40574039899600e4020803300a2055c004405180720104019805100020cbc0098099099600140758c4b156e42446188b1518e501060008051065e004c01c84cb000a002c6338add2122126c53c9187101a25dc2958041015d014601c84cb0012031400080510066015402f8df5002634a4848849b09b2363c8f885c51aa633bc1f2840d195501560288039000a002c62e89e90922015400280010072424463980330996312c2e28d53187e4a4c2068c3080ab0004072817300d90146002800b0002110c6334041800200fc00480c51c2e38140b040398012000402080d3000201046fa80090072057c0284039808201e42658009015e00e40ab405182fa0022020c057000a2f22018c0090c8e02fc04b4005800a0cbc0204005806200240628d970012130402a8001000a02c4101806500a2026424d903302da051484880310c8e02fc06282ef024a373c6e481d51995015601880050012031400080650936017400480c500aa000202ecb911a9101560098d2c80a30144002800100ba) (q (ReplayFast.packedGroup 6 0xd473987b11cde1eb405c80bf00ea001c3e381a3005e02c402d85fb0166018c05340b388e2058c08d811d107a0534405409d843e42440f5405b806a39cc3d88e6f017202fc23687b303121eb44198969005e11dc27e800709a61ea46f481d3108a37940d181631076206c430852300b63fdc38880d1016610740bf92830ad1016e01a8e730f5a20cc4b480b902c620fc439883b10f621043d88e6f017e11b43d98189005e11dc27e80750c5a1ebc3f387a91bd222440d18091013a016c2698de903a6025435886ad0d661c5c2b08623030219f418580b31032053410c409d89a60274068c0bb2166073c2b440bf9ce61ea46f4803502ce05ec08a909105fe05dc6908f8101a102e601a8897017202fc0bd40b989a639cc3d48de901721ec47378035012201d404ec2ff0146029c057803f055208a203ac62d05aa17fc3294035806a029c02980750f5237a4000813080eb00d40268ea91ce609a201ac0350122050201ac04d012e014c73987a91bd237948178035000201d4269809d043501d675d8eeb05fe073411f80dc806b11b4029804d005e025406f82d50b9a38fc2ff87b10f521eb43f887a50f8e025c0d1814b00ea043c01a40df809a025c00082130296014c0178e730f5a1e9403a828b0f5237a46f2902f034602c40318491065e035c026809900e2039c26991351d760bfc05782d71daa0d5421492af08ae081470f8d708123037c0488f470a1e1884106849701c9037e000804d005e014c097814301be068c0a5813d00a2056414a8272827b04bc053804d025e037c0a5814300a600bc6fb87b90f4a2c1c03a40df8002079c06f84d30279050e097809100020592097c04d012e16140008213009a0264058807101ce02442698ebb05fe134c775832f01ae01c431d82dd05f23f24120801b04860d647d080970f3e04bc25e850f07b2197475e412f839a061c0978120824f000410d8867060e05ec08ad0b3017f42440bb4091809a025c7a380a3016201347a38e730f5237946f481a300a63ee43cf902f0922037405f8114809b0004109815b02860bfc00683070122023410780a702ae049c45080af092201347b28fa9068d049e269800d02b6055c3d48de91dd607340a18307014e0bfc13a812702fa00340ad8f850471049e0a18307014e023406b84d302b60bfc0068053005e025431d82dd04c63f2409383d1046e006c12187a91f4237a46f28eeb039a04bc0d080dd01e63dbc252878e825f12f409783210da1056e0a0814302b6030418382ff001a014c017809508da049c05387a905ba3f2431d82370f1e03cc8df80dc82b70034029802f000205f411782130cda029a0a1c00d00a600bc0a180c102b60574336822f014d05760a1817c82b7003406084d31d761edc3d58157805e165c04d4153802a042a0a1c0c5042600342698ebb0f6e1eac093c02f0bb6049a09bd1fd0e0a16f450441319bee084a097c6bb0d8e0f9c20d41279e26091a072c4bd08fa0dac23d40c18002084a006c00d014502f600980fe81133f0c26c86ab19a2109421981fb072e050c14289d4800303140be80151abe005425d906501ca022400a8f47025e030428784bb013202f4058831b03861d1439a873f1eae15b4733812701d2069c0008550824f049c097c20d040a061c68c8118818302640f2819503fa403406040e5802a493405e408f825e023c1bd827a817f15dc2e781b91d9502f605e84db1df6005205ec0bd1ea60052025c517009602c40ae40bd812e022405f80e5024204dc0988151017a00bc0d18053036104de268813701a604940cf9134826f068c73991350f523794110411582ee026425d850f1e4e11f403c801905aa06e40b890d307ea2382072c0b102b502fe7a380148113005424b92470061005600a8140805b3edc3db885d0f5643c403d402b8cfe3f7c1f89046802b00b40158099002a03140448071017e00b4062822f00550226062802b005a026400a8089002602fe52986d681133d8c119402b828202fc01680b1002a00ac044849102ae012407285290a26173c0d483110dc61d5c92081f70aae03e4715812e81cb097404b40898056022401689c10242039408a808702a605d406f4115805a270412e40e5805a0224058802b138207e404c80e7024223bc00a851311e211c447a80c5026d00ae01680b1002a022404c80e7018a144c072849100c60a0c01540e5836615c4561838b1d66144c26b84870c4e0a0408a9039062216bc1e28ffe81130504016801501ca4244062808902dd039600a802d01ca066655b80b1013203aa072c647093600541538ab7212200b419782ad05520d2c0da880f0c2e2b8c07283e3062d039605881f9024225ac16a826b01ca3484065415d9c8a05743e6417585a6093a0abc88b015d00b60168030817f03140be402da4060052015cae300550096159800111d10056062814102fa063401280bf002a055c1a8802d00a6029c8d681e30dc61ea40d080dd039a37a46f284a282af0264058807101ce014c04b856b0b9e3ee40a581a31ce63d4424887af03520c440e691fd13821f9c04982190d121a0450282170eea24b42c588e6826f1c4c30b40bf802a02fc26d85d70ad639240188211026d02fe058803109b6173c2b58e490a5209c40cc8252802b063400a8099004a00b40298071017e0cbc8d682d314a6) (ReplayFast.packedGroup 6 0x29c5908002800b00e4001801d0086001428b91bd038e0112002c003003a010c01c84d10b3200cc00080950162071c704802517f20114070800502b202a40b0862d0ac611b43f5886910c604246cc40458986418404140398006001c01c92031ddd00e601e832f000600cc000800703fe06b401c92930026069402481aa807b480c001403783822c2c2a5910a805300cc2ff846d012a43a427d86531c16426a001c01d1d8200cc014846d003a000c0c684d1000200f401b80ff010e18b436d8254806f063400e8003000200dc0f3879f0f6e1f548418dec806f00dc0018096806f00cc316818d005200dc236801d09a20254095879f0db612443db87eb0aba280453e8017008a3b3c05b40458f3e1eec43587bd1122075c26885c7008d00f600e8003016203b411a8003005200740198001008a00f407f8087010601740eb8260807b00740228003031a00a401b800100a600f40ac81e700a2052c112879e807b014c00e8045006600a4236862d0892015c05487c3019500a60148003003a063455d8153027e0584183803d0096051410380d4805300740148abb12ea053a014c18d00520074001805902561e7c24887b7248e1f548418e2680b3077c09f4003803a000c79f80a6804b3cc479f808280070cbc01986470b32000402b8059000600cc1978adf11261efc0124059806600041978057003a02f4066805322ee1edc3dc8e5510621e94910805105a217cc4ca8491248e042a02bcecf00390136000864703e1012e07987da8093158c3c54041896e18dc31c865b128500f67078307007900ce00e803302fa13140008245016201040e582e90c76405c0568ec5003603b41628963065a0e5431d82e9202e006c16287df1ff21d1c75b8e21239a1dda020c1cb05ea131440180ad00363f241a481dc806702bc91080070066308a01ec7bb10d61ef444884d30e96171c0eb8b171e9100d636686bd0c0e26ba019c00702be3ada016c5310b6a00ae2ba89ba804b0c1c4338a33201202ac00986dc8043001c0008c24803b001c018401580a60c1c87740078096001c060866f002a0934010400782fa001c00a8021009605042e7856b03923b2a003c0150042001c06b804b003a173c28985530ad614a43828f5106221554037843b2071007624880db014d001e06084d3002a001c183817d05a60854092817d0182134c18382d3042a1ff42fa832f002a02647a1807f029d00567a3814100964a4c00a909104b9005600a804b1ec6025a00ac02b004a004c00e846f002a001c0948113021a015490e87a91bd242440c8402b80260662012c49b00ca004c01f8025003a11bc00a8099016201a2012c013003a009404c8ee9156d009600e846f002a00cc003811102510076003801d1e8e04ea00ec0b10132004c075814102da00f41338715093a145c00e808e804300d400380990162027c02c91770f6e1eac01080e9005a009436b921d0219009602c809f013202c401080e903b2012401581f9004900b604c80b1004203a402c80490056001c02a86d703f2015c0e485448043027c01a8059009203040268041000e015419780d722ee1eec4358053021201b4431805706c605a40bc802106a200b2026c09f006a01648bb87b70f561ee40ec80c10b9a0cbc06b84d3226a3aa40cd819f059a013428784bb00b61d1c19c8595030a1e4a02dc32f01ae001c100816b004205ba026cea90b9a0cbc06b8007009a08040b5816f0292144c2ed867f1fbe2a346dd8a27092207ba026c18d06c6025a024d267013e00ac01a80c10cde02c4026851300b245dc3db87d500920f441bf82df25b60724203827d1da9016601580dc809301240ec85630dce060c078819b04b101362698007012a034c08c81e5027645dc0ec856308da348412787bf031244d44258113059a05ac0cd862b0bb63eec617402b86c200ac01a80270182001c058834d01f60442015c00700560632025c007031900d601a8087013202c4073804b0106001c09280b503f207240ea40358096020c3108007024a0834026814f0043145c0b4854105b206ec1c1802101fa03e40968ef524c60dec01a404d8096020c0038125013211bc1b182328097012c04c80b1065e03a400386d70249012e1978007024a05440608099010e383c3db87ab009a01fc0bd814f226e012c055404d8182054470787b70f5618840038125041a39d40a78d21243a02ac0de805c806b09041d64007800e030402680b1065e02440008107006a016404e87a91bd2055402d4035800e018416780c1006a0244026802f034602843d48de900ea053c848806280eb001c0608061059e00bc0d180a10f5237a402d87b11cde0cbc0008107016241640aa812680c301840608007065e0244000804d005e041c058807b00ae06fc0ed82090446032c0aa817880c30134003809100c21edc3d58075013b339c09f40758b0a018602d80c1000e28cc0e6832f006a0244026802f00c21b8c03a4061830a0924043806100b101d61838e0f013a07f40c3815103e60184111811480c704fc707814680b703040038a33039a01343718120800f00041098007009a025a003c007251a016c12e834d000d016e003809102c2024401a814f0346134c02680b12122051c0eb805b0f6e02ec17f8e730f52214c7c880d480b7051c3ea908301f60352003c0910282)))) (q (q (ReplayFast.packedGroup 5 0xc07740458192000201fc4df000100f600181a6806f000c235402f8006029a013c0030565005626c8000802701ac000401180061a82007cf150001000e000888f012e000c01f80dc8007000c06280110425000e0be8003005e00f40578001006e067c6fa80a3004e026c3d48de500261ad407a800f03a2420c00a80439ea6050201ec001006e067c6fa80a3004e026c3d48de50006004c841818c8027004c04f402f8e26000a00ac001006e036c6fa80a3004e026c3d787e70f621fc419782d50bfe1ba412d87ef0dc201cc01e82170b8e0ec2008c66f002200540008497101a1e74293925109b2023419780d706ea00bc4414015800200dc04c80148023000401b8099002205f4337832f01ae010c000803f0111010e00084dd006e05046ef91ff0922036c0be800119da004e00085cf09ba15ac724832f01ae03142cc803702fa010c394850b0282004c06d4043806e03140be87130c8202bc47682d5028209b430e4037806e00c201fcf93000100f63f28218800700dc0be8003000100e61698e86806f1844000403592461d9c49740339cf60002017cfc30c0a381411586290d8a39441d0825103f500b61938e7d019e007c0339103031e07ea011c75b03ea008a014c4dd0001005e00082fd1f0609bc00d8017096a030c162401785fa3e0c00d8017000218440e58eb7100e19641628a25034e123c40685351bb9008e21c80ce8013028c0008f2d0012028c0008f470051002605180090406144c0028031014600047a38022805305041a68264804b0c342b883dd1d4a3bd40cb80c703d9008e00484fb02820994010ceb90d15007675c895c802712440094015802205f2009c0011bbe027a004cf47001200040628265028100260008f470012005404580130336099475b85f50102146a009c1c90336000409c8135027600bc00987a9235a0d9c0a4801d00f5004e0e4813b037203540008df5002604fc6f29083044d007617388750c76017c01f823d0efa186c0119213006a2f5c0809000802b3d1c0a0800104ca37d44038ddd034d00260008df5014d001600281ab0342044a002c005034a067409140058342067c069400180020022001c0110425000600e8003018200042b585cf000a00cc0e592211d9601ec3e18ec1029d000e0008033000a030431684d30b9e130c91080af05a2072c01440018006000476081508003000c00081052442001400180330f8601e2002c0050006027a002c005014d001e01684b8800b15ac2e7801d0986000405884d50a520c44504802b0a62035c03e80e3006e04da001c03d0042001400180330c5a00543a5832f0b320132001c0070062) (ReplayFast.packedGroup 4 0x372c05b805b0021000e006801d0066000c00a84bb1e9600760008096802f000400a8f3d012d0056006802c8003000400480150406050455d80468003005410181410a1e12ec00680930bde00040014015801a0132009c04b0dde3894024400d900e00342ec803c801b0234006802f002e00c400a856d0ade201c07b80410e8e3e8c2c889df09f6004c02b8053059e0072009c00d0e8e164427d89df002a05042b8801700620684010400d802e002400980150ae215b42b7880701ee010494680c50b0215fc0068f0d1f46011c0278058801b00542b6856f100e03dc2024009801a002200ac80701ee01042608015097100060008928806f0e441cd8036809f01c4027404780e2011a013c071004d00960dc8024808312c402040078052001a011c0230bd100062598000800b004c0024057802604ea02ac013023d014e00980548087004c0f2402b80e2491c793804700ed008e01580228013002404b4013a4060174101800900e2011c00a80431d9a031400980150406014c02b848e80870134021405d812e3d4c0a08363009900b60268140800300b4000402380460002012c0250001016e29280008007000c0f840598416000202bc1e90001014e15780008077000c01d405180062782026c00100060212025c82d000101264548000808f)) (q (ReplayFast.packedGroup 3 0x1d8c00680130266143c0164013801a00b4009808d001a000c000876300223b2c00a856d005e0004004850f13be3d3c38e8e67004e2c1c4c389810ede0dda00ac001001a000c026800706d2078402181fd02721d2c28789b3134a045c4b04013801a000c0008763002200240e581c3008e00d44978923125a1dbc2008914800f15ac014800d000e130c77b802d0a1e0f648c8922120a1001e006802d001a000c00087630022173c2b580330052002425d802f008e00ac00380230a7e0f82001c00d009a050425d803f00021d8c3208a09007a004a000c00d000200bc00a8017000603640c9805502e600cc92682d30076) (q (ReplayFast.packedGroup 2 0x17d4100818b0072002a003c007001a004c2ed802d0a1e000c0008763002200242c381cb008e24bc49687650ed21bf42a7891508fa0ff41e58051006e006c1f5800f0585001e00680130bb600b42878007000600043b180090e4217a421a900f1c5e48ec73682c70596007c02280a5008d004e00380030002) (ReplayFast.packedGroup 1 0x3400084bb00590006006802d000e0c04003800d0026176c016850f000600043b180110012011c47380050ae2165401787f90e8a00640818483004a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32011 : (runProg 6 (evenMask 217) (s32011,get4 s32011 0) p32011).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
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
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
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
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4287 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z5938 := (m.poolC false [51] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 51] [58] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 12] [58] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 23] [58] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6673 := (m.poolC false [46, 51] [24] 0 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6675 := (m.poolC false [46, 51] [58] 0 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6691 := (m.poolC false [51, 53] [58] 0 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6695 := (m.poolC false [51, 54] [58] 0 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6697 := (m.poolC false [51, 63] [24] 0 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h38 h46 h52 h56 h85 h94 h99 h104 h108 h110 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u35 := (R u99 Z1765 99)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u97 := (R u101 (R u99 (R u65 Z1698 65) 99) 101)
  have good : Claims4 f s32011 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3545,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z776,Z6030,Z776,Z776⟩,⟨(R u94 Z1542 94),Z6977,(R u94 Z1542 94),(R u94 Z1542 94)⟩,(R Z2563 u52 52)⟩,⟨⟨Z179,Z3810,Z179,Z179⟩,⟨(R u91 Z971 91),Z6284,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1762 u97 97),Z7176,(R Z1762 u97 97),(R Z1762 u97 97)⟩,Z2837⟩,⟨⟨(R u65 Z447 65),(R Z4799 u8 8),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1155,(R (R Z6674 u52 52) u116 116),Z1155,Z1155⟩,⟨(R (R Z2140 u44 44) u46 46),(R (R (R Z7373 u52 52) u104 104) u116 116),(R (R Z2140 u44 44) u46 46),(R (R Z2140 u44 44) u46 46)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z640,(R Z5399 u56 56),Z640,Z640⟩,⟨(R u94 Z1351 94),Z6796,(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨(R u110 Z2365 110),Z7647,(R u110 Z2365 110),(R u110 Z2365 110)⟩,Z3310⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3596,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z808,(R (R Z6087 u52 52) u116 116),Z808,Z808⟩,⟨(R u27 Z1566 27),Z7030,(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R Z2616 u52 52)⟩,⟨⟨(R Z272 u38 38),Z3854,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1016,(R (R Z6336 u52 52) u116 116),Z1016,Z1016⟩,⟨(R u37 Z1880 37),(R (R Z7211 u52 52) u116 116),(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R Z2907 u116 116)⟩,⟨⟨Z486,(R (R Z4879 u8 8) u56 56),Z486,Z486⟩,⟨(R u85 Z1187 85),Z6702,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨Z2170,(R (R Z7407 u52 52) u116 116),Z2170,Z2170⟩,(R u121 Z3142 121)⟩,⟨⟨Z676,(R Z5639 u56 56),Z676,Z676⟩,⟨(R u91 Z1387 91),Z6847,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2389,(R Z7746 u104 104),Z2389,Z2389⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3660,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R Z6154 u52 52) u116 116),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1614,Z7065,Z1614,Z1614⟩,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z334,(R Z3983 u8 8),Z334,Z334⟩,⟨(R u85 Z1077 85),Z6394,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u110 (R u101 Z1939 101) 110),(R Z7270 u104 104),(R u110 (R u101 Z1939 101) 110),(R u110 (R u101 Z1939 101) 110)⟩,(R u121 Z2935 121)⟩,⟨⟨(R u91 Z555 91),(R Z5017 u56 56),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1233,Z6738,Z1233,Z1233⟩,⟨(R u108 Z2258 108),(R Z7467 u104 104),(R u108 Z2258 108),(R u108 Z2258 108)⟩,(R u110 Z3201 110)⟩,⟨⟨(R u110 Z712 110),Z5852,(R u110 Z712 110),(R u110 Z712 110)⟩,⟨(R u91 Z1422 91),Z6889,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2435,(R (R (R Z7814 u52 52) u104 104) u116 116),Z2435,Z2435⟩,Z3401⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3716,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z914,Z6222,Z914,Z914⟩,⟨(R u94 Z1648 94),Z7116,(R u94 Z1648 94),(R u94 Z1648 94)⟩,Z2794⟩,⟨⟨Z391,(R Z4753 u8 8),Z391,Z391⟩,⟨(R u85 Z1127 85),Z6562,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R (R Z2032 u38 38) u56 56),(R (R Z7316 u52 52) u116 116),(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,(R u57 Z2956 57)⟩,⟨⟨(R u108 Z598 108),(R Z5189 u56 56),(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6765,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u37 Z2290 37),Z7528,(R u37 Z2290 37),(R u37 Z2290 37)⟩,Z3263⟩,⟨⟨Z753,Z5974,Z753,Z753⟩,⟨(R u94 Z1483 94),(R Z6924 u104 104),(R u94 Z1483 94),(R u94 Z1483 94)⟩,Z2488,Z3458⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3563,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z781,Z6042,Z781,Z781⟩,⟨(R u94 Z1548 94),(R Z6993 u104 104),(R u94 Z1548 94),(R u94 Z1548 94)⟩,Z2577⟩,⟨⟨Z189,Z3817,Z189,Z189⟩,⟨Z985,Z6303,Z985,Z985⟩,⟨(R u99 (R Z1813 u97 97) 99),Z7185,(R u99 (R Z1813 u97 97) 99),(R u99 (R Z1813 u97 97) 99)⟩,Z2843⟩,⟨⟨Z460,(R (R Z4822 u8 8) u56 56),Z460,Z460⟩,⟨Z1167,Z6681,Z1167,Z1167⟩,⟨(R u108 Z2147 108),(R (R Z7388 u52 52) u116 116),(R u108 Z2147 108),(R u108 Z2147 108)⟩,(R u108 Z3094 108)⟩,⟨⟨Z648,(R Z5439 u56 56),Z648,Z648⟩,⟨(R u27 Z1365 27),Z6804,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u110 Z2372 110),(R (R (R Z7663 u52 52) u104 104) u116 116),(R u110 Z2372 110),(R u110 Z2372 110)⟩,Z3314⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3616,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z814,Z6096,Z814,Z814⟩,⟨(R u91 Z1580 91),Z7036,(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R Z2642 u116 116)⟩,⟨⟨(R Z295 u69 69),Z3866,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1027,Z6364,Z1027,Z1027⟩,⟨(R u37 Z1885 37),(R Z7230 u104 104),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R (R Z2911 u104 104) u116 116)⟩,⟨⟨Z506,(R (R Z4894 u8 8) u56 56),Z506,Z506⟩,⟨Z1193,Z6716,Z1193,Z1193⟩,⟨(R u108 (R u99 Z2201 99) 108),(R (R Z7430 u52 52) u116 116),(R u108 (R u99 Z2201 99) 108),(R u108 (R u99 Z2201 99) 108)⟩,Z3158⟩,⟨⟨Z698,(R Z5713 u56 56),Z698,Z698⟩,⟨(R u91 Z1391 91),(R Z6861 u104 104),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2404,Z7761,Z2404,Z2404⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3668,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z885,Z6160,Z885,Z885⟩,⟨(R Z1628 u30 30),(R Z7074 u104 104),(R Z1628 u30 30),(R Z1628 u30 30)⟩,Z2758⟩,⟨⟨(R Z347 u69 69),Z4287,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z6476,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u37 Z1960 37),(R (R Z7287 u52 52) u116 116),(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u121 Z2940 121)⟩,⟨⟨Z570,(R Z5052 u56 56),Z570,Z570⟩,⟨Z1237,Z6746,Z1237,Z1237⟩,⟨(R u108 Z2263 108),(R (R Z7484 u52 52) u116 116),(R u108 Z2263 108),(R u108 Z2263 108)⟩,Z3211⟩,⟨⟨(R u110 (R u94 Z716 94) 110),(R Z5922 u104 104),(R u110 (R u94 Z716 94) 110),(R u110 (R u94 Z716 94) 110)⟩,⟨(R u91 Z1426 91),(R (R Z6897 u52 52) u116 116),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2455,(R (R Z7844 u52 52) u116 116),Z2455,Z2455⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3752,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z930,Z6245,Z930,Z930⟩,⟨Z1652,Z7134,Z1652,Z1652⟩,Z2803⟩,⟨⟨(R Z402 u104 104),(R Z4768 u8 8),(R Z402 u104 104),(R Z402 u104 104)⟩,⟨(R u85 Z1131 85),(R Z6610 u104 104),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),Z7333,(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u108 Z604 108),Z5209,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6776,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2299 u46 46),(R (R (R Z7542 u52 52) u104 104) u116 116),(R Z2299 u46 46),(R Z2299 u46 46)⟩,Z3268⟩,⟨⟨Z759,(R Z5998 u104 104),Z759,Z759⟩,⟨(R u94 Z1528 94),Z6934,(R u94 Z1528 94),(R u94 Z1528 94)⟩,(R u57 Z2499 57),Z3475⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3570,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z790,Z6063,Z790,Z790⟩,⟨(R u94 Z1552 94),Z6999,(R u94 Z1552 94),(R u94 Z1552 94)⟩,Z2587⟩,⟨⟨Z193,Z3824,Z193,Z193⟩,⟨Z995,(R Z6317 u104 104),Z995,Z995⟩,⟨Z1818,Z7192,Z1818,Z1818⟩,Z2855⟩,⟨⟨Z471,(R Z4837 u8 8),Z471,Z471⟩,⟨(R u85 Z1175 85),(R (R Z6692 u52 52) u116 116),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u110 (R u108 Z2155 108) 110),(R (R Z7393 u52 52) u116 116),(R u110 (R u108 Z2155 108) 110),(R u110 (R u108 Z2155 108) 110)⟩,(R u57 Z3111 57)⟩,⟨⟨(R Z665 u69 69),Z5488,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1378 91),Z6824,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u110 Z2378 110),Z7679,(R u110 Z2378 110),(R u110 Z2378 110)⟩,Z3319⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3633,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z827,Z6108,Z827,Z827⟩,⟨(R u91 Z1590 91),(R (R Z7049 u52 52) u116 116),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u37 Z2712 37)⟩,⟨⟨Z300,Z3875,Z300,Z300⟩,⟨(R Z1037 u116 116),(R Z6372 u104 104),(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u101 Z1892 101),(R Z7249 u104 104),(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u57 Z2923 57)⟩,⟨⟨Z510,(R Z4901 u8 8),Z510,Z510⟩,⟨Z1202,(R (R Z6727 u52 52) u116 116),Z1202,Z1202⟩,⟨(R u99 Z2214 99),Z7448,(R u99 Z2214 99),(R u99 Z2214 99)⟩,(R u94 Z3188 94)⟩,⟨⟨(R u94 Z703 94),(R Z5739 u56 56),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u27 Z1395 27),Z6876,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2421,(R (R Z7765 u52 52) u116 116),Z2421,Z2421⟩,Z3378⟩⟩,⟨⟨⟨Z88,Z3691,Z88,Z88⟩,⟨Z896,Z6178,Z896,Z896⟩,⟨(R u94 Z1636 94),Z7090,(R u94 Z1636 94),(R u94 Z1636 94)⟩,(R (R Z2774 u38 38) u56 56)⟩,⟨⟨(R Z352 u69 69),(R Z4657 u56 56),(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1108,Z6481,Z1108,Z1108⟩,⟨(R u37 Z1973 37),Z7293,(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u121 Z2945 121)⟩,⟨⟨(R Z587 u44 44),(R Z5084 u56 56),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1246,Z6752,Z1246,Z1246⟩,⟨(R u108 Z2267 108),Z7507,(R u108 Z2267 108),(R u108 Z2267 108)⟩,Z3245⟩,⟨⟨Z728,Z5958,Z728,Z728⟩,⟨Z1447,Z6905,Z1447,Z1447⟩,⟨(R u110 Z2464 110),(R (R Z7849 u52 52) u116 116),(R u110 Z2464 110),(R u110 Z2464 110)⟩,Z3437⟩⟩,⟨⟨⟨Z141,Z3758,Z141,Z141⟩,⟨Z934,Z6256,Z934,Z934⟩,⟨Z1726,(R Z7149 u104 104),Z1726,Z1726⟩,Z2821⟩,⟨⟨Z406,(R Z4775 u8 8),Z406,Z406⟩,⟨(R u94 Z1135 94),(R (R (R Z6614 u52 52) u104 104) u116 116),(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨(R u121 Z2093 121),Z7340,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z2981 121)⟩,⟨⟨Z608,(R Z5294 u56 56),Z608,Z608⟩,⟨Z1307,Z6781,Z1307,Z1307⟩,⟨(R u110 (R u101 Z2311 101) 110),(R (R Z7557 u52 52) u116 116),(R u110 (R u101 Z2311 101) 110),(R u110 (R u101 Z2311 101) 110)⟩,Z3276⟩,⟨⟨Z765,Z6010,Z765,Z765⟩,⟨(R u94 Z1533 94),(R (R Z6942 u52 52) u116 116),(R u94 Z1533 94),(R u94 Z1533 94)⟩,(R u121 Z2529 121),Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3579,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z799 u8 8),Z6082,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u27 Z1559 27),(R Z7014 u104 104),(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R Z2591 u116 116)⟩,⟨⟨Z247,Z3835,Z247,Z247⟩,⟨Z1006,Z6330,Z1006,Z1006⟩,⟨(R u99 Z1848 99),Z7203,(R u99 Z1848 99),(R u99 Z1848 99)⟩,Z2889⟩,⟨⟨Z480,(R Z4857 u8 8),Z480,Z480⟩,⟨Z1180,(R (R Z6696 u52 52) u116 116),Z1180,Z1180⟩,⟨(R u108 Z2159 108),Z7399,(R u108 Z2159 108),(R u108 Z2159 108)⟩,(R u57 Z3118 57)⟩,⟨⟨(R Z670 u69 69),(R Z5504 u56 56),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1382 91),Z6843,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2382,(R (R Z7684 u52 52) u116 116),Z2382,Z2382⟩,Z3337⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3641,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z852 u21 21),Z6130,(R Z852 u21 21),(R Z852 u21 21)⟩,⟨(R u91 Z1597 91),Z7056,(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u101 Z2734 101)⟩,⟨⟨(R Z323 u8 8),Z3882,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R Z1041 u116 116),(R (R Z6386 u52 52) u116 116),(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u101 (R (R Z1904 u69 69) u97 97) 101),Z7256,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u101 (R (R Z1904 u69 69) u97 97) 101)⟩,(R u121 Z2930 121)⟩,⟨⟨(R u91 Z541 91),(R Z4933 u56 56),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R (R Z1226 u8 8) u56 56),Z6731,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u108 Z2253 108),(R Z7463 u104 104),(R u108 Z2253 108),(R u108 Z2253 108)⟩,(R u94 Z3197 94)⟩,⟨⟨(R u110 (R u94 Z707 94) 110),(R Z5848 u56 56),(R u110 (R u94 Z707 94) 110),(R u110 (R u94 Z707 94) 110)⟩,⟨(R u27 Z1400 27),(R (R Z6880 u52 52) u116 116),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2431,(R Z7810 u104 104),Z2431,Z2431⟩,Z3385⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3707,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z907,(R Z6203 u104 104),Z907,Z907⟩,⟨(R u94 Z1644 94),Z7108,(R u94 Z1644 94),(R u94 Z1644 94)⟩,Z2780⟩,⟨⟨Z384,(R Z4737 u8 8),Z384,Z384⟩,⟨(R u94 (R u85 Z1123 85) 94),Z6550,(R u94 (R u85 Z1123 85) 94),(R u94 (R u85 Z1123 85) 94)⟩,⟨(R u101 (R u99 Z1997 99) 101),Z7308,(R u101 (R u99 Z1997 99) 101),(R u101 (R u99 Z1997 99) 101)⟩,(R u57 Z2951 57)⟩,⟨⟨Z592,(R Z5174 u56 56),Z592,Z592⟩,⟨Z1250,(R (R Z6760 u52 52) u116 116),Z1250,Z1250⟩,⟨(R u108 Z2274 108),Z7511,(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3258⟩,⟨⟨Z739,Z5966,Z739,Z739⟩,⟨(R u94 Z1476 94),(R (R Z6913 u52 52) u116 116),(R u94 Z1476 94),(R u94 Z1476 94)⟩,(R u110 (R u108 Z2473 108) 110),Z3446⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3780,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u27 Z945 27),Z6276,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1752,(R (R Z7167 u52 52) u116 116),Z1752,Z1752⟩,(R Z2830 u56 56)⟩,⟨⟨(R u65 Z434 65),(R Z4784 u8 8),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u94 Z1139 94),(R Z6620 u104 104),(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨(R Z2112 u97 97),Z7359,(R Z2112 u97 97),(R Z2112 u97 97)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z612,(R Z5323 u56 56),Z612,Z612⟩,⟨(R u94 Z1344 94),Z6790,(R u94 Z1344 94),(R u94 Z1344 94)⟩,⟨(R u101 Z2320 101),(R (R Z7562 u52 52) u116 116),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3291⟩,⟨⟨Z772,(R (R Z6016 u52 52) u116 116),Z772,Z772⟩,⟨(R u94 Z1537 94),(R (R Z6955 u52 52) u116 116),(R u94 Z1537 94),(R u94 Z1537 94)⟩,Z2548,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3546,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z777,Z6032,Z777,Z777⟩,⟨(R u94 Z1544 94),(R (R Z6978 u52 52) u116 116),(R u94 Z1544 94),(R u94 Z1544 94)⟩,(R Z2565 u52 52)⟩,⟨⟨Z180,Z3811,Z180,Z180⟩,⟨(R u91 Z973 91),Z6286,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R Z1763 u97 97),Z7178,(R Z1763 u97 97),(R Z1763 u97 97)⟩,Z2839⟩,⟨⟨(R u65 Z450 65),(R Z4807 u8 8),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1156,(R (R Z6675 u52 52) u116 116),Z1156,Z1156⟩,⟨(R Z2141 u44 44),(R Z7374 u104 104),(R Z2141 u44 44),(R Z2141 u44 44)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z642,(R Z5404 u56 56),Z642,Z642⟩,⟨(R u94 Z1352 94),(R Z6798 u104 104),(R u94 Z1352 94),(R u94 Z1352 94)⟩,⟨(R u110 Z2367 110),(R (R Z7648 u52 52) u116 116),(R u110 Z2367 110),(R u110 Z2367 110)⟩,Z3311⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3613,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z811,(R (R Z6088 u52 52) u116 116),Z811,Z811⟩,⟨(R u27 Z1570 27),(R (R Z7031 u52 52) u116 116),(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R (R Z2618 u35 35) u52 52)⟩,⟨⟨Z285,Z3859,Z285,Z285⟩,⟨Z1018,Z6338,Z1018,Z1018⟩,⟨(R u37 Z1881 37),Z7212,(R u37 Z1881 37),(R u37 Z1881 37)⟩,(R (R Z2908 u104 104) u116 116)⟩,⟨⟨Z496,(R (R Z4885 u8 8) u56 56),Z496,Z496⟩,⟨(R u85 Z1188 85),Z6713,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R (R Z2194 u35 35) u44 44),Z7408,(R (R Z2194 u35 35) u44 44),(R (R Z2194 u35 35) u44 44)⟩,(R u121 Z3143 121)⟩,⟨⟨Z682,(R Z5648 u56 56),Z682,Z682⟩,⟨(R u91 Z1388 91),(R Z6858 u104 104),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2392,(R Z7747 u104 104),Z2392,Z2392⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3661,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u85 (R u65 Z875 65) 85),(R (R Z6156 u52 52) u116 116),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1615,Z7068,Z1615,Z1615⟩,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z336,(R Z3999 u8 8),Z336,Z336⟩,⟨(R u85 (R Z1089 u69 69) 85),(R Z6461 u104 104),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u110 (R u101 Z1940 101) 110),(R Z7271 u104 104),(R u110 (R u101 Z1940 101) 110),(R u110 (R u101 Z1940 101) 110)⟩,(R u121 Z2936 121)⟩,⟨⟨(R u91 Z557 91),Z5020,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1234,Z6743,Z1234,Z1234⟩,⟨(R u108 Z2259 108),(R (R Z7479 u52 52) u116 116),(R u108 Z2259 108),(R u108 Z2259 108)⟩,(R u94 Z3202 94)⟩,⟨⟨(R u110 (R u94 Z713 94) 110),(R Z5857 u56 56),(R u110 (R u94 Z713 94) 110),(R u110 (R u94 Z713 94) 110)⟩,⟨(R u91 Z1423 91),Z6891,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2443,(R Z7815 u104 104),Z2443,Z2443⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3733,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z920,Z6224,Z920,Z920⟩,⟨Z1649,(R Z7129 u104 104),Z1649,Z1649⟩,Z2800⟩,⟨⟨Z393,(R Z4754 u8 8),Z393,Z393⟩,⟨(R u85 Z1128 85),Z6566,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R (R Z2033 u8 8) u38 38),Z7317,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,(R u121 Z2973 121)⟩,⟨⟨(R u108 Z600 108),Z5193,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z6771 u104 104),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u37 Z2291 37),Z7529,(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3264⟩,⟨⟨Z754,Z5984,Z754,Z754⟩,⟨(R u85 Z1487 85),(R (R Z6928 u52 52) u116 116),(R u85 Z1487 85),(R u85 Z1487 85)⟩,(R u57 Z2490 57),Z3469⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3564,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z784,Z6046,Z784,Z784⟩,⟨(R u94 Z1549 94),Z6996,(R u94 Z1549 94),(R u94 Z1549 94)⟩,Z2584⟩,⟨⟨Z190,Z3818,Z190,Z190⟩,⟨Z989,Z6309,Z989,Z989⟩,⟨(R u99 (R Z1814 u97 97) 99),Z7186,(R u99 (R Z1814 u97 97) 99),(R u99 (R Z1814 u97 97) 99)⟩,Z2845⟩,⟨⟨Z463,(R Z4827 u8 8),Z463,Z463⟩,⟨Z1168,(R (R Z6689 u52 52) u116 116),Z1168,Z1168⟩,⟨(R u110 Z2148 110),Z7389,(R u110 Z2148 110),(R u110 Z2148 110)⟩,(R u108 Z3097 108)⟩,⟨⟨Z654,(R Z5460 u56 56),Z654,Z654⟩,⟨(R u27 Z1368 27),Z6805,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u110 Z2375 110),(R Z7664 u104 104),(R u110 Z2375 110),(R u110 Z2375 110)⟩,Z3315⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3618,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z824,Z6098,Z824,Z824⟩,⟨(R u91 Z1584 91),Z7041,(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2700⟩,⟨⟨(R Z296 u69 69),Z3868,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1029,(R Z6369 u104 104),Z1029,Z1029⟩,⟨(R (R u37 Z1888 37) u38 38),(R (R Z7234 u52 52) u116 116),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,(R u57 Z2918 57)⟩,⟨⟨Z507,(R (R Z4898 u8 8) u56 56),Z507,Z507⟩,⟨Z1194,Z6721,Z1194,Z1194⟩,⟨(R u108 (R u99 Z2205 99) 108),Z7431,(R u108 (R u99 Z2205 99) 108),(R u108 (R u99 Z2205 99) 108)⟩,Z3160⟩,⟨⟨Z699,Z5735,Z699,Z699⟩,⟨(R u91 Z1392 91),(R Z6862 u104 104),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2406,Z7762,Z2406,Z2406⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3670,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z887,Z6172,Z887,Z887⟩,⟨(R Z1629 u30 30),(R (R Z7078 u52 52) u116 116),(R Z1629 u30 30),(R Z1629 u30 30)⟩,Z2760⟩,⟨⟨(R Z348 u69 69),(R Z4353 u56 56),(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u85 (R Z1094 u69 69) 85),(R (R Z6477 u52 52) u116 116),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u37 Z1961 37),(R (R Z7288 u52 52) u116 116),(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u121 Z2941 121)⟩,⟨⟨Z576,(R Z5053 u56 56),Z576,Z576⟩,⟨Z1239,Z6747,Z1239,Z1239⟩,⟨(R u108 Z2264 108),(R (R Z7485 u52 52) u116 116),(R u108 Z2264 108),(R u108 Z2264 108)⟩,Z3219⟩,⟨⟨(R u110 (R u94 Z717 94) 110),(R (R Z5938 u52 52) u116 116),(R u110 (R u94 Z717 94) 110),(R u110 (R u94 Z717 94) 110)⟩,⟨(R u91 Z1427 91),Z6899,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R (R Z2456 u44 44) u46 46),(R (R Z7845 u52 52) u116 116),(R (R Z2456 u44 44) u46 46),(R (R Z2456 u44 44) u46 46)⟩,Z3432⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3754,(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨Z931,Z6247,Z931,Z931⟩,⟨Z1657,Z7135,Z1657,Z1657⟩,Z2804⟩,⟨⟨(R Z403 u104 104),(R Z4769 u8 8),(R Z403 u104 104),(R Z403 u104 104)⟩,⟨(R u94 Z1132 94),(R Z6611 u104 104),(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨(R u57 Z2067 57),(R Z7335 u104 104),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u121 Z2978 121)⟩,⟨⟨Z605,Z5216,Z605,Z605⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6777,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u110 (R u101 Z2304 101) 110),(R Z7543 u104 104),(R u110 (R u101 Z2304 101) 110),(R u110 (R u101 Z2304 101) 110)⟩,Z3270⟩,⟨⟨Z760,(R Z5999 u104 104),Z760,Z760⟩,⟨(R u94 Z1529 94),Z6936,(R u94 Z1529 94),(R u94 Z1529 94)⟩,(R u121 Z2516 121),Z3483⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3572,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z793,Z6064,Z793,Z793⟩,⟨Z1553,Z7000,Z1553,Z1553⟩,(R Z2588 u116 116)⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3825,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1000,(R Z6318 u104 104),Z1000,Z1000⟩,⟨Z1831,(R Z7194 u104 104),Z1831,Z1831⟩,Z2856⟩,⟨⟨Z472,(R (R Z4845 u8 8) u56 56),Z472,Z472⟩,⟨(R u85 Z1176 85),(R (R Z6693 u52 52) u116 116),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u110 (R u108 Z2156 108) 110),(R (R Z7394 u52 52) u116 116),(R u110 (R u108 Z2156 108) 110),(R u110 (R u108 Z2156 108) 110)⟩,(R u57 Z3112 57)⟩,⟨⟨(R Z666 u69 69),(R Z5490 u56 56),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1379 91),(R (R Z6825 u52 52) u116 116),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u110 Z2379 110),Z7680,(R u110 Z2379 110),(R u110 Z2379 110)⟩,Z3321⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3635,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z828,Z6114,Z828,Z828⟩,⟨(R u91 Z1591 91),Z7050,(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u37 Z2714 37)⟩,⟨⟨Z317,Z3879,Z317,Z317⟩,⟨(R Z1038 u116 116),Z6381,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u101 Z1895 101),Z7252,(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u57 Z2925 57)⟩,⟨⟨Z511,(R Z4902 u8 8),Z511,Z511⟩,⟨Z1206,Z6728,Z1206,Z1206⟩,⟨(R u108 Z2250 108),(R (R Z7449 u52 52) u116 116),(R u108 Z2250 108),(R u108 Z2250 108)⟩,(R u110 Z3192 110)⟩,⟨⟨(R u110 Z704 110),(R Z5813 u56 56),(R u110 Z704 110),(R u110 Z704 110)⟩,⟨(R u27 Z1396 27),Z6877,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2427,Z7768,Z2427,Z2427⟩,Z3380⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3692,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z898,Z6194,Z898,Z898⟩,⟨Z1641,(R (R Z7091 u52 52) u116 116),Z1641,Z1641⟩,(R (R Z2776 u38 38) u56 56)⟩,⟨⟨Z380,(R Z4659 u56 56),Z380,Z380⟩,⟨Z1111,Z6483,Z1111,Z1111⟩,⟨(R u37 Z1974 37),Z7295,(R u37 Z1974 37),(R u37 Z1974 37)⟩,Z2946⟩,⟨⟨(R Z588 u44 44),(R Z5098 u56 56),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1247,Z6754,Z1247,Z1247⟩,⟨(R u108 Z2270 108),(R (R Z7508 u52 52) u116 116),(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z3246⟩,⟨⟨Z729,Z5960,Z729,Z729⟩,⟨(R (R Z1468 u21 21) u30 30),Z6907,(R (R Z1468 u21 21) u30 30),(R (R Z1468 u21 21) u30 30)⟩,⟨(R u110 Z2465 110),(R (R Z7850 u52 52) u116 116),(R u110 Z2465 110),(R u110 Z2465 110)⟩,Z3441⟩⟩,⟨⟨⟨Z161,Z3760,Z161,Z161⟩,⟨Z935,(R Z6261 u104 104),Z935,Z935⟩,⟨(R Z1734 u38 38),(R (R Z7163 u52 52) u116 116),(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R Z2827 u56 56)⟩,⟨⟨(R u1 Z411 1),(R Z4777 u8 8),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u94 Z1136 94),(R (R (R Z6615 u52 52) u104 104) u116 116),(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨(R u121 Z2096 121),(R Z7354 u104 104),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u121 Z2982 121)⟩,⟨⟨(R u108 Z609 108),(R Z5299 u56 56),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R Z1329 u30 30),Z6783,(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨(R u101 Z2313 101),Z7558,(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3277⟩,⟨⟨Z768,(R (R Z6013 u52 52) u116 116),Z768,Z768⟩,⟨(R u94 Z1534 94),Z6945,(R u94 Z1534 94),(R u94 Z1534 94)⟩,(R Z2537 u97 97),Z3496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3589,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z801 u8 8),Z6084,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u27 Z1560 27),(R Z7015 u104 104),(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2592⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3839,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R Z1011 u52 52),(R (R Z6333 u52 52) u116 116),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u108 (R u99 Z1853 99) 108),Z7205,(R u108 (R u99 Z1853 99) 108),(R u108 (R u99 Z1853 99) 108)⟩,Z2894⟩,⟨⟨Z481,(R Z4858 u8 8),Z481,Z481⟩,⟨Z1182,(R (R Z6697 u52 52) u116 116),Z1182,Z1182⟩,⟨(R u110 Z2160 110),Z7401,(R u110 Z2160 110),(R u110 Z2160 110)⟩,(R u121 Z3132 121)⟩,⟨⟨Z671,(R Z5505 u56 56),Z671,Z671⟩,⟨(R u91 Z1383 91),(R (R Z6844 u52 52) u116 116),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2385,(R Z7743 u104 104),Z2385,Z2385⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3652,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u65 Z859 65),Z6132,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u91 Z1598 91),Z7058,(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R Z324 u8 8),Z3883,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u85 Z1069 85),(R (R Z6387 u52 52) u116 116),(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R u110 (R u101 Z1936 101) 110),(R Z7267 u104 104),(R u110 (R u101 Z1936 101) 110),(R u110 (R u101 Z1936 101) 110)⟩,(R u121 Z2931 121)⟩,⟨⟨(R u91 Z544 91),Z4937,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R (R Z1227 u8 8) u56 56),Z6732,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u108 Z2254 108),(R (R (R Z7464 u52 52) u104 104) u116 116),(R u108 Z2254 108),(R u108 Z2254 108)⟩,(R u110 Z3198 110)⟩,⟨⟨(R u94 Z709 94),(R Z5849 u56 56),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R u27 Z1401 27),Z6881,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2432,(R Z7811 u104 104),Z2432,Z2432⟩,Z3386⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3708,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z908,(R Z6204 u104 104),Z908,Z908⟩,⟨(R u94 Z1645 94),Z7113,(R u94 Z1645 94),(R u94 Z1645 94)⟩,Z2781⟩,⟨⟨Z385,(R Z4738 u8 8),Z385,Z385⟩,⟨(R u85 Z1124 85),(R (R Z6554 u52 52) u116 116),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u101 Z1998 101),Z7310,(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u57 Z2952 57)⟩,⟨⟨Z593,(R Z5179 u56 56),Z593,Z593⟩,⟨Z1251,Z6761,Z1251,Z1251⟩,⟨(R u108 Z2275 108),(R Z7523 u104 104),(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3259⟩,⟨⟨Z742,Z5969,Z742,Z742⟩,⟨(R u94 Z1477 94),Z6916,(R u94 Z1477 94),(R u94 Z1477 94)⟩,(R u110 (R u108 Z2474 108) 110),Z3449⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3784,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u91 Z964 91),(R (R Z6277 u52 52) u116 116),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R Z1759 u97 97),(R (R Z7168 u52 52) u116 116),(R Z1759 u97 97),(R Z1759 u97 97)⟩,(R Z2831 u56 56)⟩,⟨⟨(R u65 Z437 65),(R Z4789 u8 8),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1140,(R Z6622 u104 104),Z1140,Z1140⟩,⟨Z2117,Z7360,Z2117,Z2117⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z618,(R Z5369 u56 56),Z618,Z618⟩,⟨(R u94 Z1345 94),Z6791,(R u94 Z1345 94),(R u94 Z1345 94)⟩,⟨(R u101 Z2322 101),(R (R Z7563 u52 52) u116 116),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3298⟩,⟨⟨Z773,Z6018,Z773,Z773⟩,⟨(R u94 Z1539 94),Z6957,(R u94 Z1539 94),(R u94 Z1539 94)⟩,Z2558,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3550,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z778,Z6038,Z778,Z778⟩,⟨(R u94 Z1546 94),Z6979,(R u94 Z1546 94),(R u94 Z1546 94)⟩,Z2573⟩,⟨⟨Z184,Z3813,Z184,Z184⟩,⟨(R u91 Z977 91),Z6293,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u99 Z1799 99),(R Z7180 u104 104),(R u99 Z1799 99),(R u99 Z1799 99)⟩,Z2841⟩,⟨⟨Z455,(R (R Z4809 u8 8) u56 56),Z455,Z455⟩,⟨Z1157,(R (R Z6676 u52 52) u116 116),Z1157,Z1157⟩,⟨(R u110 (R u108 Z2144 108) 110),(R Z7375 u104 104),(R u110 (R u108 Z2144 108) 110),(R u110 (R u108 Z2144 108) 110)⟩,(R Z3074 u52 52)⟩,⟨⟨Z643,(R Z5412 u56 56),Z643,Z643⟩,⟨Z1357,Z6801,Z1357,Z1357⟩,⟨(R u110 Z2370 110),Z7649,(R u110 Z2370 110),(R u110 Z2370 110)⟩,Z3312⟩⟩,⟨⟨⟨Z35,Z3614,Z35,Z35⟩,⟨Z812,Z6090,Z812,Z812⟩,⟨(R u27 Z1571 27),(R (R Z7032 u52 52) u116 116),(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R u99 Z2632 99)⟩,⟨⟨Z287,Z3860,Z287,Z287⟩,⟨Z1021,Z6342,Z1021,Z1021⟩,⟨(R u37 Z1882 37),Z7213,(R u37 Z1882 37),(R u37 Z1882 37)⟩,(R Z2909 u104 104)⟩,⟨⟨Z501,(R (R Z4890 u8 8) u56 56),Z501,Z501⟩,⟨(R u85 Z1189 85),Z6714,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u108 Z2197 108),(R Z7426 u104 104),(R u108 Z2197 108),(R u108 Z2197 108)⟩,(R u121 Z3144 121)⟩,⟨⟨(R (R Z694 u30 30) u46 46),(R Z5649 u56 56),(R (R Z694 u30 30) u46 46),(R (R Z694 u30 30) u46 46)⟩,⟨(R u91 Z1389 91),(R (R (R Z6859 u52 52) u104 104) u116 116),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2398,(R (R Z7759 u52 52) u116 116),Z2398,Z2398⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3663,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z883,Z6157,Z883,Z883⟩,⟨Z1623,Z7070,Z1623,Z1623⟩,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z343,(R (R Z4033 u8 8) u56 56),Z343,Z343⟩,⟨(R u85 (R Z1091 u69 69) 85),(R Z6462 u104 104),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u101 Z1941 101),(R (R Z7283 u52 52) u116 116),(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R u121 Z2938 121)⟩,⟨⟨Z565,(R Z5038 u56 56),Z565,Z565⟩,⟨Z1235,(R (R Z6744 u52 52) u116 116),Z1235,Z1235⟩,⟨(R u108 Z2260 108),Z7481,(R u108 Z2260 108),(R u108 Z2260 108)⟩,(R u110 (R u94 Z3203 94) 110)⟩,⟨⟨(R u94 Z714 94),(R Z5858 u56 56),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R u91 Z1424 91),(R Z6893 u104 104),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2444,(R Z7816 u104 104),Z2444,Z2444⟩,Z3413⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3739,(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨Z921,Z6236,Z921,Z921⟩,⟨Z1650,Z7132,Z1650,Z1650⟩,Z2801⟩,⟨⟨Z396,(R Z4755 u8 8),Z396,Z396⟩,⟨(R u94 (R u85 Z1129 85) 94),Z6568,(R u94 (R u85 Z1129 85) 94),(R u94 (R u85 Z1129 85) 94)⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),Z7318,(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,(R u121 Z2974 121)⟩,⟨⟨Z602,Z5202,Z602,Z602⟩,⟨(R u57 (R u27 Z1269 27) 57),Z6774,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u37 Z2294 37),Z7530,(R u37 Z2294 37),(R u37 Z2294 37)⟩,Z3265⟩,⟨⟨Z755,Z5990,Z755,Z755⟩,⟨(R u85 Z1488 85),Z6930,(R u85 Z1488 85),(R u85 Z1488 85)⟩,(R u57 Z2493 57),Z3470⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3568,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z787,Z6061,Z787,Z787⟩,⟨(R u94 Z1550 94),(R (R Z6997 u52 52) u116 116),(R u94 Z1550 94),(R u94 Z1550 94)⟩,Z2585⟩,⟨⟨Z191,Z3820,Z191,Z191⟩,⟨Z990,Z6310,Z990,Z990⟩,⟨(R u99 (R Z1815 u97 97) 99),Z7187,(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,Z2850⟩,⟨⟨Z466,(R (R Z4834 u8 8) u56 56),Z466,Z466⟩,⟨(R Z1169 u21 21),(R (R Z6690 u52 52) u116 116),(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u110 Z2150 110),Z7390,(R u110 Z2150 110),(R u110 Z2150 110)⟩,(R Z3100 u116 116)⟩,⟨⟨Z656,(R Z5477 u56 56),Z656,Z656⟩,⟨(R u27 Z1369 27),Z6819,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u110 Z2376 110),(R Z7665 u104 104),(R u110 Z2376 110),(R u110 Z2376 110)⟩,Z3316⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3620,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z825,Z6100,Z825,Z825⟩,⟨(R u91 Z1585 91),Z7043,(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u37 Z2703 37)⟩,⟨⟨(R Z297 u69 69),Z3873,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1032,(R Z6370 u104 104),Z1032,Z1032⟩,⟨(R u101 Z1889 101),Z7235,(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R u57 Z2919 57)⟩,⟨⟨Z508,(R (R Z4899 u8 8) u56 56),Z508,Z508⟩,⟨Z1199,(R Z6723 u104 104),Z1199,Z1199⟩,⟨(R u99 Z2207 99),Z7432,(R u99 Z2207 99),(R u99 Z2207 99)⟩,(R (R Z3181 u30 30) u46 46)⟩,⟨⟨(R u94 Z700 94),Z5736,(R u94 Z700 94),(R u94 Z700 94)⟩,⟨(R u91 Z1393 91),(R (R Z6874 u52 52) u116 116),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2407,(R (R Z7763 u52 52) u116 116),Z2407,Z2407⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3689,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z890,Z6176,Z890,Z890⟩,⟨Z1631,Z7083,Z1631,Z1631⟩,Z2762⟩,⟨⟨(R Z349 u69 69),(R Z4355 u56 56),(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z1095,(R (R Z6478 u52 52) u116 116),Z1095,Z1095⟩,⟨(R u37 Z1962 37),(R (R Z7289 u52 52) u116 116),(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u121 Z2942 121)⟩,⟨⟨Z577,(R Z5069 u56 56),Z577,Z577⟩,⟨Z1240,Z6749,Z1240,Z1240⟩,⟨(R u108 Z2265 108),Z7486,(R u108 Z2265 108),(R u108 Z2265 108)⟩,Z3233⟩,⟨⟨Z724,Z5954,Z724,Z724⟩,⟨(R u91 Z1428 91),Z6900,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R (R Z2458 u44 44) u46 46),Z7846,(R (R Z2458 u44 44) u46 46),(R (R Z2458 u44 44) u46 46)⟩,Z3433⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3756,(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨Z932,Z6248,Z932,Z932⟩,⟨(R u37 (R u1 Z1666 1) 37),Z7136,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,Z2805⟩,⟨⟨(R Z404 u104 104),(R Z4771 u8 8),(R Z404 u104 104),(R Z404 u104 104)⟩,⟨Z1133,(R Z6612 u104 104),Z1133,Z1133⟩,⟨(R u57 Z2070 57),Z7338,(R u57 Z2070 57),(R u57 Z2070 57)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u108 Z606 108),(R Z5218 u56 56),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6778,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u110 (R u101 Z2307 101) 110),(R Z7544 u104 104),(R u110 (R u101 Z2307 101) 110),(R u110 (R u101 Z2307 101) 110)⟩,Z3271⟩,⟨⟨Z761,(R Z6000 u104 104),Z761,Z761⟩,⟨(R u94 Z1530 94),(R Z6938 u104 104),(R u94 Z1530 94),(R u94 Z1530 94)⟩,(R u121 Z2519 121),Z3489⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3575,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z796,(R Z6070 u104 104),Z796,Z796⟩,⟨(R u27 Z1554 27),(R Z7011 u104 104),(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R Z2589 u116 116)⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3830,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1001,(R Z6319 u104 104),Z1001,Z1001⟩,⟨(R (R (R Z1843 u35 35) u44 44) u52 52),(R (R Z7198 u52 52) u116 116),(R (R (R Z1843 u35 35) u44 44) u52 52),(R (R (R Z1843 u35 35) u44 44) u52 52)⟩,Z2858⟩,⟨⟨Z475,(R (R Z4855 u8 8) u56 56),Z475,Z475⟩,⟨(R u85 Z1177 85),(R (R Z6694 u52 52) u116 116),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u108 Z2157 108),Z7395,(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R u57 Z3116 57)⟩,⟨⟨(R Z668 u69 69),Z5493,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1380 91),Z6827,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u110 Z2380 110),(R (R Z7682 u52 52) u116 116),(R u110 Z2380 110),(R u110 Z2380 110)⟩,Z3322⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3637,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z829,Z6116,Z829,Z829⟩,⟨(R u91 Z1592 91),Z7051,(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u101 Z2729 101)⟩,⟨⟨(R Z321 u8 8),Z3880,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R Z1039 u116 116),Z6382,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u101 Z1896 101),(R (R Z7253 u52 52) u116 116),(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u57 Z2928 57)⟩,⟨⟨(R u27 Z518 27),(R Z4903 u8 8),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R (R Z1224 u8 8) u56 56),Z6729,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u108 Z2251 108),Z7451,(R u108 Z2251 108),(R u108 Z2251 108)⟩,(R u110 (R u94 Z3194 94) 110)⟩,⟨⟨(R u94 Z705 94),(R Z5824 u56 56),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u27 Z1397 27),(R (R Z6878 u52 52) u116 116),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2429,(R (R (R Z7808 u52 52) u104 104) u116 116),Z2429,Z2429⟩,Z3382⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3694,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z904,(R Z6201 u104 104),Z904,Z904⟩,⟨Z1642,Z7092,Z1642,Z1642⟩,(R (R Z2777 u38 38) u56 56)⟩,⟨⟨Z381,(R Z4733 u8 8),Z381,Z381⟩,⟨Z1114,(R Z6538 u104 104),Z1114,Z1114⟩,⟨(R u101 (R u99 Z1995 99) 101),Z7297,(R u101 (R u99 Z1995 99) 101),(R u101 (R u99 Z1995 99) 101)⟩,(R u57 Z2949 57)⟩,⟨⟨(R Z590 u44 44),(R Z5134 u56 56),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1248,(R Z6756 u104 104),Z1248,Z1248⟩,⟨(R u108 Z2271 108),Z7509,(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3251⟩,⟨⟨Z732,Z5962,Z732,Z732⟩,⟨(R (R Z1469 u21 21) u30 30),(R Z6909 u104 104),(R (R Z1469 u21 21) u30 30),(R (R Z1469 u21 21) u30 30)⟩,⟨(R u108 Z2467 108),(R (R Z7851 u52 52) u116 116),(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3443⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3763,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u27 Z938 27),(R Z6262 u104 104),(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R Z1735 u38 38),Z7164,(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R Z2828 u56 56)⟩,⟨⟨(R u1 Z415 1),(R Z4778 u8 8),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1137,(R (R (R Z6616 u52 52) u104 104) u116 116),Z1137,Z1137⟩,⟨(R u121 Z2100 121),Z7357,(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u108 Z610 108),(R Z5309 u56 56),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R Z1330 u30 30),(R Z6785 u104 104),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u101 Z2316 101),Z7559,(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3280⟩,⟨⟨Z770,(R (R Z6014 u52 52) u116 116),Z770,Z770⟩,⟨(R u94 Z1535 94),Z6949,(R u94 Z1535 94),(R u94 Z1535 94)⟩,Z2541,Z3508⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3591,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z802 u8 8),(R (R Z6085 u52 52) u116 116),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u27 Z1564 27),(R (R Z7027 u52 52) u116 116),(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R Z2593 u116 116)⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3840,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R Z1013 u52 52),(R (R Z6334 u52 52) u116 116),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u108 Z1859 108),(R Z7207 u104 104),(R u108 Z1859 108),(R u108 Z1859 108)⟩,Z2900⟩,⟨⟨Z484,(R (R Z4864 u8 8) u56 56),Z484,Z484⟩,⟨Z1184,(R (R Z6698 u52 52) u116 116),Z1184,Z1184⟩,⟨(R u110 Z2161 110),(R Z7403 u104 104),(R u110 Z2161 110),(R u110 Z2161 110)⟩,(R u121 Z3136 121)⟩,⟨⟨Z672,(R Z5568 u56 56),Z672,Z672⟩,⟨(R u91 Z1384 91),Z6845,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2386,(R (R (R Z7744 u52 52) u104 104) u116 116),Z2386,Z2386⟩,Z3340⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3653,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z6138 u104 104),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1603,(R Z7060 u104 104),Z1603,Z1603⟩,(R u101 Z2738 101)⟩,⟨⟨Z331,Z3886,Z331,Z331⟩,⟨(R u85 Z1070 85),(R (R Z6388 u52 52) u116 116),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u101 Z1937 101),(R (R (R Z7268 u52 52) u104 104) u116 116),(R u101 Z1937 101),(R u101 Z1937 101)⟩,(R u121 Z2932 121)⟩,⟨⟨(R u91 Z550 91),(R Z4948 u56 56),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1230,Z6733,Z1230,Z1230⟩,⟨(R u108 Z2256 108),(R Z7465 u104 104),(R u108 Z2256 108),(R u108 Z2256 108)⟩,(R u94 Z3199 94)⟩,⟨⟨(R u110 Z710 110),Z5850,(R u110 Z710 110),(R u110 Z710 110)⟩,⟨(R u27 Z1402 27),Z6883,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2433,(R (R (R Z7812 u52 52) u104 104) u116 116),Z2433,Z2433⟩,Z3388⟩⟩,⟨⟨⟨(R Z113 u35 35),Z3713,(R Z113 u35 35),(R Z113 u35 35)⟩,⟨Z909,Z6214,Z909,Z909⟩,⟨(R u94 Z1646 94),(R (R Z7114 u52 52) u116 116),(R u94 Z1646 94),(R u94 Z1646 94)⟩,Z2790⟩,⟨⟨Z387,(R (R Z4747 u8 8) u56 56),Z387,Z387⟩,⟨(R u85 Z1125 85),(R (R Z6556 u52 52) u116 116),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u101 Z1999 101),(R Z7312 u104 104),(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u108 Z595 108),(R Z5187 u56 56),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1253,Z6762,Z1253,Z1253⟩,⟨Z2276,Z7526,Z2276,Z2276⟩,Z3260⟩,⟨⟨Z751,Z5970,Z751,Z751⟩,⟨(R u94 (R u85 Z1481 85) 94),Z6920,(R u94 (R u85 Z1481 85) 94),(R u94 (R u85 Z1481 85) 94)⟩,(R u110 Z2477 110),Z3451⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3786,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u91 Z967 91),(R (R Z6278 u52 52) u116 116),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z1760 u97 97),(R (R Z7169 u52 52) u116 116),(R Z1760 u97 97),(R Z1760 u97 97)⟩,Z2832⟩,⟨⟨(R u65 Z441 65),(R Z4793 u8 8),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u94 Z1141 94),(R Z6624 u104 104),(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨Z2126,Z7361,Z2126,Z2126⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z619,(R Z5386 u56 56),Z619,Z619⟩,⟨Z1347,Z6792,Z1347,Z1347⟩,⟨(R u110 Z2359 110),Z7564,(R u110 Z2359 110),(R u110 Z2359 110)⟩,Z3303⟩,⟨⟨Z774,Z6022,Z774,Z774⟩,⟨(R u94 Z1540 94),Z6958,(R u94 Z1540 94),(R u94 Z1540 94)⟩,Z2559,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3551,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z780,Z6040,Z780,Z780⟩,⟨(R u94 Z1547 94),Z6980,(R u94 Z1547 94),(R u94 Z1547 94)⟩,Z2574⟩,⟨⟨Z188,Z3816,Z188,Z188⟩,⟨(R u91 Z980 91),Z6301,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u99 (R Z1812 u97 97) 99),(R (R Z7184 u52 52) u116 116),(R u99 (R Z1812 u97 97) 99),(R u99 (R Z1812 u97 97) 99)⟩,Z2842⟩,⟨⟨Z459,(R Z4820 u8 8),Z459,Z459⟩,⟨Z1158,Z6678,Z1158,Z1158⟩,⟨(R u108 Z2145 108),(R Z7376 u104 104),(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R u108 Z3090 108)⟩,⟨⟨Z644,(R Z5414 u56 56),Z644,Z644⟩,⟨(R u27 Z1362 27),(R (R Z6802 u52 52) u116 116),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u110 Z2371 110),(R Z7662 u104 104),(R u110 Z2371 110),(R u110 Z2371 110)⟩,Z3313⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3615,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z813,Z6094,Z813,Z813⟩,⟨(R u27 Z1572 27),(R (R Z7033 u52 52) u116 116),(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R u99 Z2639 99)⟩,⟨⟨(R Z294 u69 69),Z3861,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1026,Z6362,Z1026,Z1026⟩,⟨(R u37 Z1883 37),Z7228,(R u37 Z1883 37),(R u37 Z1883 37)⟩,(R (R Z2910 u104 104) u116 116)⟩,⟨⟨Z505,(R Z4893 u8 8),Z505,Z505⟩,⟨(R u85 Z1190 85),Z6715,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u108 (R u99 Z2198 99) 108),Z7429,(R u108 (R u99 Z2198 99) 108),(R u108 (R u99 Z2198 99) 108)⟩,Z3155⟩,⟨⟨(R (R Z695 u30 30) u46 46),(R Z5694 u56 56),(R (R Z695 u30 30) u46 46),(R (R Z695 u30 30) u46 46)⟩,⟨(R u91 Z1390 91),(R Z6860 u104 104),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2403,Z7760,Z2403,Z2403⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3666,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z884,Z6159,Z884,Z884⟩,⟨Z1626,Z7072,Z1626,Z1626⟩,Z2753⟩,⟨⟨Z346,(R (R Z4035 u8 8) u56 56),Z346,Z346⟩,⟨(R u85 (R Z1092 u69 69) 85),(R Z6464 u104 104),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨Z1958,Z7284,Z1958,Z1958⟩,(R u121 Z2939 121)⟩,⟨⟨Z566,(R Z5043 u56 56),Z566,Z566⟩,⟨Z1236,Z6745,Z1236,Z1236⟩,⟨(R u108 Z2261 108),(R (R Z7483 u52 52) u116 116),(R u108 Z2261 108),(R u108 Z2261 108)⟩,(R u110 (R u94 Z3204 94) 110)⟩,⟨⟨(R u110 Z715 110),(R Z5859 u56 56),(R u110 Z715 110),(R u110 Z715 110)⟩,⟨(R u91 Z1425 91),Z6896,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2445,(R (R Z7843 u52 52) u116 116),Z2445,Z2445⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3750,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z924,Z6237,Z924,Z924⟩,⟨Z1651,(R (R Z7133 u52 52) u116 116),Z1651,Z1651⟩,Z2802⟩,⟨⟨(R Z401 u104 104),(R (R Z4764 u8 8) u56 56),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u94 (R u85 Z1130 85) 94),(R Z6609 u104 104),(R u94 (R u85 Z1130 85) 94),(R u94 (R u85 Z1130 85) 94)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z7319,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,(R u121 Z2976 121)⟩,⟨⟨Z603,(R Z5204 u56 56),Z603,Z603⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z6775 u52 52) u116 116),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u37 Z2296 37),(R Z7541 u104 104),(R u37 Z2296 37),(R u37 Z2296 37)⟩,Z3267⟩,⟨⟨Z758,(R Z5997 u104 104),Z758,Z758⟩,⟨(R u85 Z1493 85),Z6931,(R u85 Z1493 85),(R u85 Z1493 85)⟩,(R u57 Z2497 57),Z3472⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3569,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z789,Z6062,Z789,Z789⟩,⟨(R u94 Z1551 94),Z6998,(R u94 Z1551 94),(R u94 Z1551 94)⟩,Z2586⟩,⟨⟨Z192,Z3823,Z192,Z192⟩,⟨Z992,Z6312,Z992,Z992⟩,⟨(R u99 (R Z1817 u97 97) 99),Z7188,(R u99 (R Z1817 u97 97) 99),(R u99 (R Z1817 u97 97) 99)⟩,Z2853⟩,⟨⟨Z469,(R Z4835 u8 8),Z469,Z469⟩,⟨(R Z1170 u21 21),(R (R Z6691 u52 52) u116 116),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u110 (R u108 Z2154 108) 110),(R (R Z7392 u52 52) u116 116),(R u110 (R u108 Z2154 108) 110),(R u110 (R u108 Z2154 108) 110)⟩,(R u57 Z3106 57)⟩,⟨⟨Z660,(R Z5484 u56 56),Z660,Z660⟩,⟨(R u27 Z1377 27),(R Z6821 u104 104),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u110 Z2377 110),(R (R Z7678 u52 52) u116 116),(R u110 Z2377 110),(R u110 Z2377 110)⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3632,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z826,Z6102,Z826,Z826⟩,⟨(R u91 Z1586 91),(R Z7045 u104 104),(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u37 Z2708 37)⟩,⟨⟨(R Z298 u69 69),Z3874,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1036,(R Z6371 u104 104),Z1036,Z1036⟩,⟨(R u101 Z1891 101),Z7236,(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u57 Z2921 57)⟩,⟨⟨Z509,(R (R Z4900 u8 8) u56 56),Z509,Z509⟩,⟨Z1201,Z6726,Z1201,Z1201⟩,⟨Z2209,(R Z7445 u104 104),Z2209,Z2209⟩,(R u110 Z3187 110)⟩,⟨⟨(R u110 Z701 110),Z5737,(R u110 Z701 110),(R u110 Z701 110)⟩,⟨Z1394,Z6875,Z1394,Z1394⟩,⟨Z2418,(R (R Z7764 u52 52) u116 116),Z2418,Z2418⟩,Z3376⟩⟩,⟨⟨⟨Z87,Z3690,Z87,Z87⟩,⟨Z894,Z6177,Z894,Z894⟩,⟨(R u94 Z1635 94),Z7085,(R u94 Z1635 94),(R u94 Z1635 94)⟩,Z2771⟩,⟨⟨(R Z350 u69 69),Z4647,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1107,(R (R Z6480 u52 52) u116 116),Z1107,Z1107⟩,⟨(R u37 Z1972 37),Z7290,(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u121 Z2943 121)⟩,⟨⟨Z579,Z5072,Z579,Z579⟩,⟨Z1243,Z6750,Z1243,Z1243⟩,⟨(R u108 Z2266 108),Z7502,(R u108 Z2266 108),(R u108 Z2266 108)⟩,Z3234⟩,⟨⟨Z726,Z5956,Z726,Z726⟩,⟨(R u91 Z1429 91),Z6901,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u110 (R u108 Z2462 108) 110),Z7848,(R u110 (R u108 Z2462 108) 110),(R u110 (R u108 Z2462 108) 110)⟩,Z3434⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3757,(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨Z933,Z6254,Z933,Z933⟩,⟨Z1712,(R (R (R Z7148 u52 52) u104 104) u116 116),Z1712,Z1712⟩,Z2806⟩,⟨⟨(R Z405 u104 104),(R Z4774 u8 8),(R Z405 u104 104),(R Z405 u104 104)⟩,⟨Z1134,(R (R (R Z6613 u52 52) u104 104) u116 116),Z1134,Z1134⟩,⟨(R u57 Z2076 57),(R (R Z7339 u52 52) u116 116),(R u57 Z2076 57),(R u57 Z2076 57)⟩,(R u121 Z2980 121)⟩,⟨⟨(R u108 Z607 108),(R Z5273 u56 56),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6779,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u110 (R u101 Z2310 101) 110),(R Z7545 u104 104),(R u110 (R u101 Z2310 101) 110),(R u110 (R u101 Z2310 101) 110)⟩,Z3274⟩,⟨⟨Z764,Z6009,Z764,Z764⟩,⟨(R u94 Z1532 94),Z6941,(R u94 Z1532 94),(R u94 Z1532 94)⟩,(R u121 Z2525 121),Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3577,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z798 u8 8),(R Z6072 u104 104),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u27 Z1558 27),(R (R (R Z7012 u52 52) u104 104) u116 116),(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R Z2590 u116 116)⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3833,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1003,(R Z6320 u104 104),Z1003,Z1003⟩,⟨(R u108 (R u99 Z1846 99) 108),Z7199,(R u108 (R u99 Z1846 99) 108),(R u108 (R u99 Z1846 99) 108)⟩,Z2887⟩,⟨⟨Z478,(R Z4856 u8 8),Z478,Z478⟩,⟨(R u85 Z1178 85),(R (R Z6695 u52 52) u116 116),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u108 Z2158 108),Z7397,(R u108 Z2158 108),(R u108 Z2158 108)⟩,(R u57 Z3117 57)⟩,⟨⟨(R Z669 u69 69),(R Z5495 u56 56),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1381 91),(R Z6840 u104 104),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u110 Z2381 110),(R (R Z7683 u52 52) u116 116),(R u110 Z2381 110),(R u110 Z2381 110)⟩,Z3327⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3639,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z830,Z6124,Z830,Z830⟩,⟨(R u91 Z1596 91),Z7054,(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u101 Z2732 101)⟩,⟨⟨(R Z322 u8 8),Z3881,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R Z1040 u116 116),(R (R Z6385 u52 52) u116 116),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u101 Z1901 101),Z7255,(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u57 Z2929 57)⟩,⟨⟨(R u27 Z522 27),(R Z4917 u56 56),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R (R Z1225 u8 8) u56 56),Z6730,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u108 Z2252 108),Z7452,(R u108 Z2252 108),(R u108 Z2252 108)⟩,(R u110 Z3196 110)⟩,⟨⟨(R u110 Z706 110),(R Z5839 u56 56),(R u110 Z706 110),(R u110 Z706 110)⟩,⟨(R u27 Z1399 27),(R (R Z6879 u52 52) u116 116),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2430,(R Z7809 u104 104),Z2430,Z2430⟩,Z3384⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3696,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z906,(R Z6202 u104 104),Z906,Z906⟩,⟨(R u94 Z1643 94),Z7093,(R u94 Z1643 94),(R u94 Z1643 94)⟩,(R (R Z2779 u38 38) u56 56)⟩,⟨⟨Z382,(R Z4735 u8 8),Z382,Z382⟩,⟨(R u85 Z1122 85),(R Z6540 u104 104),(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u101 (R u99 Z1996 99) 101),(R (R Z7303 u52 52) u116 116),(R u101 (R u99 Z1996 99) 101),(R u101 (R u99 Z1996 99) 101)⟩,(R u57 Z2950 57)⟩,⟨⟨(R Z591 u44 44),(R Z5144 u56 56),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1249,Z6759,Z1249,Z1249⟩,⟨(R u108 Z2272 108),Z7510,(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3257⟩,⟨⟨Z733,Z5965,Z733,Z733⟩,⟨(R u94 (R u85 Z1475 85) 94),Z6912,(R u94 (R u85 Z1475 85) 94),(R u94 (R u85 Z1475 85) 94)⟩,(R u108 Z2468 108),Z3445⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3776,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u27 Z941 27),(R Z6264 u104 104),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R Z1737 u38 38),Z7165,(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R Z2829 u56 56)⟩,⟨⟨Z429,(R (R Z4780 u8 8) u56 56),Z429,Z429⟩,⟨(R u94 Z1138 94),(R Z6618 u104 104),(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨(R u121 Z2106 121),(R (R Z7358 u52 52) u116 116),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u108 Z611 108),Z5321,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1331,(R (R Z6789 u52 52) u116 116),Z1331,Z1331⟩,⟨(R u101 Z2317 101),(R (R Z7561 u52 52) u116 116),(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R Z3288 u56 56)⟩,⟨⟨Z771,(R (R Z6015 u52 52) u116 116),Z771,Z771⟩,⟨(R u94 Z1536 94),(R Z6951 u104 104),(R u94 Z1536 94),(R u94 Z1536 94)⟩,Z2547,Z3509⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3593,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z805,(R (R Z6086 u52 52) u116 116),Z805,Z805⟩,⟨(R u27 Z1565 27),Z7029,(R u27 Z1565 27),(R u27 Z1565 27)⟩,Z2594⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3841,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R Z1014 u52 52),(R (R Z6335 u52 52) u116 116),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u37 Z1879 37),Z7210,(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R (R Z2906 u104 104) u116 116)⟩,⟨⟨Z485,(R (R Z4872 u8 8) u56 56),Z485,Z485⟩,⟨(R u85 Z1186 85),(R (R Z6700 u52 52) u116 116),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u110 Z2162 110),Z7406,(R u110 Z2162 110),(R u110 Z2162 110)⟩,(R u121 Z3137 121)⟩,⟨⟨Z673,(R Z5634 u56 56),Z673,Z673⟩,⟨(R u91 Z1385 91),Z6846,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2388,(R Z7745 u104 104),Z2388,Z2388⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3654,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u65 Z866 65),(R (R Z6153 u52 52) u116 116),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1606,(R (R Z7064 u52 52) u116 116),Z1606,Z1606⟩,(R u101 Z2740 101)⟩,⟨⟨Z332,Z3891,Z332,Z332⟩,⟨(R u85 Z1073 85),Z6390,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u101 Z1938 101),(R Z7269 u104 104),(R u101 Z1938 101),(R u101 Z1938 101)⟩,(R u121 Z2934 121)⟩,⟨⟨(R u91 Z554 91),(R Z4962 u56 56),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1232,Z6734,Z1232,Z1232⟩,⟨(R u108 Z2257 108),(R Z7466 u104 104),(R u108 Z2257 108),(R u108 Z2257 108)⟩,(R u110 (R u94 Z3200 94) 110)⟩,⟨⟨(R u94 Z711 94),Z5851,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R u27 Z1404 27),Z6886,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2434,(R (R (R Z7813 u52 52) u104 104) u116 116),Z2434,Z2434⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3715,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z910,(R (R Z6218 u52 52) u116 116),Z910,Z910⟩,⟨(R u94 Z1647 94),Z7115,(R u94 Z1647 94),(R u94 Z1647 94)⟩,Z2792⟩,⟨⟨Z390,(R Z4751 u8 8),Z390,Z390⟩,⟨(R u94 (R u85 Z1126 85) 94),Z6558,(R u94 (R u85 Z1126 85) 94),(R u94 (R u85 Z1126 85) 94)⟩,⟨(R u101 Z2000 101),Z7315,(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u57 Z2954 57)⟩,⟨⟨Z596,(R Z5188 u56 56),Z596,Z596⟩,⟨Z1254,Z6763,Z1254,Z1254⟩,⟨(R u37 Z2287 37),(R (R Z7527 u52 52) u116 116),(R u37 Z2287 37),(R u37 Z2287 37)⟩,Z3262⟩,⟨⟨Z752,Z5973,Z752,Z752⟩,⟨(R u94 (R u85 Z1482 85) 94),Z6922,(R u94 (R u85 Z1482 85) 94),(R u94 (R u85 Z1482 85) 94)⟩,(R u108 Z2480 108),Z3456⟩⟩,⟨⟨⟨Z178,Z3789,Z178,Z178⟩,⟨(R u91 Z970 91),(R (R Z6280 u52 52) u116 116),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R Z1761 u97 97),Z7172,(R Z1761 u97 97),(R Z1761 u97 97)⟩,Z2836⟩,⟨⟨(R u65 Z443 65),(R (R Z4795 u8 8) u56 56),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1148,(R (R Z6673 u52 52) u116 116),Z1148,Z1148⟩,⟨Z2137,(R Z7372 u104 104),Z2137,Z2137⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z639,(R Z5393 u56 56),Z639,Z639⟩,⟨(R u94 Z1350 94),Z6794,(R u94 Z1350 94),(R u94 Z1350 94)⟩,⟨(R u110 Z2362 110),(R Z7644 u104 104),(R u110 Z2362 110),(R u110 Z2362 110)⟩,Z3307⟩,⟨⟨Z775,Z6024,Z775,Z775⟩,⟨(R u94 Z1541 94),Z6972,(R u94 Z1541 94),(R u94 Z1541 94)⟩,Z2560,Z3539⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32011 ok32011)
