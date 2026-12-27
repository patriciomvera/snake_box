import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s40538 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 16980599021) (lf 8559982881516640485388) (lf 155653)) (node (lf 1017911383462019235) (lf 1143997877564981272) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 565315) (lf 900805692213264412) (lf 565315) (lf 565315)) (node (lf 141302345490593) (lf 16577511494) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 3154239495) (lf 1157564758855778496) (lf 720654011073822734) (lf 3154239495)) (node (lf 26941055131685) (lf 1008913530189774888) (lf 26941055131685) (lf 26941055131685)) (node (lf 8634058124478226382986) (lf 1144001175226777630) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 9076870067985174806694) (lf 120958292295722) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1261025489527685140) (lf 3391797) (lf 8117288053041151606810) (lf 1261025489527685140)) (node (lf 1482805) (lf 878307492936286266) (lf 1482805) (lf 1482805)) (node (lf 14832804037) (lf 954865381221548076) (lf 14832804037) (lf 14832804037)) (node (lf 1957999) (lf 90169885884436) (lf 1957999) (lf 1957999))) (node (node (lf 86440483642843358226989070) (lf 3391845) (lf 8560289139485441769508) (lf 86440483642843358226989070)) (node (lf 16845856923) (lf 1135024763170685014) (lf 16845856923) (lf 16845856923)) (node (lf 14698569883) (lf 8486403099391829803072) (lf 14698569883) (lf 14698569883)) (node (lf 8121131061) (lf 129754184122416) (lf 8121131061) (lf 8121131061)))) (node (node (node (lf 1335431) (lf 115457138711704186634616894) (lf 792710503452721164) (lf 1335431)) (node (lf 810740302977712260) (lf 878307490923020316) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 8412634141899923931268) (lf 9371729701549977747484) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 57731139264581) (lf 17181892736) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 5436088333) (lf 3260685) (lf 990869989521752078) (lf 5436088333)) (node (lf 61027123585067) (lf 116557561364524) (lf 61027123585067) (lf 61027123585067)) (node (lf 14832738445) (lf 954855485616783400) (lf 14832738445) (lf 14832738445)) (node (lf 66527500738601) (lf 135802974240838) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 85231410240267290920763402) (lf 3350935) (lf 1071941381092147226) (lf 85231410240267290920763402)) (node (lf 516135) (lf 963877535526600768) (lf 516135) (lf 516135)) (node (lf 14967038163) (lf 1008922871206674476) (lf 14967038163) (lf 14967038163)) (node (lf 9372022478413690945710) (lf 107762474844186) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 122606218043535) (lf 3391859) (lf 8560172052492199690288) (lf 122606218043535)) (node (lf 138551351476380) (lf 1035953271707844708) (lf 138551351476380) (lf 138551351476380)) (node (lf 139103322218709) (lf 8486511190180933402696) (lf 139103322218709) (lf 139103322218709)) (node (lf 16443416757) (lf 130855172161606) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 10000375941) (lf 70927023841377) (lf 8117450174931155845132) (lf 10000375941)) (node (lf 11745419399) (lf 1135014318951071772) (lf 11745419399) (lf 11745419399)) (node (lf 8486466154191170060422) (lf 9371846795140289593372) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 130307766132933) (lf 1153057303689166860) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 46732801187861) (lf 3522841) (lf 8560009907512451268628) (lf 46732801187861)) (node (lf 1071961176664227982) (lf 878307492130979886) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14966972559) (lf 8265006128515753967656) (lf 14966972559) (lf 14966972559)) (node (lf 1117020816129425608) (lf 81373255860236) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 51129237069845) (lf 3162443) (lf 8191237162221244547104) (lf 51129237069845)) (node (lf 2023575) (lf 1008916280780783688) (lf 2023575) (lf 2023575)) (node (lf 16711868617) (lf 1117019159478976556) (lf 16711868617) (lf 16711868617)) (node (lf 7315529777) (lf 122056528871456) (lf 7315529777) (lf 7315529777))) (node (node (lf 4362346527) (lf 3441021) (lf 8781541999571487998020) (lf 4362346527)) (node (lf 12819325103) (lf 1144050657881211000) (lf 12819325103) (lf 12819325103)) (node (lf 105785658228184424664186958) (lf 9298167937122211463254) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 16712114409) (lf 140752387571806) (lf 16712114409) (lf 16712114409)))) (node (node (node (lf 106507) (lf 70926620958785) (lf 8707854071681992327180) (lf 106507)) (node (lf 128105521160357) (lf 1116999920575774750) (lf 128105521160357) (lf 128105521160357)) (node (lf 876635) (lf 9150620974244193681436) (lf 876635) (lf 876635)) (node (lf 61029942616135) (lf 135800424103968) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 2080579607) (lf 3408169) (lf 990873288056635412) (lf 2080579607)) (node (lf 401449) (lf 954862086377865268) (lf 401449) (lf 401449)) (node (lf 8043744303020015894674) (lf 9150593959243499175976) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1941613) (lf 84671925010446) (lf 1941613) (lf 1941613))) (node (node (lf 88521223348365) (lf 3178845) (lf 990882084149346340) (lf 88521223348365)) (node (lf 16711622837) (lf 1008922877850550356) (lf 16711622837) (lf 16711622837)) (node (lf 1117010369560772760) (lf 8486403092794760036404) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 2007251) (lf 11811553322) (lf 2007251) (lf 2007251))) (node (node (lf 123705863954585) (lf 878300893584719896) (lf 9445777909713082318918) (lf 123705863954585)) (node (lf 12953575585) (lf 6420223628153316507676) (lf 12953575585) (lf 12953575585)) (node (lf 53332690051153) (lf 12013699092) (lf 53332690051153) (lf 53332690051153)) (node (lf 17114816747) (lf 6493920523659648335884) (lf 17114816747) (lf 17114816747))))) (node (node (node (node (lf 548871) (lf 17249050869) (lf 7305631306099873546252) (lf 548871)) (node (lf 55528357437477) (lf 756690508633669660) (lf 55528357437477) (lf 55528357437477)) (node (lf 1728707) (lf 1026906483658686492) (lf 1728707) (lf 1728707)) (node (lf 17248821409) (lf 2023504) (lf 17248821409) (lf 17248821409))) (node (node (lf 783713206178758790) (lf 3227907) (lf 738668409583337486) (lf 783713206178758790)) (node (lf 59926403964965) (lf 1035935127954047016) (lf 59926403964965) (lf 59926403964965)) (node (lf 7315529805) (lf 9371846796239801221150) (lf 7315529805) (lf 7315529805)) (node (lf 57731273498697) (lf 882803945067020336) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1261038684137005076) (lf 3522869) (lf 84667764391962) (lf 1261038684137005076)) (node (lf 11363716797751741530132) (lf 1008908580441292858) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 14295802005) (lf 1116994970222805036) (lf 14295802005) (lf 14295802005)) (node (lf 7449927727) (lf 108861583835156) (lf 7449927727) (lf 7449927727))) (node (node (lf 105014166282395) (lf 3424615) (lf 1071953475719790634) (lf 105014166282395)) (node (lf 16980123835) (lf 1026943869671735392) (lf 16980123835) (lf 16980123835)) (node (lf 68725718605909) (lf 9371972915721065496640) (lf 68725718605909) (lf 68725718605909)) (node (lf 7852564565) (lf 13153992772) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 1597579) (lf 141304358887615) (lf 1062926485121482764) (lf 1597579)) (node (lf 1026919682161262724) (lf 954870333855924252) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 43435608825863) (lf 8486340029205837201436) (lf 43435608825863) (lf 43435608825863)) (node (lf 57731139018789) (lf 1112477078286237708) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1812111379) (lf 3211535) (lf 5903651739295679725588) (lf 1812111379)) (node (lf 91277957943850287122137102) (lf 123158389325868) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 7449747535) (lf 1144006672784916520) (lf 7449747535) (lf 7449747535)) (node (lf 7047028777) (lf 127555362160720) (lf 7047028777) (lf 7047028777))) (node (node (lf 87421711769747) (lf 3522881) (lf 8707854079378573721626) (lf 87421711769747)) (node (lf 1564857) (lf 1026927930309902400) (lf 1564857) (lf 1564857)) (node (lf 14967038103) (lf 1135023662652096556) (lf 14967038103) (lf 14967038103)) (node (lf 7449976881) (lf 122056126218266) (lf 7449976881) (lf 7449976881))) (node (node (lf 8191210140627843104918) (lf 3375481) (lf 8191246178216592326704) (lf 8191210140627843104918)) (node (lf 4362592287) (lf 1135032463510175844) (lf 4362592287) (lf 4362592287)) (node (lf 139103053717661) (lf 8486529204579442917448) (lf 139103053717661) (lf 139103053717661)) (node (lf 974935) (lf 15570108496) (lf 974935) (lf 974935)))) (node (node (node (lf 13221666949) (lf 70927023808577) (lf 891789697402585100) (lf 13221666949)) (node (lf 1384489) (lf 810734803673841694) (lf 1384489) (lf 1384489)) (node (lf 57729259987013) (lf 8486457122796149047324) (lf 57729259987013) (lf 57729259987013)) (node (lf 128108474179749) (lf 135799216144398) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 83418980840616371656237060) (lf 3277083) (lf 738671708118220820) (lf 83418980840616371656237060)) (node (lf 3288719405) (lf 1008913530592428078) (lf 3288719405) (lf 3288719405)) (node (lf 6510223433) (lf 8486403086197690269736) (lf 6510223433) (lf 6510223433)) (node (lf 1117020816129196200) (lf 9395585036) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 51129505521677) (lf 3293515) (lf 990879885126402080) (lf 51129505521677)) (node (lf 3825639465) (lf 1035937874786959432) (lf 3825639465) (lf 3825639465)) (node (lf 16711950549) (lf 1144052852273938476) (lf 16711950549) (lf 16711950549)) (node (lf 8657707057) (lf 140748226822176) (lf 8657707057) (lf 8657707057))) (node (node (lf 53328528777241) (lf 3359103) (lf 1062957271447371844) (lf 53328528777241)) (node (lf 17114325167) (lf 1026904284635430936) (lf 17114325167) (lf 17114325167)) (node (lf 140202833862871) (lf 9298185957018279116896) (lf 140202833862871) (lf 140202833862871)) (node (lf 17249018041) (lf 130857722298476) (lf 17249018041) (lf 17249018041)))) (node (node (node (lf 1155211) (lf 141304359002337) (lf 9445732841830971326476) (lf 1155211)) (node (lf 1044931881915957412) (lf 92368305225768) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 1794253) (lf 9372080982320913285148) (lf 1794253) (lf 1794253)) (node (lf 131407277777123) (lf 882803944261713956) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 10671562903) (lf 3162411) (lf 1071938082557263892) (lf 10671562903)) (node (lf 105564995961000) (lf 1008905281906409524) (lf 105564995961000) (lf 105564995961000)) (node (lf 64327672045637) (lf 9150611973642008690728) (lf 64327672045637) (lf 64327672045637)) (node (lf 7315693613) (lf 96766553096206) (lf 7315693613) (lf 7315693613))) (node (node (lf 121506840682637) (lf 3293533) (lf 8707655926492527198244) (lf 121506840682637)) (node (lf 12416524441) (lf 1117009268907638868) (lf 12416524441) (lf 12416524441)) (node (lf 6376104027) (lf 8265096210403906191418) (lf 6376104027) (lf 6376104027)) (node (lf 2023603) (lf 14764703786) (lf 2023603) (lf 2023603))) (node (node (lf 123708011454621) (lf 900803497686532120) (lf 1153042459476590672) (lf 123708011454621)) (node (lf 141300197744801) (lf 7822176177757792567324) (lf 141300197744801) (lf 141300197744801)) (node (lf 53332689952801) (lf 16577151002) (lf 53332689952801) (lf 53332689952801)) (node (lf 2072701) (lf 8559955859918876213260) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 77978150488493595035746308) (lf 139104664527069) (lf 8560009903114404757516) (lf 77978150488493595035746308)) (node (lf 88255274414894044026257412) (lf 107212853051420) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 97926090784102505085681668) (lf 1144000075715149852) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7181475939) (lf 16577708126) (lf 7181475939) (lf 7181475939))) (node (node (lf 7600842271574514024582) (lf 3326211) (lf 8707655914397899292686) (lf 7600842271574514024582)) (node (lf 59926672416781) (lf 1135014319756378152) (lf 59926672416781) (lf 59926672416781)) (node (lf 5167947789) (lf 9298122870339612098590) (lf 5167947789) (lf 5167947789)) (node (lf 7047274537) (lf 1112516663121346608) (lf 7047274537) (lf 7047274537))) (node (node (lf 101715631349909) (lf 3473719) (lf 8560172040397571784730) (lf 101715631349909)) (node (lf 101716973625493) (lf 1135009370007896122) (lf 101716973625493) (lf 101716973625493)) (node (lf 134705007206549) (lf 954873077803057196) (lf 134705007206549) (lf 134705007206549)) (node (lf 140203773485231) (lf 127553281785876) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 105014166282383) (lf 3244397) (lf 122052099571754) (lf 105014166282383)) (node (lf 16980123829) (lf 1117015862219309152) (lf 16980123829) (lf 16980123829)) (node (lf 68725987057693) (lf 8265096218100487585864) (lf 68725987057693) (lf 68725987057693)) (node (lf 16712114405) (lf 129755526299716) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 7158066364012550996100) (lf 9445881521099734106334) (lf 792710505600253964) (lf 7158066364012550996100)) (node (lf 6912548903) (lf 1008913529384468508) (lf 6912548903) (lf 6912548903)) (node (lf 98531217785703672605851654) (lf 8265006121918684200988) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 107598678076773038304280612) (lf 891811141905858572) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 10403111059) (lf 3227925) (lf 8781343814799604269076) (lf 10403111059)) (node (lf 131404458762415) (lf 136352529055788) (lf 131404458762415) (lf 131404458762415)) (node (lf 5302181903) (lf 9297942731852075089960) (lf 5302181903) (lf 5302181903)) (node (lf 128108608659625) (lf 135805658841168) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 8043618172539944263818) (lf 3227973) (lf 87966299275296) (lf 8043618172539944263818)) (node (lf 1564851) (lf 1116999922857476160) (lf 1564851) (lf 1564851)) (node (lf 9076798001593970114710) (lf 1135024762163740716) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8657952849) (lf 140747824168986) (lf 8657952849) (lf 8657952849))) (node (node (lf 1318945) (lf 3473785) (lf 1062946276331094064) (lf 1318945)) (node (lf 8523341883) (lf 1117019164512288870) (lf 8523341883) (lf 8523341883)) (node (lf 9298167940976811278492) (lf 9371981927318366765128) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 2023639) (lf 122060555403356) (lf 2023639) (lf 2023639)))) (node (node (node (lf 4764852231) (lf 8658067577) (lf 990868890010124300) (lf 4764852231)) (node (lf 10920940896786378440740) (lf 878307491057238046) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 128106595147973) (lf 9298122869240100470812) (lf 128106595147973) (lf 128106595147973)) (node (lf 134705543946405) (lf 1112485875318915098) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 117110136316053) (lf 3440927) (lf 81369229508628) (lf 117110136316053)) (node (lf 401455) (lf 1135002772938129454) (lf 401455) (lf 401455)) (node (lf 1728595) (lf 8265096200508301541416) (lf 1728595) (lf 1728595)) (node (lf 7315742763) (lf 9395896332) (lf 7315742763) (lf 7315742763))) (node (node (lf 10805813403) (lf 3424597) (lf 1153009474127659040) (lf 10805813403)) (node (lf 4362543129) (lf 1135017066589290568) (lf 4362543129) (lf 4362543129)) (node (lf 16711852185) (lf 8265096203806836424750) (lf 16711852185) (lf 16711852185)) (node (lf 1007733) (lf 108862657576996) (lf 1007733) (lf 1007733))) (node (node (lf 4362346521) (lf 3473791) (lf 8560280149878373056580) (lf 4362346521)) (node (lf 70922862469153) (lf 711654505984540700) (lf 70922862469153) (lf 70922862469153)) (node (lf 140202699579551) (lf 9150621013826612281444) (lf 140202699579551) (lf 140202699579551)) (node (lf 8523849851) (lf 5682236762817187397644) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 3020136461) (lf 141304224751841) (lf 9445795892225754628108) (lf 3020136461)) (node (lf 32438747504683) (lf 864783496760524840) (lf 32438747504683) (lf 32438747504683)) (node (lf 1794255) (lf 9150341752166807830558) (lf 1794255) (lf 1794255)) (node (lf 128108608413863) (lf 135800692539428) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 14429642899) (lf 3326251) (lf 8707854076080038838292) (lf 14429642899)) (node (lf 12886352040) (lf 1035935128759353396) (lf 12886352040) (lf 12886352040)) (node (lf 12544308434414017740820) (lf 9372062974519473537064) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 139104127639781) (lf 120955809267726) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 14832345237) (lf 3277151) (lf 990882084149657636) (lf 14832345237)) (node (lf 1531963) (lf 1144030866671910996) (lf 1531963) (lf 1531963)) (node (lf 8255135771) (lf 9298122885732774887482) (lf 8255135771) (lf 8255135771)) (node (lf 1859795) (lf 15972810794) (lf 1859795) (lf 1859795))) (node (node (lf 8265006124671624773784) (lf 963853892469833752) (lf 1062977062656868432) (lf 8265006124671624773784)) (node (lf 12953460897) (lf 8486258964412544385052) (lf 12953460897) (lf 12953460897)) (node (lf 70925010313249) (lf 16577232932) (lf 70925010313249) (lf 70925010313249)) (node (lf 14020102025499227619420) (lf 5903651734897633214476) (lf 14020102025499227619420) (lf 14020102025499227619420))))) (node (node (node (node (lf 1335429) (lf 9445872513900345131228) (lf 6493992581253686394892) (lf 1335429)) (node (lf 99517145063557) (lf 878300893853155356) (lf 99517145063557) (lf 99517145063557)) (node (lf 125908377215173) (lf 8264925057125391384604) (lf 125908377215173) (lf 125908377215173)) (node (lf 15772475619) (lf 16577822828) (lf 15772475619) (lf 15772475619))) (node (node (lf 3288604687) (lf 3547567) (lf 891790796914212878) (lf 3288604687)) (node (lf 1433647) (lf 105562444922924) (lf 1433647) (lf 1433647)) (node (lf 14832738501) (lf 9298275992726942973982) (lf 14832738501) (lf 14832738501)) (node (lf 8121032805) (lf 1112510067393658948) (lf 8121032805) (lf 8121032805))) (node (node (lf 828750302635278484) (lf 3440955) (lf 990876586591518746) (lf 828750302635278484)) (node (lf 9002839869819446395028) (lf 900827140743299136) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12618104422856248672326) (lf 1035937872303685676) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 1144045712696983726) (lf 87971265249306) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 122606218076311) (lf 3441009) (lf 140746078945322) (lf 122606218076311)) (node (lf 138551351525556) (lf 1144037459110920203) (lf 138551351525556) (lf 138551351525556)) (node (lf 105180088500219139439820828) (lf 9371900862525073948744) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 16980549845) (lf 120959567364166) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 4630618117) (lf 9408965512754617893054) (lf 8707655913298387664908) (lf 4630618117)) (node (lf 11342766215) (lf 1035935127148740636) (lf 11342766215) (lf 11342766215)) (node (lf 127008023044231) (lf 8265042150715703230492) (lf 127008023044231) (lf 127008023044231)) (node (lf 130307497681093) (lf 1112516660705427468) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 1220629) (lf 3408153) (lf 7231844334202947633172) (lf 1220629)) (node (lf 855780697969049742) (lf 139651063988268) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14966972615) (lf 8264979106917989695528) (lf 14966972615) (lf 14966972615)) (node (lf 136904835899593) (lf 1112519965414375528) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 18143888236565) (lf 3162439) (lf 8560081971703559094304) (lf 18143888236565)) (node (lf 1564823) (lf 1144021520621748288) (lf 1564823) (lf 1564823)) (node (lf 14430150809) (lf 1135030259721961516) (lf 14430150809) (lf 14430150809)) (node (lf 7315726417) (lf 107762877497376) (lf 7315726417) (lf 7315726417))) (node (node (lf 53328528793629) (lf 3219847) (lf 8707908134668730171440) (lf 53328528793629)) (node (lf 12953575611) (lf 1144040762276560998) (lf 12953575611) (lf 12953575611)) (node (lf 69825498701911) (lf 9298185950421209350228) (lf 69825498701911) (lf 69825498701911)) (node (lf 13872528070710259515448) (lf 140752253354076) (lf 13872528070710259515448) (lf 13872528070710259515448)))) (node (node (node (lf 13355835527) (lf 8658067521) (lf 1071933684510752780) (lf 13355835527)) (node (lf 128104447402149) (lf 1008893187278503966) (lf 128104447402149) (lf 128104447402149)) (node (lf 647245) (lf 9150593952646429409308) (lf 647245) (lf 647245)) (node (lf 9003056068993060733092) (lf 1071955127940530202) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 7822230218758660702340) (lf 3227941) (lf 8191237155624174780436) (lf 7822230218758660702340)) (node (lf 4362477613) (lf 878304193998700596) (lf 4362477613) (lf 4362477613)) (node (lf 14295916691) (lf 9371900844932887904296) (lf 14295916691) (lf 14295916691)) (node (lf 16846266603) (lf 129751768203276) (lf 16846266603) (lf 16846266603))) (node (node (lf 121506572230805) (lf 3408215) (lf 9445723845626832846880) (lf 121506572230805)) (node (lf 8120639513) (lf 1144024264971190339) (lf 8120639513) (lf 8120639513)) (node (lf 16711753881) (lf 9298194936729743179822) (lf 16711753881) (lf 16711753881)) (node (lf 111830139851395718072385586) (lf 127554355527716) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 88521357631641) (lf 711652313336627224) (lf 1044943972181082182) (lf 88521357631641)) (node (lf 11806492703664705503264) (lf 9150296715071022415900) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 9371954918371161129118) (lf 12013633548) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 17114833147) (lf 8707502790911056789516) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 112159649513604) (lf 1157564759124410592) (lf 8117234003248553295886) (lf 112159649513604)) (node (lf 90068884478223274941366282) (lf 954855489308098600) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1925315) (lf 963857187447603230) (lf 1925315) (lf 1925315)) (node (lf 9076870068535266394310) (lf 135802839924778) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 7895918115861830975622) (lf 3408175) (lf 720660605593452570) (lf 7895918115861830975622)) (node (lf 1482931) (lf 1135014320561684532) (lf 1482931) (lf 1482931)) (node (lf 14295916693) (lf 1116988373152940076) (lf 14295916693) (lf 14295916693)) (node (lf 130307833233612) (lf 130851414065166) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 18144022454287) (lf 3440993) (lf 1071946878650286116) (lf 18144022454287)) (node (lf 11585104751532957909034) (lf 1026938375871692886) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 14832853147) (lf 9298276008120105762874) (lf 14832853147) (lf 14832853147)) (node (lf 2007157) (lf 11811815472) (lf 2007157) (lf 2007157))) (node (node (lf 1335331) (lf 1035911486507892760) (lf 9445732885811436437596) (lf 1335331)) (node (lf 141300197695665) (lf 783712100156801052) (lf 141300197695665) (lf 141300197695665)) (node (lf 15101321437) (lf 16577331248) (lf 15101321437) (lf 15101321437)) (node (lf 141304224768237) (lf 7305604284502109274124) (lf 141304224768237) (lf 141304224768237)))))) (node (node (node (node (node (lf 286725) (lf 16980599005) (lf 720652909012058124) (lf 286725)) (node (lf 1351717) (lf 1144021517937393688) (lf 1351717) (lf 1351717)) (node (lf 581699) (lf 954848888547016732) (lf 581699) (lf 581699)) (node (lf 17248821469) (lf 655411) (lf 17248821469) (lf 17248821469))) (node (node (lf 3154370575) (lf 1157563659344150720) (lf 8560009904213916385294) (lf 3154370575)) (node (lf 26941055131661) (lf 1026913083346157608) (lf 26941055131661) (lf 26941055131661)) (node (lf 1679437) (lf 9297942726354516951070) (lf 1679437) (lf 1679437)) (node (lf 1908841) (lf 130853897093162) (lf 1908841) (lf 1908841))) (node (node (lf 10330428900450345598996) (lf 3424565) (lf 8560009910810986151962) (lf 10330428900450345598996)) (node (lf 31339638464533) (lf 900822189384204346) (lf 31339638464533) (lf 31339638464533)) (node (lf 16443482325) (lf 963872580610506796) (lf 16443482325) (lf 16443482325)) (node (lf 7449960551) (lf 9932455956) (lf 7449960551) (lf 7449960551))) (node (node (lf 86441664369572614550798358) (lf 3457381) (lf 96762392346666) (lf 86441664369572614550798358)) (node (lf 1126004372998078618) (lf 1135024766928781398) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16846119067) (lf 9371846814931498893376) (lf 16846119067) (lf 16846119067)) (node (lf 8389566565) (lf 130853695766576) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 1597575) (lf 141304358985967) (lf 76971182997516) (lf 1597575)) (node (lf 1026919682362613922) (lf 900805696709787676) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 8412670170696942895236) (lf 7379535384781250838556) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 59930162520133) (lf 1112467182681440268) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 5436219405) (lf 3293453) (lf 1044913185855504398) (lf 5436219405)) (node (lf 61026049810447) (lf 116561319460908) (lf 61026049810447) (lf 61026049810447)) (node (lf 15906480269) (lf 963862685005742120) (lf 15906480269) (lf 15906480269)) (node (lf 57731139051561) (lf 1153057307581481030) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 85232590831888008332066826) (lf 3375425) (lf 1153006175592775706) (lf 85232590831888008332066826)) (node (lf 319511) (lf 1008911878976176192) (lf 319511) (lf 319511)) (node (lf 14430134471) (lf 1026937269984591916) (lf 14430134471) (lf 14430134471)) (node (lf 7449976937) (lf 108861986488346) (lf 7449976937) (lf 7449976937))) (node (node (lf 122608365592719) (lf 3424627) (lf 8707746005082144538672) (lf 122608365592719)) (node (lf 1564735) (lf 1117018061242564708) (lf 1564735) (lf 1564735)) (node (lf 123709890928797) (lf 9150593976835685220424) (lf 123709890928797) (lf 123709890928797)) (node (lf 991351) (lf 140750776959046) (lf 991351) (lf 991351)))) (node (node (node (lf 11074117765) (lf 70927023841345) (lf 8191237151226128269324) (lf 11074117765)) (node (lf 15503581351) (lf 1144000076588236828) (lf 15503581351) (lf 15503581351)) (node (lf 8486466157489704943750) (lf 7896161312436369653788) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 130307766132901) (lf 1112485874513608718) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 83417800140907063963435012) (lf 3162395) (lf 8707583860102396117012) (lf 83417800140907063963435012)) (node (lf 1450033) (lf 900815592314437678) (lf 1450033) (lf 1450033)) (node (lf 16040714383) (lf 7822320299542938452008) (lf 16040714383) (lf 16040714383)) (node (lf 1117020816129425576) (lf 84671790792716) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 51129237069837) (lf 3195211) (lf 8560172043696106668064) (lf 51129237069837)) (node (lf 9076653869361316282518) (lf 1026930672914726923) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14430052505) (lf 1135033558256893996) (lf 14430052505) (lf 14430052505)) (node (lf 8657903697) (lf 127554087092256) (lf 8657903697) (lf 8657903697))) (node (node (lf 53330676293663) (lf 3473789) (lf 990899676335702084) (lf 53330676293663)) (node (lf 12819325087) (lf 1144052853146370172) (lf 12819325087) (lf 12819325087)) (node (lf 105784551419033653416149022) (lf 9298185951520720978006) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 16712114361) (lf 129757942218856) (lf 16712114361) (lf 16712114361)))) (node (node (node (lf 122891) (lf 8657838145) (lf 9445723834631716569100) (lf 122891)) (node (lf 128105521225897) (lf 1134993976845107230) (lf 128105521225897) (lf 128105521225897)) (node (lf 99740291233317385855844362) (lf 9298194926834138529820) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (node (lf 108203214782563847118798886) (lf 1112516662047604768) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 5838675991) (lf 3457321) (lf 999880487445594132) (lf 5838675991)) (node (lf 532529) (lf 954870335466537012) (lf 532529) (lf 532529)) (node (lf 1744981) (lf 9298167911833444024360) (lf 1744981) (lf 1744981)) (node (lf 8389501035) (lf 87970459942926) (lf 8389501035) (lf 8389501035))) (node (node (lf 10805813397) (lf 3195229) (lf 1062939679261016100) (lf 10805813397)) (node (lf 12953526441) (lf 1026937272601968724) (lf 12953526441) (lf 12953526441)) (node (lf 1117015867253129368) (lf 9371846808334429126708) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 2007219) (lf 13153894442) (lf 2007219) (lf 2007219))) (node (node (lf 123708011454623) (lf 837753102903230488) (lf 999920069864292432) (lf 123708011454623)) (node (lf 17248559295) (lf 6862945485923151052828) (lf 17248559295) (lf 17248559295)) (node (lf 70925010329693) (lf 9933086740) (lf 70925010329693) (lf 70925010329693)) (node (lf 17114816731) (lf 7231790286609372577804) (lf 17114816731) (lf 17114816731))))) (node (node (node (node (lf 286739) (lf 141304224653533) (lf 720652911562194956) (lf 286739)) (node (lf 55528894308389) (lf 878294296783290396) (lf 55528894308389) (lf 55528894308389)) (node (lf 1859779) (lf 1035913683047645212) (lf 1859779) (lf 1859779)) (node (lf 1153045214564941984) (lf 14765416540) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 927828394254614662) (lf 3260675) (lf 78070694625294) (lf 927828394254614662)) (node (lf 59926403964941) (lf 1116985075893731368) (lf 59926403964941) (lf 59926403964941)) (node (lf 5436448781) (lf 8265096195010743402526) (lf 5436448781) (lf 5436448781)) (node (lf 57731273498665) (lf 1112496871911751728) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 88520954929301) (lf 3359031) (lf 792718202181648410) (lf 88520954929301)) (node (lf 93091568007182266614972436) (lf 1008913531397734458) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 16443416725) (lf 1135009369000722476) (lf 16443416725) (lf 16443416725)) (node (lf 8523735087) (lf 9932767252) (lf 8523735087) (lf 8523735087))) (node (node (lf 122606352326811) (lf 3457383) (lf 107757508788266) (lf 122606352326811)) (node (lf 16980074677) (lf 1026943873429831776) (lf 16980074677) (lf 16980074677)) (node (lf 68725718605853) (lf 9298276011418640646208) (lf 68725718605853) (lf 68725718605853)) (node (lf 7852564533) (lf 120959433146436) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 1335443) (lf 140204578824415) (lf 1152998479011069964) (lf 1335443)) (node (lf 1026919682362613892) (lf 963856091493089308) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 56630687899719) (lf 9150422815860589019164) (lf 56630687899719) (lf 56630687899719)) (node (lf 64328745918533) (lf 806234502648332300) (lf 64328745918533) (lf 64328745918533))) (node (node (lf 10134659219) (lf 3244303) (lf 7231817312605183361044) (lf 10134659219)) (node (lf 97318524477583) (lf 125357412614188) (lf 97318524477583) (lf 97318524477583)) (node (lf 5436465167) (lf 7822203205952626606120) (lf 5436465167) (lf 5436465167)) (node (lf 66527500509225) (lf 135805256138832) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 102815008792731) (lf 3547567) (lf 6493992592248802672672) (lf 102815008792731)) (node (lf 1515687) (lf 1035933476740448320) (lf 1515687) (lf 1515687)) (node (lf 14430036119) (lf 1144030862041055276) (lf 14430036119) (lf 14430036119)) (node (lf 8657952873) (lf 127553684439066) (lf 8657952873) (lf 8657952873))) (node (node (lf 8191210140627843104910) (lf 3408249) (lf 990888681219424304) (lf 8191210140627843104910)) (node (lf 8523358271) (lf 1144039659006836836) (lf 8523358271) (lf 8523358271)) (node (lf 9298167940976811344076) (lf 9150611991234194735176) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 2040055) (lf 15838576720) (lf 2040055) (lf 2040055)))) (node (node (node (lf 13221798021) (lf 8658083937) (lf 8560181039900245147660) (lf 13221798021)) (node (lf 57727649128485) (lf 878300893987373086) (lf 57727649128485) (lf 57727649128485)) (node (lf 57729796874311) (lf 9150539909450900865052) (lf 57729796874311) (lf 57729796874311)) (node (lf 134706081079493) (lf 1112477078823108628) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 99516071190675) (lf 3293467) (lf 8117306064141126238228) (lf 99516071190675)) (node (lf 3288719401) (lf 1035923581135798318) (lf 3288719401) (lf 3288719401)) (node (lf 6510223433) (lf 9150485872852442087464) (lf 6510223433) (lf 6510223433)) (node (lf 1117020815994978472) (lf 96766418878476) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 51129237020685) (lf 3342667) (lf 999887084515360800) (lf 51129237020685)) (node (lf 3825639449) (lf 1035937878545055816) (lf 3825639449) (lf 3825639449)) (node (lf 15101239449) (lf 9297996778346138517550) (lf 15101239449) (lf 15101239449)) (node (lf 13577380159482921549872) (lf 11006197796) (lf 13577380159482921549872) (lf 13577380159482921549872))) (node (node (lf 4362346525) (lf 3383707) (lf 1071964470836330564) (lf 4362346525)) (node (lf 17114325151) (lf 8265042148516679974936) (lf 17114325151) (lf 17114325151)) (node (lf 140202833862815) (lf 9298276029010826690656) (lf 140202833862815) (lf 140202833862815)) (node (lf 16712016057) (lf 140753327095916) (lf 16712016057) (lf 16712016057)))) (node (node (node (lf 1171595) (lf 141304359002305) (lf 8707908114877520871436) (lf 1171595)) (node (lf 1044936279962468516) (lf 107213658357800) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1925325) (lf 756691601769955358) (lf 1925325) (lf 1925325)) (node (lf 128108608643271) (lf 1112496871106445348) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 10268893319) (lf 3195179) (lf 1153002877057892372) (lf 10268893319)) (node (lf 11879694504) (lf 1008913530995081268) (lf 11879694504) (lf 11879694504)) (node (lf 51132995510293) (lf 9150620980841263448104) (lf 51132995510293) (lf 51132995510293)) (node (lf 8389500973) (lf 107761669537806) (lf 8389500973) (lf 8389500973))) (node (node (lf 14832378013) (lf 3342685) (lf 882795692287361060) (lf 14832378013)) (node (lf 16711622825) (lf 1135023663659057236) (lf 16711622825) (lf 16711622825)) (node (lf 6241869907) (lf 9150539925943575281722) (lf 6241869907) (lf 6241869907)) (node (lf 2056419) (lf 14898937898) (lf 2056419) (lf 2056419))) (node (node (lf 123708011454617) (lf 900827138058944536) (lf 1062971565098647632) (lf 123708011454617)) (node (lf 12953526449) (lf 7895963154052764991516) (lf 12953526449) (lf 12953526449)) (node (lf 70925010329633) (lf 12013797408) (lf 70925010329633) (lf 70925010329633)) (node (lf 70926889607261) (lf 8707529812508821061644) (lf 70926889607261) (lf 70926889607261))))) (node (node (node (node (lf 1106053) (lf 16980549869) (lf 8707583855704349605900) (lf 1106053)) (node (lf 99517145063587) (lf 783712106397941788) (lf 99517145063587) (lf 99517145063587)) (node (lf 97926681079912863791333380) (lf 6862972507520915324956) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15504023779) (lf 15570722920) (lf 15504023779) (lf 15504023779))) (node (node (lf 2214715405) (lf 3416479) (lf 8781442890692871716878) (lf 2214715405)) (node (lf 59926403915789) (lf 1144006673658003496) (lf 59926403915789) (lf 59926403915789)) (node (lf 7315628109) (lf 9298167906335885885470) (lf 7315628109) (lf 7315628109)) (node (lf 66527500755017) (lf 1112518862144634928) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 10805780629) (lf 3522871) (lf 891797393983979546) (lf 10805780629)) (node (lf 12148056213) (lf 1135014320964337722) (lf 12148056213) (lf 12148056213)) (node (lf 134704470204565) (lf 963880277192015916) (lf 134704470204565) (lf 134704470204565)) (node (lf 140203773452463) (lf 129752305074196) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 122606352326799) (lf 3309933) (lf 127550328799274) (lf 122606352326799)) (node (lf 16980123805) (lf 1117015865977405536) (lf 16980123805) (lf 16980123805)) (node (lf 68725718556749) (lf 8486457146985404858440) (lf 68725718556749) (lf 68725718556749)) (node (lf 16712114389) (lf 130855037943876) (lf 16712114389) (lf 16712114389)))) (node (node (node (lf 1089541) (lf 9445881521099734106302) (lf 8117360102938608271372) (lf 1089541)) (node (lf 6912598055) (lf 1026906486276390940) (lf 6912598055) (lf 6912598055)) (node (lf 98531217821735768159698950) (lf 9371810766343270563868) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 130307766132963) (lf 1112497969007476748) (lf 130307766132963) (lf 130307766132963))) (node (node (lf 14161207443) (lf 3277077) (lf 6051252713483388846100) (lf 14161207443)) (node (lf 131403519221903) (lf 138547794247724) (lf 131403519221903) (lf 131403519221903)) (node (lf 7449862223) (lf 7379508369780556333096) (lf 7449862223) (lf 7449862223)) (node (lf 136904835915977) (lf 140754065293392) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 8043618171440365453450) (lf 3260741) (lf 1071944679626719264) (lf 8043618171440365453450)) (node (lf 1466535) (lf 1135012668542779456) (lf 1466535) (lf 1466535)) (node (lf 15101255893) (lf 1144031961552699436) (lf 15101255893) (lf 15101255893)) (node (lf 8657952817) (lf 90170691190816) (lf 8657952817) (lf 8657952817))) (node (node (lf 18144022470681) (lf 3506553) (lf 1071953475720052784) (lf 18144022470681)) (node (lf 4228243487) (lf 1135033559263707238) (lf 4228243487) (lf 4228243487)) (node (lf 9298154428528259072156) (lf 9372081006510169096264) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 2039929) (lf 127558113624156) (lf 2039929) (lf 2039929)))) (node (node (node (lf 4764917767) (lf 70926889590881) (lf 999876089399083020) (lf 4764917767)) (node (lf 10920940896786848227366) (lf 900806796221415454) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 15638012103) (lf 9371909845535072895004) (lf 15638012103) (lf 15638012103)) (node (lf 9003074085041039229124) (lf 1112497969947000858) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 6641530511650192507012) (lf 3490079) (lf 792714903646765076) (lf 6641530511650192507012)) (node (lf 35737416605737) (lf 1135014320159031342) (lf 35737416605737) (lf 35737416605737)) (node (lf 5839167571) (lf 8486457129393218813992) (lf 5839167571) (lf 5839167571)) (node (lf 7449960491) (lf 120955675049996) (lf 7449960491) (lf 7449960491))) (node (node (lf 121506840682651) (lf 3490133) (lf 8191345248612301635616) (lf 121506840682651)) (node (lf 8120705081) (lf 1135017070347386952) (lf 8120705081) (lf 8120705081)) (node (lf 16711950537) (lf 9298113871936450363438) (lf 16711950537) (lf 16711950537)) (node (lf 958547) (lf 11006509092) (lf 958547) (lf 958547))) (node (node (lf 6509830169) (lf 3539327) (lf 8560289157077627813956) (lf 6509830169)) (node (lf 11806208975238511067168) (lf 7379409283991684235292) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 9371954918371161194702) (lf 9298276032309361573990) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 8389615723) (lf 5903597691702104670220) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 81000834017453136196747268) (lf 141304224751809) (lf 5682263785514463297550) (lf 81000834017453136196747268)) (node (lf 32438613270563) (lf 878307491728326696) (lf 32438613270563) (lf 32438613270563)) (node (lf 1925327) (lf 9297915704756752678942) (lf 1925327) (lf 1925327)) (node (lf 131407143526599) (lf 1071955128611618852) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 10671546503) (lf 3440941) (lf 9445723839029763080212) (lf 10671546503)) (node (lf 434227) (lf 1116991672963498036) (lf 434227) (lf 434227)) (node (lf 102762974726246480931749908) (lf 9372080988917983051816) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 139104127590605) (lf 122055320911886) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 14832345229) (lf 3318163) (lf 999889283538616356) (lf 14832345229)) (node (lf 34638576050203) (lf 1008923973604081750) (lf 34638576050203) (lf 34638576050203)) (node (lf 14967087323) (lf 9298185936127558189114) (lf 14967087323) (lf 14967087323)) (node (lf 1859763) (lf 17180917802) (lf 1859763) (lf 1859763))) (node (node (lf 1008911880453079196) (lf 1008889888743620632) (lf 1071984262045827152) (lf 1008911880453079196)) (node (lf 17248559281) (lf 9150341751067296202780) (lf 17248559281) (lf 17248559281)) (node (lf 70925010214945) (lf 1466410) (lf 70925010214945) (lf 70925010214945)) (node (lf 14020102025499227553884) (lf 693631311247785996) (lf 14020102025499227553884) (lf 14020102025499227553884))))) (node (node (node (node (lf 1597573) (lf 2089087) (lf 738667310071709708) (lf 1597573)) (node (lf 125906229469349) (lf 837755301926486044) (lf 125906229469349) (lf 125906229469349)) (node (lf 125908377247941) (lf 8486285986010308657180) (lf 125908377247941) (lf 125908377247941)) (node (lf 15504007331) (lf 15973376110) (lf 15504007331) (lf 15504007331))) (node (node (lf 5436088335) (lf 3383707) (lf 8191246159524894654478) (lf 5436088335)) (node (lf 26941189349391) (lf 107215269134380) (lf 26941189349391) (lf 26941189349391)) (node (lf 15906480325) (lf 9372080983420424912926) (lf 15906480325) (lf 15906480325)) (node (lf 7047258185) (lf 1112516664463523908) (lf 7047258185) (lf 7047258185))) (node (node (lf 1269787) (lf 3473723) (lf 999883785980477466) (lf 1269787)) (node (lf 516153) (lf 954868683447631936) (lf 516153) (lf 516153)) (node (lf 12618104422856248672278) (lf 1117002666804314156) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1076488969238724782) (lf 90170288537626) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 105014032031887) (lf 3457393) (lf 1062970465587003434) (lf 105014032031887)) (node (lf 1135012671697354908) (lf 1144037459983581280) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 105181121531399715726917660) (lf 9298122893429356281928) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 16980549813) (lf 122059079008326) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 2483200005) (lf 2105473) (lf 8781442889593360089100) (lf 2483200005)) (node (lf 15503532199) (lf 1116978478823964700) (lf 15503532199) (lf 15503532199)) (node (lf 8486466157489772093634) (lf 8486403079600620503068) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 130307497681061) (lf 1112518859728715788) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 29139004497941) (lf 3424537) (lf 720657309608706068) (lf 29139004497941)) (node (lf 1071961176731410598) (lf 810743599766863918) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 16040714439) (lf 9150422822457658785832) (lf 16040714439) (lf 16040714439)) (node (lf 136904835899561) (lf 1153057310131617900) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 18143888236557) (lf 3211591) (lf 8707655924293503942688) (lf 18143888236557)) (node (lf 2023615) (lf 954873081494143048) (lf 2023615) (lf 2023615)) (node (lf 15101255881) (lf 1144037459110920236) (lf 15101255881) (lf 15101255881)) (node (lf 7315726385) (lf 108862389141536) (lf 7315726385) (lf 7315726385))) (node (node (lf 2214846489) (lf 3375485) (lf 8781695110963702595632) (lf 2214846489)) (node (lf 12953575599) (lf 1135043454868357240) (lf 12953575599) (lf 12953575599)) (node (lf 53332690001951) (lf 9298276022413756923988) (lf 53332690001951) (lf 53332690001951)) (node (lf 13872496543863466164280) (lf 127558247841886) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 13355901063) (lf 70926889394241) (lf 1152998479011381260) (lf 13355901063)) (node (lf 128104984289447) (lf 1026927928028200990) (lf 128104984289447) (lf 128104984289447)) (node (lf 647235) (lf 9298167905236374257692) (lf 647235) (lf 647235)) (node (lf 9003074083391570215076) (lf 1112519960179884058) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 7822230220957683957892) (lf 3309861) (lf 8560172037099036901396) (lf 7822230220957683957892)) (node (lf 401453) (lf 864790093830291508) (lf 401453) (lf 401453)) (node (lf 14698602707) (lf 8265105207707556298792) (lf 14698602707) (lf 14698602707)) (node (lf 16040943843) (lf 130851279847436) (lf 16040943843) (lf 16040943843))) (node (node (lf 10537361549) (lf 3424599) (lf 9445732852826087604256) (lf 10537361549)) (node (lf 12953526453) (lf 1144024269602144328) (lf 12953526453) (lf 12953526453)) (node (lf 1117015867253227720) (lf 9298276001523035996206) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 2023669) (lf 129753378816036) (lf 2023669) (lf 2023669))) (node (node (lf 106113677910173) (lf 756688309610414104) (lf 1071965570347958342) (lf 106113677910173)) (node (lf 96718788228421268019740704) (lf 9297870667660967264284) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 9371954918370892693662) (lf 16577036300) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 16980599019) (lf 5682263784414951669772) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 112160656171146) (lf 1157564759124410560) (lf 8781316789903305113614) (lf 112160656171146)) (node (lf 90068884532267570048622602) (lf 963862688562855976) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1925339) (lf 1008893184392396830) (lf 1925339) (lf 1925339)) (node (lf 9076870068535266394278) (lf 108863664209962) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1253401) (lf 3440943) (lf 7231844337501482516506) (lf 1253401)) (node (lf 1532083) (lf 1144013270727770164) (lf 1532083) (lf 1532083)) (node (lf 121510330785989) (lf 1135002771930857516) (lf 121510330785989) (lf 121510330785989)) (node (lf 138554371817676) (lf 140747018862606) (lf 138554371817676) (lf 138554371817676))) (node (node (lf 52229017165851) (lf 3490145) (lf 1153011673150914596) (lf 52229017165851)) (node (lf 11585104751532957909018) (lf 1035945571368353878) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 14967070931) (lf 9372062984415078187066) (lf 14967070931) (lf 14967070931)) (node (lf 8389599349) (lf 120958090969136) (lf 8389599349) (lf 8389599349))) (node (node (lf 2885984291) (lf 1116976279800709144) (lf 8781713156148537688168) (lf 2885984291)) (node (lf 141300197695649) (lf 810733698323677212) (lf 141300197695649) (lf 141300197695649)) (node (lf 123710025212065) (lf 13154803780) (lf 123710025212065) (lf 123710025212065)) (node (lf 141304224768221) (lf 693631313797922828) (lf 141304224768221) (lf 141304224768221)))))) (node (node (node (node (node (lf 155655) (lf 141304224719085) (lf 6493974566855176880140) (lf 155655)) (node (lf 55528894275619) (lf 711654512359882780) (lf 55528894275619) (lf 55528894275619)) (node (lf 1614019) (lf 963856087935975452) (lf 1614019) (lf 1614019)) (node (lf 15101304993) (lf 1466448) (lf 15101304993) (lf 15101304993))) (node (node (lf 81605370723245044522893318) (lf 3162371) (lf 738668407033200654) (lf 81605370723245044522893318)) (node (lf 59926672416811) (lf 1026927928699289640) (lf 59926672416811) (lf 59926672416811)) (node (lf 5436448837) (lf 9297996769550045495326) (lf 5436448837) (lf 5436448837)) (node (lf 7047274597) (lf 135805658841130) (lf 7047274597) (lf 7047274597))) (node (node (lf 1261038683667218452) (lf 3473717) (lf 738675006653104154) (lf 1261038683667218452)) (node (lf 11363446580124630417428) (lf 954865384912748602) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 14832803989) (lf 1008908577555300396) (lf 14832803989) (lf 14832803989)) (node (lf 8523735147) (lf 96766955749396) (lf 8523735147) (lf 8523735147))) (node (node (lf 88521357615255) (lf 3359079) (lf 990888681219162154) (lf 88521357615255)) (node (lf 12953542837) (lf 1144031962425442390) (lf 12953542837) (lf 12953542837)) (node (lf 9224371956933029675162) (lf 9150593972437638709312) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8389566549) (lf 140749300564016) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 1204363) (lf 141304358985919) (lf 990868890009813004) (lf 1204363)) (node (lf 1026913085091496068) (lf 900827138327379996) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8412670172895966150788) (lf 7822257242551085383708) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 59930430971973) (lf 806225706555179020) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 5436219425) (lf 3326221) (lf 1062927584633421838) (lf 5436219425)) (node (lf 91276186993368266130636814) (lf 117657073008684) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 5436465223) (lf 1008898681950535720) (lf 5436465223) (lf 5436465223)) (node (lf 8121032777) (lf 135804450734160) (lf 8121032777) (lf 8121032777))) (node (node (lf 85232590957989897477251082) (lf 3408193) (lf 8191345245313766752282) (lf 85232590957989897477251082)) (node (lf 93696104730989123072213014) (lf 1008913531800387648) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14430134423) (lf 1035944469373550636) (lf 14430134423) (lf 14430134423)) (node (lf 8657952877) (lf 10335420442) (lf 8657952877) (lf 8657952877))) (node (node (lf 7010483411371519295630) (lf 3539315) (lf 8781532981377116962864) (lf 7010483411371519295630)) (node (lf 4362592315) (lf 1117018065000661092) (lf 4362592315) (lf 4362592315)) (node (lf 139103322218653) (lf 9298167929425630068808) (lf 139103322218653) (lf 139103322218653)) (node (lf 1040503) (lf 14764703824) (lf 1040503) (lf 1040503)))) (node (node (node (lf 13221601413) (lf 8658083961) (lf 8560172032700990390284) (lf 13221601413)) (node (lf 15503515783) (lf 1144021518205829148) (lf 15503515783) (lf 15503515783)) (node (lf 1646665) (lf 8265096193911231774748) (lf 1646665) (lf 1646665)) (node (lf 134705812644037) (lf 1112497969141694478) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 83418980732527781374738436) (lf 3195163) (lf 8781370836397368541204) (lf 83418980732527781374738436)) (node (lf 26941189365801) (lf 954858787842981934) (lf 26941189365801) (lf 26941189365801)) (node (lf 1071978770998018190) (lf 8265042157312772997160) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1049465172316979368) (lf 87970325725196) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 18143888187405) (lf 3244363) (lf 891800692518862880) (lf 18143888187405)) (node (lf 1515577) (lf 1026930675532202056) (lf 1515577) (lf 1515577)) (node (lf 16711868569) (lf 1135043453861691436) (lf 16711868569) (lf 16711868569)) (node (lf 8657903665) (lf 129753110380576) (lf 8657903665) (lf 8657903665))) (node (node (lf 2214830105) (lf 3506557) (lf 999906875724660804) (lf 2214830105)) (node (lf 17114325179) (lf 1144052856904466556) (lf 17114325179) (lf 17114325179)) (node (lf 105785658228184424664121374) (lf 9298276023513268551766) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 17249018089) (lf 130857453863016) (lf 17249018089) (lf 17249018089)))) (node (node (node (lf 221195) (lf 116061638510497148659564608) (lf 8560289126291302236172) (lf 221195)) (node (lf 828759099802173604) (lf 1135014319085289502) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1695949) (lf 9298275991627431346204) (lf 1695949) (lf 1695949)) (node (lf 108203214755541699262988326) (lf 1153057305031344160) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 5838725143) (lf 3506473) (lf 1044916484390387732) (lf 5838725143)) (node (lf 106114751783081) (lf 963869285632622644) (lf 106114751783081) (lf 106114751783081)) (node (lf 51132995625029) (lf 9371954888128416448552) (lf 51132995625029) (lf 51132995625029)) (node (lf 68726792478821) (lf 90169483231246) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 121506840682645) (lf 3244381) (lf 792723699739787300) (lf 121506840682645)) (node (lf 12953526425) (lf 1035944471856726100) (lf 12953526425) (lf 12953526425)) (node (lf 1117015867118911640) (lf 9298059835337991585850) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 2056439) (lf 13288128554) (lf 2056439) (lf 2056439))) (node (node (lf 106113677893785) (lf 864774700667502616) (lf 1044956066809086032) (lf 106113677893785)) (node (lf 106115691323553) (lf 7084306414808068325404) (lf 106115691323553) (lf 106115691323553)) (node (lf 53332690051105) (lf 16577101844) (lf 53332690051105) (lf 53332690051105)) (node (lf 17114816699) (lf 666609716033650700) (lf 17114816699) (lf 17114816699))))) (node (node (node (node (lf 548883) (lf 17249050861) (lf 8117288045344570212364) (lf 548883)) (node (lf 55528894341157) (lf 85771235459100) (lf 55528894341157) (lf 55528894341157)) (node (lf 1613893) (lf 1116978477548273692) (lf 1613893) (lf 1613893)) (node (lf 1859683) (lf 16577691740) (lf 1859683) (lf 1859683))) (node (node (lf 927837190347636870) (lf 3293443) (lf 7305703364793423233038) (lf 927837190347636870)) (node (lf 26941055082509) (lf 1116999921246863400) (lf 26941055082509) (lf 26941055082509)) (node (lf 6241755205) (lf 9150539910550412492830) (lf 6241755205) (lf 6241755205)) (node (lf 8121032807) (lf 135801497845808) (lf 8121032807) (lf 8121032807))) (node (node (lf 10268893333) (lf 3408183) (lf 882790194729222170) (lf 10268893333)) (node (lf 12416622757) (lf 1116994971498381370) (lf 12416622757) (lf 12416622757)) (node (lf 134705007206597) (lf 1144016568389681196) (lf 134705007206597) (lf 134705007206597)) (node (lf 69826438291503) (lf 120956211920916) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 88521357582479) (lf 3539303) (lf 108857020432426) (lf 88521357582479)) (node (lf 16980074653) (lf 1035951068926492768) (lf 16980074653) (lf 16980074653)) (node (lf 68725987057749) (lf 9372062987713613070400) (lf 68725987057749) (lf 68725987057749)) (node (lf 7852433461) (lf 122058944790596) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 1597587) (lf 140204578824383) (lf 7231916387398939181068) (lf 1597587)) (node (lf 1368103) (lf 963877533110681628) (lf 1368103) (lf 1368103)) (node (lf 98531217821735768226848834) (lf 9297996768450533867548) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 59930162274341) (lf 1112485874379390988) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 10403094675) (lf 3260687) (lf 693635711844433940) (lf 10403094675)) (node (lf 131403519221927) (lf 126456924258348) (lf 131403519221927) (lf 131403519221927)) (node (lf 6375989319) (lf 7895990182247599030312) (lf 6375989319) (lf 6375989319)) (node (lf 136904835916005) (lf 129754385449040) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 6862900449933387776138) (lf 3178821) (lf 738678305187987488) (lf 6862900449933387776138)) (node (lf 1515671) (lf 1035935129564659776) (lf 1515671) (lf 1515671)) (node (lf 122609976631495) (lf 1008923970718318636) (lf 122609976631495) (lf 122609976631495)) (node (lf 7449944145) (lf 129752707727386) (lf 7449944145) (lf 7449944145))) (node (node (lf 8191210140627843072142) (lf 3424633) (lf 999895880608383024) (lf 8191210140627843072142)) (node (lf 4228341807) (lf 1144039662764933220) (lf 4228341807) (lf 4228341807)) (node (lf 8265136760400524181660) (lf 9371972920119112007752) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 2089207) (lf 15972810832) (lf 2089207) (lf 2089207)))) (node (node (node (lf 882795696851353733) (lf 8658083905) (lf 8781541968785162420236) (lf 882795696851353733)) (node (lf 89464347826477860678582308) (lf 878304192522305566) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 57729796874309) (lf 9298113862040845713436) (lf 57729796874309) (lf 57729796874309)) (node (lf 134706081079461) (lf 1112485874916261908) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 99516339658901) (lf 3326235) (lf 8560027921910960783380) (lf 99516339658901)) (node (lf 3288719401) (lf 1116988374428614702) (lf 3288719401) (lf 3288719401)) (node (lf 663625) (lf 9298059825442386935848) (lf 663625) (lf 663625)) (node (lf 1925227) (lf 107761535320076) (lf 1925227) (lf 1925227))) (node (node (lf 88521223397525) (lf 3375445) (lf 1044923081460154400) (lf 88521223397525)) (node (lf 8120639541) (lf 1117002668079775816) (lf 8120639541) (lf 8120639541)) (node (lf 16711852233) (lf 8265042160611307880494) (lf 16711852233) (lf 16711852233)) (node (lf 13577380159482652917808) (lf 96768029491236) (lf 13577380159482652917808) (lf 13577380159482652917808))) (node (node (lf 6509830173) (lf 3408255) (lf 1153029265336959044) (lf 6509830173)) (node (lf 9371810785588751483038) (lf 9371846792941266337816) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 140202699612375) (lf 9372063005305799114848) (lf 140202699612375) (lf 140202699612375)) (node (lf 9445854497302812360888) (lf 140753461313646) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 1269899) (lf 141304358969537) (lf 8781695091172493295628) (lf 1269899)) (node (lf 1044936280432255142) (lf 878297596123529256) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 1679499) (lf 7379454321087469649950) (lf 1679499) (lf 1679499)) (node (lf 131407277777095) (lf 891811143516471332) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 14429659287) (lf 3244331) (lf 8191345242015231868948) (lf 14429659287)) (node (lf 12886352046) (lf 1026919680415924276) (lf 12886352046) (lf 12886352046)) (node (lf 12544308438262509879364) (lf 9298194933431208296488) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 68726792429613) (lf 108861181181966) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 10537312397) (lf 3162463) (lf 8117450188125295378468) (lf 10537312397)) (node (lf 16711622809) (lf 1135023667417153620) (lf 16711622809) (lf 16711622809)) (node (lf 6241869851) (lf 9298113878533520130106) (lf 6241869851) (lf 6241869851)) (node (lf 2056403) (lf 15570108458) (lf 2056403) (lf 2056403))) (node (node (lf 864779649745649816) (lf 954846693215076376) (lf 1071978764487606352) (lf 864779649745649816)) (node (lf 12953526433) (lf 8264898035527627112476) (lf 12953526433) (lf 12953526433)) (node (lf 70925010313297) (lf 16577200160) (lf 70925010313297) (lf 70925010313297)) (node (lf 70926889492573) (lf 8781316788803793485836) (lf 70926889492573) (lf 70926889492573))))) (node (node (node (node (lf 1138821) (lf 16980549853) (lf 8781370831999322030092) (lf 1138821)) (node (lf 125905424130211) (lf 878297595318222876) (lf 125905424130211) (lf 125905424130211)) (node (lf 97926681115943859833552900) (lf 7379481341585722294300) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15772459235) (lf 16577790056) (lf 15772459235) (lf 15772459235))) (node (node (lf 3288457229) (lf 3449251) (lf 882783597659455502) (lf 3288457229)) (node (lf 11068532859376786292772) (lf 1144021519011135528) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 6241755149) (lf 9298185920734395400222) (lf 6241755149) (lf 6241755149)) (node (lf 66527500754985) (lf 107764152664132) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 12416393365) (lf 3359035) (lf 8560181047596826542106) (lf 12416393365)) (node (lf 16443154597) (lf 1144021520219095098) (lf 16443154597) (lf 16443154597)) (node (lf 9003002017000365523092) (lf 1008916274136809516) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 140203773255855) (lf 130851816718356) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 122608365609119) (lf 3342701) (lf 129749620490282) (lf 122608365609119)) (node (lf 16980025501) (lf 1135030260728823904) (lf 16980025501) (lf 16980025501)) (node (lf 68725718556701) (lf 9150539933640156676168) (lf 68725718556701) (lf 68725718556701)) (node (lf 16712114357) (lf 140750642741316) (lf 16712114357) (lf 16712114357)))) (node (node (node (lf 1409392645) (lf 9445881521099733975230) (lf 8191147079233580695564) (lf 1409392645)) (node (lf 11342766243) (lf 1026927927893983260) (lf 11342766243) (lf 11342766243)) (node (lf 127008023060679) (lf 7822320292945868685340) (lf 127008023060679) (lf 127008023060679)) (node (lf 128108474425541) (lf 98415686582284) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 14161240211) (lf 3326229) (lf 720657307058569236) (lf 14161240211)) (node (lf 131403384938639) (lf 138551552344108) (lf 131403384938639) (lf 131403384938639)) (node (lf 6375989263) (lf 7379535391378320605224) (lf 6375989263) (lf 6375989263)) (node (lf 136904835915945) (lf 1112511168515915868) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 8043618172539877081226) (lf 3293509) (lf 792721500716531744) (lf 8043618172539877081226)) (node (lf 1466519) (lf 1135014321366990912) (lf 1466519) (lf 1466519)) (node (lf 14430150857) (lf 1026943867054456876) (lf 14430150857) (lf 14430150857)) (node (lf 7449747505) (lf 10737762336) (lf 7449747505) (lf 7449747505))) (node (node (lf 2214846493) (lf 3539321) (lf 8191345257408394657840) (lf 2214846493)) (node (lf 8523341871) (lf 1135033563021803622) (lf 8523341871) (lf 8523341871)) (node (lf 9298167940976408625308) (lf 8412724220483030745172) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 13872528070710259515496) (lf 129757136912476) (lf 13872528070710259515496) (lf 13872528070710259515496)))) (node (node (node (lf 10134610055) (lf 70926889590849) (lf 1044912086343876620) (lf 10134610055)) (node (lf 10920940896786848227364) (lf 954849991749959710) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 15638012101) (lf 8412724189696705167388) (lf 15638012101) (lf 15638012101)) (node (lf 9003074085041039229092) (lf 98416626106394) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 7822122132367603810436) (lf 3178785) (lf 8117360107336654782484) (lf 7822122132367603810436)) (node (lf 3288703017) (lf 1144009972192886830) (lf 3288703017) (lf 3288703017)) (node (lf 14430150867) (lf 9150539916047970631720) (lf 14430150867) (lf 14430150867)) (node (lf 16040960235) (lf 122055186694156) (lf 16040960235) (lf 16040960235))) (node (node (lf 86322065875085) (lf 3539285) (lf 8560280130087163756576) (lf 86322065875085)) (node (lf 3825541145) (lf 1144024264971190283) (lf 3825541145) (lf 3825541145)) (node (lf 15101141145) (lf 9298122879135705120814) (lf 15101141145) (lf 15101141145)) (node (lf 1007699) (lf 120957285662756) (lf 1007699) (lf 1007699))) (node (node (lf 53330676293657) (lf 3211649) (lf 990900775847329862) (lf 53330676293657)) (node (lf 11806492703664705568816) (lf 7895918118056491204636) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 8265145767599913156766) (lf 9372081023002843512934) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 8389615675) (lf 7305550241306580729868) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 85771370446980) (lf 141304224555201) (lf 5903624714399380570126) (lf 85771370446980)) (node (lf 58827831877675) (lf 900812293779554344) (lf 58827831877675) (lf 58827831877675)) (node (lf 1695883) (lf 900806791724892190) (lf 1695883) (lf 1695883)) (node (lf 131407143526567) (lf 1153057305299779620) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 14429708439) (lf 3457325) (lf 8781650059574266019860) (lf 14429708439)) (node (lf 483379) (lf 1116999922052169780) (lf 483379) (lf 483379)) (node (lf 14832804051) (lf 954858784151683116) (lf 14832804051) (lf 14832804051)) (node (lf 1135037413930598604) (lf 127552879132686) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 8117288054694580748428) (lf 3342687) (lf 1044925280483409956) (lf 8117288054694580748428)) (node (lf 67623924883483) (lf 1008923977362178134) (lf 67623924883483) (lf 67623924883483)) (node (lf 14832853203) (lf 9150620990736868098106) (lf 14832853203) (lf 14832853203)) (node (lf 1728691) (lf 107763951239216) (lf 1728691) (lf 1728691))) (node (node (lf 1008911880453079192) (lf 1008913529116033048) (lf 1153049056546455632) (lf 1008911880453079192)) (node (lf 17248559265) (lf 9297915703657241051164) (lf 17248559265) (lf 17248559265)) (node (lf 12987084341976450596896) (lf 2023466) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 14020088513050675347548) (lf 6493947545257412608012) (lf 14020088513050675347548) (lf 14020088513050675347548))))) (node (node (node (node (lf 1138823) (lf 70927023726687) (lf 8117306059743079727116) (lf 1138823)) (node (lf 125905424130181) (lf 878304192388087836) (lf 125905424130181) (lf 125905424130181)) (node (lf 8412670172896167502018) (lf 9150368772665060474908) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 8634112179769926238370) (lf 16577839214) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 5436219407) (lf 3178765) (lf 8560181040999756775438) (lf 5436219407)) (node (lf 61026184060971) (lf 109960491499564) (lf 61026184060971) (lf 61026184060971)) (node (lf 13758931085) (lf 837761893560320040) (lf 13758931085) (lf 13758931085)) (node (lf 7047258153) (lf 1112519962998456388) (lf 7047258153) (lf 7047258153))) (node (node (lf 32437673631771) (lf 3506491) (lf 1044919782925271066) (lf 32437673631771)) (node (lf 466983) (lf 954870336271843392) (lf 466983) (lf 466983)) (node (lf 12618104419007622332438) (lf 1135017065582231596) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1144045712696787118) (lf 10335109146) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 122606218076303) (lf 3482023) (lf 1062977062656868394) (lf 122606218076303)) (node (lf 138551351525532) (lf 1144037463741677664) (lf 138551351525532) (lf 138551351525532)) (node (lf 105181121517887267174711324) (lf 9371909869724328706120) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 16443547861) (lf 127556637229126) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 4630683653) (lf 70927023841401) (lf 9445525676248111906828) (lf 4630683653)) (node (lf 11745419427) (lf 1116999920441557020) (lf 11745419427) (lf 11745419427)) (node (lf 7896134315035445444742) (lf 9150485866255372320796) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 125909316706469) (lf 1071955127001006092) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 46731190542357) (lf 3473689) (lf 8117288049742616723476) (lf 46731190542357)) (node (lf 1071953480082833550) (lf 878300895061114926) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 13893165199) (lf 9297996775047603634216) (lf 13893165199) (lf 13893165199)) (node (lf 128108474212521) (lf 1153057310265835630) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 51129505521691) (lf 3227975) (lf 8781442900588476366880) (lf 51129505521691)) (node (lf 1368215) (lf 963880280748900424) (lf 1368215) (lf 1368215)) (node (lf 16711950551) (lf 1117018059967332396) (lf 16711950551) (lf 16711950551)) (node (lf 8657936465) (lf 10738073632) (lf 8657936465) (lf 8657936465))) (node (node (lf 35736342749209) (lf 3391869) (lf 8191246189211708604484) (lf 35736342749209)) (node (lf 12953575583) (lf 1135043458626453624) (lf 12953575583) (lf 12953575583)) (node (lf 69825498701855) (lf 9372062998708729348180) (lf 69825498701855) (lf 69825498701855)) (node (lf 13872528070710259417144) (lf 129757271130206) (lf 13872528070710259417144) (lf 13872528070710259417144)))) (node (node (node (lf 13356032135) (lf 8658034785) (lf 8191345237617185357836) (lf 13356032135)) (node (lf 101716705222821) (lf 1035914785042776094) (lf 101716705222821) (lf 101716705222821)) (node (lf 745551) (lf 9371954881531346681884) (lf 745551) (lf 745551)) (node (lf 9003074085041038983332) (lf 1112485875721568288) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 7822230220957885309060) (lf 3326245) (lf 8781532965983954173972) (lf 7822230220957885309060)) (node (lf 4362477609) (lf 878307492533633076) (lf 4362477609) (lf 4362477609)) (node (lf 14430134419) (lf 9150548923247225389096) (lf 14430134419) (lf 14430134419)) (node (lf 16846282987) (lf 140746884644876) (lf 16846282987) (lf 16846282987))) (node (node (lf 121506572230797) (lf 3473751) (lf 792723697592254500) (lf 121506572230797)) (node (lf 12416622761) (lf 963886877818667092) (lf 12416622761) (lf 12416622761)) (node (lf 1008923978503880856) (lf 9372080992216517935150) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 2056437) (lf 130852890460196) (lf 2056437) (lf 2056437))) (node (node (lf 123705863954589) (lf 83572212203544) (lf 1153030364848586822) (lf 123705863954589)) (node (lf 11806492703664302850080) (lf 9371657643955939688476) (lf 11806492703664302850080) (lf 11806492703664302850080)) (node (lf 9371950412022486253726) (lf 12013649934) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 16980599003) (lf 5903624713299868942348) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 1171471) (lf 9482770506747171569856) (lf 693632413309550606) (lf 1171471)) (node (lf 90068884532266470469812234) (lf 963877533915988008) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1794187) (lf 1116979577059901470) (lf 1794187) (lf 1794187)) (node (lf 9076843046387410583718) (lf 12013142058) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 18143619768341) (lf 3457327) (lf 7305631313796454940698) (lf 18143619768341)) (node (lf 1466531) (lf 1144021519816441908) (lf 1466531) (lf 1466531)) (node (lf 121510330785941) (lf 1026919677798285356) (lf 121510330785941) (lf 121510330785941)) (node (lf 1135037413930598604) (lf 84672327663636) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 52229017165839) (lf 3514795) (lf 8560280132286187012132) (lf 52229017165839)) (node (lf 12819325083) (lf 1117010364661170262) (lf 12819325083) (lf 12819325083)) (node (lf 16846151899) (lf 9372080998813587701818) (lf 16846151899) (lf 16846151899)) (node (lf 8121131109) (lf 122057602613296) (lf 8121131109) (lf 8121131109))) (node (node (lf 11208532131) (lf 1134990678310223896) (lf 11208532131) (lf 11208532131)) (node (lf 141300197630113) (lf 837755296490553372) (lf 141300197630113) (lf 141300197630113)) (node (lf 17248821471) (lf 16577495108) (lf 17248821471) (lf 17248821471)) (node (lf 17249050875) (lf 8117261023746805940236) (lf 17249050875) (lf 17249050875)))))) (node (node (node (node (node (lf 286727) (lf 141304224719069) (lf 7231844329804901122060) (lf 286727)) (node (lf 29140078370853) (lf 711654507528044572) (lf 29140078370853) (lf 29140078370853)) (node (lf 1630403) (lf 1008892084880769052) (lf 1630403) (lf 1630403)) (node (lf 141302345474209) (lf 974928) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 96217938911367) (lf 3219847) (lf 6493992582353198022670) (lf 96217938911367)) (node (lf 24741897609229) (lf 1035920282600914984) (lf 24741897609229) (lf 24741897609229)) (node (lf 6241787981) (lf 9298059819944828796958) (lf 6241787981) (lf 6241787981)) (node (lf 66527500755045) (lf 140754065293354) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1261038684137005078) (lf 3506485) (lf 792718200034115610) (lf 1261038684137005078)) (node (lf 11363716797751741530148) (lf 963872584167505978) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 16443416773) (lf 1026922976333217836) (lf 16443416773) (lf 16443416773)) (node (lf 8523735143) (lf 107762072190996) (lf 8523735143) (lf 8523735143))) (node (node (lf 88521357615247) (lf 3408231) (lf 1062946276330831914) (lf 88521357615247)) (node (lf 12953542813) (lf 1144031966183538774) (lf 12953542813) (lf 12953542813)) (node (lf 1810525) (lf 9371954901322555981888) (lf 1810525) (lf 1810525)) (node (lf 8389566517) (lf 108864805060676) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 1335435) (lf 141304358887647) (lf 1044912086343565324) (lf 1335435)) (node (lf 8412526037914533249156) (lf 954848892238331932) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1630279) (lf 8264979100320919928860) (lf 1630279) (lf 1630279)) (node (lf 59930430971941) (lf 1112470481216372748) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 1204243) (lf 3162383) (lf 1152999578523009038) (lf 1204243)) (node (lf 91277957943850287122169894) (lf 123154631229484) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 6376005711) (lf 1134999473395957800) (lf 6376005711) (lf 6376005711)) (node (lf 8121032745) (lf 122057803939920) (lf 8121032745) (lf 8121032745))) (node (node (lf 85232590957988797898440714) (lf 3440961) (lf 8560280126788628873242) (lf 85232590957988797898440714)) (node (lf 1515699) (lf 1026926277485690944) (lf 1515699) (lf 1515699)) (node (lf 14967038151) (lf 1117009263874179116) (lf 14967038151) (lf 14967038151)) (node (lf 7449976913) (lf 120956614574106) (lf 7449976913) (lf 7449976913))) (node (node (lf 8191075032088930599054) (lf 3252619) (lf 891809488611885104) (lf 8191075032088930599054)) (node (lf 4362592303) (lf 1135032459752079460) (lf 4362592303) (lf 4362592303)) (node (lf 139103053717709) (lf 9371954905720602493000) (lf 139103053717709) (lf 139103053717709)) (node (lf 974951) (lf 14898937936) (lf 974951) (lf 974951)))) (node (node (node (lf 11074183301) (lf 70927023808609) (lf 8707745985290935238668) (lf 11074183301)) (node (lf 8486285992611741450374) (lf 756691608145297438) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 44535120453701) (lf 8412670146501176623132) (lf 44535120453701) (lf 44535120453701)) (node (lf 134705812644005) (lf 98415820800014) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 83418980840616371454885892) (lf 3244315) (lf 7231862348601457147924) (lf 83418980840616371454885892)) (node (lf 3288719405) (lf 963865987097739310) (lf 3288719405) (lf 3288719405)) (node (lf 5436465225) (lf 8412616109902717845544) (lf 5436465225) (lf 5436465225)) (node (lf 9150634525732254580904) (lf 90169349013516) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 51129505521685) (lf 3260747) (lf 8560181050895361425440) (lf 51129505521685)) (node (lf 4362543157) (lf 1026930679290298440) (lf 4362543157) (lf 4362543157)) (node (lf 15101239497) (lf 1144050653250650156) (lf 15101239497) (lf 15101239497)) (node (lf 7047094321) (lf 130852622024736) (lf 7047094321) (lf 7047094321))) (node (node (lf 35736342732825) (lf 3539325) (lf 1044942872669454404) (lf 35736342732825)) (node (lf 12819226783) (lf 9371648634557661675544) (lf 12819226783) (lf 12819226783)) (node (lf 123710025195735) (lf 9372081014206750490710) (lf 123710025195735) (lf 123710025195735)) (node (lf 141303956185273) (lf 140753058660456) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 352267) (lf 141304359002361) (lf 8781650055176219508748) (lf 352267)) (node (lf 8560118009301034123428) (lf 1144001176099864606) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1679555) (lf 9372062967922403770396) (lf 1679555) (lf 1679555)) (node (lf 108203214782563847118569510) (lf 98417296883748) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 10268893331) (lf 3522857) (lf 1062930883168305172) (lf 10268893331)) (node (lf 105564995961000) (lf 963877534721294388) (lf 105564995961000) (lf 105564995961000)) (node (lf 46734814781461) (lf 8486529186987256873000) (lf 46734814781461) (lf 46734814781461)) (node (lf 8389501029) (lf 9529802766) (lf 8389501029) (lf 8389501029))) (node (node (lf 10805813389) (lf 3277149) (lf 8117360116132747804708) (lf 10805813389)) (node (lf 16711688377) (lf 1117009265149542484) (lf 16711688377) (lf 16711688377)) (node (lf 1794139) (lf 9371846811632964010042) (lf 1794139) (lf 1794139)) (node (lf 2023651) (lf 655402) (lf 2023651) (lf 2023651))) (node (node (lf 123705863938201) (lf 878307490654584856) (lf 1071977664975962192) (lf 123705863938201)) (node (lf 141300197744817) (lf 7379454319987958022172) (lf 141300197744817) (lf 141300197744817)) (node (lf 70925010329681) (lf 12013748250) (lf 70925010329681) (lf 70925010329681)) (node (lf 9372081034554964132026) (lf 8117234002149041668108) (lf 9372081034554964132026) (lf 9372081034554964132026))))) (node (node (node (node (lf 548899) (lf 17249050845) (lf 8191075021639542636556) (lf 548899)) (node (lf 88255274378863047984037892) (lf 85766403620892) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 55531042054213) (lf 1134992876326191132) (lf 55531042054213) (lf 55531042054213)) (node (lf 6913040483) (lf 14899634270) (lf 6913040483) (lf 6913040483))) (node (node (lf 927837191354310794) (lf 3318163) (lf 8560081961807954444302) (lf 927837191354310794)) (node (lf 59926672416805) (lf 1134999474403246120) (lf 59926672416805) (lf 59926672416805)) (node (lf 7315497029) (lf 9298113863140357341214) (lf 7315497029) (lf 7315497029)) (node (lf 7047274569) (lf 1112510066051481648) (lf 7047274569) (lf 7047274569))) (node (node (lf 10805780631) (lf 3424567) (lf 8191237158922709663770) (lf 10805780631)) (node (lf 12416622741) (lf 1116999922454822970) (lf 12416622741) (lf 12416622741)) (node (lf 121510330671253) (lf 1008911876090232876) (lf 121510330671253) (lf 121510330671253)) (node (lf 131407411994799) (lf 122055723565076) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 122606352326807) (lf 3178861) (lf 120952453726250) (lf 122606352326807)) (node (lf 12953493661) (lf 1035951072684589152) (lf 12953493661) (lf 12953493661)) (node (lf 53332555767837) (lf 9372081002112122585152) (lf 53332555767837) (lf 53332555767837)) (node (lf 16980582645) (lf 127556503011396) (lf 16980582645) (lf 16980582645)))) (node (node (node (lf 1597603) (lf 140203773386943) (lf 7305703363693911605260) (lf 1597603)) (node (lf 3154452519) (lf 1008892087766876188) (lf 3154452519) (lf 3154452519)) (node (lf 98530627489893313900199942) (lf 9371783744745506291740) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 107598678076773038304280644) (lf 1112496869495832588) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 14161191059) (lf 3178773) (lf 8117261028144852451348) (lf 14161191059)) (node (lf 105015240155279) (lf 136348770959404) (lf 105015240155279) (lf 105015240155279)) (node (lf 7449731143) (lf 8264925063722461151272) (lf 7449731143) (lf 7449731143)) (node (lf 128108608659657) (lf 130853897093200) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 8043492070650799079562) (lf 3195205) (lf 8560027928508030550048) (lf 8043492070650799079562)) (node (lf 2023609) (lf 1116998270033264704) (lf 2023609) (lf 2023609)) (node (lf 118211661586583) (lf 1117010363385823276) (lf 118211661586583) (lf 118211661586583)) (node (lf 7449944113) (lf 130852219371546) (lf 7449944113) (lf 7449944113))) (node (node (lf 8191210140077751713934) (lf 3449251) (lf 1044931877553176624) (lf 8191210140077751713934)) (node (lf 4228341791) (lf 1117019160754192486) (lf 4228341791) (lf 4228341791)) (node (lf 9298167940976811344028) (lf 9150620998433449492552) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 2023655) (lf 17180917840) (lf 2023655) (lf 2023655)))) (node (node (node (lf 1105927) (lf 70927023611969) (lf 9445624755439914237964) (lf 1105927)) (node (lf 10920940892388331929636) (lf 864777999202385950) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 13490512069) (lf 8265105201110486532124) (lf 13490512069) (lf 13490512069)) (node (lf 130307497435301) (lf 98416223453204) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 99516071190661) (lf 3408159) (lf 8707601874500905631764) (lf 99516071190661)) (node (lf 4362477615) (lf 1116999921649516590) (lf 4362477615) (lf 4362477615)) (node (lf 794705) (lf 9371846801737359360040) (lf 794705) (lf 794705)) (node (lf 7449976939) (lf 108861046964236) (lf 7449976939) (lf 7449976939))) (node (node (lf 88521223397517) (lf 3391829) (lf 1062937480238071840) (lf 88521223397517)) (node (lf 4362543145) (lf 1117002671837872200) (lf 4362543145) (lf 4362543145)) (node (lf 14295834777) (lf 9371846805035894243374) (lf 14295834777) (lf 14295834777)) (node (lf 13577380158383141290032) (lf 107763145932836) (lf 13577380158383141290032) (lf 13577380158383141290032))) (node (node (lf 53330676293661) (lf 3441023) (lf 8191345268403510935620) (lf 53330676293661)) (node (lf 1581121) (lf 6198817663272125448220) (lf 1581121) (lf 1581121)) (node (lf 140202699612319) (lf 9372081019704308629600) (lf 140202699612319) (lf 140202699612319)) (node (lf 2056315) (lf 5460875833932270125068) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1155085) (lf 141304358772929) (lf 8781713105571002810380) (lf 1155085)) (node (lf 1044936280432255140) (lf 810740301231980584) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 1695939) (lf 8264898036627138740254) (lf 1695939) (lf 1695939)) (node (lf 131407277777063) (lf 98417297195044) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 10671546515) (lf 3309867) (lf 8560280123490093989908) (lf 10671546515)) (node (lf 105564995961000) (lf 1035926879670681652) (lf 105564995961000) (lf 105564995961000)) (node (lf 12544308438262509879316) (lf 9298275998224501112872) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 110016824868412175078228012) (lf 9530114062) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 121506572181645) (lf 3211615) (lf 8560172045895129923620) (lf 121506572181645)) (node (lf 9150449853405299277976) (lf 1144030862913814612) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 6376087579) (lf 9371900854828492554298) (lf 6376087579) (lf 6376087579)) (node (lf 2056371) (lf 15838576682) (lf 2056371) (lf 2056371))) (node (node (lf 1008894837821505688) (lf 954870333587488792) (lf 1153043558988234832) (lf 1008894837821505688)) (node (lf 17248559289) (lf 8412471988117571960860) (lf 17248559289) (lf 17248559289)) (node (lf 53332555735073) (lf 12013830180) (lf 53332555735073) (lf 53332555735073)) (node (lf 14020102025499227619436) (lf 9445399575458545303564) (lf 14020102025499227619436) (lf 14020102025499227619436))))) (node (node (node (node (lf 1204357) (lf 16980484317) (lf 738667307521572876) (lf 1204357)) (node (lf 125906229436579) (lf 810733704162213916) (lf 125906229436579) (lf 125906229436579)) (node (lf 112713432342661) (lf 7822203199355556839452) (lf 112713432342661) (lf 112713432342661)) (node (lf 15369789603) (lf 15839158380) (lf 15369789603) (lf 15369789603))) (node (node (lf 5435940877) (lf 3514795) (lf 8560172033800502018062) (lf 5435940877)) (node (lf 11068532859376786243596) (lf 107214463729708) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 7315496973) (lf 9298194927933650157598) (lf 7315496973) (lf 7315496973)) (node (lf 57731273269289) (lf 135802840023108) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 12416458905) (lf 3391803) (lf 8781541976481743814682) (lf 12416458905)) (node (lf 16443154581) (lf 900825487919087680) (lf 16443154581) (lf 16443154581)) (node (lf 1761367) (lf 1026930672914726956) (lf 1761367) (lf 1761367)) (node (lf 1144045712696983758) (lf 140747421515796) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 87421577519247) (lf 3285391) (lf 130849266335786) (lf 87421577519247)) (node (lf 105565599989916) (lf 1135030264486920288) (lf 105565599989916) (lf 105565599989916)) (node (lf 105181121531399715726983244) (lf 9298113886230101524552) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 16980549861) (lf 13288210502) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 2483134469) (lf 9445881518900173848766) (lf 8560081960708442816524) (lf 2483134469)) (node (lf 11745435815) (lf 1035913685531148316) (lf 11745435815) (lf 11745435815)) (node (lf 127007083520135) (lf 7896107269240841109532) (lf 127007083520135) (lf 127007083520135)) (node (lf 128108474425509) (lf 135799081926668) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 7748434236364146507923) (lf 3375385) (lf 6493974571253223391252) (lf 7748434236364146507923)) (node (lf 131404458745999) (lf 139647305891884) (lf 131404458745999) (lf 131404458745999)) (node (lf 7449731087) (lf 7822257249148155150376) (lf 7449731087) (lf 7449731087)) (node (lf 128108608430249) (lf 1153057309057876060) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1286173) (lf 3342661) (lf 8117360113933724549152) (lf 1286173)) (node (lf 1564839) (lf 1144019867797536832) (lf 1564839) (lf 1564839)) (node (lf 16711868629) (lf 1117015860944044076) (lf 16711868629) (lf 16711868629)) (node (lf 8657936489) (lf 96767761055776) (lf 8657936489) (lf 8657936489))) (node (node (lf 35736342749213) (lf 3187075) (lf 8707854091473201627184) (lf 35736342749213)) (node (lf 8523341855) (lf 1144040758518464614) (lf 8523341855) (lf 8523341855)) (node (lf 1826911) (lf 9298167936022699835476) (lf 1826911) (lf 1826911)) (node (lf 113643749955258445950943288) (lf 130856648556636) (lf 113643749955258445950943288) (lf 113643749955258445950943288)))) (node (node (node (lf 11208351879) (lf 8658067553) (lf 1062926485121794060) (lf 11208351879)) (node (lf 97318121824421) (lf 963857191004717086) (lf 97318121824421) (lf 97318121824421)) (node (lf 127556839325892) (lf 8486511165991677591580) (lf 127556839325892) (lf 127556839325892)) (node (lf 8707908163813707907236) (lf 135800021450778) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 7822230220957885309074) (lf 3178789) (lf 882786896194338836) (lf 7822230220957885309074)) (node (lf 3288703017) (lf 1144021519413788718) (lf 3288703017) (lf 3288703017)) (node (lf 14698586323) (lf 9298113868637915480104) (lf 14698586323) (lf 14698586323)) (node (lf 15906726115) (lf 127552744914956) (lf 15906726115) (lf 15906726115))) (node (node (lf 10537361557) (lf 3359063) (lf 8781641058972081029152) (lf 10537361557)) (node (lf 8120639529) (lf 1144024265844047944) (lf 8120639529) (lf 8120639529)) (node (lf 16711950489) (lf 9298167915131978907694) (lf 16711950489) (lf 16711950489)) (node (lf 811091) (lf 122056797306916) (lf 811091) (lf 811091))) (node (node (lf 87046201075363972919820312) (lf 878287699444989976) (lf 999907975236288582) (lf 87046201075363972919820312)) (node (lf 11806492703664705568800) (lf 8264852999531353325596) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 9371954918371161194654) (lf 9372081032898448162936) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 8523833403) (lf 639588118269378572) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 918820095354028164) (lf 141303956119745) (lf 7231790287708884205582) (lf 918820095354028164)) (node (lf 90067113590792198824411146) (lf 900827139132686376) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1794243) (lf 954849988058644510) (lf 1794243) (lf 1794243)) (node (lf 131407143297191) (lf 107764152565802) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 14429642887) (lf 3359023) (lf 6051252716781923729434) (lf 14429642887)) (node (lf 417811) (lf 1135006071473012788) (lf 417811) (lf 417811)) (node (lf 14295916741) (lf 1008901980485435436) (lf 14295916741) (lf 14295916741)) (node (lf 138554371817700) (lf 129751902421006) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 1302559) (lf 3408225) (lf 1062939679261327396) (lf 1302559)) (node (lf 11584834533905444192282) (lf 1026938372113596502) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 16846135515) (lf 9298194943326812946490) (lf 16846135515) (lf 16846135515)) (node (lf 9224480056518695862450) (lf 108863462883376) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1008911880453062808) (lf 1026904287253135384) (lf 1071986461069115472) (lf 1008911880453062808)) (node (lf 106115288670369) (lf 9371702679952213475356) (lf 106115288670369) (lf 106115288670369)) (node (lf 12987084341976316379168) (lf 12013928496) (lf 12987084341976316379168) (lf 12987084341976316379168)) (node (lf 14020102025498824900700) (lf 7231817308207136849932) (lf 14020102025498824900700) (lf 14020102025498824900700))))) (node (node (node (node (lf 1204359) (lf 115457138711704186634747966) (lf 8707601870102859120652) (lf 1204359)) (node (lf 125906229436549) (lf 864776899690758172) (lf 125906229436549) (lf 125906229436549)) (node (lf 7822338331541218279556) (lf 9297942725255005323292) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1876069) (lf 17181335680) (lf 1876069) (lf 1876069))) (node (node (lf 3288604685) (lf 3244301) (lf 9445624756539425865742) (lf 3288604685)) (node (lf 61026049810471) (lf 109964249595948) (lf 61026049810471) (lf 61026049810471)) (node (lf 15906611405) (lf 900812289283031080) (lf 15906611405) (lf 15906611405)) (node (lf 66527500738633) (lf 108863664291910) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 50031738707987) (lf 3522875) (lf 1062934181703188506) (lf 50031738707987)) (node (lf 466967) (lf 963875882702389312) (lf 466967) (lf 466967)) (node (lf 12618104422856248573974) (lf 1144024264971190316) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1144045712428351662) (lf 96767358402586) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 122608365592731) (lf 3359091) (lf 882802289357127728) (lf 122608365592731)) (node (lf 138550948823196) (lf 1035953267949748324) (lf 138550948823196) (lf 138550948823196)) (node (lf 105181121531399715324264476) (lf 8412724213885960978504) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 16443547829) (lf 129755660517446) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 4630814725) (lf 8658083965) (lf 882782498147827724) (lf 4630814725)) (node (lf 15503515811) (lf 1134992877333479452) (lf 15503515811) (lf 15503515811)) (node (lf 8486430125394151096454) (lf 9298059818845317169180) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 134706081112293) (lf 1112519959240359948) (lf 134706081112293) (lf 134706081112293))) (node (node (lf 46732801155093) (lf 3490073) (lf 8191075026037589147668) (lf 46732801155093)) (node (lf 1071961176731410574) (lf 864786795295408174) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 16040845519) (lf 7379562412976084877352) (lf 16040845519) (lf 16040845519)) (node (lf 136904835670185) (lf 78074720927756) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 15944730714125) (lf 3260743) (lf 882793493264105504) (lf 15944730714125)) (node (lf 2023591) (lf 1008916277022687304) (lf 2023591) (lf 2023591)) (node (lf 15101255833) (lf 1135032458745249836) (lf 15101255833) (lf 15101255833)) (node (lf 8657936433) (lf 120957017227296) (lf 8657936433) (lf 8657936433))) (node (node (lf 53328528793625) (lf 3416479) (lf 8560181070686570725444) (lf 53328528793625)) (node (lf 17114341567) (lf 1144050654123114616) (lf 17114341567) (lf 17114341567)) (node (lf 69825364418591) (lf 9372081013107238862932) (lf 69825364418591) (lf 69825364418591)) (node (lf 17249018101) (lf 130856782774366) (lf 17249018101) (lf 17249018101)))) (node (node (node (lf 891803995751956615) (lf 8658034753) (lf 8560280119092047478796) (lf 891803995751956615)) (node (lf 128104984289445) (lf 1116979578335592478) (lf 128104984289445) (lf 128104984289445)) (node (lf 745539) (lf 9298185919634883772444) (lf 745539) (lf 745539)) (node (lf 1892455) (lf 98417028759584) (lf 1892455) (lf 1892455))) (node (node (lf 1237015) (lf 3375401) (lf 8781541973183208931348) (lf 1237015)) (node (lf 4362477609) (lf 900818890849321012) (lf 4362477609) (lf 4362477609)) (node (lf 14698569875) (lf 9298122875837170237480) (lf 14698569875) (lf 14698569875)) (node (lf 1126030764565946594) (lf 81373390077966) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 14832345243) (lf 3539287) (lf 90165322530852) (lf 14832345243)) (node (lf 12416622745) (lf 1008922874092453972) (lf 12416622745) (lf 12416622745)) (node (lf 1117015867253227672) (lf 8265042163909842763828) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 2007267) (lf 140748495257636) (lf 2007267) (lf 2007267))) (node (node (lf 106113677910169) (lf 810731505138958360) (lf 8781650087062056714310) (lf 106113677910169)) (node (lf 12953575601) (lf 756690502258327580) (lf 12953575601) (lf 12953575601)) (node (lf 1843297) (lf 16577052686) (lf 1843297) (lf 1843297)) (node (lf 16980598971) (lf 666609713483513868) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 2080497671) (lf 1157564759124213952) (lf 7231844330904412749838) (lf 2080497671)) (node (lf 90068884532267569981440010) (lf 1008898684836642856) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1925259) (lf 1134993975837818910) (lf 1925259) (lf 1925259)) (node (lf 9076870068535266164902) (lf 16576544810) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 31338296188949) (lf 3375413) (lf 720660608143589402) (lf 31338296188949)) (node (lf 1466515) (lf 864793392365174842) (lf 1466515) (lf 1466515)) (node (lf 117112149942421) (lf 900822184887795756) (lf 117112149942421) (lf 117112149942421)) (node (lf 138554371768524) (lf 87970862596116) (lf 138554371768524) (lf 138554371768524))) (node (node (lf 52228882915343) (lf 3375461) (lf 8707854084876131860516) (lf 52228882915343)) (node (lf 16845889723) (lf 1117010368419266646) (lf 16845889723) (lf 16845889723)) (node (lf 14967070875) (lf 8265042170506912530496) (lf 14967070875) (lf 14967070875)) (node (lf 8121131093) (lf 127555160834096) (lf 8121131093) (lf 8121131093))) (node (node (lf 15235063971) (lf 1135014318682636312) (lf 15235063971) (lf 15235063971)) (node (lf 9445602264933327044768) (lf 864776894657429532) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 15101321377) (lf 13289021510) (lf 15101321377) (lf 15101321377)) (node (lf 139105067180253) (lf 8191048000041778364428) (lf 139105067180253) (lf 139105067180253)))))))
set_option maxRecDepth 524288 in
private def p40538 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2d342a38b6724d64ad42ff81e303d2297c9538a3aa56b01a49548731256549ae23f847508da1c5c35786f924d54ace7a380a11db54a7e2aa81eb256926364c6929f2557218c4258b36a53f1a0c2368029002a4a7c16f884d1736155c2a4853d0aa6280420f8b6f170a2d5c0e880e3099a22f47c48231081e2edc3568baaa53f11d42368029003a005459185490a7a154c20f8b1b163e10f458b84cd1f123e5c207842b164e1ab4595498d931a155c2ac929f10964b3294fd2cb16ad263693e898d1402212c4f98553258e27a24c6c2c3004a005496392ab131a15242a98b3b16ae20fc5a883f107220e4c069929f144526361aa8683167e1acc35c8541171a2e244c68b72a54f03549594865a4fa4b0c95e8865254e4b149558b90a58b1a0c35986b90a824b14955c3f125554b3e3b78342a58b0b0c4f98b8d17122dcc1aa898d8462038c4c681b1117b0d54129810711c6267445e498d84621e9c95482530e62239c8fe889913194b0e95e8865254e4b1496192cd967e4b2e93e92c787e24b02961d2c70fb24b0c93e92c987e24aa2963c7cb077e1eb441a8833258e133c23f84750e36381493e82ad06864aa4012801d0a524b22963c7ad077e20d441987c10f9619a4389866f258e4b2c03580691bba376404b8e04a597009400e877706861484964c18f01f14b1e17583fea58b1eb45c885630aca1b243658b4d10ae1e7426a861309922eec70292bf8fb21dda95ec865254e4af41df87ad0ab2150c5c8924910ae20d43ec8bbaa57b4a9c4328365077e1eb423e846d257a15142a89249106e20d43ec85ab0ede4afc33786ad0686043c954847f08da1bd400a8029083e1cf49618f91167e2d7c2078b88a57f4afc96184cd167d4b0e42b84c916a14afe23a801d005210f47cb8fa71f4a178c5b98b8d08562cfa924c47d08ea01b40358029004e007400a85d52492077c0d252bd8f5a11d40148027003a00545c886c90d962d3442b861309922eec70287d90f2e20d441987770cde1484924834290cb4a9c432855503d6155c95ad2c1169927563cf831890cb4a9c0358069256e4ad42fc85cb0b9221944fd8a5f255206ec7628887812e3b8a432c069256e177c1e7881b0f5a11fc23e846d0052009400a87c10a92154c20f84e1257a035496192bf0df61be43f487d90c3e18cc432877713aa221c4978e051bf637847058dd90916100401c84eb08294b0e4f492c1899a4aa295fd2a9099a1cf459d8a23017a3c4a95ec06d00d2009400a838f01b205d295ac06b256e0efc03681ab256a4aee036806b13f6297c0dd8f411dc64ae60bf8f18a56f0fc493e52b58f5a20d43b7883708fe11d4012801d0f9614f407c83430cde1c6c957927ca56702f4958c06d00d63b7c787817f1df94abe3d683c9106a20dc3b782ad06854ab62368015005210845af8b8915d22cfc207820b1e9d4aae26792a980d601a479e8eef01263b42953c2f124f94a967bc8f77088e3dd2951cb2f10c62e42950c0f906854a7e05e9292a53b42a40a48fdaa5374a647ee813d1fcd4a660a1813b21794a4e03680691dfa4a4c77f52978856437a94ac7a90e1210ac333529382763b02948c897117d4a3e7a984471e9d4a362e881aea4d72e8c5458027002a08949358aaea5170bec3d687e50eed4a261988776857f1e9c30782be86330be418c528793e627f442d89e4a50b2ddc2078b5ca30f4a0c8c3829320414a0e1438289207149fe1d6827122d31f541bcc2f506f140668b490190516457293ec06b00d249f494180a324fd4a0e03580691dd24a0604b8ecaa4ff027475f527d80d601a4777927b9da202547bc526b841249aa93cc9cb12ad49de3ec8832a4eb3d9c1458faaa4e73e5c938c0971dd949b6034926f24da49aa937ced11d9a111c767526d85260a1c7b7526b80d23b1c7a5828b1eb50afe2158664857b0af419b82bea4d31814089816503ed499693280c4a4cf07f41235265926622ce4cb88b2a4c715e4097465d8f5e08fc30d867a8caf195c3af865ca4c3059428785aca4bf21bc1df8834a4bb0da4136416182c2496e034804100ed49661fc83e70685495e293843ca4ab01a4251804300f1494e4c88931934e24c228fc7a90a3d4946250804102de01da908c0452421493e15488fb864a23ec4d7890e887f101c21f524d80d2011424e8078a4972efc5c8884f165d23f64ce88fc84df08ec33f426984d20cac137524981d2039c2ea847d0061491e035808ca48b090c309867a84f3019c13c5243936e23a2920c59b247f228491ec99712cd48ee200862d082548e6200848f0c5a00fc20948ef8f2e1dda447c88f11dd48de36a8480a46b00fc2008413042248ce49a88db92e6236a918c57b0eed48be36a86f891d726e44755221a44223aa916c57f090148ae369829d04f148a601f824b0c52083a2c4c5890ddd489e28d875912b226fc4d04939936e24e2912c8e9136e227290dc3cb0fb2486a453c9b7114d488e4db88c2a44326e4454521f841e227c46cc9a711b125ee4be897aa43b134c28d521b8f5a172c4348834a43312fc38f52178f5e08ec1a1521589860242909c215043a00c2908c49d0841483e3d68713241b090c340520b847619ea904c53101da1592903c6850c1e18c2902c34724070bcc1068306a403098c12d8342a3ff0d1c1ea51fd8c1e198a3dac7a30f69) (ReplayFast.packedGroup 6 0x240444988b922de2cfc2ac928701c602fc0824b7ba2da00a42368015084a0d2442d8b7b174e082c96492870ab22d448b7c6a3081e45ba964c2f301c602fc0ea830b256b4b4c081516d88da11f42d58029002a1094180802516362c8c5938b33041616348b6840f162e156406c9287017e432a4cfc89b133e1d626f1c95724392e3693c88b693b3278c28b802913b215342a9836d06ce2a2c1a487ab10ca11d400e8b8d0886378c964832b06520c9c1a482f30f5201b407192df16be4ad49658b7b109e041c5b788b70fb2226c1c1890b160a0e9419252df81c60bcc3c680bf25ab4b5408252dd92020c226f1c7a916362c8c4f284d30f1a02fc0718105116e22e444d889312ae253c90e85e309dd2e364ec854d0aa60db43e1836706562a2c18087ab10ca378c5c652d3a5ae22e26f1c027002a49cc309844f044219625c6c0150602009c1138b8d1bc6218c5c44de384161a747ac4b8d804a005418080d91636279459380bf04163c024ecc36706560c044f185170f562a2c43284750052009c00e8015087a27642a48b7713da2e345959273044e378c5934b8d88ea0074014843d06562e32939c6130cf92e362368029002a218c3548b8d1f3a3ea433e84470c2610847c74b77962e218c59f49ed8d2e10ac7ce49d993c6145c23a801d005210f400a836d06ce0cac54583010f562194236802501b2157420f8b7713ca27b44f492d324e6276296dc92525af26fc480527387521e341a482f300d601a496b81b124de0b7493983d3085624944fc88930cfa24043098307041627da96bc06b00d249bc0e092732552112c7a152d3865a0ca4036806b034a17fc0d74b77802a11b4014841f0a2e11d400e843d06560ca41a482f30f52038c5bb8b1b256a4b2c08388b71136242c19283ab074a0ea45b78b0514aa172c968c7e510694b2e196832900da01ac0d881bd034a295295ac231045e2d94562867f0e2621345b74b778a2e11d400e8029087a0d2405f92cd16ed4ab644d890b06492dde071832d06521ea4036806b020a3b7c77e88b71136255c90e85b702fe06bc52949e38f56219423a846d0052009400e801516ee1f341b6836113c6152429e855301b2107c5ae8ae513e210f459e8a5d817e4b324f1c8650f562ddc3e6836713c6150452e49e390ca1eac5bb87cd13c60d9c956853714b94ab63d587cd06c20db4196832908da01b40358029004a005406c855d083e4ad45748b5f13e62cfc05f80e11e223c1c9568a58a56b1eac3e6836d0aba0d841b3832d065201b403592b515b6277c42780e115f64a3452452b5802a11b4014841f004a1eac3e6836106da03641b3832d065201b403588631636279458b80bf01c24ad452752ada55a06ba963c9cb13094ad60d78f111e0e4ab629392ca96f72dac42d8b1a96ef2a2c432847d08da1e443c787930f2a2ddc5708ae515da2bdc2a0853d15be2ba42d586a30b1a3eca5bbc0270f2a00543c882270f261e3c545886508fa11b40128b770a8214f42a285ab01b24ab45bd917d96c62cec6f1c20b0d463d625bdcb7b041627dc5d380bf0b1a3c325bdcac713ee27f44f4858d0d4645f25bbc78f15162e045bb885716e52dde3c88b7704161e4c5ae80270f2a005411380250aae03644f88ac7817e3c024f1c36713c614dc2a48a5d963e218c5b949e394ba0d9c4f18b5d163614f44318b5e94bb0d841b38adb15ca14f44318ae893c7009400a836106da03644f192d1017e378a4f1c36706560ca4545886500d6278c52e8b1f258e4ad41178ac705821c4c4268b8494bb219454592d1017e009400a836106da03641b3854114ba2c5c3548f1094bb005400e836d0a8214f44328a8b13c64b4405f878d004a0d8406c8345065a0cac19487ab08ea01b4035802925a61dac33e9257035e4b5c9588a5893c7278c012801506c20db406c832d065201b40358b7b035e2972969c53d25a202fc3c6834525a64b5c96cc84d17354b5e17981d502064b5645f8309112e241a969c329064e00542a0853d06c21f0c3d58a8b004e20d429087770c26089c43192aca5a30db41b389e513e214f4964c86313e5278e012801506c20db406c836706520c9c036823125924ad44f192c786520c9c0368b0707061f943ef8b8510862e0252ec9f914ba02fc9584b7b804a00541b0836d01b211b401492c713f22dec05f85410a4e107c5a492cd9e223c1c965c4491e114b1e012801506c20db406c836706520c9c036823125924ad496589e38a7a4b1c4f192870fbe0e0a963c0bf258d4b2e1968329064e11f423a806d00d62c1c1c187e50ba617742ff81a4a58f0ca4193806d0a8214f49638b3f1606213c1c187e516ad4b261b68367163e27942a080bf162e4b1e34b8f10a56b1e34179836d068a0e94192890b113623fc1848307017e081c4ee4a8b90ca4ad454552c587a64b0e45d89af124d4ad696192b514fd4b0e3d5886310ae29c45478367257b1e3c3e652b5803a005423a846d0052152429e8553083e29d421e92a7899a2a1e7c48a839f2e11247d4486588ea11b4014801d002a219454592a70a9214f42a98a79083e29ec53a843d099a3e247cb840f08562a0c3568a86a54f29fc93e8863099e4b24538499b933a266a94fc3bf0fb249ae9248834931b05248544865804a0054432898d177e212c4268b91165e4a7c4fd927d258e)) (q (ReplayFast.packedGroup 6 0x2d341df86a9249244bc2f59180839f161c036806b0bf2152c2aa853f034e2d9c5a68b7d14be1ea426980e50a3a13b4224844722e9072654587eb038e2bcc56381ab02d60d24179806d00d616942d48b9116ce1e341c9838d165e492c5868aaf074a081c16983071202224c49283d30386297c07483cb034906ae5638a8b0fd6071c5798349147607240d581b1039e0c144fd41cf958e11b423e81c7039206ac30285ad0fd62a2c432854f169a1aa45a68de31721072601280150a0a036a0d5c7eb14762b1c0e38af310ca01b40358b7b0356140485e8b91039206e40e789fb14be2cbc07490c3877a069285ec475005200742a585470a6627ec5a6843d01764b320d5ca3b08fa11b4036806b0b5a17e40d381b514bd069e0d3833903552dee3f58a3b158e071c579886500d601a45bd8fdd20ea025c85d4b7b88ea01b40348029003a030405d8b6713f6140429c854f087a2d345bd813f20124044224900696f7440c87d844921f92b1e3f581c715e601b40348ac716f6430c0ba8a3b174e02ec4fd854b172242f45a2cb45029643360a08ff0a17b01b403485f122d92e9e0368069217a2e9a861c7eb038e2bcc5458865004e00548618b4d155e088410386a91eb1432e3d6929ea18702e45bd8a8b0fd6071c579834905e6009400a854f0a6a27ec0698b7d01c6430c1c98bbb0f0e4b52861c54725452dee5638a8b0fd6071c5798349004a00545b38b7b21862eec86380d901b615541c992a2a18f01b40348175147603048638ba6a1872bcc5b3878d05e601b40348025002a430c0ba80b901b215542a1830917222df4483858d09a6225c4a984ee96f71fac5638a8b10ca2d343548b7aa1872d9c5798025002a28ec06d80c10b2a2e9a5bdc06b00d22bde7a18ef501263b5a563c1c70fd62a2c4328ac717222bdc5bd8543169a1aa46f1c4c91f512dee57b87eb1516071c56392a316fa044c5c8847d08ea07940ef8a3b14be175486685bb16f52bde3f58a8b038e2b1c5c8847d08ea378c51d8af716fa4a8c0ed8a5f0baa16ec7d88b7b8bda3e9a57bc7eb1516071c5638de3147627ec0d88af316f6297c07090c3165e0ea41a48af7155d430e5798027002a0fc45578221040e0b547a650b59722212c5df4b7b83b62dea6f1c9fb03622bcc1a4830581760c144808893117204225bdd24b13c70f2c4f1430586920bcc1824ac783622bcc1a482f3158e28ec5bd89fb0176042445c889312020c161828207155d2dee2ff854b03c2044c5b38a5f01824ac2563c1b10692079c0ee81e913f6297c59782dd01c20ea456341c78fd6071c5bd8a3a94bb257c1e989d9913224a20e3c7eb14ba2d344ec8b6708fa11b40368069004a005409b81c701aa044c2aa8b910b5a163c7938ed302763cfa0e3c1370fd629745a689d916ce11f4236806b00d2378c2d685b30c0a15544fd80bd038e42d47f28fdd01363f3a85ac13b216a205c557828b2185071e03690a9038e0e445974de38fd629745a689d916ce01b403490cb1bc545b60a281391ff92e9e0368069174d431e0368069218d432e3f58a5d169a27645b3806b00d2432c2c78b910aaa27ec05e8edf1d8243b604b8f0aa1971fac52e8b4d13b22d9c86589fb0aaa150c86681df254543365be8b9108fa11d4036806914be17542dd90ed224a04fc82e50cb817a3c326f1cde3218f163c5c8855513f602f485ed29b2539378e0368069168a07345c8855513f602f45d3d29b215d2d160368069201a42f409f910094bb1fac4328a8b13b229745a289fa96a3449c82f813b22a92d165a28b5116f70e3c1ca8b2f10b22eea5a8c06d00d228ec3548f2b1dae04fc7884b458226033451d86a900da01a47958ed702763d0a52ec01508da00a4222841f16ce03ec2b0856514ba1aa47c78fb309d63c440348ed71eda0c4c55782871eb12bde1698ac787a64b0c08348bb935e22ea52ec06d00d618142fc92bb01ea069a4ecc7eb151621944ec8547169a29740368069071e28ec3548f2b1dae04fc0a18f110a0a3eca52ec9d910ca2a2c3f58547169a2cbc35482df05e23dfa4ecc7eb13b1278e036806b01ea4a324eccb9110ae4a8c1c88bba8fd721943d587eb133e27643c985490f9a2b1c57449d990ca1fac4f18a8b13b2267c57487ab14ba1f34563c36710c62b6a52ec78f10ae2bda4f6c95d131726744c549d9933e2b8428b847508da00a400e80150aa610f420f8adf13da2bbc4f989d915d927ce3d5879124e60cac3e649d98d46103c7c7499f8f561e541b087cc8fd7278c28b87ab1516219423a846d0052009c012801d002a0c044ec87cd0f221e4c21282270fd6155c2a980d9087a45f44cf89f714ba2d124cfc20b22de2b1c4f447eb804e0c0400a88650f5627643e68791044e1e4c3c787791516278c3f5899f10ae2daa4cfc8651516278c3d589d90f9a1de43c8878f0f26009c1808015044e1fac5bd846d005210943ae899f10ae2e9a4cfc46d08fa16ac28b87ab041645bc4cf855916a221045ab83bf24d5267e10583490602009400a80d9133e215c4fe499f85e61ea407180bf0616432c47f85e31136378a3f5c46d08fa16ac0148015084a0d2418082f30f5200945af8b89172a134c105916f167e156406c89f3017e0c2c86590cd218e23fc3f58621133d2dee014846d002a10941a482f316f62d7c5c4820b060e) (q (ReplayFast.packedGroup 6 0x111c9378f2502763cf2810c06d00d6069c4c24a558f4601b40358a54a01f285c0d9853f0aaa152c0d587a300da01ac8078a55974e161c2fc81a720420d5c0dd8a5514a61dfc35587bb135626fc52b84d3129e13ba839c06d00d605f40bd9072a04301b40358ba70bf2069c0dd8a46a01f06cc563854b002a0094803c39101b52b1e50b81b30a9606ac23e846d004a00542d98ba701b649ac0d58a8b035606cc5d38a8f0a7e155456388450efe0d5c3d18bc316ae2e142ca86ab09a61eec27789ab1fa326fc4a74ac7835606cc086811505f22a3c3d683bf06860ffc3bf82c3045a1a9c5314a178366285c5638a08942f06cc29f85550a9606ac3d18357142e2b1c5138a2314561dfc35587bb1352226c4ab8a370bfe07ac08b810f143e212416e927d1486298c957822f142528de26987a31fa210ac51b87af1ffe2814072921d0b6e16fc52187d924be217c50f4fff80da01ac0d380e90b96069452183bd1092287a7fcc0e502fe48727e9d081088e41fa7e8c06d00d6147428c80e50b6e069c5024b45a012401c223900a958f152c00a846d0052155420f853f08ea007421e806d00d601a456389b30bf2069c5a28139027e3f4c8049007201e402c0bf9020968b01b4563806b136617e40d3854b002a11b40148555083e14fc23a801d087a01a45a28ff11ffe3f447fc8ffb1fee05f4810c44714a52d16563806d028a3c62563c60500da01a455f8ed302823b0a55fc14b027e3c9a50bc1b30a9606ac50b81eb1515215651f8855143d285e236847d0b6645bc4d9c0b900da01a45a2806d00d2285a2d1c06d00d24a4c77e8ec10c0a050c78641b38356168c0d989b310a22f0a4d9c845035522fe04182711dcd06ce2d181ab036621145004757818206ee0da890a83672afc0128015072606cc1c880d283672b1c55f81ab06b222fc4d9839300da01ac1c881b3020a037c0709293218628120d9cac7157e06ac1ac88bf13660e4c036806b00d206cc0d383bd0bf2069406f8757020e06ec50bc1450272051c7fe41bb942e283405f912f03a906ce1ac81b3140a03840dd8106836702ec52480e10366041a4d9c1b103d2078c084810701c20e4450280bb149122fe81088bf112e26cc0d58359157e168c3d188450d4e1eec3c0839115f542a635587baa043168c0d5884515252ece4228b56960f02f405f8b06957f168c0d58abf10be06aa5c0c025002a03541ca80d8957f211459b49e3804a005406a806d00d6069c50f8b1b13ca276c52745a3958e06ac01280150f5a278c3ec85a30c0a17e42d285a12302497c06a898510be287c58d89e513b706cc05e890a8b4706ac56389e3157e17fc42f85a314e21d5e4ed8025002a0e4c1c88a0914de034c87e45a383562b1c4f18abf0bfe172c2db85c910be1a9c2d1898513ca1d5c4eec06d00d205d450f81b3168a2e9a3abc9e500da01a43ab8adb072a0e2c1898a1f15fe2a640d9811d21f23fc414390f68eaf075454c45a38d4e009400a85a317021d5a2d1c39113be168c4ee47578eae151c1c8839301a62ecc9608ade976743f40ea8a0c8eaf1f643d683bf10661c048be8357004a00541c9839101aa2ccc5d982f30f0243f43898757146d2ece034806d02ea0e448b68b3395c2493c50b4abf8fb21eb492f8835078a0f2455f885f14e12afe174885f15fe2afc54c86a720420754583ca1f072a2b6a4c2c85f149d242e036806b20ea42fc0bf90a88eaf1e8c34a82310f7626a444d890b12ae261419286630eae146c58383af14ad2b464e589a893c7278c0d58a8b90a2217c5994a6386ae1e8c54548e3933a238a4f1c1ab13c627f64288ab293c70efc4fe87ad158e06ac23f846d24961bec5688a8f14c606c42ff88370e26214416b86a713c62ecc11888bc94c74604428806914c606ec79a8ec505163d12935c85116d5493e05e8ba6a4970a64175927ca30301b403585cb034d45f6036900385f61f941c149fd93fa06aa7f9c27100e2400c812813d1fe545be4288a3ea2db0d643d182f30f0243f45098a1b140a08bc1d680e1064a242c44d88ff13520c243dd80bf225f1aac5138547144543f605d8ba6951f214454749fd90a227f25c0c0e301c2295a568c85115a12b1e56390fd154d278e07180e11702278c5314ac783562b1c87e87eaa20f249c4d6c9af135943f642e81aaa17b0f2c29085d4958f06ac56390b2a04301b403482c504e246148838143204142ce428885d17292b1e0d58391158e168c42e8ae8958f2b1c0d54de3908a2e6a5ddc083249d2dee42e8aa6958f217453f4a8b84a61eec44ac8e3133a26c2432c85d0fd7217c59145a38d4e07561ab87a305e61e0410381c98f760c1c0e3d2d7135506ae013801510ca2a2c3f581c715e60bcc1a48ac70b0e06ac0b581c90b462e440ea85a90a022eec3c3885b165e0e1c5578221161a081c3ea8307120622544e087f50dc21bb432b8ba283ab2e444fd8af308fa11b40138025002a2d9c06c85ab017e0e4c5978aaf0442075410390b28b4727ec57982f300da01ac2fc85a50b46069c5dd8b6714be1e1c05f80e10612240444988b90376040a182d2a924de073e050888683932b1c0e487eb038e2bcc5dd8787151606ac0b5834905e6219423e846d004e00545578221040e0c1c47f89071136225c4ab8953039e2e442d5884110b614e42a78bbf165e) (ReplayFast.packedGroup 6 0x225e1a38b6700da01a45be84d314d224044838893112e24944a983d309da13c40d88147017229be0ba8a3a94d3481455749fd8fb211fc23689fd0b4218ba523d2b5064527f65d187d90f5a11f4036806b005200945b3840f12fe20d426483cb09c2297c29f89fb037a27f4302907f21f605fc8a049fd88fe11b4317497f88fe11b42fc862f8df22062264c7d90f5a20d416e83310cd21dda0eac7d90f5a1874360878f0a9214f427081d50eee206419885f910690c26426885f060a033423f847508da00a400e8015177e1eac1b5878f0f9a1afc35a85570a9214f4504868308422d5c21f8717176e28045b78b8517561e9c307878909a610ac071840f0a3a47044ab8725113625fc317430586120c1400e8475019a0c24432836b0f561e3c3e686bf0d6a10fc014847f004e282430e846d002a108403589fd0e360f2411b82b904be1be45bb926d154e218c54c4309819a0d8c264879714120e4c5238a69061242d2534c79707220e4c1b1847f08ea01ac0148025003a00543d687d9077e20d493b8a490e3608ec358861324e6495c293844f2196194c13680d3102e0fc40da4a49846e0b9415c4a47945e217451d4a098f561aec3e644c9819a291c341846d08fe1be400a8391004e08a41c484c9149228245c88af31746083437484cf22ed282642e8b0915d22e2417a8781141129265bd8aae89930334264927c946f1d2439f873323ed1fae3f583fe899311d42368a470d7e1ad43d5847f0df200541c8802704520e4c03483f107be0b9438d9277146e13245538a2f17121ba4038820d203d13264258b5709924aa2523c46d08fe1be400a8391004e08a41c98363148e099c1f88a4914ab1eac95e4a4980d2292442e8aa7145e2e2437480710d3241aa524cb91155e28ec5d181cd099e1ba48a74a4788fe11d419b833f046e08ec38d927706124af485a4a3795d2212c57d4a1789ea1dda504c20d03931e8c1a681c893fb1f6441992890fb211f423a82dd217a20ca4d9c83505ba26161e4871a90cb219495147eb866e0992182d2ab25b22c8a0eac7ad06d61f340d9c6bb0df106ae3d1877f243a1eec5688956819b06ac42e8305019a06cc0d58a7f0fd6378c8658543167e0e443558aa703aa2ba23f5c1ab019a1faa4a6c79b0631242670983429133039490e45a395f603045b7430990ba378a182c0cd216606aa0dac9b3174d03360d981ab08ea11b403680690052007400a854b0aaa14fc21e841f036a079c06681750b4a0c141c78a8a860b01a40358309060a2b7a184ca8f0d4e07544fe41e1878a45f2066c06d03ce01ac0f081a70a7e15542a580b9019a0c243bf878115c10c262d1801508da00a420f87a300da0c2453c8a7514f629bc52384d301ca226444989591356487428e87bb08923c840bd8f3891330bcc96e43098b4611d400e8029087a1e8c1848a4915c22b7c57280e50d56134c3dd89a91356226c4498957129e487428e84f10b7e10ac2078afb15de2bb4309920f157608bc1658a6286131e8c17983091202224c4d586a70f7507860f3853f0aaa152c3d1806d00d217e40ba80b9019a04342d181e114f22cec57086ab0a330bcc3c087bb038e0c220f0c5a30f461dfc44c89090a321aac3dd89a91136255c0f0832315c9242644c877f0b461e8c47f89011136224c4ab89ab03c21eec3558b3c91331dfc2d18a7b14de0784179895f0612215644c89088b470d5c1a68a6e8a3329d456f835706470bcc18441e189a616dc3d1806d00d6487428c831f064603940f08a530b9606945ab83bd218507863bf87a300da01ac0f081a5077a29c435587bb1356224c4a784f1088e4aa20f0ca470d5649f41618a62836b06cc29f85550a9606ac3d181b51412289c5118a2b06ae1dfc35587bb1352226c4ab81e10b6e17fc90e8fff01ca28120f0c855142e06cc2a581b5144e14fc51581ab0efe28241ab87a30aaa288c35587bb1352226c4ab81e1022628dc8b741e18a7e28ac2a58a270b46078242ac1ab036a28241ab81b30a96289c3bf87a30aaa288c35587bb1352226c4ab853f1456045c1b28a3710a9168e06f810f01d2487450290731215078608c92b103c228120daca17036606d408985a2836b285c0d9853f0aaa152c0d58025002a2b1c8078a5501b6261453481b485bb1eb43ec8830836b00542368029083e11d400e843d00d601a43058587036a0b7459e92a9110e2d1216ec01508da00a420f87a301ca2a4c3d687d9106a20c41d183c507921c0454e894d14ea2c0c58b82dd15852a763d18a7916362c1456282dd86ae0b7417a822f1775253607287a300da01ac3bf84d309de253444d89570a3a3f4c7fc90fb088e43fa549c0e50f4643e43bf84d309de25344a7889b1126255c4d5921d0b7e2a4c5ab8357215129a600a846d0052107c23a801d087a01a42db838b154a06d454e8a75204229a254ec01508da00a420f806d00d242fc5818a9d023a01c47f850bf80d242fc5a2807115412a9623a801d005210f40348b1f167a2a940db902180e22d124c2c1b30356152c2aa853f002a11b4014841f204229c44c285cb21f243dc58f8849170943e65b78849163529c65238a710b96212454950f78b6e11d400e8029087a26142e590bf16ae430e4248b16a17f0d5c269877f0f4601b403486ab0f7626a44d5889b1126255c4a7851909e2)))) (q (q (ReplayFast.packedGroup 6 0x9400e8015036e1aec35886bd083e10fc1c880db0726132495b81b5102e0c2493e44c99476211452143598bba182a184c25f06122d349368aae861321145d9926d156d06de34180cd004e0c141c9846d0052009400a8425036e21145218b6f175607542aa81eb1766103c803806d00d20e442d190b91fc604ec85541d596de1dfc52187a314020e441ac80bd15f6242c3dd41b7872611fc23e847500d6009400a830902ee132438b84d103aa03541c888930d7e14f42ee889b11322d8c5b78b3b036e2d7244dc47508fe1c5c1c98a331446290c0db8a2a913301b444d81bb0362240444c90ad0e6242c244cc17f1131240687a873121c5226e05e80c113bd2266035806920ea3f3c302814320f1224e012801501aa01b40358bbf16ce28ec4fd897f112602f4858907b02fe43d2264c02908da0054212839300da01ac01286b50d6e2d9c5d18a3b169a103c26480d513f625fc05e90d9215605fc83b44c9977e05dc23e847500da01a429f81eb16fa17742df910f208604ec8a0430980da01ac18486b514be078c1de81a7034a03a44bf4309805211b400a8425072611fc23a806b004a1c5c0ea84d101aa0e4444c8ad514022bec5b78bab176e1c2405f8309099122661c98025002a134406a839108ea007444984c9088a10fc360853d113206dc5768b9f16c627dc05f92969133009400a80d5005211b421289f114562d7494280bd21b9224e3858707159513462ab85550d8113261c9806d00d60e44264855314be25fc0f181a68993009400a80d500da01a456f8b3b1446294c4f480bf03c643147f6813b216106de23a8029003a145c221846d002a10941c98025088a1b042ab80d5072213242158707036d13265658aef16ca27e438580bf0613103c86e41d585ca0af20dbc06d00d241348e0911721be103c09f8a26804f06dc18280cd08fe11d42368029003a00541848027149e486c59b8845165e1afc35a85490a7a1aec58b843d083e2cac38b8b1b163e2c9c2158707081e4702013c309036e0c14066847f08fa11d42368029004e009400e801502ee132459786bf0d6a152429e86bb162e10f420f8b2b16362c7c0ea8b2708562cdc2ee840f0b7e46f2264c309036e0c14066847f08da211459b87ad0fb213243cc85a1103213442ff89010a331ac437c44d18a662c7c23a801d0052151c21e8b170a9627942d08799103211fc23689dd09f21be435886430c662cac54c877708562492264c7d90f5a1a0c23f847d08da00a40128b1b09a22c7c27080e5099216dc2fc81ab069a2b6c3cd88190df20be4276c6330eed132658d84d1163e134c014802508fa13843bf87b30f461a0c03680691202132435886b70f362c9c58b856115b6103c1a687bb1356224c4a784ed09e2161c05c80c1143e079c0ba44d18efe1f643d687a30d0614ec29f85c9162e279441a82dd12020d6419c866d0d621eec2988b27135613442078893129e2c1c2784309836e0c14066846d0052009400a82cf165e1e8c4228b370f5a1f6490d8a4f06121d7c3bc87990f361e5c58d8adb084a2c9c1a686990f7626a444d89570a3220d448083370cfa109c44b8b1f0a7614fc58b89e501b2103c05f90da912f0394269851c8a3316dc2e48899163d0c2690d8a4f03c22bfc3ec87ad059e2cbc23f846d00da00a400a8309162e1a9428c883512020cc419b8a69084218bc59385a50b42287c58d811d081e444228cc7a300da01a42fc85ff112e287c0ba839501722b6c1a685189217071c191489780da01a408e91032002052489343098a8e15544f283090bf217fc5c089dc8613151c014802508fa14ec27085550fb21eb423f846d106a240419887770c2618bc30285a513c50b3e3d589fc836f0c14066847d0052009442f83090f5a1f640f0889713fa2c341d281b70a8e155429d8b6713f62df4270835101c61ea4269897f106a240419b83cb0792297c56681bd12160b3c3af867d084e297428e497f80da01a42fc85ff170225fa485c7ad13fa27ec5b387d908fe11b40128015106a240419887770c2618bc30285a5147603544ed462f8fb218ba0dbc7ad112e27f43ec847f08da26cc11d81b70c0a17fc41a83310796297c48588190df229a623a8029003a184c93987770a4610f2485cb4d08da01b40358029002a1e643cb8b67083e2e8c34d840f2222425c0bf91d2836f26cc5a681e1161a1f643d684750052009400e80152302297c0db9257087a20d416e85330a7e148c198867316ce27ec3bb81bd0f362bcc06c80bf121506de036867d24e61d7c5d1869b14d228ec0db811d220529a623f846d0b4a18ba4d9c9010bfe17242e589b293fb0dac95e49b3803a11d421f806d00d62d345d78b7d14be1a3c2159147222a05e484e48978fb21eb423e847500da01a40148025003a225c3cb86bb0d621af45a68baf087e24042fc85ff0b9220645be86430c6610ac55789250eee138427c897f836a29ba492c0691cda38c41438e7a912f1f640368069112e154c2a385550d6e2d9c4fd89010bf217fc4bf8b8102ea1e6c8638b3292031f643d6847f08ea26ca44bc47f08fa11d42368029004e009400e81d50d6a2d3444b92570cda0b7244bc1e1161a0e945d1846d002a00a421087d913fa1d7c3b087790f321e6c9078b6715e62b3420782cf1202205444b49018f5a172441a83390a61) (q (ReplayFast.packedGroup 6 0x1e9440f4433880610ca090c0650241049e0328126824b0194092442d880610b2218c4030861048e0328122860f0bcc183430b85e60c2a042c063010910be201842e933b0e948ff407380c201ca4a8c951154d25f62608acc92a31294552492b8976277a48fc92b123d239e49588e6918324ac4604945935e2512486c9af121924864d789509123248444848f1924223c246ec92111b9233649088cc916b248445a4941937225024a9c97d12a5260e4ce898291eb267447a4981937e26824b6c9bf137925264df8980922f26fc48b48f7939623da444c9a7111124f64d3893c921f26dc4874885936e22124a3c9b712d91d664d28758928b268c3ac4463928e118a4a1c94508c525064a1846292232524231490f9282118a192c91106492436487832491172434192401191160042448c891002122364468010911322240084885910a00425b7c14f00ee11a4097497f876a25fa0ddc7af03752d9e3d6927694130dac50445db880a176a4f9c6ad13e52d963d7927296c71eb492f4b5d80da498a5abc7af248909be3d7826e826301b4098412d80da04b2099c06d026504d603681348887101c221443b880e10ea044c06b01112d160359214812301ac04848318f5a20c21c1c2fb070520e63d6883890671eb4419412f80da04ba270c40909c101ee034807a80eb01a403a47cd8f561f3220fc405083d20de3d68836816f0bfc05b467d8f5e19f259fc7af24191a063d786808cf31ebc33c4b3d8f164812599c7af241519ee3d7867a8cff1ebc33f4441880e110221ec40708791876205861c883b101420e4425880a1092211c40508451086202842084030bf4100408b80d6022a03cc06900f101de03480768a631ec42984b05880a2cca509c4c316091da63b48a1293bb10144ee40279076009a4cbc405242125c64cb89709127018409f80a9112601ca123c677048d2cde1a181110622034a599c04b093214343288424965f18145374b2b8976120257dc57715f529be24c8a6e811b01ac3029269022614141fb81ef13b6015c155808d164f119423885ac96470aac9334b1f80d6061c93181f3003e02c41f283f701122c6e1558342962f18d43228776961b1264202850108492c2626182b30e352c1e1f282b105dd290e03484a1148508ae1308342844708ac00c8222960b01ac02b82b501192c0e1ad836501a52bfe0cb834295f715d43bb4aa7954e12b425791ec92270c94495891295e71f142b248c593722312566c06b0afe06745664aef88121202524c4050096108222ec06d1491116e5928b39108e2cc222cc03d08ba116c22c84eb0b3a10444b3c967132e24ca566cacd025d2b0e3f1883491d32b0c4744aed90520adc38e4ae98ed61b7433e872095cb17c42cd48c3918603144db88ae931326bc4c44ae189aa1dda534c5f914d12b7e2fe8aba934326843ac4adb8082055405680da95ab03a41e381a495a300841124acd803e022a469c97d11a52b2e0349250958f027c82c4ab7893210142d5850d09f62ada458c9a7116125e64d68978958b230c561c9b71259256e4d7895a95771f1443c492f8ae624ba55bc481155f1b7436d8776811f01ac0474aa7954a476c25991d6954b12a425391de953b412404a909893fb18044fe4a99905e1762549c8270e392a3e24c92609517102c3bb4a7f8bc6166a53dc50f01a929e61e482ba94eb27940fa4a71a486263a452c921114929be28085ac94d314142d649639372258a52fc06b148e004c0454a5d8ae61762529c405093a01143248420949f01b40569262949302b42bf812e948f12840358a4382d201da519c7b10f5a177250fc46908ca286e3d887ad0ba5284e19987730cf52836336871a940305ac0fb48c9932e23224fec8270bb127ee3fe88090eed27e63e4856293ef044c4f8c50901a927a63e2888293cb0fa41fd834293c70bfc17e803093bf19b4228843e93bb012424c850f083d276e0c681910685264e11891fc92e725cc4c945db8096108a2ebc5db08e2175a4e4c47308f617524d9c7ad078a4b4241ac7ad106925fe3e887a5107e1c2c40f4957822607da4a7c6050b61252e1968329035d24be2fd85b09253252c231492588fa11d492483bf0ba50dee17a811d06f5245617a837a9217272c4e44903a5b60f52480c7ab06d61f3245fc56f02fe048a44dc33907fd22664dc892e9127048c911889c8eaf229449089368b4724a449589c689a326bc48144c9817e0c8a184c9cb12290c161e382b883c3086c1cb41bb847619f20dbc78d017e291a0dac025002a033608980d4804f0c14066847f08ea11b40358029003a009c0db85490f32152c2d085470a6610f40dd81b483ab0eec52441b587261324012801507224adc06981b483771eb43ec83bf1032292493b86f90e361ac411d9272836f03340138305072601ac0128015036e1eb43ec83bf03c2486c92f8a490bf217fc1c880db036a284c50d8a0d117e28120dbc0cd004e0c140db82cf07220e4c264806d00d6009400a80db03aa18142fc81a7061221142d181bb14cd0c26036806b034e2d9c579875714bd075601280150726036c264847f08ea01ac0da85ff03d6078c0ea8b6714be0f8444c8a490e3907560f181eb0bfe009400a839301b611fc23a884516de07542d18a670e861d1444c90d305ca1c720dbc0270726033423a846d0052) (ReplayFast.packedGroup 6 0x4d6a107c1fb041d492e36a82b30986284c92586f8a6b710949acd1170df14d469a88ba6a6af13042ea535180ae4d429aac5ff0ba9449e0549126a6a7064c5be512f832644ba9a8cb7d0566276c1fb825d05cd4d3e01f88e924754d362bf81aca477123c91d534b9152226420853498daa1c7222ec19d08b94d1e0fd841311d209e29a2d2510b854d0e2848455083d4cae03286d112522334478932aa46748cc107525f895e497a9a0cb1b267f0684045533d8c261dda995d32b02454cee2be857b26194ce6260808aa66f15f42405335807e18b420a53338da2243a534c52b087905be2b9816f14d14cc63688940a6131424984532f85364cb63688278a657002c13c53298942057403b5327891a13ac8ff896722214c963f693238be2167a990c34d0f6d4c7e4748412a63b149c98b867b08854c6e2478410a633114c5535317880e114c4d2531581524b8a989c7e5078a20ca1e1c3c3026547fe01e91fea62325b43f7530f8b061604986c6390c961dda985c5012613113c20f53078c92089a982c5f90b554c0e4528072a60315b497185e52446427297fc4b3121d2c6e0458b1b248d4bf69448072a5f706fc06252f9856a0adc1a152f789fa4a1a97ac89d1272228c4478aff000e2682979c1a103460d0a58dc3c716354bc60bb808aa223179488852ef8532491a976c159015a04ca975c41f084218d428352e9814e002c06d830104214b9e10b8030a5cb180c3e2925911054b8e0bd856f02454b8630185aaa5bf1b4c13c52dd8986022a96dc05500ae0d0a95ac49b25692ece02584690b0616047f6842495ff12bc5d9419b83362bfa96cd28709014b56269851b09de3f444ac52d180924b3624d8509083d4b2e95688df04a54b2608a810d06854b0e489895ea537101c94d52c180ba0d0a95ec0a901894aee39287f0a56f14842704811893e204428885b2a16b1b5403690b4a56b193c91752b1846e0aea553c4bb154d4aae2f18596a55319c415d52a38cda1b1294fc4a3253b010c03b529b8daa2caa94cc4a300f54a5e3388440840b0814063529582fe224a949c50501ad2e9e2618ba6a51b12bc330842ca5131d5c20952878db24a1636b8776a5071bec24087e90ace167293bc18b025d22fe054813f117d49ce3f48596a4d70a1c839c6d303f641ca931cafb0eee1b6424052618da6243a92fc6d31281495e30f8412a4a325044b7524f880a126c240524b96ca1c6a924c52309c127c602489f0885f126c21752458daa2832524c02b044910be3278a4881bb145c21740d781ba005c06b522d822e07da90ac49f0c9a18ec90a4419893618e4325841915f616cc3788480a45716043bb494996fa0acc5098191031a276c90083f705dd18c64c389490c61488624f86f515df20443ff8afb15de1dda90ec49f0c7e18cc90acafb0b6216b43ff8a1693ef01244fb51ff891a47fa908c4bd248d48364028776a417127c904c80b0de948163148412a3ff13ac20851fd8f8a47b63048882a3bf012c3278424a3b718248ebc8831102474e3ec8838a3830f143f2883889db18fc27651bd8c2619ea8c0c46508e61be28bec9db0116023c02a82af068545be0458055068545b62848424a28f232423151418c3e1be2897c4c10bb1449e2b78929119a048a88bc6d90dae141e27b85070eed44562b68126a22315a42cc510f8a5603e287fc6430df143f624d86410df1430e86190f4a1f7010c03a50798c5a07ec3778a7104f12aee4138aba937326e44139078a1f3209c2e950f782262bce3048af2a1eb02a40a08122a1bf18b4054848f0802019436881fb08c624a44a188c911ba24c409182110182105286ec34321b703bc0798030a19702149108278a18f1e7428a46e589d600f424988c7244624c44b08fcf0dca1672861cac51f9d42fe0fd8278a17b19b421d50b9925a15b448750b5897e48b2859c79d0ca942c6293843aa1571b440fd90a9912224a284cd09904f142764b08598a13323c4494507f893a011403b507b88a610fa83cc47b0e2d2e060ff8b80a0ef18242b15075829a2eba839c2a304f141362b48928a04307f4018500f89fe1dda803c3fd05dd3ffe48f89d29ff3052c01a80729fe301242124aed829a2bb27f6c63d0ca21dda7e9c57f13713f3e27584149cdb1ab430986549c27209c43f4b37808e2cda5dfd2230ada2efc0914de389c616625dfc00d121d2ede2b680a9024d2ece3308430975f02b40974bab893201242878424974f0acc9234ba3831e0d0a506c4bb14192e7e2b788929723042c0888342971312ec21e4b818c6e19a430e4b7d85662dee261808e840b08144424b77897a01640484aed815a0352574c6d1053609ea566c5fb0ae612fc2ec4aa78cda10fa552c05912552a6625e805901152a4e12f82f093fb1d9457449df8f624822449c035112507263c081c893971a3c94a49bf89862bb24dec4bf152526e625f89fc936f12fc54c48978f52225a45fc065117d264e3d38992935f0a0494149a7827e4a624d2c4b924ad09de033827684fb019c13e49a38f4e47f2332c7a70cc9199e3d386668cc71e9c33144118802104213fc06704fd09ee033827a9343019c915441588021052209c40108250dde17a83768a371ea428d48218f5248723dcc7a30f711ef63d187bc8f6f1e8c3db47bb8f461eea28ec7a90a391e963d28820903f))) (q (ReplayFast.packedGroup 6 0x1fbaa67c3570d4e1ef2a66c701103d041e0718106a99726b43dc54c981ea06baa63c38307820ba2a62c77b0d4e1edaa61c22f0499168e2d187eea9831e041834ad580da01ac56a508585164212a5fc90b275552f6385884d0fae4f0aa5dc0971ecd52e61e48836a6c300ec9b054b78fe252d64b689aaa967203c2d84a7b802a009453d47a58fae1e923a9c7530a3552c61ae879f04360c62962c29905dd2e56962810096bf289c5ca859516bd42a640686fa84eb09cc13a90a8a95f205c37d54ad851628fe24b8072944f289c2c7859116d5289e513858d147d250e498894294af16e42de8a5696df061c0a78b6f00ee007c232808aa95705cc94e49a183f62682a54c8150eed529e02c8030a94b14ac33b8342a7ef101c9fb53b98da64ee2a51c177011d528625e8059153210f40bb85170b85297e260819314bd42c625c90b0a8ab149ca2a53ef890e4fbaa4fc05115fd527623c8030a9370acc9085499850e01caa4bc01300e952561b68a5495a3004c56854938042197421f54918c2619e2a47c0fb0bbe07d2500c3f1140152360588185025d522e0b38074a9130c4c110548780b22a9aa42c15708b9520e326863b0eed52060ee8a98a71311a49c4547f9f5651f604d8ef692270bd41d789128ccb08c43078664a8f7130c02c8673087d51e636a849f27362b0c240523b8c86128c9174315862a1dda91ac03f247624d444789730c5a123c0fd82890da248d49e986ef06020dc43f4839ea8ef15b409e8122a8eb124401c8410a8e711542809446a8e30abc155937b13b607d2a37c41128db259c2cb546b811607d402a805713c951a632186f6a8cf061c54c5465816a1382a31c28727e34fc4039546183262a62a2fc407089e2692a2ec80d0ded516e1f5825d05e14d7624f935ca74b0d2c9d2410981ca2082080c109063e040294bc05d252d41de3e29076a583016c9605459893a107aa2bc3cb02694e1e0ae9386a8ab15cc25c85d293bf277c2ad40198056006406c5453849a22543dd54518d3e1eeaa27c4d309dd51363508a629657101c595544b80b212f421e50bd897642f2a24c4990849511e24c841ca88b1dfc3dc54438b421e6440c540f8b960f2c41b4ccb9fda012c2124cc9a81e332c3468cc8a883133c2668d14a87f05ac1ce52d58b764b52a1ec0e50355507e07481aea14b034485240eb9e163eaca0f8f2481cf03ac07380309c4750f4711809d1c6d50f604a80a31c9150ee0b2850f0092036aa1cc16b286f203c2d7543591b650ce4518072a86318cc57d542f81e200c29dfd3bf24f74a0493d542d8ce6110aa15c7af0f5a1c82852c7a10631424684890391fb2027482b5091a14a46c404b9090a14b028c04a90a4a8532bec40385030b5d509e775809d1ee95096a129055090a4112a12c4910916471aa11c7d127561fc44b689cca843140c57d541f892e224aa0ec05109620212a0dc44d08963e1a940c09d250150068e2817f2129331ea008cc6a83330243738c0ea6431e0499054178f0e0c8c3fb941590aa271aa09c9ad1331504618489baa81f1a9c3488daea81b1a3c35286a919d5502e23d847128131ebc3d68716a80f016c21f5405808e034aa01c0ab01a5500635286a90d3633a2663ccc70d3a1a9c6d54cc799961a6466353ff802e004c07c53fd8a6210d42b253fb8d9e12a448753f98dc6243a9fbc05913494fd60b183f503e14fce0a1856d02454fc691f8598a7df15a42538940a663019c99845b580a210c22d7c5af08d216d29f6d23d0b3d4fae40e85c4a7d305cc03d53e7802e01da9f2c36904d54f8e1f882ec96bb054c5ae53e18afe062c2ea53df85162e7a87ac56d21e94f764b3859ca7b718241fa81f692d723344b553d9913a01ca9ebc41112ce166292dc4a324b54f5618780d2a7a71b4413e53d1894601e237fc77d0f691bde37b846b0dfd4f3e121867aa79b1aac53153cb8fb217245b148b7846e1aec133410381c60d2c08188b7117249e496b851b0ea60c8a9e4c57f02614f1e01889e3047a0d0a9e2c0e1037e041a3edc7db0fba1202966c049089e4b329e1c3b5103d4f0634389a2a77f3afc77480a31ddd4ef6009802104514eee15b8191011d4ee614e827aa76f15a42438910a76b101424c8480a7671e043dd53b18fae24529d7c7850b2a1fc2908c05924214eb607285bb0a3d4eae3e8881ea7531e141a884c8a74f210c1d583d6a74b02fc08153a3a746332c6648687198d4e8e9d186a10d2a36a29d1cdaf0d1636aa9d0c7c50c12157a9cfc6d50df54e763ec883494ff15a453f539b8ae64e6625f8480a72f2bec3ff85aa961b012c5865219904e48629cac3cb10714d76301935ca7271b343f486faa7231384943538f808601e29c6c8e312090f0e1e18baea717064c0fa408d82ca023258fc153163d4e2623d86f8a70f15e42d6538588f616b29c1c05524b14e0627a8503250d403e289900ea6ff05545d7537d8af204ca9bdc117021e0d0a87cc4bf21f14de6231923d0b2d4dde0a6818b175d4dd60c381eea6e71eac36152858dfe1be43ed9284a4ef15fc93b537180c20a1c0fd80731112227a9b7c641245d4db6260819301154dae23d86f4a6d3062c0f9536787fa07da9b2c6d90dae143427d8776a6c70ff41785361815215b485548dd91ba26529afc8270bad4d7640585aa961b193c586535b8c9e) (q (ReplayFast.packedGroup 6 0x19cae5cfa71e7a010c247909d26523e92ae4c0ad008601ac233846900624dfc0fe819aab8f01942b79146ab8b209c2fe85d8ab870a3c2b780650da207ecaab88d721320b3410755c182be180ca1b509da9da15a42f2814709d64272adfd5a9088e56eaadec5f9094215cc0b985ac95bf209c56f422b84b208aaaddd5672b7302947bb55b78d9e56d2933c66f24cd170e0bd856f0b8556d6032856f228e4c52ad7c1472b5d56ce0568157280956c62b4814708c648f4ad7c4eb222156b62bc8130a68b15a42f29344ab57180ca10555780ca555aad4d5a52b3d569e0528f44ab4b12f42228059087e19c4a4394ff953253fc90855a382be04c2ad0ca83089a111c7ce559fa5da3ea4880873b1ef15676021848f29563e942b485e51f9e3c2c189816d2b3a138caaa80db02f6029ca3b559d891e10542cb80030fd24f4c1b8839ea5db1134976959b814a3dfaaccd4210b5a205457d54218b6250842d752ed9e7a11347a151019f5611347e150af8af24bb24d3c2af011e0ef4176498d934e26340a2814b220126364d3898d215d4b9e10f92e69493005c524559785f20bf4114559584ba0c441115593aa9604cc05a9286a47f124401c81432b2248fc039533f80aa4cfaac8c56d0286166a8c7d17123ce4b7c8c7558faaa23e92ac6c01f0269562e18981632b130fc41d0558788d211ec37d517da2fa0cf4ac2c0571635560e02c8a99031a2c6aac0c7af0f620164221557f8c86097c9b9822305f255caabec0730eae1042abdc2af03220222abcc56d0ad23ca2562d1ff158a43d2abbc4a9094a3e827e0c5e10bda3f02ab9d1812ae60aac157916f2aeb0fdc13182f0aae7491c04782eb00aa06449005571894a129c7cd40f38566550c9dd86d509861c7407982ed0ede0ff441a556f902e1bdaab6ceff1e7e55ae8ff87571ff155a67a485ed1e7d559e2238f3a8ba3172c2e8855e821b01540d085290156043407c515b8bc217b48ad5565902e16baab1c62922ab07ec42150c1a2aa052c86055618f5e110a96fc1fb25bd498e24f9262aabf0524888555d893e1bd423d85aaaa431194a90555b9e163c9498a8fa6aab3129caabc56f121d555678595471e49554e2228fa908924fdc7cb55519ece3e9c7d692ff8ad21b4c97f554f84ba54f288dc56d0ad2446aaa6c2f905f60e7aaa5c2ff05f604ca8fcc0ef01d250122f4c5e90be647e2aa4c4c1033a022aa1ac01f011548a62488039051a50d49145547815a055c023831301b548ae2c1922aaa8b138c06b536b88d24daaaa1c4c10326023aaa0c01b005e0882a9fd37b03d954f61868222aa77119423986fcaa730e64a9bc151070554d63ae876b0cb154ce1c18396a2df276c8b752ef809e4bba079c2b309861b545848ba705d60bb404780f306c60f7c90b553189ea16caa97c7b101ea0d0aa96c39902560e82a95c80d27394dce3d79372aa53058c5c881ecaa4f190c549825f0dee0e44111492f893e205c0b5892ea867223ca1955258f2e1962a6bc3eb05e153169128276a4670c4c1114843807e48ca2d1c8430b454dc601b9370a5d7115497550c3807a430a83cc28920f12efe0328bbe8e2b0b7438a54c18f1a535a94ac56f25294fee24493faa76f129c9db525f80ce497a980c13d26014c7625c931c937312fc4dc46e588c21b9217bc03d05ed071e1a681c6a4071e0c9014b5f826e2d7aa28c851298950363be94509993503466448b786d622da574c28515d13f3e01e8fce83930bcc0e449cb8466272a4d1c68513451e961a694c08b6b12c42da468b87621e92332c68b0cc950b625d942ca873181ca1c53e989424fa29a1c04926854cd62479334a7670d349d953b187624ec29ddc4c327754ade2bd92b682df12840b7530980924c227fcc4951ff13f4e0c58fd2976f05045db49938d16264aa91c4c103460f2404854ab894252aaa2cc04528b142961af90a497031b6c5c04a098f222822a90c4730df5547e369827ca95f127ca57551d88922bfaa8dc57902a616c2a8cc8172a0d545e0c281ecaa2b15a42e15513913a251c2e25511850e4262a87c3f103ed4f5608a93d4934b101c4d24985930a1c5a599c6130d622ccaa86cb9127a952262b985fb0b59293e023948885ef0bdc17984eb018d05660ac8a4eaa1715dc9865509893e205ca8381a9260b15cc98255078af2057c2d95327828e4c9aa82c15106fa06240965503831615fca80c151025d53fe1e382baa9fb26b448c54fb825e11c404548ed91b223b2a7cc0cb006153de2938453217953d602c9318a9e715a42cd54f180b24c5a545c40915154bc602792f0a62b04e498a445d82aa117295ec139257953be02c945ea9db100c2b484ad121d53ae38d871907961b742e58834a2db01248b653778afe4ddaa74c57902a62cbaa73c5690b39477e24d91dea6171264985538789424e1a919d23308255396293855ca9c715a497f4fff897212fc33c471f87621f5c1bc8fff103d1c6638f84730e31071ea6081c7264153862518076a9bf02b40965021880e017481054dd8cb2126c32a53a78a52175220dc41b0ca6127c28a4715906e26cc1df839c8e231c4438a84808b471f442d193a6a9b71f543f8478b8f16480aa6cc13f02824182a68c78329a104262dd8108a9af03042c7944e934708cc38489a2a9ab1df435094d386ae1edaa68c6ed0faa) (ReplayFast.packedGroup 6 0x7baafeca132776130c17c835b22dd297e3a08a5e9a1f45bc9bd95f694bf297c68795fb8e6a3f2214ec29d0da607ec84c4d0f9c32385c26193bb14264dec8b7832d2bee3ed42f082db05c61d247e5860913ca343aafcc7471f8557de30281692bdf0fb40fb4a5f894a12142008fbd0326297c2ff936d1f6a004caf78fc909824cfc02b8b6f1e5a01942b695f702263c4c8ff8f6f24c3498449655f79c32385c0fa89e52be71cc47e555ef8bfe064c70c8e1709864eec509916f26f64ee61f681f4a2ab18a4140915493731f143048193104e26e42eb88810cde4ee2999c06726654dfe9bf8ecaabd3059406a55db822657660b1831301ad4ee629489e4a0f712f483d537f8e823b62976c86b16cd2d760c38b5ca5d3203c441525382c60fb418781f70a8e035a913c7ab0ac505561dd82ba80230044aec81552bd12b6e247841324a61bba274c6cf095e243a272c4e909ca489a22cc281232905be0bb8a991f2d05567bc8f3d1f5605bc01f815482df576c49a8f791f564ba4af98fab2bde3cf47d594351f56080c0b78f0b0e763ea49bf8f25295604e47d28adb08b14ba67d58f7917f6576c49689351f563de497493b9091e1cec7d494f525d94ba6aed8935125a3eac7bc92e927734ee47a952e9891e10047b380670da2243c9bf92e8abb7576c7bc55f39f5a12cc2578fa71f2e53c455d55ef9f4e12b47cb88afa9ea2aea0b7cf531ece3eac0b7845d1f4a3c9409e88aeabb73eac2478f3d2bde104c98d861f2bb557be91c81559ece00f47858f5329563e94af781551e4957be09e803d1e163d4c457c16d06261cec4578fa8ab8f3e9c79295c72ab5576e2718fab24723d4ca558fa523fe576c78555e9abb23b42af1c4f92bd1576600895d92bc657bcaf995f58e4e3e0aaf9d5ef2bc657cc02c93190e723dfaaf9d5e31e6e57bc2428f772be63d3491c892d244657d47be873d1f0a57e4afb8f7aabf33d8403386d129d957de2508acb0c063c1498a8f1f02ba15e4a5955f5a47224d44b9862d090a1ce439e8f7f1f0a2b7c3f48f610da20a2437755f39e6e57d47be94ab1ef64c9caf955f5890a52ac7bd85ef0e721cf47bf8f8515be1fa4af895f3abc23c12af8d1ff09d6051c9f6d3ed126557beaf18f80abdb19dc22155eb815a06a2af4c0af256d579e229843ca5ff019c97f55e58a4243e2af1c0a52bc5574603295d0abc71d047a255e18086570aaefc5e11e8157762938442abb7010c0b6831301b6198e01582288c63183c3188662abb33b2c0528ec4932726044c38992abaf237449a534fa69e56a2aeac19d1531574e032856f24a2170aae8c56d27f5573e0bb8ac4a24f019489355cd8c5a210a44ac8950f6d572e17c82fd044d46a625284a7235156fe41395bea40b00fc90255c382da01d2a3bc8c528ed56fe2fe8880ab7b055c09955bb81d20d0aad4c6d1051242fa0acc19b02b1569639c87272375567e39a874723f5566e1e082baab0300ac11052fb856e2dda43ec3c9077621f2008c01111b238244c7c4471c01236625e95808023263c46c8011126648f449689352b523de47d592fb2869563e0ce808ea86b3d4c01f93b98c5a4ca67b388dd851e1b4446e52fb9f5625cc97d93291ece123c20082850da2019c4478f971f5a12bc9dc890f06e2159c9c392e99e4a15b4974538789820674a1a8134a6533eac4a88f670da2019c24784011f4e563caab93291e494bee97d8f6715063eac14286d11e7a4dfc79292e9091e15b456d813d0dde103c2ce537f898606742bf95c2a5f73eac24792ed9f2e3e9c7b380670da253b4974d4ab1f492fee3948fac95771cec7d4498f91b23b4246ec88f11b6083c16690be91b3111cadd95a525d92236acd8f42802300447028df7085302946f54011ab3e56a4adf80111da10456368820f11ba1bba008cfab022a3de42068f971e7a0044947933509c656f47d284eb1e16010455d8f250ada0194271840d251e05b47b3828f0c5a00fc24784010da21ca40fd8fad15b61bbc4c7899112e6243c46c842925d2223256dc7e90fda2b7c7d74abb89c606742bf937f1e1613ac7d285f9270d00467cb8fab29563e9456d8f25027a080c0088f0b062605b47b388af8d060a145fd81c9181a1f14ae440118086123c200803d09d63f3c30f8f67015204f42b68065050a1b44008859d0b321fa43f685df1f5e2aec7d684af053a243c99588af25f500464b08965247a243c4588429018e004418081f904512b6e247819d0afe4dfc78594ab1f4a3f3c30f8adaab871cfcae28fae95b715fc0ad93c9025e0df4058822b149104567bc840d0802123c08a8adb1f2e4a3c7d38f25007e18b425695c31ecd2b6e2478f79081a10047cb928f1f4e00fc99a862d051e12b427195cb1e162b6c1808acb1f4a15a47b380670da207ec48788d70421572e27184eb1f4a4e1c30195c98e7e3ebaacec31307314ca6021932882ab055487d4115891e3de420081151f2e3cf47d38f671e4a12b403382850da215bcaab89111252258444788cd295656747d2840f0bca04f42cc41158086123c7bc8401022a3e5c79e8fa71ece12b403382850da24ca47d2856929da4274488892912c23c2c44788cd0626567430f93bc822b3e5c7b380670da25734ae58f0b02aa0454ae4929cab9b010cae68f0b015a0554a0283112b9201daae6cf670da2))))) (q (q (q (ReplayFast.packedGroup 6 0x381431286ef0e461fa4a528fac92af00e42488991132a24c44528fcf00e6255c785565988923e5cb2a87231f59595630484451c1238141fe880f294b12ec441887f0f9220a4960843d294a10fab27d64f03ed042eb1796411f520ff4b2a96570c4a00e42488413126e22940398ff91c0a382409b81431e163c94ad980ad2a0a042c59b825705e15956b2a965785163d9ab2acfa90c4a00e42488413126e22941fe80731f4a04dc30381f72c9a1fa4b148adaac9b59342d75653a5822692b28c28b1ed9593e07481f2ac9b1544441564b8226058c0fb4957826e255ab20c0972c8159163398776a10b0a4c8425641ac5e58cab1cc28b1dcd58ce39c8ef4ac5f58e4b2096452c8e1824b17964d088a3eb425b86cf1ea658cc7d2964b266a138ca1c56338c5a00e424884010b163f3c99a8f0b09c61f14b19458b80c224d4496893712e6243c45286ef0b1601cab25c935111e592ab26d62f1ea648e449a888f1f5a592e9358f66ac5f58bcb23c29305163d2ab17c3fd0dc21034b2384451c12381430487c52c6a220412d882924024dec2b180f503e958b625d866d2c5e501cb169200ac935234900564780723d4c3169239126a236c4478f670da242fc10782990492401ab22ceef2c83025cb2056358c121f14b1a8882ac871dcc32d5641ac821114b1c83fd0dc200e4248840d1dca18b414986090f8a220c3f49635049204547735641812e5904124963909223b9414995cd03f63b9ab20d63907fa025c7729239126a0bbc44782992b523b9ab1fd22b026958f60bb941cac77181c1fe87c525d158e612f9362ac6f149c25c85d4ac6b58ac3cb86caac67044c2b256318492083c845562f897619b455386c9280e01743e383432c5b0ac44148718ac571b2c36486130cb5589e14c95a921154b1612492c4ac4b00e42488937114a01cc496806108021b3c274858b15b5285e2818a16ac47016421e4ae58fda2b92abec0390b5616c427181372af958762bc815f0b6157ae3e286caab670c4cad9528980e6187c94455e9827e582c9ec54f38bca53caa1bc371215d26e63368718915f05c4a1b401193723de44dc80111f561ca445755c98c1221faad6d1912c164422a1ac7c50c1222020a9c1532b592fee05595ea915f22bc7d64011937258740088bfa810f181428285ae80230044b0e89b9092201842619623010e4eec5098e091c0a4dec8b78f531f2e1004a1a8f67126a1b4491c9335088a2a0c27187cb0aca18142ff8fa51f4e15a42568910a657044c30281650b5e07c41c880d6810f588c261961d137200442488401010e4eec5098f671c0a38248b78311065a3e5c148932b003e058c59b532b82264db404592471f4e05dc0c38299095a3c942b7932b026e050c06b85051f49297e08985052bd1021eb1184c30022587414889b92776284c7048e0522de4dec19696272c4a021c52f95c8ac531b447b35625aa8658940475627a6da022cb12cfa702ee061c075856f1e49588e00889b92c3d58862569556ac3f027c79e561d93723eaab06d1792c1a4412b0dc7290e7647cab0cc40b03fe00c28bac62d0c4a45d29afc5fd26bd584e09d92e2a7ff14a49ff55138f2e196a8d4c30d06dd458e3e295be937300448b196131f0258546fb87391efe37e43938f830e7a3e144dc8f7d29ea46a43e286090986124401c84cf2776284c9bd916f065a0fec52f81f7110205dc0c3813710363c7c039856f2a2558561458f60ac27458c008960f81423cdab04c16b0b5d581e1ad8342ac0314542b054ff8c52210a8b1c0a30021430e3e5856283df0a341419162802307bc0088f78a0f315b48614011ac0e00440f78bfa9a1f016425e843f2422090ca7f4011802258045b781ef1e4a3de40f780112c023eac50993bb0986583cb0a801326da022c0bb961309860044b0096150026491c14c80332c1e07bc7d5848f0c0a05a4b048d0f0c5a1b4483c88dd0fd224d42d7961789c64cd2b0ac0112c02291cb0781ef1f56284c9dd84c32c2a022c04780550532123c7a98f671c1238147d286d120f24dec52f87ed1f5d58560089601148e583c0f78fab14264eec26181770326584e0b3848f1ea63e9c7048e05286a3e9401f862d0ade45bc9bd8935082a430c2718f0b2c230c3c06b560f80225804a7dc04329152dbea7d8b6eac1b1b3cb05c4b32aad343e73f8e7d1a1d58267388e6f1a1d581e0f78faaac0b13040c98090ac0307bc76852a98f961b2283dc7130d8507be00881ef089a111c83d8f7f1eee3e04a7a95f4a20329d44b590f4a0f75804223844520f6440402c84bd1532484421f819104860aea880c7291f4141eeb00844722023e7c02c8a99242241ec0c892a8ac03111c3a09600ac073e6ca7a8fbaac034404a7a8f9eabf747fc4b38a74abf305dc54c55f78a9e07daa7dc013002e061c0a794fa9a1f284c9dd84c31a1d4dfe8bf8281233529d62b684eb0282166252fc60914e907be008937f14be07bcafa8f8083df130c9dd8a131f0237e46fb937b22de57dc7bd81ef002601040458f0502ee061c5628f1e83df4eec50984c31bf237dc8b78f6116de3c7c032832d1bee37e49bd848508021b440f78f7d2ab224b439c873d247247fc7bf8f851e9a3c1411587cb13ca0c441b74a5f94be1d04afd4a5f94be1d047cf94f52bf157fe3d887ad0bad07be2ff819302ce) (q (ReplayFast.packedGroup 6 0xd0c3e491d6931f11343938fc48f8f59040858299068200e48cc824904c60b948c796470f8e263c7598e711cde39f2759c62d2b5223b4107498f84c60acc15584450dc210348ed8eb31cfa2a644c751db8e4e386a73ec2632a891f1e15782ab0f8e39f43048e7f28e11f1e22387c7097a3d928ccc341088a1b84206918f07fa58d28c7c341011a46362668faea20b061c09a4f4b82a207b23e3cdf31bea45ba1a0c10b2aae0d047d683410f8e1ce47e247c7868202343e3910504be401c7e647c78682514c046810b055e44147e683fd1e961f1c70e8e1b02160d0404695451f9944161a09453011a00e47b88fcd07fa589c7ae434186822c7e39187271f510d061a08b1f04be45d258fc10b06824844aa1895128a6580c58f4eb3832206344ed92170eb61d9c3d5865b0d812c7e367808d021600e424884011ebe387c31692390e4e24b42c58eb323de582c8f48b1f22450d061a0810b28a64634882945b0e4e1c8c7558ea92a89463601c8491220a0ff4b2e84130e4e24d439188db111e464c9628f58a20b1c9c8fa4341ac820d027a5c3fd04be00e4248936d0326180400981f31b1204dc94495ca8f8f1f1c8ed43419e96042c157829928a6023401c8491068218b491c95ad0e4e24d449b8e7d231a466473f888f114a58941fe82f1231e01cc9008607026e593a1a0c10b011a4414196833506823d7caa2c3fd0c1251c2882c10b055e0aac6f88def2aea0d0a7a5c10b055e0aac14c945328c2236454c8187031a3d2cad687270d9e00e424884011cde45cc88283432c1a57a449690c926362e440b1830f2a8956b691c88e925bd3d2e367849108023d2c91c87272b5a24b2a29c28b28a63dc2b01c3fd05d9514ea2987232ca1514e1f88a932c8d4e2e0a69658a10b20747d6408d8e7a02348424adb8e7a1c947d6408d82161c940468fad1c0a38244a4408d8e4a023422286830216111c56d938b094e580c25e94f511b22a64908962328a6386c0c882ab2a5e097c9bd83f70f9646a2b01c4471f42263c6ff8948a8a7042cb38849100c21004a7a8a9924223dc47ae818705321b440fd8f2f0ade426256dc5ff15b54e2eb018fbe9b13550c15785ff032657fc9b680570982362256dc44726da53c42609543267e015c4c78dff055e0d0c9bd8ada811b5904046519784623abe1ab9452963f181458f4d89a6f645bc56dc3f7271502360858039011a1fb46c487251d5e18b456d873d0da2590c8cb4eaf82161c94b0b8f5c9b130a4c14596730e62457a046c83b02161b8401c840d0e4a5934b39808d0566130c9dd96390d9a1b6c36e88350e321ebc4a487630cb63abc3168adb10b220fc1f88d889d5f0234b0b810a811b1c94b39810b007212447ae9239126e2294039873d23ce3abc7588605011a2c7c874813f224159ce08596718526555c7ae564d8216064caa18b7d05323dc49a78f5cac730accaa193bb281258e438e56439cfe39f44a4563992921dbc41a56179be237bc4a4555785664f8a3abc4911ff21d5c7e74e5b831658da72cce591cb60d0a4a6c39d129a0e5a951c4b5121d235e44788db0c5a4b12085d64d0216235c8538fa891af590446b4b078cda4c6425d90bd25461b2429186470f962abc58348d7ac9a042c7d788d72c9a421639b8fa891af59340858faf2c725934b39967711ae228c44f8931266a138c4b984911ece1b4437787e90fda58247d24b07930a4b0246bd6772ce25934b3996390072124403988d71dde3e5c2588051160e092401c84911ece045410787e90fda236c7d289352c2e5822583c137160e381470483f1210a0bbc156937aa10b0fc417781ed1ece0a640bb86d103f6432a46bc039092258e403981372cee4214b38964d2ce6111408586e1081a100433694f7263212ec85e9407003e01743d896430492098c7778e051ece3e9c1a186d1041e12d4158898511ae555c38c847b1e4a26cc0995643a17a1ec498c805d097619b4a0392a3160e1b243e587c12c860d0ab3bcf532c9b025cb265671ace23eb4b38810b2ceb1c947d756738c5a3d4ab38c7272cdd032649988b3019159be04b8ef8acdb025c77251f58e461c948fa566b88c648f42ce48bf80c215bc8a388be879b06241e65669832a1752b32c76d10314216b32810b210a025c853c7371f5d4216b329085021658cc39b90a6accb59948429667812e3ea2b1cd65b2c7142e685c91fe921338544845665a10a3bd2b31c165010d59863d68718acbf15a42cb565d8c5a18947ac562f8bda5642b04c6052c114216842962f2cb70a2ca5d562fa10a590424880971ea63d9c0fd962f04925732b2cc0ad166d5956785956b1f49589e3169239126a236c44792c5ab524b141075085ac824214b2080392c9a42243169239126a236c4479626ac9b042c39e8efaac83097c4ca52a388a64a8a475c8eb04f158c604b8f52ac5f48e449a888f2b520a648ba5627a11258c4844962722eb0fc4177499587e20bc24abc7ab0f5a2202085d62f2c82042c4ca844515060ff47d48f5305261c8c7d696551f4a58a44ab49958c1200e42489175082624dc4528f53052601cc09b83fd03ee26547d2814b02263c2a4cac039092245d42098937114a3d4c1498073026e0ff44c8c1f7101e5932085d6412c5e0ff47d4810b088a11247cb96591f4a58a4b2b89578c12189424889571c12) (ReplayFast.packedGroup 6 0x119423881710b66203cae1c7250f8d4cfe02095c2823f547c08f937091af3e2446b8f3ca04f0a2481348d79ea659cc785862d007e123c3678e051ece019c14493e91f4a42747e78fa7126a1c94260933f11ae3ebc1fc958524b159ce78596732cef18b47688fa505261d5ab39c4270c5a123c3678ed10526030c85384451506228c44f872512e624c47d786ef266a1f1430187e909c6220c2ad856507f203b408c56718ada451e8a390f4a6c3124c0339360accf0d5c1265659a5fe2584a7950a7806a429a961c47102690c0e18192c2acaf125c244903eaa23019c36981fb2a2125d6466897484f31b4c451889d111e24e413c56558d361aa4107427984f2001c57f551f83f6547ab28c465248d5936144820eac87130499f5639918a25bc2e2531f807e4c7c96f563592621052b18c485091a41429a3c03f295e55bc366861f268d419e25484a720cd589e37d86f70dae19627a5c1871e95587640b849f2a0e151cb05557d8922127c2b988170bf255f2731ce6301423aaab05c8172c3952a640194a88bd317bc2f455658be2478a967c14921c11d963b292ceaabb301c5e885bb180955560b18313072d523e61d868d18794d360a2814902763c2c7d285052aa94b169a68132a513097412b8342a33706241be8152915f14144574981a3fe24cc91e88b309d62b140548a7502ee523c06241f1930207c4b33507589c62c9a4c0c1f11de915c6406898083e347d40f8919b0ae24a24049965520ea3cf2944ceef0ae3025c0e790750ae1495e40586072ab9466e8fa919b2a4e4a228cdd52724ad41d61f8849f102e55bc0b59469273e18fcac494b106320ba449bc32b126d07c60f896672c1524de19482c083e3582c085956523ea4b1424880392c4e38147048fa503e2187c49b841283e31bdc7d281130fd23824702816307e207c4a8782ed05e2177c1e3923f23363c920f8c16307e24e240f890750bbe48fc792562988a653927e0cfc11f62179c7dc5565ac165594085c09702155596ab291f4ac4f025cb055625812e3822b0bc61f1085002e093800b04f9582eb058ef4ac1b1bdc4099284ac17582c7778113258a47d4b0b849100723bc4b068073113e24c4209841109c6589477985ff2a1f058ca87560d9bba377cb0656258ad217848fa92c5092200e430f962500e6228491e859b0fd21bdab12c1370286035c77080ad27121bdc1c595bca9cb17fca725617aaca582e0e78eeeaacb14140b286052ac941f60bd907c926f24dc4528073026e050cb058f24ac1b04dc0a18ee12c170fc405682f12a0a466ab03c62b0e35573623d85b2ab9721646bf55ad89f213828fac0c324ce47d28cec2872339568e6fa82871be15516056814d01a554b679982871e69466e12d92011722545a8bfd19b050e45faa38c64324654b16962809301423bbaa29d3890b0213b2962d2c528a60c4c061825f0446190cb208f44a8a7599c77a5437902e127c37e53eb850e3d9a962d257251358c414394baa4cf025c7d552579dca0a1c77351f581863bda660c4b70ade05fc9f549b799ca2134660419f833e26da4f6c9ed021146661df871c8c570ab431550a7828a01ca5d7c157175d27a63d787ab0d9126061f989e891170fcc178476985f20bf4110463787e62a4a315c2b10685048602a83bd0241188e0a481451e1915c6778956b1dbd144690082ea89cf024c77343739e66024c7724121a6e604820d0c3eb05dd048611380eb85f2581a061c08d0072124406181211e7a3ea43128413126e22940498eef2cae03ac39180731ea63eb409d8149028a429c15984c31e4a3e94785880f07e6023c189952c8243030c046873901423d0a07fc05904ae19dc59140fd8bfa43e2061c0c32332023479e91f501d63d4c12f82ea818746640468f3d23ea03ac7a9962901863e9c3b480390922100414c82ab05663d9c7d684b301fa595478595c70af2051403988a3113e223c498827b08260dc430f95a31c0a3824aa7819a81fb097c7028e0900c202e407e8073027605247928fa52aaa48cc85784fd0a2218dc1c0877681fb3eb47b38fa71146227444795512c1609ec7d294371e4903ae01c8491247224d449b888f114a01cc09d8149028a3c947d28f0b215e0dc47b381fb27a5030e3b484c124ae023c8cc8769011a3cf48fa92671ea6097c7018e071c0a38243708039092205dc0d081a3033a3c9409d8073113a227c91188b11262104c98d861f0c56188c7b3954f2466088c1a18f0b01d60c0411680a909ce15c409080c313020dcc07e80ff1115495e8cc8769011a3cf48fa92671ea6097c2608e051c120aac1579257267e022c1a1830d0042004c1105257855638147048039092206749798f25027601cc44f954f1262495a933c039092248e449b88a500e604dc09d897d1e4947d6b2b919981421da48cc808d092247d4933824904be3cccae681fb1e69499e26182b3011a37ac6f68ba71426023c1778055077a0fac1a151f5811a476e3938f46a3330284145808d1e69463e02b9266a31b0fcc1744eb38a5243e24c7c3f305d91da64c787689cfb02847a44e6f812e3bea4c7c08d039d1da604683419dde042e0498f3c811b042c3b4921106820234b0187c79f5e111c7d147698f8e042c15782b305560d04222808d231a0ff44c795531506182425e88d91532016421f818d0ed2))) (q (ReplayFast.packedGroup 6 0x5a140a385ef2be21cc427593272bf61fa49eb829f1ede3dac78e84a32a92004c03c429f828e47fc49988b305ee15ac2b38461125a24e449a888f264e13ac0fd829f04fe0dc41508f2d1bce3cc4abc8de92a42222cb2195b68543056c9c392991f790a7e01e84af053e1c241508431085a001402987a9018e0c0c28d5685a6b6535cb408fb50e6204d4251807b1f72222ca2e815b101a263c1f994b10df60abc1cc86d907055a0e2428f5b1eaa128c2f7932700f257ec7ab80132a923c6aadbc9a72401120e9ad813524aa542409a925526b6120c3938f12890704d492a935b090655f2549c44708963e3a241c135271e128424190fb026e493492a935b08062a4c2238f8b1f22056c79095b70c6e15b44b08ae51f292a4e09a935b24aa4e3c250804304be1da492696811f223ed470c8731264e3f2c5498fbcad031c9c9ad55b79f1657447904a93ac862a4aa6bd3e902694d6e9ad81352b6e4934a6b560b8a021154a2c54d7a9ae45aaadbd35b081a047e08f8f52a6b704d492a90fb271e493424184a126b62a1cadb8f0a950f109c54355b79f123eac2018f671f4a019c8ff892d09d2056c2b68f24a6b73c2c79e81350086097c3b4938f0906493487d92552b6e472474b935b2c862a4c39291ccab6f010c12f8769271e128424192551c123d9c7d58fa500ce1b4c84e8fa72c861c947d78a9384be2a4a9adc15b095e100c8e491c52b6e443209ad35b026a3b42ae3c39105d104d69ad8135095e100c21387012c1638247028f3d1e163ea40a280350cc25a047c4845709222a0c0618fab1ece1b4cb41956f0c3e52442098c3b125a24e4a8e815f009e571ca2d9340ad0712447858061095e100c7d2909d23fe3e9c4968939121e54742b6804f2a923c92b40cfa925d21c8c7d5567fa95a3d9ab1ac4c11f4d4ba60258e051c124ba2b05d35b2c1604d244fd635113d59f6321956eac17549c7d587250c6e3eba9add35b288e4d6c09a952715fd2a4e54982eb055649629a0c4c126814d5e2bf819d26ad4d6e9ad80a125bd4d6e9ad8447026a028406195271e894d6e9ad944726b604d4766864904be1154af5956ca6b702849ad557d8e4e1cb47e1535b826a3ce49ad95098e4e3d129adc04b1bd637b4974c49b26b5065e32484550d9504d6b3e8135081a065c08fce09023d065e0cb94472a12065c09a844725d255b63988edca5d31f14ab6860325d155b676084851da617bc99395f11daa1fa42fe83f3110554260cb8ec490875174445861f0492210a0cbc0a1032d4ba61f992e8832f04d40cb92dea68f127cb054197aa5a111c77f8485080655b40618f451e6a1b4c6f58ded007e55f440b956f295e4d1c7a095210c7e4a1c14c95e9011e269c27a8f19032e542209ac1352cfb3d4c79980a11d8d58e622a86c4a6bb561c9ae550b8aea542a921c80b0ded445e0bd93150ade58e21b2cafb0c061f142d585650ab61fec076877702324adc194836523ad04d692181352cfa37b46f59117118e4b7ab3ed117014259ee6ed8dd92cf3231ca235673802e4adaa23c72d1dad4b7e3968f42a22f162c57fc7271db1232e40e8c108b171c9c13cc0a11e8904d69218ed1288e162c9f58e091c0a511c7d588c71f523b447d284951e7a3c2c0a28061095e100c3808ff9113a228449c923d119604d42228aff009e3d9caa886d304f213044878299012215b40ce8f249197125424d8e051c12101403584e3222e557c7d384c1250504d67688f0b1f4a3fe4451888f113a3ea43308495288e3eac24d8f3d028a018420184270e02107420f9491002e302c0ba8f672aa215fc0ce951f06e204d2463c49b0c824d64444c49b08aa190420e458b9f56126c7858f3d0806140440b95071e4a4c149f58fa71ece07ec054803700c24c5446588c7111e222496f804f0b1559c6320956ea88f3cf47688f0b00c2100c24b8293214e22742749671288e1c8c22a8fa8ace3159c7858ed11e7a125c14990a71146223c44e86cf00c23e94a71958d8ada3e9c79284c1033a3d9c0fd95a927a60a641b8958d0121511e030849708063c2c79e8293214e22742748567114625cc36784990a02511c30f86ef0e4a1fa49708faea9af3a5c08f52439f123ce449fc0a11d99235e49f89710b81047e08f8f892486235a991d20129ad490e25784031e7a3eac7b384a300ce1b4c03c801300823c2c9f48fa5091a42747d384c12a92022c79281772ce1235e7c488d724864c8aae1c17b0b894c8e01f8f3d1da23e94248814925df3d9c03084af08061b4c143807311462274447890f2a3e159c2b683710b123c92921c8d7023e3eac0b88817248513f640b8171093e55bca5795872a4218cc31f84790b6613f49315243893e1414ac385b291af3e2408f88d71e7a3eac7858ed10c463e9424884eb1ece0a1c7fc87571142187c91e945d0dee3ebc3f4932291af3e2408f803f095e100c79e8fab1e163b4424f80610922205c7b386d3050e429c44e889f121e24c42b3956f0c3e105427195070b5617e4ae3458b85325484923411f823e3d4a2c4c0ad2b79047e7c488d71e7a4cfc316803f091e1b3c25784031da20184149811f1f4a05242c58073266a228c44e89730b1213a208fc0c31ece1414b39829300c200fc2478403084e570c792813b00e6227492184e925be4bbc08f55c38a0a5704ae15673884e) (q (ReplayFast.packedGroup 6 0x101ca5352ef8daa127c9cd52e585f60be4972523385f60be491952e989364ba2529c45514a54ba6320845108414b961f88396a5bf0bec17f818702a204b28f4c2fb05f2205c0b5839ea3af0b0c199832705fa0be41478e2b009608a4110864904d937ae24d86410de9379624f8171102e15cc2d94bc9809647a2214c4291792377404d8dea979337dc8eb8bc90ee60ccc19883351bd6385c9e884a3002601ec5d38de51532056c98e81a8a3af37ac0508dd897931b846fb8bc91bde33f63b9876305fa0be4021924d23ae194c1144bc99be61b843b9876304060a249268dfb0cb618b49f4933f05f233f43b183270eea0cd408c8de10a2a2f2405f8d22a51b01a4202804513c5497e2849458a3af010c8eb484382e2210a919c80d073147a617e82f90c9e08a28ebc25f0ed1470e17e82f9260d381e27188889c07127c94d4de59c3600146ff4bfb8566130c36a871a952715fc9c34a878f0e536a461c1731087205caa64621892a12448e145c384be190ca34839504450dd631f926282b3047c27e41359f1a11347dd400d8e4e047c7cb813500b23b442e184970d9e1c047d384b302b200340248059097a101c0358509089e108c310843e801b012402c84bd080e01ac228856b2c4610fc7d285170cd619c40068f25015a230c01841599f4e125c25e86cf1f12030c22296230a2e210c7d2815906e9210e20084b300c257e49a2415980b212f47c480c3088a10fc338866b2c4610047d384b3092e1b3c0b885171f4e381446c85230a0a52a42d785df0a7e574c06b8f25061e05622e1c5c328be3e222e1c059262e210a006c5e502f6574c2e1800d28ee25ba541c0ad070256f2461d2330401210eaa980c28c43524c8de8b5700620cdc5fd8b76826b1c9c09a837489cb230c87a43658c3219ea09ac135023e3c2c7688f97092e051422884bd00b21394b11889d1142145c4a3923d06ca3e94310945f1f4d188625994f30bca15a439287e90b823ebc40d83f30f8a21ea1b2c11f1f2e016425e8451087e19ac7028e090e020d94b3a450fa3d217948f7436588a24c2c24c94730a02005c3228364826b1c9c09a44fd81423b3a09ac13506eb1c8c7d44135823e3e5c09a804d06ea1b3c035840711b212f402c89e31e163b447c48f5309ca030cb3b82930c5a228c222872512e6588c21f8faf0dde19c43f4852b25c904d61ba86cf023e3c2c7688f971f12018420084e5113a04d47d294e329e23e9a09ac11f1f2e04d47c444e5828a00d4b3f4135818611147028e090e0204d4b3a4419a71a0c1a09ac059097a10fc33586712c4653c4295852302690dd62479656826b097c92c95eb0f8a180c323888123ae20943bb4127a4b2475a08fc135267e001479e92df000a3b1479e8135084e047c79c8ded1bd6143ca84411faace030c7a2829f1e6654b479a80c31e8a122c0fd873110863d22029c49b2685001609a933f000a04d402996310142376c6ec87270a1e3b62029c005026a3b440298fa9023e3e940a487231f564ba47a98ed1006e3e9424a92ef0269047e7d48e051c1201ac39184191f55014e7688e051c12001409a80531f4a052408f8f53024e143c7d54127806e125403084030d9e0a4c03988a3113a223c27494ed0ace563208fc64926b5014e6f28005950600145498a86800b2a0cb1884271506115c27e8135095e100c3808ed11c0e380c7d2811f1f123ea403084950292011c01c86611ece09bc3698c3b02ae3c942b6925f121e24a449d892d119a547494694750826001402986212c26049c1ba84e49507109ca38926f0142109ca38926f09fa04d408f8f89007255447b3828b1505554609a8fa5029212540308073113a22947d284af08061c047b395510da624a42b694851e4951c6a38893f28e2028427e9471026a5a047638ed32ada3b2401f8dd91bb6121420182891db21cc476e945d131e222c30f82af08264804496964325fe3b52ab6d471026a5a0476387271db23b2424281fb108655b2b40c0a1053e2bfaa38c1351da2047c7c480c31507097ca388faa89fb13f454196318142511a27eca83014201ac09a8a832c62376c6ec84fca86318fca1856318e4e028476c534d888e030a541c135084e1c04768811f1f12011cb188a8308ae3ea4330826f02e24d3461d426f84de524432e8224ac6314140b88baaab6f12749a1535b8092142422a84229757011c12f831326b5143e24d80490c82109427f960c8833126c2028171102e27742878bab083256d623885b2a9af193c24d916ca6b7036c0158a4ea467097c32492329bcb04d42b5c45513b9120e12f86492bd50c0e2489630853f097ca384135895e100c09a935b053e5a0479a8f451dfe019c36984a300f6493479c8485088e4fa40ad8f3f21723c6214fd35b026a0a7cb408303249a11863968f8e86070c0c3968f108607111c39684851f86128c03c801327d23ecc2f793272bf63eecaa48f2a853f4d6c09a94d72d020a7c181924d1e0d0c0e1818487095e100c9268f911bfa3d8c6fd84a30da601ec03c801308c23e34ada815b1e41118626096432682269c9914303a49a3e2a150c15b25310a7eb40935b026a0a7c78984a300f2004c15082f78e623c5a150cde11bca1c04406888b07e6517437d952104c61aec36c808b26824e5443d429fa6b6111c242968129ae120c09a803d2d06) (ReplayFast.packedGroup 6 0x5b7e632885d18b530d661a8c3f0b1a30e2b6ec4712b095b6eb6d86a70d1a2fc2b6dcbf30d2231829c8c6fb2b0e4e426d5c3bd1b5530ee34a8bec8d2730ec34986ab17e130ee5f38695187530a6611869318510d6620f89dd08ca11a41ac56d9811e10ec02f53a389c21f9c3bb4dd18f5a0efc0754daf87761ebc12180ea9b574b140d24697987a2fcc34b8c6099d71a1434d86991b5d33a630f86992db1339e82b809b1fb11a8e42985911f711a269d18ce70d121a8c34f8cea99cf339c349869719d1339e67386ab1ba136a66d4868f0d4a37426d4cdab0d1a36a2962d2c502592f7611f8bdcadb32a3434e8ba4adaf16542c88b6098a73bd404b8ed697bb091411c4bd59c5238ec0068e3e8b7b2f542de8c4f0b7e31722dec5bd0b76314a5eacbd717aa16e45ee56d580ae0aac04451a5adaa4694393919eadab1d0439491caada7015c04456d181ca0d5c0d546318e1218c2b67c4eb18995b366038c0f0b1a300aa7cc35f023108e606794f8846b08e411a53118faa0ec49d5871f139a0a1498848f9875a0b1c13882a706f2245c47c56c78a2e25d2371c5690bc25b1a2cbc5690bc2123427591ff125a24cca76923d0dc6165a992c49326495b2e36e8480ad931fb453f45cd8b9a1c5ab63c14b091600d422384eb27ad5b164c2939cad87124420956c1891a59da861d37b218508d611a8030ad7f1df434c87b6ad7b1f84418568d8c5a5a32b5dc401091a4bfa47dc8fb054948de03584c3246d59de0a09676a70b11ac9c256b99f1e189c7a756b78c2e0802b5ac7710ed61612538c6d103f61bbc538827cad671d743b5865aad63320c3858c9aa03340643db56af8fae207ab56c6b5037527464e896ab8e022cfab54c70b13a3207c3a6899b13a159a611f861b0401496e0b6925aa5b3101499d92d8ac53149c25c81130bfe578c22993172c5242c42b1850b0cd61f2c3bb92c10afa59a2b53c6d5097e493a72dc5ff0afe396a4bad0f512ea5452b52c96122215476557951ca0e70a248395475815200f409f926528e95a36149889ea82718b483c533780a24d828e9c469080a4cdc975518788d65a325a2c2b7168945a626c84d7026526660b3907e931326244cc5019a8261d325cdc22f0596094a3f9c7f30ea21fda5c2c6ad23792dce17c835d0685299e1de81e3035929661e491d287bb0ebc8b443d987ba0c6c1ec4a5787aa441c9904a2b94562e6c5b985bf14b128ae52b8b850b76299a502ca2b140a16ec5174d33a30e406263ccc791a5a31ec2df8d3a98f334cc63c85b9190134ce2dd85bd1a655a8e202863924c544062469100a45b1824916489f8922227a002c1b100092c8e12b8b22a31f09648c756218806588253ac48d14e9586e3a0961aabf71234afd561f8146587ab07c0a32c1d4cae282932aab3f1d04acf55a58e8256928adc5ef22b5557e24a955ea8ef2364a3b5079891a41e24d0c28113415a4631d9690a5cb059c97243c3815a0f0a67ed25519f9264e3c68992a9e70ec4a7956a1894656f2310c48b0c4151461ab94509f9f12347e74e5f8852397a756ce171d59081601d820484eb019c13a50ab80ce42aa86fc03d21bd42660339098ad3f1f8424055cbab963692b4ec96f29415a6e22781130a1253922eec53f0bb906762bf819d23d12bb602481130a122bb2b4cc4c32d2f284c9dd916ea45b0fec9165695913a251ca5044e9880613a2ae4c3fd2b910dd63198374ad27104c4b3859aa5d30114974569183fe19ccaa8568f8f8a1154364568d8dba4baab45c4532c5914465d380550566269c288524b974e01649255383974e284c9c15689829e41fab43c92b00264ba28aac24b091a4552b42c4eb0b3d5a0e38b898515855a0631e8506acff14cc21d5677807a26020f7c29103dd59d63f6923eacaf0e843ef8382a483052c9208ff8ac63206c2e0562f878e507ab11c3bb078e07d2ad7c85f2b5d362e422884d107e362aad7c8591bad253619483e10782253244fc039113e01ca949c48d2b5d1c3e387824306c92a0e2c18a82810f49a40b292930722021a939c4e324e5401e1599006ac27184c21f55d3897e1c6aae2c15b12f9384e3008e12a67b15ec2be847b097e209c9cf86f90e2e201499e55bd901a4e7aac8c9c70fdd563624a9590ab07056c94e556d847e186c33e429d85020a72128c307271a09424c9c34b017e0c2a307c7a70c1e264a6e6d5210e393616ab695831b0a21346e655839096218c6c6556d90be21744228d86aacf011c1898228aaa7554c65282c7195d554e16582d519ed554636b861caa5b14dc2a6843caa3b101424c939aaa13491c1e3808aa18354248609010aa13542482f814521dd54260a381491fd153ce3eb8378a8ef12f4ac151e9897e57128e1c4dd01e202da005c8cd11e2002a70fc04b04be470a70dc0971bb9385ea3b80971bba51dc0518df728ee10a470b8df31c3637bc1438e1f23d1386e70b842906660cc4193833505f251c448480f30e5a386aa53c059097a10fa949c16502264a4a919c49d02c147a66f0816325c9387e21491e90852382c7fc88a1247a387c96f8de69c3f122c21482fb05f2046c1f8839924661fa470f54779c2e10a49838dd89c3f382c6f3962f1c3d16d649c85b4a8e3097c3218222a70f114c33686c8a68b092c8aa531d89460582983c16725310bf603582fd05fe)))) (q (q (ReplayFast.packedGroup 6 0xe4410c96cd236a354c1c286871a2e34fc6918d071a7a34d460488530f0a073426594db0bee25ec4e24687871e0e4410c96cd236a354c1c2835f05f21a6c68a8c0119fe344468e8d1b0faa1e2442987f1138226ec4d683090f6a51141bd8687193e31d468c83bd242d1a6e1c7839104325b348da8d530d120e141af82f90d36348420796df07e20f7ca6c91d11d325b9ab6fc06f0d125b3c7c54d21ad9a34846948d011a4e214c3c186ff2dbb26b44e094daad9f354c1af8423083a004c0678465023236d69df81df011508668da8d532e220e3c1c283911b6a311c0388c350432108ca68840f188e1ba47c854d1989a30946258c450d3e5344a5a86fe8433033c1c783911b6a354cb88835f1d2e01c403781ef188e176c10c8cd105aa3e047828f750dda5b3a74bc3f1023136d634497111b6a080c149917e9b6b1a24b888e971b6a0a447da54d9ae26108a9d1c7d506f65044a6d5129a1e25364894447388e211cc9d151b5a36a267c1fa83f32c1f583cb0f8f78a36b15142ab87ab00de1a24b88838f07221f14b6e831302265b7c1de83bf07be07bc2eb96cd18f235048da56df81960e3c1c2835f05f20ffc0758ea5039d5b766a987950aae1eac3449711071e0e441af82f902320c641f883e10456176c75a96cd188e334403882d5186a3e047ba86ed081e313275aceb51ef5354e2ac8d529ccb0ec438394229aa70e3c6a983f12e4601d4732958587e20d7c08c80cb07be0e3c1c282f92dd63a946ed80ea9ccb354c1f8835f02320c4c0658391071e1554ac28c472d9a5c8c03a83df07e65c441c282f900e2073c7528dd101d6399466882091be139963d782e50e325b7c75e8fcb001a3992752c33f2dba3a94b6a572184123d62ac2cd5307e25c8c1c7807507be0fc4344838506be0be408c80cb1c1a03acb6e8ea52daa3b4caa9cf3f01263bc275bd06105124092752cdab03521304ac24e9787e20d7c08c83130d123d526a9d7210aaa1a24b88838f07220d7c17c972903be0f841fa8d531d2e3a9470682411d6a3b4c03d846501165bea75ac0a31f493a96aa996fb2da6550c0758eb51d6e179c7524e979d2e08dcb6996fa9d2f09b413294fb1d2d354e2aa97269aa335446ab858f1aa535462ca85911aa13a5e22a822b277e004474b80a31c5d5ca6b9085550d120e3c1c8972300ea3504b93c2db2d99350679f809f1da533e667c8daf1a815c961af811906263d32b91c35f2e255c862aa86892e220e3c1c88f7b2d9a311c3748f809b6b46dc1459184988f36d462356cdad9a5c8cb908d38ae4716542c88d2099a35c8c66885910b1a2fa2b91ccd719c6163c5fa5017850a405a668ccd117d95c862c78d28ae3f027c0508e8cae3b0c5c06580cf070a0e4417c87af01d608fc731949d0fce2a2c93e8bdca93b11fca4e4e6388fa11dc0184db986262f7407583df1a6507be0f78d328d130e441c7971d03d6152c6dc838506be0be408c8555062642bc56585570c0617e4b7a971f0d120ffc1dd808f0d96398a344c2f906be5c740f58391071e152c6dc855502320c4c56585570c0617e41c290af2dea5c7c3658391071e5c740f5854b1b720d7c2aa8119070a42bc56585570bf25bd417c83130c065c7c1ef86892daa398e6638af68d1303ac3d786891cc55c7e3f583df05ca485c3608ceb011e2bdab8ec38f070a0e441af82f90b5e429406894ab023213d429c81df07c2054c05b971d0426086490b971f1ba203acb8bc5d72e2d5c7e19f93c329961874a10571d95a20fc4a55838f07225c742d8846522055c76a5584712207022c9df50118626080411c4b5196a24044800814922055c6e0bf9100917f12d445f509d891a4272808d01116a113668e180b709b2156ab8cce291c5a029471b57179c2216f4b8acc7900e2376a2eec5dd0c15398e7318e38ae27033c08c5585867e5612967d2cf2175404609e814320215c461c886f6ae1f015c892570d82860504760570b90a65c2616a8f84a1e743cc0a181411fdd43ce831813f21e5449619b833f2e1141768a9905d02764492b84c06b278e491ab83c0a123555c1624d842498bf015c0454c5580e23b4a623cc5f188e163462a54cb88da119c11a53c388fe11e411a437b875e0dea512c46900ed25e6a6589c08beb25e42fa4a239446289401851358e164f0a7f8cec52c3e583c89a4c45988a214c6254a2f89363fc2513ca27145d5c0e3bf878518c951161ab9444ae031a9ca69484190a6210463356d198ca2f6c5fa8c512da2313234bc0111b511a4e3498696a1072f640418c1c9b5336a48418099013a4532841d0a3014a420a6dbc4eb1b6d36a689c908f013646ba675cceb1b5156d625186f49b731194ada4db59b6a163c2c88db89b6b36d42ca8dc8adff07fc3bb56fd9ef65bee778809d1f495be6792809d1dc13346668859519c55bde23284690bb14b7615c92dd0575186e30d865d08a61a02b7ac1df077a06a2120c3bb048203aa6d5c1df1b5557b602e84bb2bd95b8642896e0ade757fc2de8e1083fb07f411256f181960462b77c3bd011d0d061178eae839f073c1a056ed823e3cea804d015023e4022b75cebf1da2026c76256dda9be04cc0ef96dd1b555ba661c8c3d10a630faae6c46b2b995b9e90086caadcb310441e8c3cadc71eac3d68878adc331944228c68adbf5b7c42b883f18b9) (q (ReplayFast.packedGroup 6 0x1a241c880d10b7a151406581830f3e1eac1c282f908e62104b7780ea940b496c83f865a90830e4410c80d103060be43cf87ab01960c4c2a288d1019e0d7cb8746ff830616f434fc3f314120baa343c2f90f560864065838f019e0e141af869f0b7a11640c1821901a2032c189854502260e3c0678559070a537c37f84650d0e5384047898c8d0f0e3c0c185590432033c189839101a216bc089854508b20e14a6f80cb0b7a1bfc23284690baa11ac420879f1cda1c6c502868718f221b438a4a058432033c492c38f00e9210603a905c8dff0e3c1c885af0f3e1eac17c80772722107c736865b2d66195c30a87c50d0e1bfc82e85d7077e574c41946ff8b6e1a3c63c46878dfe1a1c8bf46ff9d6e4072347c3bf106916f622c82f90722060c3cf87ab0432034406583130a8a2344089838f0b5e033c2ac835f07762454034806d08da24945af8ad520ba4e4420f8a2b2d6621b441a445985f20e440c1879f0f56086406880cb062615144688113071e16bc067835f0dfe11642de8915124a28147d845bd871e01d44c6838f072216bcb69808f1ba213042de8fb088b30be41c88385071e060c3cf85590432034418987ab019615144688113019e0d7c22c8a2700ea24544c6944b10821a3a4c6c1cf2dd524561dd8241278d2346202840b08ce4e4432d48418d5a39b496892a68d1f1334b6682db0d1e316c6138c1918ae1f54384823311f11a3e42088d108561a3c8d391d90d760baa468cc490b1a318a420cc430b1a314237fc2f9070a0e3c10c80cb019e1eac1af869f877a03ac6d58057077a151408987ab188e3a94b7a86890982174c23b912484330d7c10c81188d130efc43683fe819300f47e784eb0191199636a8dcc8b7f263460b8ffd1fce04e480642198a8a155c2a8818306be27543d583f103be0f841fa94fb01d6267c321864904320afc9df451f8fc648c215fc4c118bd08661fa83f1071e0e442d7838504320afc9df95fd0022317c38a847118f204c40388ff7208205047f142bf8b5e0afc1dbc011277d0afe8e790d90296410a10cc3f507e20e3c10c93bf1f7a57f400891a4843316f41db8714830708642a8821901a20d7c74b8219214a0344b88838f070a0e441af90fb0d1204642a5854f0a7206c40ef83e107ea060c15f851f0b7e316c4288c588b7f17b47bc82d5058e16fc429884117e6307411b8dd08b7f31945fa8c1f108e08dc6e88c688a3f3e1428f9071050a40aa28fc2911f950ede50993be863f028c76e42bfaaba301c6048c0f18023034429869f099617d437f4183836243ec0c18591057e08b418f8c7b1a0a34b469b811d075e0bd43ea87a901ca0dec48c891d121a234c1ab8181194a020c11b8cf6863f01c416d831ba07a1fb481c42bf9ba203ac2eb97151c21060e87d82f9030634e46e48da5192637046e580710efa1a7c15f8dd101d6175c6e785bf1c210afe101833f045a0afc81b8eaf0456338a15fc2d5058e338c11b8d5683070afcb868182857f0c6c15f83af076e0ecc6b28d791ae235cc6be8d4b281a37446d789a9046e35dc9638cbd0856199215fc3210636325464c8c87190a3244a06869f075a26a464192c71b5e0afc64b418385f2060c64a8c9918fe321c6428c9100e21a7c18f8919276224541bb8c9b0f9e09c46e888351066322c641431f8d3e26b44ad940d0dfe0c7c1ab85e318e6147c90b842b192d060e17c8d211aca35e46b88d7301ca16ec0c188d1135a256ca0693ad06ae10ac65e92171aed348628d8d311b8a370c6cd80710d3e348448c891d135a234ca0686ff063e178c0c14d2186f64ec41bb87cf1b8e09c441a88331ba23554645d3c9046e41ec800451b81ca16ec28d48cf8b7604741d780e50a37060c46888cf12b6245c28d875506f530d6b8f8e5d01463982344cc350d123ad261ac38f0432429487d86891da511666918c3488470ef41df83e30bb908666908c8b08b2033c1c780751aa6108c10c97112b0a34d481680a5207d34d6b759585002134866458459019e0e3c03a82191d89322e0898458988f537c2c48dab033611c423b970e88b30d7c22c8118982f305c8668fdc982f051c09e8fda88b311641c7839103d6305c6458c469a3705047fa4cff9a660a3c80b4c8b8dd25b3260bc1df07e20864344838f1da601d403d801308ca022cb7e44598432354c3449711071e0e441af94f903d60fc40ef8c1708b25b347da4c179aa65164b67445987c20fc41c783850722305ca7d807500f60c6400b801308ca11a43ca81330116116468d8c471a4233fc6458d239a4616542c78da49a47365c2c88d909917103c6454459a36211648bb4c8b899635a4645811d1e593486a1391c8982f38ec83090471fd640e407584eb05aa0b1c66882371aa2305a68dd37f236d345e13891849a235b743da4d0d93520c24a794d07a9b64ebc3e88d0c99ff30d420794d08d0f0a4c1459160843308640f5835f02321a1c10c8d53019e108c0f585df2c1e0c4c0659711071e0e141f983df19fe4b1468880931dca3bac77b8efb1a0e3b82688cf331e723d147a48f191a0f0a4cb3a4cff87be0c4c0659711071e0e141af82f91d4a03ac6f681491be237f470c82930c5a3022343c21903d61a241c7838506be0be434380cb2aa6383467f83df1d4a03aa67fc06f0d3735047bd4687843207aca7c4219871e) (ReplayFast.packedGroup 6 0x7ac10c81830f3e0e441af811b1bae1dfc12280eb0f621ebc3b38dc71baa134c34687b513563f44a7c80b9062613c4206865904ca15544f4424586be046419f839117862f146a4835f019e032c5ee8235122a375467987191aba1c2416b82712311046e22c829710de0f8c1f9883b03d6060c1c783b10fae1a2c4d486ff0e3e207c4e6891727620dec08d813d02860504122897f01d625e4a588237019e032c38c94cb00ee40524bfc79f0ece392c7148313140925e61c883f303d608641af8119062615542fe86c919925bd47ac9139050231fa122c86f07c60fcc0f5835f04891bfe10c83910e161c1c37f94451ab636bc6e946ff83060e3c1c8835f0dfe356467694b1046e033c0758d4305b601c403a8e2c8dff0be46d7921719611a2e184890b0d1511ce1ab85550f721ef43bf877b0d56365a22cc2f906be0e441c2838f0432152c41d83e310de0ddc22c8c0d181e30443bd87d5076211cc4d4890b103e25fc3838bf91b5e302a239cc0d2e0211cc5ef445988b20be41af8391070a0e3c10c854b10760f8c43783770d0e31946268c692e0623d44d486ff17ea11ce90b855508e523d63eb83b10612242c621881f183e1c1c6d78c628d0f1f5437587ef2e061dec625445985f20d7c1c88385071e08642a5883b07c621bc1bb89c11376270c4d683091336116412486170dfe1f54a288c43183a36bcb6d86868dff20ec2a58219071e0e44632944518991a1e16b94510dd6318463387070e95185e6069451181d11664dd890b05f20d7c1c88385071e08642a5883b07c621bc1bb861708b230445ef83b12756485c3838c0a8c2f2fd4634921707621f5c40f870718c511664dd890b06120be41af8391070a0e3c10c854b10760f8c43783770c2e2fdc22c83b1275636bc3838bf08c2f26ec48582f906be0e441c2838f0432152c41d83e310de0ddc90b85550c2e318463383b10e0e4eaa30bc9c1135a1dec239c7b50d4a523a1bbcbfd185a30bc6128c2b0dd61f44b8187ef138226b4a288be3242e155461487b4852f20ec10c838f070a0e442398a2b052e0ddc6168c2b0dfe2f8a1bbc86f07c60fcc0f5835f048a0dda22ccbf70d0e2f821bbc297145621bc41d854b04320e3c1c8837717e62fc45f48bf717ea1dfc7324377852e21bc41d854b04320e3c1c883772e06312c4bc8c4c86ef0ddcb8089a91356242c4b694db18c631a438383b12d5d0dde6308c651cca319a14bc47307e620ec1c7861715aa0ddc3c28c1729b6270c47a82d70dd60a5c06783130c0646dca708458988709c41d683788d0f09c4a79429788e60fcc0f5818306be275410186030d0e0a5a60bcad506ee185c239886f07c60fcc41d81eb04320e141af8c17048b1ebc07582452e3a046260bcc171af61bfea2886eb0dfd305e3e893af1382270c4d6899b28a235d4348870705ae1bac3a5437795aa185c239886f107608641c2839106ee35e46be82a785ae1a9c1ab9445135226c447b88e313360a9c6a58daf1aee2d7e1188252854f1a9c16b870b045e0ed4153874b0512599a1bbcad50c2e11cc43783e3107607ac10c839116be0c2448588f70d16375ca2282d71362238c60b8d5d04e208bc1d682a506ee01f408d811d034a326a60bc219072221bc6eb86a708e60b5c5e283f324fa060c1af8daf1baa08c4b33820313aa033c06586031d1e2452345c39107621f5c1bd93b10d16207c08d85b72dea5ac46d78707192d2d7e56a861708e620ec0f5835f1352511416b811904320e445de83f324fa11cc1af80cf0196180c74789151a2e356a56ac61710de20ec2a58219070a0e4456a8d6d1b7e36ec42089a9299d21063eb830912160dec9d8868b1082323a56ac61710de20ec2a58219070a2b546b58d6f0ef651443e894b695ab185c239886f1076152c10c87d512f236f437587f313760c24485837b27621a2c4208c8c92f320ec1ab877b12f2536a30bca2b10de20ec2a58219070a0e4430b8cd519b232dc66b83b10ef6508c383870b19a636bc6554a2b88e60fcc0c1838f06be086ca5880cf0196180c13294cb00ee116230bc47304320e141c88616944f4ec43458841823616dcb7a461790de20ec2aa85fd1082185c08d811d2dea31c46368c730efe1a946884841996a32f465d86a50dd61e143da86ffa96a1fca30bc61719e2333c679877f0d4a1f549d7869fa96a1ed230bd3b10fae246448f89ad138e4ebc6778ccd0efe1a943da447390de0fcc41d81eb0a9608640c1838f070a0e4423994b10aaa180c30b869f0dfe16fc08d88411942329c64e8a27195121062df811b1082349c6958d01299e53f49d84a27924a50449d848418b7e046c1668a27124a270442089ad299e3422513cd4519f634743558daf0d924302492c7851a0d21064e089bb135a0c24a6793b11a8d1bfe6068c03181e2ff45ef877f2dba5c0234fd0330d0f5c1c89b461786be11cc0c189d5043e2492239c38f019e01d430184728b7b1964a6e841e88e70fcc7bd81eb1a8108662ab821888b3116480e90330502409222cc459051a0a0c8b04459a2ce0a1c8c242198432033c0c1838f0b7a116434f8075277d11661c8821901a211642de86871aa22d7c1c796cd05f2060c3cf87ab01960c4c2a288d1019e0d7c37f84730c2e08e402b80eb04ca0f8c668899f058a18cc03a8d3288e70d7c10c81130dfe))) (q (ReplayFast.packedGroup 6 0x38220ebc391071e07ac2a5835f0306046c11a82452b0e5484a5880cb019e496c2aa85df079e03ec20f86fb273e108c305847f0d9a11e430a93c316660ffc29f90b1202203ac17296d900be05dcac286211c1a37b40a481d71cb2001472941d783ae23545df95771c1108e62bf8588846b07ac1af81190aaa0c4c0678239023607ac2a5821903061e7c1c7838507220d7c14b823507fe0ef41df82410c260a9c32d853f06b10a9e0c1835f023607ac1c88385071e1e7c10c854b04720c4c14b823507fe0eec1208613077e0ef419b80cb019e0be415386652d6e1bec9c886810872527214bc7af0ece27a46648a05052e195211ac385071e032c16182f90722060c3cf854b06260f7c29f82351b5601ac07588d117ba090211ac0cf046a046c0f5854b071e0ddc202907f083e0d6423687ad0482126c6dc4241862608e411a81eb0a9608641c78385072209021bbc3130196152c10c81830f3e0e4417c8377054e4e444f49626854f0e44ac39521071e060c3cf821903d6152c1898379047208d408d838508da119c2ee8dd117ba0906153824086f357344ee94af06ef58ac32b42cd880a119c37d865a854f01bc3648cc91eb20a5c149919c854b0b547654241847208d40f5854b0432060c1c7838507220d7c3648cc902320c4c7ac8241052e409c8354297ab0e16245a88245ab9a52ba120d07f24b6195a11ec7d711f108e611a811b03d608640c1838f070a0e441af82f9048a0eec6d783ff2db60a5c6328a3d14760a9441f8c670f5a374415392af048218ac11e93c9106608e43b689d5016e4b9a152c391071e0864632835f03d6046c375838518560eec1ff82c30a961a1c4e1899b0e9e13342aa8c3c852f08641c782451b5e5b6c11a854b070a0e441f1829717ea2f8c428869f0d0d0a5e1c8838f0432152c1f1835f023609146d796db046a0e1414b8c2d054a5b8463494d311ea26a2152c1eb07760ffc29f82a7255e16dcb68429787220e3c10c81eb0a960f8c1af811b07760ffc0c1838505f20a5c3d68dd10c5608b441987cf10a20d5c16194d3136226ac471896d049a1fbc10182890526275499f902a852f0f8cb7094d306ee26ac4b68686848b08d41c7829717c209142aa8c14848b0e441c78c1f070a304c3ea8219183a1dec0f5811b06be09144d489ab061225b415282c307fe0e8c1df837918420a1441e87ee854b0e3c10c8c1d0722307c3bd86ab0236298c1c8838f183e08b41188dd1183630843d7883d01d60f7c7c24297846a07ac10c838f070a0e441af82c7052e31946158bf3075a09c493f822f123623f4152807d21065bc46d54297846a0e441c2838f0432152c16684590aaa0f8c14b822f058e11cc9e689a9187e308c184927e88b30b341c8838f046a046c1638bf517ee20f41758f84859b0e441c782190a960f8c11a835f070a046c1638dd10a7e0a9c1168555059a2fd45f18bcf075a09c493f8083123623f415242cd8f460b1c1ab93cd05990f8eb81877b18990b361638c2317a630dc17a83ad04e2020c07288fa852f0a5c6168c4d187e31a413897031a1a091214bd6e50ef620f4617824529fa49fa11ac219071e08d46068bdf06ae0e44607811b10a2185c35382e11f0a26c417588e31b5e2d7c605424586ae1aac3dd42358236152c10c838506be091411a82971942349c68094510ef62144b6e429786be0e1410c81eb0a96046c122823503061e1414b83bf1ba214fc1ff822d05860a9c166885107c651441ab86a7136226ac4718fd112da0934a6d82031a06275405c944e87c732749d18c6a859b1e1410c8183070a0d7c6848d2f05ea1f543d484d318fa0dec48c891f124225144e3860d0fea1b8408c879f01720c4c279840d0cb50a9e1df81eb0b9620d4b7a8a8302310a5e3c28219070a0a5c6848d47107e0ec4a11870b0e0e33e214bc851124a27044dd89ad0612242ca288ca9193a1f44513837b18d509162a58219070a0e446538d451a52342c1ab86a70efe09146a488450d1626a43db4245872207ac2a58d29043235143bf86a706ae2ad4559835f0f5a374429f8d310f7626a408c8555258e033c0658bdd1a3a24546a189cb19f508d60f585951942349c680945110a21f544d4830912160dec63b83bd07fe289c69585cb255e0baa08dc1eb0a9608641c2883b07e621bc14b84590236165411a82450f5e0a9c6508d2b1a4e3404692945107621c1ca5f89a8854f16541c283910dd60a9c72e8e93059a051cac38e510b123932166c13d02860504802913b24b642da153c2d70592335466c8cb719561dec6d793110e0e334a122c3e301d60e4443783f3046a49f414b8459023616540f5854b0432060c3cf838f06be0be408c85550a7e033c065831311a224545ee87190d9233241228ca119ea34ac166870b237509162ca86eb048a0b5c1648caa848b44e48dc814929c240da11ac29708b2046c2ca83f30a96060c3cf839106be0be410d94b10aaa033c065826504d214fc19f94cb252e23449c8841f046a2a849368b3a82370fcc2a5818307220d7c08d8b6b16da0a9c1228cd6854f0e442a5883b08b2046c1c28d6d10de36fc42089a9043211cc6dd411b90de20ec10c83850722046c6858d791afa13c41538cbc89e30e441c2811b16262c441f9818306be091610d94b1019e032c11a8264823721bc1f183f31076) (q (ReplayFast.packedGroup 6 0x37dc18d8428866b1244152c2872ac5075e223859683030ecc1998331064e0cd44848df71c0a385c0c0806f1c3e075c149835e83af37dc70f8def1bee060422c8e051c3e139c2148e1709120f8c6f384f31146223c0eb8dff00b22e9c39382a489e7385c244842905f20bfc039814309e650ec70541d7894a100c70b86e108521224035818100c21dcc3b788a3113a223c28d84c126a6550c36f81d70532243cad485670ada4ed4740451b9be622742018e170912018436895591c1d0f8e03082fb05fe519c54983e3030e11c42b38b7d025a023c4a88137053201cc0eb88a3113a223c48795a9080639ea22cc4591bed13ce6f3813f1bc113c622a8af289cf00dc6f744738d1a2d2222cc1810873386c70244238a9a151c44143e385f60bfc88243b39c0a1ce470b42cb82ee4f7a0c0c181249a38d20c0c42925ca0b2c70b8e31030201645d387271c790b2e16580451bb10b2e1d982cb1bb2101403589e3009e10a425284031c2e2dbc52392331bc237cc6f38e0b26c237ba165c42705950ece67e8dd8875f362cad78d8e86f3078c04543778dc20dce70b8e0486bf38ac1458e6686b313042fd819314b90c6e0468dd885ab113ca5342cb86660cd402f928d03010a9617e92111d06012c14c95a91ce50a562f295148473588444e421991ce26d4a6941d78da21b3c74141a5924e26b43de4183880612c499b41819bba025c6ec41539bee047670280a31bb1046e495801308a242f423586dd083e108426a8b1681d70ecc07092ac81a3192c96c40cf8e3620ca065c39102360d7c0648119023a0f7c1c780cf00ea032c0688153070a0be44c695851d4a060407596cd1c19060608e83df06be032408c831301960e3c1c282f92b4603ac7528181050e0dca0c0c4e71e6904761c7835f01920464067807501a2054c08d83910d365b3416d97251d960a1c7b040c983060e3c1af80c929f601d406789d481930fd40ef83f102a6046c10c8183071e0e141c8835f02262754a5881810f6214e42a1811d01923b4c668831b034903260c194b106be27540ef83f102a6046c30f838f070a0e4407d830105f20de475a96cd19a20b5478f8f05026203245d98f74823b060c1af811313aa52c41fa81df07e2054c08d82190c3e0e3c1c880fb060204740d28eb52d9a334416a8f051ec203241458f75085e3e020d2c4391da60a94668411da96227541fa83f1071e0e141c8842306f2047418d82ca830306040c1811329620d7c4ea83f503be0fc40a9811b04320e3c1c2839101f608e40d28cd117da2fcc1f18bf4834b080ca58830108b20ddc1ac82d51f0a11cc6228eb50f0a1fb42c68c4f18b2309c3d480e506ae20f417a83af18ba3744116890d1d5e23cc0d282951b5e075a239cc5b18ca30b46268c51108e1e8c1ab80e5021231a44af8dd1045a244a22cc61f08720b547c28fe12066032481691df1f021cf48184439ad9a301c6068459181d08e6a5889d507ea0fc40d8838f070a0e4411c837906370c6c7c2906305aa5b321bcc3f1071e0e440388377ad9a3ad218dc2f906360b54b668ed2863738b47f0903302823fd409693c9026202d481a85831766178ca41902d063636da11cccd106ee315421c418183060d7c08989d529620fd41f081df07e206c40a9811b04321e7c1c7838507220be42a7823908460de421c8071059604740c042cb98de31cc1658c70830310e403883af08e6336c67180e50faa0dec48e88d324f60602239c3af0a36337c1658cdc88b3214c8314439994a328c4678c6a86f30de421c835708e613c435584f318fe047422c44f38faa214c3bd8c7b0f7653f41bd44f198ea34544678d1288e70b540388e2d1fc240cc0a08ff522d204c428a85832d0110e621c82d5052d10e669b8d2f119e31f21bccf8521e60b5422c84391a6e34bc1bc8c7c88730d5c21c44599a7234c41bc8c7e88731f543bd87b9135226ac184896d06f6536c2c88c7a88470a5c1bb82d51a1634243518d0487c7214c7dc43779972327465d8cbd00e20b2e429859120c50a5e7bd8ecb02963c1211cc29706b20b2c11c8bfd184e30acb858be286b32f6c5ec8bd7179e5c2c5e8423985ea0a5c1d78238852f30045f396e92e1108e61658239181a2fcc14b8c588597316c6078bf5052f132c16a8f78847308e41658beb189e5c2c60242398d260a5c6d7885304723e12165c0e50ef60b2c5f684cb10a616ec2fa87b485971e8c1ab87bb13524ab41168dd12de603aa0a9c11b0432060c3cf838f070a0e441af85af214a034410b821f295604642a7853907e2077c1f0815309b20d64731823505950d661bb835886f30ebc28d43778f5a5c5a1acc0eb00ae4efa165c5b108da4b9a153cc352e310a5e62c8bed0d5630e2120c40b08f20b3211cc23917be0b1c5f0423985960b545fc42358812101423385b10a29075e6038c2704e230620d2cc571876316208dc1d7030608d4a5880cb019e0d7c2aa821b023607ac2a587eb034a532c12d841f0cad06961af823505f2060c10d81eb02361fac1ef921705ca52c4067838f00ea14fc1c285550472075c2a5879f1ba203ac38c87670cb60d640d2824117a908e685782390c15075e0c1823529620e141c895870b120e441c781eb0a960d7c0c1811b046a0914ac395212962032c067925b03ae532c21180eb07fe5614120cded0142) (ReplayFast.packedGroup 6 0xd2c3c98d99017e1efc3e082f30f2236b43c78db3036e4ea447f890710aa49e44a981bd0a7a369c2c6885b0a3503863df87c10f2a358c3c98d990aae15146d38d9d07a63224084895f13b203846c1834707520db40e183d681c31e4c6cc87951ac60f4c644878f1b661efc3e085571b4e16342a28d9d0ef2038496a80c1188204244ac89170b2e0b4c6a743d38f7e155c6d387c30f2236b43ca8d630f2636643c78db30ec603a41e9853f1a9e164c6c183bd03be0ffc16186110692333c90b8db110ae133c34289888c23480c68f45938f2636641e987951ac61e446d68b3d1a3d14fe3c98d9907a61f0c3df87c10f2236b43ca8d630f1e36cc3b187ab0b2e0dfc6c18ccf068e082c2ee43d381d215146ce878f1b66155c6d3858d0f861e546b18779120e254ca60944f188202e40ec811885a70e1c48f8d1e81d71f042cb8d4f0f2a358c17987911b5a36cc3c28bcd017e0d2c19188ff120e215493c929112a603ac0de853d1b4e163442b851a837b2f343c284e316aa2d646ce855d0f52134c07188210a3a513c2ef8611095a15a42e2859324a103ae93c87951ac60d2c3e082f30ebe260c29f8db11b4e14f46ce87a9112e03ac213822d0cf906de4cf8d6301c20ea40de81b71b321e4c2a485371202369c6ce8ccf0b760d2c68f820705a60f4c49384d112b61d4c18341b7933e358c1a581b6899322e496b84c881c303840728bcd0a8a36722cbc99f1ac61eac1dd83670c1a1d8c3c987911b32282c66782e5046e0ffc1a1826726f606c406f82030b2e2f32505cdad1ac60924105869d04463d621b6c36d0aae29546d3885b1b6528160e583d8938318244cf491fa4fe359a45bc3f3107621dc4398da71b661e1c68f86eb123e28146a78c41070e359c3ea87ef1382134490183071b5a080c10388b7199d247e3c386eb140a31041c38d6724fe1f5448f9590940b1644a0b80bb01822f342a88d98874f0e9c1ea49f186a60f6c88396be93131c244d189890e99278e12a89dd840e347a162c2c5298527362b985b0939714042d749c3a582110a048d2db012126be06080bd13c126ae5058a19041628d24c1c7a7046603aa121c7af04860d0a4b1c71704861c724a8ccc50d2236821fcd56d0cfa102c01843e7904e458c2fe89bd0e320f9c1fc847b0cde3acc1a149458daa1c5a492c03f041d07be49281ef205226bc80f492583de33fa351c7b1244d17d64679236819b0334792437f846e17d2122c81704890c5e2bb87db0b65033606680a11e310916a5786a3048903364a28951026e260c066876d124a0fc41ce9521134e0e0a066c13709f63bf44a88945130603344d58de91bce0c5c319863f0eee028c78f83f1073a55d4a9082f106fe096c8b743179e4200e430f848b1e56113420989c312c60c5cac4892492c7258c32c49c3926a223c31d8f1b01463c7c1f880f3073a3cbc78e8371050e547a066c9ab1bd2379c02489c310024c3427f80cc938726ac02485091386033605780cc9387192c24d8de91bce4a1c37d49ab8dee260e4068f3101463c7c07987311e5d25fe400881323be193c27f96ff2acd25e630f945c92a3028c78f895109f63bf4796808d1e420fc409b8de91bce025c77081130a124d0c0f689f101ae11940c6801f061e2c6a278c1130a1213c24a8c9511e59258eac5892492a31ce479544fb826e02e40a2813f1e322afc792892509f6205c4078f310e7a3cb227dc4fb1e5a02344a08f20928b025c77049418a02582227dc3f12b1213eca1f492581463c7a490d39503e5247630394b292370fd47094915a2de4decaf74913a842566427a94a8921b1ec43d7843a9213542c9b548fd87ea20348fe48fb962e51ca47ac4990aea15dc58b841d0a1a11c423d8afb0cd623d430e48f9893e205c90e94210b6219ac238955111eb008421f44fba95e55bc36c94b1298d0ca657d84fb155e4ed20d6c32d065206b2479c0c10645235607483cb242d234e37886f3090104ae194832d03ba04ac0d448d1902e0912467c57508fa11c41ba486da6765a9a433c16d2539214e41e86fa908f119c00d8078900b1fe44028a8a9083154c58c483d9002204c54548118ad21fb495547f182b641fa3f5c337065209b23e9c48d0df61be43f4861f2d251f46314820e8efb1df4a2647b996ba061c00f80888eb315a425993788c231e0c3e986110eb11dce27584010b3225844b2890f12621b348a08fce8edf258c4a093930b3519562b486548ecf21b4419475586c608dc132471fac1e3b2a2edc64908aa176a139c273176d1bfe291944a8577542415d46ab8d56319c4278c588d5721244308c5c8d4711ec40892f68d3f113c217469baa1206a233bc05d0cee10fa288c4c30a211a4e36a94ae8d171c6438e86190cf91a1e01c81430ada4f5a090c2b3231e130c12f8ba7011e0bbc009802102411996923805505d6269c944465580c64a8a30bc867273918361b387cc8bf70f1c86e45f5878e56ea2eec787060d165e4c992d3274916262be85d286331e541b0831881ef03dca17455581ce032a2a1c983120914fe07081bf2749041607184d3017e14745c681048a371e14191890710aa254c4e384ef0eaa1fc2279d6bd05ba1bea273c173253111660c0831b1bf50f8e03386d3095e24a218dc31b06e50ece36784b712510d7e12f8222863738142148df725ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3df477982b305d50dfe3d787ab19910cc600a86f10de62caca05837e85b30cc4378854305b10b5e164864f05ae11343968f9285af0b24198821f043a010c009863b0c86080c3cb82d72922133c4a842d785ae4f3c90882eb277d110616488170a8a163a16bccc9088225442c6853705ae146c3c68cb30d2235822c7c72d1f6d151637082c91c2e205c198821d008618ec32186f10f2e15143d7837f0cfa258c2618ed3012e3bc22a2ccc90e2e163426183d286ff005437886f306fe2cac3ee948285930b2440b8fa485930b241bbc0471e150b6625f87168593205c023821d0086006c00a80130c9e190c37886f30f2e0ddc28a84d709020b2416c84bf1f4d0b66b1a82d9134a3e9a16cc7972922163c66442c985921bc437987970c9e0ddc198821f043a010c01986430c3e15a427187e905b2178c40685448b2712349ee8fce8a8b473482d848d1f9e052c9ee42d9998a357c6d386a71b4615442c68bcb1afe02ec42687d3101a4732164c6f3008e1e5c327881706ee14543ba84d50662087402180130c76190c16c8543254e0dfca2593cf1f4e151435486a5194a338467282c9195d151635486a50a8a33c42c7c58d07a515162dc8cdd194632b4164c58d0e160b2417391b285b3110495342d785b21a4468c8d611b62360416b83490a890b666598cbf05b2333c1a3854590c60eac48183068a37364c3488cc286ef087402180130c9e190c3f4861f0a8a13ac7e78933247a164c1bb8cc30a361a446c9858f101a27ca2c7c7ab043a010c00d80150c861bcc3cb859129061fe43ed860d0b1d164e275848d254e26947688fa70296539a2c8c013002e148c27084710879163e25e83d28b1b21cc30645458c9e3e222a1c7af0036005431d86430de21bcc7ff84810fb614fe2bd94828a3f15f4a41451b99861a9c6ca44199c2e3aa21ebc7ab0ab50ef684781f1212d0ed62a084e086db37ec0238043063637646f98de106da382a198c80d06610db6141875686630db43ec821d0c761bc43798797106a0cc41de436d8fb218ec37886f30f2e1b841da882f104e0dcc1b643b5843a010c009880d16ce0efc1e4952307690f4e17893be877b0ef440682dc877b010c40687d900260db434783cb07922d141dac2e9277d0e9e19b867d13090dfe00a8013097610f426d929a86db4e7400d80150f5a20cc28f939885b3327c16c8cbe864721b424d842085a719f433f8619105e12fc38e42c586d20dfa0efcabf1a3640ca0dcc3b505a25aa2084c3532d7e441c1d34103912a0952070c6af2921032e1de83bb011d032607081090c1a1a0c06580c9179a0d9c68f810314121ad46d68db1037a353c4d181b9130e36cc96b83911ac60d2c3c541bd87760b941ff41b98f061ba411989a30c62261c10689171ac649fc0de4103999e032c0848d1f01c2183434180c9179a077c6d98393072231046b181c50372040a0efc2d706aa1bac0ef838f1ac61e1c103841913c5077e62081c500e23d1494c8ec483871e1c1038307271a0b120dec3851acd042608488771b4e21cc6d9883b037a358c1c78c411a3e164437587f3138a25ec26785f6837b03245e6834b116d042643b8da70192074c5e641039b4e133c79e40cb81960fc40818c4103d2076c1c98da7191236cc68f858d1b3214dc6ce85d70b760b6c26791ac82070fc41fa81091ac6032c0d880c9179a02ec0dc8da70b1e366429b8d1f1b3a040c2f182db1f0906e61a585490a7a36646ce878d01d64b4c479410981960e446d9838f188216442ca8da70a923662065c3f501922f3406581e903b6369c64484cf02120e3c6b180bf1b3214dc6ce85d70b76478c8f785a910ae36ca084c0cb03d2369c267810902c64382084c16b01970fc406584cf1b4e15246cc853d1b3a31040648bcd017a04246d986050722035c68f82db21a9032e0658da70c0a3e92084c1b101922f343c2944f02032554460810081d30b943aa40cb836203245e680cb01d236cc42b85f712ee25b40e187f281d331041c88d6301760fc486982db1a3d032e0438fa48193032c0ef8c8903ca31042ab8da70a8a15440878d9d1b3203240848d6312b23f44a6040cb8aae369c0de8d63071e032c62080e901da32242eb8d9d0b7606e42a88d990722163c2d79152837b0b4c6678349037a155c6d385510a8a36646ce878d0646241c4a994c1289e31042c683931b650b4e16980e10aae369c1b3860d0aa2282435a85451b3236b46d88d9d06da0ffc172825f1a9e1c6468f8709099e08348bc436d87760ef46a78c8913da268a169c1bd10e636cc3c3883b0aae369c2a285511b3a3664269858d09de254c4e287f703871bac68f41bd8aa236640608c41072636640608c410f1a155c6d981bd0692333c6d98d991b4e16341c38d1f1ace1f540e18dad0dda1fd44dd830924fe353c17286f7099e0b6c8d841c39a3e36cc6cc8da70b1a28241f984cf0dd60b6c8d8935d235506f66cc80c1188206f46d681c3116e28244ee8cce8387155c6d388571b3216343c6830710aa271c54383871acd06f66cc80e1037a22dc30641bd8f1a06f466786b51b621b9c0e1820d1a3d070e1838543240d06f605c820b0f1a0d9c2a281190aae36740748da719120424183885512bd06de92885c481d7038c9d240e18f2636643c787bf01c206dc0758d82836f1e546b180e1179a) (ReplayFast.packedGroup 6 0x1e6428a425595ea211457e41b38fea0b840d9424f84aa0c7412748f3966a0d84203866113e6215c5968b25085614f459047f58fea10147ba4895878a400a43bc2e3158106ce3fc88f3112a1fd41b081b30dc211e423384050df2190c43b84050f5a3a2c7358e7905021dd20d9c47908ce06ca479c8f3152a1fe41b08845151a1eac370840510ef21dc41e48f38ff21fd4202801b0f5a20f47448e770ed239a41408a6a918317fc9ce489b91362a4244ac895080a3e3a45cc0a5228522de1e492b09137214454648978816101c59681bb14e51a665d88699174122563fa840506c21d143a1919e874f11e4205846f080e0e9a43bce171d29216e3d687d9151517761a385dc90ab115c53b485394120882416cbb1108a2ee2410cacf10a22b4a3fcc47908ce1bea3fbc4670816101420495410cb24a123b1c3270ec61f323fac7f506c211e4202846f0fee3a6c39594091d391fde16187f68feb0b0c1b0847908ce43fc3fa87f788b216e23fac47908ce1bec20287ab0f5a39ac3ba867f08ce101400d839300ee39e41438e2e8fe71f0c5c98851172d1f76520885114791f0e42b885d17791e2e5a0885716a51dd655c8845156119fe33f884d10be2f023adc84515ad1d564268859178919fe59c8845166119863308b3510a22cc2330c85f10b22ef2318c85f1725163ea07808a86c310147ca88471dba0d842c786611f09163e161831b0b1e38842dc8fca8b1f163c318867f080e1f1c061475386c606f2378ca75257a06fc87a46ed947210ac51646b58d1a1a44546467f86c23e143188661813e3d22318c8471db9184611d86808bef1e6c11345c79cfa3b722d4ca850d4e2e922cfc7af06760cfc3d682b90e410d862028f950036522c76e83610b52167c7e38407081619e4202845716963e8c3308fcc8b3f3ebc2cf8f8500462e9c73745b988f2119c429436188ce16e41b045bb86ae040a1b0c3610d06167c7c285a903e23b721b0c5bb004611bc92382990b3e3e14045818d0b5211642e383610bee3aec73a934f1d0d17de011846f248e0aac2058407174e1a04a848b1b24021f2c3614361804611bc92382ab0816101c5d38681005e006c12f9373044e1b0c1b08b1a8b8f16ec7d7859f08b23e14233840b080a101c2fb865b271e171c7208ea3269a3aea2e3c02308de022c0c685c68bef008c23792470556022c0c695090eb61e7c3c88b1b24020fdc9bd836e8b7711e423390ff1ebe167c7c2802308de022c5d3818d2a1211642dd8ebd26462c6a2ddc59f1f0a006c9e8802308de491c14c808b031a3ebc2d484590b7639042e3d575163516ee22c85bb08f2119c14386fb1d0e20f22ddc4851ee611e42339141263d167e2cf8edd08ce16e600d816700ed16a620284070f8e3e522cfc0a31f5d165e3bf87b48b1f10147ca4545898201ac2be96ca822b0a2408a40d1893603422a1c32d1135110624c8501089e10721bbc15105ff062c9e442d9905a4d2216bc2ff016a520a164c80d05ae0b242228817008e00cc32786430fd23ecc7c78f111f8e13ac1bb82d91f750dde24685690bc651ba16bc64f05ae3e5432787431f110b5e16c82c9088a205c023804300661fa416b83770e860c0c82990511fca15a42f184eb28dd0dde181906920b63fbc2a2906285af0b24222861f0066205c0218303082624cc91e82d9008e1fa416b8fc11f4a0ddc0a584eb0b3a15a47d34377a1d6178c87142d78592111430f8033102e010c1818413126648f416c864f008e087400d80150026190c37886f30fd20ddc04b80a30e5a0b5c1bfcfb71de22e9c7bd437788ae11147d283770fa6167c2b3856909d6120425c90e286ef052c96790eb0e8a2654869436d8e863e12198c48d2be10b6616488170026193c321861f06da150c22b84b92bb90b2610e801b002a004c31d86430de21bcc16482d9066220341bb8327066629546648fff16ca12042e3843c86ef200410e82c905b20cc41bf80172906150c6648549256d0cc61bb8441102e010c32787e90c3e3e9c7688f8906623e921bbc44106ed146e4b18b650e2d110616c82c9008e087401980130c76193c32186f30f2e187c220858f0bbe1fa416b809701463bac28d8f7485af121c22696c3126648f439682d71e1e052cb4242d7894e0b5c04b80a31e2a3c145d38ede8b1f110424382d90592177c02380430066193c3f48ed51d823b342b484eb089a51ba28dc2eb05660bc49e788750c1a3322220c81700863b4c16c8817043a02843a1872d1e7e3ee404b80a31f6e3bc48038f7a85b30b242ef8817008e010c32786430de61fa430f851b05b211047d98f8f1e223eec25382d685b3146c02180130c860b6228dc2c9008e010c32786430fd2187c28d90550bbe125487291c7029613ac9f68fce8a37205c32191e48883417c7f4904520ca15a424684eb28da3f3a16bc569092a01840a587728593190c16482d71f510cc60a584eb0ad2164a16bc2c9102e011c02180130c9e190c37982d705b33b5c05080971e864db477a42d7a84a51047d98ed71f1e3c447dd806100e215a42f084a70ee50b26023821d008600cc32786f10de61fa437082c91c2e110416b82d90662506ca20851b1d9a028404b80a30e863ce47758f75200e3e5228dc4870a363b0476a854589d615a42f0946e8a3701c404b80a30a3615a42f087d28a37)) (q (ReplayFast.packedGroup 6 0x49d493740eb956a2a44017801b17520894374820922ed03261618361017a2e5c3e1847908de1c6c06f8467080e27cc37a80c915a5037e20584072d59032605e84cf080e27cc5d482df166a0d9c0d9831b079e2f141df87ad152208bc34e80c90d6619bc5a98343081e037c5b6855113fe074c45e40c9836600bc00d899f23e2089cb2e40bd86c2032405e87f281c7082c5d640bd86c221440718361079e032407583bf017a077441081bd07fe0cac1b181c30816101c34186b50cfa2ec20dec1b305860c6c1b080c9079e03ac3d685b9108e06f422281b300460774237924723ea03241b08821079e03ac07184790816101c11a86830e6e1cac7ec906f01061c6c530867d0b960cf45334235837a11140d9802303ba11bc92380c906c208d4375895083bb03241b083cf01d606f422280e30366119c205801b004611bc203920f1762077417287f90d6a247c03c86eb046a2e9c2c7423583e23b620eec0c901c60d841e780eb077e02f41ff835b15ea1e1c203840b241e2ec41b1889b04621ad41a28251040e25420dec0c901c602f41e783610816101420380eb077e07745a781bd07fe0d8c44d86a9038608d456741c38192038c1b083cf01d60efc05e83ff06b62bd41b1889b068a070c4a841bd8192077407180bd08ce006c011846f06322a341b181bd02010c660ee80c906c20f3c0758b4f04920bac2058405080e08d690786c9254d0776428836081d721445e040d58aa627ba064c0d50aa603542a480e3079e06cc20380eb0eaa03244f78b7115fa28244f9853d0aae2a545dc8b8714060d243ca40eb908e02f407180d506ce1a243d581b305860c6c2dc81dd0816008c2038235241e03ac362860d131a1d749a08b6281d7035429e80e3017a00bc00d8023005a101c3c88989071e21840758a230dda13347cb4235804611bc48341dd86ce008c23781dc81ab038c1b380bd004611bc06a81dd837a491c4ac40d586c202f407183cf0fba0d9c34487ab03660b0c18d85b901aa07742a887930c1a08d41bc86830816101c4c486c510ae483c4fa834b122d08d6204840b0f264a2c2338477005a101c1c781330b6208d44a98a350626268c362920f10ae2c2c5648ff3146107761b080d50f1602f40718367079e1f7434487ab03660b0c18d85b908ee119c01785ab03ba268c5048a4f109e1e4423b840b081200b4945838f0266254c2df898283bb06cc1b08857135e2d8206ac55901c615341b0802f003600b40ee8379133e0e3c35f86b901aa089418c437990ae2baa0eec301017a038c1b38361079e1f7434487ab03660b0c18d85b908ee119c00d802d0b56036442b8b6113ea02fc0ee87ed146a213c4d190cf041a2e2a0eed0f10dce1cdc5c586b921dd040603c890681c70b7c1b08a27138e0b7c0718add10820b7c29e8b210a922c740d9840f165228244798a730aae0d2408289e681c7271c16f81b306c2101c4cf868310ae2c942a4853d0aae154c58e8b2113ce2c6420784d301c62ca450489f311e629cc596851d06aa08c44ae898b11c6199c399825281d711dc233801b005a15242ab80d50b66240c2df40bd85be0d841bc8a2705be0de43d3853d164202f40b18549163a079c4f387850362040456e834b099203aa080c02308de0774045899f0632059c9df825f07a502f61bc82df0f4e152458e87850a7a2c840d88a210b2a155c5108b1d09a6279c05e810109dd0de64c383f103d2006c2338378930f0fc43d3884706c228d423c84670df611dc01681ef109e0c4c1c2838f141604cc4c34a3590ae2aa24c3c47908ce1bec1b0898710ae2aa451886eb2dae44a2515c47708de063c9d347dd90ae2e723d3c7a707e2271a3d3c3610cc20d843d387f306c207a43ee47a786c21fcc233801b026e0de603b8379277d0f3e1b083cf0f4d278e4718b9a9377211c9df47a7908a20fc5de43cf90360d841e787a70a9226ec3aa89e315f206cc203853d0aa6155c5c18b5313fe103c1a58ba913e61e545da475585f21d524f1c83f06c126ee41f8b6c8f4f20fc4258b968f2b10ac08247558f5611e423b879515160e143f343cf85be0d8441f8b3485bf0d8416f881b0ea90b7e1e783610cc2278c5e28361081610242038a2b14121e444f98a9125162ed44dd834f05be08c458987a70d2214f42ab82f5074a2e0c4ff80e3259528ae4f181b306c22ea44dd855316a6103c2a48b6c93df2d6c5d6840f16e126be2078b8a817726bc57180bb13dd277642989dc944f215c5924a0b88ee119c2d885490b6526ee42c89ba92074a7418c4849974e069a22dc84908b5218623b802d0266240c097485390c621345ce484f805e006c42982288c63218c3184849909e2e744248b92909f21844278bc093db102c20494a893c721641b049dd90962ce24e3c66106c127162058405040e082457c8ba90f3e196a4d1c40b080a268a4ddc863172d268e3c8865a9313102c20286530cb61aecaa0498788ee1e4c11a498390ae28c22fbc02f00361e5c2fb497b8e3a0acc4c641b386c206cc39e84051f1125de23c846f12bf0eec8cc41b38366256e2028f9092b3211c4c649558dce2aaa4a9c467003601da4a8cab5123f2144558491795522a045648aeb03862e5a483d2471319240e2e589b291ff006c01680d30a96036a2d4cce90b510de6011846f06f11fd64228ba4863b) (q (ReplayFast.packedGroup 6 0x1c5a0aac2e105c629ca074c2e10641033e0dd81e2817b1e540748203059a0c540aa80c9064a033c15d80bd107611e423784070dd6071c341873b0e721c8c28d91b28577080c20584070575071e54b81c715610aee90786eb017a20ec54b8aad15621a340e3412b804611bc15d40e98f2a03a40aa80bd0f2a08dc064812b06d61f14133412b8d0a04ac16683988257055405e887b11060b3406484670036008c2378079074204ac88146858f2a08dc0648264859b0c5423c840b064a086c3cf82cc8257172c095431588ce11e437d801b00f20324848801112b507ae205802f0036102411495970629078e34c86850d1a2e920aac15505b62ad20aac1550f2a08dc064847908de078c38b81eb0d2d078e06481e30d2f2d4c190c4cd1ef1078e203840b0f2a483c5da80c9080a13bc237847902aa502438084670d2e1af435f86f517522ef40f1883b06422cd44378b97099e0c948d8432186a65afc4d492c727820c844f881d1038227fc1628a6483c70f241b087f30a76078a34bc40708161e549078bb50792032420284ef08de11e40aa9409046e1a5c16f875306c645bc15c4697880a13bc380840b081220ec41187770ef21efc5de868d0f6a46848d789b1099e266c5cb874b0c121b8434b41eb8816101c3be41e3846e008c01682df0ea60d8c0f581e325411f0e00891a52345055606487950816101c59f8bb502aa1c1c45b8bc482ab1e5411b80c90f860b8c0aa8b348f8703247c147bba12644f4049903a819f1aec06747a7899a133c5a0479581921e4e2378023248e26ea308c40b080e18423c8c09b1dd11e2e11d877d8d6e19f23b2c2d110ed1d76196833d04d90af6011846f0eca06bc11b924685770aec15e46a1a48e5424958466180223dd216fc2df017a2cd22e4c4072b410f3e06f8b4a84830bb411b826a819f11e4233840b080a0902064c407081603240678683037611e4233840501be4a9c5a5868d0d0a2d3c5a382418f22090206fc405080e115a067c0cf064a0324011846f108e037c172924704b70fc44c640df81be0f3c23c8467019e1bd412d86c10b921f1416f425b908e03241e7847908ce033c37a86bf0cc20d8444186091e8a3b640508faa81bf211c06483cf04b6102c011840701be1a043308ba706c247f44c645c98efa2c621e7c0cf08f2119c37a8fc3064b0c944aa8ab4864b1bac3748ba8819f032423c8467081610142378407064a20ec16f80bd079e2cd45e282e5077e1bec06781bb0ca61c6c3ae8832819f11e4202846f04be1ac4b5980ce864b0d84233801b004611bc19286a106f61724080477d899a3eaa2e4c47908ce1bec2e446a188f2119c37d8fc2864b0d843708405080e0c942e48457254e2d4c3758a9e8b93006c23380c900f20b94202825f0d760decb59887b110626341e485fd056620e2192c6e108ce006c011846f248e0c941bd807913190dee1fe91fc864b11bc011924708ce101432b938f2c062bda064c0c9111602f2184c7091771082610186e10cb503ae2028407254e2152064c0eb17522a4406482091569032618480c9177a0c942a98b97099e3d4a192c309080a101c5a9928f1ea10c26075802f00360892075c0c9177a11e4233840b080a1e4407582418df6194a075c46704824e3c0648bbd0f560b0c23c8405004611bc20386b921fe1ab45a98bb508b213347cb8f891f5610ac0758b830f96022c07a8b1a848303245de87910481032644586a115220d5c3d982c308161024011840706c206cc16f83cf06362cd45e287ad0192483c3f987f9156a2ed43538231064a599c46f88e7061226d42e495410f3e0e3c3bb928b148221843e78b1306f629940f185cb1092503a2e4c47908160b343bc87ba864b080c4e240c995a60f3c5e280c926262c4c1d682f505be2cd41df8837152208bc1b083570f461ecc3f9940f0b921a9c5328b8301ca278c19246a195220b0c5d486a115a608bc3be46a195222ea435087b30586102c203878b107653544d8899b0f2608b41188bb50d021c043a586e915691e4e5d48a910f661a843c5883b29aa26c447183570586094a3c5cba91522102c017801b080e0f3c5e2920f0d862ad411297208f0b177c4ee476786d223523aac16b12391b9e249881087c7100c1f146a989265b2234ec84d2b5d07760ee81808d1317fc515467780725b0a30dc3bf0ecd08fe11f861a8ccf126c9b7459580ae2c8a2c7c2b5231d16363c7858c8ab312ec33b451d877e4bb2277c31b1d1102f63f480bc899305044c0441b92ae52921bcc48d21710d9e4f48b0686b700d4af443198aea54c214ec28921bd0946234933c846b019c14e4227891a4f5a0f4c4952481077614891d6801b06c400641d389262b920e1c11324a506f623d959282731e7420d40c988f2119c37d80c91f5606cc064884700462e9c075c98d011a3b42064c0bd01d62b4c0118ba701920b7c59a81b306c21cf426691f50272254c0f4947f1e8904e67ec8ce70106404c0f18a6481d7008c5d380c903660d84233801b053201e4075873d099a47d476c40eb88ce006c03c80bd156a0f3c5e282df166a06cc01781bd088a47d482b9023269e406caa083f1149e0e3c8058fe51482218409c8ffa819302f416f8b3506c211e4233801b172e1f0c06482e5156a1bec03c84cf01d61e440de86b90c1906f6202840716a6) (ReplayFast.packedGroup 6 0x21d40d9831b06c209242c681b900520e44081879701c62bd41058ba481c70e4443a836106ae211407183bf273a486c9e585b703d6082c52d943d16f107ae525943d15cd038e07182548207080c205840510b6196412a820b0fea2eb2014c0bd0202092417080e110ea06cc18d858d03720d8408180288373102c20483210b521ebc1388797257d00a605e8875036617242c6831b06c2119c7ac85f710b62f040148271105a1c1c8dd938f20da02f442d80291d7221d40d980c323f60e443fb410385c20924353877f1eb217dc42d8271232e20b2070c10105c202f422c81eb047a1a9c1ab877f04ce0af408180bd02020b84202845903d608f413380e104e20af43bf840b04060e44a9282e104322e841058af081c3040411e877f017a0b84202845903d6099c15e97011362266c353840b01c2133c3a786e10372080ca8981eb017a040411e86a705c2116413382bd0efe0384267824906ae4064380840b080e1b0c340822d14c506e617086a70efe16ea070c101047a1dfc05e82e1080a11640f58267057a5c044d8899b11c626a448583570d4e09242058b9d058e0b3417a80e1171e08c4383824d04121d2a070c40b0812101c3d780e1167e1ddc3d38ac90f9e06e217ac47908de1c0438b874d0d5e1e9a166c40b0812101c9b986c30eee1f3c3ef913516162b241d894cd167d0b1e080823d017a0b8422c81eb04ce0af44048360857b211442e8b9c84cf1dfc353824910d6147442d83610f2e1e6c2fb885d17162bac1058f5920f60d0211ec1eb02020b8422c8249017a2e4c267823d0a3a216c3cb879b0bee16a45d28af504163d648b2907b05d508f60f58b93099e04041708459049202f420584091782212c1b0823d0f5e09c4341826704ca23bc36542718816101c014867884cf0404170845903d62e4c5e0884b06c202f412484cf047a1ebc402840b08121a0c3578ba504ca1ddc3cd85f715ea082c8bb86e91561099620584070f9e1f7c0dc8b0f159e0ec44e8423d9782101422c80bd08f2119c205846f0e2e0c845d8870723663ac48f991cb100a1b2436191f7088a1e5c061865b271e41620f5c10105c2116405e87ab10e61e3c2c6836110b607ac11e84cf08de11e438b810105c211647d687250b723eaa11ec46f08f20b8422c878f10b621cc2c681eb0e2e1eac20584090eee1f7c3e78b9d171e2c2c38382f5047a1ae43d38fac847b2e3c2c682490d8a2e2c2a087890c1e134c5ba41eb83660d84271840713e61acc4f7884b135e2d02080c0bd08f2119c00d802308de040441d81b304ce0d8c11e897703d60b0c1728ba7063601e438e871b242e4e74344898c83d725dc1b181b3017a11e423b8467004611bc01683ff07260e2409981eb046e075496e936d031a0af434780110052146438b41eb817a0d8c23784792812102c203871d0e361f6411d81bb0d6207ac132423d907602f428e8611047a0b3418a875b061220ec11e82cd108e11bc0118299248e1ecc05e851d0eea0b1c849903b0f7646241c4808300e209c452681db14390b363d98611017a1474172877507121d6c1848f7104e2211458a423d8c2202f428e84e308ce006c19282e500f20b341c4823d0f562ec45e08acf161e1c341388e84847b0b940d982c30636184428e823c86131c2c18442cd83662ac416786bf0d760b3211ec4770816006c204802d07220fc41c994a901b604cc2df8a15143a28e4522823d14210c963c9831587764ac211ec707046608f2166caab081e2a7a133c10104ce2a541668a81017a2174546878f10b61164161884702a50b362378023017a099c54a921b01160efc080883b273a17fc4ac4267820220ec0d980bd080e212c5408845151a163429e855314fa29dc266840f1f2e2a1421586ad1511040605e836110ea099c0808a810d06133c4358a9508f211bc166871715121c1c7d642cd86c221d45408873151a165c4d8899b099e21ac54a840b080e0b34161874d0e021c2c59f8a6c859b0d8443a8a81099e21ac54a840b080e0b3459f8a6d064a1c2c8d942cd86c221d45408873151a165c4d8899b099e1c0434c874c820302f41b0840b0812040416687af108e0b7e0a989fa859b0d841fa80bd06c221ac23784790e2e04044ac802308de1a82080c4670036008c23783fd0201099e1b083f304cd0406172810084cf02f41b0887310d60b341fd83e901d6101c20580290cf20d8416f81e304ce0c548d7961b23e10c56acf95a52371099e05e86e104ce10644024267867e3a4475582670146495471c42df817a102c20287970ca60c540a9880505be388c7218e2d012e3a3216fc02308de4ac492342cd880e102c05e886b005219e44398405059a078c3cb880d0ca50b3605e84051b520b344068010859b468445c91c684330d5c11886950432094a06fc0a51e71032600882ba817b1af416f80bd01921d4c44187c501be0b323a9c6bd05be02f406484670036182403c871e8e471e4479b46bd88ce11e437d86bd108e0324375c3f5076e06ca35ec0c9108e02f438f434197260d0456440bd817a0b8434cc2db14d51a5e57a820715610f661ec81cb14791a167bb84471ef10fe601c92fc864b0b841688a6c86431ad454486a717610c5620584050cb2495432942cd8f4e3de215dcfab038f027477b402988f2006c014802308de00b4203896307f2)))) (q (q (ReplayFast.packedGroup 6 0x101c58e8b21163213342078f97165210ac4f98b2c817702f403b887101c603843cd811d025602ec0d283531076041c1d5810507a9047632f840b080a1a0c35a81e304361962082c927135a02ec08281a4820f038405d81a506a601dc05e886910760b8c083811d136a27641ed81cb072a291208ec1a501c61a3408e4107817a038405d807710d20e2c0f740e1834a038c05d8077017a21a441d80e115fa1a341719321136a27644ce8b15071a281452240e1817a01dc083802902aa0b0c237847910d2038c32f871701c21d92083c0bb0756041c0e281a501760eac1a980e310761a3452b41c5817606941a980e300ee02f4434883b15b21a340e281cd0ea21edc4da89d907b6072c1c68a18838b0d4c4e789d3135a27643db83db0efe0744571854b13c1041e05d83ab034a038c32f8077017a21c441d87d70392071408341c986a6102c202899d14ae249c34181e309a21e5c32c82030f4907161a989cf13a626b44ec899d07b6074434689e10f6e152c10441a5817601dc05e8871034a21a45e080e30e0e0b8c57a8347075620ec23c84670816101455883d5124e248c268890b167a207c5d287510f2e0c1c10190a90cb5069603b80bd10d221c45e080e30e0e02ec171883b034a0e2c58741a587561f5c40f89d313b20e541ec40e3817601dc05e886910e220ec205840701c62f045d882e3075609c434181c50f9e1f7c1328b0f099a2d3c35b8a8d069e06941ea41c580ee02f443880e317621ebc2058409038a2bd417c879b0eed071603b80bd10e2038c5d887af01760b8c4348bc11076102c20481c5161e0bec4fd41c58756102c203899d0fae0696491890b297a207cb558ace81c7038c09587af017a102c204845913f504ae17180ba823b02ec082c3530239038e07180bb06a601dc05e886910762ee417183ab020a2bc409581a507b504ae0e583951471047641d87bc820b0d4c52b40e380ee02f443486830d4a09c41e740bb817a01dc434802910762ce44388b310176071417c82fb15ba2c041a6878101c6273c4d697010f6e1a0c346889681c71f5c1d8840b080e44d440f81c9158102ee0148077017a21a459c847908de1ebca048b2d0e0e387203bc0bd0176038c1b087fb100e04140148077164a102c202801b0812255c26787771d2a0c6c16181530022290c72380991cbd038e41d81b3020a038c756873f0635041605d8817017901de095883b036601dc1e8831b01c501de03b812b01c602ec0b58e5e80ef04ac41d81b308ce006c03b8105023a0c6a082c0bd017600a4095810513d904ae1b080bb101e02f205dc467003601e405d40e1846e04aa05dc0e1058600a405e840b0812116407180bb06c1073657e81078816101c89a881f157a1c043838b3f15e1038e01480bd039a038c08340e183d60382104c77f15c507be1d583a5162907ae01481eb020f18c40838b2483d720ec01480bd08f2119c3c781eb141218bc0e641eb8052055405e878f00521014277885b039b1e144298b2481c300a405e840b081203841b041c98e021c1c59f8b2c838b102c20489fa820f217459841058f561eb422d40e182a602ee4ab89fa805300a4011846f2a12119c00d810700ee0f844c6402981c2119c00d810700ee02f423b840b081200b41c48133005202ec1ff832f064e072408294a90b7e284205dc02901c2119c00d810700ee02f42058409054e0b7a014c1c5017a00a40838467003601dc070839101761e64202802d01a6102428a88170dd502ee016801b01a628a455180bb00e23f7c7138fe11c4a0a1441e8fea8393006c0168b02838b0384233801b020e01dc011846f1b6904161c8832f06c620f4aa081ee81c30fcc0704101931a3b1c0468f5a81c303841b081c90202212c4228b9282030724070810106c215442a6884b020e28c44fa87a7038a04120e4c0e1058606cc18d80bd02021e6442d8107173a291426781cd020b0fc479e410181c20b0c0d9831b06c200a405e8b61109621745b88b6901c71e3c42d40e1858606cc18d84670036041c03b8029017a102c204802d01c603845b88a290f5a21841c880db07e20862070c107017a101420480e081c70b0c0d9831b06c2119c00d810700ee00a405e847708161024016884507220e241f8813301c652a408085490aae28a406c85be820328f447f85be81c7211440d8467003601dc23c846f0f5e1eaca04882d147a1dd438380711c7d03862d087990a2a0e4447f40c1812e3b7a014c10109c602f4233801b005a0b84070802901c6155c2a9853d07220364060810700ee041405d8f051e163b0405083f11dfd0416124802f0036008c01689ab145a286451189d70d5a0d243768104820f0e4c05e40c1817a04040708875036600a434180e30aae154c06082e1049e2394948853d13c22b9c1aa8107038a0e4c50c40c185c2093c47092d706921e34081830b13d6030427584cd13ae16947d241038412264a071c101017a038443a80290d060b840d9831b01c6040c0e481eb15e90866a5485be83d70d2417081eb04132414471824e83d71e3418341c9872202f2081c0bd0202038443a80290d060d841ab884502060e4443a8afd077e4e7490d93cb0b6e07aa081c0bd01c2040417080290d0621d40d9831b0392038e43a836107221a5c071879710b6095410387748053040417080bd01c2) (q (ReplayFast.packedGroup 6 0x26121ebc06b09860f5a2cbc2b30f711466089851887af126416181810096097c324937307ad120e22a84828a2701b428944818c061202289c0ad0586060402583130a26586431e93bc8b13050c06645658db2285a162c1f3058a07da2abc1132b65155618981632809144e541900f2a8d0c268ef851309fe4a1c24d864f061115463fd92e08a9b127ca8c4545905627f22a0c42f0a8e477a29ec5070a7720ac2c44353893e0d4a28ec4870bc2597a28cc5092bb11436213926e89df1214243904089a7115421741d3827a15b40e944d18c124d9a240c80f139511e648485b288ef043c0c793fe884b181c212446f88aa1592233c1132a1d116e77a8d891f750f9e1f385fd068110ae18780d8884b1904161845907fa495c905895726c9106615981e312910ca624c84c300d6107c210850d0c6a0ca2205c5172c61102640783f523f9101e24d86411bd649cc20e44058a0e22221fdc14f21f50fa677b86411de90f6e298907687b3121c2428f8a87af2c145c08649065210921eacf2d1dc20c8408f8f2e879f181448a43bb8db6244a1d8c5ef03550eae0b394e087533bc408f8fb506423eda1d3d6770bda0fd47c243a38d9a093a1c6c14f24ed05b60b6907e86eb12fc1ba438b888e3baa07ec57f01f90dd62be86dd04310d861e1834286af0afcacd43558ec2140c4ef43178986127c36a82cd281250c418b43538daa48221a7cedf023e3c121a6d3810b550d1e250881702e627321a0c4bf2816286a19fcef7023e3f22192c4bf04a20c6a190c4a303a2492a18dc4bf281248c410c4317902e1bd218ac801273d0c2e090898c861325fc37e43078f5e1eac363401b8036151217dc01b11a50bd600d831685e7006c86d42df803617ea16dc01b0aa903de00d80f681cf006c07342cd803648da163c01b21690af600d92ee854f006c1ba427180364b9a133c01b24c5099600d871084ab006ca3c425180361f6a127c01b2735093600d92828463006c909421980361202018c01b0061069600d86fd0fb606920d5c219046207042148ded0356263415984c31426144417582ed0cca0fac135423da2b64562119c0b3290506ae0d58886846307047624225a40a53fc49686910b6908667f881c19e7649340e08f3927d2111c20184ab00c63cfc10c8f451e6a4cfc77f86d106f23c640ad90fb246a3cca10cd33f1dfe3cfc223840309464a640ad8f1906f207bc36690a92ad107060e08ee2841b0704105cee3013a3cda104d5ab28521fec50b85ac83df111cafd41c589d616620e0c1c127d23cfa0e0c1c103562e9c0098b7d02ee10a499f924d03a201d477f8f39254e056c0e241c1a49a006c0f784291e6e37b479d8f39090a004422384a324aa48dc7998f35007e4d147a181c1253204dc79f85670daa37b421487d30bc255a41288f40840f15a42f0859a83df3cdc39a8f468343098c0d041c180361b542519237098601a497781c1119e19a4ada920b2d8a25120f5c15b1e31078e3d7966083a32e9c00984c30a2201e42359408839b21ac9ce41cba5e602420e4d47128d2097c15995c6838b2b1478c41c180361b54261806b093e17d491041b9aace047452741b38aca04242b141abadda3d1a0d2c225044607fc3d0877682ab006c0568049006104ae3898a58823b08ec3588b6482131e74570410782e641fa082c40f0185040e42f810881d7006c561969f106903966638b651991038e01a84fb00e503860d4809081ab025c84640cf81b6153c06940bf8f620f5a05ec2370e3502eea3e8f4480ef402482c8005209100be7d384471f3500b63c385dd282a1fba014c15b29c1008e7cf84471f55006e011801b0d0602ec0d98361005202f420584070e8a19fc18d885b03721e5c067402380361a0c05d81b300ee02f43c785530ec6240442d85c901d609c43488b4a803702ec0d98077005200b400d8b290046152458e840f1081008e01480e100362b74179802d165202ec0d9836100ee02f423c846f0cfe2cc43ec921b0f460d340718a51163a103c58c853b164203940d585b727660b7441a89a907460f241d38985255a2b0435b822f14e5006e01680e1017606cc1b08077017a217c171831b017e1f6490d885b01c61e3c5b48af5174a298420782f3068e07041d48b4f0a762dfc3d480e501aa040c5d8811d159e006c011820d1561006e017801b0451008e05e80bb03660c6c42d878f174a103c237802300ee486c045810503e2041a08ec2330e122eea083cba5017a1f6405d846700360f244198079156248bc374901e820b02f403b921b017606cc18d885b0f1e298423780230116421c8958083159e0f2446041038816101c3c540d581760d8442f80bd00ee038401680bf243606cc171831b10b61e3c5308ba515ea11bc011808b0052102c20385f7151a082c7ac86c3241e2b3c1778083210d02fe05d8361109a06cc03b80290cfe152406a402d81c202ec0d9836100ee00a405e847908de101c3cb81050636216c33f85490aae27cc5048717005a213457e8b7114062a540818207157100b600d802d01b22ce456e8b1d13ce2cb405f87071e29041601482e305b62a6a071c0bb00ee02f423c84670df2510a070c0bd0f360be442d80bb03660d8403b8029080e19fc2a4853d0aa6038442689ef170e2d6c4f984cd177210ac7cb40e180ee02ec2a481b30052) (ReplayFast.packedGroup 6 0xf6409f80a30e8e3b5a09fd30709861b54035924f0ace100c09f4411902e250209fcf1f1d963d847a6813f0152122c143868887b30e2c983815306a6284c9dd84c30daa164c0c38151011e022c14c801f025a0dc41f483d90146376a1f4c1870116004c24d916f0b420fb421097050a9e3d2a1eccecb1ef63d847a682871ff207eca6243bd81463d321d4cddb014637e21c5c0f306a71a0400d84270daa0b0c1f492a707164c74a5783f127c6058c1e9829905620ab4124826b27ca0d740f680d709fe0e841cb817709c620041c1954500660ea41a98f89283a0c0c9a543a9884e4a9c1ec848b05490e2e983801b084e0fa495382c30daa52bc1f893e307a60a6415882ad049209ac9f2835d09fe0e2c31082a508223e240f886291ea50a9604b8ee5077a3b9c1528eea8717109c9538ec707b20d4c1c59055207e0ea4181920502a224b40f688a72c7913fe1f8945d101a54d4224d5392b110fa616184590036126c92683e922da18e41f893e302c60c541e982ad04d64f94197835d201e035a1f4d24d09361b54a5783f121520f4c91782490c3e0fa476884118ca63d4c7b38f0b1f4a0a1c0fd921f1ff10fe60bf90f487d31b841fc809707d21d0c77d43f980360f6676b83d58e863b721a9cfd721164254851835321110ea67fd903f20a2112418196768717439486490d71fca43441a9c44906690c2e314849107f10b46406891a8383126c1a9950b0ea9006e00d92550c86070418582768383006c32192550daa0704261957f2776284ca04815322de0836130953c83bf028c76641c1803649542868683277e4ad41688eee8037143421386d50dc2006c1618459041a0e2c034832109464f44333922f00f6010431f8633063652bcb50815b03be07042f48eeb1dbe0ea40f783d483bf006c1c582c308b20c840ef438b841a006c18bc98d05660b0c22c81e30a21083698386d500360b0c22c86590a1a1a0c106866705a30e2c140cebf03e23baa106c6d500360b0c22c865903bf1434777401b8a1a109c0ef827725324f4492d84e702b6011400d820d014a3dec2f78f051e3e07bc7ba401b84ee3bbc7858fa500363e2213bd60f1fe21c7c0528ed083bf077c98e81df24fa109c36a93bf02a6130c9dd8a13062e50245c8916f061e0fb40b180d71e9607b40fb84e30326177c2df828104ee3c7c7658f7b1eea0f64342868684ef028c7638ec91da63b0c2b68276850337ac92784ff1002161213bc487050207ec051926f1d9a00fca3784110fd224d41cd888f06e20b4413b45bf8bbe16fc8b29031221646ac8c18037092a15b40a194628b7f177c7688f531e4a3e942df8037092a15b40a193f083bf4c1c0ef86d5277e054c26193bb1426502434b916e8d333c140518ec08d2f0fb408b8f4a8d2b3b447d287571f11077e98386810daa130ca048a132776100c0a9831722de1a5434b8f0503be3b2c2458f1f1ec23d347bd80a9050e15b4344c68926e11a5e36a80a31d8e3b047618ed300760fb42648ecd1bd620343a48edc8993121c22384c88d2b3de434084c302a60c5c2018f0b1da21a4603086530b7e3d4c7928f671f4a3fe40fd80a9092a15b444e88850d134bc44494681a60e4efa2fac2832ad5164e24f857905991436286925500fa4efcb20898c8a1b109c2c9809b03564c1c2fa8593084e026c0d580970dc2385c28693e302a255d46ed86888a1b17d42c98427013606ac04b86e11c2e014425886d5295e0fc49f18ed30cce55d46ed8ec71d860a6415882ad090e15b4766850d068600fcb3b8ec102c62e440fb81ed0bbe05dc0c780850d023b522fac593084e026c0d593072502164e36a85f50cf20b0ca5784590cce1a4403484a324b64a64917939f1e1604dc0ad863f0c660c947d2911b0b263e22348c5f50cff01f44c645f5a60e19fc7a985f51da11a0645488ab115a226449e8971082610c42e2861f0cbe206c8c087168beb4c1c36a94af07e24f8c3338f890d0217d478581632aea0b0c22c8f251f4a38247b381430c560a1c47e964f17fe3ebc2ef8859247d1a06aba93e307e2054434046898c5652342c194528d030ab415882c308b23824315937b2a2d17d61818ed100a2100c27d85f51e4919fe983927a8cf33de404c8f3c8ceb5bec8d542059162081232dcfa51e7a051c7854659898650244a44653806e00d486446318ace12fc10c462f86ea13b4917461d82fa4ae2308cf531c0a382424f86d5059a15d42bb9483286d183e32185fb8aaa00acab3431b86ea0c6a2c9c4eb273e48bc3f4861f0b2517de2f1905a80371b54261940909460b34275848d1c0a3c9479e80a926023e9c00d857b09da1be22fac0a926e23d9a2eec6d521524e7c7d787e914fd172678585c903fe15a48a545c9a64e3e9a070c4c305664d2436a940909360b345fd806b10da168419b811d16ca2b0c19e832b200e03820dcd56d037116fe146828322bd16eea9a96b50b0a1d8432c45b9804e4e7a2dac0af015a16122d9d6b5043116b6434939c8b531c6c4c282b88b4b0cdc56145a180da4c3c10c424b9f523de41258f5286673ea47bc8f891f4a3d9c8aa8f5283ff13ac224848d27ba47fa0d2c06b0daa130c92791df09ae012c327849b0dfa0694128875d0fd607fc2834327864e0ccc13687688b370b3400d853e83ff07fc30e867516e608a219bc33716ca))) (q (ReplayFast.packedGroup 6 0x3c2c053804902c65432152c0e102223de4a33961e84d70a1c146918281af038406b8f888223038476884bb0daa5024161845901ae038401b8f8927d604441918fa68223126c7d2849502223c940a18073114248f42ee411185861164227849b09761b54a04806d0b42493c37a8421083a004c3cc843f0ce648aa06bc69301c23b440708fa91f4a035c7bc93bf2c3e2a640c38f6708623c9206bc0e11f5218a47d2840d293626349f5869502223c2c222811301ae53949bb84e31e4a050c44f40d781c2526c4c681130ab2382470284bb07e2058ca8783d303da09ac1ae894b01ae2a0c28584f92c8a59fa088c6290cee24d446d898d007e0fc41e98f6704921f42070c693003603847a88ec7077a3b1ca4d966c81c30384156811105490a0625d8280854b1c04051809706fe0164778428185660b345bb85cf2691044608893bf055a025c1408111055a03841528eeb0dc2385c227850c854b0b0c341848b081a11343a18efb054a0924445428182224efc08882ad01c2025c25d86d528121b8470b8ef5248a5a1c33682b1050211145539407258248049544111855a00dc24580e109761b8470b805911b20f542f085692936028c38f8a13153254248b78177030e3d8478f82870286224c0398699114204440b1830f247a378c06b44ff81463dfa1eac2ad01c2526c1ea80a328c21c7a1eac0a31ef90b460b19610855b038415682d129ea3b5a168c0e1055a01645d387471d950ab615693be80b74c6402d84fe855b03841568ed5131a0b44a7b8ed685a31d0c1688edc8647517c2278013003a0c8a156c0e107aa0ab227fd2c124021f2c9c342ad931a16dc25d86d528121b841568ed7141a19b4158894509fe20ec9ce89b307e21bdc1e9839d0732058ca5844ff9dae385cb458edc855b1a0c3a18edd131e222c1c582ad04d60d7427f450dad0e126c25d86d528120c54917930d0c72192c27b85910b790f5607096871dae0f5424d95bc81c3006c7cc85850a1a03842c94407a49e159c20345938036028c7bb40e1803603847cd93530615038636a86e11c2e006c0708f9d0cb20c2e05081aa81c315a42f082b309861b8470b801b0d063d9414380e11f0e506c18580a10286023c0d581870199038600d86d50936038437a916d0fd207a4784458580363b3a2a4c2c3277d143600d844ba4e23b3a218c14303f648a21f4c69b01150f9625383d98bc225d219ac48d06690db629c8b8886a7026c0d543359f9e259c0e24333abda0d0a134c74706d904fe09f8ea081ab035454e91a681ab03547ea809d205d035605180d4834b129c255909a827f38cc04b8e4480371b5409f81a50986006c92a827705860acc22c8255a812199200dc13f0036095419a827704d2139c21392a7066509a61348335834a284c26186d505860acc5d384592812023c9a4805507960d0c1f582ec84ab04fc00d84270356029412a82771efe1d0cb508f8484d304fc926827684ab04fc21381ab01421b8470b84a5034a284c261801b0daa2fec5d3832128123b1c32f8b650cfa013c76b8771089610c449d889904aa3b34242920484ab126cb0641ff8cf23bba0d2c6d5295e04fc4c684a3273e1fa436a807b026e006c9e88045008206940348427254e3e947858fa91f1207fc31885c8834b128c21381ab01364f44020804500f63b7c77584e702b63bc477085ef03dd04fe09f820304d209543088255098604fc92a80f302a6284c9dd81c122de0cb4134801b084e0f641f6830d034a4a9c1a982e39ece3e247d28f0b0bea3de20d2c13f24aa095407981c102a6006c0d242558daa52bc09f925504d24efc95a8f890716006c21392a707b21884a2d93e3132a0ea415683f1058611647048fa51f5e18ac12a82e31e1509560a5967704aa3c9419a8fa687b304fc92a82691da10ea61f8945d101a086ca90834487170ac41f282ec84d3006c1c5813f04d203cc0518f7f09861b8470b8a13277649540e0916f084e0fb4186834506d90e2e00d813f24aa09a40798ed709861b8470b8a13277607048b7842707da0c341a283d486a7058caaa938b2cad0d1636a945d101a146c1d08399104654da134c6d5295e04fc92a93bf256a1b8470b8269012e377c7788eeb28b60fc49f1862b05620ab41a282e31dbd0d1601c86e309923bcc77083358162540a134c01b027e49549df93e3055a0ac41f8945b256a49543708e171bb63b3476b8ed30c5609a476082e3808e0c4c0b18b91280509a601e84c91d8605443a1948d1dba2034ac342558bc615a4113c4eb007a089a09fc01b084e0d4c26193bb14260e2c09f930704d24a9c22b8153038245bc1f68255049632fc171919f206245948d783352305095600d813f084e4a9c983825501463b2476b8ec7068a3b3212ac38b260e109c00d835309864eec509813f04d2054c0e0916f04aa1a6495386971eea0ea47a6425587da058c5c8825487533b2c27d8f7f1ec20dbe143830a868b12149a2413f87160d4c50993bb0986006c983813f02c609a40a981c122de2e441f68255861e0dbc0fb854901ad07061d48e08827f4c1c09f8ed1027e0d4c26186d500d6493c983801b07164eec50981531c120fa48b783451ef23c2c1f6824b04d206c420186e109f61a442ba8577102e05ac0e0930d17ea2f9412a8bef0f06168c5fb413f87164c1c1a9801b0d32) (q (ReplayFast.packedGroup 6 0x4e405b80e70abd02f613b80bd10fe270443d40bd933e03da055c0d70dee0ebc016c4bb0daa128c0558153005a16fc3f580bd07320dac07b89b323da09da07bc87b049a03ba016c4a3015609dc25180ab02a612ec36a9409005a0f841f685bc805b035c2e486f70c9a11a4b488399005a03dc211860910fe220c1da928a81ef126c01683990156006425189b301de09342a983991366111406d80b501df3e14076c31f1f5d02d64db82e1016a0b8c81840b58e8613e2016c3a102a20e6405584a3005a22542dd887e805b156406b83a102a20e64251801901561bdc25d86d52812126c4d9871d078200b4863876d070500b61cc83c1074200b4a4082b8805b0e641e089b302a61bdc10186e126f6157429194830f9e02d401680db9f820b8c1df402d9afe36946af95cb005902d607480b501b503a616c8fae81b703a44db40b590c6159c2c240ab81ae1bdc25d86d528120064251846d05861164055825d01b607341149289258202d405980ef02ea520c045839f07421f940ea40db81ae02ac12b825d0dee085410e82c308b2187c25d86d52812006424d84a308da03cc1f89589026e0544067871d0c560b7c06980e703ea57242ef8553049a3ee4188911b21d60cd48e640cf87e20e641e287e5019d034e25d82b10c564b0407b843c81571bdc25d86d50032126c25182130156431c3b680cf05e20fcc347897a819f0fc422440ab81ae172425d82130586116437b864d0daa502400c84a32d2202ac4ca82f107d60fcc306860b01a6033c1cf89b312f5034e25d94090586116406995ed2b76157a069c4bb281203d421a9606819f05d41c3963e8157156425d80d704260b0c22c86d52812516c023d2c114d20d0a00cc0d7008e11a4b4884bb0daa502400c881310021bccab3959700561ddc29195ac8033034c0b184a304ee036c06b86f709761b54a0480d302c611b423480cf0626011c16181cd08b202ac81082292592293c178801900420e1c1f583bd0a6a0d0c3f389c301f21c4c33281a681b7128c06981630dee09dc2ac80d709761b54a04846d0586073422c80ab0452293c010843d05e20fac0d2834301da443a069c0d70626036c1cf846d08d2033c023969109761b5437b80d30c9a258c81080af2515036e06b831309761bcc12340d389761b54a0480d7062655341d080d30b7e036a069c0d706260e841cf83b92a9a034c05583eb01fe069c19140cf8626011c25d95b3015a055c5d7954707864084067954b23f214e448681a5166e512c0d642fb8c9a5a4425d86d5063611f417d948281b7172402380db019e50142ac925d044200841b642fb8a5a175206cc0d7008e12ec36a94090c9a5a4437982fb064a09442da83bd01b1172600b95808b7f1fac1b180bc84d701b413541d583aa1c722dec4ff277d06962ac81a48b7752049df45a3802e198a2cfd1c30061164e25d83c725f51616431884b1b1d159e41f88571b0d0b6616c8fc681d70f2c075450d8f625582285c4bb11b2167a187c30f294d13fe509916e89ab064c9df43d589761c4c1ea84d5088513e627f8ed689df220c411920c817b1d7405e826c878f0f2c1e3871c8863151c21e40bda42e02f21eac799257d076e0ed82f0877f41442fb9052839b12ec0e643bd89f2520a1d7c21b05e10c8624584ee81a7011c16184590156034c067855917210c467378edc848f011c33183208157011c00f802b01564a241108311068618ac123432386864b0429592c901f10c860239405277a036c29c80cf08790ba611482f085b311347ca424d9b160ebc34e88511b1908a612e92c1046102d636a9409002e00ac05880b5044208a4a41825d251218ac16c42138562084a11ed49b1319084e9a483bf05d107361589349077e0bb20d2d52f25822e2207fc2b316ee12ec9a483cb01ae03fc079806b0daa50241618459034a20ac0e595952bc6520a0d2c047079606a417991f9042e084c37b81cd05d105862f4823c81af058400d8f9701ae139c06b806909464a6c12696a129ee0692126c4bb02c2035c126924d1f1109360b080d724b63c2c7d48fa51ea6123431484eb1f9e24cc91e80d724b605847d284a300d21b54983865b04990c5e05b803082c3035c2738160861f14d422142c790261bf20b0c6e11c2e035c251801b24b65a840b082c7061e0c5c7cc8f091f463c8c2f6924d254e57ec7c3431781ae1b8470b816127a2004c25186d500d212fc10c939f10260c9433985cd28590c3e25186d500d212fc10c857b281218ba0b0c6e11c2e035c00d9307061e05840d583212b710c3e06b929902b64934b5084a300d21b5494d81a50b761be20d2c4bb0daa19b4b414161894606947cc8eed1f36121c031809b0ad217840d5924d253205847c381370ee63c22105c723014a082a156cf75089a3dfa152c195105e175a103c5ef2bbd0446243820681c312ec159828116ee4d241e5939c81af03847a980d701c2006c7cb40d7854a4efc08880e101ae38d425d86d50cda2614a04805a854b53d406b411181ae53d49df94f5022109ae915929a82230b0c22c84bb0daa19b44c294092d0e1a0c07083171f1207c42228aa72aea4b0206bc69301c23b4408893bf01ae126c01b811101c212ec02c88d9059a159c1358e051f4a3de424a82a51e4a050c039889d2446587c5098a992a1245bc0bb889327e6) (ReplayFast.packedGroup 6 0x3c6077939f094609dc06980d70036006407786d5273e5484a0484a301e20c34b4b80d481e3006437b86d52a420cdc1a240ef81a61b54a9094090dee4e7c25180ef01e20bc49c1898c81e3006408e8bfb131903be00c86d501ae034c9cf84a301e60ff4a9086f7066e0ea41e940e98f5a1f8c3bb84db09ae1582073d1dd209e025c84f40d381a61bda072c5312c01038627c91d881b7111421792a681a7035c92a801b0032034c06b864f1f3a036c22b86d501aa130c07085bf14260392070c0190daa548419b851b1366502400d80d301ae03541cc830d09fe09da06dc0d70c9a18344cf80190daa548428d89b30731034e06b92b500324a9c22b95210daa1bdc28d863b273e127c25182c30406034c0798bfb0c1602f408e89f30cfa33146d28da3045a1dec3538eae81a726cc12d82f104360e62012d04b03e246fa00cc0d70dc20064012837329ee12ec36a866d130a2514a048643248a5a449ce85ad0c2e21ac83d84ef04c208ac29789c2804b0064a3480d68033006436a9437004a12ec36a9408804b00643708373004a035c326969115f649f4701402581ae193424f969109761b54161939f08b21ffc5778afb2906285c0129248817b034c07880db2aca452a05ac61d20fa420200cc6d5003202f437c4019816a006406b80bd01d2038205ec4a3016a09dc05e85ff003102f636a80bd0df2039c074d25501ad039e06b80bd016a0064070c153277e23642cd40d98af6147a05ec4a3016a09dc06b80bd016a128c0a98019143e11a4b4884bb0dee204c40087770a5a036205ec4a3016a09dc06b8019016a128c0a980bd143e20aca41852d097611a406cc4d50ba902f623484bb0daa258cb7b871d225e0c1205ac0d700320b0c22c80bd016a17fc11e40bd89761b54a04806909464a6c1ba853f245d02d600c84bb0daa5024161845901ae5a4405a8315245e4e7c14094830c9a0bec296857b06360f1c2e98025003a13841ea898d07e2063c94482e6816b035c00c82c308b208f423484bb0daa5024b4880b50dee553c40988010eee14b4af685d5054a2e8a05ac4bb0daa5024b48864d0de602d41bb950307020b5a05ac4690976502405a89632dee174c1e3945b2a5d02d61f884bb105e20ac06783830eee086c1ce852d03b61752057c03d00723b02010c4bb0ab22434023401981ae49540578153003202f401095bd097602d402c80d90a860fa206cc8d909760fb4b4b40b5a77e02be01080d7003256f49cf80e107e20e4c94f898c8043006436a86f901ae0064ade9255004203bc06b864d004202d400c95bd0c1649540a980bd2d2212ec36a80af1002009ca04929b0eee137c9df80592902164c138953281a705842879150816b035c92a8019004202d4ade80ee817b035cb4886d500da560c94d850b0b02160c0a9922b29060b1a05ac0190daa1be401080d7003256f425d86d50c9e02f4057880105920c9ca0485b929064a6c26f902101a601642c9823104e254ac05a92c901b102d692a80b481b717ac2f19148816b036c05a40d381ae0b249e893be817b035c01080192b7a12ec222890d015e20041648327290616e494d84db09ae111407394950ab902be00c939e8043035c00c95bd2d2212ec36a82c3256a0c54917939f01c21164a0494830c9a0b2413580af0c160eac2918021004a11f401395ad01d203da010d69109761b54a04922f0c9a09ac18a9483273e56f494d968309be135c010843704620bc2010c4bb0daa5024a41852305922e2401080ff017a1c7415880d307060c341cb40ff872a079c11082cf0ac102be06b9255015d03c62f9915b0bce454a05ed39d1366078410940af81ae5a4425d86d528120b0c22c8019245e1934135831529064e7cade80e1256a02f407480f7015e12ec36a94090586116406b81cd05e203c4944847d0a5e56b207bc98d06223ee47c490eb2d82448a05ec0bd01ae0b0c22c84bb0daa502400c922f062a520c432929b09be03c625d86d528120b0c22c80d7039a0ba2073c4450ab502f600c922f2b7a2824178401981ae12ec36a801910021bcc40680bd07221a3c11189630e3a0d8c172826c817b006440684a30daa02f49ce8593039a4efa05ec4bb0daa0064a0486f31002204c251846901ae5a444b180bd02a61ddc073852301e21d743f58b73277a10f42a385a309c103c62348a4915a210c427040e7817a128c13b8019102612ec36a94091002035cb4884a3017a054c3bb86f308d2039c016822314922b441ca8523087a57dc27040e78032035c25180bd101a1bcca9e82cf1b0a03ba05ec6d5003212ec38e89632812203437988011026128c23480d72d220b0caa782b108b2295496083430eee14bc059843d09c2151c1598d8501570c447d7402d8fd61d741369217046e1c8200cc019094611a423680d72d2212ec36a94090dee193401682f9061a085c10f80ab070a257c16d92c1006202f407380f70b7a0ffa073c4bb28120fcc1f8860d0c161a3c3b681390abe03c49fe9606817b1b54a0489630fce08cc1a140ab81ae1bdc016821f042e0c3417c84bb0daa5024251846d015602f407b80e704ed03de411882929064b0401880b309ba0cca073c6d501ae128c00c86f7005a0c3410b821f015602f417c96911366267c1ce81510b7612eca0480e70b264efa073c46d258220d4018876d2386))))) (q (q (q (ReplayFast.packedGroup 6 0x4312109c7311f25083604d8ef88407051c0b041db893e205cab7815f06320a9a0e6c731039907560508ee2839b006c00c80a11e8d006e00d81cd1f4d06be3988fbe803706bc399801a8157446c2b791188037033c0e693071da202ac98380d703aa100422c81cd035e076c7bc8fa527c60abc15582992aea55fc1018e7f13b6006c1a142038ad2100425995111ea5076e3958eab03b5079eafc910083c355d4a3b41db8e5612cc41d8019016647948c993e3037215a414c95111eb107567c481cd8e6206ba0e4d4b9242107162228d0f0d0906be0aa8019035e4c1c0ddc0a31db506be00c81af1f5906e69f182af05560fc4178806b28b64a248b78055230254841188801046506be06780ab260e116400c80d7035e3e4c3a18f83260e00641f893e305e20aac15781b91c7e41b4aba920113b6006e8b780552a424604400801b09d906e617882491c3a3dc47e281fb050e55d4a3b916f1f4246042239616835f02ac00c8f8300321d0c7ae957f1f8902ae98380aa81ef05ac30280f681574efc98380aa82c315a407c415580323eb2055c0ab019f127c40b816b2b0e253a055c0cf1da2033c7d38fa5019e3e2420080d7107602ac00c85691ea63eb425993e3053254447b340cf819e00640b040cf80320552059c0b3019e06bc8d740aba4aa02aa0d7c73323e502ae05593be835b148c21d41a59bb6025c6ef40abac8202aa0bac151026105863988eda82ab025c3988ef8815702ac077c01901de3ea43958fac8233044c2fd40ef8e861cc47e240d78c420c0c190903e819f1cac3a291b281671d2413487312375017e2fe95e4804b148408c401b81664dec077401981ae009402f84c30daa0064370801b019e50240e4923b0c8609dc1069698827f12340e24139897e1512073c84301cd039603280e48233130408c411d8aee1542084cbc90611040e3d8810881ff01b40aa40f9891a1dca07bc45311f103ce01e86f081cf05c412240e588020de2070c45306cd03661448a7081ab114447a40bd80c60eca057c4950d0d024617981ae80bf006c00c802501ae48ec01640258dc2006c00c80cf01222034012402d88963e5a012c0d724aa035c95a80d70dc2006c00c80cf012200b403580af00be0092057c0190dc2006c0678091005a02bc06b8025804a02f4261858d0daa115c07085bf198d02be37980ae817b130c36a82b304a900b600d8019005a035202fc6d50c761934379831a805b096c012c0d724aa035c95a80250036006422b80d501c2035c370801b0032033c048805f005a02f425f86d52812331c675875d0fd608ec5b99389277a09dcb02871301b102f652a82cf2a79009601684bf0daa502406b86e100360064067802505662fec178823b05a609740e540258032006c073801901ae017c22b801b01b6009405e86e1019e0244167802d01ca17fc4c640e599d6361438982ec817b088c4cf8cc6805b035c92a80f900be00b424f922e805b1b8400d8019019e024405e80f3098603dc36a875d0fd64e7401683690032115c06b86e10036033c0488813059e1b5438b81bb03721dc407240f38036006406a80bd8dc2006c00c80cf012203dc167805f01ae0b0c06d845701fe03cc159860b017a35346d18d9f020635fa07fc01901ae036c00d80250036006407387431f2d03de07b80f9a56a035a07bc05f0036006407b8457198e3e7207bc05f0dc2006c00c80cf0122035ca9e8a5480bf1b8400d8019019e024406b86d50c76193c32686f300be12fc18d80f900d603dc167811d0e3608dc2d480db08ae2d34239802481ef1b54370801b0032033c04886f301ae18ec326805f063601ac07c83d281a726cc1e0871880bf035c00c86e10036033c048805f0de603dc057c6d509860b342d2851a80bf1b8400d8019019e024406b80db0c9e115c02f82f1059e047440b860b017a35fc6d08da30d1a217c8f0405f8dc2006c00c80cf0122017c1c5939c80bf017c2ef86e100360064067809110021a4c06b80d304ae047492a80f30de60b2436a851b0e3211c423a82b1027e039c9bd80db0c9e49540128257042a097437080cf2512520c16f80b303da54042aa81370e863e248ea911b015e1f4a02fc0d701a6095c10d86e1003600640678091059e03cc32784570daa03fc4d9939d072e555419c833702a2136402f8475046103fe06b82570032047410a825d0036193c92a80f308ae1b84067809105921b5428d871908ea0ac407f813f26f503fe35182df03e9034e06b925501e60f4a067ce171d3d024600c86d501a612fc04888270a365172048d39f01fe033c06986f70daa12fc4af94090032126c22b84a308d2035c326851b0c1a20aca4195e30a42024413b811983264d52048c4bf01e60acc5fd8b65067a0cac08c80910b96158a07fc0190946033c00d825b01a903e636a806909460c6a078c1ab2289033e06786f681b317fc89740cf81ae193431d80d3019e01ac00c84bf0daa502418d851b066e0364251882b01e209dc0c980ff04364db400f80f881ff033c36a80d701a612fca0480190a3620ac06c8337032603fc186969681ff172407cd50107060e62078c01917f6047417840cf8dee034c25f86d501e2035c00c801b0436146c9cf84a301aa033c4c640f7a4aa0352078d39f09460f4a077c52501f1034e07780d3273e128c07883f504ed) (q (ReplayFast.packedGroup 6 0x1224253907f026e06ac7bd95b90ad2100c39c8f7f08aa5164271911112c24ccc7b040cb893a032c22781b703b504560038661000e0214105919f002207fa042c0ed1332001c7c281ad035e001c7c280ed1eea0fd40b38f790bc215a40a98609094e116404294fb03e63d340bb9239125a251c2e2881b0e7250d47bf408587ea059c3048489055a50d48fe87d912420fd48fe87e90f8a02149c38f4d049200fc31681151ec1054e0a981ad83123dea0a9c60907ea255c0b38f7908b2054ca13922d2d321f0a0a9d4fb08023de42f0856907ea059c95286090912129c0a99435103607cc0bb85c512de2264998923922b9054e22b86572cba367a098d333125903b613b80071d9606bc07480071f0a03b40be8f8507ea1824b258f7b0d3215a42f0873909f247f43f4961503d103b61db8f7481d3001c7bc40df913a28fa064c44f1a1d00ee23284710ea9001e064803b000e037c01d80c91f11001e00380c9007606247ca40c980220aec3a080110576004406481fe81c318b4aeb933481933ebc00384091575001e01d80071f220324003c74100763e240088675002207fc0088eef01d203b402181af091e004420080071ecd021633684bb1702114c0dd87c501c206b42ac86c104c2191c0a94007896a018c2b486d1050a4cc414d891111524264447800715d202141b8817702fe5be40a78a25026103b60088eef035e12d42b48f531ece18b401f848f080203b2074c0e90076028c1db8ecc81d300ec1db8f888077080c0ec8203039200ec7e5844f28b2265c3ce8045093a01a407481c6823b114498585010b22140424c8603023a02fc47d4203807607240f2c0a31db1076601d80a5133206aa0e4c741007507060b189f6836f01ac227804b0842107c32880e88257220c09588808313181c0b583f5132100ee7d5803b157503a646c82fd01d105d6a25947b0a4627ea081c18906fa05d2074c4bd00b2512ca53952d0a6614e430980e90365032e02282fd020500ee0658a53019606bc4cc845528b2138c4cb861f24be582c01d40ed80ce1b4446e891080773d4c79e8fa51e16196c249803b22224ca44b440cb81da032a0a9c609121a1ddc0e4804681db11449df8aa51a1d032e13b80cb09e203b2065c45504ee06dc02586490bb6108427b8465277e054c07681c10f8a182410e81970d8209644ed916f011e032c43e812b286906de22a8277035e4efc0a980ed03821f1430481b709321404a398355083e2bcc31a8013022e2bec104969925c207640f2808914b250d20dbc0ed0382054c9df8f0b036e115410d84f704060876196811707b5086e0e08153277e06dc579811704075a647688f971f4a080c7d642138a0e2bca0e4c9e50391080e2b4849300c213a444e8ff88393209444041b7851e0a4480d41af9efa3e9c04e81c91f4e06bc4cc81b683b7265ca2c94a70c2642ca0e6c44f242211045ab94a683933e340088ef2837b114c87b41bb88a6043c2959076836f028c76a41af9f4e02947a0410380d2127425e845128b2265c02c843f0cd6512c08185390c8a19c45528b8501d3094429988790fc203a410c41a78c0622ba0bec80f128105ee36b86d9080905ce16181810c82231c22a87af0f561b020b7c1bb1f050556b378eda81f31cc43a1807700321b8470b8e1d118e3f1206bc56d01f102d624f8817295e561c1a6407780ee00640d78fa6815701dc7d38077039a3b5203bc01b00ee02ac06b8817118605cc3d580b481af02ac00d8276816b20ec197833b0f5a0ffc12640ab80ee086c109801b043a4fa42f58155103a02d439582c308b255bca5786d90dae055408f817b09661b3423f88172a42100405580d700c212440b7417b8a9a58740818a1728963a820b7c56f02f606da06bce57223a444c15384530dfd02d641d85eb02aa20743958155096602ac04994af08fe127c00c84f3102e5484161845921463924845967d03b6422405a81a7050e3202055d4af08fe205ca9082c308b238dc82a80e703b63f9488b8ffa80ef006c41d860b043617ac109801900ee02ac06b881d096605bc251925b09e62e6439991ab0406434a0b7c2130436006c03b8019015620ec30580d70e66583c81840d78bd600648f391b307a22b1c2b480191d62128c92d90e9028e4a4c19a89610c3e488c37b86f9262a204c890815b037a0e2461840aba33e1ccc8e54077803620ec305821b0bd6084c00c821d00ee128c92d84f302aa20742598b99253204dc0ad80ab01ae438488b911881af100424680f90ede42b44b795c280ef087400d883b0c16086c2f582130032035c84281550e5605f408f816f00ee414482a90230ad212cc20080670da6118c4b885c10a2e114ca25416f8e5617ac41d8f67003205bc8f291d5039234ec1439171053e170c870814518b905be3698061096610042b4846312e205bc2e2417d8bd605f48458093204505f6259840100ce1b4c10f90511fae15a40be81b6843f100401c821f0126428484496bb0292088614393d8843f024c85090a3029251a43f49658843b084c7c4421b8036084c79e4217ad7a20c43f18218842b139c13b4173a95e05cc9c088d08427084c0e6873109ce006476d420d841a3d1a109c01b039a00641098731094e179c10a84cd1db63edc9e8932700823c5210ad01522ae128c9e8807b2266010409b806702c2) (ReplayFast.packedGroup 6 0x4b6767830b1c0208a2041d24d08b205ec041844b099e263425284030032121c0968061012e3b8477b856d02860fc4773828b0da24ccc494889d12c2002c07194ad2b1a0dc476f80370fd25674772412d931a006475f8ec31db204b40f083f11d9217fcb2581971d82060c763412d80323b647618ebf034a263476a83f104ba043c18887ed036e3b0402481630a12044c0e09343230e06d40f6802b08ca02461e38090810705ec22c80830896025c4c6812d03663bca096c019012e3bdc4c684a50806121c2b48ee705164ccc44e8258816325849998ee681073b3c4c680830bda17841888fd31da9020e4c681e12c822634763808303663b52041cec903f6006476c82890da23afc03184ab131a07842018ddb090e15a49f793b7213225bc4478299010609f42e2837107e2054440d83cd05de480405881850259078600c825c82f705ec0f08155049a025c12d42558fd21fb41bd8310849b0784243802d012e3b842b6814304aa549c7738ee5048f0f8c14380372605078676d8aff2cf63b6a0bdc45902f606cc4c6417b931a13140aa802d034a100c0f08061012e3bcc2b48aed1dbe052c01a817b1dee4fec44e94ad1dcd05ee2f0840300da121c3968ef502f63b9c97f896083c306940aa872d1dae231c57f40ff81024934040824729360204123845901fe078211dced9001a3b120f0c1e1089e093207fc081048e0164aa4824708b2078495981e1040e03fc254823b089e09840068ec51e823bfc79a826d0ad200d4b4a94ac847712f446c844f2896148c11d426d8b0e188c0a58efe81ff016446c851301fe59a416a426b9daa02847a0426184f23b620f0c58728c251dca33921115320cb40bb8257016e145c0f08f151f7e0f9479741e1a8c2519c54c81770b0e51dc12b9211065a02dc28b84a903c21c9c7de8f2d07b23c4a0f0c58728c2078416a42578a120912123d24d048e116412b815500b60982134c09b1e85098613080972c663bda130cedb00b6097676c811b8e723b5a00ec11b0039095e00c8154848f4934123809704ba095c123425d82e6096e3938ef684b33fe45768ede84af025c12ac72d1de900263678008848f511c0b98afe80130a8c14481fb2132002486542139dee025c76c405d921a0172023ca99097a0164035804683c34844a3384bd00d607849e7870f04250916a3b811705a108ee24d805d2c19011e02383e8816f12f402c806b2896110c22893cf0cba1c3c3b896b5043202dc20b803084275ad4927405d8936192c1094047867a03d4221867b06ca16ca00ec01d089e12e4a2f85270bfe42c4486801300ba46f433d84210ed611a4b1b85d3032a20ccb29937b13f1007622884b928be149c2ff890d00ba00740ca90c3008d08a61f881871e965b549bd957b003e5412044c6d3217e547c14c83710112023c00f92c284274a1c2d0417b88aa05ec2034209889e512a00ec4b90bfe517c2939637002600744e491d283670fc42ff8114821f18241fe895708aa1f14a1a88291046082431a81b3021e4dec900866f2d1d08261fe9435104620a43e284550c12255cb7386c1021e19a41094197897e097c5c085db0682065c28385370a75046e25f811b089e24320dbc141036d040e08187fd101218f47f6922b0a0e148ca324103889e012caa78421004211a4081411b889e156425d85ff0a4e42c4152867326f614f4a72405b8976113c486866d0236261402d4203a9ee08ea040c48704060204254824504123d8c369824716de3c847b182290532522c0b380132ca201ea104c203010209147b18eeb0952121c36982a304123c841148247a60e3e42114c56d29f6059c99f8f4f1e0e07ec1448141045108260a7929904110916122811f1f0e091c10f944b08a61182126c21f2895091e122811f1f0e484414c80591e7255247c6824705423e42123c5691ec61b4c25484871ec6056c99f90fb1e0e3d3c0a381fb051208a65079098843f12f402c852b0a4e0fa2040c203090e11641148f931dd600642558f91048a087c790856d291653ec0b3933f00663d3c7838f63028202a436881fb0512283c85580812131087e22c820304523e4c12280191f2237f4116821e848b3bac04d8f38847712ec069823388a62432118c4bf031615fc519822d829e0fc403d82f1071611a4b2440d38cda12ec98c805b2d16007c15880d3130a1c6423d94568457525c98c42299f2600647c8873903a23e3a111c7c508a621ec205944a84073b34101848708b2028404b8f391bfa3d3c77583f104463e4c254822903c24f8c1788f871ec60a64157920108061b4c14381fb2c8642642b48f8c845307fc111cdfd003225247c8821f8e723e3a10ec6092c95080e49f8ecd08b2025c79c8dfd1dd64d447c98203043755fc104c7271f21080e22c8dfd1dd64d440ffc4611f2506fe054803d0ada04f419a8fcf20f206fc93240df8526574406f41db8bc615a43f681e883b34ccc0e4c89d2959071e9128ff8836f05fc87a896b022106be18e87992cc906b62b680a921ea2edc2ce80c5018e0f741a5891911764f120a9c43d2926167a070c03f01c104560c5815103e503b623d805f155d03a601b828d00e5032e201856927de24ec4b7842d0e0e1702042c0071f0203b4042811501d2032cb0587391119032e07481af022a03b404280071f0a054c065820a82a7))) (q (ReplayFast.packedGroup 6 0x84a01dc00300160354096803b03560564959403b8016000c06a812d08b207340848edb1f423f242018b0d1b123d747df80f91f8a021c78a8f7129d20a1c2458f2f09f602a45cf937102ee013c045874300763f3207cc42501f23f32084c0030016073406a812d08b2075408481fd082255f20fed67108b236247b78fbd010e3c4ca7486d30916100c796835b050e3d6c31b95f282133b646ed8501021107562088f9e839b03540968459091236243938edb1f423efc7b886d1051653a40e680871e290736797823901c504b64c6811d0822084a08ec72702a9046e04b8ef681ab035492680191f6a1164769809701423bc479f84190e723eca06ad24d1f6e1164769809701423bc479f80d51f6a046c3968fb282373834320957281ab1c9c7db400ba49a002a05fcf3f01363bc2005c00308b2002ca4d898d017e07f2005c459000607f4126811b0016035403584bd11b204b206ac1d501a9002e005811b81aa02fc4c681cd023a162c7e4873d1f9903566ed8ebf00d612f406a812d1db1035676d86e10476035408d424d80fa116400181fd131a116405fc499089e4c2c2808441002602fa110cebf04763b6a0fec22103fa526c77842219da6122c1108fb5049a3c340fe8ef11ed2028454c8f3f02ee064c0c38fb11e4e2e7c143869f1ea9093611092cd1f6908867db8ed30916088478680971de2003479f946128ce3ec47b48a9905963c9a110cfb703fa3bc400682571e7d07f604b8ed28393140424c92eb2ce623ea0dbcba70026284c20c85010c0a51245b28b0902d64e12087c10f036b1cf418841a182d60f3a0cdc5332895065e30180b481cf0fc40b5956f102e55d41d080e713a906162fc9454825b4c2c22784410a02164432596a2822347041cc41098932205c0b5847881ab1144a53866b097a01ac46c80d5276a126436f82511281002e280930b089e11043028591001502fe0b58605017e244c593961281ff470438a880d0739033640695c8816f1bf4a9d850d250d002e31c864b0a02126c05f93972619000e0058f75249a002c05b80191f023dd42438ecb019a3c7c2b68143277e09dc07f94612a863ddc14c8403094a3d8414586d12666426444e8003147d03fe00580b7003201cc7c040cd9d96018400c8f81090e161c9df84c304ee061c54c808b011e3ddc00f8299080612947b0950305161b447be856929da426444e8003147e2bb414b40b780163dd47c180b7008a4f4406640b780163e0c05b80cd8e4e3e0205bc00b1eea4efc76580611f0612a42438277016e13049b694610326550c62f804f1eee100c0668f1f0ada03fc34c803501523d841f188a5119a224413980e281ff3c7c2b694611eee100caa182991bf23d84a8881091e990336acd8a92816f002c7ba93bf1d963e0c25484871efa17842b480cd1e3e050c05b8f77080603fc34c8f610da64bfc1ad8961050e16647a684e323bd03fe0058f831eea014c06fc72d1efd02de2f082770b0e484454c8177031a4b3434c96c7016d03362b485e104ee121c2c3818715323ddc2018aed052e3d8497f89610e5a16647038f7e8113012c6658fed0a6a1082041c455162e1072040d54306ae2a4a039c73d0109002e04080ff249a020c2438459025a1294005801909860acc04781772aae06ac0508ed91d921b440398ec3027a2efc4b081d3131e171a039c0190142376c15984c3011e284c0cd81a100e3028412e400b825a020c005811f2565002e09684a50806020c243845907e201c404480cd1c3a3cbc2b680731f92002c7df954303260afc1578f712a524ccc14580df1e29002e79781430ada01841f884a50806121c0c28f5d1ee24ccc368828b113a2584494800b01c604441b88f150fd256720c2c1430ada12942018487006e0a4c51f889d26663dc2039ce1d00e606e47ae4073828638741f88403090e01ccaa1819326da0afc157804f1ee254a49b880a91e2901ce01b849b00c2121c7df8f71050e01cc44e94ed0d9a42a487e8fcd0e863f12066c08308b2065c6c480cd0e4e3ef2066c403019a012cabe845504be19248ba81fd060e553c21082af08ca45ba06fc89d01c5033624380cd01be1c9c7ad40df8286121c01b80df030a3dba06fc0370286037a066cf1b1e3a0334796803725fe07220cbc08300fa11640cb81730e5a116a0cbc3f102e6065c025842f0c9e477c2a0826f0a9e5174aa7859503ea276c0d9c7311c41065e2018487032e4bfc44e872d1e563d640a180372931065e3968f6c830b4bfc11040899db6022476c817b8e4e3b6a044cddb2cf101c622c817b00e238741144071830e0fc40a881f312fa5b547a58459030a052c038819701121cb4114854b0369065e7088f0f015a54145c84089830e121c2b4819707c623c40448df10451061622c818502a225f40d981b71c2208a20dbc18707e205440f985df0806121c2b4819725fe2584396859909c608a40dac5db1c2906ce0a8897d030e121c22c81b31ed63ef47ab828b006e50cc04441b3830e0fc40a881f30806121c0cb92ff12c208a43048e190d5238820cbcdf50451061611481730e5a38520bdcddb045104b604184591d9e04b418580191f3e106439c8f9c825b3b3c04184591f4204b4791830b010611640bd87271f3d05ee7008f650da606e40a184871ea200dc14380731146223c85f829927c5) (q (ReplayFast.packedGroup 6 0x3d6491a8f6c81833f0c3a180f91f9502be11581c480e70fc4a45816700f611942348073002653ec99f93e9260e06ec05780c101be1ce477a8fb31f763c44b8d8f2a81bf14341f88453087a10fc33881cd129a0bb2060c3f10bbe3f040fb81f32c5e263a057c485293651dc0de922d0e620082039c0130a4e17fc23b96370886174c0fb8195022e1d9c12182e680e312ac0e140219f723cc4b3b8f1680170fc4242840100e2111422684c70996002c302816b140207ccb27811728ee069462980f701fe043c06f8ed92c760c44010919b26f64b043389297087e14e459340219d7e58bc761941f0ade0f2c05789b91db5002e03884cb098e1134242840d080201cc0058c53009e037408780df1db23afc0318021018213acb8d8ec30406055436782550eb100862068071089a131c26580730016013c06f8ebf1db20374087856918a611141f884850802058c089964b03da13440bb83110042080c2ab81551d92002408040219d7e252c76180af1db612ec010866d056253aa057c0630d9e4944660404f98a623f4057400b881a01c422684c7099601cc22283f11cb617fc4d2964b009e030400580df1db23b5ca7b811c801710040848ed31d7e3b5c76184eb028229d4031800a82131004030809709f63bc477a8ee109d629d4005c00b0ada02a44b089650212081419a4073888a0fc4035946128ce01649088a9928ee066ca2594a7055605dc08b8517238601cc13187cb0cd646a4100804d006101ce09a8fb31e2225d4795407180e201cc3028a01022e51dc8fa8ed902a306240da40ff822e061429381952ca60d0c2a795ed28722d9cb04407380e2121403981a523ea3b643938edb01aa0c44b45825c81ab47d439e8ed880e70fc4a33819b037602340ea407180e205ac24f88172b121814b048a010b62153c852847126d6243490a407180320fc4038815128ce055472d80ff019a01ca038c3f1090a078c06a81e10032055403880738e5a01ca06ac01907e2121446c805928ee55ec0cd80d5037a07547e082f703fe13ec0fe41ff8e623ee20fed579044d078e1f8848528c217fcb2581e183aa025c7788ee12cee3b7a0eaced31d8659dc76041cda99254fa0e2c50d08a6480421f843d05ce19c449b952e8387129c77941bd9e5e3edcb608f1483773cb47da96c11e25066ea3b83f12c96070c0cd8244836f007c00993d482c31ce47a1415d840e128c0b0809b02ba3b7a0b0cee31e823bfc031816083430cfc7cf415d9dce3bcc033816082b35aec0a9c9612525053678c809b1dc104b622293f71f4104ae9fb898c8237030c13c410f9daa02347de4073881a07c40394109acda3b1a016c447005903060608ec081bf023408d40dd9da602347da40af81560c42038c3fd0c120bc4176823700e101ce0558edc8037006c03984a1015e3c7c0ae807a815f02bc7be856f094e006c03994ab1e9a000c56584e71e0a00447c08f611dd2032e0bf829c815f000c06580af00e6006c2fc8346819701cc2b9801b094224bc3aa8f810e7a3e12057c011041501ce0578f8100e6000c057801104163e047bd840d080211640658685055a132ca7b8e5b02123e0c78f8f052ba2258453a40cb800602bc008820b0036032c78f857f029e062c097801700e9032e00180af0022082c7bd848501963c141d395fa81973dec2b6801b000602bc0088ee909563e0424284012bc23d347b08131247102be00d80cb0032000c0e280dd1e0a02bc7be800300363dec98393271e6d037692d801a815f006c05780cba60e082a057c01b0006571478f93d1015e004c22289a50d0902be7bd801b00064f4400980412672573c782401b84ee000c1db800300324efc0e28019015e4efc02b8003081a032c00d8f84819702bc24f8ecb0006202c303951b1e3e598c34c816b28724f6c27180fb28e9015e9b683592a86015c53c40af80323e0c08780191f063dec06e93bf1bf2000c2068459015e111434282ad294e48443e281bb0c1219c44f2812a815f3dec00c8f8301ba3df42b485e1277e3b2c00180af052e089c34c40af80323e0c304811301be02bc78f814d26e902be7bb85e100323e0c0018061015e138c06541278c3e1bda065c5690bc212a43968f7f2742145c06587030e0a235c21640df8bc2000c54c81871e3e02bc27181bd01bd037625480dd021f1cc47c240dda77e4db402b804f00061034a3092a51eee590c0c984c11bf2116430089e528d6044c34c91ff2d8224b478f893901ba4d5a084c4b9046658a2083c80b2486180c37d95872dc616ac30a856481f34d8c916824081cf053c9b440d586560cb430487c9024d01c608996230581002e12f93170c862b42001c00b00063dec03881071ee901c6005827700e2000c7bd80d509864eec5098df908b2068206ac00b04ee3dd40018f7b01aa10447c040d5801657d202ec05d02a5022e3e5846e80e3002c9df403b82d65222005c00b00063e2c9f4800300163e2c6fe84591d9a122c05080971e723bac01d801916fa4d4c2cb96991f2205dc7c68f211ec60fdc1458b9f24d23c1a01dc1ff012e3bac0508f391bfa25247c9821b01423ce46fe872701ce3e42005c00301aa041c001800b01aa116401d8019011606ac03880f90566078c5d3801308aa0ca207cc98d011706dc00c8213011603e404b963281f30784045c019021e) (ReplayFast.packedGroup 6 0x582002c047005e01f4002820c805b00bc03e802d0176011e017809d00150086017807d00422632017c02f005a0b0c00887411ded00be02393e900e600bc023800b003600b4242840100aa3bdc7718ef100e23bcc2b4933f1dbe02c4949405589862e9c5be801300aa01d40ad89a7035101ce017804700160014016848508023efc7a38fc9094e4cfc9f48f711e2a3edc03386d12b6100be00d804708b2002c016933f27d201cc04080791dee3bb47788edf088e0ec40174079897e4fa499f802d081a57141598ba716fa07445098013034604e403c838308d650ac4de92f307d60b9c1ae836906d60e640d788190ebe19f42e88720810301cc00d804727d24cfc005802d29363bdc7718ef101023b7c2f7802fabf63b840ad90fb005d01ce02393e9267e002c0028ef900e63c547db95c5084e0ec40f78f2e81031134a7b8ef480e73e8477c812d00b2571499c933f27d23cbc0bb8f15158a3eda023c00b004606ac4c680a10016006c00292b31bb600b422c851104b9001639a8004805f3b9c91a8ee4800b1c9c002802f02b64fa499f800b005a12142008f4501763c4c7da8f6f12fa3ef497f8152805f00149f4933f001612a4380802d0802011c03e809b017602fc0a6802f1dfe1b3c0a0856d01ca2584265813e808f1c9c002801b27d24cfc0058701005a3d1477b81a11e263ed479685ef03cd00160168021076e00141618022804300b401082c3076d00b600c8047009e00b42738fb6805b00640168047009e3e8422380730762496c94c8f1502b657ec79740738032011c983804f82de0b0c00592b2808f013c2738046809f011c1508047094600b402781ab0136029400d925b253204dc039811f088e0d3c778814d076257ea039c019005a55dc7cc8f231e120ec403280d6809f4c1c023c02d008e0012026c187010100160d58277131a001427e40478e6a0082016c019008e00b477c809d00160832016c047005a006403e805924b64c1c78a8f47014a139c54c929906fe05dc0ad85ef22023cba023c02d09ce1cd4016801900160134023925b095202fc94c813702b9011e25184bd00b24a640ad821f2bce011a026c02d24b6002c251929927a204dc0ad8013134a1114026809b009e053405f8edf0ada17bc113404f803600b49e880130972149c22193170a1a128c3708e1726824844b21950907d61c3c85480f6809b12a479f8eff1e321cc40728f490d9a42a2016c023058600640b787350047002c00d800308b2008c016804d009e263402680a12936476c7a2404d881a013405585c6809b127c083402d8046002c00d8003009a00b4027c98d00fa526c110402d80162634001801b0016008c026848508020284135949b1e6a3cfc7a284a70bc215a40169331088a5a72026c04d1da6263476a8569040e00648338edb08023b2403386d327de25bca508453288d01364c68019090a100495980a104d648442548f351e7e15a414c95110e623ccc7a4872d0c6e3d0a011c00b0036000c22c8023088a04aa017cf471e3257447a24023804608f4016c11b1d8a026c11040238046006429384b9081a263403588d900b24fdca78802d088608fc908964316364f3ca2d8771009a0c5a016c0190a4e12e446c805929e2043422192b32422542458d8b5707d6517407b4023abaa2632005c01b0006121420084590016008498393e92916059c99f94fb00f6013cab8802d088e008c0178f991e123d442b484eb266a24b49998f64805b4c1c9f4948b02ce4cfca7d807b009e55c4235846500660fc40398097015e00b406a80c101ba502411640dd8ad21214206840108ae195cb2e8413168624b40eb93331e0503067ab92351ed502be0b394fb260e0fc470c822d0181025e0dd80ff015e00b404b81d71e0648d478040979e1e13247944073aae253ec99f816727d24c1c242807316de025c01680d50e4e3be478a8fbf00c6075a06acf51246a3d9204bc4011dee3ed47de8f131f923dbc031856924c247fa039d33f27d24c1c1f881bb0e4e06f2027c01707e217fc23b950303ee07cc50f811702ee013c22380231f323c2479194131ea1013e1f8804f037a18ac176404f8e4e06ea016cf55246a3da2010c00b00360fc40018459004205ac30280cf01be111c93481f7022e00b40a88212805b0fc40b581f701f607cc0c3802d1bb63b64b4c817a805b023470c8f131e5a45f483a947480430fc42428021005a084c06e80df011a111c75f8063009e043c0eb80d51d820874188404f8bfe025a016c021081a00b400c81550e5a013a016c021005a17fc1f8848500e6025eb25811503a901ce2ff802107e2025cb2581151de23b84b608ede80430fc42428d890042037406f810f088e01cc6ed8ed9045207540b187271db62e9c0db969880e70234aab80731f92058c08984d12be500866c4840d0032040401080ab0f8d008620680190202362407c8021045206cc70e402187e2121420680ab004104066c488fd019a51744c787ad079206e4a9a883881ff3e6479196c11e1103e600c8d8907e210340b1811303da13440c6819101ee02ac7e640f78e621cb41788e2124023f1a06fcecf011a3e7a039c08d1e261b8c7cf400b8036000c22c800b099a01ca057c06500ce3c72039c3f12916059c03d846508d2004c00b94fb260e01cca339505025e523405780c10e72)))) (q (q (ReplayFast.packedGroup 6 0x140498287e908aa51cc20f861f002a0e8c377402b800606f4302805100fa016c0248113151e059452f8a7b08e211ec01580912655026607190ec80b701440dd80032c4a016c2808499037a25040b58803165e15d466580b1092e591c06f806fa52a045202dc49700de05340ee8151252a02ea013c4990a024c140e4802706e9014603e81cd00de4efc0e6801924ce016c25f81bd031617fc2bf85d9105628cc001819f27c2148428b80991fa6396c0e694e915da020403c80df037e025c7fc84b100a2227449c84330cbe0714161818124022c5cb1c405b839a0064933800300b6113c0e8405b839a0064933810300060b0c0c081cd037a53a457681d70c120ff4b23808101be3fe4451897303aa016c0db841a83a306f4a7481cd15da07420dbc7e9092e01540578627036e1bba0e8c1d10149075e0e68003037a2bb40eb811501be06fc0ed807883af53a40404103839a00649338003058606040de81d50976243408181d500060b0c0c0805b038d07560e694bb039a06f400194e915da07460408097022a037c2b480350296072a081c3fd0c12113c081841a839b000c0de96890059067e2bf819e8397125c20184b103b1071e03c81c58e6e02ba0dec10b0377000c926802c819704f406541b9881e4c92001c019000601bc03e93bf000605ec085800283331cfc03c41698bfe119a098c041291503f687d805481c31004246904c800700b499f8019000502660cc93a680d353dc3f487ed15be1f1a001c10f027e000c04a8003038a01ca001c02d02a6055406f8003013201d407e8069010213ac052807301c206ea034c5ff094205a41dd806881fb000c0e340998006026403940038006025c25880df01fa01d4098811527d2020405281b90162060c0ddd4fb00a906e60aa8097091e0fec1188055015e4a9c0dc4131891e10049f4808109d615a409880b1028205fc89386e521e904c6247840107f6015499a8131014903f60528063012e037c9f4808101fa0454258815502a6123c20086d101a602c42bf81bb00f217f487c8529037a03b43df83f32b7d06f641384bf0e3a258c31592590f9256fa0ddc0df028e13ac2f887ed264a0cc44b295a112623f3c99a861f00aa097c87d835f071e0bc207ec1b72139034e031856d02f2451a001c00300de043c1db810f027e000c037807d011a2632011c2932ca9000e07e813f005a037c0118073000653dc042400380aa04fc039810f0c5a037c01e8003037a0292011c05502aa054c087813f037653dc06980a5022a02c425a8022837704fc08780550c5a00f405793e901023f3c49a88db014a0a24b2a81ba81fb03f4039813f039653dc39d80ae839704fc0e3c08500e503f607e81c582f6042a07ec1c5027e043c06f80a50da2071c08a94f70a4e02bc312873700f24d7c07e817720f202c20e3c4eb0802123c0a982c308b2195449689611f9e47fc3738625088a01e4b1680ae838b0204a55802c80d301a4250824e810b1cfc04241c3acba5ae20dfc28b014906f614781fb2c9a23b499741bb807e4d3c144820f05320924175406d80da15e410c41b9851207ec11241b78da2029204ecf5913420272003ca37000d06d60bb8008836705ec01641afa49a043a0d6c141035902263d8808882eb23640ba40d3a9ee034a004c4b70011061e247818683574b7c11440078586001a012c57b0049069626081ca81e713ac07941a189f6045405888bf02fe281a0cdc4930179061e20084b700c61b3c0c34195910229644414191812a01ca0c6c2a32a21061e4a19334830b0a1c0e3926a82f704fc046810e8007000c125416f800619e20b0c0032ab50576001940082ab000c7024153800638220a8c0031d4d05360018e4e827f000c7d54139800645da09ac003232904b600191ea8257000c8a7411d8006439a08dc003229504560018fa6821f000c7c4410980064722083c00323890406001913e81ff000c86b40f98006434207bc00321c5037e0018f0a81bb000c85d40d780063eb206ac0032219032e00190ac8183000c88440bf8006447a05dc0031ca902c60018f24815f000c7d440ab80064532052c0031ecd028e001918a8143000c8c8409d8006464a04dc0032261025e0018f968103000c7d2407980063eba03ac0031e7901ce0018f7880e3000c8b5405f800645ca02ec00322f501560018f52809f000c896404780064322022c0031ce100be0018eee805b000c76840238ade032a010c4eb037d002eab38b33149d00162bd805e8007002c00287410005006e009960480170014001800b00363e4405280a30356266476c401b8016001400180a503564c1c002800300321cd4027400b80364934005800500060b0ca13401b801600142a480028017002c0028f910036000c4cc95a68017006c70b802100320114974800a8043001400180190e6a3e4a00dc0050006079400d8019000a000c16180c8803700140ef80028017113ca258523259a126c02c84bd00d601742104005805e0274017800b06a600149f48022800b00bc03e8047017e00bc04e8021089a011c0178269003600bc002809b008e00842228429005a06ac6f6962d0e7a3d22010c047005a008401784ab00c61214200809b267e3bfc27591ff125a24cc91e80551e8215a49fc851c80ab0154017809b008e06aca7b800480ab011c016802f0136) (q (ReplayFast.packedGroup 6 0x5542fe801f05320ad415b800501be142408692c925f2022c0048072800b001441385fd0ada006409f849302aa3fe444988a302ee223c8f4935f2dee56a42be808900a9007e0018019027e02c42b6802d00e60a4401784930982007c06f94a31125007e001802f0982054c0aa850900922dec509924703464bcc964801f085500fe2fe819302264fd201dc003003204fc039802f033a0662019c003005e1304159958f014a000c04080b10ada00bc9a98075249a00b400c813f037e0acc249815302aa1b4401980790be21fb40e981e912d2037c4b986ef0e6e187c9ad80ae80670fcc4de95bf0f7e03b2004c0af00321cec09f400380124fa400140098012020200ec3fd26c65174066880d29620442004c003009e4c1c99f8033007600fc004804f0126047400e84eb025a010405f80870bbe5c6a020c04f02ce01ec234948b002e002400e812d007600cc04684b700c604cc09a837105461b4c0fd809904fd00ee02793070012013c4cc81088067013c004930729f604e2004c093009e0b0c22c808d00c6124c367800900fa016c206933f02ce522c1f880330076010402f8047008a538c275892d12c24c6c7e786e7088a187c0e1805d2bd61824162898e808300ec99f805b011a01c42b480f709d60104050407180b64cfc004808d092602f40c388f109d641cc07c403b8076013a02dd33f00fa0024249804f011a059c4cc948b00f601c407f801708d200ec0838569017a016c46683f901a901f6a7d804e8013013ca7d8401011a013c4cc803b08be124c03e807102ce522c03d801708d2016c06a815d0012028a02dc12f036a028a027c05b009e4934080404f811a026c02d801d0d9e124c06e807f1e3202a40a0856d012612dc0318401007a13ac05e890f030e22d4496804f018e3f3c180861f0c4a0d7c055405b81ba026c03f933f011a016c060856d015205e409188cd003a066c20081ae818301fc058409ba67e037c03a809b011a04540ac81ae8137026c08a807f0bca4934060971b0145037699f80de80ff4cfc046815b0fe2038406e8101013613ac03f811b003a010487d804e80ff02342468401267e037497f892d1f9e43ec94c807f009d038699f80e101ce029406f808d091a10040a384eb022a4bfcb5240e1a67e039c071815b003a023407080a481cf1fc408740e389d6037a070c04101f9034e11a80a4812701f4039809302de4c1c15d409991e20382049c0930119010699a88e920e5007609f80a5003a039c06b80e30946026425b86d327a201ec009804101be040c078810f0802034a078c6d3096e038c04c810101e2269422280e503d5040e03a84030da612dc08780d3891a034c0ad80b081cf4934071409d8e5e0272071c0990cfd02b6056815727aa0d8204cc03b0007000c016403b81c601cc2ff801d007602c40468099091a17fc2b680e702ce4c1c1f894fb267e07cc08e804702ee002407c40e7813217fc275803d010f0504054816707e207cc0fb817701f6139201dc18b029e021c17f803b26265bda071c01d01ae1ca4983813e81971ca409f40bba3fe24cc91e88b3125a488c01e84eb091a57ec07286d30359026600181af0059025639780ae81271ca4039408787fa039a01dc14f27ce0e32001c00321da00ec04a809300e605a403a40838a32015203fc62d025500ee04684b70e02000c03e811501be02540398093039e021c0898081092a15a40b183f12a1e4f6c0f685df281e01e40bb881d0b8a25bc462803b15da155c08780a500aa10040c6403b816216240928c33178e0d441d28b948007042c01d80030032035c087808300aa104403f4083893605540a991df0c9e4d6203fc0bb010100ee046813f0d9e125c380819105861164001807d021e054c04c808129d21404302849909f6032c03c83f102d625044018815007629bc0d082dd022a15d44a5881d01061f3403f40cb8006043c04c817d0101026604680cb000602340c8813f021e0264241872500f102d60ec80a48133023458f813e811b007406b407f8d5630ca001c191011a04fc071807d032201fc0f8800323fe24b449c949f096e12442008063012e026448786d3014902662b685690162396c08a407f81c613ac05a840d254e000c01a8103016202942b680a9029612dc2488401006a02e403186d3121e24a444e88cd0132445487a807f04e9040e248840d0802396c08a807700f2029497f892d12f21052071c0810c0a4d1c00180a50da6124420080b1117e24bc08a40b583220b0c22c815301c6020430280b481c7064400195270197015405dc1850149029e2ff834326f6063c29485630aba07d42eb87c10a2a1db430d409180ee01e430483fd0f8a06541764003881a000c06b400d827e003406b406f81ae047c04b405b828e032a028c9a1244a03a2015c37101b1007600c813f000606f402d802b03760144037801d2d36020405881430ada015404b80a5006e072a00ec05b037a000c03e81bb00de10e400e802b01020144058805501be025c0c180a480df06f4001851900de016c01581bb02aa020406f801d028615b401a80970396029202dc11500de05fc00181bd00b607040538163022600ac0dd808102864fcc911896127b61aa403c406f80a202c202dc1bb00a202c487681bb2cb606ec24b806e805706f400184990a0200ec01540158932) (ReplayFast.packedGroup 6 0x6c40378059097a000424f881700d6054c0aa84f50a06099c05b8613061d001e0a9800102aa003c000849f102e541c058800b00aa000c00c81b100de029425e80d700d620ec003933f02e237940168115042e0a1c09d88ca800f000424f88172a0e02c400c80d701be001c9828114801700040aa81530016003e0cb807880170004b3e80ee80131b840424003800600ba003c81d096617ac88b400591b600dc14984970046000c46d89730c5a1b440fd8925265a4f4c377821106920eb411787d50f0e094c46f88e111ee25b495d82a88003000c002813f005e0004087801102a6055404080a5000e037c275800900163f3c499923d001e01d40a3802125264c94058811500f2575400f806e801f000c01e84eb005e2dbc0588a750bbe021a005c003005e0004087800500220204052800701be002409f861f0c4a18b4057805500860484a45800301ae00bc03a806f02b253c408a40098006043c275813f005e004401681b302960a2c03a889f2d1a003430f862500aa048405740078006001409f80a50da2019c0178001021e0044040848d02aa001c99f802d0366030c01c828b00ea111400681490566521c51f80971146227445094ed12e648f408a83e700d201e40dc86ee800f000c09f810f000e01d40178011267e00b406192a7000600bca4d800c800f000c017810f002204c40d9400580060204000810f091a00bc0aa801901ae001408a80071b1201cc00480df26ee044c98e80b1005a050c052805100aa00fc30780b300f100260018005022a00bc00c8155000e3624004804d01610026001801901ae00040878081000a04540038009012e12bc05d8445001e02a42b68141007a13ac05c802f032617fc246815302aa550c15f800b014e588c05280fb07c622d4062400b822e4ee2004c00328c200ba003c005022a006406b80810002043c03a8007001202c4010861f014a1b4c00585f128ba01e2007c10f012e4a9c25780ba8017000c2b68065091a10040178a752bf62584222890f27ee12bc04b4009800602040178001021e001408a8075000e00240058013005209da005c0032a9200ba004c01900de4fdc22291ff125a24cc91188b3247a03ccaea80b0800f000c03a802f000a045426080190102000408780df014a001c037852700b24fdca7894850886111405780b1047e04f492d802d00160dbc02a4007a4b609da002c0010102001406f80a5000e496c01640078ad2006406b84b3021e1004246800709c60024039823500aa576cb0f40098006043c200801901ae019c2598569091a1b4c23189712d7624b4017800900f2517440683f30c3e19dc00788fd0ae201bc2ef8222801f111495394a716ae2ccc8c640098b6e01da003c10f0072100400c80d72d76258449684b30ad216dc246955f082a01d430f811900aa18a411a80af012201ca002c01901ae12cc04085690002043c246840109d60014016806102960294b5d86d3125a59ac7e787e9024d001692a8001021e020400c80d7096615a4246840100aa001400380d300e5001e001801901ae12cc2db810f005e01bc0528b6f01221b4c05892a701c9001600184a30032035c259848d080200bc54c807b014a05dc09b81590da601d48938b6f016100060048003001e02c4003813f0002037c0408005022a15a4017924d005a1254052801d1532113c0bb842f11260a1c02a401d8006001c09f8019000a035c0178173015e0004037801d0e5601e2007c007027e001408a808100120294001801902a600bc00781ab00dd003e001801901ae1b4c926802d096600bc9088a99089e0824a33829902ee10bc28b807500aa0a540fd828711d625ba004c003000e04fc00c80810002037c01780c90032035c926802d007601ca003c0010102001400180df249a00b401a814b00c2124c08a8569005e01ac0aa80a50da20a2ca5688a3113a228444794ed247a025c3548059097a484454c844f041201e4a84829902ee529c07a95a9265a09ec449824300aa003c0fc837101620fbc186804b25fe00c406b812902ea0e6a000c005010202940018115000e05b40168033092a15a401781550002002412b80968013010409f8403095a00240ec40418032535c96680d700aa091c04b40018006001c0178001027e0064966806e8003000c03a8115000e05b40168033092a01242b48153005e0554370800d0566000404b80591256113c10493090a562ddc057855908d211ac0568737035226fc03c40018da201840a98403095a07642318001006e232497180550a2602c2003c073000e0064042813e806705242c48aed00e9001e039800701ae01cc0298094800b000c017806b02a6055404084c1000a035ca77803300821424af18045027e03445174045800601cc01794ef012e12bc20184930d9e011405880650ada13a4494889d11e2013c0168589008d013e24e95b710ce0272023c09f01d2020c03a4045800600bc22e8aed04ed01060018155005e0014a77803300e6035c065800301be0554017800529de00cc926802d010201cc06b803b814a052c24a8097050601447fc805509a6036c97a80ae80673624037401f94261304159921929364e0c04789bd0c320bbc97982630cf900160408019027e49340198073007600140cc4009806e020a002c003003204fc05280b1005a01cc148802f02a6))) (q (ReplayFast.packedGroup 4 0x2adc3cb9448800b002c001800700024fa4006813f005a06fc24b82c30b0e054c0aa800f021e030c222801301be051485388a3113a223c911801502c24fdcad0801700aa001405240178566163c12f82e707d60f7c0d2401592e6000400193e9005a130c0df815302aa057c00a84e309ea140c44f8aaf0c3e01b42d39418802b000400180a50da2057c9f4802d037e125cae08c0300f2041439b86ef181202bc3f4885129ea573460689f31611004e003813f0016000400193e9005a003c08780c30072100400682b3092e054c0aa81710a0a069c03c8013022a1cdc05794f51756025c02a84ad0c5a0054058813b0ade02d200ac00102e2000c2618579078642bc54180a5106a0dc438e80d90fd25732009c50502e211142fc95e327ee4e142d795a1161219a4a54400f800e000409f800f034e15ac0e3400f800e04fc005800300024fa4006802d037e125c0a9815501be004c853815f113a488c007816100f2009c0e240138002120403c80df0a0212640058007027e000c035815302aa00b40068497037e130c85382f5114622744b992230e6e02bc1eb92eb11f60054a398055002e0c640b0861f26fa1fa401580a4801706c40058276801f000440784990a02570498281a702c1002e0018007002206ba003c1b10002085400380030032) (q (ReplayFast.packedGroup 2 0xc0aa806b000e002c261841929362df41598a1301d61a2a005cadb00f1001e003800a801f002c0678000801b4fa4000400b800a01d2003c0030002002c003805680170b0c22c8d88800f00049a9806b057a00440878155032617fcaff802500d615cc5668499000e099400d4007898201ac2b985012a3a) (ReplayFast.packedGroup 1 0x40078073027e001c0044001801e04fc000800500ea0624006802d001e001403a817b0932)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40538 : (runProg 6 (evenMask 217) (s40538,get4 s40538 0) p40538).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 42] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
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
  have Z4565 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 54] [58] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h4 h8 h56 h68 h85 h86 h94 h104 h108 h120
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s40538 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u94 Z3193 94),Z6928,(R u1 Z5 1)⟩,⟨(R Z878 u85 85),Z4118,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5092 u86 86),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2471,(R (R Z5996 u4 4) u68 68),Z2471,Z2471⟩⟩,⟨⟨(R u8 Z306 8),(R Z3315 u120 120),(R Z7074 u104 104),(R u8 Z306 8)⟩,⟨Z1096,Z4288,Z1096,Z1096⟩,⟨(R u101 Z1904 101),(R Z5221 u86 86),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2646,(R Z6426 u85 85),Z2646,Z2646⟩⟩,⟨⟨(R (R Z587 u4 4) u44 44),Z3564,Z7301,(R (R Z587 u4 4) u44 44)⟩,⟨Z1307,Z4472,Z1307,Z1307⟩,⟨(R u108 Z2154 108),(R Z5445 u86 86),(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨Z2806,(R (R Z6750 u4 4) u68 68),Z2806,Z2806⟩⟩,⟨⟨Z745,Z3776,Z7557,Z745⟩,⟨(R u94 Z1483 94),Z4642,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u101 Z2320 101),Z5712,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 Z2950 57),(R (R Z6826 u4 4) u68 68),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3234,(R Z6959 u85 85),(R u65 Z26 65)⟩,⟨(R Z930 u86 86),Z4148,(R Z930 u86 86),(R Z930 u86 86)⟩,⟨Z1761,Z5114,Z1761,Z1761⟩,⟨Z2544,(R (R Z6028 u4 4) u68 68),Z2544,Z2544⟩⟩,⟨⟨(R u8 Z368 8),Z3376,(R Z7146 u104 104),(R u8 Z368 8)⟩,⟨Z1163,(R Z4334 u86 86),Z1163,Z1163⟩,⟨(R u101 Z1940 101),(R Z5318 u86 86),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2662,(R Z6572 u104 104),Z2662,Z2662⟩⟩,⟨⟨Z639,Z3613,(R Z7375 u104 104),Z639⟩,⟨(R u27 Z1371 27),Z4524,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u108 Z2197 108),(R Z5474 u86 86),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨Z2858,(R (R Z6769 u4 4) u68 68),Z2858,Z2858⟩⟩,⟨⟨Z768,Z3835,Z7648,Z768⟩,⟨(R u94 (R Z1552 u86 86) 94),Z4676,(R u94 (R Z1552 u86 86) 94),(R u94 (R Z1552 u86 86) 94)⟩,⟨Z2367,Z5769,Z2367,Z2367⟩,⟨(R u121 Z2982 121),(R (R Z6854 u4 4) u68 68),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3267,Z6995,(R u65 Z66 65)⟩,⟨(R u91 Z979 91),Z4184,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1815,Z5156,Z1815,Z1815⟩,⟨Z2579,Z6100,Z2579,Z2579⟩⟩,⟨⟨Z478,Z3439,Z7198,Z478⟩,⟨(R Z1200 u85 85),Z4380,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u101 Z1999 101),Z5366,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R Z2694 u120 120),(R (R Z6714 u4 4) u68 68),(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨Z678,Z3661,Z7448,Z678⟩,⟨(R u91 Z1392 91),Z4564,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u108 Z2257 108),(R Z5500 u86 86),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u56 Z2875 56),(R (R Z6788 u4 4) u68 68),(R u56 Z2875 56),(R u56 Z2875 56)⟩⟩,⟨⟨(R u8 Z785 8),Z3876,Z7739,(R u8 Z785 8)⟩,⟨(R u91 Z1590 91),Z4728,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2403,Z5821,Z2403,Z2403⟩,⟨(R u108 Z3092 108),(R (R Z6877 u4 4) u68 68),(R u108 Z3092 108),(R u108 Z3092 108)⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3283,Z7024,(R u37 (R u1 Z201 1) 37)⟩,⟨Z1030,Z4244,Z1030,Z1030⟩,⟨(R u37 Z1885 37),Z5184,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2600,(R Z6320 u104 104),Z2600,Z2600⟩⟩,⟨⟨(R u27 Z518 27),Z3509,(R Z7266 u104 104),(R u27 Z518 27)⟩,⟨(R u56 (R u8 Z1220 8) 56),Z4434,(R u56 (R u8 Z1220 8) 56),(R u56 (R u8 Z1220 8) 56)⟩,⟨Z2112,Z5400,Z2112,Z2112⟩,⟨Z2753,(R (R Z6732 u4 4) u68 68),Z2753,Z2753⟩⟩,⟨⟨Z708,Z3742,(R Z7495 u85 85),Z708⟩,⟨(R u91 Z1424 91),Z4596,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u108 Z2273 108),Z5612,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u121 Z2933 121),(R (R (R Z6806 u4 4) u68 68) u85 85),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z810,Z4072,Z7793,Z810⟩,⟨(R u94 Z1635 94),Z5074,(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨Z2437,(R (R Z5962 u4 4) u68 68),Z2437,Z2437⟩,⟨(R u121 Z3142 121),Z6905,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u94 Z3197 94),Z6937,(R u1 Z11 1)⟩,⟨Z896,Z4126,Z896,Z896⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5096 u86 86),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u108 Z2480 108),(R (R (R Z6000 u4 4) u68 68) u104 104),(R u108 Z2480 108),(R u108 Z2480 108)⟩⟩,⟨⟨(R Z347 u72 72),Z3321,(R Z7087 u104 104),(R Z347 u72 72)⟩,⟨Z1102,Z4296,Z1102,Z1102⟩,⟨(R u37 Z1908 37),Z5276,(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨Z2650,Z6454,Z2650,Z2650⟩⟩,⟨⟨(R (R Z591 u4 4) u44 44),Z3570,(R (R Z7324 u85 85) u104 104),(R (R Z591 u4 4) u44 44)⟩,⟨(R Z1330 u30 30),Z4486,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u108 Z2158 108),(R Z5451 u86 86),(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u56 Z2813 56),(R (R Z6755 u4 4) u68 68),(R u56 Z2813 56),(R u56 Z2813 56)⟩⟩,⟨⟨Z753,Z3787,(R Z7576 u85 85),Z753⟩,⟨(R u94 Z1530 94),Z4650,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨Z2335,Z5742,Z2335,Z2335⟩,⟨(R u57 Z2954 57),(R (R (R Z6840 u4 4) u68 68) u104 104),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3246,(R Z6968 u85 85),(R u65 Z30 65)⟩,⟨(R Z934 u86 86),Z4156,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1772,Z5133,Z1772,Z1772⟩,⟨Z2557,Z6044,Z2557,Z2557⟩⟩,⟨⟨(R u1 Z411 1),Z3384,Z7173,(R u1 Z411 1)⟩,⟨Z1173,(R Z4344 u86 86),Z1173,Z1173⟩,⟨(R u37 Z1961 37),(R Z5326 u86 86),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u56 Z2666 56),(R Z6614 u104 104),(R u56 Z2666 56),(R u56 Z2666 56)⟩⟩,⟨⟨Z645,Z3619,Z7385,Z645⟩,⟨(R u91 Z1379 91),Z4532,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2203 108),(R Z5479 u86 86),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u56 Z2863 56),(R (R Z6774 u4 4) u68 68),(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨Z773,Z3858,Z7655,Z773⟩,⟨(R u27 Z1559 27),Z4688,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2374,Z5774,Z2374,Z2374⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R (R Z6859 u4 4) u68 68) u104 104),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3271,(R Z7001 u104 104),(R u65 Z70 65)⟩,⟨Z989,Z4202,Z989,Z989⟩,⟨Z1821,Z5160,Z1821,Z1821⟩,⟨Z2583,(R Z6140 u104 104),Z2583,Z2583⟩⟩,⟨⟨Z485,Z3446,(R Z7207 u104 104),Z485⟩,⟨(R u56 Z1205 56),Z4396,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u56 Z2028 56),Z5377,(R u56 Z2028 56),(R u56 Z2028 56)⟩,⟨(R Z2698 u120 120),(R (R (R Z6718 u4 4) u68 68) u85 85),(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨Z686,Z3668,(R Z7462 u104 104),Z686⟩,⟨(R u27 Z1396 27),Z4570,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2261 108),(R Z5508 u86 86),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u56 Z2879 56),(R (R Z6792 u4 4) u68 68),(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨Z790,Z3880,(R Z7745 u104 104),Z790⟩,⟨(R u91 Z1597 91),(R Z4960 u86 86),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2414,Z5841,Z2414,Z2414⟩,⟨(R u108 Z3097 108),(R (R Z6881 u4 4) u68 68),(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3293,Z7030,(R u101 (R u65 Z227 65) 101)⟩,⟨(R Z1038 u68 68),(R Z4254 u86 86),(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨(R u101 Z1891 101),Z5192,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2621,Z6362,Z2621,Z2621⟩⟩,⟨⟨(R u91 Z544 91),Z3517,(R Z7270 u104 104),(R u91 Z544 91)⟩,⟨(R (R Z1249 u86 86) u120 120),Z4442,(R (R Z1249 u86 86) u120 120),(R (R Z1249 u86 86) u120 120)⟩,⟨Z2134,Z5405,Z2134,Z2134⟩,⟨(R u56 Z2766 56),(R (R Z6736 u4 4) u68 68),(R u56 Z2766 56),(R u56 Z2766 56)⟩⟩,⟨⟨Z712,Z3747,Z7509,Z712⟩,⟨(R u91 Z1428 91),Z4612,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u37 Z2278 37),Z5673,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2938 121),(R (R (R Z6812 u4 4) u68 68) u85 85),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z819,Z4082,(R Z7807 u104 104),Z819⟩,⟨Z1642,Z5079,Z1642,Z1642⟩,⟨Z2444,(R (R Z5968 u4 4) u68 68),Z2444,Z2444⟩,⟨Z3158,Z6913,Z3158,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3201,Z6942,(R u1 Z18 1)⟩,⟨Z908,(R Z4132 u86 86),Z908,Z908⟩,⟨Z1734,(R Z5101 u86 86),Z1734,Z1734⟩,⟨(R u57 Z2493 57),(R (R Z6012 u4 4) u68 68),(R u57 Z2493 57),(R u57 Z2493 57)⟩⟩,⟨⟨Z352,Z3327,Z7115,Z352⟩,⟨Z1111,Z4308,Z1111,Z1111⟩,⟨(R u37 Z1912 37),Z5290,(R u37 Z1912 37),(R u37 Z1912 37)⟩,⟨(R u56 Z2654 56),Z6480,(R u56 Z2654 56),(R u56 Z2654 56)⟩⟩,⟨⟨Z603,Z3577,Z7358,Z603⟩,⟨Z1347,Z4506,Z1347,Z1347⟩,⟨Z2162,(R Z5464 u86 86),Z2162,Z2162⟩,⟨Z2847,(R (R Z6760 u4 4) u68 68),Z2847,Z2847⟩⟩,⟨⟨Z758,Z3813,(R (R Z7607 u85 85) u104 104),Z758⟩,⟨(R u94 Z1539 94),Z4662,(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨Z2345,Z5754,Z2345,Z2345⟩,⟨(R u121 Z2974 121),(R (R Z6845 u4 4) u68 68),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3258,(R Z6974 u104 104),(R u65 Z34 65)⟩,⟨(R u27 Z945 27),Z4164,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1788,Z5141,Z1788,Z1788⟩,⟨Z2563,Z6066,Z2563,Z2563⟩⟩,⟨⟨(R u65 Z443 65),Z3415,Z7186,(R u65 Z443 65)⟩,⟨Z1183,(R Z4360 u86 86),Z1183,Z1183⟩,⟨(R u37 Z1971 37),Z5338,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2677,(R Z6624 u104 104),Z2677,Z2677⟩⟩,⟨⟨Z668,Z3635,(R (R Z7415 u85 85) u104 104),Z668⟩,⟨(R u91 Z1383 91),Z4544,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2222,(R Z5486 u86 86),Z2222,Z2222⟩,⟨(R u56 Z2867 56),(R (R Z6778 u4 4) u68 68),(R u56 Z2867 56),(R u56 Z2867 56)⟩⟩,⟨⟨Z777,Z3862,(R Z7664 u104 104),Z777⟩,⟨(R u27 Z1566 27),Z4700,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2379,Z5782,Z2379,Z2379⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z6869 u4 4) u68 68),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u56 Z3275 56),(R Z7010 u104 104),(R u1 Z101 1)⟩,⟨(R Z1013 u4 4),Z4212,(R Z1013 u4 4),(R Z1013 u4 4)⟩,⟨Z1847,Z5170,Z1847,Z1847⟩,⟨Z2587,Z6248,Z2587,Z2587⟩⟩,⟨⟨Z501,Z3463,(R (R Z7219 u85 85) u104 104),Z501⟩,⟨(R u56 (R u8 Z1211 8) 56),Z4414,(R u56 (R u8 Z1211 8) 56),(R u56 (R u8 Z1211 8) 56)⟩,⟨Z2064,Z5383,Z2064,Z2064⟩,⟨(R u37 Z2710 37),(R (R (R Z6723 u4 4) u68 68) u104 104),(R u37 Z2710 37),(R u37 Z2710 37)⟩⟩,⟨⟨(R u94 Z700 94),Z3710,(R Z7467 u104 104),(R u94 Z700 94)⟩,⟨(R u27 Z1400 27),Z4582,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2265 108),Z5552,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u57 Z2915 57),(R (R Z6797 u4 4) u68 68),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u8 Z794 8),Z3884,Z7755,(R u8 Z794 8)⟩,⟨Z1626,(R Z5058 u86 86),Z1626,Z1626⟩,⟨Z2427,Z5854,Z2427,Z2427⟩,⟨(R u57 Z3106 57),Z6885,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨(R u8 Z261 8),Z3302,Z7035,(R u8 Z261 8)⟩,⟨Z1044,Z4270,Z1044,Z1044⟩,⟨(R u101 Z1895 101),Z5205,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2630,(R Z6372 u104 104),Z2630,Z2630⟩⟩,⟨⟨(R u91 Z554 91),Z3525,Z7280,(R u91 Z554 91)⟩,⟨(R (R (R Z1253 u72 72) u86 86) u120 120),Z4452,(R (R (R Z1253 u72 72) u86 86) u120 120),(R (R (R Z1253 u72 72) u86 86) u120 120)⟩,⟨(R Z2141 u44 44),Z5416,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨Z2784,(R (R Z6742 u4 4) u68 68),Z2784,Z2784⟩⟩,⟨⟨(R u94 Z716 94),Z3754,(R Z7540 u104 104),(R u94 Z716 94)⟩,⟨Z1447,Z4620,Z1447,Z1447⟩,⟨(R u37 Z2296 37),Z5685,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u121 Z2942 121),(R (R (R Z6816 u4 4) u68 68) u85 85),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z826,Z4090,(R Z7812 u104 104),Z826⟩,⟨(R u94 Z1646 94),Z5083,(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨Z2451,(R (R Z5976 u4 4) u68 68),Z2451,Z2451⟩,⟨(R Z3181 u30 30),Z6917,(R Z3181 u30 30),(R Z3181 u30 30)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3205,Z6947,(R u65 Z22 65)⟩,⟨Z923,Z4140,Z923,Z923⟩,⟨Z1752,Z5108,Z1752,Z1752⟩,⟨(R u121 Z2525 121),(R (R Z6020 u4 4) u68 68),(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨(R u8 Z361 8),Z3339,(R Z7137 u104 104),(R u8 Z361 8)⟩,⟨Z1148,(R Z4326 u86 86),Z1148,Z1148⟩,⟨(R u101 Z1936 101),Z5310,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u56 Z2658 56),Z6548,(R u56 Z2658 56),(R u56 Z2658 56)⟩⟩,⟨⟨(R Z612 u68 68),Z3593,(R Z7371 u104 104),(R Z612 u68 68)⟩,⟨Z1357,Z4516,Z1357,Z1357⟩,⟨(R Z2191 u44 44),(R Z5468 u86 86),(R Z2191 u44 44),(R Z2191 u44 44)⟩,⟨(R Z2854 u120 120),(R (R Z6764 u4 4) u68 68),(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨Z763,Z3828,(R (R Z7611 u85 85) u104 104),Z763⟩,⟨(R u94 (R Z1548 u86 86) 94),Z4669,(R u94 (R Z1548 u86 86) 94),(R u94 (R Z1548 u86 86) 94)⟩,⟨Z2351,Z5760,Z2351,Z2351⟩,⟨(R u121 Z2978 121),(R (R Z6850 u4 4) u68 68),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3263,Z6979,(R u1 Z42 1)⟩,⟨(R u91 Z970 91),Z4172,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1811,Z5150,Z1811,Z1811⟩,⟨Z2573,Z6088,Z2573,Z2573⟩⟩,⟨⟨Z459,Z3433,Z7192,Z459⟩,⟨(R Z1195 u85 85),(R Z4368 u86 86),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u101 Z1995 101),Z5356,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2687,Z6696,Z2687,Z2687⟩⟩,⟨⟨Z672,Z3642,Z7430,Z672⟩,⟨(R u91 Z1388 91),Z4552,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2253 108),(R Z5492 u86 86),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u56 Z2871 56),(R (R Z6783 u4 4) u68 68),(R u56 Z2871 56),(R u56 Z2871 56)⟩⟩,⟨⟨Z781,Z3868,Z7682,Z781⟩,⟨(R u91 Z1580 91),Z4708,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2388,Z5805,Z2388,Z2388⟩,⟨(R Z3075 u44 44),(R (R Z6873 u4 4) u68 68),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u56 Z3279 56),(R Z7014 u104 104),(R u65 Z127 65)⟩,⟨Z1019,Z4226,Z1019,Z1019⟩,⟨(R u37 Z1873 37),Z5175,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨Z2591,Z6286,Z2591,Z2591⟩⟩,⟨⟨Z509,Z3491,Z7252,Z509⟩,⟨(R u56 Z1216 56),Z4424,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u121 Z2100 121),Z5389,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u101 Z2734 101),(R (R Z6728 u4 4) u68 68),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z704,Z3718,Z7478,Z704⟩,⟨(R u27 Z1404 27),Z4587,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u108 Z2269 108),Z5579,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u57 Z2929 57),(R (R Z6802 u4 4) u68 68),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z804,Z4054,(R Z7772 u104 104),Z804⟩,⟨(R Z1630 u30 30),Z5070,(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨Z2432,(R (R Z5954 u4 4) u68 68),Z2432,Z2432⟩,⟨(R u121 Z3132 121),Z6898,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩,⟨⟨⟨(R (R Z296 u72 72) u86 86),(R Z3311 u120 120),Z7047,(R (R Z296 u72 72) u86 86)⟩,⟨Z1065,Z4278,Z1065,Z1065⟩,⟨(R u101 Z1899 101),(R Z5214 u86 86),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2641,(R Z6412 u85 85),Z2641,Z2641⟩⟩,⟨⟨Z560,Z3538,(R Z7294 u85 85),Z560⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4464,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2147 108),(R Z5428 u86 86),(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R (R Z2802 u86 86) u120 120),(R (R Z6746 u4 4) u68 68),(R (R Z2802 u86 86) u120 120),(R (R Z2802 u86 86) u120 120)⟩⟩,⟨⟨Z726,Z3760,(R Z7544 u104 104),Z726⟩,⟨(R Z1469 u30 30),Z4628,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u101 Z2311 101),Z5705,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z2946,(R (R (R Z6821 u4 4) u68 68) u104 104),Z2946,Z2946⟩⟩,⟨⟨Z830,Z4102,Z7836,Z830⟩,⟨Z1650,(R Z5088 u86 86),Z1650,Z1650⟩,⟨(R u108 Z2462 108),(R (R Z5984 u4 4) u68 68),(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨Z3186,Z6923,Z3186,Z3186⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u94 Z3194 94),(R Z6933 u85 85),(R u1 Z6 1)⟩,⟨Z883,Z4120,Z883,Z883⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5093 u86 86),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u108 Z2473 108),(R (R (R Z5997 u4 4) u68 68) u104 104),(R u108 Z2473 108),(R u108 Z2473 108)⟩⟩,⟨⟨(R u8 Z308 8),(R Z3316 u120 120),Z7078,(R u8 Z308 8)⟩,⟨Z1098,Z4290,Z1098,Z1098⟩,⟨Z1905,Z5233,Z1905,Z1905⟩,⟨Z2647,(R Z6442 u85 85),Z2647,Z2647⟩⟩,⟨⟨(R Z588 u44 44),Z3566,Z7303,(R Z588 u44 44)⟩,⟨Z1321,Z4474,Z1321,Z1321⟩,⟨(R u108 Z2155 108),(R Z5446 u86 86),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u56 Z2807 56),(R (R (R Z6751 u4 4) u68 68) u85 85),(R u56 Z2807 56),(R u56 Z2807 56)⟩⟩,⟨⟨Z747,Z3780,(R (R Z7570 u85 85) u104 104),Z747⟩,⟨(R Z1499 u85 85),Z4644,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u101 Z2322 101),Z5716,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u57 Z2951 57),(R (R Z6827 u4 4) u68 68),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3239,(R (R Z6963 u85 85) u104 104),(R u65 Z27 65)⟩,⟨(R Z931 u86 86),Z4150,(R Z931 u86 86),(R Z931 u86 86)⟩,⟨Z1762,Z5128,Z1762,Z1762⟩,⟨Z2547,Z6032,Z2547,Z2547⟩⟩,⟨⟨(R u8 Z369 8),Z3378,(R Z7148 u104 104),(R u8 Z369 8)⟩,⟨Z1164,(R Z4336 u86 86),Z1164,Z1164⟩,⟨(R u101 Z1941 101),(R Z5319 u86 86),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2663,Z6600,Z2663,Z2663⟩⟩,⟨⟨Z640,Z3614,(R Z7376 u104 104),Z640⟩,⟨(R u27 Z1374 27),Z4526,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u108 Z2198 108),(R Z5475 u86 86),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u56 Z2860 56),(R (R Z6770 u4 4) u68 68),(R u56 Z2860 56),(R u56 Z2860 56)⟩⟩,⟨⟨Z770,Z3837,Z7649,Z770⟩,⟨Z1553,Z4682,Z1553,Z1553⟩,⟨Z2368,Z5771,Z2368,Z2368⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z6855 u4 4) u68 68),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3268,Z6996,(R u65 Z67 65)⟩,⟨(R u91 Z980 91),Z4186,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1817,Z5157,Z1817,Z1817⟩,⟨Z2580,Z6124,Z2580,Z2580⟩⟩,⟨⟨Z480,Z3441,Z7199,Z480⟩,⟨Z1201,Z4382,Z1201,Z1201⟩,⟨(R u101 Z2000 101),Z5373,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R Z2695 u120 120),(R (R Z6715 u4 4) u68 68),(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨Z680,Z3663,Z7449,Z680⟩,⟨(R u91 Z1393 91),Z4565,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2258 108),(R Z5501 u86 86),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u56 Z2876 56),(R (R Z6789 u4 4) u68 68),(R u56 Z2876 56),(R u56 Z2876 56)⟩⟩,⟨⟨Z787,Z3877,(R Z7742 u104 104),Z787⟩,⟨(R u91 Z1591 91),Z4730,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2404,Z5826,Z2404,Z2404⟩,⟨(R u108 Z3094 108),(R (R Z6878 u4 4) u68 68),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R u56 Z3284 56),Z7026,(R u37 (R u1 Z207 1) 37)⟩,⟨Z1033,Z4246,Z1033,Z1033⟩,⟨(R u37 Z1888 37),Z5185,(R u37 Z1888 37),(R u37 Z1888 37)⟩,⟨Z2616,Z6336,Z2616,Z2616⟩⟩,⟨⟨(R u27 Z522 27),Z3512,(R Z7267 u104 104),(R u27 Z522 27)⟩,⟨(R u56 (R u8 Z1221 8) 56),Z4436,(R u56 (R u8 Z1221 8) 56),(R u56 (R u8 Z1221 8) 56)⟩,⟨Z2117,Z5401,Z2117,Z2117⟩,⟨(R u56 Z2755 56),(R (R Z6733 u4 4) u68 68),(R u56 Z2755 56),(R u56 Z2755 56)⟩⟩,⟨⟨(R u94 Z709 94),Z3743,(R Z7498 u85 85),(R u94 Z709 94)⟩,⟨(R u91 Z1425 91),Z4598,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u108 Z2274 108),Z5616,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u121 Z2934 121),(R (R (R Z6808 u4 4) u68 68) u85 85),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z813,Z4074,(R Z7803 u104 104),Z813⟩,⟨(R u94 Z1636 94),Z5076,(R u94 Z1636 94),(R u94 Z1636 94)⟩,⟨Z2438,(R (R Z5963 u4 4) u68 68),Z2438,Z2438⟩,⟨(R u121 Z3143 121),Z6907,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3198,(R Z6938 u104 104),(R u1 Z15 1)⟩,⟨Z898,Z4128,Z898,Z898⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5097 u86 86),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R Z2485 u104 104),(R (R Z6006 u4 4) u68 68),(R Z2485 u104 104),(R Z2485 u104 104)⟩⟩,⟨⟨(R Z348 u72 72),Z3323,(R (R Z7099 u85 85) u104 104),(R Z348 u72 72)⟩,⟨Z1105,Z4302,Z1105,Z1105⟩,⟨(R u37 Z1909 37),Z5278,(R u37 Z1909 37),(R u37 Z1909 37)⟩,⟨Z2651,Z6456,Z2651,Z2651⟩⟩,⟨⟨Z592,Z3572,(R Z7335 u104 104),Z592⟩,⟨Z1331,Z4488,Z1331,Z1331⟩,⟨(R u108 Z2159 108),(R Z5452 u86 86),(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u56 Z2815 56),(R (R (R Z6756 u4 4) u68 68) u104 104),(R u56 Z2815 56),(R u56 Z2815 56)⟩⟩,⟨⟨Z754,Z3789,(R (R Z7589 u85 85) u104 104),Z754⟩,⟨(R u94 Z1533 94),Z4652,(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨Z2339,Z5750,Z2339,Z2339⟩,⟨(R u57 Z2955 57),(R (R Z6842 u4 4) u68 68),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3251,(R Z6970 u85 85),(R u65 Z31 65)⟩,⟨(R Z935 u86 86),Z4158,(R Z935 u86 86),(R Z935 u86 86)⟩,⟨Z1773,Z5135,Z1773,Z1773⟩,⟨Z2558,Z6046,Z2558,Z2558⟩⟩,⟨⟨(R u65 Z434 65),Z3385,Z7178,(R u65 Z434 65)⟩,⟨Z1180,(R Z4348 u86 86),Z1180,Z1180⟩,⟨(R u37 Z1962 37),Z5331,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2667,(R Z6616 u104 104),Z2667,Z2667⟩⟩,⟨⟨Z647,Z3620,Z7399,Z647⟩,⟨(R u91 Z1380 91),Z4534,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2205 108),(R Z5480 u86 86),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u56 Z2864 56),(R (R Z6775 u4 4) u68 68),(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩,⟨⟨Z774,Z3859,(R Z7661 u104 104),Z774⟩,⟨(R u27 Z1560 27),Z4690,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2376,Z5776,Z2376,Z2376⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R (R Z6860 u4 4) u68 68) u104 104),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u56 Z3272 56),Z7005,(R u65 Z71 65)⟩,⟨Z1002,Z4204,Z1002,Z1002⟩,⟨Z1824,Z5162,Z1824,Z1824⟩,⟨Z2584,Z6176,Z2584,Z2584⟩⟩,⟨⟨Z488,Z3447,Z7209,Z488⟩,⟨(R u8 Z1207 8),Z4402,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u8 Z2029 8),Z5379,(R u8 Z2029 8),(R u8 Z2029 8)⟩,⟨(R Z2699 u120 120),(R (R Z6719 u4 4) u68 68),(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨Z689,Z3670,(R Z7463 u104 104),Z689⟩,⟨(R u27 Z1397 27),Z4572,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2262 108),Z5530,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u56 Z2881 56),(R (R (R Z6793 u4 4) u68 68) u85 85),(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨(R u8 Z791 8),Z3881,(R Z7746 u104 104),(R u8 Z791 8)⟩,⟨(R u91 Z1598 91),Z5014,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2418,Z5850,Z2418,Z2418⟩,⟨(R u108 Z3098 108),(R (R Z6882 u4 4) u68 68),(R u108 Z3098 108),(R u108 Z3098 108)⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3294,Z7031,(R u101 (R u65 Z233 65) 101)⟩,⟨(R Z1039 u68 68),(R Z4256 u86 86),(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R u101 Z1892 101),(R Z5193 u86 86),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2623,Z6364,Z2623,Z2623⟩⟩,⟨⟨(R u91 Z546 91),Z3519,(R Z7271 u104 104),(R u91 Z546 91)⟩,⟨(R (R (R Z1250 u72 72) u86 86) u120 120),Z4444,(R (R (R Z1250 u72 72) u86 86) u120 120),(R (R (R Z1250 u72 72) u86 86) u120 120)⟩,⟨Z2135,Z5409,Z2135,Z2135⟩,⟨(R u56 Z2768 56),(R (R Z6738 u4 4) u68 68),(R u56 Z2768 56),(R u56 Z2768 56)⟩⟩,⟨⟨(R u94 Z713 94),Z3749,(R Z7523 u104 104),(R u94 Z713 94)⟩,⟨(R u91 Z1429 91),Z4614,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u37 Z2281 37),Z5677,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z2939 121),(R (R (R Z6813 u4 4) u68 68) u85 85),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z822,Z4084,(R Z7809 u104 104),Z822⟩,⟨(R u94 Z1643 94),Z5080,(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨Z2445,(R (R Z5970 u4 4) u68 68),Z2445,Z2445⟩,⟨Z3161,Z6914,Z3161,Z3161⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u94 Z3202 94),Z6943,(R u65 Z19 65)⟩,⟨Z911,Z4134,Z911,Z911⟩,⟨Z1735,Z5103,Z1735,Z1735⟩,⟨(R u121 Z2516 121),(R (R Z6014 u4 4) u68 68),(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨(R u8 Z355 8),Z3331,Z7116,(R u8 Z355 8)⟩,⟨Z1114,Z4310,Z1114,Z1114⟩,⟨(R u37 Z1913 37),Z5296,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨Z2655,Z6484,Z2655,Z2655⟩⟩,⟨⟨(R u108 Z604 108),Z3579,(R Z7362 u104 104),(R u108 Z604 108)⟩,⟨(R u94 Z1350 94),Z4508,(R u94 Z1350 94),(R u94 Z1350 94)⟩,⟨Z2163,(R Z5465 u86 86),Z2163,Z2163⟩,⟨Z2850,(R (R Z6761 u4 4) u68 68),Z2850,Z2850⟩⟩,⟨⟨Z759,Z3816,(R (R Z7608 u85 85) u104 104),Z759⟩,⟨(R u94 Z1542 94),Z4664,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨Z2346,Z5756,Z2346,Z2346⟩,⟨(R u121 Z2975 121),(R (R Z6846 u4 4) u68 68),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩⟩,⟨⟨⟨Z35,Z3259,Z6976,Z35⟩,⟨(R u27 Z954 27),Z4166,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1791,Z5147,Z1791,Z1791⟩,⟨Z2568,Z6068,Z2568,Z2568⟩⟩,⟨⟨(R u65 Z447 65),Z3417,Z7188,(R u65 Z447 65)⟩,⟨Z1184,(R Z4362 u86 86),Z1184,Z1184⟩,⟨(R u37 Z1972 37),Z5342,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2681,(R Z6628 u104 104),Z2681,Z2681⟩⟩,⟨⟨Z669,Z3637,(R Z7421 u85 85),Z669⟩,⟨(R u91 Z1384 91),Z4546,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2250 108),(R Z5487 u86 86),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u56 Z2868 56),(R (R Z6779 u4 4) u68 68),(R u56 Z2868 56),(R u56 Z2868 56)⟩⟩,⟨⟨Z778,Z3863,(R Z7665 u104 104),Z778⟩,⟨(R u27 Z1570 27),Z4702,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2380,Z5788,Z2380,Z2380⟩,⟨Z3052,(R (R Z6870 u4 4) u68 68),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3276,(R Z7011 u104 104),(R u1 Z103 1)⟩,⟨(R Z1014 u4 4),Z4214,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R u108 Z1852 108),Z5171,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2588,Z6260,Z2588,Z2588⟩⟩,⟨⟨Z506,Z3465,(R Z7230 u104 104),Z506⟩,⟨Z1212,Z4416,Z1212,Z1212⟩,⟨(R u57 Z2067 57),Z5385,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u37 Z2716 37),(R (R Z6725 u4 4) u68 68),(R u37 Z2716 37),(R u37 Z2716 37)⟩⟩,⟨⟨Z701,Z3713,Z7474,Z701⟩,⟨(R u27 Z1401 27),Z4584,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2266 108),Z5557,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u57 Z2917 57),(R (R (R Z6798 u4 4) u68 68) u104 104),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u8 Z795 8),Z3886,Z7759,(R u8 Z795 8)⟩,⟨(R Z1627 u30 30),Z5063,(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨Z2429,Z5866,Z2429,Z2429⟩,⟨(R u57 Z3110 57),Z6886,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩⟩,⟨⟨⟨Z272,Z3303,Z7037,Z272⟩,⟨Z1047,Z4272,Z1047,Z1047⟩,⟨(R u101 Z1896 101),Z5206,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2632,Z6394,Z2632,Z2632⟩⟩,⟨⟨(R u91 Z555 91),Z3530,Z7282,(R u91 Z555 91)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4458,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2142,Z5417,Z2142,Z2142⟩,⟨Z2796,(R (R Z6743 u4 4) u68 68),Z2796,Z2796⟩⟩,⟨⟨(R u94 Z717 94),Z3756,(R Z7541 u104 104),(R u94 Z717 94)⟩,⟨Z1461,Z4622,Z1461,Z1461⟩,⟨(R u101 Z2304 101),Z5696,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2943 121),(R (R (R Z6817 u4 4) u68 68) u85 85),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z827 u72 72),Z4094,(R Z7813 u104 104),(R Z827 u72 72)⟩,⟨(R u94 Z1647 94),Z5085,(R u94 Z1647 94),(R u94 Z1647 94)⟩,⟨Z2455,(R (R (R Z5978 u4 4) u68 68) u85 85),Z2455,Z2455⟩,⟨(R Z3182 u30 30),(R Z6919 u85 85),(R Z3182 u30 30),(R Z3182 u30 30)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3211,(R Z6951 u104 104),(R u65 Z23 65)⟩,⟨Z924,Z4142,Z924,Z924⟩,⟨Z1755,Z5110,Z1755,Z1755⟩,⟨(R u121 Z2529 121),(R (R Z6022 u4 4) u68 68),(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨(R u8 Z362 8),Z3341,Z7140,(R u8 Z362 8)⟩,⟨Z1151,(R Z4328 u86 86),Z1151,Z1151⟩,⟨(R u101 Z1937 101),Z5312,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u56 Z2659 56),Z6556,(R u56 Z2659 56),(R u56 Z2659 56)⟩⟩,⟨⟨Z618,Z3594,(R Z7372 u104 104),Z618⟩,⟨(R u27 Z1363 27),Z4518,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R Z2193 u44 44),(R Z5470 u86 86),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R Z2855 u120 120),(R (R Z6765 u4 4) u68 68),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨Z764,Z3829,(R Z7620 u85 85),Z764⟩,⟨(R u94 Z1549 94),Z4670,(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨Z2353,Z5766,Z2353,Z2353⟩,⟨(R u121 Z2979 121),(R (R Z6851 u4 4) u68 68),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3264,Z6980,(R u1 Z43 1)⟩,⟨(R u91 Z971 91),Z4178,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1812,Z5152,Z1812,Z1812⟩,⟨Z2574,Z6092,Z2574,Z2574⟩⟩,⟨⟨Z471,Z3434,(R Z7194 u104 104),Z471⟩,⟨(R Z1196 u85 85),Z4370,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u101 Z1996 101),Z5360,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2688,Z6708,Z2688,Z2688⟩⟩,⟨⟨Z673,Z3644,Z7431,Z673⟩,⟨(R u91 Z1389 91),Z4554,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2254 108),(R Z5493 u86 86),(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u56 Z2872 56),(R (R Z6784 u4 4) u68 68),(R u56 Z2872 56),(R u56 Z2872 56)⟩⟩,⟨⟨(R u8 Z782 8),Z3873,Z7683,(R u8 Z782 8)⟩,⟨(R u91 Z1584 91),Z4722,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2389,Z5814,Z2389,Z2389⟩,⟨(R Z3076 u44 44),(R (R Z6874 u4 4) u68 68),(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3280,(R Z7015 u104 104),(R u65 Z129 65)⟩,⟨Z1022,Z4232,Z1022,Z1022⟩,⟨(R u37 Z1878 37),Z5176,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2592,Z6288,Z2592,Z2592⟩⟩,⟨⟨Z510,Z3495,Z7253,Z510⟩,⟨(R u56 (R u8 Z1217 8) 56),Z4426,(R u56 (R u8 Z1217 8) 56),(R u56 (R u8 Z1217 8) 56)⟩,⟨(R u121 Z2102 121),Z5390,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u101 Z2738 101),(R (R Z6729 u4 4) u68 68),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u94 Z705 94),Z3719,Z7482,(R u94 Z705 94)⟩,⟨(R u91 Z1421 91),Z4588,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2270 108),Z5584,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u121 Z2930 121),(R (R Z6803 u4 4) u68 68),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z806,Z4058,(R Z7774 u104 104),Z806⟩,⟨Z1631,Z5071,Z1631,Z1631⟩,⟨Z2433,(R (R Z5956 u4 4) u68 68),Z2433,Z2433⟩,⟨(R u121 Z3136 121),Z6901,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩,⟨⟨⟨(R (R Z297 u72 72) u86 86),(R Z3312 u120 120),Z7051,(R (R Z297 u72 72) u86 86)⟩,⟨Z1066,Z4282,Z1066,Z1066⟩,⟨(R u101 Z1901 101),(R Z5215 u86 86),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2642,(R Z6414 u85 85),Z2642,Z2642⟩⟩,⟨⟨Z565,Z3539,Z7297,Z565⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4466,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2148,(R Z5429 u86 86),Z2148,Z2148⟩,⟨(R (R Z2803 u86 86) u120 120),(R (R Z6747 u4 4) u68 68),(R (R Z2803 u86 86) u120 120),(R (R Z2803 u86 86) u120 120)⟩⟩,⟨⟨Z728,Z3762,(R Z7545 u104 104),Z728⟩,⟨(R Z1470 u30 30),Z4630,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u101 Z2313 101),Z5706,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 Z2947 57),(R (R Z6823 u4 4) u68 68),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z836 1),Z4110,Z7849,(R u1 Z836 1)⟩,⟨Z1651,(R Z5089 u86 86),Z1651,Z1651⟩,⟨Z2465,(R (R Z5990 u4 4) u68 68),Z2465,Z2465⟩,⟨Z3187,(R Z6924 u104 104),Z3187,Z3187⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3195,Z6934,(R u1 Z9 1)⟩,⟨Z892,Z4122,Z892,Z892⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z5094 u86 86),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u108 Z2474 108),(R (R (R Z5998 u4 4) u68 68) u104 104),(R u108 Z2474 108),(R u108 Z2474 108)⟩⟩,⟨⟨Z326,Z3317,(R Z7082 u85 85),Z326⟩,⟨Z1099,Z4292,Z1099,Z1099⟩,⟨(R u37 Z1906 37),Z5256,(R u37 Z1906 37),(R u37 Z1906 37)⟩,⟨(R u56 Z2648 56),(R Z6444 u85 85),(R u56 Z2648 56),(R u56 Z2648 56)⟩⟩,⟨⟨(R (R Z589 u4 4) u44 44),Z3568,(R Z7312 u104 104),(R (R Z589 u4 4) u44 44)⟩,⟨(R Z1328 u30 30),Z4478,(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨(R u108 Z2156 108),(R Z5447 u86 86),(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u56 Z2808 56),(R (R Z6752 u4 4) u68 68),(R u56 Z2808 56),(R u56 Z2808 56)⟩⟩,⟨⟨Z751,Z3784,(R Z7572 u85 85),Z751⟩,⟨(R u94 Z1527 94),Z4646,(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨Z2325,Z5735,Z2325,Z2325⟩,⟨(R u57 Z2952 57),(R (R Z6828 u4 4) u68 68),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3241,(R Z6965 u85 85),(R u65 Z28 65)⟩,⟨(R Z932 u86 86),Z4152,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1763,Z5129,Z1763,Z1763⟩,⟨Z2553,Z6034,Z2553,Z2553⟩⟩,⟨⟨(R u8 Z373 8),Z3380,(R Z7149 u104 104),(R u8 Z373 8)⟩,⟨Z1169,(R Z4338 u86 86),Z1169,Z1169⟩,⟨(R u37 Z1959 37),(R Z5320 u86 86),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u56 Z2664 56),(R Z6608 u104 104),(R u56 Z2664 56),(R u56 Z2664 56)⟩⟩,⟨⟨Z642,Z3615,Z7383,Z642⟩,⟨(R u27 Z1377 27),Z4528,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2200 108),(R Z5476 u86 86),(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨(R u56 Z2861 56),(R (R (R Z6771 u4 4) u68 68) u104 104),(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩,⟨⟨Z771,Z3841,Z7650,Z771⟩,⟨(R u27 Z1554 27),Z4684,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2371,Z5772,Z2371,Z2371⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R (R Z6857 u4 4) u68 68) u104 104),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u56 Z3269 56),Z6997,(R u65 Z68 65)⟩,⟨(R u91 Z982 91),Z4188,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1818,Z5158,Z1818,Z1818⟩,⟨Z2581,Z6136,Z2581,Z2581⟩⟩,⟨⟨Z481,Z3443,Z7200,Z481⟩,⟨Z1202,Z4386,Z1202,Z1202⟩,⟨(R Z2009 u104 104),Z5375,(R Z2009 u104 104),(R Z2009 u104 104)⟩,⟨(R Z2696 u120 120),(R (R Z6716 u4 4) u68 68),(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨Z682,Z3665,(R Z7453 u104 104),Z682⟩,⟨Z1394,Z4566,Z1394,Z1394⟩,⟨(R u108 Z2259 108),(R Z5506 u86 86),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u56 Z2877 56),(R (R Z6790 u4 4) u68 68),(R u56 Z2877 56),(R u56 Z2877 56)⟩⟩,⟨⟨(R u8 Z788 8),Z3878,(R Z7743 u104 104),(R u8 Z788 8)⟩,⟨(R u91 Z1592 91),Z4732,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2406,Z5835,Z2406,Z2406⟩,⟨(R u108 Z3095 108),(R (R Z6879 u4 4) u68 68),(R u108 Z3095 108),(R u108 Z3095 108)⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3287,Z7027,(R u37 (R u1 Z212 1) 37)⟩,⟨(R Z1036 u68 68),Z4248,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R u101 Z1889 101),Z5190,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2618,Z6348,Z2618,Z2618⟩⟩,⟨⟨(R u27 Z531 27),Z3514,(R Z7268 u104 104),(R u27 Z531 27)⟩,⟨Z1232,Z4438,Z1232,Z1232⟩,⟨Z2122,Z5402,Z2122,Z2122⟩,⟨Z2758,(R (R Z6734 u4 4) u68 68),Z2758,Z2758⟩⟩,⟨⟨Z710,Z3745,(R Z7504 u104 104),Z710⟩,⟨(R u91 Z1426 91),Z4602,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u108 Z2275 108),Z5670,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u121 Z2935 121),(R (R (R Z6809 u4 4) u68 68) u85 85),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z815,Z4078,(R Z7804 u104 104),Z815⟩,⟨Z1640,Z5077,Z1640,Z1640⟩,⟨Z2439,(R (R Z5964 u4 4) u68 68),Z2439,Z2439⟩,⟨(R u121 Z3144 121),(R Z6909 u104 104),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u94 Z3199 94),Z6940,(R u1 Z16 1)⟩,⟨Z901,(R Z4130 u86 86),Z901,Z901⟩,⟨Z1712,(R Z5099 u86 86),Z1712,Z1712⟩,⟨Z2488,(R (R Z6008 u4 4) u68 68),Z2488,Z2488⟩⟩,⟨⟨(R Z349 u72 72),Z3325,Z7109,(R Z349 u72 72)⟩,⟨Z1107,Z4304,Z1107,Z1107⟩,⟨(R u37 Z1910 37),Z5282,(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨(R u56 Z2652 56),(R Z6464 u104 104),(R u56 Z2652 56),(R u56 Z2652 56)⟩⟩,⟨⟨(R u108 Z595 108),Z3574,(R Z7354 u104 104),(R u108 Z595 108)⟩,⟨(R u94 Z1344 94),Z4502,(R u94 Z1344 94),(R u94 Z1344 94)⟩,⟨Z2160,(R Z5453 u86 86),Z2160,Z2160⟩,⟨Z2824,(R (R Z6758 u4 4) u68 68),Z2824,Z2824⟩⟩,⟨⟨Z755,Z3792,(R (R Z7597 u85 85) u104 104),Z755⟩,⟨(R u94 Z1536 94),Z4654,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨Z2341,Z5751,Z2341,Z2341⟩,⟨(R u57 Z2956 57),(R (R Z6843 u4 4) u68 68),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3252,Z6972,(R u65 Z32 65)⟩,⟨Z936,Z4160,Z936,Z936⟩,⟨Z1786,Z5136,Z1786,Z1786⟩,⟨Z2560,Z6056,Z2560,Z2560⟩⟩,⟨⟨(R u65 Z437 65),Z3386,(R Z7180 u104 104),(R u65 Z437 65)⟩,⟨Z1181,(R Z4352 u86 86),Z1181,Z1181⟩,⟨(R u37 Z1969 37),Z5332,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2675,(R Z6618 u104 104),Z2675,Z2675⟩⟩,⟨⟨Z665,Z3632,(R Z7403 u104 104),Z665⟩,⟨(R u91 Z1381 91),Z4536,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2207,(R Z5481 u86 86),Z2207,Z2207⟩,⟨(R u56 Z2865 56),(R (R Z6776 u4 4) u68 68),(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨Z775,Z3860,(R Z7662 u104 104),Z775⟩,⟨(R u27 Z1564 27),Z4692,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2377,Z5778,Z2377,Z2377⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R (R Z6861 u4 4) u68 68) u104 104),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),(R u56 Z3273 56),Z7007,(R Z87 u68 68)⟩,⟨Z1011,Z4208,Z1011,Z1011⟩,⟨Z1830,Z5163,Z1830,Z1830⟩,⟨Z2585,Z6188,Z2585,Z2585⟩⟩,⟨⟨Z497,Z3449,Z7211,Z497⟩,⟨(R u56 Z1208 56),Z4410,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u56 (R u8 Z2030 8) 56),Z5380,(R u56 (R u8 Z2030 8) 56),(R u56 (R u8 Z2030 8) 56)⟩,⟨Z2700,(R (R Z6721 u4 4) u68 68),Z2700,Z2700⟩⟩,⟨⟨Z698,Z3707,(R Z7464 u104 104),Z698⟩,⟨(R u27 Z1398 27),Z4578,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2263 108),Z5544,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u56 Z2884 56),(R (R Z6794 u4 4) u68 68),(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R u8 Z792 8),Z3882,(R Z7747 u104 104),(R u8 Z792 8)⟩,⟨Z1603,Z5020,Z1603,Z1603⟩,⟨Z2420,Z5851,Z2420,Z2420⟩,⟨Z3100,(R (R Z6883 u4 4) u68 68),Z3100,Z3100⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3297,Z7032,(R u101 (R u65 Z238 65) 101)⟩,⟨(R Z1040 u68 68),Z4260,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨(R u101 Z1893 101),Z5198,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2626,Z6366,Z2626,Z2626⟩⟩,⟨⟨(R u91 Z548 91),Z3521,Z7278,(R u91 Z548 91)⟩,⟨(R (R (R Z1251 u72 72) u86 86) u120 120),Z4446,(R (R (R Z1251 u72 72) u86 86) u120 120),(R (R (R Z1251 u72 72) u86 86) u120 120)⟩,⟨(R Z2138 u44 44),Z5410,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨Z2771,(R (R Z6739 u4 4) u68 68),Z2771,Z2771⟩⟩,⟨⟨(R u94 Z714 94),Z3750,Z7525,(R u94 Z714 94)⟩,⟨(R u91 Z1430 91),Z4616,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u37 Z2285 37),Z5678,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2940 121),(R (R (R Z6814 u4 4) u68 68) u85 85),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z824 u72 72),Z4086,(R Z7810 u104 104),(R Z824 u72 72)⟩,⟨(R u94 Z1644 94),Z5081,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨Z2449,(R (R Z5972 u4 4) u68 68),Z2449,Z2449⟩,⟨Z3172,Z6915,Z3172,Z3172⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u94 Z3203 94),Z6944,(R u65 Z20 65)⟩,⟨Z913,Z4136,Z913,Z913⟩,⟨Z1737,Z5105,Z1737,Z1737⟩,⟨(R u121 Z2519 121),(R (R Z6016 u4 4) u68 68),(R u121 Z2519 121),(R u121 Z2519 121)⟩⟩,⟨⟨(R u8 Z356 8),Z3333,(R Z7129 u104 104),(R u8 Z356 8)⟩,⟨(R Z1117 u30 30),Z4312,(R Z1117 u30 30),(R Z1117 u30 30)⟩,⟨(R u37 Z1914 37),Z5301,(R u37 Z1914 37),(R u37 Z1914 37)⟩,⟨Z2656,(R Z6538 u104 104),Z2656,Z2656⟩⟩,⟨⟨(R u108 Z607 108),Z3589,Z7366,(R u108 Z607 108)⟩,⟨(R u94 Z1351 94),Z4512,(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨Z2168,(R Z5466 u86 86),Z2168,Z2168⟩,⟨Z2852,(R (R Z6762 u4 4) u68 68),Z2852,Z2852⟩⟩,⟨⟨Z760,Z3817,(R (R Z7609 u85 85) u104 104),Z760⟩,⟨(R u94 Z1545 94),Z4666,(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨Z2348,Z5758,Z2348,Z2348⟩,⟨(R u121 Z2976 121),(R (R Z6847 u4 4) u68 68),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3260,Z6977,(R u1 Z40 1)⟩,⟨(R u91 Z964 91),Z4168,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1799,Z5148,Z1799,Z1799⟩,⟨Z2570,(R Z6070 u104 104),Z2570,Z2570⟩⟩,⟨⟨(R u65 Z450 65),Z3420,(R Z7189 u85 85),(R u65 Z450 65)⟩,⟨Z1193,(R Z4364 u86 86),Z1193,Z1193⟩,⟨(R u37 Z1973 37),Z5353,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2682,Z6656,Z2682,Z2682⟩⟩,⟨⟨Z670,Z3639,(R Z7426 u104 104),Z670⟩,⟨(R u91 Z1385 91),Z4548,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2251 108),(R Z5488 u86 86),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u56 Z2869 56),(R (R (R Z6780 u4 4) u68 68) u85 85),(R u56 Z2869 56),(R u56 Z2869 56)⟩⟩,⟨⟨(R u8 Z779 8),Z3864,Z7673,(R u8 Z779 8)⟩,⟨(R u27 Z1571 27),Z4704,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2381,Z5796,Z2381,Z2381⟩,⟨(R Z3073 u44 44),(R (R Z6871 u4 4) u68 68),(R Z3073 u44 44),(R Z3073 u44 44)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3277,(R Z7012 u104 104),(R u65 Z125 65)⟩,⟨(R Z1015 u4 4),Z4218,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R u108 Z1858 108),Z5172,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2589,(R Z6262 u104 104),Z2589,Z2589⟩⟩,⟨⟨Z507,Z3469,Z7232,Z507⟩,⟨(R u8 Z1213 8),Z4418,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u121 Z2093 121),Z5387,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u101 Z2729 101),(R (R Z6726 u4 4) u68 68),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z702,Z3715,Z7475,Z702⟩,⟨(R u27 Z1402 27),Z4585,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2267 108),Z5564,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u57 Z2924 57),(R (R Z6800 u4 4) u68 68),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z796,Z3888,(R Z7770 u104 104),Z796⟩,⟨(R Z1628 u30 30),Z5065,(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨Z2430,Z5868,Z2430,Z2430⟩,⟨(R u57 Z3112 57),Z6892,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨(R (R Z294 u72 72) u86 86),Z3306,Z7038,(R (R Z294 u72 72) u86 86)⟩,⟨Z1051,Z4274,Z1051,Z1051⟩,⟨(R u101 Z1897 101),(R Z5212 u86 86),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2633,Z6400,Z2633,Z2633⟩⟩,⟨⟨(R u91 Z557 91),Z3531,Z7285,(R u91 Z557 91)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4460,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2144 108),(R Z5422 u86 86),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R Z2800 u120 120),(R (R Z6744 u4 4) u68 68),(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨Z719,Z3757,(R Z7542 u104 104),Z719⟩,⟨Z1467,Z4624,Z1467,Z1467⟩,⟨(R u101 Z2307 101),Z5699,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2944 121),(R (R Z6819 u4 4) u68 68),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z828 u72 72),Z4096,(R Z7814 u104 104),(R Z828 u72 72)⟩,⟨(R u94 Z1648 94),Z5086,(R u94 Z1648 94),(R u94 Z1648 94)⟩,⟨(R Z2460 u44 44),(R (R (R Z5980 u4 4) u68 68) u85 85),(R Z2460 u44 44),(R Z2460 u44 44)⟩,⟨(R Z3183 u30 30),Z6920,(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3219,Z6953,(R u65 Z24 65)⟩,⟨Z925,Z4144,Z925,Z925⟩,⟨Z1759,Z5112,Z1759,Z1759⟩,⟨Z2537,(R (R Z6024 u4 4) u68 68),Z2537,Z2537⟩⟩,⟨⟨(R u8 Z363 8),Z3372,Z7141,(R u8 Z363 8)⟩,⟨Z1152,(R Z4330 u86 86),Z1152,Z1152⟩,⟨(R u101 Z1938 101),(R Z5315 u86 86),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u56 Z2660 56),Z6564,(R u56 Z2660 56),(R u56 Z2660 56)⟩⟩,⟨⟨Z621,Z3595,(R Z7373 u104 104),Z621⟩,⟨(R u27 Z1364 27),Z4520,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R Z2194 u44 44),(R Z5471 u86 86),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R Z2856 u120 120),(R (R (R Z6766 u4 4) u68 68) u85 85),(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨Z765,Z3830,(R Z7627 u85 85),Z765⟩,⟨(R u94 (R Z1550 u86 86) 94),Z4672,(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨Z2354,Z5767,Z2354,Z2354⟩,⟨(R u121 Z2980 121),(R (R Z6852 u4 4) u68 68),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3265,Z6981,(R u1 Z44 1)⟩,⟨(R u91 Z973 91),Z4180,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1813,Z5154,Z1813,Z1813⟩,⟨Z2577,Z6094,Z2577,Z2577⟩⟩,⟨⟨Z472,Z3436,Z7196,Z472⟩,⟨(R Z1197 u85 85),Z4372,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u101 Z1997 101),Z5361,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2689,Z6712,Z2689,Z2689⟩⟩,⟨⟨Z675,Z3645,Z7432,Z675⟩,⟨(R u91 Z1390 91),Z4558,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2255 108),(R Z5496 u86 86),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u56 Z2873 56),(R (R (R Z6785 u4 4) u68 68) u104 104),(R u56 Z2873 56),(R u56 Z2873 56)⟩⟩,⟨⟨Z783,Z3874,Z7736,Z783⟩,⟨(R u91 Z1585 91),Z4724,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2392,Z5815,Z2392,Z2392⟩,⟨(R Z3077 u44 44),(R (R Z6875 u4 4) u68 68),(R Z3077 u44 44),(R Z3077 u44 44)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u56 Z3281 56),Z7022,(R u65 Z130 65)⟩,⟨Z1026,Z4234,Z1026,Z1026⟩,⟨(R u37 Z1879 37),Z5177,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2593,Z6304,Z2593,Z2593⟩⟩,⟨⟨Z511,Z3496,Z7255,Z511⟩,⟨(R u8 Z1218 8),Z4428,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u121 Z2106 121),Z5394,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u101 Z2740 101),(R (R Z6730 u4 4) u68 68),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z706,Z3721,(R Z7489 u85 85),Z706⟩,⟨(R u91 Z1422 91),Z4590,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2271 108),Z5586,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u121 Z2931 121),(R (R Z6804 u4 4) u68 68),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z807,(R Z4062 u86 86),(R Z7775 u104 104),Z807⟩,⟨(R Z1632 u30 30),Z5072,(R Z1632 u30 30),(R Z1632 u30 30)⟩,⟨Z2434,(R (R Z5958 u4 4) u68 68),Z2434,Z2434⟩,⟨(R u121 Z3137 121),Z6902,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩,⟨⟨⟨Z300,Z3313,(R Z7060 u104 104),Z300⟩,⟨Z1067,Z4284,Z1067,Z1067⟩,⟨(R u101 Z1902 101),(R Z5219 u86 86),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2644,(R (R Z6418 u85 85) u104 104),Z2644,Z2644⟩⟩,⟨⟨Z566,Z3540,Z7298,Z566⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4468,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2150,(R Z5437 u86 86),Z2150,Z2150⟩,⟨(R Z2804 u86 86),(R (R Z6748 u4 4) u68 68),(R Z2804 u86 86),(R Z2804 u86 86)⟩⟩,⟨⟨Z733,Z3763,Z7553,Z733⟩,⟨(R u94 Z1476 94),Z4638,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R u101 Z2316 101),Z5707,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 Z2948 57),(R (R Z6824 u4 4) u68 68),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z859 65),Z4114,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1652,(R Z5090 u86 86),Z1652,Z1652⟩,⟨(R u108 Z2467 108),(R (R Z5992 u4 4) u68 68),(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨(R u94 Z3188 94),Z6926,(R u94 Z3188 94),(R u94 Z3188 94)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3196,Z6936,(R u1 Z10 1)⟩,⟨Z894,Z4123,Z894,Z894⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5095 u86 86),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2477,(R (R (R Z5999 u4 4) u68 68) u104 104),Z2477,Z2477⟩⟩,⟨⟨Z343,Z3320,Z7083,Z343⟩,⟨Z1101,Z4294,Z1101,Z1101⟩,⟨(R u37 Z1907 37),Z5275,(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨Z2649,(R Z6448 u85 85),Z2649,Z2649⟩⟩,⟨⟨(R (R Z590 u4 4) u44 44),Z3569,(R Z7320 u85 85),(R (R Z590 u4 4) u44 44)⟩,⟨(R Z1329 u30 30),Z4482,(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨(R u108 Z2157 108),(R Z5448 u86 86),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u56 Z2811 56),(R (R Z6754 u4 4) u68 68),(R u56 Z2811 56),(R u56 Z2811 56)⟩⟩,⟨⟨Z752,Z3786,(R Z7575 u85 85),Z752⟩,⟨(R u94 Z1529 94),Z4648,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨Z2329,Z5737,Z2329,Z2329⟩,⟨(R u57 Z2953 57),(R (R Z6839 u4 4) u68 68),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3245,(R Z6967 u85 85),(R u65 Z29 65)⟩,⟨Z933,Z4154,Z933,Z933⟩,⟨Z1765,Z5131,Z1765,Z1765⟩,⟨Z2554,Z6036,Z2554,Z2554⟩⟩,⟨⟨Z406,Z3382,(R Z7151 u104 104),Z406⟩,⟨Z1170,(R Z4342 u86 86),Z1170,Z1170⟩,⟨(R u37 Z1960 37),(R Z5325 u86 86),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u56 Z2665 56),(R Z6610 u104 104),(R u56 Z2665 56),(R u56 Z2665 56)⟩⟩,⟨⟨Z643,Z3616,Z7384,Z643⟩,⟨(R u91 Z1378 91),Z4530,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2201 108),(R Z5478 u86 86),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u56 Z2862 56),(R (R Z6773 u4 4) u68 68),(R u56 Z2862 56),(R u56 Z2862 56)⟩⟩,⟨⟨Z772,Z3854,(R Z7652 u104 104),Z772⟩,⟨(R u27 Z1558 27),Z4686,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2372,Z5773,Z2372,Z2372⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R (R Z6858 u4 4) u68 68) u104 104),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3270,Z6998,(R u65 Z69 65)⟩,⟨Z985,Z4190,Z985,Z985⟩,⟨Z1819,Z5159,Z1819,Z1819⟩,⟨Z2582,(R Z6138 u104 104),Z2582,Z2582⟩⟩,⟨⟨Z484,Z3445,Z7205,Z484⟩,⟨(R u8 Z1204 8),Z4390,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u8 Z2018 8),Z5376,(R u8 Z2018 8),(R u8 Z2018 8)⟩,⟨Z2697,(R (R Z6717 u4 4) u68 68),Z2697,Z2697⟩⟩,⟨⟨Z684,Z3666,Z7457,Z684⟩,⟨(R u27 Z1395 27),Z4568,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2260 108),(R Z5507 u86 86),(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u56 Z2878 56),(R (R Z6791 u4 4) u68 68),(R u56 Z2878 56),(R u56 Z2878 56)⟩⟩,⟨⟨Z789,Z3879,(R Z7744 u104 104),Z789⟩,⟨(R u91 Z1596 91),Z4920,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2409,Z5837,Z2409,Z2409⟩,⟨Z3096,(R (R Z6880 u4 4) u68 68),Z3096,Z3096⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z213 1) 37),Z3291,Z7029,(R u37 (R u1 Z213 1) 37)⟩,⟨Z1037,Z4250,Z1037,Z1037⟩,⟨(R u101 Z1890 101),Z5191,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2619,(R Z6350 u85 85),Z2619,Z2619⟩⟩,⟨⟨(R u91 Z541 91),Z3515,(R Z7269 u104 104),(R u91 Z541 91)⟩,⟨(R (R Z1248 u72 72) u86 86),Z4440,(R (R Z1248 u72 72) u86 86),(R (R Z1248 u72 72) u86 86)⟩,⟨Z2126,Z5403,Z2126,Z2126⟩,⟨(R u56 Z2764 56),(R (R (R Z6735 u4 4) u68 68) u85 85),(R u56 Z2764 56),(R u56 Z2764 56)⟩⟩,⟨⟨(R u94 Z711 94),Z3746,Z7506,(R u94 Z711 94)⟩,⟨(R u91 Z1427 91),Z4610,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2276,Z5671,Z2276,Z2276⟩,⟨(R u121 Z2936 121),(R (R (R (R Z6810 u4 4) u68 68) u85 85) u104 104),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z816,Z4080,(R Z7806 u104 104),Z816⟩,⟨Z1641,Z5078,Z1641,Z1641⟩,⟨Z2443,(R (R Z5966 u4 4) u68 68),Z2443,Z2443⟩,⟨Z3155,Z6911,Z3155,Z3155⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u94 Z3200 94),Z6941,(R u1 Z17 1)⟩,⟨Z906,(R Z4131 u86 86),Z906,Z906⟩,⟨Z1726,(R Z5100 u86 86),Z1726,Z1726⟩,⟨(R u57 Z2490 57),(R (R Z6010 u4 4) u68 68),(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨(R Z350 u72 72),Z3326,Z7114,(R Z350 u72 72)⟩,⟨Z1108,Z4306,Z1108,Z1108⟩,⟨(R u37 Z1911 37),Z5283,(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨(R u56 Z2653 56),Z6472,(R u56 Z2653 56),(R u56 Z2653 56)⟩⟩,⟨⟨(R u108 Z598 108),Z3575,Z7357,(R u108 Z598 108)⟩,⟨(R u94 Z1345 94),Z4504,(R u94 Z1345 94),(R u94 Z1345 94)⟩,⟨Z2161,(R Z5457 u86 86),Z2161,Z2161⟩,⟨Z2845,(R (R Z6759 u4 4) u68 68),Z2845,Z2845⟩⟩,⟨⟨Z757,Z3810,(R (R Z7606 u85 85) u104 104),Z757⟩,⟨(R u94 Z1538 94),Z4656,(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨Z2342,Z5752,Z2342,Z2342⟩,⟨(R u121 Z2973 121),(R (R Z6844 u4 4) u68 68),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3257,Z6973,(R u65 Z33 65)⟩,⟨(R u27 Z941 27),Z4162,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1787,Z5137,Z1787,Z1787⟩,⟨Z2562,Z6064,Z2562,Z2562⟩⟩,⟨⟨(R u65 Z441 65),Z3412,Z7182,(R u65 Z441 65)⟩,⟨Z1182,(R Z4358 u86 86),Z1182,Z1182⟩,⟨(R u37 Z1970 37),Z5333,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2676,(R Z6622 u104 104),Z2676,Z2676⟩⟩,⟨⟨Z666,Z3633,Z7407,Z666⟩,⟨(R u91 Z1382 91),Z4542,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2211,(R Z5485 u86 86),Z2211,Z2211⟩,⟨(R u56 Z2866 56),(R (R Z6777 u4 4) u68 68),(R u56 Z2866 56),(R u56 Z2866 56)⟩⟩,⟨⟨Z776,Z3861,(R Z7663 u104 104),Z776⟩,⟨(R u27 Z1565 27),Z4698,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2378,Z5780,Z2378,Z2378⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R (R Z6862 u4 4) u68 68) u104 104),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩,⟨⟨⟨Z88,Z3274,Z7008,Z88⟩,⟨(R Z1012 u4 4),Z4210,(R Z1012 u4 4),(R Z1012 u4 4)⟩,⟨(R u108 Z1846 108),Z5165,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2586,(R Z6202 u104 104),Z2586,Z2586⟩⟩,⟨⟨Z499,Z3462,Z7212,Z499⟩,⟨(R u56 Z1210 56),Z4412,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u56 (R u8 Z2031 8) 56),Z5381,(R u56 (R u8 Z2031 8) 56),(R u56 (R u8 Z2031 8) 56)⟩,⟨(R u37 Z2703 37),(R (R Z6722 u4 4) u68 68),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z699,Z3708,(R Z7465 u104 104),Z699⟩,⟨(R u27 Z1399 27),Z4580,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2264 108),Z5550,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u56 Z2885 56),(R (R Z6796 u4 4) u68 68),(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨Z793,Z3883,Z7754,Z793⟩,⟨Z1606,Z5057,Z1606,Z1606⟩,⟨Z2424,Z5852,Z2424,Z2424⟩,⟨Z3105,Z6884,Z3105,Z3105⟩⟩⟩,⟨⟨⟨Z247,Z3300,Z7034,Z247⟩,⟨(R Z1041 u68 68),Z4262,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨(R u101 Z1894 101),Z5201,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2627,(R Z6370 u104 104),Z2627,Z2627⟩⟩,⟨⟨(R u91 Z550 91),Z3524,Z7279,(R u91 Z550 91)⟩,⟨(R (R Z1252 u72 72) u120 120),Z4450,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R Z2140 u44 44),Z5415,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨Z2778,(R (R (R Z6740 u4 4) u68 68) u104 104),Z2778,Z2778⟩⟩,⟨⟨Z715,Z3752,Z7527,Z715⟩,⟨Z1446,Z4618,Z1446,Z1446⟩,⟨(R u37 Z2291 37),Z5679,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2941 121),(R (R (R Z6815 u4 4) u68 68) u85 85),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z825 u72 72),Z4088,(R Z7811 u104 104),(R Z825 u72 72)⟩,⟨(R u94 Z1645 94),Z5082,(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨Z2450,(R (R Z5974 u4 4) u68 68),Z2450,Z2450⟩,⟨(R Z3180 u30 30),Z6916,(R Z3180 u30 30),(R Z3180 u30 30)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u94 Z3204 94),(R Z6946 u85 85),(R u65 Z21 65)⟩,⟨Z918,Z4138,Z918,Z918⟩,⟨Z1751,Z5106,Z1751,Z1751⟩,⟨(R u121 Z2523 121),(R (R Z6018 u4 4) u68 68),(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨(R u8 Z357 8),Z3337,Z7133,(R u8 Z357 8)⟩,⟨(R Z1121 u30 30),(R Z4320 u86 86),(R Z1121 u30 30),(R Z1121 u30 30)⟩,⟨(R u37 Z1915 37),Z5305,(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨Z2657,(R Z6540 u104 104),Z2657,Z2657⟩⟩,⟨⟨(R u108 Z610 108),Z3591,Z7368,(R u108 Z610 108)⟩,⟨(R u94 Z1352 94),Z4514,(R u94 Z1352 94),(R u94 Z1352 94)⟩,⟨Z2170,(R Z5467 u86 86),Z2170,Z2170⟩,⟨(R Z2853 u120 120),(R (R Z6763 u4 4) u68 68),(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨Z761,Z3823,(R (R Z7610 u85 85) u104 104),Z761⟩,⟨(R u94 (R Z1547 u86 86) 94),Z4668,(R u94 (R Z1547 u86 86) 94),(R u94 (R Z1547 u86 86) 94)⟩,⟨Z2350,Z5759,Z2350,Z2350⟩,⟨(R u121 Z2977 121),(R (R (R Z6848 u4 4) u68 68) u104 104),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3262,Z6978,(R u1 Z41 1)⟩,⟨(R u91 Z967 91),Z4170,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1801,Z5149,Z1801,Z1801⟩,⟨Z2571,(R Z6072 u104 104),Z2571,Z2571⟩⟩,⟨⟨Z455,Z3432,Z7190,Z455⟩,⟨Z1194,(R Z4366 u86 86),Z1194,Z1194⟩,⟨(R u37 Z1974 37),Z5354,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2683,Z6672,Z2683,Z2683⟩⟩,⟨⟨Z671,Z3641,Z7428,Z671⟩,⟨(R u91 Z1387 91),Z4550,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2252 108),(R Z5491 u86 86),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u56 Z2870 56),(R (R Z6781 u4 4) u68 68),(R u56 Z2870 56),(R u56 Z2870 56)⟩⟩,⟨⟨Z780,Z3866,Z7675,Z780⟩,⟨(R u27 Z1572 27),Z4706,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2382,Z5800,Z2382,Z2382⟩,⟨Z3074,(R (R Z6872 u4 4) u68 68),Z3074,Z3074⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u56 Z3278 56),(R Z7013 u104 104),(R u65 Z126 65)⟩,⟨Z1016,Z4222,Z1016,Z1016⟩,⟨(R (R Z1867 u68 68) u104 104),Z5173,(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨Z2590,(R Z6264 u104 104),Z2590,Z2590⟩⟩,⟨⟨Z508,Z3488,(R Z7249 u104 104),Z508⟩,⟨(R u56 Z1214 56),Z4420,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u121 Z2096 121),Z5388,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u101 Z2732 101),(R (R Z6727 u4 4) u68 68),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u94 Z703 94),Z3716,Z7477,(R u94 Z703 94)⟩,⟨(R u27 Z1403 27),Z4586,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2268 108),Z5570,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u57 Z2926 57),(R (R Z6801 u4 4) u68 68),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z800,Z4052,(R Z7771 u104 104),Z800⟩,⟨(R Z1629 u30 30),Z5066,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨Z2431,Z5872,Z2431,Z2431⟩,⟨(R u57 Z3118 57),(R Z6893 u104 104),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨(R Z295 u72 72),Z3309,Z7043,(R Z295 u72 72)⟩,⟨Z1063,Z4276,Z1063,Z1063⟩,⟨(R u101 Z1898 101),(R Z5213 u86 86),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2639,(R Z6410 u85 85),Z2639,Z2639⟩⟩,⟨⟨(R u91 Z558 91),Z3536,Z7293,(R u91 Z558 91)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4462,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2145 108),(R Z5424 u86 86),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R (R Z2801 u86 86) u120 120),(R (R Z6745 u4 4) u68 68),(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩⟩,⟨⟨Z724,Z3759,(R Z7543 u104 104),Z724⟩,⟨(R Z1468 u30 30),Z4626,(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u101 Z2310 101),Z5700,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2945 121),(R (R Z6820 u4 4) u68 68),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z829 u72 72),Z4098,(R Z7815 u104 104),(R Z829 u72 72)⟩,⟨Z1649,Z5087,Z1649,Z1649⟩,⟨(R Z2461 u44 44),(R (R Z5982 u4 4) u68 68),(R Z2461 u44 44),(R Z2461 u44 44)⟩,⟨(R Z3184 u30 30),Z6922,(R Z3184 u30 30),(R Z3184 u30 30)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3233,Z6956,(R u65 Z25 65)⟩,⟨Z929,Z4146,Z929,Z929⟩,⟨Z1760,Z5113,Z1760,Z1760⟩,⟨Z2541,(R (R Z6026 u4 4) u68 68),Z2541,Z2541⟩⟩,⟨⟨(R u8 Z367 8),Z3375,Z7144,(R u8 Z367 8)⟩,⟨Z1161,(R Z4332 u86 86),Z1161,Z1161⟩,⟨(R u101 Z1939 101),(R Z5317 u86 86),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2661,(R Z6570 u104 104),Z2661,Z2661⟩⟩,⟨⟨Z637,Z3596,(R Z7374 u104 104),Z637⟩,⟨(R u27 Z1365 27),Z4522,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R Z2195 u44 44),(R Z5472 u86 86),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R Z2857 u120 120),(R (R Z6767 u4 4) u68 68),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨Z766,Z3833,(R Z7644 u104 104),Z766⟩,⟨(R u94 (R Z1551 u86 86) 94),Z4674,(R u94 (R Z1551 u86 86) 94),(R u94 (R Z1551 u86 86) 94)⟩,⟨Z2355,Z5768,Z2355,Z2355⟩,⟨(R u121 Z2981 121),(R (R Z6853 u4 4) u68 68),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u56 Z3266 56),(R Z6993 u104 104),(R u1 Z45 1)⟩,⟨(R u91 Z977 91),Z4182,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1814,Z5155,Z1814,Z1814⟩,⟨Z2578,Z6096,Z2578,Z2578⟩⟩,⟨⟨Z475,Z3437,Z7197,Z475⟩,⟨(R Z1198 u85 85),Z4378,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u101 Z1998 101),Z5363,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2693,(R (R Z6713 u4 4) u68 68),Z2693,Z2693⟩⟩,⟨⟨Z676,Z3647,(R Z7445 u104 104),Z676⟩,⟨(R u91 Z1391 91),Z4562,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2256 108),(R Z5497 u86 86),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u56 Z2874 56),(R (R Z6787 u4 4) u68 68),(R u56 Z2874 56),(R u56 Z2874 56)⟩⟩,⟨⟨Z784,Z3875,Z7737,Z784⟩,⟨(R u91 Z1586 91),Z4726,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2401,Z5816,Z2401,Z2401⟩,⟨(R u108 Z3090 108),(R (R Z6876 u4 4) u68 68),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),(R u56 Z3282 56),Z7023,(R Z139 u68 68)⟩,⟨Z1028,Z4242,Z1028,Z1028⟩,⟨(R u37 Z1882 37),Z5181,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2594,(R Z6318 u104 104),Z2594,Z2594⟩⟩,⟨⟨Z512,Z3508,Z7263,Z512⟩,⟨(R u56 Z1219 56),Z4430,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u121 Z2109 121),Z5395,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R Z2748 u85 85),(R (R Z6731 u4 4) u68 68),(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R u94 Z707 94),Z3724,(R (R Z7493 u85 85) u104 104),(R u94 Z707 94)⟩,⟨(R u91 Z1423 91),Z4594,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u108 Z2272 108),Z5610,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u121 Z2932 121),(R (R Z6805 u4 4) u68 68),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z809,Z4070,Z7789,Z809⟩,⟨(R u94 Z1634 94),(R Z5073 u86 86),(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨Z2435,(R (R Z5960 u4 4) u68 68),Z2435,Z2435⟩,⟨(R u121 Z3138 121),(R Z6904 u85 85),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨(R u8 Z305 8),(R Z3314 u120 120),Z7072,(R u8 Z305 8)⟩,⟨Z1068,Z4286,Z1068,Z1068⟩,⟨(R u101 Z1903 101),(R Z5220 u86 86),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2645,(R (R Z6420 u85 85) u104 104),Z2645,Z2645⟩⟩,⟨⟨Z577,Z3563,(R Z7299 u104 104),Z577⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4470,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2152,(R Z5444 u86 86),Z2152,Z2152⟩,⟨(R (R Z2805 u86 86) u120 120),(R (R Z6749 u4 4) u68 68),(R (R Z2805 u86 86) u120 120),(R (R Z2805 u86 86) u120 120)⟩⟩,⟨⟨Z739,Z3775,Z7554,Z739⟩,⟨(R u94 Z1477 94),Z4640,(R u94 Z1477 94),(R u94 Z1477 94)⟩,⟨(R u101 Z2317 101),Z5710,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 Z2949 57),(R (R Z6825 u4 4) u68 68),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u65 Z866 65),Z4116,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1657,(R Z5091 u86 86),Z1657,Z1657⟩,⟨(R u108 Z2468 108),(R (R Z5994 u4 4) u68 68),(R u108 Z2468 108),(R u108 Z2468 108)⟩,⟨Z3192,Z6927,Z3192,Z3192⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40538 ok40538)
