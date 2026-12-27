import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s21631 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1144021520621748288) (lf 57349) (lf 57349)) (node (lf 7449485359) (lf 1026926275673751616) (lf 7449485359) (lf 7449485359)) (lf 12839352759550854397980) (lf 17249050817)) (node (node (lf 9961593105864873598982) (lf 8412526029114077249560) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 8120639541) (lf 120955675049996) (lf 8120639541) (lf 8120639541)) (lf 62129454227497) (lf 3522881)) (node (node (lf 101165338640520) (lf 6862972508620426952734) (lf 101165338640520) (lf 101165338640520)) (node (lf 103915996946589) (lf 130853695766576) (lf 103915996946589) (lf 103915996946589)) (lf 62129856913457) (lf 878287699444989976)) (node (node (lf 1368103) (lf 7084387488397454164012) (lf 1368103) (lf 1368103)) (node (lf 1630345) (lf 140753058660456) (lf 1630345) (lf 1630345)) (lf 16846119099) (lf 107213658914856))) (node (node (node (lf 872488965) (lf 1117018061242564708) (lf 872488965) (lf 872488965)) (node (lf 1450033) (lf 9298276023513268551766) (lf 1450033) (lf 1450033)) (lf 12913288357382309134366) (lf 3293453)) (node (node (lf 10134659219) (lf 9371900836136794882072) (lf 10134659219) (lf 10134659219)) (node (lf 16711622809) (lf 140747018862606) (lf 16711622809) (lf 16711622809)) (lf 1925227) (lf 3244381)) (node (node (lf 8043618172539877081226) (lf 9150449838557864919070) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 4228243487) (lf 2097280) (lf 4228243487) (lf 4228243487)) (lf 2056403) (lf 756690508633669660)) (node (node (lf 3825541129) (lf 9150395804158429397038) (lf 3825541129) (lf 3825541129)) (lf 6375989319) (lf 139105067049149) (lf 1116999921515298860))) (node (node (node (lf 2617368583) (lf 1135043454868357240) (lf 2617368583) (lf 2617368583)) (node (lf 7583834161) (lf 81372987424776) (lf 7583834161) (lf 7583834161)) (lf 15772459235) (lf 3293467)) (node (node (lf 99516071190661) (lf 6641602571436743295004) (lf 99516071190661) (lf 99516071190661)) (node (lf 33539064504349) (lf 129752305074196) (lf 33539064504349) (lf 33539064504349)) (lf 110016382146554406048989228) (lf 3342701)) (node (node (lf 121506572230797) (lf 7084360464600666636328) (lf 121506572230797) (lf 121506572230797)) (node (lf 11806208975238779568176) (lf 130857722298476) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 16712114389) (lf 1144021518205829148)) (node (node (lf 163831125229612) (lf 9298113875234985246772) (lf 163831125229612) (lf 163831125229612)) (lf 134154714497172) (lf 2089087) (lf 1144021519413788718))) (node (node (node (lf 11342651529) (lf 7084306412609045069848) (lf 11342651529) (lf 11342651529)) (node (lf 134152768102548) (lf 96766418878476) (lf 134152768102548) (lf 134152768102548)) (lf 13208364209916567371814) (lf 3375413)) (node (node (lf 10268893319) (lf 8412553052910864777244) (lf 10268893319) (lf 10268893319)) (node (lf 106115557187765) (lf 129752707727386) (lf 106115557187765) (lf 106115557187765)) (lf 69826438291503) (lf 3473785)) (node (node (lf 122606218043535) (lf 8486529186987256873000) (lf 122606218043535) (lf 122606218043535)) (node (lf 1153027620231119024) (lf 129754989428796) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 1153058410180968632) (lf 1134993976845107230)) (node (node (lf 3288702989) (lf 8486529196882861523002) (lf 3288702989) (lf 3288702989)) (lf 1794139) (lf 70927023808625) (lf 107214866874426)))) (node (node (node (node (lf 1138821) (lf 116561319690324) (lf 1138821) (lf 1138821)) (node (lf 91277957943850287122137102) (lf 1116998268758130752) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 12839492372788570325020) (lf 3227907)) (node (node (lf 95668115988618) (lf 837753101091291160) (lf 95668115988618) (lf 95668115988618)) (node (lf 3825541145) (lf 130851279847436) (lf 3825541145) (lf 3825541145)) (lf 13282196226605860028456) (lf 3227975)) (node (node (lf 10404224882845128286226) (lf 8486313008707584557086) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 7084401006900703232156) (lf 120958896275516) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 70926084186161) (lf 878304192119652376)) (node (node (lf 11342766243) (lf 9298023798844391161900) (lf 11342766243) (lf 11342766243)) (lf 876621) (lf 70926889492541) (lf 783720902490964012))) (node (node (node (lf 106501) (lf 1135032463510175844) (lf 106501) (lf 106501)) (node (lf 3288719401) (lf 1117018059967430756) (lf 3288719401) (lf 3288719401)) (lf 14967038111) (lf 3375377)) (node (node (lf 29138736029715) (lf 9150620972045170425880) (lf 29138736029715) (lf 29138736029715)) (node (lf 138001394393243) (lf 9445579720543152078862) (lf 138001394393243) (lf 138001394393243)) (lf 16040960235) (lf 3211615)) (node (node (lf 51129237069845) (lf 9298275992726942973982) (lf 51129237069845) (lf 51129237069845)) (node (lf 12953575599) (lf 129755660517446) (lf 12953575599) (lf 12953575599)) (lf 8389599349) (lf 878297595318222876)) (node (node (lf 97318121824393) (lf 864786793483468846) (lf 97318121824393) (lf 97318121824393)) (lf 6375989263) (lf 141304224653501) (lf 878307492130979886))) (node (node (node (lf 11208302727) (lf 1144052856904466556) (lf 11208302727) (lf 11208302727)) (node (lf 106114751766697) (lf 103363220307976) (lf 106114751766697) (lf 106114751766697)) (lf 7315726437) (lf 3309861)) (node (node (lf 7822122132367603810436) (lf 8412490002516081475612) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 68723570860061) (lf 108861583835156) (lf 68723570860061) (lf 68723570860061)) (lf 139104127639725) (lf 3309935)) (node (node (lf 121508719730837) (lf 837761897184313384) (lf 121508719730837) (lf 121508719730837)) (node (lf 11806492703664705568816) (lf 8707709976285125509168) (lf 11806492703664705568816) (lf 11806492703664705568816)) (lf 16980549813) (lf 837756401438113822)) (node (node (lf 1417261) (lf 9371972909123995729972) (lf 1417261) (lf 1417261)) (lf 6376054855) (lf 14093889002892771967038) (lf 1026927929504596020))) (node (node (node (lf 1269899) (lf 8486258962213521129496) (lf 1269899) (lf 1269899)) (node (lf 1396149973103722518) (lf 120955675049996) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 1071984270166999206) (lf 3359031)) (node (node (lf 10671546503) (lf 9298023790048298139676) (lf 10671546503) (lf 10671546503)) (node (lf 103916399665325) (lf 8781442897289941483546) (lf 103916399665325) (lf 103916399665325)) (lf 131407411994799) (lf 3375485)) (node (node (lf 999903581552459926) (lf 1035920280788975656) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1630403) (lf 120959567364166) (lf 1630403) (lf 1630403)) (lf 2056315) (lf 774711504212951080)) (node (node (lf 103915728511117) (lf 9371972912422530613306) (lf 103915728511117) (lf 103915728511117)) (lf 14967087323) (lf 70926889590849) (lf 954870336271843392)))) (node (node (node (node (lf 1204359) (lf 1035945575126450262) (lf 1204359) (lf 1204359)) (node (lf 131403384938639) (lf 9372062987713613070400) (lf 131403384938639) (lf 131403384938639)) (lf 14832803997) (lf 3547567)) (node (node (lf 3288457225) (lf 8412580072309605793816) (lf 3288457225) (lf 3288457225)) (node (lf 12416622761) (lf 96766553096206) (lf 12416622761) (lf 12416622761)) (lf 16712016103) (lf 3162443)) (node (node (lf 102815008792731) (lf 7084387480700872769566) (lf 102815008792731) (lf 102815008792731)) (node (lf 1564735) (lf 130854501072956) (lf 1564735) (lf 1564735)) (lf 13577380161132323209264) (lf 1026927927625547800)) (node (node (lf 11745419427) (lf 8412679162496524402732) (lf 11745419427) (lf 11745419427)) (lf 1925315) (lf 114852675792889672658288700) (lf 878307491996762156))) (node (node (node (lf 10000375941) (lf 1117019164512288870) (lf 10000375941) (lf 10000375941)) (node (lf 7583703087) (lf 9372081021903331885156) (lf 7583703087) (lf 7583703087)) (lf 140202699612319) (lf 3227925)) (node (node (lf 46732801187861) (lf 6346436651858344083484) (lf 46732801187861) (lf 46732801187861)) (node (lf 137451571470490) (lf 84672327663636) (lf 137451571470490) (lf 137451571470490)) (lf 16846282987) (lf 3514795)) (node (node (lf 33537050976269) (lf 6862972514117985091624) (lf 33537050976269) (lf 33537050976269)) (node (lf 12819325087) (lf 127558113624156) (lf 12819325087) (lf 12819325087)) (lf 8389566565) (lf 963877533110681628)) (node (node (lf 128104984289417) (lf 1135002771931398190) (lf 128104984289417) (lf 128104984289417)) (lf 14698602707) (lf 139104664395965) (lf 1035935128356700206))) (node (node (node (lf 13355901063) (lf 7895909108658213191704) (lf 13355901063) (lf 13355901063)) (node (lf 105564995944616) (lf 129751499767816) (lf 105564995944616) (lf 105564995944616)) (lf 1099008067021611234) (lf 3522857)) (node (node (lf 7822230220957885309060) (lf 9371720694350722990108) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 35738221912093) (lf 130851816718356) (lf 35738221912093) (lf 35738221912093)) (lf 138554371817644) (lf 3457393)) (node (node (lf 990895282651873428) (lf 864783494948585512) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 141300197744817) (lf 130853695766576) (lf 141300197744817) (lf 141300197744817)) (lf 9298276040562678857908) (lf 1026907585788018718)) (node (node (lf 7315267629) (lf 1135006070466281524) (lf 7315267629) (lf 7315267629)) (lf 122060220711062) (lf 1153061709118554302) (lf 1135014320561684532))) (node (node (node (lf 774704907278172292) (lf 9371702677753190219800) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1564839) (lf 130851279847436) (lf 1564839) (lf 1564839)) (lf 1908841) (lf 3178813)) (node (node (lf 1677893641) (lf 9298185919634883772444) (lf 1677893641) (lf 1677893641)) (node (lf 139100906021037) (lf 140747824168986) (lf 139100906021037) (lf 139100906021037)) (lf 131407344877742) (lf 3359103)) (node (node (lf 15167963299) (lf 1144006672785473576) (lf 15167963299) (lf 15167963299)) (node (lf 12027736550504854511682) (lf 140750776959046) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 17114833147) (lf 878300894658461736)) (node (node (lf 103365905588364) (lf 9298276008120105762874) (lf 103365905588364) (lf 103365905588364)) (lf 14967070931) (lf 141304359002361) (lf 1035935129564659776)))) (node (node (node (node (lf 1597579) (lf 1144031966183538774) (lf 1597579) (lf 1597579)) (node (lf 1071953480082833550) (lf 1135023662652325972) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 69825364418591) (lf 3178765)) (node (node (lf 149536802717708) (lf 7896161310237346398232) (lf 149536802717708) (lf 149536802717708)) (node (lf 12953526425) (lf 120955809267726) (lf 12953526425) (lf 12953526425)) (lf 136904835899561) (lf 3342667)) (node (node (lf 6862900449933387776138) (lf 9371783745845017919518) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 8523358271) (lf 1818718) (lf 8523358271) (lf 8523358271)) (lf 2056437) (lf 1116999920173121560)) (node (node (lf 15503515783) (lf 1116987273641852972) (lf 15503515783) (lf 15503515783)) (lf 128657491771530) (lf 141304224768221) (lf 1035935128222482476))) (node (node (node (lf 1543577607) (lf 136352529055856) (lf 1543577607) (lf 1543577607)) (node (lf 7583703085) (lf 1144052852273938544) (lf 7583703085) (lf 7583703085)) (lf 2105565) (lf 3424537)) (node (node (lf 99516071190675) (lf 8486258964412544385052) (lf 99516071190675) (lf 99516071190675)) (node (lf 35738222026797) (lf 1212436) (lf 35738222026797) (lf 35738222026797)) (lf 62129722662989) (lf 3309929)) (node (node (lf 86322065875085) (lf 783718701655769128) (lf 86322065875085) (lf 86322065875085)) (node (lf 17114325151) (lf 129757271130206) (lf 17114325151) (lf 17114325151)) (lf 7852564533) (lf 107212853608476)) (node (node (lf 1044936279962468488) (lf 9150422829054728552500) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 121510330785941) (lf 9445872513900345000124) (lf 1135002772938129454))) (node (node (node (lf 9740061028098481635332) (lf 6198817661073102192664) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 134702859460757) (lf 81373255860236) (lf 134702859460757) (lf 134702859460757)) (lf 134156258156770) (lf 3260715)) (node (node (lf 5838675991) (lf 6862999529118679597084) (lf 5838675991) (lf 5838675991)) (node (lf 68723570810925) (lf 108861986488346) (lf 68723570810925) (lf 68723570810925)) (lf 69826572574823) (lf 3375481)) (node (node (lf 52228882915343) (lf 8412670153098246389800) (lf 52228882915343) (lf 52228882915343)) (node (lf 869299194305118384) (lf 8781713125362212110384) (lf 869299194305118384) (lf 869299194305118384)) (lf 141303956283625) (lf 86870747643934)) (node (node (lf 4094009357) (lf 9372080995515052818484) (lf 4094009357) (lf 4094009357)) (lf 8120868889) (lf 2105473) (lf 963877535123947578))) (node (node (node (lf 1171471) (lf 774702706307989528) (lf 1171471) (lf 1171471)) (node (lf 1515577) (lf 8707655913298387664908) (lf 1515577) (lf 1515577)) (lf 66528037642343) (lf 3408193)) (node (node (lf 828746454143238280) (lf 6420223629252828135454) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 139101174472885) (lf 120958090969136) (lf 139101174472885) (lf 139101174472885)) (lf 62129856946281) (lf 3473791)) (node (node (lf 6778429485) (lf 6862999537914772619308) (lf 6778429485) (lf 6778429485)) (node (lf 15503777927) (lf 127558247841886) (lf 15503777927) (lf 15503777927)) (lf 17114816747) (lf 1026913083346157608)) (node (node (lf 129754989961356) (lf 9298113881832055013440) (lf 129754989961356) (lf 129754989961356)) (lf 16846119067) (lf 141304358969537) (lf 1116999922857476160))))) (node (node (node (node (node (lf 548883) (lf 1026937272601968724) (lf 548883) (lf 548883)) (node (lf 61026184060943) (lf 9150611986836148224064) (lf 61026184060943) (lf 61026184060943)) (lf 12839492372788973043740) (lf 17249018049)) (node (node (lf 96217938911367) (lf 810731503327019032) (lf 96217938911367) (lf 96217938911367)) (node (lf 4362543145) (lf 122055186694156) (lf 4362543145) (lf 4362543145)) (lf 66527500738601) (lf 3547567)) (node (node (lf 101165338624136) (lf 7084333437505344225310) (lf 101165338624136) (lf 101165338624136)) (node (lf 139100905971885) (lf 140749300564016) (lf 139100905971885) (lf 139100905971885)) (lf 70926084202545) (lf 756688309610414104)) (node (node (lf 3154452519) (lf 9297996777246626889772) (lf 3154452519) (lf 3154452519)) (node (lf 1908873) (lf 130857722298476) (lf 1908873) (lf 1908873)) (lf 9372081034554964132026) (lf 1116999921246863400))) (node (node (node (lf 1409359877) (lf 1117018065000661092) (lf 1409359877) (lf 1409359877)) (node (lf 26941189365801) (lf 1035953266137808996) (lf 26941189365801) (lf 26941189365801)) (lf 17114587355) (lf 3326221)) (node (node (lf 10403094675) (lf 9298122867041077215256) (lf 10403094675) (lf 10403094675)) (node (lf 9150449853405299277976) (lf 96766553096206) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 7449976939) (lf 3277149)) (node (node (lf 1286173) (lf 9298023791147809767454) (lf 1286173) (lf 1286173)) (node (lf 8523341871) (lf 120959567364166) (lf 8523341871) (lf 8523341871)) (lf 1859795) (lf 878294296783290396)) (node (node (lf 7046766601) (lf 7084387489496965791790) (lf 7046766601) (lf 7046766601)) (lf 7449731143) (lf 141304224719085) (lf 1135014320024813612))) (node (node (node (lf 4764852231) (lf 1135043458626453624) (lf 4764852231) (lf 4764852231)) (node (lf 97318524526761) (lf 6493920521460625080328) (lf 97318524526761) (lf 97318524526761)) (lf 15772475619) (lf 3178789)) (node (node (lf 117110136316053) (lf 6862963500321660567580) (lf 117110136316053) (lf 117110136316053)) (node (lf 68723570860085) (lf 140747421515796) (lf 68723570860085) (lf 68723570860085)) (lf 110016824881924623630434348) (lf 3211631)) (node (node (lf 121508719730843) (lf 810740299420041256) (lf 121508719730843) (lf 121508719730843)) (node (lf 96718788228421268288241712) (lf 140753327095916) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 16712114357) (lf 756691608145297438)) (node (node (lf 163834346455084) (lf 1026919678603984948) (lf 163834346455084) (lf 163834346455084)) (lf 1098999269653364884) (lf 70927023726687) (lf 878304193998700596))) (node (node (node (lf 756688309476966532) (lf 7822176175558769311768) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 134153036538004) (lf 103363488743436) (lf 134153036538004) (lf 134153036538004)) (lf 131407277777123) (lf 3391797)) (node (node (lf 14429659287) (lf 9297996768450533867548) (lf 14429659287) (lf 14429659287)) (node (lf 106115557187757) (lf 130852219371546) (lf 106115557187757) (lf 106115557187757)) (lf 110620845065368920025317422) (lf 3539321)) (node (node (lf 122608365592719) (lf 1026913081534218280) (lf 122608365592719) (lf 122608365592719)) (node (lf 1153027620096901296) (lf 130854501072956) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 140754200461496) (lf 1135014319085289502)) (node (node (lf 7315267629) (lf 1026922977138868282) (lf 7315267629) (lf 7315267629)) (lf 6376104027) (lf 70927023808577) (lf 1116999922454822970)))) (node (node (node (node (lf 1204357) (lf 1117009268907638868) (lf 1204357) (lf 1204357)) (node (lf 97318524477583) (lf 1135012667536048192) (lf 97318524477583) (lf 97318524477583)) (lf 16980353243) (lf 3260675)) (node (node (lf 783713206178758790) (lf 9297996766251510611992) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 8120639529) (lf 8707908114877520871436) (lf 8120639529) (lf 8120639529)) (lf 136904835916005) (lf 3260743)) (node (node (lf 10404368998033204142098) (lf 9150395795362336374814) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 9298023808194401697964) (lf 122058407919676) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 70926084153393) (lf 878307490654584856)) (node (node (lf 11745435815) (lf 9371810775139363586092) (lf 11745435815) (lf 11745435815)) (lf 876635) (lf 70926889361469) (lf 878297596391964716))) (node (node (node (lf 172037) (lf 1144039659006836836) (lf 172037) (lf 172037)) (node (lf 62125695688745) (lf 1135032458745348196) (lf 62125695688745) (lf 62125695688745)) (lf 17114587295) (lf 3440913)) (node (node (lf 29139004497941) (lf 1134990677303492632) (lf 29139004497941) (lf 29139004497941)) (node (lf 104466222637210) (lf 127552879132686) (lf 104466222637210) (lf 104466222637210)) (lf 15906726115) (lf 3244383)) (node (node (lf 33537051025421) (lf 7084324435803647606824) (lf 33537051025421) (lf 33537051025421)) (node (lf 12953575583) (lf 130855172161606) (lf 12953575583) (lf 12953575583)) (lf 8121131109) (lf 878300893853155356)) (node (node (lf 128104984289447) (lf 9150449847353957941294) (lf 128104984289447) (lf 128104984289447)) (lf 7449731087) (lf 141304224522429) (lf 963877534318641198))) (node (node (node (lf 10134610055) (lf 6198808653873847435288) (lf 10134610055) (lf 10134610055)) (node (lf 97318457409704) (lf 1114120) (lf 97318457409704) (lf 97318457409704)) (lf 13134604257418583777378) (lf 3326245)) (node (node (lf 7822230220957885309074) (lf 774704905331245084) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 35738221977645) (lf 120956211920916) (lf 35738221977645) (lf 35738221977645)) (lf 139104127590573) (lf 3342703)) (node (node (lf 121508719730829) (lf 9150422822457658785832) (lf 121508719730829) (lf 121508719730829)) (node (lf 11806492703664571351088) (lf 108863462883376) (lf 11806492703664571351088) (lf 11806492703664571351088)) (lf 16443547861) (lf 878304192522305566)) (node (node (lf 401453) (lf 9150620987438333214772) (lf 401453) (lf 401453)) (lf 122060220809414) (lf 141304358985967) (lf 1035935128759353396))) (node (node (node (lf 1155085) (lf 756688307798474776) (lf 1155085) (lf 1155085)) (node (lf 1564857) (lf 122055186694156) (lf 1564857) (lf 1564857)) (lf 1044962122311188646) (lf 3424567)) (node (node (lf 14429708439) (lf 7896161312436369653788) (lf 14429708439) (lf 14429708439)) (node (lf 103916399665309) (lf 108861986488346) (lf 103916399665309) (lf 103916399665309)) (lf 140203773485231) (lf 3391869)) (node (node (lf 999903581552459918) (lf 9150620980841263448104) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1728707) (lf 122059079008326) (lf 1728707) (lf 1728707)) (lf 8523849851) (lf 878296496611885096)) (node (node (lf 130304812916909) (lf 9298194943326812946490) (lf 130304812916909) (lf 130304812916909)) (lf 14832853203) (lf 70926889525313) (lf 963877535526600768)))) (node (node (node (node (lf 1335431) (lf 117660831318102) (lf 1335431) (lf 1335431)) (node (lf 131404458745999) (lf 9372081002112122585152) (lf 131404458745999) (lf 131404458745999)) (lf 16980353181) (lf 3383707)) (node (node (lf 3288440841) (lf 864774698855563288) (lf 3288440841) (lf 3288440841)) (node (lf 12416622745) (lf 103363622961166) (lf 12416622745) (lf 12416622745)) (lf 136904835915945) (lf 3195211)) (node (node (lf 120407194837147) (lf 8412553054010376405022) (lf 120407194837147) (lf 120407194837147)) (node (lf 4362592315) (lf 140750105870396) (lf 4362592315) (lf 4362592315)) (lf 13577380161132188991536) (lf 1035935126880305176)) (node (node (lf 15503515811) (lf 8486466138791496826924) (lf 15503515811) (lf 15503515811)) (lf 1925339) (lf 114852675792889672121417788) (lf 954870334929666092))) (node (node (node (lf 81373256810629) (lf 1135033563021803622) (lf 81373256810629) (lf 81373256810629)) (node (lf 3288703017) (lf 1117019159479058534) (lf 3288703017) (lf 3288703017)) (lf 1144036915530088606) (lf 3277077)) (node (node (lf 83417800140907063963435012) (lf 6420223628153316507676) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 137451705688218) (lf 84672327663636) (lf 137451705688218) (lf 137451705688218)) (lf 1126030764565946594) (lf 3539301)) (node (node (lf 51129237020685) (lf 7084333443002902364200) (lf 51129237020685) (lf 51129237020685)) (node (lf 17114325179) (lf 129757136912476) (lf 17114325179) (lf 17114325179)) (lf 8389566549) (lf 1026906486276390940)) (node (node (lf 828759099802173576) (lf 9298276001523035996206) (lf 828759099802173576) (lf 828759099802173576)) (lf 14430134419) (lf 139104127525053) (lf 95666840666158))) (node (node (node (lf 1122313) (lf 702645112269930520) (lf 1122313) (lf 1122313)) (node (lf 1482805) (lf 8560136001704948105224) (lf 1482805) (lf 1482805)) (lf 1099008067021611234) (lf 3162411)) (node (node (lf 1237015) (lf 6862972507520915324956) (lf 1237015) (lf 1237015)) (node (lf 68723839311917) (lf 96767358402586) (lf 68723839311917) (lf 68723839311917)) (lf 1135037413930598572) (lf 3482023)) (node (node (lf 990895282651873420) (lf 9150449844055423057960) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 106115557171377) (lf 140749300564016) (lf 106115557171377) (lf 106115557171377)) (lf 2039929) (lf 1026927928028200990)) (node (node (lf 499757) (lf 1144013269855240244) (lf 499757) (lf 499757)) (lf 8120885333) (lf 1153061709118423230) (lf 1144021519816441908))) (node (node (node (lf 85771370446980) (lf 7084324427007554584600) (lf 85771370446980) (lf 85771370446980)) (node (lf 1564823) (lf 140746884644876) (lf 1564823) (lf 1564823)) (lf 62129454243941) (lf 3244349)) (node (node (lf 10330428896601853558792) (lf 1035913683719208988) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 139100906021021) (lf 103365904662576) (lf 139100906021021) (lf 139100906021021)) (lf 139654017663150) (lf 3383707)) (node (node (lf 3557138473) (lf 9298275998224501112872) (lf 3557138473) (lf 3557138473)) (node (lf 12027664488512300269574) (lf 122060555403356) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 16980599019) (lf 878304193193394216)) (node (node (lf 129754989985965) (lf 9372062984415078187066) (lf 129754989985965) (lf 129754989985965)) (lf 16846151899) (lf 17249067261) (lf 105562445316160)))) (node (node (node (node (lf 1597587) (lf 1035953271707844708) (lf 1597587) (lf 1597587)) (node (lf 1071961176731410574) (lf 1144030862041284692) (lf 1071961176731410574) (lf 1071961176731410574)) (lf 12913288357382577635406) (lf 3195149)) (node (node (lf 149536802701320) (lf 954846691403137048) (lf 149536802701320) (lf 149536802701320)) (node (lf 16711688377) (lf 122055320911886) (lf 16711688377) (lf 16711688377)) (lf 15638241449) (lf 3227993)) (node (node (lf 8043492070650799079562) (lf 8412580075608140677150) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4228341807) (lf 1900648) (lf 4228341807) (lf 4228341807)) (lf 2007267) (lf 1135014318682636312)) (node (node (lf 1384489) (lf 1135001672419770412) (lf 1384489) (lf 1384489)) (lf 7315628109) (lf 141304224768189) (lf 94567329038380))) (node (node (node (lf 2617319431) (lf 138547794247792) (lf 2617319431) (lf 2617319431)) (node (lf 4362477609) (lf 9372081032898448162936) (lf 4362477609) (lf 4362477609)) (lf 17181688028) (lf 3162395)) (node (node (lf 86321931657349) (lf 756690506821730332) (lf 86321931657349) (lf 86321931657349)) (node (lf 35738222026781) (lf 108861583835156) (lf 35738222026781) (lf 35738222026781)) (lf 62129722662957) (lf 3178861)) (node (node (lf 103914386186389) (lf 9150368779262130241576) (lf 103914386186389) (lf 103914386186389)) (node (lf 9371810785588751483038) (lf 130856782774366) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 7852433461) (lf 1116978478823964700)) (node (node (lf 8560118009301034123400) (lf 9297996781644673400884) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 134705007206549) (lf 9445872513899808129212) (lf 1135002771931029550))) (node (node (node (lf 10268778631) (lf 8412426949922274918424) (lf 10268778631) (lf 10268778631)) (node (lf 103366442524820) (lf 81373255860236) (lf 103366442524820) (lf 103366442524820)) (lf 134156258181349) (lf 3309867)) (node (node (lf 5838725143) (lf 7084360458003596869660) (lf 5838725143) (lf 5838725143)) (node (lf 68723570810909) (lf 120956614574106) (lf 68723570810909) (lf 68723570810909)) (lf 62129856897103) (lf 3408249)) (node (node (lf 87421577519247) (lf 954855487496159272) (lf 87421577519247) (lf 87421577519247)) (node (lf 9445602264933595545776) (lf 108864268189756) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 136905641238713) (lf 107212987826206)) (node (node (lf 7315365933) (lf 9150449853951027707962) (lf 7315365933) (lf 7315365933)) (lf 189124053745748) (lf 70927023841401) (lf 1026922978950807610))) (node (node (node (lf 3154239495) (lf 9297933715856727310360) (lf 3154239495) (lf 3154239495)) (node (lf 4362543157) (lf 103363488743436) (lf 4362543157) (lf 4362543157)) (lf 62129454243881) (lf 3440961)) (node (node (lf 84122707067016) (lf 6862945487022662680606) (lf 84122707067016) (lf 84122707067016)) (node (lf 106115557073053) (lf 122057602613296) (lf 106115557073053) (lf 106115557073053)) (lf 70926084202605) (lf 3539327)) (node (node (lf 1315079681447624708) (lf 7084360466799689891884) (lf 1315079681447624708) (lf 1315079681447624708)) (node (lf 127008023044231) (lf 129757271130206) (lf 127008023044231) (lf 127008023044231)) (lf 17114816731) (lf 1026927928699289640)) (node (node (lf 1062952877965025420) (lf 9371900858127027437632) (lf 1062952877965025420) (lf 1062952877965025420)) (lf 9224371956933029675162) (lf 17249067201) (lf 1135012668542779456))))) (node (node (node (node (node (lf 1161964988953313284) (lf 1026937276360065108) (lf 1161964988953313284) (lf 1161964988953313284)) (node (lf 3154436111) (lf 9298185939426093072448) (lf 3154436111) (lf 3154436111)) (lf 12839492372788972978204) (lf 1157564759124410560)) (node (node (lf 86871016292486) (lf 9297969744653746339864) (lf 86871016292486) (lf 86871016292486)) (node (lf 4362543129) (lf 127552744914956) (lf 4362543129) (lf 4362543129)) (lf 66528037642281) (lf 3162439)) (node (node (lf 32437673631771) (lf 9297942726354516951070) (lf 32437673631771) (lf 32437673631771)) (node (lf 139100905971869) (lf 1540156) (lf 139100905971869) (lf 139100905971869)) (lf 70926084186217) (lf 878294296514854936)) (node (node (lf 6912548903) (lf 864785693971841068) (lf 6912548903) (lf 6912548903)) (node (lf 15570878600) (lf 140753327095916) (lf 15570878600) (lf 15570878600)) (lf 2072701) (lf 1135014319756378152))) (node (node (node (lf 73733) (lf 1135032459752079460) (lf 73733) (lf 73733)) (node (lf 3288719405) (lf 9150621013826612281444) (lf 3288719405) (lf 3288719405)) (lf 14967070879) (lf 3211535)) (node (node (lf 14161240211) (lf 9371909843336049639448) (lf 14161240211) (lf 14161240211)) (node (lf 4094124059) (lf 8781442890692871716878) (lf 4094124059) (lf 4094124059)) (lf 893035) (lf 3293533)) (node (node (lf 15944730714125) (lf 9371810767442782191646) (lf 15944730714125) (lf 15944730714125)) (node (lf 8523341855) (lf 122059079008326) (lf 8523341855) (lf 8523341855)) (lf 137455329886418) (lf 774704907143184412)) (node (node (lf 57727649128457) (lf 9150422825756193669166) (lf 57727649128457) (lf 57727649128457)) (lf 5302181903) (lf 141304224719037) (lf 1144021519279570988))) (node (node (node (lf 9597689991) (lf 1144050657881211000) (lf 9597689991) (lf 9597689991)) (node (lf 106114751783085) (lf 84671522357256) (lf 106114751783085) (lf 106114751783085)) (lf 15504007331) (lf 3195173)) (node (node (lf 117110136348821) (lf 7084324429206577840156) (lf 117110136348821) (lf 117110136348821)) (node (lf 33539064438813) (lf 96766955749396) (lf 33539064438813) (lf 33539064438813)) (lf 110016824868412175078228012) (lf 3260783)) (node (node (lf 103914386137229) (lf 9297969753449839362088) (lf 103914386137229) (lf 103914386137229)) (node (lf 11806492703664705601592) (lf 140753461313646) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 16980549861) (lf 878296495940796446)) (node (node (lf 1342130966965370924) (lf 9150611980239078457396) (lf 1342130966965370924) (lf 1342130966965370924)) (lf 134155184283796) (lf 14093889002893577404478) (lf 878307492533633076))) (node (node (node (lf 1155211) (lf 7895963151853741735960) (lf 1155211) (lf 1155211)) (node (lf 516153) (lf 1146892) (lf 516153) (lf 516153)) (lf 128108608643239) (lf 3424565)) (node (node (lf 10671546515) (lf 7822284264148849655836) (lf 10671546515) (lf 10671546515)) (node (lf 106115557187741) (lf 140747824168986) (lf 106115557187741) (lf 106115557187741)) (lf 110621361578709332567638062) (lf 3187075)) (node (node (lf 855771350710796430) (lf 9150611973642008690728) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1597507) (lf 140750105870396) (lf 1597507) (lf 1597507)) (lf 136905574121656) (lf 1144001176099864606)) (node (node (lf 4094009357) (lf 9150611983537613340730) (lf 4094009357) (lf 4094009357)) (lf 6241869851) (lf 70927023743041) (lf 1135014320964337722)))) (node (node (node (node (lf 1597573) (lf 1135023667417153620) (lf 1597573) (lf 1597573)) (node (lf 105015240155279) (lf 1144019866925006912) (lf 105015240155279) (lf 105015240155279)) (lf 14832853149) (lf 3293443)) (node (node (lf 1006739465) (lf 9371783742546483036184) (lf 1006739465) (lf 1006739465)) (node (lf 8120639513) (lf 81373390077966) (lf 8120639513) (lf 8120639513)) (lf 15638257893) (lf 3293511)) (node (node (lf 10404369013426501156891) (lf 9297969747952281223198) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 9298023808194401697948) (lf 127555966140476) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 13577380161132323242088) (lf 954846689523949592)) (node (node (lf 11342766215) (lf 8412670155297269645356) (lf 11342766215) (lf 11342766215)) (lf 12175328519692063703106) (lf 68726792364093) (lf 878300894926897196))) (node (node (node (lf 9463472261) (lf 1144039662764933220) (lf 9463472261) (lf 9463472261)) (node (lf 4362477615) (lf 1144039658134306916) (lf 4362477615) (lf 4362477615)) (lf 140202699612375) (lf 3457297)) (node (node (lf 46731190542357) (lf 1143997876692451352) (lf 46731190542357) (lf 46731190542357)) (node (lf 137451705696443) (lf 129751902421006) (lf 137451705696443) (lf 137451705696443)) (lf 16846266603) (lf 3277151)) (node (node (lf 51129237069837) (lf 8412490009113151242280) (lf 51129237069837) (lf 51129237069837)) (node (lf 17114341567) (lf 140750776959046) (lf 17114341567) (lf 17114341567)) (lf 8121131093) (lf 878307490923020316)) (node (node (lf 101716705222793) (lf 9371810776238875213870) (lf 101716705222793) (lf 101716705222793)) (lf 14430150867) (lf 139104664527069) (lf 1026916381881040942))) (node (node (node (lf 11208351879) (lf 7084252369413516525592) (lf 11208351879) (lf 11208351879)) (node (lf 105564995961004) (lf 108860778528776) (lf 105564995961004) (lf 105564995961004)) (lf 130307766132963) (lf 3424553)) (node (node (lf 7822230218758660702340) (lf 9150359765465805717532) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 35738221977629) (lf 127553281785876) (lf 35738221977629) (lf 35738221977629)) (lf 138554371817700) (lf 3375473)) (node (node (lf 846763051944411276) (lf 9297996775047603634216) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 106115691421873) (lf 127555160834096) (lf 106115691421873) (lf 106115691421873)) (lf 16443547829) (lf 878307491057238046)) (node (node (lf 4094042157) (lf 9298194940028278063156) (lf 4094042157) (lf 4094042157)) (lf 122060220809366) (lf 141304358887647) (lf 107214464221236))) (node (node (node (lf 3020136461) (lf 9150341748868272947224) (lf 3020136461) (lf 3020136461)) (node (lf 1515687) (lf 127552744914956) (lf 1515687) (lf 1515687)) (lf 1071984270166769830) (lf 3473719)) (node (node (lf 14429642887) (lf 9150539909450900865052) (lf 14429642887) (lf 14429642887)) (node (lf 139100906021045) (lf 122056126218266) (lf 139100906021045) (lf 139100906021045)) (lf 140203773452463) (lf 3416479)) (node (node (lf 999903581552427150) (lf 1116985074618597416) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1859779) (lf 127556637229126) (lf 1859779) (lf 1859779)) (lf 8389615675) (lf 783718703467708456)) (node (node (lf 130304007577741) (lf 1116994970223247418) (lf 130304007577741) (lf 130304007577741)) (lf 16846135515) (lf 70926621089857) (lf 1026926277485690944)))) (node (node (node (node (lf 1597575) (lf 1117010368419266646) (lf 1597575) (lf 1597575)) (node (lf 855780697969049742) (lf 9298185950421209350228) (lf 855780697969049742) (lf 855780697969049742)) (lf 1135028616763703452) (lf 3178761)) (node (node (lf 149534520999944) (lf 9298023787849274884120) (lf 149534520999944) (lf 149534520999944)) (node (lf 16711622837) (lf 1163278) (lf 16711622837) (lf 16711622837)) (lf 15638257833) (lf 3244363)) (node (node (lf 102815008776339) (lf 837756399626174494) (lf 102815008776339) (lf 102815008776339)) (node (lf 4362592303) (lf 1622086) (lf 4362592303) (lf 4362592303)) (lf 1007733) (lf 83572212760600)) (node (node (lf 11745419399) (lf 1026915280557473836) (lf 11745419399) (lf 11745419399)) (lf 1794187) (lf 114852675792886373586534460) (lf 1026915282369413164))) (node (node (node (lf 1105927) (lf 1144040762276560998) (lf 1105927) (lf 1105927)) (node (lf 62125695672361) (lf 1135043453861691504) (lf 62125695672361) (lf 62125695672361)) (lf 1827037) (lf 3293461)) (node (node (lf 83418980732527781374738436) (lf 7084306414808068325404) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1548349) (lf 96766955749396) (lf 1548349) (lf 1548349)) (lf 1941613) (lf 3359079)) (node (node (lf 51131384569877) (lf 7822203205952626606120) (lf 51131384569877) (lf 51131384569877)) (node (lf 12819226783) (lf 130856648556636) (lf 12819226783) (lf 12819226783)) (lf 8389566517) (lf 1026927927893983260)) (node (node (lf 1044936280432255142) (lf 7084387492795500675124) (lf 1044936280432255142) (lf 1044936280432255142)) (lf 8043744303020015894674) (lf 9445872513900345131228) (lf 107214061568046))) (node (node (node (lf 2751537159) (lf 9150287705672744402968) (lf 2751537159) (lf 2751537159)) (node (lf 4094074901) (lf 9445579717244617195528) (lf 4094074901) (lf 4094074901)) (lf 129757943210210) (lf 3195179)) (node (node (lf 1677910035) (lf 8412499009715336232988) (lf 1677910035) (lf 1677910035)) (node (lf 68723839311901) (lf 103364428267546) (lf 68723839311901) (lf 68723839311901)) (lf 138554371768492) (lf 3539313)) (node (node (lf 990895282651824268) (lf 9298023796645367906344) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 141300197728433) (lf 8707908134668730171440) (lf 141300197728433) (lf 141300197728433)) (lf 8658034793) (lf 1035914785042776094)) (node (node (lf 368653) (lf 9298276004821570879540) (lf 368653) (lf 368653)) (lf 5839167513) (lf 1153061708313116862) (lf 878307492936286266))) (node (node (node (lf 94567463469188) (lf 7822194189957278826520) (lf 94567463469188) (lf 94567463469188)) (node (lf 1368215) (lf 96766418878476) (lf 1368215) (lf 1368215)) (lf 66527500755045) (lf 3350935)) (node (node (lf 84122774184073) (lf 9150620974244193681436) (lf 84122774184073) (lf 84122774184073)) (node (lf 106115557138605) (lf 1441840) (lf 106115557138605) (lf 106115557138605)) (lf 139654017630382) (lf 3408255)) (node (node (lf 6778363945) (lf 9372080988917983051816) (lf 6778363945) (lf 6778363945)) (node (lf 12027736546106338197510) (lf 127558113624156) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 16980599003) (lf 878307491728326696)) (node (node (lf 129754184654988) (lf 8412670166292385923136) (lf 129754184654988) (lf 129754184654988)) (lf 14967070875) (lf 141304359002305) (lf 107215269527616)))) (node (node (node (node (lf 1597603) (lf 125353654616164) (lf 1597603) (lf 1597603)) (node (lf 8781505959783715618958) (lf 9298276022413756923988) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 12913148743045081579550) (lf 3244301)) (node (node (lf 1812111379) (lf 9150539907251877609496) (lf 1812111379) (lf 1812111379)) (node (lf 12416524441) (lf 127552879132686) (lf 12416524441) (lf 12416524441)) (lf 16712016041) (lf 3277145)) (node (node (lf 8043618172539944263818) (lf 8486367051903113101342) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 4228341791) (lf 1933420) (lf 4228341791) (lf 4228341791)) (lf 2007251) (lf 1144021517937393688)) (node (node (lf 3288670217) (lf 1144008871808729132) (lf 3288670217) (lf 3288670217)) (lf 6241755149) (lf 139105067180253) (lf 107213927350316))) (node (node (node (lf 4764803079) (lf 138551552344176) (lf 4764803079) (lf 4764803079)) (node (lf 62126769446953) (lf 76974940848136) (lf 62126769446953) (lf 62126769446953)) (lf 6913040483) (lf 3244315)) (node (node (lf 99516339658901) (lf 9150341751067296202780) (lf 99516339658901) (lf 99516339658901)) (node (lf 68723839311931) (lf 120956211920916) (lf 68723839311931) (lf 68723839311931)) (lf 68727060930605) (lf 3260781)) (node (node (lf 121506572230805) (lf 9297942731852075089960) (lf 121506572230805) (lf 121506572230805)) (node (lf 1581121) (lf 129757942218856) (lf 1581121) (lf 1581121)) (lf 16980582645) (lf 1116999920441557020)) (node (node (lf 1044936280432255112) (lf 864790092018352180) (lf 1044936280432255112) (lf 1044936280432255112)) (lf 134155184283858) (lf 9335178535360133824700) (lf 1135014320159031342))) (node (node (node (lf 10268778629) (lf 6420223625954293252120) (lf 10268778629) (lf 10268778629)) (node (lf 134153036562613) (lf 84671790792716) (lf 134153036562613) (lf 134153036562613)) (lf 1892455) (lf 3326251)) (node (node (lf 10268893331) (lf 9297969746852769595420) (lf 10268893331) (lf 10268893331)) (node (lf 95507501207548606221221916) (lf 122056126218266) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 62129856897071) (lf 3424633)) (node (node (lf 105014032031887) (lf 9298113868637915480104) (lf 105014032031887) (lf 105014032031887)) (node (lf 1153027620231151800) (lf 120958896275516) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 141303956185273) (lf 1116979578335592478)) (node (node (lf 7315234829) (lf 9298023806540972556346) (lf 7315234829) (lf 7315234829)) (lf 189121772027928) (lf 70927023841393) (lf 1026927929907249210))) (node (node (node (lf 3154370575) (lf 9371720692151699734552) (lf 3154370575) (lf 3154370575)) (node (lf 3825639465) (lf 9445579719443640451084) (lf 3825639465) (lf 3825639465)) (lf 66527500754985) (lf 3473729)) (node (node (lf 101165338640532) (lf 9297915704756752678942) (lf 101165338640532) (lf 101165338640532)) (node (lf 139101174472877) (lf 127555160834096) (lf 139101174472877) (lf 139101174472877)) (lf 62129856946225) (lf 3309953)) (node (node (lf 1315106069726691332) (lf 7822230229749414133804) (lf 1315106069726691332) (lf 1315106069726691332)) (node (lf 1035945575395639430) (lf 129757942218856) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 17114816699) (lf 1035935127954047016)) (node (node (lf 1433647) (lf 9298122889031309770816) (lf 1433647) (lf 1433647)) (lf 1810525) (lf 17249050873) (lf 1135014321366990912))))) (node (node (node (node (node (lf 1106053) (lf 1035944475614822484) (lf 1106053) (lf 1106053)) (node (lf 7449468943) (lf 9150620994035402981440) (lf 7449468943) (lf 7449468943)) (lf 105181121517887267174711324) (lf 3162371)) (node (node (lf 95667109314694) (lf 7822257240352062128152) (lf 95667109314694) (lf 95667109314694)) (node (lf 8120705081) (lf 129751768203276) (lf 8120705081) (lf 8120705081)) (lf 13282196226605860044840) (lf 3211591)) (node (node (lf 32437673615379) (lf 8412526032412612132894) (lf 32437673615379) (lf 32437673615379)) (node (lf 139100905906333) (lf 108864268189756) (lf 139100905906333) (lf 139100905906333)) (lf 62129722695729) (lf 878297595049787416)) (node (node (lf 6912598055) (lf 9150449846254446313516) (lf 6912598055) (lf 6912598055)) (lf 745549) (lf 70926889492573) (lf 1144021519011135528))) (node (node (node (lf 1409392645) (lf 1135032458745249859) (lf 1409392645) (lf 1409392645)) (node (lf 62125695688749) (lf 9298194966416557129828) (lf 62125695688749) (lf 62125695688749)) (lf 17114587351) (lf 3326223)) (node (node (lf 1220629) (lf 9298185917435860516888) (lf 1220629) (lf 1220629)) (node (lf 11585104751533025091610) (lf 103363622961166) (lf 11585104751533025091610) (lf 11585104751533025091610)) (lf 909419) (lf 3162463)) (node (node (lf 33537051025429) (lf 1134993975838375966) (lf 33537051025429) (lf 33537051025429)) (node (lf 12953575611) (lf 127556637229126) (lf 12953575611) (lf 12953575611)) (lf 2007157) (lf 878296495806578716)) (node (node (lf 89464347826477860678582280) (lf 7896071250339426730030) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 7449862223) (lf 141304224653533) (lf 878300895061114926))) (node (node (node (lf 10134560903) (lf 1144052853146370172) (lf 10134560903) (lf 10134560903)) (node (lf 106114751783081) (lf 96766150443016) (lf 106114751783081) (lf 106114751783081)) (lf 1876069) (lf 3227941)) (node (node (lf 6641530511650192507012) (lf 7822194192156302082076) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 68723570860077) (lf 103364025614356) (lf 68723570860077) (lf 68723570860077)) (lf 139104127639781) (lf 3285391)) (node (node (lf 121506572181645) (lf 8412553059507934543912) (lf 121506572181645) (lf 121506572181645)) (node (lf 11806492703664705601584) (lf 103365904662576) (lf 11806492703664705601584) (lf 11806492703664705601584)) (lf 16980549845) (lf 878300893987373086)) (node (node (lf 163834346553388) (lf 9298185932829023305780) (lf 163834346553388) (lf 163834346553388)) (lf 1761367) (lf 14093889002893577273406) (lf 1026919680415924276))) (node (node (node (lf 1171595) (lf 8412471985918548705304) (lf 1171595) (lf 1171595)) (node (lf 516135) (lf 108861046964236) (lf 516135) (lf 516135)) (lf 1071984270166999238) (lf 3522869)) (node (node (lf 14429642899) (lf 864776897878818844) (lf 14429642899) (lf 14429642899)) (node (lf 139101174472891) (lf 96767358402586) (lf 139101174472891) (lf 139101174472891)) (lf 140203773485287) (lf 3219847)) (node (node (lf 999886538786652302) (lf 9298185926231953539112) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 581699) (lf 9445777904215524180028) (lf 581699) (lf 581699)) (lf 140754200363192) (lf 1144021518340046878)) (node (node (lf 7315234829) (lf 9298185936127558189114) (lf 7315234829) (lf 7315234829)) (lf 6376087579) (lf 70926889590897) (lf 1144021520219095098)))) (node (node (node (node (lf 1138823) (lf 1144030866671910996) (lf 1138823) (lf 1138823)) (node (lf 131403519221903) (lf 9298276011418640646208) (lf 131403519221903) (lf 131403519221903)) (lf 16980353237) (lf 3318163)) (node (node (lf 3288457229) (lf 7822284261949826400280) (lf 3288457229) (lf 3288457229)) (node (lf 12953526453) (lf 84671925010446) (lf 12953526453) (lf 12953526453)) (lf 128108608659625) (lf 3342663)) (node (node (lf 87421711769747) (lf 9371756724247253647390) (lf 87421711769747) (lf 87421711769747)) (node (lf 9298010295745849426076) (lf 129754989428796) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 111225898279995991999184944) (lf 1026904287253135384)) (node (node (lf 15503532199) (lf 9298113870836938735660) (lf 15503532199) (lf 15503532199)) (lf 1794243) (lf 114852675792889672658419772) (lf 878304193461829676))) (node (node (node (lf 10000343173) (lf 126456924340326) (lf 10000343173) (lf 10000343173)) (node (lf 62126769446959) (lf 9298276031209849946212) (lf 62126769446959) (lf 62126769446959)) (lf 122610245099679) (lf 3490065)) (node (node (lf 46732801155093) (lf 9298275989428408090648) (lf 46732801155093) (lf 46732801155093)) (node (lf 1126004373065261210) (lf 130851414065166) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 16040943843) (lf 3318163)) (node (node (lf 51131384569883) (lf 774711502401011752) (lf 51131384569883) (lf 51131384569883)) (node (lf 12819325103) (lf 122060555403356) (lf 12819325103) (lf 12819325103)) (lf 8121131061) (lf 954870333855924252)) (node (node (lf 128105521225897) (lf 9298185929530488422446) (lf 128105521225897) (lf 128105521225897)) (lf 14698586323) (lf 139104664527037) (lf 1026927929101942830))) (node (node (node (lf 13355835527) (lf 7822122132363240767512) (lf 13355835527) (lf 13355835527)) (node (lf 105564995961000) (lf 120955406614536) (lf 105564995961000) (lf 105564995961000)) (lf 134706081112293) (lf 3457321)) (node (node (lf 7822230220957683957892) (lf 9297933718055750565916) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 68723839311925) (lf 129752305074196) (lf 68723839311925) (lf 68723839311925)) (lf 130307833233580) (lf 3441009)) (node (node (lf 990878240020267148) (lf 8412580081105698816040) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 141300197744829) (lf 129754184122416) (lf 141300197744829) (lf 141300197744829)) (lf 16443416757) (lf 954870333990141982)) (node (node (lf 3288702989) (lf 1116991671688364084) (lf 3288702989) (lf 3288702989)) (lf 118211594469526) (lf 1153061709118554334) (lf 1116999922052169780))) (node (node (node (lf 9887797121271134789636) (lf 9297915701458217795608) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 1515671) (lf 129751768203276) (lf 1515671) (lf 1515671)) (lf 1071983720075411622) (lf 3359035)) (node (node (lf 1253401) (lf 9371900838335818137628) (lf 1253401) (lf 1253401)) (node (lf 103916399599773) (lf 127553684439066) (lf 103916399599773) (lf 103916399599773)) (lf 139654017663206) (lf 3539325)) (node (node (lf 15235080355) (lf 1134999473396514856) (lf 15235080355) (lf 15235080355)) (node (lf 1630279) (lf 129755660517446) (lf 1630279) (lf 1630279)) (lf 8523833403) (lf 878297596123529256)) (node (node (lf 130304812884109) (lf 1135009369001164858) (lf 130304812884109) (lf 130304812884109)) (lf 14832853147) (lf 14167680482238152966208) (lf 1026927930309902400)))) (node (node (node (node (lf 1204363) (lf 1135024766928781398) (lf 1204363) (lf 1204363)) (node (lf 1071961176731410598) (lf 9371972926716181774420) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 1826911) (lf 3293449)) (node (node (lf 1225005487863463944) (lf 9371810764144247308312) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 12953526441) (lf 108861181181966) (lf 12953526441) (lf 12953526441)) (lf 16712016101) (lf 3293515)) (node (node (lf 120409073901723) (lf 9150422816960100646942) (lf 120409073901723) (lf 120409073901723)) (node (lf 4362592287) (lf 1802332) (lf 4362592287) (lf 4362592287)) (lf 958563) (lf 107212585173016)) (node (node (lf 15503581351) (lf 9150611975841031946284) (lf 15503581351) (lf 15503581351)) (lf 1925259) (lf 141304224768237) (lf 1026927928967725100))) (node (node (node (lf 1006706695) (lf 136348770959472) (lf 1006706695) (lf 1006706695)) (node (lf 4362477613) (lf 1144050653250650224) (lf 4362477613) (lf 4362477613)) (lf 2105567) (lf 3375385)) (node (node (lf 86321931657363) (lf 7822176177757792567324) (lf 86321931657363) (lf 86321931657363)) (node (lf 35738222026805) (lf 103364025614356) (lf 35738222026805) (lf 35738222026805)) (lf 68727060930661) (lf 3424615)) (node (node (lf 51131384569869) (lf 8412499016312405999656) (lf 51131384569869) (lf 51131384569869)) (node (lf 17114325167) (lf 140752253354076) (lf 17114325167) (lf 17114325167)) (lf 7852564565) (lf 1035935127148740636)) (node (node (lf 1044931881915957384) (lf 837768494254080052) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 6241820693) (lf 9445872513900345131196) (lf 1116999921649516590))) (node (node (node (lf 2751668233) (lf 9297861658262689251352) (lf 2751668233) (lf 2751668233)) (node (lf 11363716799950966136852) (lf 78074720927756) (lf 11363716799950966136852) (lf 11363716799950966136852)) (lf 134155989721314) (lf 3244331)) (node (node (lf 2080579607) (lf 9297942725255005323292) (lf 2080579607) (lf 2080579607)) (node (lf 33538661785629) (lf 1261594) (lf 33538661785629) (lf 33538661785629)) (lf 1957999) (lf 3252619)) (node (node (lf 1302559) (lf 9371810772940340330536) (lf 1302559) (lf 1302559)) (node (lf 141300197695665) (lf 8781695110963702595632) (lf 141300197695665) (lf 141300197695665)) (lf 13872528070710125199416) (lf 1035935127282958366)) (node (node (lf 892973) (lf 9372062981116543303732) (lf 892973) (lf 892973)) (lf 8120885273) (lf 1148555359906676926) (lf 954870335869190202))) (node (node (node (lf 94568470126730) (lf 8412490000317058220056) (lf 94568470126730) (lf 94568470126730)) (node (lf 104465954029718) (lf 8560081960708442816524) (lf 104465954029718) (lf 104465954029718)) (lf 57731273498665) (lf 3375425)) (node (node (lf 101715094446217) (lf 1116978477548830748) (lf 101715094446217) (lf 101715094446217)) (node (lf 106115557138589) (lf 108863462883376) (lf 106115557138589) (lf 106115557138589)) (lf 1144045712696983726) (lf 3441023)) (node (node (lf 6778429481) (lf 783720900679024684) (lf 6778429481) (lf 6778429481)) (node (lf 15503909063) (lf 129757136912476) (lf 15503909063) (lf 15503909063)) (lf 16980598971) (lf 954870334661230632)) (node (node (lf 1062952877965025420) (lf 954868681635692608) (lf 1062952877965025420) (lf 1062952877965025420)) (lf 14698569883) (lf 17249067257) (lf 1116998270033264704)))) (node (node (node (node (lf 7158066364012550996100) (lf 125357412712548) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1071961176664227982) (lf 9372081013107238862932) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 12913288357382577569822) (lf 3260685)) (node (node (lf 1812127763) (lf 9298113859841822457880) (lf 1812127763) (lf 1812127763)) (node (lf 16711622825) (lf 129751902421006) (lf 16711622825) (lf 16711622825)) (lf 1117020816129425576) (lf 3178845)) (node (node (lf 8043618171440365453450) (lf 864777997390446622) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8523341883) (lf 1949806) (lf 8523341883) (lf 8523341883)) (lf 2056419) (lf 878288799225069596)) (node (node (lf 7046832169) (lf 9298276000423524368428) (lf 7046832169) (lf 7046832169)) (lf 7315496973) (lf 139105067180221) (lf 1116987274916986924))) (node (node (node (lf 1543626759) (lf 139651063988336) (lf 1543626759) (lf 1543626759)) (node (lf 7583703081) (lf 78074452492296) (lf 7583703081) (lf 7583703081)) (lf 15504023779) (lf 3277083)) (node (node (lf 117108525703317) (lf 6420241642551826022428) (lf 117108525703317) (lf 117108525703317)) (node (lf 33539064504365) (lf 127553281785876) (lf 33539064504365) (lf 33539064504365)) (lf 68726792429613) (lf 3309933)) (node (node (lf 103914386186381) (lf 9371729708147047514152) (lf 103914386186381) (lf 103914386186381)) (node (lf 70922862567473) (lf 140753058660456) (lf 70922862567473) (lf 70922862567473)) (lf 16712114405) (lf 1135014318951071772)) (node (node (lf 3959808045) (lf 9298023803242437673012) (lf 3959808045) (lf 3959808045)) (lf 120960574963860) (lf 9445872510601273245884) (lf 1144009972192886830))) (node (node (node (lf 11342520453) (lf 6641584554839210524696) (lf 11342520453) (lf 11342520453)) (node (lf 1098981675520925844) (lf 84671790792716) (lf 1098981675520925844) (lf 1098981675520925844)) (lf 61029942616135) (lf 3440943)) (node (node (lf 10671562903) (lf 7084387479601361141788) (lf 10671562903) (lf 10671562903)) (node (lf 95509714830349899919622172) (lf 127553684439066) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 69826572574767) (lf 3449251)) (node (node (lf 122606218076303) (lf 9371909852132142661672) (lf 122606218076303) (lf 122606218076303)) (node (lf 1153027620231151792) (lf 127555966140476) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 140754200461544) (lf 1116999920575774750)) (node (node (lf 4094042157) (lf 9298113878533520130106) (lf 4094042157) (lf 4094042157)) (lf 189124053745688) (lf 70927023841345) (lf 1035935129162006586))) (node (node (node (lf 5301854223) (lf 7822230218754297856024) (lf 5301854223) (lf 5301854223)) (node (lf 3825639449) (lf 108861046964236) (lf 3825639449) (lf 3825639449)) (lf 66528037642341) (lf 3506497)) (node (node (lf 828746454143238280) (lf 6641611579735509680158) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 139101174472861) (lf 129754184122416) (lf 139101174472861) (lf 139101174472861)) (lf 70926084202601) (lf 125353654517827)) (node (node (lf 1315106070263595012) (lf 9297969755648862617644) (lf 1315106070263595012) (lf 1315106070263595012)) (node (lf 1908935) (lf 130857453863016) (lf 1908935) (lf 1908935)) (lf 16846250171) (lf 92368305782824)) (node (node (lf 3288719375) (lf 8486529200181396406336) (lf 3288719375) (lf 3288719375)) (lf 68725718556701) (lf 141304224751809) (lf 1144019867797536832))))))
set_option maxRecDepth 524288 in
private def p21631 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x189e33a86268d231b9c34846458dce1912317c6b10c5d18b6369862c8d3b1bb4375469b8d5e1bf234bc6c70d39182636b86088d2b1b5c34d46898dae1a22335c6e50cd5181e37286068d271b94353438d8d2a0e32348c693071919b634b838c8cd71a441c642698cda09a2305c66b04d1001630580048c1b183400246098c120012303c60700091fee19187fa90830ecc4204b9d853e301a245c48b17c916fe03485be92830a2c4a0411d80d2047208cc0690231047e034811e824301a4090437d86d20df2045c067011501461b48050823701a408d43b586d60ed203bc06500ed01c60328070810b019c042407380ca01ca3a4c3170e911b1624c8b9c883f139420f86c50d5b1b1c3564c17824a027460b806e87db0fb462a4c5b87920e341b986930dce1a1a62cc20b04ed1b2635786c88093170c2724047808e012413b408780ce0134108808698af0ebc1fd4c5587d61492629c65b0c8130fe03383f502be30fa628ca63189f2c240968ad48c371b9c30d4c4d86d60e625b2cb5d0b0e2d9231fc0690c7d30fe61f811a989715ec2e94c49808a00bc0314a5d989204dc0978a5c989329a40958ada988f1494619836d07312cde2c4858d166d1ade36f86b6988b0eb42924c43806204e405180ce9883037c19a8164987f00440424bbd80ca2ef261ec015073130ee06f86b89873062c10b46318dae18c261bc045176930d61cc8c33896212bc292408980ce0222618c01b073130be28d851f0b7930b62e684f2985715dc156476586da1492329c0590eca194a614c29906b1188e33a8622980301946004c1b80d2028c2df4c1980ce300602280848c7f028c1fa811a8b4b1b1c31f459b8b36169429246bf8d5e1afc2614a91830a2e1a523c29d0201210607383cc8cd30ccc334483785d209723fdc56b0bba137c2e247f7817a1fce149825e8f7f01a43ae47b98fe61fdc42085eb106d1d9637286148ec301a403381668d331a641c6475d86620aaa3acc06718111d0e3b086030e851d5610a819709dd1d0e0338a9100d22b4c0328a61011a291c21b816715f60e0c1c0815915fa1d643ae848508f211fc3a18c1b0ea91d863fd8b03183230043dc87610eca17743ac47b980ce2a44581807d0f7e1ee42ee87b28ff7019c548806514c20cb42fd83610ff6023452347fb8012003c14c829700c51bc63fd86f08ddf01a403386ee984f2f7c12b4c2585422e7a600c06706523002611c105054d3086034806704de09ac0b24c1980d2019c60c474986260c643a486670ec91bce37986f0983f0f9c0ac810a983b09cc1b04c1b831e2f843a84c1986560d841378164982f042c31d8618878b12741e246ef866a085413a81648d031a0434186ee8ccb1b7c3324c15815e095a337c6f30cdd304e03482ed179930460c7846a98130ca460440f984e603e2607c44d0a4930360578acc82d705ac12b4c0b853e2f6a604c18b048e0852603c4990ac13016195836097f70cdc278466786662fea308c6110ccd2fa60c1820897b3029c034806517d120ee209806900ca2f623fdc6f30db11fce3fd85e90bce1fca3fdc83b0bda1fea601cbf5034d193e369864e98030d84136821497ff01a40338bfd8856059a5fdc0690afa0aca5fcc67b0dbb1b7c36e4bf78a8a16e2104c07d04112f9e0348be697eb193c36986e097e70aec0828ad482d7198c36d416782ce09cc0b54be997d204cc0948a5c97e32c2c5f7c2a515b92fb62a485b897d718443404be980d201945348abd024a2b6a31cc6df0c712f9e19382aa97cb14fc5f0826d0ac12f8e2a182950ac12f8621f846a97bf19e4331c6ed0cc519a62be85d28c27184c334826897bb19ec326c6df0c991ad637986b497b714f42b046d18da61b425ecc2ff02a52f5e2a68260908f15c42da81eb0b711ffe42385eb0bba1ffa423c7fb0bca211a5eac12d15792f4e2be852497a301945e7c1d503ae29e210dc5710ba1086610c8271043518ce36386328b7f0fbc08d45bb8b7e14642dd4bcd8aee0ac24a0c287050225025cec53f1775114e2a285bd0a3e114a22dc5470b7911561a48269173a19da1b1c193088a11a2081c4550a36116a07dc10304de03ea1afc36304d60d7a5e5c29f0a8215925e4c29d020209d40dc4a3784d609c40dc4a35941228d42ef8a36978f152c2284bc58bf62f0e19685d283770a740dd40bf817e2f06032803100e51ae614c810086a30d5c1a882768c1f183c35c4bbf84e20d6a5dec031028e01ca32fc29b0acd082610482690cbe1b7c33543c5853e159a1dfc3bf0a3a0f120dec5190a420ef20dbc1b704da06f25ddc29f0ac92ee61508566976f0a842b24bb580ce021a5d9c53f0abd01d6032807497631b943294baf851e0d725d6c61f0d471b1c3514bab8a8a149232dc60f0cb52ea625483988c931abc3244ba787e214925d2c4a9099d195637386548c4b189432a4ba387ea0e625d0c4a70402070a5cfc53d0ac51a163728684973b1bcc3344b9b8ca61b9430c40bb867215c405d463b8dca18ea312c6e70c49191e36b8646817710ac2f985d2816f02dc05d801e9733063c13b4b97866615f41574b95853203f25c9c4ed1467065c237496b972628cc240896a972711cc23b896c9723063c2344b8f831e12541bb846a971b038c1e64b8b835e06ac13b405180a20df25c4c27b056e0d0a5c3c43d08c1) (ReplayFast.packedGroup 6 0x1efc15a830305d220943ed8313068219dc3798d6d17fe20aa3dfcc210ec201a403287bf0fb6360406f80fd017a1ccc15d8a63086a313a6c0c77900d20024007870f00c6015c66f82a5148918de31b87789aff01f46bec06900ce2a4c1528a8e8c6f01a4032806703ea07e412282f505c60d3417d87ad0f8e1f6c3998183063618dc3a8807d020a2a3a31bc27d00d2019c0b280d301be184c387863700ae02ac0794d7b8f2a35e60ea8d7780ca35d60eb8a6e988301a40338c409ae314f42af47ff856a1fb433382f11ae21ffc373c6e70df535ce26f85e50ade33ca6b8c66705e220ac3fd88249a9b01a46a64d6f866e17526b6c5df0ad6171a6b5c32f05652f460328bd103ea1e526b4c81d0eb308c4120823f0eb1359e03281f49acb089411b82330eb31eb43f687590ef1211e29e88469ac701a41788bcc9ac319dc37985c497632ec40e04d5f8df635765f583489ab715bc2e340418a86159201fc03f0082182a6acc32b06b9159614a85649aaf053c1fe85909aab0a542a1825c9aa70e5c032829103f209742a68549099935461708be69a9f16a42684d4d865e0aaa6a5c5b309a135260ee8d47873e01ba6a2c36906d6038a2f8c5f1173d350e13a821697730f145dc80629a830bec1af403b8b62149201cc039007513de1c884f685bf0cfc16f4d3f8526096a69ec0430dc934ee1db83dc9a730e4400f4d37841e339a69ac1e500dd2d8654381d916c134ce27186cb8cba1b2a698c43f08cd185630a80589a5f00b403a42df8b160b7a696c29104b518fe09d863e9a57028407a80cc883f02145da815703fa107a694c2fd0b75260603483f905522602336c4a503b60a94336865b1a01349e0f780769a4b00f41e48c6506e5348e19482169a4303ac1e64d07814a0ed201dc03b0c2530c6195816904de0d72556c3690731263e14c835c81c7038c1e7498984e609ac08049819862047a07cc29901f20d724bfc3a51a0d25e620785470b69231621583390ba90b5e556844915550b4616882d7058a26d2460c97912f6230415b88c492f725e415d82c112f525e64618979059a26024bec97f131e14d44be497f8a7614cc4bf49839a4226244bf82b7130534866908981058625ea690c2bd059e25e268dc0c31a35037607080dd003d1926324862100dd347e22683ec9a3b039c00f4d1b8a9e098268cc0e5003d020602183a5010121e643d8879096e21da656c52f1959345e36e86ce91e711f44794d158cde1ba2689c48d17c134460af8c188d271a4c30c4d0f805a3292686c11f199e046a685c14b0c8307a403b41c58c82196c0e24d098792341e021837282170f940854d058c3201ba681c26d01fd340625281c697bb0a0c5ee4cff808a1b4a5ddc49d177533f60cb846899f715c42138bc499f3007c0c8827697bb069c5ee834899ef15cc2ba839899eb0a840804cf386461712678c475170d33be29e8bba99db15c42f985b499d715bc1534ce985ee0d72673c04f176933962b585c499c72c5c2c38b1c868b177c18c834499c3146428e8427079a09cc2e94cdf80ae292266ec5490fed336e25484d099b315c42e94cd787c610121f4c3e9073117362e684f499ab0ce42eb4cd3876a3202668c4a9099932ae65586d6999f0cc46154ccd8726133a665c04b06a133262ab8bf90685331e018814700e133161f7811e990313542678573190118760ea806f0c121872661c52309651b060fe80888c97192c3604c3586d230d2660c3f502d932fe25484f28c7f057c31f4cbd8a9a097265dcca10486037c62442af8aee0aba0b0c161010932e6252866a871b1a241c64cb7806204e40394691894a1a4265ac163180132ce0a88072996300b4657c14100e532b6140855699570cc408f46938d261072654c15f1801329e34e858e994b07b403a463d8d1218f2650c04518b206a46504ca382b605740d48277194303dc6244c9f81d60f4264ec3a70cd531660428c5917690846108821304ed326e1dc8c82993305840b1827698b30cd462c43b387660f3a64bc13d192b028c08f4c938732047c2bf82ac992309ac0b44c8f894e070a372c3a30dc90cce199857d055932362d683bb08292e8e25480691745322e1498100991300b4039460d8cb61832643c1ed00ed03462a180d086e30f241b84c85818e153c06443718746117c1b84c83895a3206255852498ff031c064854f04b931f60ea8b8898f71a243504c7987920dca5c4c4a7171131de1f68525095a0e6263ac5230799034614a85628197034400580ca98e70fdc2924c71899a31362d6859d07da31342924c6f865e30aa636c5a7099931ae2b885d698d30ccc2be85d6981f113c6074c67887e11a21d6c3ad079910061f1840098cb1074356868a98c7151c2dc46158d0a1852085c09d0252042a630c0e501d2007a62fc2ad1856148428c83c1082931760408625038531562a58458982f148c22c4c078736161c28484c297cb070c32e869897ab175c3024b89840e070a37ec49d0c091bb61f2810c8dd704cc013806e8dcf2fac1a346e588be0dd236fc37509c61b26364868c8daf028c08d46d3841e2ed2363cb8b049d06a60d481ad04ed1ac602780848d5f009c60b46a783962f3a341c12517a90dc61b3837086eb0d9c1ba437386ce0dca33ac3131711194634186508c171b7c305465d8cea1972325c6750c95)) (q (ReplayFast.packedGroup 6 0x586025816098370f94096840498270e4c2684c09809a31625ffc20d01112b56027837c957f07ac2d984d481eb2cc40998abe80bf017c673820d01ea328202fc1ad0362339c106820b0d620da467f804515aa0df41b1805e97f707ac6a54be787c6129c64e4bd9810a056c62c4bd182be02125cec01101092e1e1fc8c7296cf028c0904ae58a32147c22b4ad581d609da024c3a70091017e02280670352017c68c4ab78a8a115a554c35304a103d607a8c489523037c07e400f8bbe003a4bdc3a11a490b46168897a80f7179c03d4a8f874a342253ec28f19d11876239861c94c700bc6954a55863235b2521c31f1ab51bae1ce86ea948311dc548460785f2181a51ec5fd184920ee1498d1a905714fc5ce482581be05b2410c5b3100510761f1841c8c672fec27740058c66001240ec13d1835200e1f7814308291ffe0f780748fe712a427847ed866a085a3edc2a10ac51f1e32386568f7f02e400f47ad88160e623cacb8b04a11de61cc876586d61d923b0c14107de0194039800b001a16fc0ae8c928eb313c427a8339096210ac2e94755806201c2260c4a309f213023a8c2f118dd1d2605181188e670e8463c434589d60e62007c56b001e0d12387cad502b22c2a37fc56d0b211a06298856d096e163a333c53904ad199603480650c932974628454f8a9e030c3f9461d830e13745c3460b8a56120c102c28b0aad041e1cb80670eaa086206ac541177501ee29484850aad00fe29a8256801f1a042c740098012035401f839700ca07c4267400981aa00fc1cb807b00122084007881d099a1d6417e8b030bda1fb2007c397001d002601f83970012003e2d484cc801300fc1cb84cd01a21f1c03d80d50012003c00b830705fa2e7c612881d0e66031c3f6829f0e1e018c12080ab0ef2015c52140d5807e0e5c267803f072e133401f81eb01aa1de46b187db020e1fb412287ad0aca208410286070f8e0b0441d87328c0f0a3c2ffc54904b915962ff829b173d081640e8485103a180410285e1105602ec6bf8750840b01940338b67155229f41c1808d14a9041e6b187db007e20740f580d50ef2088425a82830626041c10288210bda1214289834306832fac36a4205807e03546b187db03d617f46128d80820f0adc3e385491aaa208415b82bb0f8e1ccc1318cdd018a1c3c1ec880281ab00fc1cb84cf007e0e5c0348249048607ac3f687ad099a354c5e687c70fb60adc6be807d040e1d445888bff09e501ee01f8397099d00fe01f85650fda019403d81f517a208dc3ca407b807e03543e385650fda09ec1108205036235e43ca82430f5a01ec18a881d00ca07e415a86ff00d2019c3ff83410fb619dc3798d7310562ffc3a8807d151e295c51f8105020e0e7c01480390c390816110803f01aa1f1c2b287ed04f6066c034806500ce35e43ca81f904860ad43d6881d062a01ec3ff83410fb619dc37982051ae60e7c014882b17fe1d4403e8a8f02fa0414324420580ca019c52b8a6d00fa14143a88a73086e1d8203dc06514de0c54032879503f20ad40cd86ff00d2019c0148a9f15c20d040be807b040a19ec321860b013e181a2b2cd7b0aca092417e8d690e8515960338c090f5a01945f387db0aca09240fb40d580ce03543f68c091aa21eb43ed86651aa61592332cd510fb6019c60487ad05ea15960df879481ab019406a82b50aca1ccc332879506060ba40fa88250fb6088412183130ada1eb440e85eb068e19dc33786f3054e1fec082882b17fe1d42332c5650e6601b46bb456581aa0ad418082eb060a1e543ed88251aca199412c80bd018a1c3c40183d9104212742b246658ada0c4c0348065029e0ff431b870f050a0d0433c869d103a12f42f585928c6f018407d45ab817a03f206acd530f2a16ac06a414d817a05322d5c2d30572209460987da81ab0194054ca6303ce2c3a01fc06900ca1de46bd86370fda08ec14180a90ea21d2401f80d5104a19942d580a7029a1ccc16a8a63024a2b52332c2b505d20c041a087db0e6619dc2b681050cde0a9a2d5cd7b0c6e1fb406a88251ace16ac3ed8d4d049d16ae0348d81057a2b5455b8105017a1cca06ac0691ac60c0c3ed8d8119ba2fcc399403f9af618dc3f680a90ea21d243bc8283047601943e3803f03f20ad41a0867b0cee19e4332866f0d3a0354333882b0b56095c29785351042209415085f08b571f1c3f685ab0f7e20942f5881c8f7f0c1c39980b117b2103c40145ab814e1f6c03487bf060e1ccc0828bd90b562b923dfc7db056a1f1c0348065104a0c3429a856d1aad199e06a87db056a01a4032856f19d604143998307104a14d42ef82570b22029c1fe814e81ab0ad433382f105de20ac41287330a6a15ac2ef82570b220ff45ec40a99af618dc3f6806900ce1efc05487db0cce0cc441581650632037c01f40a980ca35ec31b87ed0f7e07e415a87c70ec2105c6108779050608ec0348067062600fc06f8c4102ca03f408087ad0672029c0298183105602a433a85d90bc6177c4108c25104902a633d86770cca19343798257034e356c29784710bb2159c410403f80ca35ec00481f9056a1f1c3bc86370fda0a0c11d86ff001e005c033870f00c6015c51e834114a228fc1cf80290cf600fc31c80a901e6290406a80c702461872054c029015602a430e47bf8ec2105c3bc82830476) (q (ReplayFast.packedGroup 6 0x1dfe2b6858f1a2a0a9a2cac2910bfd164e2c985150b291156141818508a91db614882768ed30cdc635434b891a319a1a3c34b04ca0d1a11ac2d9058e26d20b5c52f02d632b2113c5e30bca25b2111c76904461db4113877e844708d411187b28ed31e6c3b4822b0f1128d615c82d3059626ea506c5c1146a28e45064daf84da09d40804a53833a067c5294b4983b22d222e0c5c11b5d31060cb8c409957072c5d043b3814632aa03dc28b00f5039e07383b2883f0e9c20f4c9380d2324a6dec5790731185e30786168c2b009430a4d85886e2c2a5a4c1dd039e2d22647c44d191d332e369804b041e09346c24b538da6021c6654a1f89de18cc6254a1b837a318a4fdca1b16a627ec2f58a1e96a717742f289f8943728644fb85df14352d3e5a98b7d170a142c5a74b539b7a2d342828b529b7b14242838b809b77034406346c9826e11b2271cd3d0d9213e422f84a30746138a6dcc523077936de68482169b6b2a041db8a5a9b6728e451a8db1947236c26d7cdb3146a28e46d74db38bc217942ee8a0e9b6317ac51d4a398bda178c51c4daf8bc2176c5054a398bd228e24c3c5e10bca261a6d4c9851336177c4ce4da189d2065c2344c438a3a14642a68c4307f530fe09f8c3e9b0305145e04c97992e02226bec02d0ffd306e1ce8c1a9ac70a945d8867105b931960c9844508d525fe0e58d6287530ea41e48c6512fd34d62428cac9a570a6c29f88df8c06158a0f2c1e103ca2d1a460cb4714f6023c55342d191820b4446f88d90572236a46fc2cb057e237a68fc0df01c20212681c2751a0534265da8335010903d607a8a6c99ff108c1cc4ceb8a82158a49cc087041e36045da4933927209041188932927324e411689508cbb19740e343e989520fa2661c64702f505fe015817e8fe7083c3f9464b87ea192a65dc27b19470adc650cc270ce923a647482c311bd2f9e0ec8be6991f113c63b4c75879a148466143ad875a1052234c44308d10006000806e98bf113c68f4bfb83a6070a5bdc0311a112dce0a08caf07de002c08d811f0662317a5b8c15f01112dbe02b817a88370e8c1e48d510b861a2c356841a96db0fd40af811a96d702740024b69814633aa564c36707c6264e1c68d508dd707a409f80768c2b00f40d186150dc919fe2c483c9114510861f1897a86e30e0c58d405f99fe017c58f41ad8746170c1e4842080bf0dc46d081ad06e2017c58a446d805234d20d6ca6506e2017c67f8c3718320e0c0fe820b041a328465d846d19460584075867f073e0e7458d86eb16f606b45b9467f8cfe2c64375c45f03aa0f244c9467f87460d9c5778b79094e07546be462f8c5e19fc1a443718dd600b46878383008a33fc61b8c191a5e32241c081fd0416083412181c903d2040c23680631522037c1508d2b19522c6c6d4837116dd0d8e1b1817118ea0df2375ca65186e07f41c18daf16da0e0456484a703aa323c32d86550c421b0c3758b69087210d45b88bfb16d52db61c08b6c9b5f0e8c61b81fd07062c6c55c845f03aa34cc27f85a116421bac21c8b1686e32dec6478d9d06e136b6310865b038536ae031826d152134ce2538d33191d36a622484f912c6288c23e8a289b4f1e340bb879682ff09540bf4aa983d62aa2684c1e91a11368661b8c191a5e083465d4d2b8ef2054263fc36d0722134455b84ce97f713fc0244779886a05a20d6cc19186e083421a8d2b07062fec0d680df01ee36820d6c02f189206b41218c7f1b4a1044066459d8b3a16b426487788547157415182630a3215245ea4da5997a17fc26a4d8783d6361a5cdc0df02d116865cd8c8e8077168401d4da38242046c17282ef04a136860228c588c77146c259438b80de35e415286210c3201f432d863b021a0e2c0e34d6d9ada2b82660ccc1023d367e18080cc9b3b1a2432b4d9b84ea09b407e4d998b5210ea6cbcaad07093656519849e9b2714f42dc4bfb83d605245fd46458c8a05ea640c1eb09aa16bc6404d9187261052609c327049d2fee2d98abf17f6304c2558c8d08ad363e0cb849e99a733346694d8d8b2e14926c5c32d09e536260fc824a9b0f0d541284d859716092a6c1cb9f0ac6150420a435386a6093a6c0c04b06a2093a667c81d189e333c64e45c78de6171a6bfc4b3073134161fd839897cf2f9c09b8d049afb0f9c5f24d7b892a093a4cbc555132d10761e4841c9af30a940958bb11a0906560ca8cf8993b04f464e499190ee265c1eb899098670ed46194d77854a2ec26b6c12b161d34ae0508d2a9ad30a3c13b47ed99ce065c3f64d67837a116a6b2c0f1025202d26b1c201094e2f926adc29b093d355e2fa821a9aa70ca41ad4d51807a1cca6a6c32d0ba9350e2bf82b09a57028c0b444c3894a07442614d258b6230ca2adc55b093d325609c8c949a3708fc3fa4d1982be1ac20e2c2731a8504260e28108973b117c5ce4d09828a01c2675c13b023d33a606f8276822b039408a4cdd894a075c0e14c97865e085a5cec4a7192d192e0af8b9d024105f6252817d098b192c2624c9d87de10523f6c6b10fda339a64bc20109c531e61958358822b0cc408a816898e704fc0b44c5182721d22627c3ef192d2ac6022804f07090936106808906560932341c683156204cc56d4ab18d062ac2620ca3306fe11a2610c11f014a320a5b3c15516ce054a5d6cbad00dd) (ReplayFast.packedGroup 6 0x13a62a485470a36149c2dd84d70bb22f3411084f5049e2e3c0cd818f06762f240dc82790b9213a423f862e8b93155c37086d10a2213a644983d913ed116e2a980ef177a2dec0188ca50b7610dc2ec8cb700ea0884032847106fe18042f984f908b6135c2e485bd09d235ec27a44e9848613a22e4c56919ee20043fa83251b8113a626b84710aa6147429385190a8a15241fd83cb093e2504274855707321b6440087eb0de60c9420c85c888b701940188ca516f62ef403a8cb70b7610dc077855309f217cc300837f08e21764110845b0a32147c3878dcb0dcd116e22d85bd0a3a146c1fd83cb09660e643a5c7eb07a61fa2387c56919ee20043fa87a9064a370a317c70f0c5e01f454c8a9f147e0e6c012817c8c5f268c4d689a708322fba27cc5bb06fe2f3430085f309f2147428c851b0a8a0fec31784b30dce0e6400a874d176a059a317c4710bb2088426b88fb02ce247c48889250bff0c7c2b78dc089f316ec2f986010b7a15cc27c84f319ee083c0b3874c89f316f42b4851f0b7617cc300837f08e2176411084f902ce247c4888925063e370c6e084d9120628cc48e44f98b7a147c1bf8cf71b9600543a540ef977a2dec0188ca50b7610dc27c862f01de2ef45bd8031194a16ec1bf8553196e2f3403a80a700ca17cc2ff81670ea616f46e5851f19ee00545da86d30dcd1d4e23882870bb2147429385190a3615142a483fb0aae1b843688753096623ee10789390ebf125427a475386fe11c42a9822112020e64288801509ae1d2e3738bb48bff2ef45bd8031194a16ec1bf8471050e176465b8bcd0442029c03285f30bfe16f428e85270a3615241fd85570db21b8437986d10e960e6425984d70a2226e448a474b8e96298c3a346e7848636522ffc287067a2ef45bd8031194a16ec2ec8cb7179a01d411080a700ca15d42b9875f11fe1b9c29585570dc21b443a985ff0b2a09b4135824f0732087c3ad84d70a211d4e143852b0aae1b8436885690442240428884d70ea6298c48c81770632370c47d48ff8a3e14640188ca508b11d4e2b4851f121e0c646e18dc711fe28cc48446e78ea633da077c62f09f22ef45bd8031194a16ec65b806508a603bc2de84371226059c373491380be242a373c0650ae615d41cc875b136e1d4a077c03116f632945de85190a92146c293851d08a618bc27c85bb0bb232dc5e68221014e019421b85f307f603bc48b86e71386298c4f146e79396121423c86e7122627844a381671722241e55886d28dcf0c642ec822114c615bc48387c90dce059a4e5c319050e176411089c98aae27166ae86e281df147428c8bbd196e2dec0188ca50b7610dc1fd85490a3618bc27c85d9179a0884053806501de12cc48089b788fe2c6a4d0cd170aad24064808a630f9a0e62480c7e1073103be5de8b7b006232942dd85f3086e15242a38527050e176465b8bcd0442029c26b89a10db21b8437186f30da22fac48080ef019a0d244d280a106220c4c2888169122924064e28511137226dc0bb8900938b11fc241890113730c4c53189d30ade17124d0c287134a155a480c949111201845e4462f89f20a1c5de8b7b006232942dd85d9196e2f3411080a700ca01ac18b83490cf619dc33e86dd0de618b436880990136014c2f9862f09ae24042388453121616f42a489a1134b112458e49a1850e0c5c1a486770de6245c2e4894b82b22b5a48bc9c914c627a2485c5750ae6365a480c5bb0bb2155c28885150a4e14ac2e28dcb145918be2dd8053086e1764032862f0b7a15d42b98cf71b9606f46cb84710aae14ac29688048c5f014c032851d0a4e146428d83fb0aae12cc2388d9689f32ef45bd8031194a16ec65b8075014e13e42de85fd0c5d23ee47d8243120118be2b88521177a2dec0188ca50b7632dc5e68065086e18bc4858cf68e1f1c3c549490b86d21f8c42283cb17e220523afc085002a33da317cbbd16f600c465285bb086e176465b8bcd04420194035890b06261d7c0b38079122e0264142862e8ebf01943af8cf6922f33dc00a875f0e3234245cd490b8fc633da27ccbcd0a8a14f42a484f91372279413d85bb0bb2088403585f313e610dc18c83490cfa18b404c817700f2252c0b38243122e01f44d244f98a8a152429e851b0a3214744e785bb00ca13e415b89c50be61f3c18985d90442275c21b856f07f61b9c0b3890b134211c422482d715c2056459c49a18f9e370426b8d7e8dcf176411083990966135c3698dc108e22ac227cc3130a9214f428d85270bb2088458789ed0be6275c37383130ade35cc2e289a109ae13e426c8b5f13960dfc51949ed84f632824e7c5bb0bb22f341108dcd0a8a14f42a48a2913da2f7c4e74dcd8b7601942de85fd107233da5f8c41917e1372e2de8dc98a3e11625efc27b17bd124e2498c1097bf19d415b8bdf0ccd371e26c8dc09acf3704651c4d71465298e143852f19450cee02f8167067606a46b38a6286f7210400f837b01da0f426e2c56f1b87137c6e0c5c50a221be636886f89b7f144436786b70dba118428b855698270aac1978c129a2b064c22281708eab05143aa4c6b85560ab405183f91925319e138826b036525b627984ef0f67065c235479b9136218c242889c8f13075c5c4475583de1d52306c6b70d9d027e68b8510807306140d38613004a070c01c809f0c19)))) (q (q (ReplayFast.packedGroup 6 0xe845644099806200e4127809901c2068424684f4834300c46528099012e2dec5de8cb70072093c062822108e2304c07082a700ca0d040d084590a46110468241a180ca146c6218d7e81c332945e280c58a32372204cc039049e2ef404c86030875026601c824f16f600c465b8c13177a025c652807301d2059c1bf847104420194035849f070634540d080c50c5a116c04d809909ae2c841ab80e104d20d0405f805711fa01f449e42698bf60a9a0d0c3cb06d60dea062c6e10342115414780c4834325cc4f889b3125228840c1831b00fa036c13481a1147d031622a80bd08aa031412e85270aae0a3405f445b8c5a1b4404c8511136201f44934455995a251430589c681d302245da80e9087605a419583390dfa093a1a0c1bd01c612cc62b8398854f21243f287bd107a0c7c6e240e38a46146c1de40e1820209d4070846f06da02da05fc8af113e0f4c4514055873619b201ccb7b00aa35540718031196e01d41218c1303fa025c0e48bbd014e00e42ec843b00ca2ef404b80e316f601546aa80a7006232dc03a81c903fa090c6098039017e176424b82a7068217944b7817714550a9e6aa8423054e0d14229c82902ee1e121a0ca3102ee25d2153c3370ba214642bc81bd0ac633fc150801b019902fe2ec89d10fa2179405f89d8807308842388383092e12441a08453007225345ef8966807300e418982a688a727ac5ef8a26807300e4153c17713cd00e60c2827b056e19d44f6867b0cee145c28a85390d6e1934337882708c20a9c2538038868326ec4a289cd0626061422a8bdd01a6015c67a888480ab038c5bd8031196e01d41218c13048a025c0398bbd194a08840538065070601544b989f10682114c4ea80bd115e015c5254453856e27b429385390a7628bc50e8db908b10d0642185d90b8228ec05fc337087633fc2bc84eb0ba1015601880750486038c5bd8cb71826025c0398221014e01941a0805513de20f405f89d114c6176451c8d6f066e17442bc8cfe817f031405e8a1907b222aa02ac0e3050e00c403a824316f632dc6098471012e07240398221014e01ac2f680550626298c1a4867b0cfa1b743168557013614b405f8057128a03144ae40558bda0a1c0fe8471129a114c4dd852f195a116c37086e30c9e18b43688beb0a26128c0bb89e7091a27ac0c284db034e015404c8349062e3172229c0c5017a277c1ec888a8683038c5bd8031196e01d41218c1308e2025c039822109ae0d044f7845b0a5e14b44dd80c513bd0d0626b80e3050e11c404b8bbd04420194189834108b620f44e485d91472114c21d445b850e17b404f434188e2025c0188073044214bc29680ef13a2031450c40ef850e17b42888341069102fe0188073017e270405e889e817f00c403980bf018a2212071c03100ea090c122837f08e2025c0398bbd194a08840328a0b12aa03bc507828b01c6135c22d809f0a5e14b44df80c513f1116e3fe85d90bc210ec509845389d633fa071c955141e114c24f845b08b214742a580e288b7148c28d83bd01c727e41ec889501c60f4c4fe445394661234291851b140a0ef44fc8177137e02f41ec889481df025c0188075048a090c4aa8b7b1aaa26fc24b81771409025e0188cb700ea2ef45bd8ca500ca16ec21b80ef012e116c03c816708a613e42dd86010bfa15d2229c5bb185e114c274860100f2059c1278cef0aeb26ac03e892089d317645e68221048a090c27487690e1e17f45048a1113b61b9c2ff44e98bb2135c2fe85f3141228444ed8953140615bc18f84811b81116e0188ca516f62ef4617809701de16ec21b8075196e019422d8245048613e4229857509d21c3e67e85fd140d13a610784e88aeb114c2ba82210dce1c3c1078a9c8e1f16ec2ec8bcd0ed217f450889db0bff13642ff46e788f611cc4a745758b7617f450444f98b760dfc2388245185e17645e682210bfa17cc27c8a091422276c192856f1b8e37046518a0688b7025c0778bbd16f600c465285bb086e176465b8bcd00ea0884032845b08e215d430085fd0be613e45038a091422276c192856f1b8d15d65de8b7b006232942dd84950c02093a22dc031194a2dec5de85bb086e32dc229845b09d30b5c30085fd1405116e02f8089176a03a43008169146e093a19dc47b12c9025e0778bbd16f600c465285bb086e01d465b806500d6116c22984e9067616f428e85270a3615241fd84b3155a119c2ba80970c5e0b5c54e85730492280423c89fe8c5f30f45da40978bb2088412282430ae625042ab86e10c5a025c2e4c053070915d62298575048615cc58d457580f2059c2298b1b0ae609242ba847908fe27fa2bac91f00fa26a219dcbbd006232945bd85bb0c020cea2b9c5c90ae6258c23a89688ae7120c23e8a22867713a45de8031194a2dec22d80ef0b7610dc65b8bcd00ea019448981670ae6093c2ca85710676242a2b9c0650b7615c42b4851f08a61764110824319fa33dc40087f50e9a1fc419285c91b8d13a622d80ef177a2dec0188ca50b7610dc65b807500ca17cc27485bd0a42147c2ba8573186a25b2274c5bb0c0217cc26b84530bb22f340e482210a4e15243178243067613d41c2818f19ce06e40b384e904f2247c48d847f013d18be4a0862f140226f40bb89508c5f027c242847f129d027e04f85568b93121423c847f12c1) (ReplayFast.packedGroup 6 0xfb61ca838f003d011e6458383008d0eb61948cf8808f0a4c38780a905ee0be40238435171a0ec41d6416f83c62a2a023c0c301520bdc17c8047065a17ec21a8c4b0829011e0548293008e096407e404781520be417b80c30ae6322c6c882f505c20a4c1f6836d04c2030466388df0c5a011c1958329069a016c1b6801f0116111412f82c51509011e1b68d69008e05bc00f462d89f235a41a681b48ae70e5420a43ed87da1b5a2a7cc6706c105360a68ade863b02a417c82f509a9030e14980c301f90b1657e825d811e2a720a6c14d1661076e0ed8afc83ef085c04441db83c216aa0a6c12d14d90416082877e81530a4c054814d04e20d620ddc31d184503fe02980fe83330b2437f414d833211c402081990152053423880610375002639a8009003d05361498cbd03b6153c0fb814d03321bb42388293058a097428d857308d60da43a942c5858a00220dfc4df046237020ccc0a9037e0662163c0450115074626f8cf2837f18041af4199833207dc05481f08353014c08041998a9e07dc0a681db0f7619cc05481a90332111c0e882c70c5a0d7c26a85d90dd2238c0df88ce8dd31a0425f8b4914f11a0646888cb09be1fec25b86f90a1d18b60d487bb03b6153c0fb814d015219cc0cc81d1058e08940cc81a903b6153c0fb814d015219cc3dd81d1058e08c446541d1888e2bcc6aa81d1119e234446188bf119a176c31686e90d02232a0e8c4d515e6074458741998a9e07dc0a681db0f7602a40cc8af3052632f446a8225119116ae46788c711a2230c45f88cd116214cc2ed862d0db208120ccc54f03ee05340ed81a903320cee1498cbc858f234c46b82c7117d07de19d81f68a9f0a4c2d581a90f7e0cac149854e83b71efc19581a90526048c0ed854f8e9203f20edc2930a9e02a433987bb06be18040ed812303ef1efc644898883b7048c3248d9109e6076c65e8c6c83b707dc38f882703b6228c57187f715a5228e0ed812b14c21fdc538482795e6074458887f789fa08044bb462f98ca11ac1b6862e8fbb2c1458b812f15ad1efe14980a906b11eee05482930ed30ca41ac4215810a08523a9c2931a7e0974317851b02e11d360ec8d788e770cac0b4472980be0e12054c293020202a41b841898172030412283290311065624f8384817b02f469f4189852635a40c4819504951c860958ad68e3f35b4537470f817203f237ec6fd16ca2c3a37ec58b0b122dda376c6ed0dfa22e423c88ba8dfb121447946ed917a23dc23d88f48daf0ed42c185248ce70cb46b446658652065c6b4457380b604021bcc4470ce615ca19dc0bd17290b5e0ed8a7a81530a4c65e8d5505ae097c0548293197a00241248da513490b5e2a78607015234fc05e8395082a0a4c65e8009072e097428d8d5508e20b5c1238b991b162e4216bc0bd0cca0b1639d84830e4102a6054829308e20b1403081b8858b34fc149825d0a36355465e847104be11ac1b483791a2a18ba054c2931a7e02f405c80c10c0e355465e81a90a9e02a427c816504bd06c66608118833323c447082c7119105960c98198815309c400a838f0722105408f833b048e09242668bc118b205940d887dd0f2e1cd416280a8836311c40d882d714ba1c7c03e87288677097c0cb8391099a0cea339c48308fe1e022b9c78310721204411433b9782362212fc57312d628a419d8a248333066431741a9864e0a4c0d4825f0ce60c9c0d4825f05560a4c1ac898f05262f6421b816c8ce7011c61d41a983521fda12fc25f064e19cc36b82aa8ce70e3c635466d809a021212fc293064e097c0d4c519055906361cd839f1501062614982770352340c0c681890c5f03043df44f9831a13e2316c56f0de60804679462580460edc6b245ff899216ea275c393086613ac19b84370ba115d62c38c1a8abf18cc66c453b8952021c10787f31a26022427980bb0999145e2af8bb30a7a133227cc189003d13a6295847f0aad0b761528d6305ba08a4661867289b715e42e7421d8316087225cc06717511186358808500960f4222dc29b1b05115628c852117820f021bdc41305fe16ea1a0c52f195a329c36d42a7854e320c2d1844f09a90a9e26784d1089e11346c6410d88922dd201cc031194a2ef403a8cb700e607240918039021a0a9a0e3c0810c4a0702086c10d163905666ce8d50821b163459b8adb086e12941528b2f038e0f9c32b86590d121694086815702b22a6402f86b1149e354459142a796f62c12146c4df013d09a61b48384836311245874055854a2bba01cc055007200c465280ef934a2c6a04bc5230a3e0fea02ac039006232940818097196e2dec03280ef00aa279a077cb7b160a32dc074c2a515ad01fe58782a515c101564148d43056216041cc4039806201cc0918075039232dc5de8b7b194a01941bf803900fe015404484250c5e1284044815715ae2c1458b82a5038e314c3764055963a2b5c5828a95162a2c5c1f28367074a015203fcbbd00fe02662ec843a80ff32dc5de8097007200c46528b7b00ea03a40b3837f08e20724110806b013209240d8849b04d201fc4828923040e241418a892708b603bc33e89290692355413d890c80ff01f403f87bb136226bc1468b3915ba2cbc25284b907ca2f92146c15915b62b845228ad907361294564426995362a6454f8a97147e06861cd84a501c3)) (q (ReplayFast.packedGroup 6 0x1f32480cd550a7a1f343b28577108d23fe12486070f0223f60bb87cc91f715c460748f3907a1f3416182cf05b61f843fa8739064e23ca478c8f1107a20e42f487f491f300541228bb491eb1cfc39c85e70e79211e59082b70f1e1f842f285ed0fce211c3f148e38b3a20fc2f1883884e70034652827291731e943ce85e10f4109ce1398a648b3b23d42f285ed108909ce590838f06d600641b488e311720ccc47c859d185609cc19883cf086610ea47cc391099a23ec41f883d0bb623e247dc391099a23ec2f385dd092e211247dc391099a21242f088f7892e210a473c8e70bca17ac42448e7907e177c41e48b98722238c590838f06d622e447384cd107a303c2c188f70fea17a447cc497107123de1c8838f0036091424684f1118a3534090843516ce1f7439c48e791ce238a47ac8010bc21fe2478c8f10ffa179c3fc48f18bda17ac42148b987220e0c4718b21071e0dac00d88e7099a303c2c18a4b11e2048446283ad117123ce14d853a91e32c1407487e50bce125c3f148e7871e00642c2859d11cd23a61ce8bad0809239e0e4801507062c145258b1700520e7409b806f0c3e1a8c66b8b1918362b5c0468bd11529238e590839106d6133c2688c0f0ae207543ce87a50bca17843c88d2b0f411e666e38798848f0a5c12343a987ce0ea2470c38f1a8a10ca46fcc0f0999235e238826891ab11c41b688d50efa1204242881b119a20c246ac36d08f211ec2398783119a1dea469c47908f61e0a468c39109e220c412188cf890a1df2466c53f08ad063e0c7846e85831f54396817d058216543e2454f852e153a465c1f300e923263e282c30fa91e3640f877b090a208a321c6430f220afc3e2464385720adc3c6462d801a01d417d807285bb0e440f5862c82f70a9416e823b045a05ec5d88642918f003400a8bb882fb1cb43ea82c90ff903ce0eb817c81af035c07948c384de307245fc8e9117b0adc16788e291770efc1da48b9811a2a5245ac6ff17c213ba459c46b0dfe34c2458cb51115f07fc55748ab84e211ac31943eb819a0fac6aa46df87461b7a27ac29d09e906fe19181be91470a04274403f815e00fa413c7bd0bd21eda1d7c3af07791fde145828112891efe195832901111eee6138346848f0ca412383608eff12ec587475d8536158a33ec6030fb508f62f5823d0685096633e86d10a250446088833104b11d4e18185948e9332b423881b484c30bbc1304743852e09241ac4735851e0bd41ac460d850e0d245fc84e884ff137430e860d0a2100fe13f803e8e4b19bc0dd42e188460b8238fcab9024a2992387c28f05ea0d6a37fc4ef032e13ca37cc1e91a5d1bb6632846b06da007a374c4a909dd0ee61dc83bb188d04360868b768daf07fc5a64699872a12e2340c41b162513d60c582c6820b16cc6a584f5020919ce2aa83de8ccb09bc135816c87d7367c064439587d60e54647462f801a01d2092c12515ad05ae140816a8c5b167c26845a38a8e0ef22cbc5970b461d92312c5dd0fe916fe1c884d08b3f167c2d787648883072c220442f885e34822d5c4a90a2d15ce04e862488ab05041f78caf001616fc686811f082a0cc422a82ac8adb17e42e841bb8ada06ea29dc2fb06b914de0ea8d748287050c66243f187e20e6227ac393191a326a232cd0902d110066a88c7b0801111622f8441840234ca216c6cb1741037606e80fc87db05a419c84f509e6110c23543ad841e339c29d4397872e08fc11d88e6872f22ec12088b4866b0a6c2b0431d8536180c67542e1865a312a08ec35d1ab20c9c08e42c7866a33a2162c5410fb50abe1828bec84c304443ae425d8a860a5413040ed81da347212cc2f3055d092e26383988447052c69341e18016046a0edc40f077906c625383a30d31064e23c809e83130f8c1d4416f896a07d20b2c5c11b66284a0a6c11302d104a62168c4a820f0db41c881068153160c3b24047808e153405482f505f20a4c080812902670e0c081412989a20e0c2208456820f134422c41059b22352a061c0b914c903063418a5f150204a452d40478186011a05ccb1702662ae202dc32b06520b1a023c293008e01041c18100808f0a4c08081050182041c02380a905ea0bdc17082f90526018402e805b00e203f41c18381017205941a6805f049606c4332825f029a1c94393818882cb0a4c3a1836104e234243178164820b030418e80a905ea0a4c08080611a5e0e0c0828bce82cb097c1628a76820b092c332825f150a079c5be40c18442041c18e80a905ea0bdc17082f9056a0a4c07e810106c20304030805b06220cac196832900e2022c0b28225046624fc49a88f9116624f449b8931127614dc2ed84bf020905961c18a6504ba023c4d289971541041e149810100c2016c05482f505ee0a4c07e80c100e202e41a783550bb2011c18e82e105f217ec222816504be041c0c9838f19f22ed40d8814d03b605bc53b419381520be417a8107052603f4222816504be0bdc060807104b202e4023831d05c22da40a68193003a0eb40b78bcf117e233c34088c882df16ac0f0816e83270e5c2c18765003d041e3a181070445059605482590172030417a82e105f219946b4819307da0e5c2c1876502c9111605482590172030417a82e105f2127c3328d6908ca064c1f683970dae35140b2c16504461d0a1cbc3971a71) (q (ReplayFast.packedGroup 6 0xbf446980550336132c590836d06d2127c115846f197e0ca4387842702ee20b440f85e11045109e3e687cf0bc21f4a115c0550996079413d827306da0da41968b930e1e109c11588fd103d109e3d781770f4d079613d81e51a360152160cda702e605d43e4427b84e62bd20f2c36504e62c8419e81e504f62d34160835b892e23c2160c1e50ac109ee11d805483cb167c02a827303ca09cc3a58b2083cb08ec5a340558582015429e848f07220db4006836b0032006c5cf80d1184a0a7c382859f189a1dc423683bd0ee61ddc06682b7015e2b1a02ac48f0582079402a8365096a2c841c8836d06d60da42ca835b17260cdc267849f19b21d443a9827b0bda109c40983d3087b076c404427b86d6208c41887e30f9e10f413d82b70a72112c35986110cce029c31b880b0daf151c20783c28c6f029c05786370e310d6e590848f06b6238a2cac48f06b62c8447182c100aa0dac47d448f86b61dd41608b210fea123c3c7859c891f0d6c160877503ca0cdc66c848f0f1e1fe2247c36b084e1fac1e987e903b7151c0ed42c186b60154590848f058223c2247c35b0dae2c820f2c35b164207943ba848f0f0a17ac3c0448f96420d6c0f28775091e14f43c085e50b421e1a247c7750f0617b43c0446d87220db400c8577189a364a0f2c35b00aa2c840f2848f0b3e0b04236448f83ca167c1ad805504e62c8400a848f058208bc0458595104e210c2f188c51091209e59085e90bbe2314422459596421ff43fc85db118a20020f2c35b00aa09cc59081e5091e0b0423688af045d0b061c88499099908be458820704022a8a0f2c27300aa0794615838318cd0796590827300aa0d6c0f2859504e62c84117874b0fea1f143d487d5058208c4152825515ce04e4562422f968e08bc3fa82310f5108be117822d0f6908be59085ed045e1edc3c7c29f173d190e3d482410f6916fe3d085ed0f39079600a81f103ca209c2df87910f4216542f187a5066602ec3c7808b0c8623023a5c33f15e915861c884cc86b701541398391071e0dac2b082970e96237c1ad832d064e2342247c39109e2123c26648df80aa15843a585bf05c60a5c1398391071e0dac1b0832d11a3160c46f48278722126426745618ac21d2e139859f06bd1586590878507221e0426685e71a561e0a02acb2100aa15843a5833d05360a5c27bc4f711fe1e123a5cb2111e2209c36bc7810eea17ac3c2456180aa1b5c1b28273169a2c841c8836d001a006400d8c4d0b3e2d7c19f84f70a062dfc277857117da318c3a587750f8a1fa414e85610e151d2e006801b052e0a643b887770e0a15860668c0c89ef1e0414b87f480ab1b5c27b8b2106ca09cc5a6859f16be0cfc1b68391003231345ed80550fea1fe4281859d16fe15c445585d318c6109c3a5405586ca2d7c1398b4d16420e441c7801b1aa60d6c278832b064e2dfc090850300aa1f8227bc6d706ca09cc5a68b210ac223c44688271036a13da457c015176913de3be801506520cb4195876f0f0e13dc04584e1115d23fe2f387828daf0db41b48c1108d6065c3b7836504e6005436b8bb51555234e1368bbe8e6f0db41b487f118221dd2310c36d06d2206c608877a8a17109c1e5436588e20e4428b8b210e6e11c41b2836d06d2142c478859d0b3e23fc4678c1106f218843f748cf906211fc40d450b88e209cc59087370a1613fc5a888ab06ca0db41b488d104da0a5c23588cf106122ae1c8836d06d222aa468c27306c11cde238836504e60db41b4882f182211ac13682710ac20de431083610fe90d9659084710e6e234423e845d04e60e44469850b08f20d943fc84f1052e062c0da48d396421cdc4688555107111f6469847d107123462388561104e0a6c3fa847b0ee91cde23883910a2e1cda423c47308ee1e0239bc62108ea11cc41c4621867a2c8439b8620904f0a7c2b0462188e223c431088228e6f0cf42388b210aa617b4478881f0c43132c63f45a18ae21d920f2c1e514f6077c53a446d904e1ea21b2c36916a2117c5a542dd86d22d6c22f8b6284e709cc16e88d106d20db423383910032240c2678c71099a07b41b2846d0b42207c23a84771072302c3c045a188e6235423c8c0b104511b60e48b5f16fe2dd45428847073a04dc26e85a108d90d961c8827305ba234448184cf03da0724266801906da31c41b4846706ca0054417881b121a2d7c5bf8b75150a00a41ce813717ce11b439b8b790c42196c0a98b8917a22aaa486c8d508fe302c4184903964209cc468890318fd242e41885e11069240e1b4836d08ce115c265853f11e2240c12488f912022414484c8d5107220bc23ec47d0f0124165bf8207155524063da87b70bce1ef2468c2731202234458d49038722134412288f092030e4428b456187222f6c2b0853f099923461c882dd11a2117427884ef120611ec23c8473104624043c1490391a2117416e839109de13c441c847508fa207c3c08901848623fc66d48d187220b741398b2106da0da4468882f182211ac1bc826d04e21bfc481881e91a30b74139839116420db41b488d1182211ac1bc826d04e21bfc4808823120723fc1ae88f091a30e4427788d119b623fc5d249019642179c242877b0f0a23fe1c8836d003231342b88bf684e70b74139484783922c8440f88ff0fea240441c85e3107e15c41998bed108e) (ReplayFast.packedGroup 6 0x12743ba817702ea1e4418087c481f3034c02a8b2101f21bf40cd830105f22c8402a85eb04e6207c3e68177060b0f143c042fd86d60da4285419b964217ac02a82f9028b09cc3ce881f028a066c3e642f99642161416bc00911e103e606980f905ae01542dd830716420be429b85be85f301542dd83070c5d0b5e07c800911e22c8212bc36d02e605d43e888290a9a116207cc0d301f2095c16b82e78602355216bc3c50fa20154139845284f715041de427386da14fc22c41459aaa09740a2853684af03e43d18055045d03e60698055164216ec07c85e5060e1e74117c00d00ea14da0cdc1790f3903e606980550b760c14183853d01f216d42b887a50fa605e441640f986da1162069c0f90e7a034c068872a81a703e439e80d300121cb402a8b21072200341b5801b04a608bc38080c703361cfc2dd853d078616d4676872f130215dc3a080af061217945678acb156607241cd83e5080a1a9425286be83370024396819b164108be07c873d00121cb45908a3d0e7e066e2f5873881f3002439680f91641054e03e8a9481a700243968b2101a61cf407cc5ed0e71034e004872d011628f4380840f0e5e0e3c1b583691b0609bc1e783d50e61022e590838f001a0dac00d873f082a17a439e82c501a2150406383c08013066c02a838f001a006c045800901a60ad407c82f505f60b8c17e824903d21f3439c811f0fc220f43c0827d0e3e14d41c180a7018e095c61d86610e4a1d6a07cc22f0f39034e0048055001a0b5c004808b048a1ed447c80d301f20a6c6aa8d5911e61d6c03e8aa681f3022c006827300e60024069883d04921e0459080151072176c41f832d0666263c53e87e10e2e018c3e682c319bd034e02a827a8013015400480d301f2054c13dc37b037609ce02a81f882a701542dd8273164222e4196843519b103e6069800900aa2c841c7800d003618b417e82e705fe0be408f853711721c9c2b8871f12f2033a069c5650011007617c8bae80130024068800900aa2c8400e862d05ea0bdc13d844b11e900765908009051e0db41b4835d04e20ca4196815308de240448584dd163d0026045819b00aa2c84004801d07060c3c58e84fb04e609ec0fc803901f2292c58f8b21048a092419e839101a613c427b848d00ae1c4425b871a84e700340e4807504e50c3e17d827b045f18b429b415387220ca46c540d3872214ec1228d8a803b007414d819b0ac6146421a8bc301a60e4424884ee803b0074004808b0336034c14d8391071e003400d856319d61464066849d092213bc3198bc306ba18b40a7842b1b45034e02a8b21163a13ec58f401d803a0a6c004819b01a605241ae83831311034e004829b01a60bec02a8b210cfa14fc67187d10f4605e4414413b896e1e5a069c38f01a6022c01c815281a704e409d813d06ba35641938b668013034c004838f0036046c0cd83831875034e004808b00aa2c841b6800d06d6006c00e80cf058a034c1dd822f0bce17743e78845065a2f4c4c7830f04921e0c22c8177104508be590836d06d61f4442185e110920cb45e9898f061e09243c28459023b05dc41440d3811606ec5908009001a006c00e80cf058a23d414c82210336015432481bd08760d341c18c3b0202238406985d109ae0acc1878249048a240467187e510861d8c3c287f706362fa200ec19b070603ea004c1bb00aa2c841c7800d0036031c11780090e3e1cfc3958701063a105439780af1596161c5674009853606ec02a8391071e007400680150036047c08e898105c61d9429f845b01861cfc3938335001108be04581bb00aa2c841c7836d06d6006c47a871f01862c7408f811b082a08bc13d84bb097a20a4421854b0bc22f4c424422f864e0b8c47c835d086a19920ddc00d00e5022e590838f001a006c1af81bb1a820bd417182fd023e022c1b0829b053223d4063842681170e4400a8329065a0cac279808b045e1ed43e085dd0f7906ee02a8b2107220db400a836903760d841388329065a0cac279808b045e11bc3da87c10f6213645a88509170506ee1af805516420a6c14c828f037618b41b241bb801a0bfc03886a703750d96353827b8f461e842f3879c83770db4006836b00360bfc01d8727018e030a0cdc19b0c5a06ec1b282ff04f61e7439c806d14c90d961b2827b84f62c6a1b2c1bb033618b402a810306c911b6215866884f7015413d8b2086cb0d943ce444b80da35d20ddc65f03360ad402a8b21071e0db4006801b05ea0bec17182fd023e23d421380a7018e033c14c8bc703762d3c12481e5163506ee59087cd107a20e43f0881f0bb60a04333883f0cc20cb43378361037623e45fe875a884f18b438f4365907a207c19ac4bf03aa2a1a0cdcb1b164201540cd827b8a0a2c720cdc35f066a09143da88f904920db41b4819b08ce241413d882e866b015400682d780ea09cc3ce427b908e11f440f853f0669066e1c8836d06d222ac278819b06b909ce5b081dd05ad08ae40f84bf107907961bc878c80ab0d9402a8b1a833709b4235405583ca0e4402a84cd089e1d741c88055099a113c0f2827306d6066c607835f07221344171838f0b060cb41b0419b872213440f282731642003400d8299051e1d941af82fb03de2604063871f11e901560cd805504f608fc0f2860700aa1e740b987cc833707942b2827303ca))))) (q (q (q (ReplayFast.packedGroup 6 0xcf40ba82cf057a1dc43b98d55066618120bac259068d02f600480bd0f020e441b683690306133458d88d508d622cc0cb817483070024134836d06d22c6c099877b03ca211c301877d0f66093a05ecb1b001202f40c181bb032a24220ddc81f08f6206a0cac36d1199060e004839106da0da42358467032e13cc0bac5fb049d02f61c8836d06d211dc2408379105e11ac233819709e617e41274047817a0e4400680470f4601d42698536808f02f4414804710861e141c8838f06da0dac0bb87d10a863554068852505d217dc2c140c58646370a05ec04710860db429f845711ee011e3c282210516011c00485d9017a1ef40c1883d049e12141aa8357197a1f4469a86e10c9e1b440d3805304d2123441984dd0a2102f600487850516154c110836d06d220f424280bd048a1ff43028b93066e20cc0c281750dc2193c06281a682eb1e1441e84850bb20a2c1b585570a4e14b44068439077903163c28185090a00242ec80470516088402980570e3610dc6df80fb09ae029c2eb8c69018a1f946c38a6306761f4205ec78507221e8c2688256808f00243c281750f7a060c4148483051608842ec860b0dc2193c0d3817700ae1f4438d824f10760e3c00d8355008e02f406f8415023606ec324873e82eb1e1441484830aa608841b68369060a176430586e10da205d40c08185106611bc5c984d7107a1814287824509761e8a0bac8290f0a154c24183050bb2182c370864f051608841b68369034e05d402987a3048a18145c98194860b20a43c2808b0ffa09140ba87a281530cb40544303859a22f2180c36b07e10b4e0f58d4e83630d9c0d8423585a608d2176c5e51b610b86196856c85af0a6454842c58c020dea160c5fb05c10aee1d8842e85470cb46ab427b84d60a8a117c3931841066e1b68369092504361eb871681f30b043bd877102f21daa06cc787105a05dc3e940d38ee6015c38440ab87fa0f0a054c391071e0c9c054408b81a6022c24b80f88117022c41483c50f0a03440bb87d0811702ac069808b01b22c842f5819b103d036659085eb067a0db41b58369105614fc24587db11ce20243c08717105e0bf45e985330506061440987e101b20c4c15e86130cc230543e6835b17c5022e1b58541021a022c1de419b878a1e0406888fc821b0dac208827a81572c8419e80ab11e2048c006801b021a0b1406880ce821b048c006801b1b7502ae590833d015623c207cc8c704d102ae055812306060efc59085eb045e048c1818abc815702ac06880d396420cf447840ab82462c8419e80ab060623c2055cb210bd60efc02ac80901621f32004cb210156015447380550156002459088010c4a1ff202ac055033614f407c80d302460e3c1b6800d06d6006c0398765007615dc08f810d024a29ec0938a5e821b2b1c559812b14b501560cd853d01f2034c0918055072200342dd85b51302043207cc2bb0336034c091800d003603e2055c2bb0336034c091800d003602ac07cc0cf058a031a055c00905ae02ac3e287fd0336034c091805516420db41b583030dfa0c345e985410fd20ffc07c42d7833614f42d0422f87fe2022055c0d30246003415d801b033602ac16280cf071e105411782ec81570b5c069812303360aec006801b018e0c0c02a8b210bd60c0456787cd01561c5a181c38f06d610542a083c086032c842c38b1685af034c09182bb001a006c063871b0fa202ac55c42bb81a2066e590819b05ad08be1c7801b023e11b408d419b833608bc15d854901a6048c006830100e20c0c13143018036034c091838f00aa0b9c08f871e8577015417380d300122c8400d8123071e047c00682bb06020c0c3c880710a6d0c060918bc1160a1c8453242bb8a92168409185e30fce0aec58285490b42003418180710a6e1e92117c0d30246003400d822f019e103c0698123001a006c06782f18a8e0dac1de422f801208bc3e282f1077e1fa417cc3d907a61c2c6a287ea85e30024069840f0fd202c455c422f96420dac2f186d7045e034c091800d021a01542dd80d302460e3c006801b023e0bc403880c285db048c006810c845f034c1178ab902460e3c00d82ed0176046c5cb82f917e61f0c05887d685f31d1c058874e85db203c05887d2845f0db41b5803a8337034c091800906da00341b5801b0ff208bc207880b03361f3c06782cd01620bb20cdc0d300121fe402a82e703350bb601d8ac685cf15242bb82ed0b6d066e09187e305762c14006819a845f0dac2d1822e83370c0c038819a845f01542dd8b2101a60024091838f001a006c41c859d19da02ec2a4811b019e08bc06082f100e108be091800d0036033c091838f001a006c08f810d80e6030207cc0b11595034e07c80d3021a08bc6aa814904b908be07c80d300122c8420988f0833714dc3d0410d80122c840cd810d11e1066e086822f03361f440bb83c50f09066e117819b16420b9c2f588fc85cf066c59085eb060908be0cd80f901a6002402a8b21082623c413988290bd6207a0cdc00900aa2c841b6819b08b209cc2a288f0833700243f780f901a60024590841311e20f143ba817702ea1f141738790821b03e420980d281f3034c07c8009021a1ff402a85bb060e08bc3c8410d80120154590819b02061fbc086858716fa1fd423984810e6d066e59080550dfa002417c82730fde) (ReplayFast.packedGroup 6 0x152c1ec880880db011c045847101ea20f405e80090bb20884006801b032a207c298806101aa1c5c404806d04920fac3fa825d050a1f34057c2cf015e1eea036c391099a003403a81450f3a034c543806d0e7103d605e804706d20db4045847118220e4403080f508f211cc09d819501aa13340ba80d3163905d640287110722003400d824307d613c43d7825d09ba1f240578ad0827700241b4836d08e230441c888431046040c22b82d309a2153412482430f9e1fe427882cf05b903d605e804701160da41b684711822018438980f5119e20c422b854b07b2201a07ac0bd008e022c1b4836d08e23044030871300120dac06a8807086e0f2c1ea8810817b235c045c047017a04ec0698243049203d40d58391099a088404580090bb210dc24e84950c0a01ec2788c6902ea12dc3f787af1046206c14384dd013d05d600485d90fea1ed441c87e1062a0a1c15e8cc882770e4405e84cd1639022e41e88290ffa1ef404585d9027609fc419413b811617641b68369033611bc42184d70a560a1c04f40f5872202f42668b3d008e03d409d82430f6a0da41b68c11072213c400a8bb5120904ee1c8836906da011c60880f5048613c405e80090bb204ec40d87af09ba2dfa09dc36906da011c6088221096e20cc13f87bc81eb02f41c884cd167a034e06987a302761e72069c22b097a12ec41440bd817a033e2ec8008817b2c84023839106da003400d83690d8a02f4067824908ae040c302854b0a9a32941698333070a2d7c0308439019a055407a817d06061caa067c39109a2040a05ec49b008d01ee1b685270a6214a422c8822808f011c00480cf02ea02f423885d904420db41b480d30c0617ec21b807b00ae1c5c38c871d051614a404f856b037e135c26c870714661c4a03dc36906d60f2c0c0856b00f60436409810d107106061b4836b07961c7442283d7103101ee00485d904420db41b481bf0306371c6e0818109ae1bdc36e807b0f6e28cc418418380121764110826504ce060c0d387b70ca2091436a87a1097a144a0c0c0090bb20db41b485c51b8e135c0f28c4108de1edc0c0818283cb20c40cbc71307ae2042069c009019e180c02380bd02ea033c1c180d283070a2c12c40d3801217ec6a28471187636bc0c1800908e21764110839106da0da4069824509e611bc0cb851103ca1f0426e883483cb00242ec856b037e13643d841978d9e1b3436e86f300f61edc3fd884481a70024110836b054e034c58e4183801217644098839107e1d6c29482050ad60c9420c85c70db1034e23880090bb212f425b87450f4a1e5c192856b091a1e62067c175008e002405e84710bb208841b6836b06d209441278383087210dc1e58257019e034c4c4821f0c0a1fe45c9828b0a5201ec04f849f0dc2135c36885d70a26146425a845881a711c4004836d06d21c2c02b80d30c0a2e4c0f240d38e160a2423885d90bee125c24888010fe213640c140cf8442011c05e800902ea0944127838308720da41b584370796095c23885d90722033c06985590bee125c24883bd099a065c389881b00ae12dc52841978506060c26c871d10320f544074183830a144436786b70c9a29040d380570e21034e1418471001217641b6836b06d218140c18b93030a127c0698bd318d2152c26b8dbf102a202c1ea871881a7034c0cb40cf8442011c05e800902ea0944127838308720da41b584370796095c238821f03060614067421f89220a320c1c283001217641b683690c0a2e4c418852900f6027c37184d717d631a40c187de819f02f4004843906d6117406783bd0a96150424f40cf88ba02f40238009070603ec01c898902ea0a0c1108251049e10e41b4836b086e0f2c12b836d043e0b1c06785270a490b1e004828d0c0a202c2be807b058e1f5a10fc45d017a011c004838301f600e44c4817505060884128824f08720da41b584370796095c29980cf051a087c30288150afa01ec3ec82c78dc62fac0c140cf86da0dac06786050ab21492067c45d014e11c42ec822106da00341b5801b0bee175c292849f09ae113c2a68dbf03f2033c17782e8843f02f400a8383008e00246d780fb1312093c14686050b960b1c042821e858f15f429980a70012176411082c705260f4c174c7e319761f3a146c989072215742fb810109de0a3212bc47100120e441c7836d06d6204c12b85590aba17dc24883bd09de20242928583065e0f5438b8101051b09d468f821e84af1fd414180090bb20db41b4860510722e4c2948205105e1b8437181850c9e2fac0d380570e2e03ec053825703761f8212bc333056a0ba40b587cc832f0a0c0cb867b0306095c3f18259834e2fd403d41838506060a12bc28304ce061411e82bd0fbd07963fc87f1051601ec0c28c02832f1b74326807b034e061441840d380ae1c2c38c828300f61b8c5f580d303070c4c15e823c82eb011c05e817503061dd4004878108e217641108437032e1e0c3028529050e155c04f86e309ae2fac634877303770c4c15e8342832f11c400485d90bee12443c3877d0ad60c646e34183801217ec3c3856b0f0211c42ec81bf0ede09143b584bd163905d60238009017a0e4426884cd1b0e12d43c084710442060c0ba8774830700242ec822106ae180c2fd8245197a1e0c3c3876f0ee214a4140828c82eb1e0423880090bb2)) (q (ReplayFast.packedGroup 6 0x432006c04100c2015406c80090bb203d4238800d023a32b436d869d0cc6035405e804706da05ac053801b0c5a02c411f80d300da1c1401f877701562c3c0548c550ef502ae00485d907220dac25a84cd089e02ac2c940b18082018405e804701ea11c406c800d01aa047400d80090bb2015465686db0cc60db41b58781045205dc3da881f00da1c5c01f88090a96116429284b50ad20d0200dc055003602c43c0823303e21e72058c239047e07c43b540558ee208fc3e6401b801217640b5801b05c60b9407c8107015e152c058805504721e4a00dc39100360bec26886a70ed608fc3ce401b803602ba08ec783047e20e200dc01b071e047c00485d9195a05ac36d80a70d3a03041fe8591033217ec2b587e6821b0ccc1308085042a1bfc10c40f5801a01041c8836d06d2018405e80091636242423584670bf61bfa06cc0410f0a08fc41e40d3847e08c43b740af8e4608fc39c4061808e2bd2006c04100c202bc29f800d002a018c24b8bb6815f018424b826880c3018415a8041008e0e4426680af03f603e2057c047001a0e442668061056a232a054c0a902ee1f3425b87d081531e1425b878080c301041c8806109a209cc07c4061808203d4054839101ea1334020804706da0dac1b480090bee180c05e8af301a6018429285270ab209a4029801908ce0364057877b0efa211c25b8b54815f04343f887c50dce02ba086c56b001217641418319047a19dc33c86f30d3a33942c784d9096e206a00cc391001a006400a801b06d21bfc37684ee80c3011c1c8838f001a01842c140f5892e0652069c0090bb21e043e6883f0fea09f429a856b06320d0c33c869d0b1e05dc25a8273103d02f605e878104761fd205ec23f04821dd2057c17704fa002440d81850bee180c0d380d90fde193418c867b047902a63c2811d0fa101f63ce82d90f9901ee00a80ae80db0ca4069406185de01cc0fa4041801201040c58047002a0da405e8061070a1274302833700da13d410a406d80120da40308385093a0dac21b83cb021a0e4403e836900c20e1424d84cd093a02f4023806d10461fe425b824115fd01b6020818b008e01840d9827900fa00241b48385093a0e4424d84cd00f602f4302833708e210e421b85d90aae1b84368806d037a175c26b809f0a1a12dc12087ee80db1b6c34e86e10da201040c5804700c206cc148807d00120da41c2849d0722126c266807b017a181423885d906da0dac2a88bd30a4a15a403684b70a26163c12088c880db1fbc120806c80c302f41b4836b00fa002421b83cb0082062c05485d9008e0e0c03081b504d609e414f82910c0a035407a813315ca12d42eb84d7021a05bc09d89a10a1905be3fc815384822bd209dc479032d03d6020818b008e0e0c0da829f01522c6c062c0c5107203144178475103d0316467847308f2208a05ec0090082062c054804707220ca42fd84ef042d01f641e80bd04821ff403e85fb001101f6020839100fa062c05484ee817b0e4403e8041031602a4277813b001102a61b6836902f901f6020836d06d228cc419883d00fa136442480a90a06090459085fb0ff902a600a804700820db41b48a33106620f403e84d910920cdc10e80850276231203ec83d0082062c023807d0482348c3fe407d808e2d42020c39102a613cc0ba80090bb201f40c080a9072201f40c084cd02a613cc0ba8047017a0514020883f106a1f040c1882c8083054c1c884f302ea01f40c080bd028a133402380f5008220bc2708b508083011c1c8815309e605d403e8181099a02f40a280f50ad600242ec84df16b212dc062847111ae2f2c020806100d903d63da87b10f5e13640b740bd8c06002203ec15300120e442798175008e181403e84cd01ea02f441f88350f8220b4118818389ba05ba05ec5d9017a1ed43d887af09b212dc5a040bd8ad602f4417881b0462137c0b7c4b716b102f60c384e1017a1bdc35b816f107233c440f416f817a1bdc35b861d104611e40df40f580121764054c83d0f7a20cc414823108e609fa03ec39102a613cc0ba804700fa20f43de88330306210a03ec1530bb20e442798175002a2ed4023816f04e20c440548327069e0cac2a6818900fa20fc41a8183108901f60ba80f5105e1d5c11884df00fa2a9207ac56b052e138405e86f70dba03d441c87490f9903d614b80f50462060c5798ae9054a1f8a0c4c7b50f821edc3d887a709b2339423c86f1195905be2ec8297072213cc0ba81890f6a1f043db87b109b215ac23c8359056a18b458082390f161cd43d3816f068106261c884f302ea06244178839107e14a42b584e1017a1bd434e829706b20ad4316858f096a2c0411281f50f3906260ba8231031213745804189846220d426f8b00830708c426e847909362d5a0c0c4990329054e00485fb02a505d61b68369031d054e0ba8145001200545da804702a610dc21c8a9506d22bdc57d818915f105f624a846a82eb0514023836915ee05140048047086e0dac1b48afb07920f2c3d541458c8608b411887f48277011c1b48af7086e0bf457d83c9102d03d61c7801b18f2048206ac5350a521f3a069c62d185102f62708cf2815f36dc10c408b9b6e2ed2036c0090bb21c4440287ef0f9214cc14280ae808f0da41b68047011611c460880bd01ea20bc036883908ea207c03084570e2e) (q (ReplayFast.packedGroup 6 0x4be152812e825704ac0ec838a825f073409782df1aee19c205ec1270179063e572818f0ba622d20bcc69300dd05ae0b581b4817b072c05e40ed81da0f42069c0d302f1065e1d0841c832b01a4051801e8327294c579418f84e22f843194189990603e20c3c3bb193505de2568176830b117c06c4183805a1ffc659417787e603e2069c3f3096203e2054c4a9015205140698c5f02ed060602d8742815f1634057417f814605f61d9810682f32e9c07c41778b66133206cc04301b105d60938ad680130024125416f80121eb20b6c00918c103b600480ec81bb002406e416b801213e20a2c009097104ee0048ba2825b002467f411f8012323a08ec00918ed04460048344821b002467b4109801233e2083c009192503e60048398816f002405b401f8012007a07ac12d15ad036610384a70dbd03560e98b8881a7002425c839503e23332067c08900960ce40b440af894a074c05740c7854a027408440c58b020ac205ec02b04aa05ea058c1af06a502be262817e80ab002425484b900ca0fa402a839508c61334636855f0dd102ae0af864b0cda325a054c7f308c6015203ec0f1157101ee0e9817e80db0cb42fa8cd880c300845324055801212a4033869918e1011e2a58c448083028c0188c9502360ecc0b6866501be321441b80c6807f333c2d98c9c803700246258dbd0ba500661b383e318b5005620783be801b061c26e82088013002400685fd003201542a48047002a018400d82870bb200fc18c80410691011e22e836d08e2115c06240418cee1bcc33d86dd00c20c6400d8287003200342ec85570a2a14b42e284d90081005602a8061001a0054036403f80c2006c143800d0be6176441f8241007e271400d8019001a17cc41f847900c20a1c2ec85570a5a011c407403f801a01542a480610be60db41b5803f00f9015600d801900c200342f985d900aa20fc3e98479048232b43718beb0cea1f9c06983170ece0444057874080ab003402a8015017a08841c885f300321174277807b0289015603083190152018418c801b050e006400685d906da02ac1a4867b0dba0154656881f08e22ada055c01b0a5e018414380190bb213640c940a980c2006c1438019001a17cc2ec87cd08f202a40558515139102a61438d5e80370064030800d0be617f42ec8839108a090426c831900361f3c05487e30ade358433a40a980c200342fe801b003220e4120845d0bb20db41b5857701521d443db85250a8a031413f8822815315dc3e7836d06d61e840bc8bab1045006e00685f30bfa211400c883909b2018412085d906da0dac2a4801b0fc600fe2bb852480370c642b785c50df62fac1a482830f061d4c3d082b9068d0066030800d0be617f42ec801b107221144188241003211c401f800d0bfa006c1b6836b01521f3c2a48524815300342fe801b1062018441c82410be621142ec836d06d6094c05887e30b36165c29285451046033c3a880a90efe1e82067c01b001a17f42a28823106217cc1c884f302ea05dc3c140b186320db41b486750ade19dc3798d730b8a328c3db401b801a17cc2ec80cf105e006423880d50f9a32b436c86e30de62fac06c800d0f9a17cc03085d907220db41b5859b0b2e14942a2881f02f21e7405887e10ea213cc0ba801a81b3018400685f3107e0c642ec80150ad215dc2e287e109ae19d40ba80bc81ab00342f9801908e2018441f8319050e176400a836d06d60da42a485250ad2166406a86d90dc61bcc5f585c50692135c519814481ab155c29681bd1011033e030800d0be6176406780d501b203d408380f90fa60c64246860d0f9103e6246849501ea03e408380610bb214bc143836d06d2006c519809f89ae027a00dc00d002a0db41b5824f0b36006a083c24100c103d6030800d002a03d4036c0bd0ea601b207ac00d0be601842a4836d06d614942bb807d050e17644e2800d0a920db41b585250b32018414385d909d2155c29681bd091a201206cc0cf00c20a1c00685f30bb220d41208319069219ec36e85570a5a011c40340d5819e0184143800d0be6176400c883504820c6406987cb0a9227142ec836d09d2155c40d852d08a2201c2d382f081a70a1c4e28cac819f00341b6847108fe121455b862080c3005400685fd0ff20db41b580610a4a166417c80ce80c3005400685f3100217f43fc87f50bb215142a487ef0f8a228c36c86b50de601843ea80d30fe218743d4875102f21e42069c015001a15243e285450fde034c0bb877481a700342f98495003101862b7831f06da0da40e885c500c21ea2067c2f10fd102c633a822103e502ae05587cc80f7062c03d40af859a0d1a055c7d306da0da40e885c50f4e135c26c8a330f9502a63e782cb0f4101f618c83130fcd01b611b82410f39018626b84d914661fc202ac52b08ea155a023c36b03b501061b5843c80330db41b4801908cd00fe1b683690ad215dc0df87e30f6e0c7c6b34015819e005200dc59703e50056006860116410036030800d0082011c05e80150f0208e4069876b06521cd200ac00d008202f41478047046608fc114879d0f6a0bd43b4400d8082011c1c8801500c202f406c8055001a0ad416d82c3015e00fc11f822900fa1f8400d87b4807f010403080d900aa003416d80af05860b6415a80bd008e0e4400a87810ed61dcc069801b864e) (ReplayFast.packedGroup 6 0x9cc09e4147827a009c03c81850072051c0c38c86828f014c07d816708e2040c07781db157203c442d413d88e208d41c280271912051c0918cb115ae08d406b4027806e2c7c01380ad84062992038c06907de03e2013c02715ae01e41c084351632076c1d48b14804f01e403483ef01f212a409e838307de01a407c84a908720e0421a8a6515722c7458d8b21162a2c6401381dd0aaa0e940218a8f079201c4343868b0c361a5c6a380ad07b5071e2548425085603e43778cbe831f12a40c741b58a8a10fc22b41878952019420680f882fb12a403280f9081a322201fc3ef00d203e40c3803e82f712a4169843a827b10d403483ef027a028c40e8c4f0766041c15488250772032c64e843905cd04be282823280e30dcc345869707bd00de01b8071070204bc57a8b1502f62c6a097c38300e1046e56b8079160a2c54074812f038e2c8421b81da80e306d4525404180e204e45de8755191205f40518139006201040648989104a046a0bec7550272028c0be41b5806e09ca08dc1390146046c0da8c5081032e1c5564037806e01ac0e6405986e2292a01bc25300b200dc03c808114ca00e401283fd077e014c07d81ed00ee2ae407883b710ea1c340e98b05027e2b5c5b5857284a72c742518059039a0eac03c8081000609f458281e900ee04fc1298ad684fb00e455c400380720ff41df805301f6009415a858d157203c41db8003113e0f8c2dd84371631094e2b986350cb61e22115c0f1109d07c6162888e83cf303c640407b9b0a2c4a02cc07b00f200e402c407b949601e40e68d0f0df20e0c077807a839b01e402c40f3889200940d180f282db019c0b6405b85f6016a006c321001902de68780b6834b0d9c11540418272010209ac393143d03661d181cc816b09b40f8408f87ee341a00cc3a10031023608685b480070edc078839b0b1a04d4203869f0d4219ac31880030169016653282030706023402c8a650406069458b83811636023c57a8b19162a0f8c1ce8d3d01b2094c34384a10c360b4c1338b04834b0694101408d83ce0234532427381222bd20f3ca6504060e0421b8b1b162a036622f8b2109fe03620d2c0ef162e2c6c1ce8b1d03ce069426042338b0e08cc2248d71145509a61e4868b0d2e34ea133c39d0d91094e1d58367071a34f2103c409070e100a02cc20707fa0164046c08d046f0e0c525420787fa01640468b1b040e08d61c08a4a840f0ff402c8b151a7a1a1c32a8c7c834b0e0435d81a51629052627d85c30291080e0468a4a835b023c57a41a58d0a34f20c2cd0b00722dca0a4c715043222b2040cb1700b301641bf808081af035c58a41418122292a040ca65152a10d41c1808081af2ae411b8b1881032c541038b191496354434786270102055c0a0894a81370f9c20d40598136016406b8a9914d200e457c80910702293a06bc059177a299202cc09b00b208841c080fb1496024454e8a8d0a02069407881b710d5016604d8b1714ca0e0457a8d0b00b207b403b841309aa111c03dcab9152a01ec582405988722c8455c8a4b16362a5458e84ff0aaa00dc01180f100b1026e0a4809b01ae2a645988b2302f714040c240d7977a295c5338a6d0406010c372868f0c4e02040ab881d086a252c535409b8292026c534803915f1026e0a480a7177a295c5338a6d0086117c21a86e514d61a3434583c90c1e1a6c34b86ad087229cc2aa84ff0b8619cc0d684870bde015c04d862b0c72035a0a4c253046a0524591822107462cc4280845f04cd0526532822302f62a5c55d8b07012200ac12a8a4d191232c4091814915ad05ee58d83a302f508d658a825316362c7411a8a9484a72c541348a6516362bd46878a4b04a62ae202cc1a30892016430b848884d32c7454a8b151636081c27140b3804602ca133c44115f10996300825081ab01140428163176a30e46d5821680f703543e3807a84c307140d341e183be2c120a0c14107de078465742598066007a0bfc3ef027a05fa0cdc3510f2905b602786b1034e03ac0cd816c84af220c44982b7111102ce12a809d054a340432b86310c8e2dbc059421d843a17742f0899e84a703c430a424b82be192c61f8089065e02a2124c0f1156906062bf818081530ab42bf80a88417013c67386b10416056c1b1417d87ea05f20e1c4a70d82070a11ec1ed194a01dc01881508303160407c405b808a060402d8062816f01140338ca9196a30dc6448183042e30e46248191016d08e665c86191a9108de04e8a8f0c7a307a064cc85075e0322100c5c3040108d610184e2846715542248a28845b32e435d84c280030004399422b8742264a114c0f11581089e64f8460844b250c4a482b712a1016e02d8c28843f1974347421d9336176c4cc421989b6173c2bd80f8820b07ac08242018402129c65586cb09c908564a8822712e108264cc85e313090816255846e815306d4155806901f1015602a80a8839b14045ce417b8396081206bc28501ad05260e6817a820b052408242058a0211120f8c2751811079628d851f0b71034e254806501a5076e58c894b1529074645f88d911ba0af446d41bf8672006a0dec1bd130608d44df82bf13b905962e08165141a0bb42f38a10837b0cf451a8982836b16041564071806204e403841ab96be2dd409a8acc834f1194042419b9a2a0df20ccc2bb06f9)))) (q (q (ReplayFast.packedGroup 6 0x1ac21a8d110276059c07d83bf02aa0ad417282ef05d61a9c4be811102c208441e78279004e067c43d887310fa21e4007419f833e292a0ccc06701b206441fa815f0331067e049824883270364033819107ea057c0c98199822210ca0c9c0d901ce2db40c9813f14c9064e06c819102be0fd40908213015106465b880d883130bcc637416782ce0364558818882cf059c0c4cbd101b1059e06c83f502be0044025812102ce2e2c6d180c6830f346406c418183d232ca033c06701b105a60b784cc803705943dc801a821334240848bb4822f0cc408b816882fb06041594175895a03e2096c0b50b5207ac16983551b0e093425681b9053e2f52093c10d175503e603380f881b712a410240c78152057409340bb80ee104c0de408d82ea031a036c3bf109d007605a8067009e1ac4214842506fa11a46cb400d929a251415b895480071c0c2ec886b02fa21c4006886f0bce17ac436886105360b041968d2b0ac603e400d88670a32338421584b705c213ac254808900050036435817d10e2176438180bb10b2023443685ed10c201b41518cfb05820cb409688650222007427380db10ba217c434823105020032046c5f10a7a09ac10d8cd9086a04b4254808c82fb17842ee85e510de21b42b2886082632b0c0988a7282f711245c2417784ea012c045416782c62ffa0a6c03903d210d40a841479b0200c401c88ca816f17440b180b6827b15d456b411d80a603ea032c1c50106069c045810f0322007a028c337003500560328015095a04342668015095a019406c805101f215ec1fc810d02ee2b942688497091a07b4277813d0876013430287bf025d014600a851f0a321484032811c802b005406c82230ec210e40a381ed00be0eb464380b5194a10d4209800709aa02140d3834b186203ac028825109360e120a3c0d9002a088c3b08bbd028e00b4022817d01aa04f20a3c01501b2088c21a8b0b08722c4c3b08065028e0dfc0a08ad707ce2c1c524841b162105062548145010e04d40b78140828f005406c843904460d7c21a8af3162601940db8193028e12a40a28135126605bc276851702c9051e06c8015044610e421a8761032606dc579835f156209844994015802a2c12095ccd50bae02de19b8088802b036405b84ab09520e4c3aa8d270ffe04fc0058007176a021400a81a701d60714620837d025622ec0f3412b9afa0e1200ac0b701b21ffc0038085176a12ac254801506fe33f4214837c802b03643ff8007176a02dc0428d27027e35ac0058d7d0eaa0e4c00a8429077e0e141da81e6802b04ac06c87ff000e0214005875503de135421485af002a334a095c0d909521ffc003808b04da02143aa81ef098e2f5c21b8c05061502de03280b7060204ac58241419a26133209ec261176904be045804b02d207da095c1ef1b32134205bc06501b203e4095812f016e04f41bf8141028e072460784cd029a176421b85fd00f60fec58883a702ce05740898073000e2ed40458c391b1d059e04280890cda00d410b8c67093e11740b3868706ea2c1a0b3c6550385053606c837f016e10ec2dc81e5084a14f4044866d1466085c633849e828f050403280d901f201dc03a84cf09a2001c5fb8d09176a021421b81c5029905060f684cf09a2126c1328bf6827b019406c80f9025602dc09c813d03da329405a8385000e133c1a581990d6104f606c812f16b6013c35887ed033102de06c8c011912343c0228c37016e044c130413986de0e12097c0d91a4e1ffc09f800707f61094042412b80ca036407c83ad160a349c3ff813f000e0fec0e380848007000c54f409580060252094c3a70a060802093c32f0111046e043820f0b9a34dc5a98089185a110c1278c99035e11aa06cc0031529034e0e7842d01b10316046810d0c7502be696825b051e0942048c3f30af203e2040c36716290126251804880f330bc03c4017802e02945c3818880f30434259406980d20202024c4fb009101be10f8d5080b30f9c0d2404380de188c0d8404181e209a46a8403781ea2c5a015c39b01e500a66a180c501f1009e28e8c168007000c01b8b1e800700a400180271496034c13940278006009c58b802900f2014c69783811a1e35f402c81c9162a2bd458281ff0236067c09d804116322ae4547825500561914343400380062bd4021809100b1010e0018af502822c740018af50a0e072c2528027162e0e6c0148c890702048c58a8367074a010c00c8b19086e2c846718c07045a1af41f286a315ae081c09c80d680072c742528027162e00a401c83bf1572035c0eb80af163601641c1837f01e203ec58a8875074a07a40018b04815f2c740eb839b08e21124081898d03d202bc58240d380ca12a407c81ed024e2e9466d844f089a126c24680d304a2180409a412780ca12a407c81ed194a0e145d28cdb000e06d41be84ef0c6617cc09440ad81e22b0a014ca65035a02b4013813d025e0e045328b15073a07540148147160a099c30c8685151e04ac0938b18828f0e0c58d8381095205ec16981eb0b562c845d28555116a1e7c096412f963a0e0c09e8103025e10dc58c84a5004e06341c08b1500860062097cb1b025e2c8209ec027162d049e09d8ad681af0edc55c4027806e2c7c21a814704e604f458d8027030a00e4685837f15ae2ae4582812701ad051e02c813d828e) (q (ReplayFast.packedGroup 6 0x17c525802b0b0a16f43758b1d031a03cc58d402b8c0a0a54150830d019600ac0348b0480570364186805f149601e45878b5f00562d7203cc30d03a200340d58057114e120412b406983a20b5416d82c9136900d6019800302ce0f341bb851d0a4600d4034401981b2017c03c8019007203ea00cc061002e10e40b38003003101e603080170872059c00180790072006658f8b19162a036402f8a4b007a2c7458b818d0946006203cc0d900be292c03e80d902ce005c21c8003044e01e40418b3907922ca2041c3bf0156226203cc0d902ce005c21c805f070a01840198027016a01e4375827706ae06bc13d407981b2017c525818d00f229a45358a670082296203cc0d900be292c05c80ab162a2c642008b1680c3036400b8033004e02d402f8d37041e0d443638384802f059c00b8061087603641078033016a009c13b80b11996000c0c281f880c3241c06c405b8b16161c587404796822cac0d08b34806b03640278c7506f9005e00b8b2102ce10ec06c805f00661ae40b3802701f6291c0808c4f049e094415087510035005e00b802702ce17540198003006a06bc590837f07a22c6406c805b00be292c0238b1e80b7036402f8a4b16722c7c59485c30792257c02b88a4808f170c0a484fb00ae25c201ac0d9004e00cc05a827680670364025815b0109005e06c803501b2056c01980d900e2059c00180b500be31d400b403382ce10ea00bc0d900e20e142348ad48007036401380b500be0eb400b81670066000c02d843b00e22afc41084ab08d2011c1c28ab106f900fe0898117061100ce06c83f902e9000e03380d900f20eb4013801702ce00fc0198219016a10ec038846900be05fc07d818502b6292c0308abb165a2c9c5838b251656000c12a84ff0b861db44e9406181b2013c06c8167004e005c1d6837d10820182001cabb165a2c9c078800280f30364013801700be04e2001c1a30005018606c806700be082c12c403381b200fc0138017075a02d402f8439070a2ac403080f907c2044c15d8c8706fa0d2c26784cd0392161406c805f14962c5c53280331609018606c805f004e005c1c28ab10872031c01f815b02ae059c1d680b514960e4c255846906fa0f1c42083cd06a2041c28e812308ae018401c801503da03ec131825109aa2eec2c280ab01062cc455e80f100f1020e10386a10d2a01f41ee407984ae01e4239847f115101e643b888105962242030c0d90246017c1c28ab1016a0eb4234837d078e2c5c06c83ad01b2017c525806114ca0e745828b19163e07641f183a702f1016e06c83ad00be04b201fc0d9004e005c01ac6b10e51009e06c820d02ba022200bc0d906fe009c042815b016a017c13b8b8b00b6005c03c4033826e00d200bc06700e200fc25584ad01b600cc0b8801f014a005c607855a80f30364013808506fe055c0b3805f14962c6458b83e300db25ec58a405b81b2009c042815b016a09dc5c58aa902ce1d840f6819b0875009e06c804b016a09dc5c58aa9018e009c0038ca50022059c1bf83ad00be292c21d8351049e1e540fe80830392048408c839307c20fdc1fc8123181e13342c28b17006a2a0c5448a7b14fe129c0ac8bfa806b0084474402781b2019c55480c70022059c1bf8227016a01c41f78cc501b604842088083011e093c08f8d5a804b0e7c11c4023886a0012007c17b1701001606c8067082e009c00780c1000a014c02f8c19186e060c6448d2f005a016c0a88307077e03541c18133015603bc50a89f5012a18a43798a55142e10c4088400581b2003c0608a4b00da1ac404481fd010a001c03a807302a2053403e81ef006a2b5c0128023013a01e45998b290ae60d9c0024079813a008c66e86570c6218242b983671645009655a8ac1033a00943298cdc80db292c03e80d900f203040368d270c8201cc0038077085210ac21b83bf01f6039c2a78c05051e34a4055886304da09e414d887f017e2274450889b0f36022c29785db047e027a073c0c100f201b432083bf01f602ac4478153113501b600780790fba01b203cc0d90182003c0a8816301f60efc215842501f202ac03c407b80f6224c11d886a80f7090411f886080f3228421b807b056a005444d83c500f222740738b030a9e090444740e781b2019c15a8015082e08840f4817d00ea221c0038a43176a1b4c37d8247018a2fac447889f050e06ea03dc2b5002a218c44d823f00f22c0c0f4887504a20bdc0b9887e80f317742f281f1113d01b607d80d900ce03040398007176a01dc0368163001e105c21b8429084a214407c83d310aa05f412e83c510a6212c11f8af50c82083c11e824500f221340e888570bd601ea060c0271b6a0364073843702c2003c0a780c1004e0efc09d80fb01fa2e54150829d00be306447288ed116e10ac11d88ef0bc62c0a073c0d9086e003c0a780c1004e039c525805f183210ac21483bf1b6a23ac1eb88ed07060f1432f8d71072e27ec581413b877e36d442740e781e2296206bc24b01b1009e00780d915ae009c525805f1832055c58b8ab915ea0e741f281cf0d5d009e03e8b1701ae1a0c035814f00a603ec036400f82ce003c01340ab81ae2c5a013c0ab01b1003e0c380d90322084c1fa815f0332039c090800f0c7e0ab42908161079d003e03380d90322057c1fa81930332039c0908b6d0312) (ReplayFast.packedGroup 6 0x16206fc0df01da01140168039195e0392076c0df177a010c036819d02060474077807d10cd037e0a380df000a03b4036819d00860efc08180ab01de2562078c11d077e02ac43140df80de040c02c8075005a037c03640ed808a00b401c808900e602e463940e5811202e43bc40df833a010c077892c81bb016403b408f80b201d2045c37f029610d403980c1000e022c05980711006023c692406f80da078c0374035808a037401a40b984de039406f80b900c5039e01180e681d701b4049c09314c9039e0368b1f02522c62071c95700ae225a070c26d04d601aa029c045006d011e02980468087014c021406380c6292a06ec0f71495017602e8a4a805b00b4525402f805e292a022c0451495006e2ec801a81b70784036409181460242030c0610169031e063802880df072c03740b7812601b2031c04500c5028614b805e8123004405080b280c3024405b400d80c20032041c4230856020c01f40d98872025a026c04d006d03561c98c5f013e1332033c09b0115000e001812f01b1019600180d900ce0192063c0c701b102de05b80d880a3019c028408b8006022c06c40cf81f20362065c0d900ce0502048c0670121031603380c48183089c06c40bf8006071a014c067005102ee0b680d88173019c001816a816b019c10c40b3834e036202ac05501b102c60018c38815f000c461400980ce0022053c7bf01b1027e033816e813b019c06e409b828a036204bc003160502560018b4e811b347c06c40899a120362043c16101b1021655880d88107019c088407f80ce043203cc08701b1013602680d880df000c57f406d80062bd2035c003042d01a6001835e80bf000c1b04059800607ca027c00303f5012e00181f4808f000c0d94045808a0362021c003036d007e033801e807f022406c4039810a036201bcbb501b100d606c8067021100ae06c800302ed009606c804d03162ed2010c00304da09c41b0401d80ce03640df8051011100660498a7280272984001c0d90026000c394401381b2000c00c83ad00be00740124003802610e421a80d900062b5c00c837f075a017c5258b19162a2c7c04d8b208027036402f8021014e03ec0098003024a01ac525814f077e02ac1154021805610d401a8021162d00d606c8019075a017c1bf801c804300d40108b14806b036400c83ad163d008606c800315ae0f9400980f5073a017c5258021006d00ae06c8019075a017c52580130042000c56b802500560e7407a83e5006a2cec592803783aa010a01ac02507fa10ec58a80d900260e7400c83ad00be292c0708d510942129c34382d30c36099c588402b9632036401b802b004a000c56b805f14960f9c01a81fd0112055c0364037962e00640828ab8806b0364009805f149600840018ad70e9a0e240ec82a5004a01bc58a402b81b200940018ad700320eb402f8a4b16122c2c5888b0708720f9c340402581b202d400c83ad00060dfc0274019805610e458b80d90006004c0158439006e2c7402f8a4b00422b5c1f2801906ce00d4044820f004a2c7a01ac0d90056000c01f8b1f0072046c01a403f81b2017c5258b1d0006004c0158439006e2b5c1f2801906ce0084012c3a30049006606c8b15007e339c25181fd003100ae0098b1d000600ac01b8b1716420364009805f149600846a4861f0d46004c001813c8057000c56b80d9163a011c0ab8089041e10d458c802b163d011e58e8047009310d458c4047805603641f3805f149625ec01fc0d9162a34dc58f402b81b20f9c009839f00be292c2518059162a00ac590403981b202d41078d370112326402580690ebe00fa00cc0d900be292c009802103ba36b46a440138026036400c86d3000e083c0448d3700be00e40238023087201e41c2401381b200641d6801314dd006606c807f14ca020c04680130006017c5258047000e2ed404281a702ae03ac024837d003101fe532808d00262d0406c801314ca00e404680831a162ce402f80fb149608a421c80031686019c01482190b8601fc44640838072008a027c0d9009e020a046c06701b200e40018015190e32940f68023056a001c0a88029015e021421c8c310175020e3588ce701060df407581a68107019c1a5846902d2012203cc03f092a1d6201fc0d9000600fa009c01314c901a606c8003019e2ed2025c0d9016a000c10786d30112012c1f6406180ae221444582b71129012606c8c410886025c07c401380ce036401c805f01f6018421c8d0b086a01240038013009e01cc076812308262ae406c805f14962c1407880d90006017c525806915da2bc433f8aea80d3075c059404981b2018421a8d0b0872075c01c8bb50da602140fe815719ba195436184a500062b5c024808d157101265888b0b00922c4a030c0d90072000c0238007176a02140fe815719ba19642d28ad71572042c58b40478072000c0c08074807f2ed4127808900961cea01ac26f192100ae06c84a3009e170c27d841e804f019c093816480332ca459c84211665005e0238b3a8007036400c80030066059c00b806106fe339c358804f0872009c05a835104ee00d41be8c411b42146c28f812b00560a7c3b682430c0a03e401f85bc8057036400c804f0d62339c001803302ce005c030837f006a0df46d080b506a2009c13b834b1882147c21c80e301f2045c089812b0a36))) (q (ReplayFast.packedGroup 5 0x1400e802300d202bc09f873a8047262c010c2411339003e011821d000600842ec8059008e003c14c807701d60094031802f000900960018098800f001c022807501d5008e01085d905360162010c021004624bc4c2823b00d9008e01085e5125608fc0364021804217641e24021930e082200fc08300c1003e17f80688007003c03680030033002c049400f846e014c001806f001610d421c8051003235c432f8bb3012a012c6d4800f1329006611b8235086a030400c800300de002c025810301de264200cc021011a0114044803900a603f46cd80e1086a2e6c03884af02e2014c04680fd01c2011401c8089046e10d45cd8071095e368402e843900a20a8414984f505ae000c005801f0032045408780a502ca009c01d825f009e0b445864021811a00bc01a84350121006604b8195013a007c1498115021e02941cb8131162600ec1864009805e018a001c003056a005453280090bb2000c2d980b7086a011411b8053046a022401280cb004201aa004c0d9001210e400185b3168a10d402a8cd10046063a004c003056a005421c8019046e08d459f80d31659000e0248003046e01b402a800901262ef40734003801210e403484170006009600e808502ca00dc2d580e10acd002621c8b20800710d4205809b082616b42d380cf001213240128b9f04da09ac054822f000500960128ba5099e16b420980c70056021411780b2804b10e41bf804d086a030403985ad0816103c04f80090992127c01280670022334a039c055046e10d403480b502ca01b400c806d162611545de8ad7017a2b0a026c07306fe0154519804d08dd01ce25580d5019d019601b8039005a01cc03280b90136044c059405f854206a202cc0a700bd011e05380a0804702dc11a401b8992033a00bc3a1094a2f92005c0df046e0dfc58e800b087210dc58a8b1703422c62005c0df046e01b40ce8b2101be005c0a38023003a10ec03c82370016011c24a829f052e09bc13584ef003612c4209897901160372005c0df00da2c742848017028e008c00e843b06fe0304037892f00b2052c039800b000e00e404780af0e760b8c0a1408f92e2254410a85df092225bc09a84ef00fe16c44bc8c32802f037c11b808f000e00c401b808901c202c400b806100be00ac07f80ab01ca039c05640e590c221c459085df0bc621bc5cf886c81570674036401781be08dc04780310056001c01b80e101fe0224058806d06fe2c7421c8437077e005c05584fd12b6015c44d408f80e6037c036837f163a020407280f3011e360409f800515ae2c5c1cd83e516322c7c1d0897e81e7037c076c37f1629039603a80730296) (q (ReplayFast.packedGroup 4 0x6740784001800608dc0e78009162e2c6c11a8001162a048c06180f501a600bc0518033163e00d4064809a801b2c740e78053046a020458a8003000a2c8458b81fd086e2c641f18016801300b400e8074800f073c09b8001800a0e74022823500722c8458a8157086e2c640cb86a90d56186c3448000800b001400381cb03aa004a003c00500de00540ef806c800b000c00385d90012003c00e8025010e001400f8031178200342dd85ff143601fc00a80cf055e16e4212853d0072004402280cd00da06a419f829d033a254c10a85e112ad00360018025000a176400f800d0bb200840b2400d804a176400f816500da00942ec801f01ae021c00e80d100be0f1403d8057003600a400a806d00f6015c19f800d044a1774071401b963a006c284896e8037000c58e805b0b122c22007c009000e003c01280eb008a00e421580450072006c05f804a80371764010801b02c9008601782370041006e02280390bb2109400d8003018a033a007c0030bb2003a004c0030bb2002421d401d83de002a004c003000a1764023806900b20a646c080eb0011001e00185d9003a03ac0038059008e0a64031802f001f001421d4007800e00e4007842b004900862b382a1053e018a007c00f13160084036401d8006001c01c800f0bb201d403b803100da) (ReplayFast.packedGroup 3 0x60004004800500da0e740064005800e10dc00240078016001c541400b8002002a003c00100260044543839b07c6001c53f83670742065c34886a8800f002411a4001801e00140048237086e0194036800314ca00040038b048027055c01c800f808a00260368009096a0062004c00f016e000c532801301da17240028437001232dc01880ba801301f40044005800a2c82009c005164200f400a82b5086e036c58c842100821ccc0ab8ab90d0e00fc65b865503fa03a40e0400380062c5a008c0031501003e05b800b150d0026001806d0086))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21631 : (runProg 6 (evenMask 217) (s21631,get4 s21631 0) p21631).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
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
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3951 := (m.poolC true [49] [4, 32] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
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
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 49, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  intro h8 h16 h34 h80 h82 h85 h98 h102 h103 h104 h108 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u100 := (R (R u104 (R (R (R Z2060 u72 72) u102 102) u103 103) 104) u120 120)
  have u112 := (R (R u104 (R (R (R Z2061 u72 72) u102 102) u103 103) 104) u120 120)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6309 u16 16) u34 34) u80 80) u98 98)
  have u89 := (R (R (R (R Z6310 u16 16) u34 34) u80 80) u98 98)
  have u59 := (R (R (R (R Z6311 u16 16) u34 34) u80 80) u98 98)
  have u123 := (R (R (R (R Z6312 u16 16) u34 34) u80 80) u98 98)
  have u18 := (R (R (R (R (R Z7401 u16 16) u34 34) u80 80) u82 82) u98 98)
  have u21 := (R (R (R (R (R Z7413 u16 16) u34 34) u80 80) u85 85) u98 98)
  have u44 := (R (R (R (R (R Z7446 u16 16) u34 34) u80 80) u98 98) u108 108)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u17 := (R u21 (R u18 (R u1 Z836 1) 18) 21)
  have u36 := (R u100 Z1818 100)
  have good : Claims4 f s21631 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4552,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u21 Z1152 21),(R Z5739 u120 120),(R u21 Z1152 21),(R u21 Z1152 21)⟩,(R Z2351 u48 48),(R u112 Z3306 112)⟩,⟨⟨(R Z326 u5 5),Z4985,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u27 Z1398 27),(R (R Z6995 u34 34) u98 98),(R u27 Z1398 27),(R u27 Z1398 27)⟩,Z2660,Z3619⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z5223,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1543,(R (R Z7432 u16 16) u80 80),Z1543,Z1543⟩,Z2866,Z4052⟩,⟨⟨Z936,Z5443,Z936,Z936⟩,⟨(R u104 (R u100 Z1851 100) 104),(R (R Z7765 u34 34) u98 98),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,(R u121 Z3150 121),(R Z4300 u120 120)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4682,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1201,Z5835,Z1201,Z1201⟩,(R Z2407 u48 48),Z3378⟩,⟨⟨(R u65 Z434 65),Z5028,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1430 91),(R (R Z7081 u16 16) u80 80),(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2700,Z3745⟩,⟨⟨Z670,Z5265,Z670,Z670⟩,⟨(R u27 Z1570 27),(R (R (R (R Z7452 u16 16) u34 34) u80 80) u98 98),(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R u121 Z2940 121),Z4126⟩,⟨⟨(R u18 Z1003 18),Z5518,(R u18 Z1003 18),(R u18 Z1003 18)⟩,(R u37 Z1969 37),Z3194,Z4360⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4722,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u8 Z1221 8),(R (R Z6749 u16 16) u80 80),(R u8 Z1221 8),(R u8 Z1221 8)⟩,(R u121 Z2519 121),Z3447⟩,⟨⟨Z499,Z5089,Z499,Z499⟩,⟨Z1506,(R (R Z7199 u16 16) u80 80),Z1506,Z1506⟩,Z2776,Z3817⟩,⟨⟨Z706,Z5341,Z706,Z706⟩,⟨(R Z1627 u16 16),(R (R Z7486 u16 16) u80 80),(R Z1627 u16 16),(R Z1627 u16 16)⟩,(R u121 Z2975 121),Z4188⟩,⟨⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),Z5623,(R u21 (R (R Z1063 u5 5) u17 17) 21),(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,(R (R Z2167 u98 98) u108 108),Z3211,Z4420⟩⟩,⟨⟨⟨(R u100 Z187 100),Z4941,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R (R Z1357 u82 82) u89 89),(R (R Z6934 u16 16) u80 80),(R (R Z1357 u82 82) u89 89),(R (R Z1357 u82 82) u89 89)⟩,(R Z2616 u59 59),Z3563⟩,⟨⟨(R u91 Z546 91),Z5132,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1527,(R (R Z7304 u16 16) u80 80),Z1527,Z1527⟩,Z2824,Z3862⟩,⟨⟨Z768,Z5403,Z768,Z768⟩,⟨(R Z1657 u80 80),(R (R Z7694 u34 34) u98 98),(R Z1657 u80 80),(R Z1657 u80 80)⟩,(R Z3100 u123 123),Z4246⟩,⟨⟨(R u18 Z1107 18),Z5693,(R u18 Z1107 18),(R u18 Z1107 18)⟩,Z2276,Z3269,(R Z4500 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4608 u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1173,(R Z5747 u120 120),Z1173,Z1173⟩,(R Z2355 u48 48),Z3321⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R Z4998 u120 120),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u27 Z1402 27),(R (R Z6999 u34 34) u98 98),(R u27 Z1402 27),(R u27 Z1402 27)⟩,(R Z2673 u36 36),Z3645⟩,⟨⟨(R Z639 u5 5),Z5242,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1547,(R (R Z7438 u16 16) u80 80),Z1547,Z1547⟩,Z2874,Z4076⟩,⟨⟨(R u91 Z964 91),Z5462,(R u91 Z964 91),(R u91 Z964 91)⟩,(R u37 Z1876 37),Z3173,Z4314⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z4688,(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨(R u8 Z1207 8),(R Z5857 u120 120),(R u8 Z1207 8),(R u8 Z1207 8)⟩,(R u112 Z2415 112),Z3392⟩,⟨⟨Z462,Z5048,Z462,Z462⟩,⟨Z1483,Z7127,Z1483,Z1483⟩,(R u101 Z2729 101),Z3752⟩,⟨⟨Z678,Z5310,Z678,Z678⟩,⟨(R u91 Z1584 91),(R (R Z7458 u16 16) u80 80),(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u57 Z2947 57),Z4136⟩,⟨⟨Z1021,(R Z5538 u120 120),Z1021,Z1021⟩,(R u37 Z1973 37),Z3199,Z4380⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4732,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1238,(R (R Z6782 u16 16) u80 80),Z1238,Z1238⟩,(R u18 Z2554 18),Z3495⟩,⟨⟨Z507,Z5096,Z507,Z507⟩,⟨Z1510,(R (R Z7248 u34 34) u98 98),Z1510,Z1510⟩,Z2788,Z3824⟩,⟨⟨Z716,(R Z5359 u120 120),Z716,Z716⟩,⟨(R Z1631 u16 16),Z7640,(R Z1631 u16 16),(R Z1631 u16 16)⟩,(R u121 Z2979 121),Z4206⟩,⟨⟨Z1095,Z5642,Z1095,Z1095⟩,(R u44 Z2175 44),(R Z3236 u59 59),Z4448⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z4947,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R Z6940 u16 16) u80 80),(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,(R Z2642 u123 123),Z3572⟩,⟨⟨(R u91 Z555 91),Z5146,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1531,Z7341,Z1531,Z1531⟩,Z2845,Z3873⟩,⟨⟨(R Z773 u80 80),(R Z5408 u120 120),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z7735 u34 34) u98 98),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,Z3105,Z4254⟩,⟨⟨Z1135,Z5697,Z1135,Z1135⟩,(R u101 Z2304 101),Z3277,Z4520⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4632,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1193,Z5751,Z1193,Z1193⟩,(R u112 Z2368 112),Z3339⟩,⟨⟨(R u8 Z359 8),Z5006,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u91 Z1422 91),(R (R Z7070 u16 16) u80 80),(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R u100 Z2681 100),Z3661⟩,⟨⟨Z647,Z5247,Z647,Z647⟩,⟨Z1553,(R (R Z7442 u16 16) u80 80),Z1553,Z1553⟩,(R Z2884 u40 40),Z4100⟩,⟨⟨(R u91 Z973 91),Z5482,(R u91 Z973 91),(R u91 Z973 91)⟩,(R u101 Z1899 101),Z3181,Z4328⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4700,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u8 Z1211 8),Z5862,(R u8 Z1211 8),(R u8 Z1211 8)⟩,Z2424,Z3415⟩,⟨⟨Z478,Z5073,Z478,Z478⟩,⟨(R (R Z1498 u85 85) u89 89),(R (R Z7173 u16 16) u80 80),(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,(R u101 Z2740 101),Z3763⟩,⟨⟨Z688,Z5328,Z688,Z688⟩,⟨(R u91 Z1591 91),(R (R Z7475 u16 16) u80 80),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u57 Z2951 57),Z4160⟩,⟨⟨Z1034,(R Z5582 u120 120),Z1034,Z1034⟩,(R u121 Z2102 121),Z3203,Z4404⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4913,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1253 u72 72) u120 120),(R (R Z6790 u16 16) u80 80),(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,(R Z2588 u98 98),Z3515⟩,⟨⟨Z511,Z5101,Z511,Z511⟩,⟨Z1514,(R (R Z7255 u34 34) u98 98),Z1514,Z1514⟩,(R (R Z2803 u102 102) u120 120),Z3829⟩,⟨⟨(R Z720 u80 80),(R Z5369 u120 120),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1641,(R (R Z7650 u34 34) u98 98),Z1641,Z1641⟩,Z2998,Z4230⟩,⟨⟨(R u21 Z1099 21),(R Z5648 u120 120),(R u21 Z1099 21),(R u21 Z1099 21)⟩,(R (R Z2221 u108 108) u123 123),(R Z3259 u123 123),Z4464⟩⟩,⟨⟨⟨(R Z294 u72 72),Z4951,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u91 Z1387 91),(R (R Z6944 u16 16) u80 80),(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2647,Z3598⟩,⟨⟨(R u44 Z580 44),Z5181,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1535,(R (R Z7361 u34 34) u98 98),Z1535,Z1535⟩,(R (R Z2855 u103 103) u120 120),Z3880⟩,⟨⟨(R (R (R Z878 u82 82) u85 85) u89 89),(R Z5414 u120 120),(R (R (R Z878 u82 82) u85 85) u89 89),(R (R (R Z878 u82 82) u85 85) u89 89)⟩,⟨(R Z1786 u36 36),(R (R Z7740 u34 34) u98 98),(R Z1786 u36 36),(R Z1786 u36 36)⟩,(R u121 Z3132 121),Z4264⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z5705,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,(R u101 Z2313 101),Z3291,Z4536⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4648,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1197 u85 85),(R Z5812 u120 120),(R Z1197 u85 85),(R Z1197 u85 85)⟩,Z2401,Z3372⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u40 40),Z5021,(R (R (R u8 Z377 8) u16 16) u40 40),(R (R (R u8 Z377 8) u16 16) u40 40)⟩,⟨(R u91 Z1426 91),(R (R Z7076 u16 16) u80 80),(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2688,Z3670⟩,⟨⟨Z665,Z5257,Z665,Z665⟩,⟨(R u27 Z1560 27),(R (R (R (R Z7448 u16 16) u34 34) u80 80) u98 98),(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R u121 Z2931 121),Z4112⟩,⟨⟨(R u91 Z982 91),(R Z5503 u120 120),(R u91 Z982 91),(R u91 Z982 91)⟩,(R (R (R u101 Z1904 101) u102 102) u103 103),Z3187,Z4352⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4712 u120 120),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u8 Z1217 8),(R Z5871 u120 120),(R u8 Z1217 8),(R u8 Z1217 8)⟩,(R u112 (R u104 Z2475 104) 112),Z3434⟩,⟨⟨Z488,Z5083,Z488,Z488⟩,⟨Z1502,(R (R (R (R Z7192 u16 16) u34 34) u80 80) u98 98),Z1502,Z1502⟩,Z2765,Z3799⟩,⟨⟨Z702,(R Z5336 u120 120),Z702,Z702⟩,⟨(R u91 Z1598 91),(R (R Z7480 u16 16) u80 80),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u57 Z2955 57),(R Z4176 u120 120)⟩,⟨⟨(R Z1039 u82 82),Z5595,(R Z1039 u82 82),(R Z1039 u82 82)⟩,Z2150,Z3207,Z4414⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4921,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1352,(R (R Z6902 u16 16) u80 80),Z1352,Z1352⟩,(R (R Z2592 u82 82) u98 98),Z3522⟩,⟨⟨(R u27 Z522 27),Z5115,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1518,(R (R Z7298 u16 16) u80 80),Z1518,Z1518⟩,Z2811,Z3858⟩,⟨⟨Z739,Z5384,Z739,Z739⟩,⟨(R Z1653 u80 80),Z7685,(R Z1653 u80 80),(R Z1653 u80 80)⟩,Z3089,(R Z4238 u120 120)⟩,⟨⟨(R u21 Z1103 21),Z5652,(R u21 Z1103 21),(R u21 Z1103 21)⟩,(R u44 Z2239 44),Z3264,Z4484⟩⟩,⟨⟨⟨Z300,(R Z4962 u120 120),Z300,Z300⟩,⟨Z1394,Z6979,Z1394,Z1394⟩,Z2652,Z3615⟩,⟨⟨(R Z612 u80 80),Z5194,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1539,(R (R Z7428 u16 16) u80 80),Z1539,Z1539⟩,Z2860,Z3884⟩,⟨⟨(R u18 Z901 18),Z5431,(R u18 Z901 18),(R u18 Z901 18)⟩,⟨(R u100 Z1801 100),(R (R Z7759 u34 34) u98 98),(R u100 Z1801 100),(R u100 Z1801 100)⟩,(R u121 Z3142 121),Z4290⟩,⟨⟨(R (R Z1146 u82 82) u85 85),Z5723,(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,(R u101 Z2322 101),Z3297,Z4544⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4598,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1158,Z5740,Z1158,Z1158⟩,(R Z2352 u48 48),(R u112 Z3309 112)⟩,⟨⟨Z343,(R Z4987 u120 120),Z343,Z343⟩,⟨(R u27 Z1399 27),(R (R Z6996 u34 34) u98 98),(R u27 Z1399 27),(R u27 Z1399 27)⟩,Z2662,Z3620⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z5224,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨Z1544,(R (R Z7433 u16 16) u80 80),Z1544,Z1544⟩,Z2868,Z4058⟩,⟨⟨(R u27 Z941 27),Z5452,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u104 (R u100 Z1863 100) 104),(R (R Z7766 u34 34) u98 98),(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,Z3155,Z4304⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4684,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1202,(R Z5853 u120 120),Z1202,Z1202⟩,(R u112 Z2411 112),Z3380⟩,⟨⟨(R u65 Z437 65),Z5034,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1446,(R (R Z7108 u34 34) u98 98),Z1446,Z1446⟩,(R u37 Z2703 37),Z3746⟩,⟨⟨Z671,Z5266,Z671,Z671⟩,⟨(R u27 Z1571 27),(R (R Z7455 u16 16) u80 80),(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R u121 Z2942 121),Z4128⟩,⟨⟨(R u18 Z1005 18),Z5521,(R u18 Z1005 18),(R u18 Z1005 18)⟩,(R u37 Z1970 37),Z3195,Z4364⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4724,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1228,Z6752,Z1228,Z1228⟩,(R u121 Z2525 121),Z3488⟩,⟨⟨Z501,Z5090,Z501,Z501⟩,⟨Z1507,(R (R Z7201 u16 16) u80 80),Z1507,Z1507⟩,Z2777,Z3820⟩,⟨⟨Z707,(R Z5348 u120 120),Z707,Z707⟩,⟨Z1628,(R (R Z7487 u16 16) u80 80),Z1628,Z1628⟩,(R u121 Z2976 121),Z4190⟩,⟨⟨(R u21 (R (R Z1065 u5 5) u17 17) 21),(R Z5639 u120 120),(R u21 (R (R Z1065 u5 5) u17 17) 21),(R u21 (R (R Z1065 u5 5) u17 17) 21)⟩,(R Z2168 u98 98),Z3219,Z4424⟩⟩,⟨⟨⟨(R Z188 u72 72),Z4943,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R (R Z1358 u82 82) u89 89),(R (R Z6935 u16 16) u80 80),(R (R Z1358 u82 82) u89 89),(R (R Z1358 u82 82) u89 89)⟩,Z2621,Z3564⟩,⟨⟨(R u91 Z548 91),Z5136,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1528,(R (R Z7305 u16 16) u80 80),Z1528,Z1528⟩,Z2829,Z3864⟩,⟨⟨Z770,(R Z5404 u120 120),Z770,Z770⟩,⟨(R Z1658 u80 80),(R (R Z7695 u34 34) u98 98),(R Z1658 u80 80),(R Z1658 u80 80)⟩,(R (R Z3101 u108 108) u123 123),Z4248⟩,⟨⟨(R u18 Z1108 18),(R Z5694 u120 120),(R u18 Z1108 18),(R u18 Z1108 18)⟩,(R u37 Z2278 37),Z3271,Z4504⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4612,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1180,(R Z5748 u120 120),Z1180,Z1180⟩,(R u112 Z2358 112),Z3323⟩,⟨⟨(R Z352 u103 103),Z5000,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u27 Z1403 27),Z7031,(R u27 Z1403 27),(R u27 Z1403 27)⟩,Z2675,Z3647⟩,⟨⟨(R Z640 u5 5),Z5244,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1548,(R (R Z7439 u16 16) u80 80),Z1548,Z1548⟩,Z2877,Z4080⟩,⟨⟨(R u91 Z967 91),Z5463,(R u91 Z967 91),(R u91 Z967 91)⟩,(R u37 Z1885 37),Z3174,Z4316⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z4690,(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨Z1208,(R Z5858 u120 120),Z1208,Z1208⟩,(R u112 Z2418 112),Z3394⟩,⟨⟨Z471,(R Z5052 u120 120),Z471,Z471⟩,⟨(R (R Z1494 u85 85) u89 89),(R (R Z7133 u34 34) u98 98),(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,(R u101 Z2732 101),Z3753⟩,⟨⟨Z679,Z5316,Z679,Z679⟩,⟨(R u91 Z1585 91),(R (R Z7459 u16 16) u80 80),(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u57 Z2948 57),Z4140⟩,⟨⟨Z1022,Z5539,Z1022,Z1022⟩,(R u37 Z1974 37),Z3200,Z4392⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4905,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z1250 u72 72) u120 120),(R (R (R (R Z6783 u16 16) u34 34) u80 80) u98 98),(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,(R Z2562 u34 34),Z3496⟩,⟨⟨Z508,(R Z5098 u120 120),Z508,Z508⟩,⟨Z1511,(R (R Z7251 u34 34) u98 98),Z1511,Z1511⟩,Z2797,Z3825⟩,⟨⟨Z717,Z5360,Z717,Z717⟩,⟨(R Z1632 u16 16),(R (R Z7643 u34 34) u98 98),(R Z1632 u16 16),(R Z1632 u16 16)⟩,(R u121 Z2980 121),Z4208⟩,⟨⟨(R u21 (R u18 Z1096 18) 21),Z5644,(R u21 (R u18 Z1096 18) 21),(R u21 (R u18 Z1096 18) 21)⟩,(R (R Z2217 u108 108) u123 123),Z3239,Z4452⟩⟩,⟨⟨⟨Z247,(R Z4948 u120 120),Z247,Z247⟩,⟨(R u91 Z1379 91),(R (R Z6941 u16 16) u80 80),(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R Z2644 u123 123),Z3575⟩,⟨⟨(R u91 Z557 91),Z5157,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1532,(R (R Z7353 u34 34) u98 98),Z1532,Z1532⟩,Z2847,Z3874⟩,⟨⟨(R Z774 u80 80),Z5409,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z7736 u34 34) u98 98),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R u57 Z3106 57),Z4256⟩,⟨⟨Z1136,Z5700,Z1136,Z1136⟩,(R u101 Z2307 101),Z3279,Z4524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4636 u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1194,Z5752,Z1194,Z1194⟩,(R u112 Z2371 112),Z3341⟩,⟨⟨(R u8 Z365 8),(R Z5008 u120 120),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R u91 Z1423 91),(R (R Z7071 u16 16) u80 80),(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2682,Z3663⟩,⟨⟨Z648,Z5252,Z648,Z648⟩,⟨(R u27 Z1554 27),(R (R Z7443 u16 16) u80 80),(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R Z2885 u40 40),Z4104⟩,⟨⟨(R u91 Z977 91),Z5483,(R u91 Z977 91),(R u91 Z977 91)⟩,(R u101 Z1901 101),Z3182,Z4336⟩⟩,⟨⟨⟨(R (R Z87 u82 82) u98 98),Z4704,(R (R Z87 u82 82) u98 98),(R (R Z87 u82 82) u98 98)⟩,⟨(R u8 Z1213 8),(R Z5863 u120 120),(R u8 Z1213 8),(R u8 Z1213 8)⟩,(R Z2434 u103 103),Z3417⟩,⟨⟨Z480,Z5074,Z480,Z480⟩,⟨(R (R Z1499 u85 85) u89 89),(R (R Z7178 u34 34) u98 98),(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,(R Z2748 u85 85),Z3783⟩,⟨⟨Z689,Z5329,Z689,Z689⟩,⟨(R u91 Z1592 91),(R (R Z7476 u16 16) u80 80),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u57 Z2952 57),Z4166⟩,⟨⟨(R Z1036 u82 82),Z5584,(R Z1036 u82 82),(R Z1036 u82 82)⟩,(R u121 Z2106 121),Z3204,(R Z4406 u120 120)⟩⟩,⟨⟨⟨Z141,(R Z4917 u120 120),Z141,Z141⟩,⟨Z1307,Z6835,Z1307,Z1307⟩,(R Z2589 u82 82),Z3517⟩,⟨⟨Z512,Z5103,Z512,Z512⟩,⟨Z1515,(R (R Z7295 u16 16) u80 80),Z1515,Z1515⟩,(R Z2804 u102 102),Z3830⟩,⟨⟨(R Z721 u80 80),Z5370,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1643,(R (R Z7651 u34 34) u98 98),Z1643,Z1643⟩,Z3052,Z4232⟩,⟨⟨(R u21 (R u18 Z1100 18) 21),(R Z5649 u120 120),(R u21 (R u18 Z1100 18) 21),(R u21 (R u18 Z1100 18) 21)⟩,(R u44 Z2226 44),(R Z3260 u123 123),Z4468⟩⟩,⟨⟨⟨(R (R Z295 u72 72) u102 102),Z4955,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨(R u91 Z1388 91),(R (R Z6945 u16 16) u80 80),(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2648,Z3601⟩,⟨⟨(R Z586 u16 16),(R Z5183 u120 120),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1536,(R (R Z7423 u16 16) u80 80),Z1536,Z1536⟩,(R (R Z2856 u103 103) u120 120),Z3881⟩,⟨⟨(R u18 Z894 18),Z5415,(R u18 Z894 18),(R u18 Z894 18)⟩,⟨(R Z1787 u36 36),(R (R Z7754 u34 34) u98 98),(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u121 Z3136 121),Z4268⟩,⟨⟨(R (R Z1143 u82 82) u85 85),Z5706,(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,(R u101 Z2316 101),(R u112 Z3293 112),(R Z4538 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4676,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1198 u85 85),(R Z5813 u120 120),(R Z1198 u85 85),(R Z1198 u85 85)⟩,(R Z2403 u48 48),Z3373⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u40 40),(R Z5025 u120 120),(R (R (R u8 Z379 8) u16 16) u40 40),(R (R (R u8 Z379 8) u16 16) u40 40)⟩,⟨(R u91 Z1427 91),(R (R Z7077 u16 16) u80 80),(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R u100 Z2689 100),Z3727⟩,⟨⟨Z666,Z5262,Z666,Z666⟩,⟨(R u27 Z1564 27),(R (R (R (R Z7449 u16 16) u34 34) u80 80) u98 98),(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R u121 Z2932 121),Z4116⟩,⟨⟨Z989,(R Z5504 u120 120),Z989,Z989⟩,(R u37 Z1913 37),Z3188,(R Z4354 u120 120)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4714 u120 120),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u8 Z1218 8),Z5872,(R u8 Z1218 8),(R u8 Z1218 8)⟩,(R u112 (R (R Z2484 u80 80) u108 108) 112),Z3441⟩,⟨⟨Z496,(R Z5084 u120 120),Z496,Z496⟩,⟨Z1503,(R (R Z7193 u16 16) u80 80),Z1503,Z1503⟩,Z2766,Z3810⟩,⟨⟨Z703,Z5337,Z703,Z703⟩,⟨Z1603,(R (R Z7481 u16 16) u80 80),Z1603,Z1603⟩,(R u57 Z2956 57),Z4178⟩,⟨⟨Z1040,Z5596,Z1040,Z1040⟩,Z2162,Z3208,Z4415⟩⟩,⟨⟨⟨(R u100 Z176 100),Z4931,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨(R (R Z1354 u82 82) u89 89),(R (R Z6907 u34 34) u98 98),(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,(R (R Z2593 u82 82) u98 98),Z3524⟩,⟨⟨(R u27 Z531 27),Z5116,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1519,(R (R Z7301 u16 16) u80 80),Z1519,Z1519⟩,Z2812,Z3859⟩,⟨⟨Z761,(R Z5386 u120 120),Z761,Z761⟩,⟨Z1654,(R (R Z7688 u34 34) u98 98),Z1654,Z1654⟩,Z3093,(R Z4240 u120 120)⟩,⟨⟨(R u21 Z1104 21),Z5660,(R u21 Z1104 21),(R u21 Z1104 21)⟩,(R (R u44 (R Z2244 u36 36) 44) u48 48),Z3265,Z4490⟩⟩,⟨⟨⟨(R u8 Z306 8),Z4964,(R u8 Z306 8),(R u8 Z306 8)⟩,⟨(R u27 Z1395 27),(R (R Z6982 u34 34) u98 98),(R u27 Z1395 27),(R u27 Z1395 27)⟩,Z2654,Z3616⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z5196,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨Z1540,(R (R Z7429 u16 16) u80 80),Z1540,Z1540⟩,Z2861,Z3886⟩,⟨⟨(R u18 (R Z904 u17 17) 18),Z5432,(R u18 (R Z904 u17 17) 18),(R u18 (R Z904 u17 17) 18)⟩,⟨Z1811,(R (R Z7760 u34 34) u98 98),Z1811,Z1811⟩,(R u121 Z3143 121),Z4292⟩,⟨⟨(R Z1147 u82 82),Z5724,(R Z1147 u82 82),(R Z1147 u82 82)⟩,Z2325,(R u112 Z3300 112),Z4546⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),Z4600,(R (R (R u1 Z18 1) u5 5) u17 17),(R (R (R u1 Z18 1) u5 5) u17 17)⟩,⟨(R u21 Z1160 21),Z5741,(R u21 Z1160 21),(R u21 Z1160 21)⟩,(R Z2353 u48 48),(R Z3312 u120 120)⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4989,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u27 Z1400 27),(R (R Z6997 u34 34) u98 98),(R u27 Z1400 27),(R u27 Z1400 27)⟩,Z2665,Z3642⟩,⟨⟨Z621,Z5233,Z621,Z621⟩,⟨Z1545,(R (R (R (R Z7434 u16 16) u34 34) u80 80) u98 98),Z1545,Z1545⟩,Z2870,Z4060⟩,⟨⟨(R u27 Z945 27),(R Z5460 u120 120),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R (R u100 (R Z1868 u98 98) 100) u108 108),(R (R Z7767 u34 34) u98 98),(R (R u100 (R Z1868 u98 98) 100) u108 108),(R (R u100 (R Z1868 u98 98) 100) u108 108)⟩,Z3158,Z4308⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z4686,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨(R u8 Z1204 8),Z5854,(R u8 Z1204 8),(R u8 Z1204 8)⟩,(R u112 Z2412 112),Z3384⟩,⟨⟨(R u65 Z450 65),Z5035,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u21 Z1455 21),Z7116,(R u21 Z1455 21),(R u21 Z1455 21)⟩,(R u37 (R u21 Z2710 21) 37),Z3747⟩,⟨⟨Z676,Z5267,Z676,Z676⟩,⟨(R u27 Z1572 27),(R (R Z7456 u16 16) u80 80),(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R (R u121 (R Z2945 u89 89) 121) u123 123),Z4130⟩,⟨⟨Z1008,Z5529,Z1008,Z1008⟩,(R u37 Z1971 37),Z3197,Z4368⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4728,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1229,(R (R Z6764 u16 16) u80 80),Z1229,Z1229⟩,(R u121 Z2529 121),Z3489⟩,⟨⟨Z504,Z5091,Z504,Z504⟩,⟨Z1508,(R (R Z7228 u34 34) u98 98),Z1508,Z1508⟩,Z2778,Z3822⟩,⟨⟨Z714,Z5350,Z714,Z714⟩,⟨(R Z1629 u16 16),(R (R Z7488 u16 16) u80 80),(R Z1629 u16 16),(R Z1629 u16 16)⟩,(R u121 Z2977 121),Z4196⟩,⟨⟨(R u21 (R Z1066 u5 5) 21),Z5640,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,(R (R Z2169 u98 98) u108 108),(R Z3233 u59 59),Z4428⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z4944,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u27 Z1363 27),(R (R (R (R Z6936 u16 16) u34 34) u80 80) u98 98),(R u27 Z1363 27),(R u27 Z1363 27)⟩,Z2624,Z3566⟩,⟨⟨(R u91 Z550 91),Z5139,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1529,(R (R Z7306 u16 16) u80 80),Z1529,Z1529⟩,Z2830,Z3866⟩,⟨⟨(R Z771 u80 80),Z5405,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1659,(R (R Z7696 u34 34) u98 98),Z1659,Z1659⟩,(R (R Z3102 u108 108) u123 123),Z4250⟩,⟨⟨(R u18 Z1112 18),Z5695,(R u18 Z1112 18),(R u18 Z1112 18)⟩,(R u37 Z2285 37),Z3273,Z4508⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4616,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1182,(R Z5749 u120 120),Z1182,Z1182⟩,(R u112 Z2359 112),Z3325⟩,⟨⟨(R u8 Z354 8),Z5001,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u27 Z1404 27),(R (R Z7038 u16 16) u80 80),(R u27 Z1404 27),(R u27 Z1404 27)⟩,(R u100 Z2676 100),Z3649⟩,⟨⟨(R Z642 u5 5),Z5245,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1549,(R (R Z7440 u16 16) u80 80),Z1549,Z1549⟩,(R Z2880 u40 40),Z4087⟩,⟨⟨(R u91 Z970 91),Z5475,(R u91 Z970 91),(R u91 Z970 91)⟩,(R u37 (R Z1888 u5 5) 37),Z3178,Z4320⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4692,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u8 Z1209 8),(R Z5859 u120 120),(R u8 Z1209 8),(R u8 Z1209 8)⟩,Z2420,Z3395⟩,⟨⟨Z472,(R Z5053 u120 120),Z472,Z472⟩,⟨(R (R Z1495 u85 85) u89 89),(R (R Z7134 u34 34) u98 98),(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,(R u101 Z2734 101),Z3754⟩,⟨⟨Z680,Z5321,Z680,Z680⟩,⟨(R u91 Z1586 91),(R (R Z7460 u16 16) u80 80),(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u57 Z2949 57),Z4148⟩,⟨⟨Z1032,Z5541,Z1032,Z1032⟩,(R u121 Z2093 121),Z3201,Z4398⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4910,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1251 u72 72) u120 120),(R (R Z6784 u16 16) u80 80),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,Z2568,Z3510⟩,⟨⟨Z509,Z5099,Z509,Z509⟩,⟨Z1512,(R (R Z7253 u34 34) u98 98),Z1512,Z1512⟩,(R (R Z2800 u102 102) u120 120),Z3826⟩,⟨⟨(R Z718 u80 80),Z5361,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1634,(R (R Z7648 u34 34) u98 98),Z1634,Z1634⟩,(R u121 Z2981 121),Z4212⟩,⟨⟨(R u21 Z1097 21),Z5645,(R u21 Z1097 21),(R u21 Z1097 21)⟩,(R (R Z2219 u108 108) u123 123),Z3245,(R Z4456 u120 120)⟩⟩,⟨⟨⟨(R u8 Z261 8),Z4949,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R u91 Z1380 91),(R (R Z6942 u16 16) u80 80),(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R Z2645 u123 123),Z3577⟩,⟨⟨(R u91 Z558 91),Z5162,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1533,(R (R Z7357 u34 34) u98 98),Z1533,Z1533⟩,Z2850,Z3875⟩,⟨⟨(R Z775 u80 80),(R Z5412 u120 120),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z7737 u34 34) u98 98),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R u57 Z3112 57),Z4258⟩,⟨⟨Z1137,(R Z5702 u120 120),Z1137,Z1137⟩,(R u101 Z2310 101),Z3282,Z4530⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4640,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1195 u85 85),Z5805,(R Z1195 u85 85),(R Z1195 u85 85)⟩,(R Z2380 u102 102),Z3351⟩,⟨⟨(R (R (R u8 Z375 8) u16 16) u40 40),Z5010,(R (R (R u8 Z375 8) u16 16) u40 40),(R (R (R u8 Z375 8) u16 16) u40 40)⟩,⟨(R u91 Z1424 91),(R (R (R (R Z7072 u16 16) u34 34) u80 80) u98 98),(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R u100 Z2683 100),Z3665⟩,⟨⟨Z656,(R Z5254 u120 120),Z656,Z656⟩,⟨(R u27 Z1558 27),(R (R (R (R Z7444 u16 16) u34 34) u80 80) u98 98),(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R u57 Z2915 57),(R Z4106 u120 120)⟩,⟨⟨(R u91 Z979 91),(R Z5495 u120 120),(R u91 Z979 91),(R u91 Z979 91)⟩,(R u101 Z1902 101),Z3184,Z4346⟩⟩,⟨⟨⟨Z88,Z4708,Z88,Z88⟩,⟨Z1214,(R Z5869 u120 120),Z1214,Z1214⟩,(R u112 (R u104 Z2463 104) 112),Z3418⟩,⟨⟨Z481,Z5077,Z481,Z481⟩,⟨Z1500,(R (R Z7190 u16 16) u80 80),Z1500,Z1500⟩,Z2753,Z3784⟩,⟨⟨Z690,Z5331,Z690,Z690⟩,⟨(R u91 Z1596 91),(R (R Z7477 u16 16) u80 80),(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u57 Z2953 57),Z4168⟩,⟨⟨(R Z1037 u82 82),Z5587,(R Z1037 u82 82),(R Z1037 u82 82)⟩,Z2112,Z3205,(R Z4408 u120 120)⟩⟩,⟨⟨⟨(R u8 Z147 8),Z4918,(R u8 Z147 8),(R u8 Z147 8)⟩,⟨(R u18 Z1324 18),Z6838,(R u18 Z1324 18),(R u18 Z1324 18)⟩,(R (R Z2590 u82 82) u98 98),Z3519⟩,⟨⟨(R u27 Z515 27),Z5109,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨Z1516,(R (R Z7296 u16 16) u80 80),Z1516,Z1516⟩,(R (R Z2805 u102 102) u120 120),Z3832⟩,⟨⟨(R Z723 u80 80),Z5371,(R Z723 u80 80),(R Z723 u80 80)⟩,⟨Z1647,Z7682,Z1647,Z1647⟩,(R u44 Z3069 44),Z4234⟩,⟨⟨(R u21 (R u18 Z1101 18) 21),Z5650,(R u21 (R u18 Z1101 18) 21),(R u21 (R u18 Z1101 18) 21)⟩,(R u44 Z2227 44),(R Z3262 u123 123),Z4472⟩⟩,⟨⟨⟨(R (R Z296 u72 72) u102 102),Z4957,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨(R u91 Z1390 91),(R (R Z6972 u34 34) u98 98),(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2649,Z3613⟩,⟨⟨Z593,Z5184,Z593,Z593⟩,⟨Z1537,(R (R (R (R Z7424 u16 16) u34 34) u80 80) u98 98),Z1537,Z1537⟩,(R (R Z2857 u103 103) u120 120),Z3882⟩,⟨⟨(R u18 Z896 18),Z5417,(R u18 Z896 18),(R u18 Z896 18)⟩,⟨(R Z1788 u36 36),(R (R Z7755 u34 34) u98 98),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u121 Z3137 121),Z4272⟩,⟨⟨(R (R Z1144 u82 82) u85 85),Z5719,(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,(R u101 Z2317 101),Z3294,(R Z4540 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4678 u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1199,Z5814,Z1199,Z1199⟩,(R Z2404 u48 48),Z3375⟩,⟨⟨(R u1 Z411 1),Z5026,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u91 Z1428 91),(R (R Z7078 u16 16) u80 80),(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R u100 Z2693 100),Z3729⟩,⟨⟨Z668,Z5263,Z668,Z668⟩,⟨(R u27 Z1565 27),(R (R (R (R Z7450 u16 16) u34 34) u80 80) u98 98),(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R u121 Z2933 121),Z4120⟩,⟨⟨(R u18 Z1001 18),(R Z5505 u120 120),(R u18 Z1001 18),(R u18 Z1001 18)⟩,(R u37 Z1914 37),Z3192,(R Z4356 u120 120)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4716 u120 120),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1219,(R (R Z6716 u16 16) u80 80),Z1219,Z1219⟩,(R u57 Z2490 57),Z3445⟩,⟨⟨Z497,Z5085,Z497,Z497⟩,⟨Z1504,(R (R Z7196 u16 16) u80 80),Z1504,Z1504⟩,Z2768,Z3814⟩,⟨⟨Z704,Z5338,Z704,Z704⟩,⟨Z1606,(R (R Z7483 u16 16) u80 80),Z1606,Z1606⟩,(R u121 Z2973 121),Z4180⟩,⟨⟨(R Z1041 u82 82),(R Z5604 u120 120),(R Z1041 u82 82),(R Z1041 u82 82)⟩,(R (R Z2164 u98 98) u108 108),Z3209,Z4416⟩⟩,⟨⟨⟨(R u100 Z182 100),Z4938,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R (R Z1355 u82 82) u89 89),(R (R Z6917 u16 16) u80 80),(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,Z2594,Z3525⟩,⟨⟨(R u91 Z541 91),Z5125,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1521,(R (R Z7302 u16 16) u80 80),Z1521,Z1521⟩,Z2813,Z3860⟩,⟨⟨Z764,Z5388,Z764,Z764⟩,⟨(R Z1655 u80 80),(R (R Z7691 u34 34) u98 98),(R Z1655 u80 80),(R Z1655 u80 80)⟩,Z3096,Z4242⟩,⟨⟨(R u21 Z1105 21),Z5661,(R u21 Z1105 21),(R u21 Z1105 21)⟩,(R (R u44 (R Z2245 u36 36) 44) u48 48),Z3266,Z4492⟩⟩,⟨⟨⟨(R u8 Z308 8),Z4965,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u27 Z1396 27),Z6991,(R u27 Z1396 27),(R u27 Z1396 27)⟩,Z2656,Z3617⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z5206,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨Z1541,(R (R Z7430 u16 16) u80 80),Z1541,Z1541⟩,Z2863,Z3891⟩,⟨⟨(R u18 (R Z906 u17 17) 18),Z5434,(R u18 (R Z906 u17 17) 18),(R u18 (R Z906 u17 17) 18)⟩,⟨(R Z1817 u103 103),(R (R Z7763 u34 34) u98 98),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u121 Z3144 121),Z4296⟩,⟨⟨Z1148,Z5730,Z1148,Z1148⟩,Z2329,(R u112 Z3302 112),Z4548⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4604,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u21 Z1164 21),Z5744,(R u21 Z1164 21),(R u21 Z1164 21)⟩,Z2354,Z3317⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4993,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u27 Z1401 27),(R (R Z6998 u34 34) u98 98),(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R Z2672 u36 36),Z3644⟩,⟨⟨Z630,Z5241,Z630,Z630⟩,⟨Z1546,(R (R Z7435 u16 16) u80 80),Z1546,Z1546⟩,Z2872,Z4068⟩,⟨⟨(R u27 Z954 27),Z5461,(R u27 Z954 27),(R u27 Z954 27)⟩,(R u37 Z1875 37),Z3172,Z4312⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4687,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1205,Z5855,Z1205,Z1205⟩,(R u112 Z2414 112),Z3390⟩,⟨⟨Z459,Z5045,Z459,Z459⟩,⟨(R Z1470 u25 25),(R (R Z7118 u34 34) u98 98),(R Z1470 u25 25),(R Z1470 u25 25)⟩,(R u37 (R u21 Z2716 21) 37),Z3750⟩,⟨⟨Z677,(R Z5308 u120 120),Z677,Z677⟩,⟨(R u91 Z1580 91),(R (R Z7457 u16 16) u80 80),(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2946,Z4132⟩,⟨⟨Z1014,Z5534,Z1014,Z1014⟩,(R u37 Z1972 37),Z3198,Z4372⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4730,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1232,(R (R Z6781 u16 16) u80 80),Z1232,Z1232⟩,Z2541,Z3491⟩,⟨⟨Z506,Z5093,Z506,Z506⟩,⟨Z1509,(R (R Z7238 u34 34) u98 98),Z1509,Z1509⟩,Z2784,Z3823⟩,⟨⟨Z715,Z5357,Z715,Z715⟩,⟨(R Z1630 u16 16),(R (R Z7633 u34 34) u98 98),(R Z1630 u16 16),(R Z1630 u16 16)⟩,(R u121 Z2978 121),Z4204⟩,⟨⟨(R u21 (R (R Z1067 u5 5) u17 17) 21),Z5641,(R u21 (R (R Z1067 u5 5) u17 17) 21),(R u21 (R (R Z1067 u5 5) u17 17) 21)⟩,Z2170,(R Z3234 u59 59),Z4446⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z4946,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u27 Z1371 27),(R (R Z6937 u16 16) u80 80),(R u27 Z1371 27),(R u27 Z1371 27)⟩,(R Z2641 u123 123),Z3570⟩,⟨⟨(R u91 Z554 91),(R Z5144 u120 120),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1530,(R (R Z7333 u34 34) u98 98),Z1530,Z1530⟩,Z2843,Z3868⟩,⟨⟨(R Z772 u80 80),Z5406,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z7729,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R (R Z3103 u108 108) u123 123),Z4252⟩,⟨⟨(R u18 Z1114 18),Z5696,(R u18 Z1114 18),(R u18 Z1114 18)⟩,(R u37 Z2291 37),Z3275,Z4512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4620,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1184,Z5750,Z1184,Z1184⟩,(R u112 Z2367 112),Z3326⟩,⟨⟨(R u8 Z356 8),Z5003,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u91 Z1421 91),(R (R Z7053 u16 16) u80 80),(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2677,Z3651⟩,⟨⟨Z645,Z5246,Z645,Z645⟩,⟨Z1551,(R (R Z7441 u16 16) u80 80),Z1551,Z1551⟩,Z2881,Z4098⟩,⟨⟨(R u91 Z971 91),Z5479,(R u91 Z971 91),(R u91 Z971 91)⟩,(R u101 Z1898 101),Z3180,Z4324⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4696 u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1210,Z5860,Z1210,Z1210⟩,Z2421,Z3397⟩,⟨⟨Z475,Z5054,Z475,Z475⟩,⟨(R Z1496 u89 89),(R (R Z7135 u34 34) u98 98),(R Z1496 u89 89),(R Z1496 u89 89)⟩,(R u101 Z2738 101),Z3756⟩,⟨⟨Z681,(R Z5323 u120 120),Z681,Z681⟩,⟨(R u91 Z1590 91),(R (R Z7474 u16 16) u80 80),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u57 Z2950 57),Z4156⟩,⟨⟨Z1033,Z5575,Z1033,Z1033⟩,(R u121 Z2096 121),Z3202,Z4400⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4912,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1252 u72 72) u120 120),(R (R Z6787 u16 16) u80 80),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,Z2578,Z3512⟩,⟨⟨Z510,Z5100,Z510,Z510⟩,⟨Z1513,(R (R Z7254 u34 34) u98 98),Z1513,Z1513⟩,(R (R Z2802 u102 102) u120 120),Z3828⟩,⟨⟨(R Z719 u80 80),Z5367,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1636,(R (R Z7649 u34 34) u98 98),Z1636,Z1636⟩,(R u121 Z2982 121),Z4220⟩,⟨⟨(R u21 Z1098 21),(R Z5647 u120 120),(R u21 Z1098 21),(R u21 Z1098 21)⟩,(R (R Z2220 u108 108) u123 123),(R Z3258 u123 123),Z4460⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4950,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨(R u91 Z1381 91),(R (R Z6943 u16 16) u80 80),(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R Z2646 u123 123),Z3589⟩,⟨⟨Z565,Z5164,Z565,Z565⟩,⟨Z1534,(R (R Z7358 u34 34) u98 98),Z1534,Z1534⟩,(R (R Z2853 u103 103) u120 120),Z3879⟩,⟨⟨(R u65 Z872 65),(R Z5413 u120 120),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1765,(R (R Z7738 u34 34) u98 98),Z1765,Z1765⟩,(R u57 Z3118 57),Z4260⟩,⟨⟨Z1141,(R Z5703 u120 120),Z1141,Z1141⟩,(R u101 Z2311 101),(R Z3289 u48 48),Z4532⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4644,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1196 u85 85),Z5806,(R Z1196 u85 85),(R Z1196 u85 85)⟩,Z2382,Z3357⟩,⟨⟨(R (R u8 Z376 8) u40 40),Z5011,(R (R u8 Z376 8) u40 40),(R (R u8 Z376 8) u40 40)⟩,⟨(R u91 Z1425 91),(R (R Z7073 u16 16) u80 80),(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R u100 Z2687 100),Z3668⟩,⟨⟨Z660,Z5255,Z660,Z660⟩,⟨(R u27 Z1559 27),(R (R (R (R Z7447 u16 16) u34 34) u80 80) u98 98),(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R u57 Z2916 57),(R Z4108 u120 120)⟩,⟨⟨(R u91 Z980 91),Z5496,(R u91 Z980 91),(R u91 Z980 91)⟩,(R u101 Z1903 101),Z3186,Z4348⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4710 u120 120),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u8 Z1215 8),(R Z5870 u120 120),(R u8 Z1215 8),(R u8 Z1215 8)⟩,(R u112 (R u104 Z2469 104) 112),Z3432⟩,⟨⟨Z486,Z5079,Z486,Z486⟩,⟨Z1501,(R (R Z7191 u16 16) u80 80),Z1501,Z1501⟩,Z2764,Z3787⟩,⟨⟨Z691,Z5334,Z691,Z691⟩,⟨(R u91 Z1597 91),(R (R Z7478 u16 16) u80 80),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u57 Z2954 57),Z4172⟩,⟨⟨(R Z1038 u82 82),(R Z5594 u120 120),(R Z1038 u82 82),(R Z1038 u82 82)⟩,(R u44 Z2130 44),Z3206,Z4412⟩⟩,⟨⟨⟨(R u8 Z158 8),Z4919,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨(R Z1330 u25 25),(R (R Z6886 u16 16) u80 80),(R Z1330 u25 25),(R Z1330 u25 25)⟩,(R (R Z2591 u82 82) u98 98),Z3521⟩,⟨⟨(R u27 Z518 27),Z5113,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1517,(R (R (R (R Z7297 u16 16) u34 34) u80 80) u98 98),Z1517,Z1517⟩,Z2806,Z3854⟩,⟨⟨Z724,Z5372,Z724,Z724⟩,⟨Z1650,Z7683,Z1650,Z1650⟩,(R Z3074 u59 59),Z4236⟩,⟨⟨(R u21 (R u18 Z1102 18) 21),Z5651,(R u21 (R u18 Z1102 18) 21),(R u21 (R u18 Z1102 18) 21)⟩,(R u44 Z2233 44),(R Z3263 u123 123),Z4480⟩⟩,⟨⟨⟨(R (R Z297 u72 72) u102 102),Z4960,(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z6978,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,Z2651,Z3614⟩,⟨⟨Z605,(R Z5187 u120 120),Z605,Z605⟩,⟨Z1538,(R (R Z7425 u16 16) u80 80),Z1538,Z1538⟩,(R Z2858 u103 103),Z3883⟩,⟨⟨(R u18 Z898 18),(R Z5427 u120 120),(R u18 Z898 18),(R u18 Z898 18)⟩,⟨(R u100 Z1799 100),(R (R Z7756 u34 34) u98 98),(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R u121 Z3138 121),Z4280⟩,⟨⟨(R Z1145 u85 85),(R Z5721 u120 120),(R Z1145 u85 85),(R Z1145 u85 85)⟩,(R u101 Z2320 101),(R u112 Z3296 112),Z4542⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z4680 u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1200 u85 85),Z5816,(R Z1200 u85 85),(R Z1200 u85 85)⟩,(R Z2406 u48 48),Z3376⟩,⟨⟨(R u1 Z417 1),Z5027,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u91 Z1429 91),(R (R Z7079 u16 16) u80 80),(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R Z2695 u120 120),Z3742⟩,⟨⟨Z669,(R Z5264 u120 120),Z669,Z669⟩,⟨(R u27 Z1566 27),(R (R (R (R Z7451 u16 16) u34 34) u80 80) u98 98),(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R u121 Z2939 121),Z4124⟩,⟨⟨(R u18 Z1002 18),Z5506,(R u18 Z1002 18),(R u18 Z1002 18)⟩,(R u37 Z1915 37),Z3193,Z4358⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4720 u120 120),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u8 Z1220 8),(R (R Z6733 u16 16) u80 80),(R u8 Z1220 8),(R u8 Z1220 8)⟩,(R u121 Z2516 121),Z3446⟩,⟨⟨Z498,Z5088,Z498,Z498⟩,⟨Z1505,(R (R Z7198 u16 16) u80 80),Z1505,Z1505⟩,Z2771,Z3816⟩,⟨⟨Z705,Z5339,Z705,Z705⟩,⟨Z1621,(R (R Z7485 u16 16) u80 80),Z1621,Z1621⟩,(R u121 Z2974 121),Z4184⟩,⟨⟨(R u21 Z1044 21),Z5606,(R u21 Z1044 21),(R u21 Z1044 21)⟩,(R (R Z2165 u98 98) u108 108),Z3210,Z4418⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4939,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R Z1356 u89 89),(R (R Z6922 u34 34) u98 98),(R Z1356 u89 89),(R Z1356 u89 89)⟩,Z2600,Z3539⟩,⟨⟨(R u91 Z544 91),Z5127,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1524,(R (R Z7303 u16 16) u80 80),Z1524,Z1524⟩,Z2815,Z3861⟩,⟨⟨Z765,Z5396,Z765,Z765⟩,⟨(R Z1656 u80 80),(R (R Z7693 u34 34) u98 98),(R Z1656 u80 80),(R Z1656 u80 80)⟩,(R (R Z3099 u108 108) u123 123),Z4244⟩,⟨⟨(R u18 Z1106 18),Z5678,(R u18 Z1106 18),(R u18 Z1106 18)⟩,(R (R u44 (R Z2248 u36 36) 44) u48 48),Z3268,Z4496⟩⟩,⟨⟨⟨(R u8 Z309 8),Z4982,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R u27 Z1397 27),(R (R Z6992 u34 34) u98 98),(R u27 Z1397 27),(R u27 Z1397 27)⟩,Z2658,Z3618⟩,⟨⟨(R Z615 u108 108),Z5222,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1542,(R (R Z7431 u16 16) u80 80),Z1542,Z1542⟩,Z2864,Z3951⟩,⟨⟨(R u18 (R Z908 u17 17) 18),Z5441,(R u18 (R Z908 u17 17) 18),(R u18 (R Z908 u17 17) 18)⟩,⟨(R u104 (R u100 Z1850 100) 104),(R (R Z7764 u34 34) u98 98),(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,(R u121 Z3149 121),(R Z4298 u120 120)⟩,⟨⟨(R u21 Z1151 21),Z5738,(R u21 Z1151 21),(R u21 Z1151 21)⟩,Z2348,Z3303,Z4550⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21631 ok21631)
