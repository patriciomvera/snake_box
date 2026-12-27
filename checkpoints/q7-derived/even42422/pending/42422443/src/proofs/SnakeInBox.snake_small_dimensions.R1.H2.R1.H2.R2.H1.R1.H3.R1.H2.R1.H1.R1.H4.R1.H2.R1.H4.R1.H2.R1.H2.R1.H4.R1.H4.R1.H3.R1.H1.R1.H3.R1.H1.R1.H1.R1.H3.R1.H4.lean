import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s36944 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141304358985951) (lf 990869989521817614) (lf 57349)) (node (lf 1008894837821505688) (lf 878307492130979886) (lf 14764703812) (lf 1008894837821505688)) (node (lf 35738221944865) (lf 7822230230848925761582) (lf 35738221944865) (lf 35738221944865)) (node (lf 70925010280529) (lf 1044943977214443590) (lf 70925010280529) (lf 70925010280529))) (node (node (lf 2214715405) (lf 3277077) (lf 1153002877057794068) (lf 2214715405)) (node (lf 59927477723173) (lf 1008922874092453972) (lf 990895278289092668) (lf 59927477723173)) (node (lf 15638012103) (lf 9150539933640156676168) (lf 15638012103) (lf 15638012103)) (node (lf 66527500755017) (lf 9445399575458545303564) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 84628054252200188107210772) (lf 3293533) (lf 1044919782925336602) (lf 84628054252200188107210772)) (node (lf 103916265447573) (lf 9150593950447406153752) (lf 1153049056546455632) (lf 103916265447573)) (node (lf 8043744303020015894674) (lf 12013649934) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7449944113) (lf 76971183210508) (lf 7449944113) (lf 7449944113))) (node (node (lf 121508719763613) (lf 1135014318682636312) (lf 8707908125872637149216) (lf 121508719763613)) (node (lf 35738222026805) (lf 9298185919634883772444) (lf 35738222026805) (lf 35738222026805)) (node (lf 53332555817045) (lf 990890335318802468) (lf 53332555817045) (lf 53332555817045)) (node (lf 2023639) (lf 720654010268516366) (lf 2023639) (lf 2023639)))) (node (node (node (lf 1597587) (lf 70927023841377) (lf 6936669407425293664276) (lf 1597587)) (node (lf 10773132750418740527108) (lf 954870335466537012) (lf 15838576728) (lf 10773132750418740527108)) (node (lf 106115557171361) (lf 7896071253637961613364) (lf 106115557171361) (lf 106115557171361)) (node (lf 6913040483) (lf 120958292295768) (lf 6913040483) (lf 6913040483))) (node (node (lf 14161191059) (lf 3408175) (lf 8707854076080038838292) (lf 14161191059)) (node (lf 1062952877965025420) (lf 1135024766928781398) (lf 140746078945348) (lf 1062952877965025420)) (node (lf 1695883) (lf 9150548947436481200212) (lf 1695883) (lf 1695883)) (node (lf 1925227) (lf 6493974566855176880140) (lf 1925227) (lf 1925227))) (node (node (lf 85232590957988797898440714) (lf 3424615) (lf 103364830920736) (lf 85232590957988797898440714)) (node (lf 319511) (lf 8412490002516081475612) (lf 319511) (lf 319511)) (node (lf 52232775721031) (lf 806241100255068180) (lf 52232775721031) (lf 52232775721031)) (node (lf 13577380159482652917808) (lf 1152998479011381260) (lf 13577380159482652917808) (lf 13577380159482652917808))) (node (node (lf 52228882915343) (lf 963877533110681628) (lf 8117360116132747804708) (lf 52228882915343)) (node (lf 68723570810925) (lf 8265096195010743402526) (lf 68723570810925) (lf 68723570810925)) (node (lf 123709890928797) (lf 15839158380) (lf 123709890928797) (lf 123709890928797)) (node (lf 8523849851) (lf 8707601871202370748430) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 10134610055) (lf 70926620958785) (lf 8707583860102396117012) (lf 10134610055)) (node (lf 6912598055) (lf 1026927929907249210) (lf 990888681219326000) (lf 6912598055)) (node (lf 581699) (lf 8412580091001303466042) (lf 581699) (lf 581699)) (node (lf 130307497681061) (lf 1112518865902731368) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 86321931657363) (lf 3309885) (lf 9445471640749164757018) (lf 86321931657363)) (node (lf 1071953480082833550) (lf 1135032463510175844) (lf 1044943972181082182) (lf 1071953480082833550)) (node (lf 7315496973) (lf 9372063005305799114848) (lf 7315496973) (lf 7315496973)) (node (lf 8389500973) (lf 8117306059743079727116) (lf 8389500973) (lf 8389500973))) (node (node (lf 51129505521691) (lf 3506553) (lf 8191147090228696973344) (lf 51129505521691)) (node (lf 9076653869361316282518) (lf 7084387479601361141788) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 66526963769431) (lf 1112485875318915098) (lf 66526963769431) (lf 66526963769431)) (node (lf 1859795) (lf 8781713105571002810380) (lf 1859795) (lf 1859795))) (node (node (lf 7010483411371519295630) (lf 878307491057238046) (lf 1071946878650286116) (lf 7010483411371519295630)) (node (lf 106115557073053) (lf 9297996777246626889772) (lf 106115557073053) (lf 106115557073053)) (node (lf 105785658228184424664121374) (lf 1044933531652653104) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 70926889492541) (lf 792711605648752654) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 81000834017453136196747268) (lf 1157563659344150720) (lf 140747421515796) (lf 81000834017453136196747268)) (node (lf 15637815461) (lf 1135012668542779456) (lf 1071953475720052784) (lf 15637815461)) (node (lf 127008023044231) (lf 8486403099391829803072) (lf 127008023044231) (lf 127008023044231)) (node (lf 131407277777095) (lf 8707502790911056789516) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 5838675991) (lf 3227975) (lf 8781442897289941483546) (lf 5838675991)) (node (lf 12953460911) (lf 8264916047727113371672) (lf 122052099637328) (lf 12953460911)) (node (lf 13893165199) (lf 98415686483980) (lf 13893165199) (lf 13893165199)) (node (lf 7449927727) (lf 140746884644876) (lf 7449927727) (lf 7449927727))) (node (node (lf 51131384569869) (lf 107215269134347) (lf 87966836457504) (lf 51131384569869)) (node (lf 16711622809) (lf 8412616103305648078876) (lf 16711622809) (lf 16711622809)) (node (lf 103972048137830297449857048) (lf 891811143248035872) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 16712114389) (lf 5903651735997144842254) (lf 16712114389) (lf 16712114389))) (node (node (lf 6509830173) (lf 878307491996762156) (lf 127555160834096) (lf 6509830173)) (node (lf 8523358271) (lf 9150539918246993887276) (lf 8523358271) (lf 8523358271)) (node (lf 53332690051161) (lf 12013142084) (lf 53332690051161) (lf 53332690051161)) (node (lf 141304224522429) (lf 999877188910612494) (lf 141304224522429) (lf 141304224522429))))) (node (node (node (node (lf 286727) (lf 141304358756543) (lf 1071934784022446094) (lf 286727)) (node (lf 1008911880453062808) (lf 1008913530592428078) (lf 15972810820) (lf 1008911880453062808)) (node (lf 96716463925156082222497824) (lf 8265096203806836424750) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 106390194929471084095537184) (lf 16576610384) (lf 106390194929471084095537184) (lf 106390194929471084095537184))) (node (node (lf 5436088335) (lf 3408153) (lf 9445624759837960749076) (lf 5436088335)) (node (lf 97318390243469) (lf 1035944471856726100) (lf 1044938474623008828) (lf 97318390243469)) (node (lf 876623) (lf 8486466154184659615816) (lf 876623) (lf 876623)) (node (lf 8121032777) (lf 6493947545257412608012) (lf 8121032777) (lf 8121032777))) (node (node (lf 88520954929301) (lf 3244383) (lf 8707863086577828479002) (lf 88520954929301)) (node (lf 134702859460757) (lf 8412426952121298173980) (lf 1153042459476590680) (lf 134702859460757)) (node (lf 48933972254741) (lf 846775145766289422) (lf 48933972254741) (lf 48933972254741)) (node (lf 8657936489) (lf 1062926485121695756) (lf 8657936489) (lf 8657936489))) (node (node (lf 121508719730829) (lf 878296495806578716) (lf 103365099356196) (lf 121508719730829)) (node (lf 33539064504365) (lf 9372062967922403770396) (lf 33539064504365) (lf 33539064504365)) (node (lf 53332555767837) (lf 12013928496) (lf 53332555767837) (lf 53332555767837)) (node (lf 113643749955258445950943320) (lf 8560009904213916385294) (lf 113643749955258445950943320) (lf 113643749955258445950943320)))) (node (node (node (lf 2483134469) (lf 70927023808577) (lf 8117261028144852451348) (lf 2483134469)) (node (lf 88255274414894044026257412) (lf 1026927929504596020) (lf 129757136912476) (lf 88255274414894044026257412)) (node (lf 141300197728417) (lf 9298023803242437673012) (lf 141300197728417) (lf 141300197728417)) (node (lf 15504007331) (lf 129754385449048) (lf 15504007331) (lf 15504007331))) (node (node (lf 7748434236364146507923) (lf 3375413) (lf 9445777882225291624468) (lf 7748434236364146507923)) (node (lf 61026184060943) (lf 1035951072684589152) (lf 1044956066809086020) (lf 61026184060943)) (node (lf 1794187) (lf 8486511196778003169364) (lf 1794187) (lf 1794187)) (node (lf 15906726115) (lf 720652912099065868) (lf 15906726115) (lf 15906726115))) (node (node (lf 102814874558611) (lf 3244397) (lf 10738139168) (lf 102814874558611)) (node (lf 1515687) (lf 9371720694350722990108) (lf 1515687) (lf 1515687)) (node (lf 118211661586583) (lf 135799618797588) (lf 118211661586583) (lf 118211661586583)) (node (lf 1007715) (lf 1071933684510818316) (lf 1007715) (lf 1007715))) (node (node (lf 122606352326811) (lf 1026927927893983260) (lf 8781442902787499622436) (lf 122606352326811)) (node (lf 106115557187765) (lf 7084333445201925619756) (lf 106115557187765) (lf 106115557187765)) (node (lf 8265136760400524181660) (lf 846775148047990832) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 17114833147) (lf 108861181181966) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 13356032135) (lf 141304359002305) (lf 738671708118220820) (lf 13356032135)) (node (lf 1892519) (lf 1135014320964337722) (lf 1071953475719954480) (lf 1892519)) (node (lf 55531042054213) (lf 9298059835337991585850) (lf 55531042054213) (lf 55531042054213)) (node (lf 134706081079461) (lf 5903597691702104670220) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 117110136283283) (lf 3408193) (lf 10335420442) (lf 117110136283283)) (node (lf 1450033) (lf 1135033563021803622) (lf 990900775847395398) (lf 1450033)) (node (lf 5436465223) (lf 806222408020246540) (lf 5436465223) (lf 5436465223)) (node (lf 139104127590573) (lf 9445471633052583362572) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 33537051025421) (lf 3375485) (lf 8117414157129253093408) (lf 33537051025421)) (node (lf 4362543129) (lf 8412553052910864777244) (lf 4362543129) (lf 4362543129)) (node (lf 53332287332425) (lf 98416626106394) (lf 53332287332425) (lf 53332287332425)) (node (lf 2007157) (lf 6051198666989325418510) (lf 2007157) (lf 2007157))) (node (node (lf 8191210140627843072142) (lf 1008913529518686238) (lf 8707854084876131860516) (lf 8191210140627843072142)) (node (lf 139100905971885) (lf 9150449846254446313516) (lf 139100905971885) (lf 139100905971885)) (node (lf 123710025162911) (lf 1112519961656279088) (lf 123710025162911) (lf 123710025162911)) (node (lf 114852675792889672658288700) (lf 8707655914397899292686) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 918828892453707914) (lf 3514795) (lf 792714904183635988) (lf 918828892453707914)) (node (lf 15637881009) (lf 954873077803057219) (lf 1062946276331159600) (lf 15637881009)) (node (lf 8486466157489704943750) (lf 8412679173491640680512) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 131407143297191) (lf 5903624713299868942348) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 10268893319) (lf 3244363) (lf 8560136011600552755226) (lf 10268893319)) (node (lf 483379) (lf 9150395792063801491480) (lf 140746079010896) (lf 483379)) (node (lf 663631) (lf 76973800554508) (lf 663631) (lf 663631)) (node (lf 1144045712696983758) (lf 792710506137124876) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 121506840682651) (lf 878297595049787416) (lf 1062937480238071840) (lf 121506840682651)) (node (lf 11585104751533025091634) (lf 7896161312436369653788) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 6376087579) (lf 135800424169504) (lf 6376087579) (lf 6376087579)) (node (lf 16980549813) (lf 6936669404126758780942) (lf 16980549813) (lf 16980549813))) (node (node (lf 6510092321) (lf 1008900883859898412) (lf 12617023548) (lf 6510092321)) (node (lf 8523341871) (lf 8412679162496524402732) (lf 8523341871) (lf 8523341871)) (node (lf 53332690018385) (lf 135804450734148) (lf 53332690018385) (lf 53332690018385)) (node (lf 139104127525053) (lf 1152999578522910734) (lf 139104127525053) (lf 139104127525053))))) (node (node (node (node (lf 1138823) (lf 9445881521099734106334) (lf 8707908115977032499214) (lf 1138823)) (node (lf 11208532131) (lf 1116988374428614702) (lf 14764703824) (lf 11208532131)) (node (lf 96718788228421268019740704) (lf 7084387492795500675124) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 123710025212065) (lf 135804584968272) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 5436219405) (lf 3162395) (lf 1044916484390387732) (lf 5436219405)) (node (lf 130304007577741) (lf 1135023663659057236) (lf 1044943972181000260) (lf 130304007577741)) (node (lf 1695949) (lf 9298167929425630068808) (lf 1695949) (lf 1695949)) (node (lf 136904835915977) (lf 693631314334793740) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 101715631349909) (lf 3490145) (lf 9445804907121590779930) (lf 101715631349909)) (node (lf 9002857885867424759956) (lf 6420241642551826022428) (lf 9445732885811436437596) (lf 9002857885867424759956)) (node (lf 134705007206549) (lf 135799216144398) (lf 134705007206549) (lf 134705007206549)) (node (lf 8657936433) (lf 8560181039900245147660) (lf 8657936433) (lf 8657936433))) (node (node (lf 8117414157133615939724) (lf 837755301926486044) (lf 127554355527716) (lf 8117414157133615939724)) (node (lf 68723570860077) (lf 7895981169550786134046) (lf 68723570860077) (lf 68723570860077)) (node (lf 105181121531399715726983244) (lf 2023492) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 141303956283625) (lf 90169483231246) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 4630814725) (lf 8658067577) (lf 87970862596116) (lf 4630814725)) (node (lf 15369281699) (lf 1144021519816441908) (lf 130857453863016) (lf 15369281699)) (node (lf 7121298999747529801888) (lf 9298113875234985246772) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 59930430971973) (lf 1062970470351863900) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 46732801155093) (lf 3506485) (lf 6936696432321592819738) (lf 46732801155093)) (node (lf 131403519221927) (lf 1135030264486920288) (lf 1062977062656868420) (lf 131403519221927)) (node (lf 6241787981) (lf 9372062998708729348180) (lf 6241787981) (lf 6241787981)) (node (lf 1941613) (lf 8781370831999322030092) (lf 1941613) (lf 1941613))) (node (node (lf 8043492070650799079562) (lf 3457393) (lf 129753110380576) (lf 8043492070650799079562)) (node (lf 1466535) (lf 8412499009715336232988) (lf 1466535) (lf 1466535)) (node (lf 1108003719927611542) (lf 999897533499818004) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2007251) (lf 8707854071681992327180) (lf 2007251) (lf 2007251))) (node (node (lf 122606352326799) (lf 1134992877333479452) (lf 90165859614756) (lf 122606352326799)) (node (lf 103916399665309) (lf 8264952087519248678956) (lf 103916399665309) (lf 103916399665309)) (node (lf 9298167940976408625308) (lf 1112497971423395888) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 17114816747) (lf 122055320911886) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 106507) (lf 141304224751841) (lf 96766955749396) (lf 106507)) (node (lf 15503581351) (lf 963877535526600768) (lf 8191246178216592326704) (lf 15503581351)) (node (lf 97926681115941660810297348) (lf 9150539925943575281722) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1099005867797004452) (lf 6936615359831718608908) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 117110136348821) (lf 3178821) (lf 792718201376342042) (lf 117110136348821)) (node (lf 4362477615) (lf 1144050654123114616) (lf 1071965570348023878) (lf 4362477615)) (node (lf 6375989319) (lf 1112477078286237708) (lf 6375989319) (lf 6375989319)) (node (lf 1067481769849749676) (lf 108861046964236) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 33537319477269) (lf 3506557) (lf 990879885126303776) (lf 33537319477269)) (node (lf 1515701) (lf 9371783744745506291740) (lf 1515701) (lf 1515701)) (node (lf 48933972287513) (lf 1112510064575086618) (lf 48933972287513) (lf 48933972287513)) (node (lf 8121131061) (lf 666610814739972110) (lf 8121131061) (lf 8121131061))) (node (node (lf 35736342749213) (lf 1116999920575774750) (lf 9445804912619148918820) (lf 35736342749213)) (node (lf 9298023808194401697964) (lf 8265042159511796252716) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 140202699579551) (lf 135802303217724) (lf 140202699579551) (lf 140202699579551)) (node (lf 139105067180253) (lf 8117414147233648443406) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 81605370723245044522893318) (lf 3260685) (lf 8707655917696434176020) (lf 81605370723245044522893318)) (node (lf 1417261) (lf 1026930679290298440) (lf 8707854091473201627184) (lf 1417261)) (node (lf 57729259987013) (lf 9371954901322555981888) (lf 57729259987013) (lf 57729259987013)) (node (lf 9076870068535266164902) (lf 6936642381429482881036) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10671546503) (lf 3359063) (lf 9445624763136495632410) (lf 10671546503)) (node (lf 1466515) (lf 9298023787849274884120) (lf 1071977664975962192) (lf 1466515)) (node (lf 794705) (lf 1112516660705427468) (lf 794705) (lf 794705)) (node (lf 1144045712428351662) (lf 8707655913298387664908) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 103914386186381) (lf 954870333587488792) (lf 999887084515426336) (lf 103914386186381)) (node (lf 138001528627387) (lf 9298113862040845713436) (lf 138001528627387) (lf 138001528627387)) (node (lf 14832853147) (lf 12013830180) (lf 14832853147) (lf 14832853147)) (node (lf 9298276040562678857908) (lf 8117261024846317568014) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 106113677910169) (lf 1035935128222482476) (lf 122058407919676) (lf 106113677910169)) (node (lf 17114341567) (lf 9298167914032467279916) (lf 17114341567) (lf 17114341567)) (node (lf 53332689952801) (lf 135805524607044) (lf 53332689952801) (lf 53332689952801)) (node (lf 9445872513899808129212) (lf 8707754993589701623822) (lf 9445872513899808129212) (lf 9445872513899808129212))))) (node (node (node (node (lf 1204363) (lf 9408965512754617893054) (lf 9445804900524521013262) (lf 1204363)) (node (lf 1351717) (lf 878304193998700596) (lf 15972810832) (lf 1351717)) (node (lf 141300197744829) (lf 8412553066105004310580) (lf 141300197744829) (lf 141300197744829)) (node (lf 123709958095008) (lf 130853897093200) (lf 123709958095008) (lf 123709958095008))) (node (node (lf 1204243) (lf 3326235) (lf 990873288056700948) (lf 1204243)) (node (lf 130304812884109) (lf 1008923977362178134) (lf 122052099571780) (lf 130304812884109)) (node (lf 1679499) (lf 9150620998433449492552) (lf 1679499) (lf 1679499)) (node (lf 16712016101) (lf 8781343810401557757964) (lf 16712016101) (lf 16712016101))) (node (node (lf 1269787) (lf 3391845) (lf 738678305187987488) (lf 1269787)) (node (lf 466983) (lf 7379472334386467536924) (lf 8781713156148537688168) (lf 466983)) (node (lf 134154714497172) (lf 806234503185203220) (lf 134154714497172) (lf 134154714497172)) (node (lf 7047094321) (lf 999876089399083020) (lf 7047094321) (lf 7047094321))) (node (node (lf 18144022454287) (lf 900805696709787676) (lf 792723698934480932) (lf 18144022454287)) (node (lf 68723839311925) (lf 7084387480700872769566) (lf 68723839311925) (lf 68723839311925)) (node (lf 105181121531399715324264476) (lf 14765416540) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 1153058410315284664) (lf 738668409583337486) (lf 1153058410315284664) (lf 1153058410315284664)))) (node (node (node (lf 1171591) (lf 8658067521) (lf 720657309608706068) (lf 1171591)) (node (lf 15369412773) (lf 954870335869190202) (lf 8707709976285125509168) (lf 15369412773)) (node (lf 9445602264933327044768) (lf 9298185932829023305780) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 107598678076773038304280644) (lf 1153042462899437660) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 83418980840616371656237074) (lf 3522871) (lf 8707583863400931000346) (lf 83418980840616371656237074)) (node (lf 131403384938639) (lf 1035953271707844708) (lf 1153051255569743940) (lf 131403384938639)) (node (lf 7315497029) (lf 9372081014206750490710) (lf 7315497029) (lf 7315497029)) (node (lf 59930565189677) (lf 6936714439023520940044) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 1286173) (lf 3408249) (lf 7305703374689027883040) (lf 1286173)) (node (lf 2023615) (lf 7084360458003596869660) (lf 2023615) (lf 2023615)) (node (lf 48934106603593) (lf 1071955127537877012) (lf 48934106603593) (lf 48934106603593)) (node (lf 2023635) (lf 9445732841830971326476) (lf 2023635) (lf 2023635))) (node (node (lf 105014032031887) (lf 878297595452440606) (lf 990882084149657636) (lf 105014032031887)) (node (lf 139100906021021) (lf 7379535393577343860780) (lf 139100906021021) (lf 139100906021021)) (node (lf 69825498701855) (lf 135801497911344) (lf 69825498701855) (lf 69825498701855)) (node (lf 16846119099) (lf 140747018862606) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 1171595) (lf 1157564759124410592) (lf 120956211920916) (lf 1171595)) (node (lf 15637815463) (lf 1026927930309902400) (lf 990888681219424304) (lf 15637815463)) (node (lf 98531217821735768226848834) (lf 9298276008120105762874) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 61029942616135) (lf 639588118806249484) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 954862087519248530) (lf 3293509) (lf 8117360110635189665818) (lf 954862087519248530)) (node (lf 401453) (lf 7822122132363240767512) (lf 8707908146763358076998) (lf 401453)) (node (lf 6375989263) (lf 806241099718197260) (lf 6375989263) (lf 6375989263)) (node (lf 1957999) (lf 122055186694156) (lf 1957999) (lf 1957999))) (node (node (lf 51131384602653) (lf 3408255) (lf 1071944679626932256) (lf 51131384602653)) (node (lf 12953526425) (lf 8412580074508629049372) (lf 12953526425) (lf 12953526425)) (node (lf 66526963769369) (lf 12013797408) (lf 66526963769369) (lf 66526963769369)) (node (lf 7852564565) (lf 8559955861018387841038) (lf 7852564565) (lf 7852564565))) (node (node (lf 4362346527) (lf 878297596391964716) (lf 11811815472) (lf 4362346527)) (node (lf 1564735) (lf 9298059827641410191404) (lf 1564735) (lf 1564735)) (node (lf 9371954918371161129118) (lf 1062952878165819452) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 141304224719069) (lf 891790796243107854) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 927828394254614662) (lf 3211535) (lf 81369229721620) (lf 927828394254614662)) (node (lf 33538393350157) (lf 1135017070347386952) (lf 8707908134668730171440) (lf 33538393350157)) (node (lf 48933703852101) (lf 9372081002112122585152) (lf 48933703852101) (lf 48933703852101)) (node (lf 66527500755045) (lf 8117234002149041668108) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1253401) (lf 3178845) (lf 1044919782925271066) (lf 1253401)) (node (lf 33538661720085) (lf 9298113859841822457880) (lf 1071978764487606352) (lf 33538661720085)) (node (lf 14295916691) (lf 1112519959240359948) (lf 14295916691) (lf 14295916691)) (node (lf 7449976913) (lf 8560136003903971360780) (lf 7449976913) (lf 7449976913))) (node (node (lf 103914654638229) (lf 1026904287253135384) (lf 8560280130087163756576) (lf 103914654638229)) (node (lf 9224227824150620029082) (lf 8412724189696705167388) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14698569883) (lf 846775147242684452) (lf 14698569883) (lf 14698569883)) (node (lf 974935) (lf 9445426598155821203470) (lf 974935) (lf 974935))) (node (node (lf 123705863938201) (lf 1144021519279570988) (lf 140750105870396) (lf 123705863938201)) (node (lf 12819226783) (lf 9298185928430976794668) (lf 12819226783) (lf 12819226783)) (node (lf 53332555800609) (lf 135802974240838) (lf 53332555800609) (lf 53332555800609)) (node (lf 115457138711704186634747966) (lf 1044913185855504398) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))))) (node (node (node (node (node (lf 155653) (lf 141304358985919) (lf 999877188910776334) (lf 155653)) (node (lf 8265006124671624773784) (lf 900827139535339566) (lf 14898937924) (lf 8265006124671624773784)) (node (lf 70922862567473) (lf 7822320302841473335342) (lf 70922862567473) (lf 70922862567473)) (node (lf 53332287299617) (lf 1112516664597741638) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 3288457229) (lf 3293461) (lf 891794095449096212) (lf 3288457229)) (node (lf 59926403915789) (lf 1008922877850550356) (lf 1044938474622844988) (lf 59926403915789)) (node (lf 15570903238) (lf 9298113886230101524552) (lf 15570903238) (lf 15570903238)) (node (lf 8121032805) (lf 5903651734897633214476) (lf 8121032805) (lf 8121032805))) (node (node (lf 10330573028832560988180) (lf 3342685) (lf 8191345245313766752282) (lf 10330573028832560988180)) (node (lf 101716973625493) (lf 7822131141761518780444) (lf 1071986461069115472) (lf 101716973625493)) (node (lf 1744981) (lf 16577052686) (lf 1744981) (lf 1744981)) (node (lf 8657952849) (lf 990868890010025996) (lf 8657952849) (lf 8657952849))) (node (node (lf 103914386137229) (lf 1144021517937393688) (lf 8781695102167609573408) (lf 103914386137229)) (node (lf 35738222026797) (lf 9150620974244193681436) (lf 35738222026797) (lf 35738222026797)) (node (lf 68725718605853) (lf 999897534573559844) (lf 68725718605853) (lf 68725718605853)) (node (lf 2039929) (lf 720654011073822734) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1597603) (lf 70927023841345) (lf 693635711039127572) (lf 1597603)) (node (lf 10773348927599370608674) (lf 963877534721294388) (lf 15972810840) (lf 10773348927599370608674)) (node (lf 141300197728441) (lf 8265006135112823734324) (lf 141300197728441) (lf 141300197728441)) (node (lf 15504023779) (lf 122057803939928) (lf 15504023779) (lf 15504023779))) (node (node (lf 10403111059) (lf 3440943) (lf 8781641052375011262484) (lf 10403111059)) (node (lf 1062952877763625100) (lf 1144031966183538774) (lf 127550328864836) (lf 1062952877763625100)) (node (lf 1794243) (lf 9298122900026426048596) (lf 1794243) (lf 1794243)) (node (lf 7449976939) (lf 6936696424625011425292) (lf 7449976939) (lf 7449976939))) (node (node (lf 87421711769747) (lf 3539303) (lf 10737975328) (lf 87421711769747)) (node (lf 93696104730989123072213014) (lf 8486276978811053899804) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 103367511432038939215151174) (lf 1112485874916261908) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 13577380158383141290032) (lf 990868890010189836) (lf 13577380158383141290032) (lf 13577380158383141290032))) (node (node (lf 88521357615255) (lf 1008892087766876188) (lf 8191147092427720228900) (lf 88521357615255)) (node (lf 68723570810909) (lf 8412670147600688250910) (lf 68723570810909) (lf 68723570810909)) (node (lf 139103322218653) (lf 16577822828) (lf 139103322218653) (lf 139103322218653)) (node (lf 8389615675) (lf 96766553096206) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 11208351879) (lf 8657838145) (lf 90169885884436) (lf 11208351879)) (node (lf 1368227) (lf 1035935129162006586) (lf 999895880608284720) (lf 1368227)) (node (lf 1630403) (lf 9150449853951027707962) (lf 1630403) (lf 1630403)) (node (lf 134706081112293) (lf 1153051258992459884) (lf 134706081112293) (lf 134706081112293))) (node (node (lf 99516071190675) (lf 3326269) (lf 96767358402586) (lf 99516071190675)) (node (lf 1071961176731410574) (lf 1144039659006836836) (lf 1062958370958999622) (lf 1071961176731410574)) (node (lf 15906611405) (lf 9150621013826612281444) (lf 15906611405) (lf 15906611405)) (node (lf 68726792429613) (lf 8191093036038052151308) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 15944730714125) (lf 3539321) (lf 8560081971703559094304) (lf 15944730714125)) (node (lf 4362543157) (lf 7379535384781250838556) (lf 4362543157) (lf 4362543157)) (node (lf 53332287348761) (lf 846775146571595802) (lf 53332287348761) (lf 53332287348761)) (node (lf 1859763) (lf 9445795892225754628108) (lf 1859763) (lf 1859763))) (node (node (lf 8191075032088930599054) (lf 900827138461597726) (lf 1153011673150914596) (lf 8191075032088930599054)) (node (lf 139101174472877) (lf 7896071249239915102252) (lf 139101174472877) (lf 139101174472877)) (node (lf 123710025195735) (lf 1112516663121346608) (lf 123710025195735) (lf 123710025195735)) (node (lf 70926889361469) (lf 8117360104038119899150) (lf 70926889361469) (lf 70926889361469)))) (node (node (node (lf 94568470126730) (lf 3162371) (lf 792714902841458708) (lf 94568470126730)) (node (lf 1515685) (lf 1135014321366990912) (lf 990888681219489840) (lf 1515685)) (node (lf 7896134315035445444742) (lf 8265096213702441074752) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 131407277777063) (lf 8781289767206029213708) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 5838725143) (lf 3260743) (lf 9445525683944693301274) (lf 5838725143)) (node (lf 12953460909) (lf 8412490000317058220056) (lf 127550328864848) (lf 12953460909)) (node (lf 16040845519) (lf 135799081828364) (lf 16040845519) (lf 16040845519)) (node (lf 8523735087) (lf 792710504794947596) (lf 8523735087) (lf 8523735087))) (node (node (lf 88521223397525) (lf 878287699444989976) (lf 990879885126402080) (lf 88521223397525)) (node (lf 34638710399003) (lf 8486403079600620503068) (lf 34638710399003) (lf 34638710399003)) (node (lf 1794139) (lf 1112497970349654048) (lf 1794139) (lf 1794139)) (node (lf 16712114357) (lf 6051225688587089690638) (lf 16712114357) (lf 16712114357))) (node (node (lf 4362346521) (lf 900827139401121836) (lf 129754184122416) (lf 4362346521)) (node (lf 4228341807) (lf 9298113870836938735660) (lf 4228341807) (lf 4228341807)) (node (lf 53332690051153) (lf 16576544836) (lf 53332690051153) (lf 53332690051153)) (node (lf 139104664527069) (lf 1044913185855406094) (lf 139104664527069) (lf 139104664527069))))) (node (node (node (node (lf 286739) (lf 140204578824415) (lf 1152999578523074574) (lf 286739)) (node (lf 1335331) (lf 1026916381881040942) (lf 17180917828) (lf 1335331)) (node (lf 96718788228421268288241712) (lf 9298113871936450363438) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 106390194929471083827036192) (lf 120958292295760) (lf 106390194929471083827036192) (lf 106390194929471083827036192))) (node (node (lf 5436219407) (lf 3424537) (lf 81369766690836) (lf 5436219407)) (node (lf 130304007577765) (lf 1035944475614822484) (lf 8781695117560772362300) (lf 130304007577765)) (node (lf 876635) (lf 9150548940839411433544) (lf 876635) (lf 876635)) (node (lf 13282196222757368004680) (lf 6936669403027247153164) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 10268893333) (lf 3277151) (lf 8707908122574102265882) (lf 10268893333)) (node (lf 134702322458773) (lf 9150296715071022415900) (lf 1153043558988234840) (lf 134702322458773)) (node (lf 51132995510293) (lf 98415820701710) (lf 51132995510293) (lf 51132995510293)) (node (lf 7315726417) (lf 1152998479011282956) (lf 7315726417) (lf 7315726417))) (node (node (lf 6936696433977169445004) (lf 878297595318222876) (lf 11006509092) (lf 6936696433977169445004)) (node (lf 33539064504349) (lf 9372080982320913285148) (lf 33539064504349) (lf 33539064504349)) (node (lf 68725987057741) (lf 16577331248) (lf 68725987057741) (lf 68725987057741)) (node (lf 113643749955258445950943288) (lf 8707583856803861233678) (lf 113643749955258445950943288) (lf 113643749955258445950943288)))) (node (node (node (lf 4630618117) (lf 8658083937) (lf 8707556838504631844884) (lf 4630618117)) (node (lf 10773348927599370608644) (lf 1035935128759353396) (lf 130856648556636) (lf 10773348927599370608644)) (node (lf 106115288670369) (lf 8265042163909842763828) (lf 106115288670369) (lf 106115288670369)) (node (lf 15772442787) (lf 135805524607064) (lf 15772442787) (lf 15772442787))) (node (node (lf 1220629) (lf 3391797) (lf 9445804903823055896596) (lf 1220629)) (node (lf 11142328850567662002214) (lf 1117015862219309152) (lf 1062970465587003460) (lf 11142328850567662002214)) (node (lf 1925259) (lf 9150593983432754987092) (lf 1925259) (lf 1925259)) (node (lf 16846266603) (lf 8117288045344570212364) (lf 16846266603) (lf 16846266603))) (node (node (lf 120407060603027) (lf 3309933) (lf 120957017227296) (lf 120407060603027)) (node (lf 1515671) (lf 6862972507520915324956) (lf 1515671) (lf 1515671)) (node (lf 122609976533143) (lf 98416223518740) (lf 122609976533143) (lf 122609976533143)) (node (lf 2023669) (lf 1152998479011446796) (lf 2023669) (lf 2023669))) (node (node (lf 88521357582479) (lf 1035935127148740636) (lf 846766894463025188) (lf 88521357582479)) (node (lf 106115557187757) (lf 6862999537914772619308) (lf 106115557187757) (lf 106115557187757)) (node (lf 9298167940976811344028) (lf 98418102403120) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 16980599019) (lf 9530114062) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 1253511) (lf 141304358969569) (lf 738671708655091732) (lf 1253511)) (node (lf 11745419427) (lf 1144021520219095098) (lf 891809488611885104) (lf 11745419427)) (node (lf 97926681115943860034904130) (lf 7896161328929044070458) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1099008067021611234) (lf 6051171644292049518604) (lf 1099008067021611234) (lf 1099008067021611234))) (node (node (lf 99516339658901) (lf 3440961) (lf 129752707727386) (lf 99516339658901)) (node (lf 35737416622125) (lf 1144040762276560998) (lf 999907975236354118) (lf 35737416622125)) (node (lf 6376005711) (lf 1112467182681440268) (lf 6376005711) (lf 6376005711)) (node (lf 139104127393965) (lf 96766418878476) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 51129237069837) (lf 3391869) (lf 8560136014899087638560) (lf 51129237069837)) (node (lf 8120705081) (lf 8486340029205837201436) (lf 8120705081) (lf 8120705081)) (node (lf 66526963769429) (lf 135800021450778) (lf 66526963769429) (lf 66526963769429)) (node (lf 8389599349) (lf 81373390077966) (lf 8389599349) (lf 8389599349))) (node (node (lf 8191210140077751713934) (lf 1026907585788018718) (lf 9445723847825856102436) (lf 8191210140077751713934)) (node (lf 139100905971869) (lf 9298023798844391161900) (lf 139100905971869) (lf 139100905971869)) (node (lf 140202833862815) (lf 1153019922709741616) (lf 140202833862815) (lf 140202833862815)) (node (lf 141304224768237) (lf 8781442890692871716878) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 1171471) (lf 3547567) (lf 8117360107336654782484) (lf 1171471)) (node (lf 1908913) (lf 963880284506996808) (lf 1071953475720118320) (lf 1908913)) (node (lf 1646665) (lf 9298122889031309770816) (lf 1646665) (lf 1646665)) (node (lf 9076870068535266394310) (lf 6051198665889813790732) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 14429659287) (lf 3260747) (lf 84667764604954) (lf 14429659287)) (node (lf 1482931) (lf 9297969744653746339864) (lf 999920069864292432) (lf 1482931)) (node (lf 663629) (lf 135799081926668) (lf 663629) (lf 663629)) (node (lf 1144045712696983726) (lf 8117360102938608271372) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 86322065875085) (lf 878300893584719896) (lf 1071944679627030560) (lf 86322065875085)) (node (lf 94905178124558541550665754) (lf 8265096193911231774748) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14967087323) (lf 1112510064977739808) (lf 14967087323) (lf 14967087323)) (node (lf 16443547861) (lf 693632412504244238) (lf 16443547861) (lf 16443547861))) (node (node (lf 88521357631641) (lf 1008913530458210348) (lf 12617121852) (lf 88521357631641)) (node (lf 12953575611) (lf 9371909854331165917228) (lf 12953575611) (lf 12953575611)) (node (lf 70925010329689) (lf 135804584968260) (lf 70925010329689) (lf 70925010329689)) (node (lf 9445872513900345131228) (lf 891790796914212878) (lf 9445872513900345131228) (lf 9445872513900345131228))))) (node (node (node (node (lf 1204359) (lf 9445881521099734106302) (lf 8781695092272004923406) (lf 1204359)) (node (lf 15235063971) (lf 1116999921649516590) (lf 14898937936) (lf 15235063971)) (node (lf 96718788228420168508112928) (lf 7822257255745224917044) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 141302345490593) (lf 127555362160720) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 5436219425) (lf 3195163) (lf 1062930883168305172) (lf 5436219425)) (node (lf 103915460010125) (lf 1135023667417153620) (lf 1153030364848504900) (lf 103915460010125)) (node (lf 1679555) (lf 8486529204579442917448) (lf 1679555) (lf 1679555)) (node (lf 16712016103) (lf 8117261023746805940236) (lf 16712016103) (lf 16712016103))) (node (node (lf 12416393365) (lf 3514795) (lf 90170691190816) (lf 12416393365)) (node (lf 9002839869819446395028) (lf 6641602571436743295004) (lf 8707908158857985982556) (lf 9002839869819446395028)) (node (lf 134155184283858) (lf 98415820865550) (lf 134155184283858) (lf 134155184283858)) (node (lf 7315529777) (lf 9445624755439914237964) (lf 7315529777) (lf 7315529777))) (node (node (lf 8117414155484147122316) (lf 878304192388087836) (lf 129753378816036) (lf 8117414155484147122316)) (node (lf 68723570860061) (lf 8264916051025648255006) (lf 68723570860061) (lf 68723570860061)) (node (lf 105180088500219139439820828) (lf 1466448) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 141303956185273) (lf 6493992582353198022670) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 1105927) (lf 70926889590881) (lf 6493974571253223391252) (lf 1105927)) (node (lf 99517413499043) (lf 864793392365174842) (lf 130857722298476) (lf 99517413499043)) (node (lf 9445602264933595545776) (lf 9298122882434240004148) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 59930430971941) (lf 1112518865097424988) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 46732801187861) (lf 3522869) (lf 720660608143589402) (lf 46732801187861)) (node (lf 105015240155279) (lf 1144037459983581280) (lf 1071984262045827140) (lf 105015240155279)) (node (lf 7315529805) (lf 8412724221582542372950) (lf 7315529805) (lf 7315529805)) (node (lf 7315742821) (lf 9445453618654073847820) (lf 7315742821) (lf 7315742821))) (node (node (lf 8043618172539944263818) (lf 3482023) (lf 130852622024736) (lf 8043618172539944263818)) (node (lf 1466519) (lf 9150368772665060474908) (lf 1466519) (lf 1466519)) (node (lf 1108007568553853078) (lf 1044933529773604884) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2007219) (lf 8781641047976964751372) (lf 2007219) (lf 2007219))) (node (node (lf 122608365609119) (lf 1135014318951071772) (lf 990882084149559332) (lf 122608365609119)) (node (lf 139100906021045) (lf 9150395803058917769260) (lf 139100906021045) (lf 139100906021045)) (node (lf 1826911) (lf 98418102501424) (lf 1826911) (lf 1826911)) (node (lf 17114816731) (lf 127552879132686) (lf 17114816731) (lf 17114816731)))) (node (node (node (lf 122891) (lf 141304224751809) (lf 103364025614356) (lf 122891)) (node (lf 11879637157) (lf 1008911878976176192) (lf 8560181059691454447664) (lf 11879637157)) (node (lf 97926681115943859833552900) (lf 9298122885732774887482) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1099008066820260004) (lf 639588117464072204) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 810733705035423890) (lf 3195205) (lf 7305703371390492999706) (lf 810733705035423890)) (node (lf 401455) (lf 1144050657881211000) (lf 1153030364848652358) (lf 401455)) (node (lf 7449731143) (lf 1112479277309526028) (lf 7449731143) (lf 7449731143)) (node (lf 1135037413930401964) (lf 9395896332) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 51129505521685) (lf 3539325) (lf 999887084515262496) (lf 51129505521685)) (node (lf 12416622745) (lf 7379562406379015110684) (lf 12416622745) (lf 12416622745)) (node (lf 66526426865689) (lf 1062947928685772826) (lf 66526426865689) (lf 66526426865689)) (node (lf 8389566565) (lf 666610815545278478) (lf 8389566565) (lf 8389566565))) (node (node (lf 2214846489) (lf 1135014319085289502) (lf 103365904662576) (lf 2214846489)) (node (lf 9298023808194401697948) (lf 8412616112101741101100) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 9371954918371161194702) (lf 990895284127760444) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 139105067180221) (lf 8560136005003482988558) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 113811198697607) (lf 3293453) (lf 8781442893991406600212) (lf 113811198697607)) (node (lf 33538393350181) (lf 1035937878545055816) (lf 8781641067768174051376) (lf 33538393350181)) (node (lf 48933703852103) (lf 9298185939426093072448) (lf 48933703852103) (lf 48933703852103)) (node (lf 9076870067985174806694) (lf 666609715228344332) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 14429708439) (lf 3211609) (lf 84668301574170) (lf 14429708439)) (node (lf 1482805) (lf 7896161310237346398232) (lf 1153042459476590672) (lf 1482805)) (node (lf 5839167571) (lf 1062947927746248716) (lf 5839167571) (lf 5839167571)) (node (lf 9372022478413690945710) (lf 8781442889593360089100) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 121506572230797) (lf 963877532842246168) (lf 1044923081460219936) (lf 121506572230797)) (node (lf 138001528610971) (lf 9371900838335818137628) (lf 138001528610971) (lf 138001528610971)) (node (lf 14967070931) (lf 16577232932) (lf 14967070931) (lf 14967070931)) (node (lf 991351) (lf 8559982882616152113166) (lf 991351) (lf 991351))) (node (node (lf 123705863954585) (lf 1116987274916986924) (lf 127555966140476) (lf 123705863954585)) (node (lf 12819325103) (lf 9371954890327439704108) (lf 12819325103) (lf 12819325103)) (node (lf 70925010329633) (lf 130853897093188) (lf 70925010329633) (lf 70925010329633)) (node (lf 9335178535360133824700) (lf 78071231807502) (lf 9335178535360133824700) (lf 9335178535360133824700))))) (node (node (node (node (lf 1335435) (lf 2105473) (lf 5903651739295679725588) (lf 1335435)) (node (lf 29140078338083) (lf 864790093830291508) (lf 17180917840) (lf 29140078338083)) (node (lf 106115691323553) (lf 9150422829054728552500) (lf 106115691323553) (lf 106115691323553)) (node (lf 1153045214564941984) (lf 135805658841168) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 1812111379) (lf 3227941) (lf 1044916484390453268) (lf 1812111379)) (node (lf 846773498580074636) (lf 1026938372113596502) (lf 127550328799300) (lf 846773498580074636)) (node (lf 1695939) (lf 9372081006510169096264) (lf 1695939) (lf 1695939)) (node (lf 15638241481) (lf 9445426597056309575692) (lf 15638241481) (lf 15638241481))) (node (node (lf 32437673631771) (lf 3457381) (lf 8117306070738196004896) (lf 32437673631771)) (node (lf 466967) (lf 7822194192156302082076) (lf 9445795942803289505896) (lf 466967)) (node (lf 1098999269653364884) (lf 1112479277846396948) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 8657707057) (lf 1044912086343876620) (lf 8657707057) (lf 8657707057))) (node (node (lf 52229017165851) (lf 900827138327379996) (lf 7305703376888051138596) (lf 52229017165851)) (node (lf 35738221912093) (lf 8264979101420431556638) (lf 35738221912093) (lf 35738221912093)) (node (lf 123709890978005) (lf 16577708126) (lf 123709890978005) (lf 123709890978005)) (node (lf 1121531563521933496) (lf 738668410120208398) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 1237127) (lf 70926889394241) (lf 720657310145576980) (lf 1237127)) (node (lf 125906229502117) (lf 963877535123947578) (lf 891809487940780080) (lf 125906229502117)) (node (lf 9445602263833815416992) (lf 7822284280641524072506) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 107598678076773038304280612) (lf 1153057309057876060) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 83418980840614172431630340) (lf 3359035) (lf 6493992588950267789338) (lf 83418980840614172431630340)) (node (lf 131404458745999) (lf 1117018061242564708) (lf 108857557385286) (lf 131404458745999)) (node (lf 5167947789) (lf 8486529217773582450784) (lf 5167947789) (lf 5167947789)) (node (lf 68726792478765) (lf 738667309266403340) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 18143888236565) (lf 3424633) (lf 792721500716531744) (lf 18143888236565)) (node (lf 1368215) (lf 7379508363183486566428) (lf 1368215) (lf 1368215)) (node (lf 66526426882133) (lf 806234503587856410) (lf 66526426882133) (lf 66526426882133)) (node (lf 2056419) (lf 8707908114877520871436) (lf 2056419) (lf 2056419))) (node (node (lf 122606218076303) (lf 878300893987373086) (lf 999889283538616356) (lf 122606218076303)) (node (lf 106115557138605) (lf 7822257251347178405932) (lf 106115557138605) (lf 106115557138605)) (node (lf 69825364418591) (lf 990890336124108848) (lf 69825364418591) (lf 69825364418591)) (node (lf 9372081034554964132026) (lf 792711604306575374) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 1269899) (lf 1157564759124410560) (lf 127553281785876) (lf 1269899)) (node (lf 1908903) (lf 1035935129564659776) (lf 999895880608383024) (lf 1908903)) (node (lf 98530627489893313900199942) (lf 7822320312737077985344) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108203214782563847118798886) (lf 8117206980551277395980) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 954862087519273109) (lf 3342661) (lf 8191147086930162090010) (lf 954862087519273109)) (node (lf 532529) (lf 8264843990133075312664) (lf 8781695123058330501190) (lf 532529)) (node (lf 7449731087) (lf 1112485874379390988) (lf 7449731087) (lf 7449731087)) (node (lf 7449960551) (lf 127552744914956) (lf 7449960551) (lf 7449960551))) (node (node (lf 33537050976269) (lf 3441023) (lf 891800692518862880) (lf 33537050976269)) (node (lf 16711688377) (lf 9298023790048298139676) (lf 16711688377) (lf 16711688377)) (node (lf 103972048137830297584173128) (lf 16577200160) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 7852564533) (lf 8707529813608332689422) (lf 7852564533) (lf 7852564533))) (node (node (lf 6509830175) (lf 878300894926897196) (lf 11811881008) (lf 6509830175)) (node (lf 4362592315) (lf 8265096202707324796972) (lf 4362592315) (lf 4362592315)) (node (lf 9371954918370892693662) (lf 1071960077420576828) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 141304224719037) (lf 78070694838286) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 927837190347636870) (lf 3457297) (lf 81369766592532) (lf 927837190347636870)) (node (lf 59927477755949) (lf 1144024269602144328) (lf 8781695110963702595632) (lf 59927477755949)) (node (lf 57729796874309) (lf 8265096218100487585864) (lf 57729796874309) (lf 57729796874309)) (node (lf 57731273498697) (lf 8559955859918876213260) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 48930482233365) (lf 3195229) (lf 1062934181703188506) (lf 48930482233365)) (node (lf 93091568025198314593337380) (lf 8265105198911463276568) (lf 1153043558988234832) (lf 93091568025198314593337380)) (node (lf 14698602707) (lf 1153019920293822476) (lf 14698602707) (lf 14698602707)) (node (lf 7449976881) (lf 8707709956493916209164) (lf 7449976881) (lf 7449976881))) (node (node (lf 121506840682645) (lf 1026927927625547800) (lf 8707854082677108604960) (lf 121506840682645)) (node (lf 1126003273486450842) (lf 9150593952646429409308) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 16846119067) (lf 98417297096740) (lf 16846119067) (lf 16846119067)) (node (lf 2040055) (lf 87970459942926) (lf 2040055) (lf 2040055))) (node (node (lf 123708011454621) (lf 878300895061114926) (lf 13288128580) (lf 123708011454621)) (node (lf 17114325167) (lf 9150620983040286703660) (lf 17114325167) (lf 17114325167)) (node (lf 70925010313297) (lf 108863664357446) (lf 70925010313297) (lf 70925010313297)) (node (lf 115457138711704186634616894) (lf 1062927584633421838) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))))) (node (node (node (node (node (lf 286725) (lf 141304358887647) (lf 1044913185855569934) (lf 286725)) (node (lf 1008911880453079196) (lf 954870335063883822) (lf 15570108484) (lf 1008911880453079196)) (node (lf 70922862567457) (lf 8265042160611307880494) (lf 70922862567457) (lf 70922862567457)) (node (lf 70925010214945) (lf 1071965574978715718) (lf 70925010214945) (lf 70925010214945))) (node (node (lf 5435940877) (lf 3326229) (lf 891794095985967124) (lf 5435940877)) (node (lf 59927477723149) (lf 1026937272601968724) (lf 1062952873400762428) (lf 59927477723149)) (node (lf 745549) (lf 9371900862525073948744) (lf 745549) (lf 745549)) (node (lf 7047258185) (lf 6051225687487578062860) (lf 7047258185) (lf 7047258185))) (node (node (lf 10330573028833030774806) (lf 3162463) (lf 8560280126788628873242) (lf 10330573028833030774806)) (node (lf 103915996881045) (lf 7895918118056491204636) (lf 1153052355081388112) (lf 103915996881045)) (node (lf 51133264076869) (lf 806241099852414990) (lf 51133264076869) (lf 51133264076869)) (node (lf 8657952817) (lf 999876089398984716) (lf 8657952817) (lf 8657952817))) (node (node (lf 121506572181645) (lf 878288799225069596) (lf 8781713116566119088160) (lf 121506572181645)) (node (lf 35738222026781) (lf 9298194926834138529820) (lf 35738222026781) (lf 35738222026781)) (node (lf 53332555767885) (lf 1062947929356861476) (lf 53332555767885) (lf 53332555767885)) (node (lf 66528306077785) (lf 720654011610693646) (lf 66528306077785) (lf 66528306077785)))) (node (node (node (lf 873787397950750854) (lf 8658083961) (lf 693635711844433940) (lf 873787397950750854)) (node (lf 10773348923200854310916) (lf 1008913530995081268) (lf 122060555403356) (lf 10773348923200854310916)) (node (lf 106115557105825) (lf 8412580087702768582708) (lf 106115557105825) (lf 106115557105825)) (node (lf 15369789603) (lf 135804584968280) (lf 15369789603) (lf 15369789603))) (node (node (lf 14161207443) (lf 3457327) (lf 9445723839029763080212) (lf 14161207443)) (node (lf 8707709976289488437388) (lf 1026943869671735392) (lf 129749620555844) (lf 8707709976289488437388)) (node (lf 1925315) (lf 9371909876321398472788) (lf 1925315) (lf 1925315)) (node (lf 13355992209000642732130) (lf 720652910756888588) (lf 13355992209000642732130) (lf 13355992209000642732130))) (node (node (lf 102815008792731) (lf 3309929) (lf 108862389141536) (lf 102815008792731)) (node (lf 1515699) (lf 9150359765465805717532) (lf 1515699) (lf 1515699)) (node (lf 103367511432038939215151126) (lf 891811142442729492) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1007733) (lf 999876089399148556) (lf 1007733) (lf 1007733))) (node (node (lf 88521357615247) (lf 1008913529384468508) (lf 8560081973902582349860) (lf 88521357615247)) (node (lf 68723570745373) (lf 8412679154799943008286) (lf 68723570745373) (lf 68723570745373)) (node (lf 139103053717661) (lf 15973376110) (lf 139103053717661) (lf 139103053717661)) (node (lf 8523833451) (lf 103363622961166) (lf 8523833451) (lf 8523833451)))) (node (node (node (lf 13355835527) (lf 141304359002361) (lf 6493992585651732906004) (lf 13355835527)) (node (lf 1433767) (lf 1116999922454822970) (lf 1044931877553078320) (lf 1433767)) (node (lf 1728707) (lf 9298023806540972556346) (lf 1728707) (lf 1728707)) (node (lf 130307766132901) (lf 5460875833932270125068) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 99516339626131) (lf 3350935) (lf 103364428267546) (lf 99516339626131)) (node (lf 8781505959783715618958) (lf 1144039662764933220) (lf 1071965570347958342) (lf 8781505959783715618958)) (node (lf 14832738445) (lf 9372081023002843512934) (lf 14832738445) (lf 14832738445)) (node (lf 110016824868412175078228012) (lf 8560027917512914272268) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 33537051025429) (lf 3187075) (lf 8707655924293503942688) (lf 33537051025429)) (node (lf 3825639449) (lf 7822257242551085383708) (lf 3825639449) (lf 3825639449)) (node (lf 66526426882121) (lf 1112492472388780058) (lf 66526426882121) (lf 66526426882121)) (node (lf 1728691) (lf 5682263785514463297550) (lf 1728691) (lf 1728691))) (node (node (lf 8191210140627843104918) (lf 954870333990141982) (lf 1044925280483475492) (lf 8191210140627843104918)) (node (lf 139101174472861) (lf 8265006130714777223212) (lf 139101174472861) (lf 139101174472861)) (node (lf 123710025195679) (lf 1062947930162167856) (lf 123710025195679) (lf 123710025195679)) (node (lf 68726792364093) (lf 8191147080333092323342) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 112160656171146) (lf 3318163) (lf 7305703368091958116372) (lf 112160656171146)) (node (lf 1908901) (lf 1144019867797536832) (lf 999895880608448560) (lf 1908901)) (node (lf 8486430125394151096454) (lf 9298113881832055013440) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 128108608413863) (lf 9445372553860781031436) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 10268893331) (lf 3162443) (lf 846761396904886298) (lf 10268893331)) (node (lf 105564995961004) (lf 6862999526919656341528) (lf 129749620555856) (lf 105564995961004)) (node (lf 14966972559) (lf 1112497969007476748) (lf 14966972559) (lf 14966972559)) (node (lf 69826438291503) (lf 7305703363693911605260) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 88521223397517) (lf 878288798956634136) (lf 999887084515360800) (lf 88521223397517)) (node (lf 67624059232283) (lf 9150485866255372320796) (lf 67624059232283) (lf 67624059232283)) (node (lf 6376104027) (lf 98417028759584) (lf 6376104027) (lf 6376104027)) (node (lf 16980549861) (lf 84671925010446) (lf 16980549861) (lf 16980549861))) (node (node (lf 6509830169) (lf 954857688331354156) (lf 130853695766576) (lf 6509830169)) (node (lf 4228341791) (lf 9371900847131911159852) (lf 4228341791) (lf 4228341791)) (node (lf 70925010329693) (lf 12013207620) (lf 70925010329693) (lf 70925010329693)) (node (lf 139104664527037) (lf 1062927584633323534) (lf 139104664527037) (lf 139104664527037))))) (node (node (node (node (lf 548883) (lf 140204578824383) (lf 8560280120191559106574) (lf 548883)) (node (lf 2617548835) (lf 1026927929101942830) (lf 13288210502) (lf 2617548835)) (node (lf 96718788228421268288241696) (lf 9298167915131978907694) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 106390194929469984315408416) (lf 135804450734160) (lf 106390194929469984315408416) (lf 106390194929469984315408416))) (node (node (lf 3288604685) (lf 3490073) (lf 990873288056635412) (lf 3288604685)) (node (lf 103915728511117) (lf 1117009265149542484) (lf 108857020432452) (lf 103915728511117)) (node (lf 876555) (lf 8412724213885960978504) (lf 876555) (lf 876555)) (node (lf 128108608659657) (lf 693631312992616460) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 10805780631) (lf 3318163) (lf 9445777885523826507802) (lf 10805780631)) (node (lf 6936804533563976614036) (lf 9297870667660967264284) (lf 1062977062656868440) (lf 6936804533563976614036)) (node (lf 102762974726248130400632852) (lf 135799216046094) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7315726385) (lf 891789697402585100) (lf 7315726385) (lf 7315726385))) (node (node (lf 8117288054694580748428) (lf 810733704162213916) (lf 11006574628) (lf 8117288054694580748428)) (node (lf 68723570860085) (lf 6862963501421172195358) (lf 68723570860085) (lf 68723570860085)) (node (lf 68725987057693) (lf 12617932860) (lf 68725987057693) (lf 68725987057693)) (node (lf 113643749955258445950812216) (lf 8781370833098833657870) (lf 113643749955258445950812216) (lf 113643749955258445950812216)))) (node (node (node (lf 2483200005) (lf 8658083905) (lf 8781343814799604269076) (lf 2483200005)) (node (lf 11611185315) (lf 1116999922052169780) (lf 127558247841886) (lf 11611185315)) (node (lf 141300197695649) (lf 8265096207105371308084) (lf 141300197695649) (lf 141300197695649)) (node (lf 8634112179769926238370) (lf 135805658841176) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 29139004497941) (lf 3424565) (lf 87971265249306) (lf 29139004497941)) (node (lf 91277957943850287122137102) (lf 1117015865977405536) (lf 1153042459476590660) (lf 91277957943850287122137102)) (node (lf 8634058124478226382986) (lf 9298167936022699835476) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 16040943843) (lf 8560009903114404757516) (lf 16040943843) (lf 16040943843))) (node (node (lf 120407194820755) (lf 3285391) (lf 122056528871456) (lf 120407194820755)) (node (lf 2023609) (lf 7822203199355556839452) (lf 2023609) (lf 2023609)) (node (lf 1108007568553951430) (lf 135799618863124) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2056437) (lf 8191345237617185357836) (lf 2056437) (lf 2056437))) (node (node (lf 122606352326807) (lf 1116978478823964700) (lf 8707709969688055742500) (lf 122606352326807)) (node (lf 139101174472891) (lf 7084360466799689891884) (lf 139101174472891) (lf 139101174472891)) (node (lf 9298167940976811278492) (lf 135801497747504) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 16980599003) (lf 9530179598) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 1646745) (lf 141304358969537) (lf 8707601874500905631764) (lf 1646745)) (node (lf 15503515811) (lf 900827140743299136) (lf 891809489148756016) (lf 15503515811)) (node (lf 97926090784102505085681668) (lf 8265096210403906191418) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9003074085041039229092) (lf 78074720927756) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 117108525703317) (lf 3522881) (lf 130852219371546) (lf 117108525703317)) (node (lf 3288719405) (lf 1135043454868357240) (lf 1044943972181147718) (lf 3288719405)) (node (lf 7449747535) (lf 806229005090111500) (lf 7449747535) (lf 7449747535)) (node (lf 1135037413930598604) (lf 103363488743436) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 51131384569883) (lf 3416479) (lf 87966299488288) (lf 51131384569883)) (node (lf 8120639513) (lf 9150422815860589019164) (lf 8120639513) (lf 8120639513)) (node (lf 53332287332377) (lf 135800021516314) (lf 53332287332377) (lf 53332287332377)) (node (lf 8121131109) (lf 6493920524759159963662) (lf 8121131109) (lf 8121131109))) (node (node (lf 1318945) (lf 1026927928028200990) (lf 8707863092075386617892) (lf 1318945)) (node (lf 139100905906333) (lf 7822320301741961707564) (lf 139100905906333) (lf 139100905906333)) (node (lf 122610245099679) (lf 135802303053884) (lf 122610245099679) (lf 122610245099679)) (node (lf 141304224768221) (lf 846754799835119630) (lf 141304224768221) (lf 141304224768221)))) (node (node (node (lf 2080497671) (lf 3178765) (lf 8191147083631627206676) (lf 2080497671)) (node (lf 1908921) (lf 1008916280780783688) (lf 8191345257408394657840) (lf 1908921)) (node (lf 44535120453701) (lf 9150593972437638709312) (lf 44535120453701) (lf 44535120453701)) (node (lf 9076870068535266394278) (lf 81373255860236) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 10671546515) (lf 3342667) (lf 891797393983979546) (lf 10671546515)) (node (lf 1532083) (lf 7084387477402337886232) (lf 1044956066809086032) (lf 1532083)) (node (lf 6510223433) (lf 135799081992204) (lf 6510223433) (lf 6510223433)) (node (lf 1076488969238724782) (lf 8191147079233580695564) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 103914386186389) (lf 878304192119652376) (lf 1153009474127659040) (lf 103914386186389)) (node (lf 11585104751532957909018) (lf 8412670146501176623132) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 14832853203) (lf 1112511164489383968) (lf 14832853203) (lf 14832853203)) (node (lf 16443547829) (lf 693632413309550606) (lf 16443547829) (lf 16443547829))) (node (node (lf 106113677910173) (lf 1026915282369413164) (lf 12617187388) (lf 106113677910173)) (node (lf 12953575599) (lf 8412724198492798189612) (lf 12953575599) (lf 12953575599)) (node (lf 53332690018337) (lf 127555362160708) (lf 53332690018337) (lf 53332690018337)) (node (lf 9445872513900345131196) (lf 891790797451083790) (lf 9445872513900345131196) (lf 9445872513900345131196))))) (node (node (node (node (lf 1335431) (lf 9445881521099733975230) (lf 9445777878926756741134) (lf 1335431)) (node (lf 15235080355) (lf 1135014320159031342) (lf 15570108496) (lf 15235080355)) (node (lf 106115691421873) (lf 7896044232040197341236) (lf 106115691421873) (lf 106115691421873)) (node (lf 141302345474209) (lf 135805256138832) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 1225023082331226124) (lf 3244315) (lf 1071938082557263892) (lf 1225023082331226124)) (node (lf 130304812884133) (lf 1144030866671910996) (lf 5906235460) (lf 130304812884133)) (node (lf 1794253) (lf 9150611991234194735176) (lf 1794253) (lf 1794253)) (node (lf 15638257865) (lf 8191048000041778364428) (lf 15638257865) (lf 15638257865))) (node (node (lf 12416458905) (lf 3539297) (lf 6493992592248802672672) (lf 12416458905)) (node (lf 9002857884217955877012) (lf 6862963500321660567580) (lf 9445777921807710224476) (lf 9002857884217955877012)) (node (lf 120960574963860) (lf 1071955127135223822) (lf 120960574963860) (lf 120960574963860)) (node (lf 8657903697) (lf 76971720179724) (lf 8657903697) (lf 8657903697))) (node (node (lf 8117414157133615890572) (lf 864776899690758172) (lf 130852890460196) (lf 8117414157133615890572)) (node (lf 35738221977645) (lf 9371720695450234617886) (lf 35738221977645) (lf 35738221977645)) (node (lf 105181121531399715726917660) (lf 2023504) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 1153058410315284712) (lf 6936714440123032567822) (lf 1153058410315284712) (lf 1153058410315284712)))) (node (node (node (lf 4764852231) (lf 70926889590849) (lf 6936696429023057936404) (lf 4764852231)) (node (lf 12148121765) (lf 878307492936286266) (lf 140753327095916) (lf 12148121765)) (node (lf 9445602264933595545760) (lf 8412724202890844700724) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 57731139018789) (lf 1071977669606621276) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 83417800140907063963435012) (lf 3359031) (lf 8117288053041151606810) (lf 83417800140907063963435012)) (node (lf 131404458762415) (lf 1144037463741677664) (lf 1153049056546455620) (lf 131404458762415)) (node (lf 5436448781) (lf 9150593984532266614870) (lf 5436448781) (lf 5436448781)) (node (lf 8389501035) (lf 90169349013516) (lf 8389501035) (lf 8389501035))) (node (node (lf 8043618171440365453450) (lf 3252619) (lf 140748226822176) (lf 8043618171440365453450)) (node (lf 1564839) (lf 9297942725255005323292) (lf 1564839) (lf 1564839)) (node (lf 9076798001593970114710) (lf 1062947928283119636) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056439) (lf 9445723834631716569100) (lf 2056439) (lf 2056439))) (node (node (lf 87421577519247) (lf 1144021518205829148) (lf 891802891542118436) (lf 87421577519247)) (node (lf 103916399599773) (lf 9297969755648862617644) (lf 103916399599773) (lf 103916399599773)) (node (lf 69825498701911) (lf 135801497845808) (lf 69825498701911) (lf 69825498701911)) (node (lf 17114816699) (lf 129751902421006) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 221195) (lf 141304224555201) (lf 9932767252) (lf 221195)) (node (lf 1368229) (lf 1008913531800387648) (lf 8781541988576371720240) (lf 1368229)) (node (lf 1630279) (lf 9298167921729048674362) (lf 1630279) (lf 1630279)) (node (lf 1099008067021611172) (lf 7305550241306580729868) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 954848893111279762) (lf 3227973) (lf 792718202181648410) (lf 954848893111279762)) (node (lf 4362477613) (lf 1144052853146370172) (lf 9445723866517553774662) (lf 4362477613)) (node (lf 5302181903) (lf 12013633548) (lf 5302181903) (lf 5302181903)) (node (lf 9298226494919463764140) (lf 9395961868) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 33537319477261) (lf 3359103) (lf 1044923081460056096) (lf 33537319477261)) (node (lf 16711622837) (lf 7822284264148849655836) (lf 16711622837) (lf 16711622837)) (node (lf 66526963769417) (lf 1071955127940530202) (lf 66526963769417) (lf 66526963769417)) (node (lf 8389566549) (lf 666610816082149390) (lf 8389566549) (lf 8389566549))) (node (node (lf 35736342749209) (lf 1144001176099864606) (lf 11811717168) (lf 35736342749209)) (node (lf 9298023808194401632412) (lf 8486403088396713525292) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 8265145767599913156766) (lf 1112510066856788028) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 139105067049149) (lf 8781496933888400261134) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 113811198828687) (lf 3326221) (lf 9445525680646158417940) (lf 113811198828687)) (node (lf 26941055082509) (lf 1117002668079775816) (lf 8560289146082511536176) (lf 26941055082509)) (node (lf 57729796874311) (lf 9298276011418640646208) (lf 57729796874311) (lf 57729796874311)) (node (lf 1908841) (lf 666609716033650700) (lf 1908841) (lf 1908841))) (node (node (lf 14429642887) (lf 3227993) (lf 990876586591518746) (lf 14429642887)) (node (lf 33538930286629) (lf 8265096191712208519192) (lf 1044957166320730192) (lf 33538930286629)) (node (lf 14430150867) (lf 1112518859728715788) (lf 14430150867) (lf 14430150867)) (node (lf 7449976937) (lf 846753700323491852) (lf 7449976937) (lf 7449976937))) (node (node (lf 121508719730843) (lf 1008889888743620632) (lf 1062937480238137376) (lf 121508719730843)) (node (lf 855787295844221082) (lf 8265105201110486532124) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 16846151899) (lf 806241101328810020) (lf 16846151899) (lf 16846151899)) (node (lf 1040503) (lf 8707556835206096961550) (lf 1040503) (lf 1040503))) (node (node (lf 123708011454623) (lf 1116999921515298860) (lf 129754989428796) (lf 123708011454623)) (node (lf 12819325087) (lf 8486529189186280128556) (lf 12819325087) (lf 12819325087)) (node (lf 53332555800657) (lf 135805658841156) (lf 53332555800657) (lf 53332555800657)) (node (lf 9445872510601273245884) (lf 990869989521752078) (lf 9445872510601273245884) (lf 9445872510601273245884))))) (node (node (node (node (lf 1597579) (lf 70927023841401) (lf 84672327663636) (lf 1597579)) (node (lf 55528894275619) (lf 878307492533633076) (lf 14764703832) (lf 55528894275619)) (node (lf 141300197744817) (lf 9297996781644673400884) (lf 141300197744817) (lf 141300197744817)) (node (lf 140752589668512) (lf 140749501890640) (lf 140752589668512) (lf 140752589668512))) (node (node (lf 10134659219) (lf 3260709) (lf 1153002877057957908) (lf 10134659219)) (node (lf 1062952877965025444) (lf 1026938375871692886) (lf 129749620490308) (lf 1062952877965025444)) (node (lf 1794255) (lf 8265105231896812109908) (lf 1794255) (lf 1794255)) (node (lf 16712016073) (lf 6051252709085342334988) (lf 16712016073) (lf 16712016073))) (node (node (lf 85232590831888008332066826) (lf 3539301) (lf 8707601881097975398432) (lf 85232590831888008332066826)) (node (lf 516135) (lf 7895981168451274506268) (lf 516135) (lf 516135)) (node (lf 134155184283796) (lf 12013699092) (lf 134155184283796) (lf 134155184283796)) (node (lf 13577380159482921549904) (lf 1062926485121794060) (lf 13577380159482921549904) (lf 13577380159482921549904))) (node (node (lf 52229017165839) (lf 954848892238331932) (lf 792723699739787300) (lf 52229017165839)) (node (lf 68723839311917) (lf 9298023791147809767454) (lf 68723839311917) (lf 68723839311917)) (node (lf 121510733455517) (lf 15570722920) (lf 121510733455517) (lf 121510733455517)) (node (lf 1153058410315186360) (lf 8117306060842591354894) (lf 1153058410315186360) (lf 1153058410315186360)))) (node (node (node (lf 1368199) (lf 8658034785) (lf 8117288049742616723476) (lf 1368199)) (node (lf 1026919682631049378) (lf 1008913531397734458) (lf 96762392510512) (lf 1026919682631049378)) (node (lf 1597507) (lf 7896071256936496496698) (lf 1597507) (lf 1597507)) (node (lf 130307766132963) (lf 1112516666208354398) (lf 130307766132963) (lf 130307766132963))) (node (node (lf 83418980840616371454885892) (lf 3391803) (lf 738675006653104154) (lf 83418980840616371454885892)) (node (lf 855780697969049742) (lf 1117018065000661092) (lf 990900775847329862) (lf 855780697969049742)) (node (lf 7315628109) (lf 9150612004428334268512) (lf 7315628109) (lf 7315628109)) (node (lf 8389501029) (lf 738667310071709708) (lf 8389501029) (lf 8389501029))) (node (node (lf 18143888236557) (lf 3449251) (lf 792721501253402656) (lf 18143888236557)) (node (lf 2023591) (lf 7822230220953321111580) (lf 2023591) (lf 2023591)) (node (lf 48934106603545) (lf 16577151002) (lf 48934106603545) (lf 48934106603545)) (node (lf 2056403) (lf 8781695091172493295628) (lf 2056403) (lf 2056403))) (node (node (lf 122606218043535) (lf 837756401438113822) (lf 1044925280483409956) (lf 122606218043535)) (node (lf 106115557138589) (lf 8264979109117012951084) (lf 106115557138589) (lf 106115557138589)) (node (lf 105785658228184424664186958) (lf 1112510066051481648) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 2072701) (lf 7305703364793423233038) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1155085) (lf 1157564759124213952) (lf 129752305074196) (lf 1155085)) (node (lf 12416589989) (lf 1116998270033264704) (lf 1044931877553176624) (lf 12416589989)) (node (lf 98531217785703672605851654) (lf 8265042170506912530496) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407277777123) (lf 8190993956846249820172) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1237015) (lf 3162439) (lf 8560081968405024210970) (lf 1237015)) (node (lf 11879702701) (lf 6641602569237720039448) (lf 9445777909713082318918) (lf 11879702701)) (node (lf 14966972615) (lf 846775145632071692) (lf 14966972615) (lf 14966972615)) (node (lf 8523735147) (lf 129751768203276) (lf 8523735147) (lf 8523735147))) (node (node (lf 51129237020685) (lf 3473791) (lf 891800693055733792) (lf 51129237020685)) (node (lf 1515673) (lf 7822320292945868685340) (lf 1515673) (lf 1515673)) (node (lf 103971162662587912732344344) (lf 1112485875721568288) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 16980582645) (lf 8781316789903305113614) (lf 16980582645) (lf 16980582645))) (node (node (lf 2214830105) (lf 878304193461829676) (lf 120958090969136) (lf 2214830105)) (node (lf 4362592303) (lf 8412670155297269645356) (lf 4362592303) (lf 4362592303)) (node (lf 9371950412022486253726) (lf 1112519962461585468) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 141304224653533) (lf 78071231709198) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 927837191354310794) (lf 3178773) (lf 990873288056537108) (lf 927837191354310794)) (node (lf 59926672416781) (lf 963886881576763476) (lf 8781713125362212110384) (lf 59926672416781)) (node (lf 57730333745221) (lf 8412670170690432434248) (lf 57730333745221) (lf 57730333745221)) (node (lf 8121032807) (lf 8707529812508821061644) (lf 8121032807) (lf 8121032807))) (node (node (lf 10330428900450345598996) (lf 3244381) (lf 1071941381092147226) (lf 10330428900450345598996)) (node (lf 93091568025198314593337364) (lf 8412679151501408124952) (lf 1062977062656868432) (lf 93091568025198314593337364)) (node (lf 14430134419) (lf 1153057303689166860) (lf 14430134419) (lf 14430134419)) (node (lf 8657952873) (lf 9445579719443640451084) (lf 8657952873) (lf 8657952873))) (node (node (lf 103914654638221) (lf 1035935126880305176) (lf 9445723845626832846880) (lf 103914654638221)) (node (lf 1126004372998078618) (lf 9298167905236374257692) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9224371956933029675162) (lf 98417297195044) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2089207) (lf 6493974567954688507918) (lf 2089207) (lf 2089207))) (node (node (lf 123708011454617) (lf 837765197531136046) (lf 655428) (lf 123708011454617)) (node (lf 17114325151) (lf 9298194935630231552044) (lf 17114325151) (lf 17114325151)) (node (lf 53332555735073) (lf 135802974306374) (lf 53332555735073) (lf 53332555735073)) (node (lf 115457138711701987074490430) (lf 1071934784022380558) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))))) (node (node (node (node (node (lf 155655) (lf 141304358887615) (lf 1062927584633487374) (lf 155655)) (node (lf 1008911880453079192) (lf 963877534318641198) (lf 15838576708) (lf 1008911880453079192)) (node (lf 70922862469153) (lf 8412616113201252728878) (lf 70922862469153) (lf 70922862469153)) (node (lf 106390194929471084095537232) (lf 12013207632) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 3288604687) (lf 3375385) (lf 8560181044298291658772) (lf 3288604687)) (node (lf 103915728511141) (lf 1026937276360065108) (lf 1153024867290349628) (lf 103915728511141)) (node (lf 876621) (lf 8412679177889687191624) (lf 876621) (lf 876621)) (node (lf 66527500738633) (lf 84671790792716) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 10330573028833030774804) (lf 3211615) (lf 8707854079378573721626) (lf 10330573028833030774804)) (node (lf 134702859460773) (lf 8264852999531353325596) (lf 999920069864292440) (lf 134702859460773)) (node (lf 51133264076821) (lf 1112485874513608718) (lf 51133264076821) (lf 51133264076821)) (node (lf 7449747505) (lf 1044912086343778316) (lf 7449747505) (lf 7449747505))) (node (node (lf 121508719730837) (lf 774704907143184412) (lf 96768029491236) (lf 121508719730837)) (node (lf 68723839311931) (lf 9298275991627431346204) (lf 68723839311931) (lf 68723839311931)) (node (lf 68725987057749) (lf 1071955128611618852) (lf 68725987057749) (lf 68725987057749)) (node (lf 70926621024345) (lf 8117288046444081840142) (lf 70926621024345) (lf 70926621024345)))) (node (node (node (lf 1409392645) (lf 70927023808609) (lf 693635712381304852) (lf 1409392645)) (node (lf 10773348927598900822020) (lf 1026919680415924276) (lf 127558113624156) (lf 10773348927598900822020)) (node (lf 141300197728433) (lf 9150449850652492824628) (lf 141300197728433) (lf 141300197728433)) (node (lf 15772475619) (lf 135805256138840) (lf 15772475619) (lf 15772475619))) (node (node (lf 14161240211) (lf 3522863) (lf 8707908119275567382548) (lf 14161240211)) (node (lf 1433647) (lf 1026943873429831776) (lf 140746079010884) (lf 1433647)) (node (lf 1925339) (lf 8412724220483030745172) (lf 1925339) (lf 1925339)) (node (lf 16040960235) (lf 720652911562194956) (lf 16040960235) (lf 16040960235))) (node (node (lf 120407194837147) (lf 3539307) (lf 10738073632) (lf 120407194837147)) (node (lf 1564857) (lf 9297933718055750565916) (lf 1564857) (lf 1564857)) (node (lf 122609976631495) (lf 98416223453204) (lf 122609976631495) (lf 122609976631495)) (node (lf 958515) (lf 1044912086343942156) (lf 958515) (lf 958515))) (node (node (lf 105014166282395) (lf 1026906486276390940) (lf 8707655926492527198244) (lf 105014166282395)) (node (lf 95509714830349899516968988) (lf 9298167906335885885470) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 9298167940976811344076) (lf 16577839214) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 8523833403) (lf 9530015758) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 13355901063) (lf 141304359002337) (lf 738671707312914452) (lf 13355901063)) (node (lf 1368199) (lf 1135009370007896122) (lf 1062946276330995760) (lf 1368199)) (node (lf 1859779) (lf 7822320309438543102010) (lf 1859779) (lf 1859779)) (node (lf 134705812644005) (lf 5682236762817187397644) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 117108525670547) (lf 3375425) (lf 10335322138) (lf 117108525670547)) (node (lf 1071961176664227982) (lf 1117019164512288870) (lf 1153030364848586822) (lf 1071961176664227982)) (node (lf 15906480269) (lf 9372081032898448162936) (lf 15906480269) (lf 15906480269)) (node (lf 139104127590605) (lf 8707601870102859120652) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 51129237069845) (lf 3219847) (lf 8781442900588476366880) (lf 51129237069845)) (node (lf 8120639541) (lf 8264979100320919928860) (lf 8120639541) (lf 8120639541)) (node (lf 66526426882073) (lf 135800021352474) (lf 66526426882073) (lf 66526426882073)) (node (lf 9224480056518695862450) (lf 5903624714399380570126) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 8191210140627843104910) (lf 963877533244899358) (lf 1062939679261392932) (lf 8191210140627843104910)) (node (lf 103915996946589) (lf 8412580083304722071596) (lf 103915996946589) (lf 103915996946589)) (node (lf 140202833862871) (lf 1071955129416925232) (lf 140202833862871) (lf 140202833862871)) (node (lf 114852675792889672658419772) (lf 8560081961807954444302) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 112161729912970) (lf 3326211) (lf 792714903646765076) (lf 112161729912970)) (node (lf 1515697) (lf 1144021520621748288) (lf 1044931877553242160) (lf 1515697)) (node (lf 8486466154191170060422) (lf 8265105220901695832128) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 131407143526599) (lf 5682263784414951669772) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 10671562903) (lf 3195211) (lf 8117414153830718210074) (lf 10671562903)) (node (lf 434227) (lf 7084360455804573614104) (lf 130849266401360) (lf 434227)) (node (lf 16040714383) (lf 98415686582284) (lf 16040714383) (lf 16040714383)) (node (lf 140203773452463) (lf 792710505600253964) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 103914654638235) (lf 878296495538143256) (lf 1044923081460154400) (lf 103914654638235)) (node (lf 11584834534455804051482) (lf 9298059818845317169180) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 6241869851) (lf 135800424103968) (lf 6241869851) (lf 6241869851)) (node (lf 16980549845) (lf 6493947546356924235790) (lf 16980549845) (lf 16980549845))) (node (node (lf 53330676293657) (lf 954870334929666092) (lf 140749300564016) (lf 53330676293657)) (node (lf 8523341883) (lf 8265105209906579554348) (lf 8523341883) (lf 8523341883)) (node (lf 53332690051105) (lf 16576610372) (lf 53332690051105) (lf 53332690051105)) (node (lf 139104664395965) (lf 1071934784022282254) (lf 139104664395965) (lf 139104664395965))))) (node (node (node (node (lf 77978150488493595035746308) (lf 140203773386943) (lf 9445723835731228196878) (lf 77978150488493595035746308)) (node (lf 6644080675) (lf 1035935128356700206) (lf 720976) (lf 6644080675)) (node (lf 96718788228421268288176160) (lf 9298194936729743179822) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 141302345490653) (lf 122057803939920) (lf 141302345490653) (lf 141302345490653))) (node (node (lf 5436088333) (lf 3522841) (lf 999880487445594132) (lf 5436088333)) (node (lf 130304812916909) (lf 1117009268907638868) (lf 108857557303364) (lf 130304812916909)) (node (lf 99740291233317385855844362) (lf 9150593976835685220424) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (node (lf 15638257893) (lf 693631313797922828) (lf 15638257893) (lf 15638257893))) (node (node (lf 10805780629) (lf 3342687) (lf 9445795899922336022554) (lf 10805780629)) (node (lf 9002857885867424759972) (lf 9371657643955939688476) (lf 1153049056546455640) (lf 9002857885867424759972)) (node (lf 121510330785941) (lf 98415820800014) (lf 121510330785941) (lf 121510330785941)) (node (lf 8657936465) (lf 891789697939456012) (lf 8657936465) (lf 8657936465))) (node (node (lf 8117414157133615939732) (lf 878300893853155356) (lf 120957285662756) (lf 8117414157133615939732)) (node (lf 33539064438813) (lf 7379472335485979164702) (lf 33539064438813) (lf 33539064438813)) (node (lf 68725718556701) (lf 1466436) (lf 68725718556701) (lf 68725718556701)) (node (lf 113643491687329514818043960) (lf 9445453619753585475598) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 4630683653) (lf 70927023611969) (lf 9445426601454356086804) (lf 4630683653)) (node (lf 12148056227) (lf 1135014320561684532) (lf 129757942218856) (lf 12148056227)) (node (lf 141300197630113) (lf 8412670159695316156468) (lf 141300197630113) (lf 141300197630113)) (node (lf 1876069) (lf 999920075568562268) (lf 1876069) (lf 1876069))) (node (node (lf 46731190542357) (lf 3473717) (lf 6493974574551758274586) (lf 46731190542357)) (node (lf 97318524477583) (lf 1135030260728823904) (lf 1062971565098647620) (lf 97318524477583)) (node (lf 5436448837) (lf 9298185950421209350228) (lf 5436448837) (lf 5436448837)) (node (lf 16846282987) (lf 8707583855704349605900) (lf 16846282987) (lf 16846282987))) (node (node (lf 6862900449933387776138) (lf 3441009) (lf 127554087092256) (lf 6862900449933387776138)) (node (lf 1564851) (lf 8264925057125391384604) (lf 1564851) (lf 1564851)) (node (lf 1108007568553951382) (lf 990890334245060628) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2007267) (lf 8560280119092047478796) (lf 2007267) (lf 2007267))) (node (node (lf 105014166282383) (lf 1116999920441557020) (lf 90165322743844) (lf 105014166282383)) (node (lf 103916399665325) (lf 7896017206044386557996) (lf 103916399665325) (lf 103916399665325)) (node (lf 9298154428528259072156) (lf 891811144321777712) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 16980598971) (lf 120955809267726) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 13423018118) (lf 141304358772929) (lf 9445471637450629873684) (lf 13423018118)) (node (lf 11745419399) (lf 954870336271843392) (lf 8117459201921619902512) (lf 11745419399)) (node (lf 97926681079912863791333380) (lf 8412670162993851039802) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1062977070778040484) (lf 6493893502061884063756) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 117110136316053) (lf 3547567) (lf 140747824168986) (lf 117110136316053)) (node (lf 4362477615) (lf 1135043458626453624) (lf 1062958370959065158) (lf 4362477615)) (node (lf 5436465167) (lf 1112473779751305228) (lf 5436465167) (lf 5436465167)) (node (lf 1135037413930598572) (lf 9395798028) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 18143888187405) (lf 3441021) (lf 87966836359200) (lf 18143888187405)) (node (lf 12953526453) (lf 9297996768450533867548) (lf 12953526453) (lf 12953526453)) (node (lf 66526426865737) (lf 990890334647713818) (lf 66526426865737) (lf 66526426865737)) (node (lf 8121131093) (lf 6936642382528994508814) (lf 8121131093) (lf 8121131093))) (node (node (lf 2214846493) (lf 1035935127282958366) (lf 9445795905419894161444) (lf 2214846493)) (node (lf 7084401006900703232156) (lf 7896107278036934131756) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 140202699612319) (lf 891816092325429308) (lf 140202699612319) (lf 140202699612319)) (node (lf 141304224768189) (lf 846754801177296910) (lf 141304224768189) (lf 141304224768189)))) (node (node (node (lf 3154370575) (lf 3244301) (lf 8560081965106489327636) (lf 3154370575)) (node (lf 1044936280432230564) (lf 1026930675532202056) (lf 8560280138883256778800) (lf 1044936280432230564)) (node (lf 48933166964805) (lf 9298167925027583557696) (lf 48933166964805) (lf 48933166964805)) (node (lf 9076843046387410583718) (lf 6493920523659648335884) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 14429642899) (lf 3391829) (lf 891797394520850458) (lf 14429642899)) (node (lf 1466531) (lf 8412580072309605793816) (lf 1062970465587003472) (lf 1466531)) (node (lf 663625) (lf 1112510063635562508) (lf 663625) (lf 663625)) (node (lf 1144045712696787118) (lf 8560081960708442816524) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 121506572230805) (lf 878307490654584856) (lf 990879885126467616) (lf 121506572230805)) (node (lf 105016045559963) (lf 9150539909450900865052) (lf 105016045559963) (lf 105016045559963)) (node (lf 16846135515) (lf 1112519960582537248) (lf 16846135515) (lf 16846135515)) (node (lf 16443416757) (lf 693632413846421518) (lf 16443416757) (lf 16443416757))) (node (node (lf 123705863954589) (lf 1026927928967725100) (lf 120958896275516) (lf 123705863954589)) (node (lf 12953575583) (lf 9150593961442522431532) (lf 12953575583) (lf 12953575583)) (node (lf 70925010329681) (lf 135805256138820) (lf 70925010329681) (lf 70925010329681)) (node (lf 9445872513900345000124) (lf 8560181040999756775438) (lf 9445872513900345000124) (lf 9445872513900345000124))))) (node (node (node (node (lf 1597575) (lf 9445881518900173848766) (lf 8781713106670514438158) (lf 1597575)) (node (lf 1017911383462019235) (lf 1144021519413788718) (lf 15838576720) (lf 1017911383462019235)) (node (lf 106115691421857) (lf 8264979113515059462196) (lf 106115691421857) (lf 106115691421857)) (node (lf 140752589668572) (lf 129754385449040) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 1225023082331373580) (lf 3277083) (lf 1153002877057892372) (lf 1225023082331373580)) (node (lf 130303739076749) (lf 1008923970718318603) (lf 120952453726276) (lf 130303739076749)) (node (lf 1925325) (lf 9371972920119112007752) (lf 1925325) (lf 1925325)) (node (lf 136904835899593) (lf 8559982881516640485388) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 828750302635278484) (lf 3375461) (lf 738678304382681120) (lf 828750302635278484)) (node (lf 516153) (lf 7084324429206577840156) (lf 9445804943405474496604) (lf 516153)) (node (lf 1098999269653364884) (lf 1112477078823108628) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 8657903665) (lf 990868890010124300) (lf 8657903665) (lf 8657903665))) (node (node (lf 1302559) (lf 878307490923020316) (lf 6936768495413189017636) (lf 1302559)) (node (lf 35738221977629) (lf 7084360459103108497438) (lf 35738221977629) (lf 35738221977629)) (node (lf 105181121517887267174711324) (lf 2023512) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 9445854497302812360888) (lf 738668408778031118) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 4764917767) (lf 8658067553) (lf 720657308803399700) (lf 4764917767)) (node (lf 15369347237) (lf 900827140340645946) (lf 846773491532791856) (lf 15369347237)) (node (lf 9445602264933595480224) (lf 9298167918430513791028) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 59930162274341) (lf 1112519964609069148) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 83418980732527781374738436) (lf 3424567) (lf 8560009910810986151962) (lf 83418980732527781374738436)) (node (lf 131403519221903) (lf 1035953267949748324) (lf 1071986461069115460) (lf 131403519221903)) (node (lf 6241755205) (lf 9150611998930776129622) (lf 6241755205) (lf 6241755205)) (node (lf 68726792478821) (lf 6493992581253686394892) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 8043618172539877081226) (lf 3375481) (lf 792721499911225376) (lf 8043618172539877081226)) (node (lf 1564823) (lf 6862999529118679597084) (lf 1564823) (lf 1564823)) (node (lf 53332287348821) (lf 1112518860265586708) (lf 53332287348821) (lf 53332287348821)) (node (lf 2023651) (lf 8560289126291302236172) (lf 2023651) (lf 2023651))) (node (node (lf 122606218076311) (lf 878296495940796446) (lf 90165859713060) (lf 122606218076311)) (node (lf 139100906021037) (lf 7084387488397454164012) (lf 139100906021037) (lf 139100906021037)) (node (lf 53332690001951) (lf 98418102566960) (lf 53332690001951) (lf 53332690001951)) (node (lf 16846250171) (lf 130851414065166) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1155211) (lf 141303956119745) (lf 9932832788) (lf 1155211)) (node (lf 1450151) (lf 1026926277485690944) (lf 96762929479728) (lf 1450151)) (node (lf 56630687899719) (lf 9298194943326812946490) (lf 56630687899719) (lf 56630687899719)) (node (lf 1892455) (lf 639588118269378572) (lf 1892455) (lf 1892455))) (node (node (lf 954862087250813074) (lf 3260741) (lf 792718202718519322) (lf 954862087250813074)) (node (lf 4362477613) (lf 1144052856904466556) (lf 8781650087062056714310) (lf 4362477613)) (node (lf 7449862223) (lf 16577036300) (lf 7449862223) (lf 7449862223)) (node (lf 1135037413527748780) (lf 120955675049996) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 51129505521677) (lf 3383707) (lf 1062937480237973536) (lf 51129505521677)) (node (lf 1581241) (lf 8265006121918684200988) (lf 1581241) (lf 1581241)) (node (lf 53332287234073) (lf 1112519960179884058) (lf 53332287234073) (lf 53332287234073)) (node (lf 8389566517) (lf 8117234003248553295886) (lf 8389566517) (lf 8389566517))) (node (node (lf 53328528793625) (lf 1144021518340046878) (lf 108863462883376) (lf 53328528793625)) (node (lf 9298023808193998979228) (lf 9150485875051465343020) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 9371954918371161194654) (lf 999902483382517820) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 141304224719085) (lf 9445579720543152078862) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 783713206178758790) (lf 3162383) (lf 8117414150532183326740) (lf 783713206178758790)) (node (lf 59926672416805) (lf 1117002671837872200) (lf 8781650074967428808752) (lf 59926672416805)) (node (lf 57730333745223) (lf 9372062987713613070400) (lf 57730333745223) (lf 57730333745223)) (node (lf 7047274597) (lf 666609716570521612) (lf 7047274597) (lf 7047274597))) (node (node (lf 7895918115861830975622) (lf 3277145) (lf 999883785980477466) (lf 7895918115861830975622)) (node (lf 33538930286613) (lf 9150539907251877609496) (lf 1062971565098647632) (lf 33538930286613)) (node (lf 14698586323) (lf 1071955127001006092) (lf 14698586323) (lf 14698586323)) (node (lf 8657952877) (lf 8117414146134136815628) (lf 8657952877) (lf 8657952877))) (node (node (lf 88521223348365) (lf 1008913529116033048) (lf 8191345248612301635616) (lf 88521223348365)) (node (lf 1126004373065261234) (lf 9371909845535072895004) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 14967070875) (lf 1112485875990003748) (lf 14967070875) (lf 14967070875)) (node (lf 974951) (lf 8781343811501069385742) (lf 974951) (lf 974951))) (node (node (lf 106113677893785) (lf 1135014320024813612) (lf 130854501072956) (lf 106113677893785)) (node (lf 17114325179) (lf 9150611975841031946284) (lf 17114325179) (lf 17114325179)) (node (lf 70925010313305) (lf 108863664291910) (lf 70925010313305) (lf 70925010313305)) (node (lf 2089087) (lf 999877188910710798) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 1335443) (lf 8658083965) (lf 6493947549655459119124) (lf 1335443)) (node (lf 55528894341157) (lf 900827139937992756) (lf 15570108504) (lf 55528894341157)) (node (lf 141300197744801) (lf 7822284277342989189172) (lf 141300197744801) (lf 141300197744801)) (node (lf 140752589652128) (lf 140754065293392) (lf 140752589652128) (lf 140752589652128))) (node (node (lf 10403094675) (lf 3309861) (lf 8560280123490093989908) (lf 10403094675)) (node (lf 1062946280693858444) (lf 1117010368419266646) (lf 130849266335812) (lf 1062946280693858444)) (node (lf 1925327) (lf 8412679184486756958292) (lf 1925327) (lf 1925327)) (node (lf 1117020816129425608) (lf 87970325725196) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 85232590957989897477251082) (lf 3359079) (lf 96767761055776) (lf 85232590957989897477251082)) (node (lf 516119) (lf 8264916049926136627228) (lf 516119) (lf 516119)) (node (lf 1761367) (lf 16577101844) (lf 1761367) (lf 1761367)) (node (lf 13577380159482921549872) (lf 1071933684510752780) (lf 13577380159482921549872) (lf 13577380159482921549872))) (node (node (lf 17044242358287) (lf 954870333855924252) (lf 792723700276658212) (lf 17044242358287)) (node (lf 33538661785629) (lf 8486403080700132130846) (lf 33538661785629) (lf 33538661785629)) (node (lf 139103322218709) (lf 16577790056) (lf 139103322218709) (lf 139103322218709)) (node (lf 2056315) (lf 8560027918612425900046) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1630343) (lf 8658034753) (lf 8560009907512451268628) (lf 1630343)) (node (lf 1368103) (lf 1026922978950807610) (lf 96762929381424) (lf 1368103)) (node (lf 565315) (lf 8265006138411358617658) (lf 565315) (lf 565315)) (node (lf 128108474425509) (lf 1071978769118249054) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 83418980840616371656237060) (lf 3522875) (lf 8707601877799440515098) (lf 83418980840616371656237060)) (node (lf 1071961176731410598) (lf 1135032459752079460) (lf 999907975236288582) (lf 1071961176731410598)) (node (lf 6241755149) (lf 9298185957018279116896) (lf 6241755149) (lf 6241755149)) (node (lf 7315693613) (lf 738667310608580620) (lf 7315693613) (lf 7315693613))) (node (node (lf 33537319477275) (lf 3473785) (lf 8117360113933724549152) (lf 33537319477275)) (node (lf 2023575) (lf 9297969746852769595420) (lf 2023575) (lf 2023575)) (node (lf 53332287348809) (lf 806241100657721370) (lf 53332287348809) (lf 53332287348809)) (node (lf 2056371) (lf 9445777877827245113356) (lf 2056371) (lf 2056371))) (node (node (lf 122608365592719) (lf 878304192522305566) (lf 1062939679261327396) (lf 122608365592719)) (node (lf 139101174472885) (lf 8412553061706957799468) (lf 139101174472885) (lf 139101174472885)) (node (lf 105784551419033653416149022) (lf 999897535378866224) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 70926889492573) (lf 792711605111881742) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 3020136461) (lf 1157564758855778496) (lf 130851816718356) (lf 3020136461)) (node (lf 1450149) (lf 1116999922857476160) (lf 1062946276331094064) (lf 1450149)) (node (lf 127008023060679) (lf 8412616123096857378880) (lf 127008023060679) (lf 127008023060679)) (node (lf 128108608643271) (lf 8559928838321111941132) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 2080579607) (lf 3211591) (lf 8707655920994969059354) (lf 2080579607)) (node (lf 106114751783085) (lf 6862963498122637312024) (lf 120952453791824) (lf 106114751783085)) (node (lf 16040714439) (lf 1112492471449255948) (lf 16040714439) (lf 16040714439)) (node (lf 8523735143) (lf 130851279847436) (lf 8523735143) (lf 8523735143))) (node (node (lf 51131384569877) (lf 3539327) (lf 8560181050895361425440) (lf 51131384569877)) (node (lf 2039993) (lf 8265042150715703230492) (lf 2039993) (lf 2039993)) (node (lf 103972048106303450790821912) (lf 1112492472791433248) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 16712114405) (lf 9445399576558056931342) (lf 16712114405) (lf 16712114405))) (node (node (lf 4362346525) (lf 864785695783780396) (lf 122057602613296) (lf 4362346525)) (node (lf 4362592287) (lf 8486457131592242069548) (lf 4362592287) (lf 4362592287)) (node (lf 1843297) (lf 108863664209988) (lf 1843297) (lf 1843297)) (node (lf 141304224653501) (lf 990869989521653774) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 7600842271574514024582) (lf 3227925) (lf 1044916484390289428) (lf 7600842271574514024582)) (node (lf 33538124849165) (lf 1008922871206674443) (lf 103359999148092) (lf 33538124849165)) (node (lf 57730333810761) (lf 8486457146985404858440) (lf 57730333810761) (lf 57730333810761)) (node (lf 7047274569) (lf 8781316788803793485836) (lf 7047274569) (lf 7047274569))) (node (node (lf 10330573015638421454868) (lf 3277149) (lf 1153006175592775706) (lf 10330573015638421454868)) (node (lf 93091568007182266614972436) (lf 9150548914451132366872) (lf 1071984262045827152) (lf 93091568007182266614972436)) (node (lf 14698569875) (lf 806229005224329230) (lf 14698569875) (lf 14698569875)) (node (lf 7449944145) (lf 891789696731480076) (lf 7449944145) (lf 7449944145))) (node (node (lf 121506840682637) (lf 1116999920173121560) (lf 9445732852826087604256) (lf 121506840682637)) (node (lf 1548349) (lf 9371954881531346681884) (lf 1548349) (lf 1548349)) (node (lf 1810525) (lf 135800692539428) (lf 1810525) (lf 1810525)) (node (lf 2023655) (lf 6936696425724523053070) (lf 2023655) (lf 2023655))) (node (node (lf 864779649745649816) (lf 878304193596047406) (lf 720964) (lf 864779649745649816)) (node (lf 1581121) (lf 9372062976718496792620) (lf 1581121) (lf 1581121)) (node (lf 70925010313249) (lf 990900781685899334) (lf 70925010313249) (lf 70925010313249)) (node (lf 141304358985967) (lf 1152999578523009038) (lf 141304358985967) (lf 141304358985967)))))))
set_option maxRecDepth 524288 in
private def p36944 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x124c24c942f85e20bbc0125171a2e217d43019176a2e34c1c2fe9170a85b3cb42fa8f24a853201442c540fa81e50a42f485f5262150a6a0792f30bc24beaa07c5eb0c0217dc97553b3809e0d7408b492b835606bc1a045db921a24aa2ebc5db093a175a801d2e120060214792481581de14ba1bac77d07ee4eca187c77d102908ce17683af06220c3c1ba8233013e00929efc7a10eea207c37187f8a7330bac065835306214e56176942894cb505402b805914ca3df4a1681a10c1e4502532c0590c261854532814b1f8606849364a6580ae016472781a11dd929869cc939514c220745325395905220d456a4acda7be297441c8acc838f503c0e39395155550b6750814b227d50ae30885ac91db23b4247542987ea0dd2a13c3f108651e663bd8798a84b01649f653758ef64dd23cec77b0f39508e0378fa2a843015c02c8fa31d9602148ec53e1a82a01647be80571d42021489d4955a7c2255228ec81b0a3a4d363bd934ca83f4ed417e541d86c24d32a0dc05b00b20fbc07981c095f7007400d8011094203ac57d436b85d2046c1b5541985d20daaa0bc05b00b227561958327038126f61ed83e1137a22cc4ea495792ae2552a0ac05700b25044a09ce4f011e3efaa08c08101123b9aa07c1c714b950363bd835f0f2d502e2b481a1023950260fd843691a7251c4695407823a4d0443653758d3a4dd2a02c0f3280713d4298495390ea231446d48cd919a233c4a948ad927a22b2a00c0b105f922ee4ab88ba93fb0f6c1ee89fca7ff0fe415e53fd9e9a419c0428e6ea047052c81153fb80b60ecc9c45253a4ba494c2369244a7f3092433753f7919210229fac05f0236399a9f6c3ed27d94fce81b8e73027a408a9f8c63d0e8d4ebe3bd93aea7df0f3436853af86be4eba9dcd3b905f94fb612282e105794fae3bd86990f2d2b46568882b15554ea61fd86ec95674ea441f883d14a51476559851ca7a720f49e953e9819e16a29e6c7730e9e14943c788f1a7c223c2559d3cd15654f6e0af8e9291670fdc9ed486b90d622ca17ec2e705f94f9e3be87a910214f9641f8994a79f016c02b81fb077a062a081d3cf02054f8e17583bf069e1da418853e192ae24da9efc831107e29829eec05b00b2172c0e153db80b64f6617687b506f92ace532884115654f5e465893b927a24ea9eac7650fdd4f4e4128ab2914701bc45153d1820a4f3e4348940862b0bac18a53cd904e20a452953c380b60bb49e153cb85d60d3c18853c9873e0e244c853c7915624e20e3c1c7155e20d452941c79066210453041c383860cdc0e353c5828e3a0a9d1c3fd27454086810814b20ed45e643588cca20b4414797813d22f1222e49e888aa7870fac1ba53a380b6016407993a2a78302ac08053bf8ef61d8c1aa8796a7734ee408053bd929a22229ddc4a9093206042d453b9915622229dbc6230cdd4ed646488ab929a22aa9d9c7b51029247e4ab891ea763222c49e88caa75f1d743cb4931926624c280dc15720354eb639f8340a7571db418953a994ba210c55553a7a74e20e440f8a64a74f29844168ad4a74b03dc1a0488d829604f481e486990d222329d1c5d103954e86176877d0f6a1d1a9cfc2eb061d0c4e1758312a73b015c9cdd18723c60a0c7655399959a2b444118a5ca72f0a148e9436985d20da29cac83b15994e4e4ab88f085871ea440942c185820cd4161539182f608229c7c0b7271b235c440c92d11014e2e27a85188feb15c4098430d85d60c323f8c7f50e5a1fc29c4c2ed0f5e0dea9c3c78101d613d429753858ef61d7c57f538385da0dd29c0c77b27014da63b387f2916b0f742088323116a231a336c77b26d119563bf824d0c5219b2327c64f0e5e195221dc5050a123d5a21bc43b064e10da9c0c35f0ec21e6a9bfc177124b015c032486590ca24929bec057052e131c03349299252235649a88d4a6f70cd42195379898a061403248f386b61e7245bc8d3128e23ca451c2ad0646228c49e88b688cb110c23253778ef64dd61af879c8a3b2b44555882f14b9145628a87310a394dce396873d0a254dc61448066914b24cc452536f85e203b499c4b01849219c257fc35f0f352bee07380e50baa12a40124af795f62bdc57f853716014db60678518a6d70d843ce536986c21e6a57dcaf315f614ec57a4af38a82152c579536780b201ea3cac75f0f294d9607985d107fa14bc39e8814a6c7016403c807b009e03cc1fc835d26714d861a78434a6bf21c49aec92d11fd4d6e21f84b90c6e00c422753598d4e12b29abc10f01a54d5646c889f921a227a9a9c5730e8d4d461fc8340a69f15dc256534d8eba1e629a5c0310c6a08929a4c35d04dd4d1e1ac843891bb251446e5345864622a445ac95711694cf61fe87a9267921de4a28876a68704341a05341928a224244dc86f126a226a489c5870eaa1f22488c913122114962798524a67f16240f08608a67b1df42e5884710294cee27186f0a6731dfc1248340a66f0fdc3da8378a66b1b8c41687fca6671d6435f863aa663139c03f532f84620092996c35903ee045a995c77d0dce4ca61288672a64f1b8412082aaa64b0924336463b8cee188431d4cbb86860b9c10f839505f509a6341867d19750966134825906814c8e0238468a6430d0c1c0840aa63f188432d531d845a00923c4c7730f112ba61a1834915d1) (ReplayFast.packedGroup 6 0x190c9f854f5908a1fbaa79c491093e1b42a78c07900820d02a77c4f50a5d53b635386d0a9d7235ca74c8810179225e44b848ea9cf18bc36854e589ca1762090c5670241538e2b28592a68704549a154e18a5603daa5ec5652979537ea6e844ca9b718d423894daa9bb237446854db889e196446888dd08b953662df94d79216238aa6ac7670fdd530ea6194cca9a70a2403154d189f202a2a67c8050ba5533604d81470239532e1a094c981da03c401254c781360472a62c5190b5d1aee35b85968d73142c01784bd0d761ae42cb88ff2931530e4489498a983004c02754bf91a2159c43354bd8bc2164a9a7c4e3269d52ee01f8024a9730d4c9cf48eb91d623f2a5bc0f9016d52d62488924843723e42c9400f817a086c00754b3894e1ba231fc2130c7d52c621781fea95f10bc10354ad82c6501aa55c505089952a61088024917f22fc4af54a782ba009c03054a582c64db24a3c577128d52662858452a8f3002c112545b900a2172a2ac10d2669511e8bc840e801b4d042b3811d001a219aa1bc56701360482a05c65908b9501e04f8130a79b106ca4c53bd856e4d9a088c56915e5042608481110681218e26f84628c7f18fc32e862c843b0874431537189c2011403f536d813e03529b1c01f01a519863308464a66b095c1338340a64313840228078a63f0bb4a3c52d780724d8a579c027280d253629d93cc92970f8499a494789c650da4a2c4e328b524d602a940a911b050c44649338ede4db2496c05726e1249e2ac8af28f1b1ddc98f465b8eee196a226c43f0899114621f845088a710fc229444b887e112a227c43f089d0db6174836c86cf0ba41b345238ef2148a292c7790a491dce3b9878c8f171dcc3c5478f8ee61e3a3fdc7750ff51ff63ba87fc8ff31dd43fc412180aa048208fc055023d1166220845888bb110422e411d80aa047217dc2e705f50bfe17382fe80e3014c038445b8882116a48dc3db26410186028806092330bb4a2a48cfa77a132496b48c589c6511a45fc8cf117d229e46788a6911f233c447400f918a003a461c8c5118522664628898910b231444248e5928e2392486c933123521ee499887a920b25344a548f7929a246245ec94d1179230648688c091eb24b447b48eb926a23d2470c93511c1219e4a2886690c7251443148e9928a2412352c9270d49123e475848e91cf23a424748e591ce123a433c8e5091d003e433800e90c7218c00754a380b601640e154a182ca249424a8130a83b1deca0e53df87d24f7a9fcc77f27f1205627e881485871df416153eb86be4faa9dbc77f276d1fd602d87f4a6cb1df49b247958ef61e52479c77b11e52bfe3bd8afe96031dfc580413380b604ca097c05b025d04d602d8134826f016c09b4469888611a203bc05900ed4cc602c933080ff016403f532388864c8a408c77d10212ba61a58ae886fb0bb41be437b85da0dea40cc77d1031204e3be88128263016c0984501888a1402034c05700d1018e02b80628f371dec3cd47978ef61e5a40bc77d102d02a617880a886230bac188466f8efe19ba994c77f265119ce3bf86728cd71dfc3354cbb8eb632ea992c77f264919c63bf867088cf110c23344638886118a316c4470c59085e177821680f3016403c406780ae019a296c7810a5914d63c085348a5f1e0429745338f0214ca03dc4e700f526f61ef89bca70b1a649c2490b925a242aa03c0510286026ca038060a93f137c256548b8ade522aa4ec521091e116c473894711bd526e1578340a93310aca4bc03b007a0d02032c057098a0192a4ac7c50b2901ee02c8043057201eaa49c7650fe552461a7835901a5523e1a880d2a91b06d41a0548b8ada1d1a9ded3bd09a2134c97c547184da0d02859d0b302aa51c2859cea7029242caa44c263068122e617c80bc86470c8c46788b8a8af2174a2b885e9127251c4495487a90e05340ac90b2a90f458c09f90f4a90b007c06b548386ae10c2858d0b11d463a2c0a08ef6a16342c409e815721cd42c68a4814b2161520613e8ecc9ba7374c6ea8340a50f11142565281a5021efc943547fa8fe05340af8f44a8ff3d5c0a28f70a66f0bb499b547d94aa299c4138a5e91ff23fc49688d6a207440c796814d1d29440e0a48161220551ee06b8192a8f351542d6536ba6d6055409f81591d254dae9b58161029a3a0a9b5ceab029242d249ec77b26d50de6176837886ef0bb41bb45318f0214c2490c93d124151de102820106b210caa3ac16b013e0362a39c0e707f207029bcc05726f151c609f8e8ea8df395ca36c08d1f0551ae2fc8592a8d3039c9d95467866e10c2a32c7710e8d518e12282bea80b1e04a0254618f0203cc298487f926a21fa448c891128a2342a2fc03926cd50ae2b5942aa8071e04a01407d80b201f29ded2d7258a135c95f52d7899a132c96b48efa77a23baa2ecf0d01063faaa1bc613286d516e40785d8a8b3201437754578eba1fcaa2ac7af06ed514e2238746a8a30d64218544f8bca1652a26c1130681512e087804e90eb231443a48fb928e23eaa24d35d0b29511e2b588050c1e17623f6c7670fd9510602b9440a88b016c04f87f4a8870164a20c03900f150fe262805900cb05fc032543d8f021df42ee543b892a1244a1cc7810efa174a44bc92d112d50de40285d8a86b1f3c3ed8746a867107c2168340a863)) (q (ReplayFast.packedGroup 6 0x596625c84af1e392ede25d84b51bc12eae58a8bab072e2edab0ec279272e478a967d1a71de14a9627884ef17a12f2e96792a508da4b925e0d61d1dc92ed6b2c8bcb176a0e045e05659acb22edc1c68bacacb30e1c1cc8baaa473033c91c565781d203940125655acaa332c0458ceaacab020c0488d10aca70604b28c7e10b5533666648cd8ac9f08d43b8564d8a12429ab25c47f08f63f72b24c2f90455591e25c863108f6113ab22c95300c1590e45d83689a0b224408e4cd99b6634140428cd89993332404180911a1d3326673808b19915906780808b1ca558fe2279355a6aa08aab1ec63d291558ee723809b1c8958e60778024ac6f199c23452398ede0c4a8d6d1ad1de239840458f1ca35b46b492f80851f9146b604880831ff5465e1428283232d469e8d6923904fe469a8d6c27904ea46b2b1ac2731d8d58ce0768024a10f424423690869d8b3b1431b8f3aac63022c777562f81223f1ab16d62d1e3612bc783562d897612d494d562b8fb21dac2d55629a5c640140459266ac4f00d426a8070ac4b020c7ed528f88fe4a3ab11c02f2bd5588635e8b269d7309f413b827b1d7155162538d7b892a1b3265ac7512a8932ae49d892e99431dfc3be86e8993b11d423b8471252922e604d88b895ef18c43198d7a924f2bdc4938c9d0a8614f46554c9d9942153465a49278aa6249c2a38c9cac3f1a349db528f88f611d4947561d9dda1484774561b8d461334433554d81f25532b0cc14b0ace0472b0bc565099623922d8c03508b916ae2d584950b61585607880e7009d4d2602782452691584e9ae8598ab6f04d4adb8130ac2306241468068ac1f23a4468560d884a0b92b05c1b3035a4cd2b04c1690fe9581e2909605806a116aa1bd437017a580e1c68596ac031f142cb54cd8ace5332affc507297957f62739442abf723fc2cb48c39186240aafcc899120557de4368060abeb1134af9c8ff0b2557c60d395ef83464cd2215c10f08361094215952b013a4cd2af6c4c7124957ae257844cabd3044c18080d28d771aec22954b5a96a517a148c4c70521579e273945eabcb00e49de49158d3a2bfa36bc74d0f111b3e36784970dad0416082860b111e2452af1c5770265092e012942f04960d029a8c73f0e6a09449a847ab8f561eb425655e187d21fe2aefc6790f19577615d81af00f9576e240803f0cc15766262817f0b51575e42f885d0eba2bfaaeac7a9108e1faaae9c7a728310de61f58378aba31d542c787c8ab9f07ec1de8434aa1b0114a8655cd8f421fe2ae5c3e10819572629d8524ab8f1cac39c8518a7330f2c9cc55c58a961dcaae1c0b10201570635386d2ab7f1ea4187544f8aca513aadec56b09c612b299dc805267556ee1fe8818ab731404a965571aae2501aadbc3f5123156d625386d0ab6705a42b885a8ab63129c2d455af8c1e533aad6c18500d156ae28f94cf89c6533aad4c48f26ba1642ad3c1630352501aad2c28323e9568e27281b100f156863ee86150b5a129c366559f923204daacec56711c953960d894e4ab3719941a0534b806218d49a59355089d56662bb81c8ab2f1a9c377423b8eda08eaacac50508de55e2ac9c7af06f108969aa8224ab23526cac7c1bd00f156362728078ab1700c431b8452ab134dcc1bb421baaf2000c10d558782d6249211dc23b273d561640286e8ab0751041fc945e837f13940df9440ab03063c4925579896e55e4226557f89c24b5e01f92d6aafb13140b98924aaf712dc28594fd2af323fca7155778f7e17fc2cc5545868e1e2a242c09b005e5514ab3887d090a4d0408e55758b5a16a43b387ab0e8d554e04d9552aae71ed41fb8812aae30fd409a54fd805e53f2ab7c4e503765102ab6c9050f8d0a461488066aad74d74247550f9126543aa34d469009d51ae282946a916f03cc299455d889a22dc2ae547184b651c210dc5672aa6179c9a0821aa5af118c96b8464a93701e4a4d9366aad30d4c18855678a1255149c6844caa5f54bc0305565816e2214481556385720aec1a055618a1e54b2aafc1bd037e0d02a4dc3f92935557627e8530a9c7179ca71555b82de556604f81348f6f12b409a87b706ed555e2938500aaab0c9c0e25553833615a408e555189ce01e2a05c4d3281552360dc948caa9f0fdc3da8376aa9b026405b554b8a521402aa0c4432a8155162849544a6db05bc9b6554980920d02aa3c09b016d551607d80b6a69f016c9a7466189be1982aa1c4c7052e01a2aa0c6a7293d54fe43f8894843b087405e551b8ec6546aa9ec1a115e554c62909530aa77148432c8c88a63f4c7c09a553981a61dbc06a553783621394a21553589ce01ec4959442aa6718542d653bd89ce4ef2a98c4d30cb21162a97c953089d54b635586a90e8d54ae06980d50ede4e7aa94c61316d5549e04d8143126954963ee86d2aa47238447e55218a42116aa8fd48b0e8e1aac256463f80b2139c35386450c7d54764728906a9b7134ca6d551b86aa1e6231fc63f2a2954660d2807eaa2f15e43a3551589861b34943c7e30fa2522c9438746aa270fcc48c54c78286531aa7ec4b729f954462739440aa1f241c2df550d89c24d9aa85c5090899542623894feaa0f06bc0d59334aa0b1f5c3a35503898654063ee86cca9ff18d422754fd8a161132a7dc86110be53e63d48818a9ef0fdc3da8818a7e3) (q (ReplayFast.packedGroup 6 0x269c4de96f1079228fc51383db0686102446588c7115a22ec1b382fd204a1d440a58abb211a1f84a0e436782860d9a4dec9a7154a12a424c805b157e16b42c690f502864232489c0f906fe09c40e68139078e0f341da81eb00c2289c55f8a3f137a21bc1a1883b0eae1e8c204887f1196231c46488ad1176241417e94191226551a4fec37f0592295c0e6897904120d241e683b505ba2afc51f89fd2dea1e8cb214a658ace2bca454c9ed1152097c53295d5242e0a0c8c555d5858e511a532c2c714ca511e2788aa4a74f156455bc7512cdd299602b8ed2915327b4a12942080230d5c00889ed284a50844f682c7154a10bc21293c309e228fc8f5839124362afc41e934d157500461638057002229944e581f1115129960cb82e300ae0164150829f19b2105c1e0942104020954b2a9342858f015c00882c714ca07f4454c04f05c65bec14f842926ea22a455d4a6594ae0b1c0e6805b00ae0b6caea81f303f2272c4de89a72df62adc50582dd053e08d402696f714de299427790d4956f295c16d805b00b201bc4598a3f02363db402684ef14dd22ce1bf8a5711660edc55b93a7288e257aaeaca5712f20d2416d82c7039a015c02c96fb06fe575450582dd048a0a7c16093ff057a08d436c89bd03fe0fecb7b8409079a2b0c40d88c7157e255cae656fb80ae0a8412f82a2abab295c1ee897906920b6c0e6837f0812231c4ab8ab7147e3bec56195d5157e1e8c51f81cd14ae0f744bc834906fe598e2049643ac86231aaeac3cd267a07fa77dc6e3105a1e9caf04ab791660edc56193df157d0b1e4f6805700b23bec4e582c703f64fb4b7d89a6858f27b4a12942105ca3bec52b89bd139627b4a1281cd00b20914aea8ac3105a598c55b9701058e1b64b81834306960d245138abb12f21a4c3b1866cae0350940e68011066e0fcc51f8383081e231c45d89572ba64f4c08d85b30b76269c54d81f90a66117c0275663958620b425584a100b2195c36f86e9058e0fcc51f83830f4e5bbc20755d594ae57541a1834b144e2aec425951aabab27b452b88b3147e0e0c4de89cb284a073420488c7117657544bc81f9134e046c1b355d5839a295c4598a3f070626f4a128409119624ec07c81ff2e021b0455f85a32baa1d743b38abb150a20fcb315701ae02485c02c80851f695c0602b8edc9df727b4a1281cd00ae01640fa81f303de295c4bc89a706920e6c02f970105ca09141fc82c70db25c0c56188b3267a2afc1ea86c11df55c0e02d83e1105a104446389570ff21e7c3d3837d147d5c0602b8059273a46b477382652dff1c2c77756fd87f6205ab7dca0b00be01bc72656f7adf2086402b801b144e0d0cb7b823d05420dfc20493b505f55be602b939d053e27b2b7bc7490ea22aec1af8798915308641bf805907760f0c1d58a27157e28fc3ab834727da1e8c17d8a0b11520f8cb21500985a60b6c80456f59072104ab79c3f30ddd509616682d52013282ca128a569e53016480480571e52021497356f180b60edc9c456ef918e5bb64ab87f8a763257c8bc841081ff4ec407f56eb920a24e244dc89b0451506e02d8059038612a4250941b10aa21242e956e98fc216b29e9c7a70ff52b469e98ad0adcf168c0c856e586a21db411c8312adc71e9c2dc87faadc31d8cb6d56df87de10d2b6ec35506215b6e1aa879aadb30d543b1939ea7cb4f944d656d78956126402b8351046a0a8c9cf876d0ed21b32b6ac76f01a24f2a557c3a9278526c64d88aaf0b1e2a02b69c7df0da55b461f99382ad9f1fa436956cd89820182b65c05700b23e14754808522c15b267f996c78106495ab62d20f00ae3b5402c80851f595b0e02b805925be3c8c0429000ad83051c74849b1936216242c68a90936326742c389b0ad7f235447356bd88861114b33542786b62134a1356bb834a0594a5089250026124403c56b987f2013cb0a9469022609141a056b7ac2a51c2b5ac7610cd95ace40481b30bb15ac619d82bead5f0d741a056ad878210dab55c1a52a214a1694282791e115a860c496a0ad531f9c3a356a78ae6174ab52c66d04115a8e1498066ad430a4c034569f86a60c32b4ec09322ad585e10b8024a95b12c4b0b540b806a502a3fac27f00c115e604f94ad0af21fd4b4dd5390a26035200ac0150caa1192b4cc03f08c95a5e07c85df040d5a5601c826704ae24ac03b5693834e07fab48c17d051a018ab47c0a3034604c2b46c35106195a2e0be80628cc30114330568982f210a41eb5687813a042c06b56858c9219043a3568383de4c82adac4952b690c8e17483e506455a06263829900d159fe2b38141023959f625d802b089959ee22688ff0b2159e61f682beacef03cc29756758c8a1b3ab39c5770a4e029c280567191fa570e46a844a8a4b1f7c367431b868a570a083c0e30a4903fe083831b01fd59be1a38772aa93011caa44c818f0e11f4640450d89e61432b36c3f12cd1527e221949eacd70114270846296b32d4c5aa844916b159a61ac8434accf03ac29848f791ee24e2b32d3c705fd581626a9604acc7154c3a787729f43172c1fe88169f3f598c7cb8f9f0c623e82b31d6630c6a18dc80856639fca18cc7f15661898a06240344bab8a5e249a1cfc39b073e0e3c6084b139756597c5898381162d597e5d5838507162eb2b2ec28b2b81596e5e9868317ad) (ReplayFast.packedGroup 6 0x4e44d855ad8c265acaad3c4d52c0d56961bf961ca32f09f48cb539784fa4e5aac5c34f2b9d54263a795c4a9c300c4a844047808e5382a4cc02f29314d36263934c947f0fbc51f49058a6e24123c6c6770f190d9e1a383668b6313542d853d387ce4f4aabdc4df2c6d55a625d9658aaa71854b295547898a5842a90c4b92b15544e1f395d2a97b139caee54a7897e529a4a3c1a9128d52a626295aca94b1314b5054a3877a5b52163c3bf058d51ce428941ca4730d4c91c53998ed24e62a01c0eb280520563c08814a7d71d7c9f5546b893e1b4aa2ac4c32d9d514e07381c8a88f15c40b485aca88b0fb416254258fd24eeaa0dc1a303fd50662b285bea82f03ac294969aa7f71414237967ca79b512c0878163273a4f34b4953e1821e52929d4d3a90dd14f760d3841b04094f3e32187468c47188c3479324a78f05bca2253bb8ae205d42d753b182a655ea9d1c16706de069c097539da73a5154027539d80764cd29b5c1a90aee059c098534d8532019a91ac183124946362f6852109a216fa8c4c8dd0012116a858d4c70a12225446a967ca0131424ac54fd787f20afa794c3610f313bf625b946a95f7141c2c94ac38a0a52f255fc0c3004916562b2859495771114a294aaf8276554a14bc2970da92a9609d954695371d84a064a8588821594268886694df15dcad34225844a113a52bc4f50a5928fe0f896688de30edca8946eb8de2127c3754a2786ce4f1c65a4a0b813e04ba4fec443009252a24f6c4d12a41272e0758116902f205c1ba83f107a926f63d187c8934f1d4c3d186bd0f8d25e63ad82fc91671d4c459494ba6d642c2482c5b7020d23363b780cf2ad11e3612086e10f1922ce36187a307221f1a454c3e72dc51dd607981ca8b170384080455187e60af22a4c761122914e63ab82fc881b0d2c3a583870f46103446687c6802300442a8440986be4d321b3c75105f50b1e1a782a38ed24e7a0e9c85306b64d32008c2c9002212ac24c805b00ae016415181d305c60b741478a5714161b34b6b938907ba289c51f83430702102446389571df62b0c8f584f109de2a94537884726ea2aec163883f1df90b1e0428fcf04d63f4c3c38fd685470044255849900b6015c0e681d305c60a3c52b86cd03d2077c55296e7134d074e00884ab00371264368401180220b1c52b82a306ce006c0ec81e303d2077c4e58979154a269ca51941701ce045c2e480cd1536097c0268a8514de14e48c6401b86ce0b24151801103a6289c1638a570686006c16e85491416272c1ee94a30b1616cc5618775105a4ec44a5454985ba282c03788a88037006c11e911286cf004480493e0854700441638a5700ae0864151829f2df20b544f642a384d60b2410c801103a6289c1638a570686015c02c836713da0a8c16e837f14160f742a488b3081228fc46389571df62b0c2c589cb119301bc7bd458b80b60164a5193a307fa4f7454d81c1154a2becb65854312f1152650584ab094207640f181e903be272c4bc8aa5134e528ca0b80e727ba172408b804d15861bbc54d80cd14de1b8c794853915090ec67308eaf01123c721b3c01100b20ec41b38fb5010244c21b3c01104e20b1c52b854903b2078c4e5897906ce0b921d8c2c714ae015c1418ed50a923b6c0f18979009a29bc23e8ece858f074c02b801b0762162c4f6823d284a4e7421382c704d623cc55d88c905063b843848eda919348d49108787245d0b1e02b82c71d8e3b24384826b2321162e1718551a01250821d8c057278628fc1d882e305410ec65138057003627b411e8389075f4624ad28ecc83a701641a883af14ae4fb45578a0b147e0ec4b6b81d313da272c1f7843528362afc360839123e90ec602b83bb077e0ef44f68abf134e017c3608edc875f0d44b6280570b160dfc4de83b1134e15444f6823507920ebc14f8abf147e0b2416e83db0f46282c41c840f118e232445d8957120a50649ef95d102362b0c54289cb274648e49ee8a9b12f2150c55245518762269c1a889bd00be15221d8c351137a162c1bf96c5078e0ec41e589ed147e2afca1289fd0612032c0688979150a154c2a88abb14de1a74b6d49fd8f460f6c4fe89790692598a4fec05700b606341a896c5022e01340758a6f153614fc29c8aa50b422a124dec1d903c6077c4e58979134e039c489c0cb022d162e02d80572dae27b42c5912103c6077c4bc89a70317032c0c5458b873a0e0c55f93fb147d074e03788a903a6076c0e7858b12f122a602c8f7a8b172a944d380cb279d152602b8e9e86cf016c02c9472858f016488980811f2100461638aa500ae004452b88a906ce0a8414f837f043208d41318265144e0d0c2a4858b157621043a88773278e0bea2c5caa50f3a2bfc9c087db150a4eec55f85872d8515262a48a6f009a25e42ac854d0b1515262aa85490b172aec9c08a8486cf097c16488a90022295c1638aa500ae0a8c1bf8367078e0f341da8a27157e28fc41d83db0f46590c48d436786ce015c45482a30022295c1638aa50952126402d89a70412045408794471cea3a3c0a38f170b5a1f849a68f2110822aea1b3c2c7154a13c402b88a905460b240088a57058e2a948c5802906ce26f41e68181157e4bbc2c5891313f926f602d90fb134e08240a1810f21250d9e014837f0592295c55281cd00b613044fe810f1226)))) (q (q (ReplayFast.packedGroup 6 0x3b4ab58c09b0276559a000c0012e8d59fe00193412cfd4dc690b80e58cc25c949b8974301ca1c4c88f50e38ace571283ac7410e5e144cb43973503064e7a6ddc3372d6136de0278cb384ca120a112c63704492bf61f783c108610396257803900b2024c57e80f90df232cc0728dbb26f2044c08597231b6e41d48d4926b24ee495493980310a4214142ae507589ce544403d948d2e9136ee0498afd19660394ba091df23ba4ec482840e5809a03926d4c4e72a2201ecb90974899671be43878afd012600e402c84e5037e0104a2f8cb304ca36a49bc81131b6e0d0415c91e49b6f1d143998743285e35d46db8dbb0a26194c31b8505150d36a62729441032e0104ab7811706c20d646d4926b21c212148394da989ca51040cb956f2e8236a483a880510b61ef48288603095e574c284848511ae43649ae81530b3141d6871848520e95616402860f10bd32ce2418cb29b970e645134dc780ce48d414e4da9a1ae498cb7c9068996f574c82840e586ba00e402c8cb70922126c4928067263a03040728116996f095401c9583288258540e2972128d132ce1ae803909ca0104a2f811726924de46d44afd812612bc01c804f0906099434a870f0df2371c57e8cb30922139c033926b24ee46a492a827126b618dc11288d100125d1a659d441036a461c9ad88d726ba476cba091df23ba430c0a08ac295fb00e402784830d3a1a6c13285331b961244273892524d649dc8d492550c06148431b8cb715fa32cc2a986190b42327a6e5c0392b065d24a389431124a5d3c0334dc780720164272974d285e372c6e384a52b095d460518024ae9f05c414e574d89ca06fc0209470ae7f13242659250a34b18dc31891a4ad47517cba482451b830cac1374173807213140338237124a05cca52826300b2560ca209749086203b498e897b03c629626d4c03900b25cfcb5187330e7e1d0ca178dc11b7636a432587f30c621f14560574b846a0d441e3830cae93560c0e29440ad4700e4b9f94312d455d0eba19130a9d3235c17c809b29d15d1e46e89ecaaf31414abc5745805e14242ae572180725c840b5943112495d0e04991e2ae831314492806703120a72b9fc4e5037e0104b99573d806253fab9dc18300c55ce61178235004a5cde2498066ae6b042c04e80d4ae67098c12a834082db05b409a57318a425b5ab97c0e706815cb6085809d01ed5c9601c8059088650bcabf84812e5a478c01c844300b250bcabf84812e4a5cb6389972b8e164782b94c70b0df249ea98cc7070e324c62b93c56702823bf2b92c09322615c8e2f89170ab371204136959b08c94dc69b88ecaa9130fcc15f41bd837a5222b90c26329194dc60498e9ea2930aec9b84d6389c24522330c6610efe1e04235803908ce358cb8fcdf908de38226b1c7810efe11ac01c846708da358c0498db0a2bb20540124daf9bee11c47094d618ace4572330c6611ac2016401c942f088637dc2378e069ac311b4b8e8daf01263582b8ec03900b2110ca175711801602f28aec1410b2519868ae866108d65c74237971f2e22139c97292e70df6495ab8fc46b0cc24574b8e846f1e2906ee272803903755c769258f0d25865c44273971b8df64b128aec46d08f21984926809322b95c662ed86c4adaf066c2b485bea2bf054c8af54e3813e05b4069515f8a16538a330c66122bd4b5e02a96d68cc31384235804508ca19943308fd7a6423f5ca86515fa5ae13848af9717a42a5c4e238920ca2bf11ec8af809324a54b5e96b846b2e265c44b8acf1b08e23c32b89c46b08f611b4788971180725104b5c945ea5af11ac96b555b81263bba85ac5712ab5406e02c8039285d2236446901b029e057485a501b911a406c814570fa24e484c82a93b124215c3617582ef04795c2e0aa816122c55c2613f918aaca70654b298190ab1f4d7c03040418082563ab83c42507ad5c1624a84a70da545263bf8781008a11a281ad14902c2057481a5149a292056c81e55f3abe653f2b81c4f50a252ef62788bbcae03056c28496f580c2254c226501d8292056c80e5195adea4652b7dc2b3035e01dab7cd4fd11225332b7bc425085e47e2b7ac27f23ed34be697850b0a0a34aa697cd2f0a123882b78c28f0fd21b3ab73d4fd12a6529a8bfc5e30bf645faaeec77f08d10abe133826b2a1a0acc157932109c2110caf2803900b250bcb0e84690efe1954aee515f88f611b48af56e3851e5152a8fc4c32a3d51ae248946aadb7132cb6bc56910cd5b562b3856521ed564627280392b21047e2b4819b023d48962fe85f124495b3e17882ed02695b2e07680e701a55b0e2f88605262106ee0dd8078ad6723a42de55178af6545ab50c03928955a4e24a966f894e1b52b31c7870ac1597e27281b100f9596630b8204aca7027c09b56498922127c36a56438eda4e7ab1bc3d102ce0df2b19c72d0e761942a78c92b29e158763c080f30681586e1e8812507ad58463ef95beac0f130c3f481812855577601c80592c664cd2aeac7650ca1574e2849622aba3039c08b541781de505a112c031044915e60b18578ab9f00b4b2454c3805e530aab3c02f2acd003602a800c902f4f9c40b440d906a10321cfc39f2cbd54f62b4953cab8b12ccb0d55a189865682a6dc03129b5121609d84848d73122c35c500989724022561c4b71585289e1a38a269363) (ReplayFast.packedGroup 6 0x33cc82a8143219133ce05d80e5287e2f2c44884e7288601746a5829f00f609f467995db043533ce01c944b035654dc241853304da1a6c6798be90a4248326a5c27d097600ac6db810f2582113c44888db09ce21d4a218061034a41540a18d491a964c32960c46f08fa4b0205dd43f179618c431b80bb08de4b04b5d967c817718dca1f8bcb01764b146be8d7f2e4618dcb3ec6fb238102ee31880e504fa50fc5e584bb005636dc087810d0abe02ec27394bd2886069482a950b11b621d4030814321f235246a594708abf00e413195370886358c80d974281772f2c906943f2a6e36dc08780f90c6e18c4072827d179612ec015971b2cfa234446b88db11ba220447a887500c25c3c37d909525f214844f697450abe001c2f58a2701755c3e072815b2e1d5c6e284970f979650fc6db810f20a94b06a9b803904c636dc132810d1c2a384cba192c0ad7746f4aed91b4aca317b4b98543f979650fc89345958bce1652986c2632a69471e9868635238d061e0c39650ac03142c2b29600a5af134496b5085a10a4bfaa61c6fb0e1a4bfaa1fc08d01c94b2617580d6a58b18dc31891bca1df35f46bf9470a10b11c49624dbf84a219c2477c9550ff1143608088ef0a1934fe1a783409a4336fc69f81111a4135d66bb8d752a6938a614191869b1736246c5953497970244072410984ea464a072c10908d6016401c8e2902122f2c07287cfa4ae11bc92540e59796042407287ce9b8f43cc23790ec8f9f371c3e7846f2e35371e2358e1725ca55fc23792c281cb0394964807b297a139c084846b179600e4a88804f022a07ac49294312afe5c7ca784db38ace530a6a9c04509c21194a8682511fad06c618080da821304245e580e525925aec864410981ca4b2402a8bcb287e5d740849321036254448428567112243ba0d8c0e525920424990975d097250fc02a8bcb087e0a4c8f581b11aa6495c92c9261249614142b3814d0f8a5c3c47c85969aa706c45e588912eb906c6964951102135d740728bcb0362371c08488911aa51f3e37d92e68213371c07281b1032e5d7425c92c9287e04645e584e70f9e36cc6da925724b2467492d85672df214149ad85e120ce235c0bb935d158616440a687bd021247aa3e7c19717960394964943f2eba06c46e381af24225be40d581190f9e0a74031817720a91f3e2738039097250fc02c817d2d162494138849328624154a25918b044a082c6ca80250e2251c408488150142486c24187db0f9e55ec3a34dc781ca4b245e597611796371cbae576180f6139c0d78197287e00e46db8263021e07ac492943129e23834b7c8d28aebb2f2c90b574d89ae4b5aa85c02f2a1557e60508512a5a318442b58944a5932f2c76950ef897210fc8ce926124964d6cb8788d0a10b4bc437d92589b8f22448ec4d53897210fc92d919d24c2135cba64cf383623844707892a979703946798d5308f211b4a9b975d08d65aeca1f8bcb00b200e4a258dc71c53110ca17957e9b8f12bc21f92cb25924b4487790850bc6371c47c90a6979711ac5e58e292afd533685395f929995d76236847908d600e4a88804f022a07ac49294312a6a55fc6fe574d80aa15a4351974c821352f403d94f102120c0421080db2d570f4c9b9837ca9df53f447f90a78ace142c0a385929aa703946798d53214e1c4c98dc6f923c9442e37c9272a14f354c8f187072465354e6a991e3297a54440d5870b1b163624a3891e09c8354dc8ef4d538e2652f401c80652a225aac0cb81ab1aa65d7438d87191c82368ca384e4180720194b559511032e354c0d5953700f652f498d8e41221650cc9a183412df236dc02790a706a2120c0bb80db01a6018c9b994ef09f20a741be957b286a0f4abafc26d09055d7603d94bd1c660d04136871926255d6e937924f0cb249ca149c2932d155d663c0877d0bad5d5e11a80da9aa7354c71894312df24dfc69a5755a6425d4e0d7974f835651c2679ccf31d955d36b5f935aae9321241615747919a0c443b485aa99e71c4c679574380b2110c270950d264206bc495824b04a220542344db78072098c6db844309c2358c9908255203606bca78573987da10ca8c4d18911a133ce0728cf319ea1c1c38c8f411e765c8ea5e9535065651c2b90c4b9089e24a649486c4ae1f1a8c269886691cb1a8c26988e4954b142455256db91860e9ab51c16b00c5585e8d08505233d584e15386eaab57158cad5556f8a425c92aacd4fd0a16054c9b8d61311ad438e3348468a0eb142c284916e9b8f015487146b788961adc2c84da990161eea6adc16b2ab1198602a96da81cb03946ca80e51b16024c6ad41738fe6216a072c0e523b2039433093712e4605cc448c6fb2431086e3869214837b110c241417382e606f4273958300f6544401c805926f209946e38493286251c419580ed20ea585a0dec173037a09944484173a24e364c0de807b2a22139c0b9821b2d4605ac04f948d00c657a414e421ba6f201eca8884b900720164b908da901da5ce4b4396cb0a0604e438692f525da086c87c417382e62246ba0970e82e75c3c90a957d0c625d240738172837b449cab784e72b0601eca88974326f2065c25c8d93037a462c864921104ee08942b3814100160474448935aae8755bc907905509725ac4864551d80aa15a4a8e96d6ae4b03ecba2572381ca)) (q (ReplayFast.packedGroup 6 0x5e2e3b585132f131d043285599ab3204d2b31c3c701ad09762fb966284a709741298340ad2f53f446b935d1102142cb7c809b214e065cb4b80b6af0f113c31786ceaf0b0604212828f0fd20f5cb7296f0af0702140409038af035c248f5505382b63e92003c00713d9093e125824f0681410e829827f20855da6bc08ae32ed15e065718fb4a97352e406a577f8aa615345f7577da2c235d48b1577ba83a074c10457798eba1fbabbbd73501b20bc41a05773897600acac7c1612b1e5dcabbac179084a0822bb9c7c3289d1aae26190b5278e0fd4b78837712321aac3665771851e1492bb7c4a70b5d5db612f842aaed71f0c2cc5769810a485abb3c09f2ecb058c06957638ae61772bb0d35d158540ee24084629c133824135903aaebb1f7c42d57458f961d1aba1c7e909861b52b98c7390a25584e32b9612ae3f02147c652c9811e4b22b8dd3fb1fe55c5e1f886eea59302147bf52c58bb646da8c1c2b12e35317e17892c895c7097c01584bb0b065c7cb8b826b23065cc4358864f258a113c46d887500c207740ef8ae305c6317c0268aee95c74b14358864f17a601345715731abca459c37a916aa307023c13597172bca160c37c870b23055c8e3998798ae3f097c14185832226023c8c5570fae3e5c3ab8bd7172e3f02040478faaae370ad41a057178b065c3e7bd8085224d4fde09a80a70e8d2d865b386bd16c134fe1758d3e9c032144a8d4daf9b5e11ec2368e008b075c3c13585832bca4fdab87c5832bca09aca5f97018e1648c20b9c72b0e6a1df40b956b582ce07fab22cda71b4a24aaafbc161029243d2af8d4fb2bae2bfc3968818a9c715f425654bf8df21bd490a50b18ad242c2a1fc2af2e2d4fde90a86f524314e8e15786baa59718dcb9052bfa5964afc23792e0a59711e423692ca92a712eca53895329314e4645593f6a637136443352cd83020f4a960c8d7110202fa247c48f26ba165a233c03f08cd4716a5f94fca37b55242958468a34b154c3c74e0984d63eca2c1c58304d63824042921b010a1c2490a50158aca16427f6c6370c624642704ce091f553e7e7b681431ea538262c1826b0e161c3c80a4d11803e03622edc02b09765c022c1c26b1a22160c14185db08f611f412f91b68bb7097c8e284792379160e688826b1f3e40ec23e847b0c6210bc235825f2e2e46dc7038e09007e512c2c18fed021a575c99a88072349160e845802b097610fc309861525c24b7c2ed84d9294e057428585829fdb099c12b803f085e52bcaeb8fed234b1bd4973503b810a485235dd71708f211b496645838d76160a7f6c3fd09be201423180f30a5e1d14b0e4f9f84d634447cf847b08fa3fca7cfcff908f24012694c77b0efa217a688c26b04be34446948283010a462a694c02b09760214962844f11b621d403081391a52185490896e70296415408794b11b2a364caf890c89a5300ac25d92c5089e236c43a806102721ac4327842f23120824102810f1a5214547cf96e70296422c81285050352329c2f0908e9a5300ac25d92c5089e236c43a8061027240ec3f087d923d619b40ad885f1a4e34a41fe93349f3f00ac25d844f11b621d403081390412043c96f908d0a2a14240268c7c9a23097c7f6802b09761ac412f826b1f3e113c46d8875085e018409c91a51a1e344496086151fea5b9c0b0814b1ea647ac7b6810f013e4e8caf794b0a58304e4104810f1ea65b9c0ad8ff523d61f8481d51a584d61c2c7d95189a312082281dd03b0b5546260738204a0775ad44304fed85063e422edd5210bb61414362c50b2115176e96f90092119160e02888d911a2236c2ed886710ea1b142c180609c83545c09b4e299c523fcc2378fea9c5311e42368fec9b6f12442ea4d8b9232553c42e4d75805612ec9fd81612c89350608793909a474844282920e9a430ad440386ea996f011423146bb891621c49ae886f11aa12e435d4be98056169c2d6850302725bd25e5d03b0a0a40f2072c30529c502ee07280bb23c5039605d91db017603945e58be9196e38a4afb8479097600ac98d84e72886069482895d311b621d40308143218532de5f48bcb017603949608d212a6e36dc1318cb7021a234446b855f11ba22046c580f908f200ac6ba850900be02dc00386f924aa27b493b4d21a5822fa405d80e52312139c25d95372886065c0d28e411a424c346a081111a45462605d931b179535d637c9072996f11e465b4be981760394a1f8e2901ca02ec5e5943f2bee11e425d802b00ba016401c95372896043c6ba84431ac64c84a868481285e091432791a51256113c1a8835f11b621d4030813901a6205414f8ae317d22fda6bac0e501762f2ca1f95f7021e00e4a25953709760174241869b04da1a748c484e71aea510c31b829f03562b8c5fb853317d3151c5f45189aa6e5cfc23c86f9235249dc92a935b044a14848c4567d811e4452afbc08f223d50fea1f92c19796039404792c0a87f043c6db52c18176447a5e5d1d9017702ec5e5921699e75cb427ac52d0e6213d4b9a968702f24e7a05dcbcb0176483a448c1432e9a57da05dc0e504fa50fca9b8039179612ec44884e72886065c0d280bb08d611bc23e944b19e6576c6a5d09121f2044497a4cf38976420c6e38111257d02eea1f80e5179602ec44884e72886069413e84bb0056113c46d887500c2) (q (ReplayFast.packedGroup 6 0x15aca6794051189390e9b383f900f138c63d383689bb30d44b9994972ea1375e26187dd2b81374e27e80ef015137163b087989a7735646f04d0199fe35642c18d0a99ff33fc0428d3b1a01361601c8331065e406c15f8d4f89364d9a69dc04119fe02446c44d09808a13842324cffabca363c6ac8cff01160194b8a873f0e660cc419783250e8a0ccc17682eb0a3634248e38dc51c62097c2858d852d2237643f982f91862304c3e183871c8610bc60f4d098522362267fcd592e2a015c6c787330e8a0bac6d084c726fa5c04ba3851b2baa249409c81651a3a33fc6848d011ae2374c6cc4cff85d633fc69d8d431a9e374e01c82f90a162884a174d09805e12bc6ac8331065e0c941998d091ba6373ca9b850b0ace11b46eb85e32be95d1e0328d58ae2b4de40bb9714ae770bac178810f2ec9342e0428d0a9bbf576c6ef57158e661d1417582f10a260362b26c57705da0bc4b26545989c65162b80c17d2d015bee35384c32b795b5e0878c5ead6b010405d569585da0bac1469694ad5305944924de585da0bac1478de4ad2b10941e7564d835204dab22c7df053558f60258024ac37579413c8d8cabcb0cc41978325066641d26acd5e501263562b0ac6c90ca55796af28d0101123562af2c0411b11575602b82eeab2311b4bb4556f88f25da2114c02d045137963ef83d09bbf5e3c6f284731bbd54ee2619540a97711e4b5842b7856e139c35386ec85df110c17782f1297554c639987450a252d6e5ad838d168154760ba85712d9d543e25f84bb252d4576321951e996f0114270844300b232dc00a915c80eb056403a550790c221743c988090681531e3018f22a97f1db43a354b5a5e6179c97d54698ed64e2a96dc5f51d5148ce321963ca3f712742d74da58976369244bc3770269047e2b48897023d2ec62788bb09e2300cc22d487d91ba21f2679d2c10899243e1a9974688a7114c437416d813e05b203ac7c50b31010612f804100ea364244cc899155d24262b4950f298d0abe0ae94a726be57fa020c0412bca01d4904404180ea363c03a82af008247ea159c4b309624aaa020c90f12120a449bc8cf3008201d41598f110dfe09ac9024f11a52e4a7425e8f10856705ac15994b49213243c6798908a1cf05243fa4cf380820abc01c96fb266a099ca838cf2808313940209591064e4cd23fac0290fe93c462699299253a1a8c220914d21d64a542f68f1085670abc01c82b304d64cd424196a8921f439c48780752a0e4c848fd50e7921e09ac22a848300725bec9ce50b18db61162487c26b12120abc01c848321625ae48734899adae2264487400d801a23e2823c0eb0a6508a617c82289213242403a91fc9b3b00a40139046921301d47678075011e448a44dc15b05f2226c03048e1851a5cea449c6f51b39001e290819b2dae15a409f89071212224c47080070239471e69b8d3506814216842846d08f64b6a03ad1c72bca48641358075238e5794b804075a38e01d4af29232a7474e8c97e847125854e8e236847b25b1471e13594bf238d4d562728040a38f09ac03a921700ea1bfc91750e7807201e424882dd00cd42c601c950d00ee120ca344ccf8e6e1942666cccf199a0d0283accd719aa0d02810c4470926129436995d50da13c46290951c88a723542294e3d88f611e4793489d91022272713d71508da11ec7884e0388da3b426d2c4af096e3c5a03ac29100ea57941358edb1dbe1bfc7694da38bda55ba6cfcef9027e3ab26cbc6d30d9e1aa43284d73ae7a18d49aa4d3d8286439a68fc3d72c3606322afc1ab0abd325e0d296b498c310bc30a8208980f40840a48161205101d603a82af16012f3eb2182a30d9d2f2e83a8bca960309ac2414ae38ca21db43b5948480eb4e8c57180392bca097c1358c612df601d412b8c07009e00e4a259537179e2c049a14bcf84e21cac39b8651179e01e4a798da2979f065c0d28bce980f09ac630825700725beca98804e979f34f468f8d972162366a580cda50dfe364a03ac26b18c20abc9d195e51602301c16e8bd500ea19f433b8bd7270a2f4a03acc0705c20b7413382af0072512cb7d953704be4e8c57184bb005601645e7807500f207fc09c806110de2354227844d0c5e53ccb2691c680eb06ac03a4bcf93c60434a178533266a2f3c7018e3d0a42389a603c2af2bca2c0412b826700725beca9b825f274601dc0d593ad1032367c60396950e661d0c3288c96980f1cac39b8651180e35ca6cfcd9d1b3e5a52a98cd9d2a6101d601c80751b3a367ca4d55319b3e4d0a64bcd71180f18d46038c93192e1b94b224c6184d65794b0a808f2bca4e8c12f826b2a760acc1578b012c2a5e6c17082671b26483ca9891c11afe46d4ac893350cb246ec630852103b232240798b9eaa634e8c25d95e52e7a48646ca920d11a2564446e953124255856b0a9126af37023c90a56a98216013aa9dc26b2bca54ec0479615ad5244baa9dd5e5274609ac01c936709ca01dca869215241e2c04b0a8533241a4864a9d9212af330fd41be56a98dfe44ca3eac7d52d515e5e237920ead8717f4b6157958bfe4baa9d6c73527595e4ea358078af23254c693543f86b2045a9d1d43f04d64e8abc7c46d08f237eab89c13703251aee35d847b2e2550fe33a847b287d416e82d850b244d2d8e5b1867d16c95e3628780a101a9) (ReplayFast.packedGroup 6 0x110c1268abe9ad70d4c175939f0e5635aaa03d599025d2d265c08b4907222c826b5c3352669094e1a983eb04a660549cf47358b1e1634541457b82b20a043e2944884a70d4c1f5837705d615ec218873504a52dde14287c5164d2c165828cd119de056466f4b05960a37540aa8d6a960b055c0b08d5e8af707c40fb981707d615eca0393828af7127425184950af516de58285b716ea16ec5bf45b78b7216dc5bb4b05960e2c142da8b0eb0331ebc1bc581786a60fac18898158e5a0ddac09ceeb0116396abd9d7b31ead60460418f4eac836044b20962581225892c08cee3247a02147dd580fb01e492437c923cb01f1c4c37d929eb01b117c2985285a50a09ec13e8ef49c631f140af850b16e1091e58f8b270b0e2c6a121c2470485228645d8e3085570f8c16682ab06d222f4450580b88de2b0ca9189ecb013115432c852108ee19c48238c88b00715942f19802b00f150cb0257cb821e15e2a47d4c1291e5f2a542c5650bc612dc28594fd11a2235c542935d0d6a1642abbc4bd2aed601635784acb007057425a802708da600628595f4afff4ea4adf57fd896e5d12a06d40d0f2a1d7436656af89ce00e403d804f1c8603a4b5757fb9d46022472857f9846a5f222c5c5470b15090e1218024afef1d34341878a8f631ec4408455b8a4217ac2ad44f98c6e13e2bfac02b02c254ba162c24505895efeaed8fcaa6b301642739358ae8b051cbdf55b1892e56c2ab6c5a3078a1fc2115c751196a55b449c4223844654b43eb86430d9d088e36886d30c8618f4ba240058456001411152a98c6e18cc9544c6fab4e53749ad400789a2001a5cecb9d18de07645d34b9d83d2076c5ce4c378c4a085a3a0cc37070231ba2e4c5c9116d1cee3a0873b0af95fbe25b96718a0a59c42cc544989724d6c96588d709165122965c0312595538e39697ee8c57008c10b87410e7618aca7157f38e821cbc28957cd8d064476be6878aa22f445c88e863522ad5fc633b97eaa22f18c43199116afdf1cec32957ed8d264fe2bf5c6df2fc15fa6bf097e78db24ca2230c815004a118407a8532afcb1e9cbf1c6e32fc31fe4390862992622572126c24d0c52085a3dbc1832d0115ee9c18377013e15ec3db57df835a06ccb9957dd834a510a9e7d3cf0d995d7eb50975f2a695f6e0d08908afb3548caff57d7898a2492998c46f2b4d13e6141845285770aec99844f789f213dc09a54e9829a00c4a7e850b29d1089625c8224afab248449757cd99561c82be4c35105455e9e12297a6a9f31a0c36b54d185d60d441a04c1187de07d40e4441387f653e2207c2352db10c5e2098317081d2fae1d0839118212e5620593d719692e4e2d9940f29a12e465c88be7172616ec5f94b9197d62e442da8b9497d716dc2dc8bea983b0e0c1ce8395183941de0ab814f20ed533625b94ccab4b5694be444538976114aa99c4c32a6552ee25794baaf3709d4bcd42af897e0aba96bc44125ad429e25b90a6a9871c4ca6154ef896e53ba98cc71326315ca6389972895fb07b457e517f8bfa45fa206c3db081955feb8e957e9b6712dc6d946418c225f32109c64104255a560be9694aae3027cab84e3187ce38c26f2c4271bc90ace25782b29b3b00ac6ce572d896a543a968c1b325a1574e01d972caabb11e4ae95499896e5262077c0ef2ab935966ac8d649c2f33fc70b421d805a08723dbc05b0f6d55d62539574afa70664b3fc5f90a0a12dc2b38efd2bea59fc47c57d1813e55c444b541989a25062242c19909092bee25885f515f55f3e0d085690bd25362be6c56b2bb1533e2db91f0a967195c28f8805299e138ca5957cba98254ac11a80d2ab3700fcacd57c9a72e47d28aed37d2d6918b631e915c8427084c333862caf8f05dca6957c582ee018abe1c49f0d995f063df87c523f15efe0179696821309f40844be597ca017c5b957bd821e05e40ff57bb84f235d2bdcc5670bc20684a6c57b58a121414bda906aaf6f434492181a11f755ed6bd680830875469e13a96e6a32f465c8d357b3810641aa8e4c27504fa4722bd8ce43057d54c666095312e655ebebd68f030a0e39cabd6c5090a0a39e2bd5c3ed07f2081abd4c83f2f5131d6412882d103e31d2bd4c839198d5e9e1fc961caf4b48fc931850b20d15e8619987450a5d114e015845298e75e84639839518715e861ce83a118493b16bd08ec488a7114c03057a3850609f48cc57a18c6218d47634bf597ea2f4c3408bf6ac1f131cb54515f896e457aa6bc1f9009d506629085e127f6583ca0c518d93da535c8c655338fba54cabcfc2992cc1516e309945aaf3b1f7cae0578f849a18a4337573180823822a6cc4d90a425364b0244f589ea14ca8d5c35b0ebe372e42b8798939720d46e5435983fa0d644e54d459a8a09e413a91aa9a8b48dc13f9198912f14546609531112e042cb9948978a2a027c9b9953901ca144c27b889699831cacb984c71829635125a0d2371dea020c7e64b138292056c7a2439f96260e7c5a08b3707062ce25a0c39507122d02636cc712f1e31b44168cc0af3709fc8e9578f9056210c63b4c71907e20f44128c70aecb0c1411e40e981ce03a403c57479dee39c40a38e8aa9a3534498485e325d1579692b8ee9010a3f02a68c5e50bde4b7a983d40f26164b842fd93068c5b1aa4316540581da048c06394d0a38f))))) (q (q (q (ReplayFast.packedGroup 6 0x244c410818b002601cc2158b2b23a60d4c5878b31059a2c82595c9131042062c009825316920d4c587c2392c852c365958b3507222c42585c74f0eaa2e1a0c5c1f70315208666197d710424e64bfc80629043004c63883ef00e6566421588cd1bd210dc0fe81f7161a546c5878821170e152c5be4821aa3642e42a5858716162e2459988210b72403cb2f9310961b10dc0fb81fd119a2c34587cb6b165a2dc45b98821215d2c3621b81f703fa2c34a8d8b0f170e2e2c59a8b7d16ee209c037930b2cbe402a587d51b161e42e65bf8b2f16f62074857c2d323cd2c3e2c39309106620845c44b0d961e2c3458388210b0e4c226f4c91318e20ce421582eb2866032c6f44f7f9f0a3f040498ff29ec3153c3c44de9abda018c11a829c96ef2df458685b917152d1e5a390e316f92cce585806f1665032e065818e922731c41f7825306a62ddc253891296ef31c41f7825306a62ddc24a8913922604ca64ccc991bd2021c04591669bd33fe40498f889bab47ac8e980931efd2dde1a9891316ed32668a18fc7011249725cdc78912aa4f4a5bbc25318e20fbc099835314160c443b68763119a15c49f180132b3210ac366811703fa107cc0d892523f20a845a4928116ee112402695b8802731c41f7825306a604e400981fd1736282c08b4c939932324a5cdc01303fa04e45cd8497124a3d825cdc3530856004c0fe843710aa3d8409c8de91baa08ec7c397d717353e1e26386cc9bd3004c0fe8f611baa10ac11a86b1053901f624891fa802704e463883ef04a6004c6f48a0b00fa3d867b0813f9f0e04fc0a48e9e9f0f3a1c0aa90ac9ec33b34862813d22412e6e5cd91f502b2053485c4cbfa2e248942f4916e974f2e9c2c4858d195d2e9e653858f197d2e6e8fa917b027e441a03ec25318e20fbc09c8de9141610ac0098073119a4de44928063092201f4bfc8b9b174e3dfc0a694871ec2022c8574ba7839e07845d0858f174d2e6e7c381cf03c22e6c5d383932a32474a7c3d13f22c6022c7c34f7fa3a647ac0458f7e9bd3004c88b490fb0263c5a009cc7107de01cc2158253021e04e44878013124a124424a807d026634f669e8de92a3251fc881808b211954667e8808b23d5440ea3f8145011643d26f4d1d320d6051486c4d3d825e34f404591d302be053480f4d3da8fe3d3c0a38f68825f47ac0af814d2049004e09c890f1a7a04bc0998013093a54646f4910302c20574c0891d2a20739b40af8ecc9bd33b5c6f4808323a6056c8354de99eae056c7e84dcda3a605840a68e889b37124424a85d89a8f440c8f84c7186a610ac2188d3f0e56607a039d5990856094c466835307da501c2188d3f03fa07c40fb87810e565d641888a0b302e0af415f80732b62366c63895ed017637346f4814d1a8d56c6ad886e8b02f0d4c21583ed086207c4aa8c2bd2aa20afabfdc1f12fcb0fbc0e24d9b8b6e366a397c35301861cba983cb93260d2d2e0f88b4aae8f26b4ba396c4a1c70e4458f40498092137c871576fae623cfa5afc83116bd5d1e4ce854b1345372e4cf96bd134214ec29b89af1b962692b10c4c512594cb602097311cbd375609c80629aa33a5c77c814d1e5d34f609c890f173d333673180891d6131c66668d3d18e2375269ec16102923542666c33d067233bc666814d19bd301e24984a30b512e7e5cf932d180e057469e532d973e5d1a964c0c3022d42d62ee861c885701342154d9fa25e3b6c0408fb296c347ac96497fa8943125cbb7442b8942094c46698170ed21db412f969f019610ac85a93791b3e4de45b082e30d9e56e45a49281089213bc8d78f01253a09fcb10528196362d141c88b7096c30b8c36791f516c213bc8f54d9f8b5607f41358d9ea16742cc8f541078b76041a215d81704be5a7c065872b05d610acc10825f2d3e032cc0b876d0ec61da439584a104a623341759281083a4cd2940d66905c60fb41f883d905921b3c031932d2502606c8fc95b92fca2d22c10d8170e560bac0fe9335083a187ac0fc10f062160762dc912c8cab119c23184df0ca943a63cc81d310ae16aa6cfd0e91b3e3a5a874d81d21d2055485b581d829204f48a552b98ef61df442c52818fe22ddc95c981d250247d2c0ec7c30f824aaa95ccb87104a2e2a5bbc7f123f24ab495c8b771e15606e5af8837103e2dfa5afcb87107a2df25aecb5d16ce161c5af57e588922dbc5968b73168a13bc41297e4b02f0d4c12f939eab732d9c5a1839116314f6e36997052b712d2e1f793da8d032d0c3408b4aae1f16bc30f565b8a021eec3a355998efa0fc469f540787da1dfc1288d3ea7b7501c0e0532d87de106c505894a922707dc48944a184be128264cc6770d0a1a0c64c511786a6045a6b5cf1d01123982661c0cb26593256b878ed317eb3a7c0448e4c973f2e7c5fa8e67029a39e25fac14527b52e7e0ad8c068e5f0c4439880a8894312845fa969f01960d4cb218011273e1cacb6c82eb05c62f3c99a83ef083601345cf44a197ea0d4c25584a1273e1cbc33a82eb05c24ce4b8b932497eb0d4c9cf872b1ad634fc1f7841b17ea09c41a9939f0e5e5a7c06596d92c8619d4acc8bcf009a2e7c649cc930cfe1a246614c93992a19f46494b9fa22e19dc3428b63039e2e7a5fac353273e1cbcb6c96432d3e19d4171804d2cb656645fa86770d0e2feaaccc04b0cde) (ReplayFast.packedGroup 6 0x4c03981c111420eec1de80631e06043c33c4043941605b45a5948d093a128c0214679ad6a2d1a123c353048e045a141c283278a39a2141c1530282399a123c67900e6228400983bb077a0efc1a981fd084a105c141968b048d1a1e0a38e88848f091c21586c30cf61a1c771863104ca3bba343c2cd1cda3b3c83a850b048a302a33dd39b04ee3ad2141c013084a19e403981c10cf63b5c14982828cf7004c21481fd00e601340e083bb077a0ea41df968b1e063cd4a8d8f232f5a32045e6867b17b919e603981c11142004c1dd83bd077e445c0fe8679048e5a2c7984679882e10941dd83bd077e5a2c33c458d8b1a163c2c48c908b1b320c2c68c7a8cf333d47988f091cfa3bc469f850b059a09146068b2c8507477413b918e80e701cc0fe83530506045a314c3ef07da2caa2c3c15d09f10a0e03981fd1c6601340e0801306a60bac06183050316187c213841917362dcc99c8c928317016402080390c3e10645cd934904de4d9c24d824280e7004c1de83bb077e0a0c1238e33009a0ea40c58bd317f22f745df8bf717da2c8441987550a9e078427680730c1a24444a8418b80260ef41dd83bf0506091c719804d07520dfc1a982eb0b0e2f4458c8bb9179a2f645eb87a30eb220cc2a587c9129e252449d88bb0f12062c33c8b8f17aa0fbc99c458780260ef41dd83bf0506091c71981c107520d4c17586290cf611242c3842522a2023c94b45878382161a33dc24717b62f8c5dd8be10aaa20cc3a986d712762c6c4a780728b0f161c92046298cf61a1c5928be117de2fec22481e12672105c8a842839c6601344508013077a0ea41df82830856017c5ae8629089210ac35f92068c532dac5b88b4516de1554314868711665bac36b4cef81224a72141c1c111420a0c02e81c11142004c17590af1bd247740468cef04fa45ec20b97329bd337a48d050af8382004c212804104be446c0408f9c9c671d8c3bd801306a65b843cc841904b634fa677ce3304fa33ba606d0af181a162460550af8b1e16346044bf1817646b25d3d14324ba023c7774b819d6e3e4c040911485070a0c914442b974e10aa123c247215e2e045f850af8b1e16345ed5047a01e020c79a4de9a3923cc413b8ec0970316245f143599d56024c78b424b811a023c6da41c180260ef41a982eb170207f45be835904960c2487481c1083201345cdd3390d3d07065c081fd1bd20702125cb8103fa445a0e0cb8103fa004c1d48353038205b408b41c180260efc5c081fd16fa0ef42d7849318e201f41a990470c1e045c06181c1287a2e6c01c824b00fd2e6e0098b8103fa0eecb308c9483830fbc5cd81c084970fb4125505b9d7a0224725504780260efc5c081fd16fa0ef41ac8c7100fa12841a981170c3a213c20c88571f121dfc026869e9f13004c18480c307520efc1a982eb042a566c823965a9987020c7cf4359970207f41a992c906b12e6e020843886b30d4c00983bf077a2e040fe8b7d18e22e6c3c096bd06b20c146614b9b80260efc1de8b8103fa2df403e83a917361df4857849520b601047c48b4b0bb9416e1a98013170207f419e905aa15f0d4c00983bf170207f45be83bd17360cf42d7856b1f12416e08b830504dd3e260fe84270c392e6e5c081fd17360fc41a9884f08720bac99a4b9b80262e040fe835317360c2408b4e779c4e3c1a5cdc013077e0ef45c081fd16fa31c403e84a107520d4c1758b9b042a0fbc20c90b51bd315ac30e410982124e6a10ac44705d634fca4b82150049330e1218d3f082a09ba638c499095216ba5cdd48b2cb52e0600983bd077e16ac91c825500260ef41df85ab019e0bac5c084172b8e4d0a5c0c013077a0efc5be85aa957f416c902499b860a085c55f4157a20a266c74b8157216d2df61a980cf022d2de6182811696ef0684a664b7396e6020c0468f889337266c8824b73a28602047e34b4999a2336c0498cea968f3aac78b80891cb5266e0a0814b1d59010e021899a9663579484580911ced2c3673c908d012241aa4dec9bd0296051c74049bd9e6a050c85244ab893212ac36a499b866a0cf44cd49ad9cee5b04791499b80b2092c9b34999811e02440428f7c922759246cd966f0bb1228600983bf07761b3a2c3c091252d10ae5c08b6d0b0e2de2009c3530856004c19a8431021e0954b4f48218932124c121472f81763f0a1b5c1192a25062e1f2836a80e70e4c4de401380e619d4b708073122620840c5872f002610ac33a835304de012c0268239045e094c1518687135e26b401242a39352004401242539332266c01240738856094c63883ef067201cc17588a128660d4c1518b0d165700e403b4b0d84ca32624d3c6e32bc12286215825311424f8a466c1fd10aa10da450c10f086d18a65b5883316dd094e1298821085608d414d4253922620840c5801300e656642158253165618bc4508b0d134e23340fe84370d9e206c3148b270d7e478a314c6290d865694778462996521b8c9ef86bd0c521c7a466c8cd250218bc2d58b471662161c8ee4b31964e3b2c36795a4904f152c4138b9a934f2cac1298013122620840c5842b2b3201cc45082d3161922863178b3116922c9c5948b15164a20744508949134d2d263678b33a3a652048fa4b31a3a618bc59894810d9e47d2598d6d906a61d8c1888987131208bc0258abe9657)) (q (ReplayFast.packedGroup 6 0x1d0c3998ce71c0e097c14885210ca635f470b8637174922366ac8081104336240208d0e8f9302046b247c79c42148471747b78aca53623acc6b1053d1ce663a97a918f11bae0fa80788daf33fc70946c39af234646c087c50a1632ba340ccff1bed19e632c8a728c9b024466e45ab85d60bc49ab454f811a339a2a2cce7011a359220acfed15ee37b2125ce170496105466c85451a1e339c0408d650b0637822a2c331065e0c941998d0120e91056020841484973324125809108cd145e67f8d92894311c4ba24467ad6a378220ad6b51b55092eb5a8ce080e71bb440940138026043cb72807280873c8c04892de8027004c1a98b790085061e1258b488097475413e8ece80871054009804b084e010c71980730eda0eec1de83bf06a64eac91c81870942145c233803d2b32216228bd7472d8a26c433c89e513d2152c4f944a1888e129410a446786a601cc9d580c3004a119c312876d0ca1119e02180130096106471983bf05d621643be947088af0224727441580260eec1de80628753111424985ad0a350da61b48b5f16f50da641e8837170d0d66020862908710aae1558e692f063d1a155c2ab1c8a022473a42abaf06023c7a941578f762aea025c0730eda004c1dd83bf06a60bac11c96e500960d6491c80c302ae0aac13584390c52004c1de83bf008648e42d595990776018c71980730eda0bac1b4974715a250844d890468557365c327415786b2012c24c8493004a0da4312843904d61942021c0730eda004c1dd83bd077e0d4c17581fd16fa010c11c96e50186055c155804b06b25c3c24c83690926009421c862504d619321b4c339082a30dc0124359866a095c21c42ab82ae01ccb7280c304721db425484a30ca61894b1e415780260efc1de83bb03fa2df402181570c3d085624986d30ca5055e250945480fb1e9c15540699ffe39940478f8e808701ccb7280c306a6004c20c82eb267201f410a80690b1e109c0fe8b7d07760ef4031804315122a2c5ef824305b2017c66d8d3e8087004c1de83bb00c601ccb7280c306a6013411c841905d64ce403e821500d2163c2bf884f103607f45be8e330eda0ea41df837f06b234fca3884150086090c0ab867d15190d66031858f0f02119c1ac851706d2312c6238c5108ae15146fe4517996232945f28c8508ae1514787436987ce1b7ca8988bf2b990d660a0814b19a101a6009841903fa2df403983bf00d22a4454996e50186090c69f87370096266a034c013077e0ea40348a491c663164523841900e60d4c17593392dca013462b80c31892090c2a78d3f0f02119c1b48c5280d3213c009841903fa38cc1df8069198e0d6469f87810efe32e4662853b009a326c233836988ae37f21acc353022e004c1df8ad515ae030c1214069842a01f442780130832109c40d81fd00e60eec1de837f07ce1e9c1b487f912b222f4a8981410296051c1ac85171a7e5b9412280c30dd620840348eb08a2f1db439b8d1719a20c1428b4359802610641a9835886d31b8c36f801307760ef41df835306b2303c1228d3f17fa0b6402f806319b50d661759338842b0bac1a9801306fe0efc1d483bd077638cc0fe8b7d103610644278359042a2c9458d8b2716521d2c3d183e706d224dc4ab87f927be1b7c588940716450da65929339009a2c641b48f60842b1a04175835300260dfc1df83a9077a0eec71981fd16fa206c20c884f06b21b0c5c38b7117162c2c10a8937267201341b48f6116cd08563d383e71176255c10a87f9166a1b7ca038b848d871e8c36087c716161d2c5b746819292255c175835300260dfc1df83a9077a0eec71981fd16fa206c20c884f06b21b0c3408b2907ce573499c86df16451b0e5c5933907ce1e9c3fc86df17091a064a4895705d60d4c009837f077e0ea41de83bb1c6607f45be881b0832213c1ac842700e61db499c82392dca0134061868117062e241f386df2b991a064a7893b0e960da43c48dcb05b250841218c372c790da63448b6286b32c545a78b51168a2d3436087a116161f1c4a7893b267201345a186811ec108561f1836880fb07f41a9811700260eec1de806306b2004c182884f083207f45be80730eda0eec1de83bf0942183ca2a807d0e6e194a03ec013077e0ef4638807d09420c1406180730eda0d4c175821529163e2432643598d8607f41ac4415ad7a10521acc359012202348b146c38026109c8ee46799dae477413a918e8b1b476c8ec847923a9145e3db865288570fc41874415888e124c9ed865285070904155424787e2213421c41c1805e526428592c0831722341418e931cf204ec75540cf9d1a3c0c0a38e7280e701cc91c8255019e1dbc0e08247031634fa125c24b1aba02446b34247802601cc0678353082e045a0c5c7390a2d05b62c68b5c80e7091c009830500e622841dd83bd05d6018c215816d03161054b5a8d6b0c6e416a20acf0101263b8c20a9334885719e4123801307760ef4031830500e62284215816c8cf3043c123442b9d5e3a9431b8e9c831733d4669863719c505b600983bf077a05b421581fd048e0eec031804d060a030c03981c107520d4c1758e3303162d2c50586791d4a3aa4741850516da2e8c08d8c4e8cf31b0c33c8e8d1ca605040cc8b088cf319e42828e908d872db40e78ba28cf305045b68b090a0a066472c416d848e) (q (ReplayFast.packedGroup 6 0x15d4c0241d584f6476207ec0df03aa03f2081c0e1069a151c081877299eb489496f85e725c1338601f903a968f3c5c7558b47012601047754cd59d1e39d40a38f1696b71c3c381927c969f2d6c1c08399169d334e0ad87f49993016c2b8953a95f7159c0a38afa998f18446a04cc58bf65daa003c5ed000d32e606d95f901a50bc617880a72d0932c638a91e696a32d44811907c995f12dcb3d4c57896e55625c1cc57170605540ac81511cf132965c293b70dd1328e25b95fb2931327e2b9968497ff15d4b424bf38a1242325f7cbff17e620945f74c9ba3f209e48f34c93ae623f1a5ffc82b107a2ffa338c3350cde4ea2313c66f0ce2189c40784e30ddd03fe1a480ff08213226b70938101ad321e64393b7191131e61e68c7899231944145864a94eb0044342868314e93216075980c99032754b6f4c7ba2da0594790488786ba221a343cb510d0e3baa1f4c3e905a65f8a63cc5a529a931c61f781ed086131661a397f6966b02c45c541d1966a07449c84bb986965fdc9eb8bb898af40d45c18e6902be3aaa629c7af0fe5314650a883514252e0e628907717063bda628d0351d45313e02d803b2ea1312e9348041200d239eae188e6989321a407e4c47a83e0c5a61cc74f2349303e1f682e10871303635f91f498170d14056875707464ee25fec1db00de3e0a446c2fb111a18ea18dc53d01c20c6a5fdc1df062d2fdea718bed8d92524a5f2c5a526d12f8e09283f507710f261e497f897c30ed44574bdf859e0f742084bd98072013a5ebc2352d192f561ab82e308652f4e0fb9450977f0d5c171843097771a0c10f8a2697730f742054ba5869e0eec2184ba3846a4e7a5cdc34b08224f5cbfb4b8f8dc21e34bea8720968b552423449ad935a050c5a2478f8ab24f443c74b8b868a14e25c4c58f2051271e05980af12d525964e389d10a8e259209dd3f302863a9409d8e8c8f1f15643c74b87869e0eec2194b858dd209443774b8382a605647384b7faf1e19bc223802496fb1a9c3744b7981ce5fea5b9d2ab255246ca33dc2a92411042633d81091db92cce59995a504f63b2a33dc1090cf52dc6316935896cf1f7c18282952d11221e122888696bb1854b744b4996ba54ca0a7c7612d49050e0a190c916a2053c0a190ad02b62d7c02080851ed201047b780ab2f0a2d225b1c42928b52d7e0a1809121852d7691995a096a305740a190f50122436402080851ee12d36237950a969743942c191f4969355bc7b547b98e7a1cb43dc94c4968b42640a5902696870cac19381c8966b02cc17e48278e9e16d44134b2d81ce0ff499c4b29864e0cac0f7812503892c9eb3180d48c5b15b4254849d0c592c9658c86d296470a54bb24b218ece144a58dc7cb0fae2aea58cc7d30fca2aea188c76906212c5604d85670a1653f446888d7268222049ae94368fdb1eac3f645cd8b9a59da588c56509ae56a2585c50b087e164c47c88fd10ce235435094e72931158607d8560961315dc0984af78fe25f046574ad5a8263df2568c3c108692afe0458f8a952302448934a8d88fa542a544ca89171220bc5bd4a89905221045bf446180ae1182542ce430389291e26485210bd216fa505c62f2a0527ce35396e293cb12dcc0049b1ad7201e24cdc091223d256605d899892a300ac0a585672be9253e385912e92931f4c3a3490b8d4e1864a2c861e91e3014c98d450d8a7a038430e8617039a15fc28641078e9e14ec08388f10ee523b61ad879691c70d6c42b8dc4917f0fe4a65488787f25cba0f3c7611e5104160f284ed020904060f383e1105e04043fd8957110d22f63b196dc915f04949ca43138ec60d5418940f581ea58e2449c2e32d59223648688ae90431d849c543b98772564a243c48b090e178428285908dbb148424584890bd2208448586dd0b79208623985210912238c85847c98f9200eca3847c9809e096c9a147c799fe37823a2c59f0a251d0e32894f28e7f1a8c26d88ec882b145c39f8d8900821ac420a85831ab21d14687441599aa10546c4829104d61d0a3a2ce170b061f223a1c8931b411cfe20a8de10df233fa20acd8f0a2e105439f87431ab2364a3a1cd892c9a160c66a8d8904be5754b8a969500ca364c39987450a361d0c35886530f8e377c6d747c79a3a3664a7e88d726ba35c428582eb0c6e30bc17c84f1214e350a39fc4151b1238646ac825f2c9a160c6c38d5519ee5754b8a969500ca381469c8ddb1c6a11b4a7444159b12010441084151c3237cc68a8e3f19fe014c2c18cf72baa5c540328e051a7238d4361c46d150910566c4841519aa1b0c2c185168d8736240208d0b1bc110566c7873f1b125a54399829100ca1fcc3a1888d0ca6385cb8a82eb082a47ac6938d7d1c160be431b87c5187110566c482911c2e1cfcb4a873300ca1fccb8a87450a361d0c44686532baa1f1c20a86c31b1a22f43858d32917b1ccc3a2851b05d60be4617870b157d1f1e25c87330e8a146c19985351b1201046ef8d2f117a1f1c7118e2f1a62360c8f885f502be18dc3e296708f8f34bc25c87c71bf637fc6928dcf0bd215940af95f28f8f14843e38d131a56014c54248bd993e1af465148b3a9ba4cc2446c25f1b1120864108d59111a228667395d51bed22364468d64904335946ac8e0f1a7635644468821033a1d1419984550a6a3624020832f0392) (ReplayFast.packedGroup 6 0x1fc6f686b118f6111c221932b07f6296c16195bf0c421b6431c8917123e196c18c83210e8a102452f47458b66111441e8a550b8e29444a68a4f0cf71d9c3a24645827a37f463d867b1b410b463bd84a50926111c00e849b0f5e4a1cbbc407f827a37f463d82d100fe2804322867b18a1191663d882d142e1df4252849b16320cbc16186ed107e1a4c509407f85a204f463d807f0c8a36ac3bd8e688c8b1ac43be8e8080ff04f46fe8dff18f6005c24d8c0f0cf6191403f881d10462b3c420882915623e8456b482398f620ec41a88231f422b4a40ecc7b14c6297c40e883314ce3e8452a42d1827a37f46ff8c7b05a2303c33d8c511a9e191233dc4a509261a6436646459f4e19ec8ea42d199c631ec6ff8dfd027a2d0468697c91bfe31ec1688d910c8a100c8cc8843092624949bf81ef1c5e418a6c8ca0105a64752168d23705a20b4c50042d198f620fc16884091425343668691e89a8b0b6c5004d0d9a1a005c24d807f14022704169806f1f75343620191d49683005c24d829b1a8a39cc6c889e113ea5f24420882913d627e4aa7933d13ba01fc6aa8b4099c709946fe46458806101489b413d9bfa37fc25284a3092611141ab8645027a10cc19c832f07e20fac3dd93f10d9904f66ff91d519c600843228d910756128c1e0813505320d5c6ff8d8f1d9e431c09e84171a1a091415e953528c534366a79624981f1294249849b0dda1a3c366413d86ae005c24d91230872303c09e83ef130a01fc0cc8fa699c719146c882991bfe126c3bf8339067a1df46d68b7d057e338c6a780831a19364625284930da519161ab8dfd1bfe191421986b11b223a063e38b189ce7129424986990da11916132832f06722c6463d8dff07e210dc1f7849b0c8a5fe42238443094a124c00e9287066e128c222829b124a4dfc0e98531281207dc28a85dd124e4c1c93f91b120f638be17c8a248c8b129424986d10c8a1a646e784931c5d39a66c78b18907720d441d8aac9a9f005c6a74e678126455271fc32926f538ee223844327f2296a71cc44708864fe455c4e358b8e14b2719cac70d062ae2338c4a5088e126c221867095771df43d48aba9c5f019c6a2cd451dea3b8c1398eba98a331445004e238ebe1942710cac7104a2b2a702ca13106228526ffc26b1bfb37b490242df894a124c36982df1b4137ee2528493281937ce19287330f2d37b663d871523f9377e6ef8aad10622ac26f4c4a3004207acb894ddf906e20f45674ddb94da20dc53c4dcf93f220944fa4dcb8bfe29526d5cdab105a20fc5694daf904a285a6d5ca67104a297a6d0cd9914c620c452f4d99907e20e45674d97907e2ab26c9cd93106220e44d781fb14bd364e4d98acf03f620fc5314d8d86ae303a6c3c493088e11143ea93ba9b07128c24d96bd0bb93606124867280d33604034804123ce024c0488eb29b0302140448eb298f731ec90d4d7d8926019c49282912d5933de51a899719ee0e2cbfc8a1c9af30a740334d7185f258fa6b5c76f0629357650e838d146933ee2d080cd0a2931ee67d91e718f644d404480411f71355669c89e10712287269cc3830702276a698cd3113ba0e845244d3187120e344fb4cfd8926019c1e0892499f731ec04991348443002c110496792ce262405689da98f7482c63d91e7094a124c223849b0886486c6ae84af19fa33ec02e806526fe019c4929691125a0a440b291f91ad601046c093f905ba355437680351a62536c69c90aa9a63473c37a91d099f73b8467e921b18f6479c67d80412ede021437f901899f733f490d8d5d18f6479c00b93bd2ed2126c25284470886097c9fc8cfa964b1294249828f164933f663d826b23cd33ee37682dd204131ee0e68493088635e467d8f2125424b1c032937f124a4bcc84b8c7b02fa43fc8fc8d7d1a5533ee6bc849319f63c2c032937f124a4ab484092a70a2a17d42838a8305b607ec5274cfb892635c467d806526fe429484e85f519fa022ca9b8f5e99fb141430b8515150533ee6b88d791aba360469884a5088e111400e80170936110c67e8cfb1d02512c795869b1b063ce429685e90a422a6438986172a2a3d0a6c1cd792a6e022c7324d719af2360c67d8cfd1a62005c24d808b1ae239926c1cd31002e126c0328d831c7238ec045900f2b065d3c03c4d83892624940b28d5d02fa47e469590ce9b03124c2218f1325260194b54892526fe4b54878817d211234ac8fc4d7d88de4ba26bcc0911c3a387c69880170936020c7ff8d7180f2390cba74d5d888635749498473254d3576236847925a534c66ae8d3125421c6495a4d318886124c6b58d31095e11ec0458ee10592124c03296a9124a4dfc033817d04e247e46aa80bb22ba35c40188d7305f241826b5c49308864c0479f92dd095e0194b54892526fe11b498a910d027205f46b590a89a633c8496380652d5224949bf847125e643fc09c817d1a62425a6b8c4931d920194b54892526fe019c14c91cb218204e48278d6b9a4a47e26aec091243535567af900f1a563de26a1d51b01ad34fe3a787889a73444498b8d2b828a34aa699ca831a3a2a3a698d1f91a5712dc692c02f1629347622284430ab215044b8966714f9345e3b2864a9a2b14144a84be989762fa2689c4450042043cb4d4d0b8b6a26d2680c08323cd33de4cb8a350726298a13dc4e500b2)))) (q (q (ReplayFast.packedGroup 6 0x29dc0f9807f18f61294249844305c6191436986c104d64e8a1f2c83115a50ebe9ba8e3487534dd41d481e703e60d5403f83af235638d21d7c0ad03e60d6c1238017009e09ac49e43a983e60d6c056835518f60ebc12383a90ec209ac47643a998f60ea46ed93eb00fe31ec41b8e2f15050ea605681f306b631ec1aa83af048e0b2420a83f10ef6129425184450936110c1d488f32cce1e64348872d0856204c2ea86ed01ce460a1d4c1f306b6371463d83a907ca1a749df43e5906e28921d4c2f3015a07cc1ad8c7b06aa0ebc123877b07e210d41648415164a128c24980210b4e035c41b8a8312ee02c41f287350f7e269456883a910822474826821f154d0f9685086bd0e122a9c34b909e83e720e463d81f31b1e20e41f28409a6ea29321f2c83903ce293c03f844927d629621d2c1a121590e4611c865085d3111406885a11bfd08fe2248a4e815b20e411f8c7b015a07ce41b8a54815b0d5441c823f14ce02b40f38c51149e29443aa81f303f225bc17486112a3628741a280b10a190ba60fc81e70042350c0f38a4f03f225bc29e8755039a31eca8d8a1d068a0c6c0588889213222ac3e1940083e708fc41c80ad03ce293c1aa8a6718a229442518493002e126c01089970b5e163c174951b127a07cc50e80d90cea01e449280b31eae39e40418e0920d50ba64cb8a4f004225bc06a80af0a7a426211fc0ad06aa128c249802106b60e440f381fb03fa10242d780d5074a10941749723047d0ba6249892503ce128c2d783552a362a544da8a310b1e02cc551423f884a105c1bf81fb0042079c0fe84a303ea04c4204835b0ef6005c62880f7068208fc9ec83e52a360ba21f2c1e7039a546c4df896d143228e44c98a3b01be14f460542e980420354251813105d226ec4b5898f1442046c0578b8885d30ba401080d50926249441a89c71546163c4b889c514fa0d1406f8b8b07ca1d8a551d7b31cf120d6174899f130a258c4d083e5068a037c59a87638ef24d121d2c1fb004207f406a8493124a128c0fa81310ef6005c5cf89b507e2509c62882c901ee105499a4391815a0d5425184450936110c1c88337065e0fc41f783eb02ae105c55a8a4b13ae17643b1853514622a8c1c694ce874311143b0851a87230e4405683a52e6e31ec1d484a509261b4c1d08108875320dc4f543a5872202b41ad843318f6128c24983c1170e16b441a83a9106e26946a78735211a1c6c835439187220b8cb9b439185c60e941c843af906e2ad21d2c0ad0743546c4204391894a124c3698425015a0d6c1aa84a300425b641d0954f072207dc0f681371b8a128c249802107490e462128355094a124c36980ad2db20e84aa784a30b5a20d41c843a581ae169c0c943a193f228c41d083ae8723128c010813507220ebc1c9cb9f13110e461c88989072627721c8c3a50722264a458c83118f514e609c8021094604c41f58493124a22c41be87b513f2275c50b806f0a7122c61f583ab270502b663d8831015914e602f82cd1c9d0b7e08d806f1c8e050c7a240ad86aa20e4252849314be2b4c1f880ad069e0b7c5c3843313ea5cdc1de89af00be1b4c36082d91de10b7e41c8a5f18f614e441c8a5f084a0d545698c7b135e1d146ef81f5081218e44e89337148a046c1c98f691d1601bc5a582df1c0914e60fd8dde815b28b441c8a5f18f602b46ef435598f60d5440f40ad839a07d40fe81fb13a225fc4d780df068a02b41d18539189222c2549c3570871055e25284a306720fac0ab4933888a24ca40fc825103e2b3a1aac07f18f62c6468681e7152636648d583551581366640f8c7a9527207c5494d0d903e20ac5584b19907231ec40f8a62907336649f58d0d00fe31ec560883903ce2a4c1aac4491cd1079e222802103ce1d846e28b1906aa21aa734d37514f138d653d8ac508922a5258cc4450b422c626cccd9918f538be2248aa69bff1dbc28d4d4f944a02cc54149c7938e2884056897099df338c67748399072353a414c82928f918e62518021026a18e40984dfd8ece11142894ded8a7625bcb5e8a509b431c4420a4d9190862ab26c7cda118f5338e421882d156921060118ce2905f210c6cb4829905e2ad44148aac905f21044178ad29a9f210c5584d0d907231ea677c82b14cd338e9f5823c98a311142218e3496a31db43294b4181ce172c0e44b198ec2144a48ec447123925e64218c7a923b1d7c3294917888e1a6432548c983b22322435c0d30a3120ee3b384450a310ea62518761075120d663d802101a603640fe81e71bbd20ce1df936080ff31ec03f870f23f901fe03f92069047129424d881d87da5c5a3adc6bd13dd1d1624989248dd727dc322c83113e9012e02592068c73172c1ba462199de3c22067cb51019d102600b849b0dd50c86547882515290c6691d8473247d0b0e1fb93d8827b14ec54c407f8c8a1024161864500fe37f46f686b118f61294249844708860c6409e932b0da21a7c37883c9107e111455e8ac7148a28b4421862106860e043ad8aad0c722474435897901560c8454787670b3e146a190c0b1009a25fa09ecc7b027a36aa18cc13d18f636ac3228dfd0d6211143be87a90f8e4fc2161c645027a37f463d84a5092611141618e731b561df43d486d11b1e4fc2161c13d0c8a31ec16184091b550b0e09e8645079228743648a590eb6) (q (ReplayFast.packedGroup 6 0x57942368679010a3bb45e098130aca14e233cce4f1f8a3f0c9fd85650a425acc46842c380e6126c00b9367015a476442586130cb21854249892500ce05949bf81ef02fa0b0c5eb91d3115e2e2c03797b71ece2d6c7e18d2b1e99196622184450a5a124c7de924d24a2021477289252d5207e40f790d3034225921d0c0730936005c9b3811b015a47643be84a50926110c43081f30dda19647de923b010a3b9449280652d524dfc0be924f05860e8483291d30a1628e41c38a4e8cb302b443081f30d0a01cc25284930cf21a2436687270cb21c2c93e4727ae5249e233ccd890d3a1f222e4c443249648f43c8925d0d76120c33c4539940e01bca6c411b8936005c9b38073142a0b4c08d875514c60f7439387770eaa285416984a509363efc03789d30b9221840f986ed0a722b222e4c4432496184c92b85c9116a496a3bbc1cd1036110c27784f114f22ac44258483159e19d434d8c0a8e4f298c1ee875510360b4c03984431192274c3bb9139227613bc2788a791562314442585cb009a2a845679141039226040708b9b0a420cec3938ac12c3e2b2245ac52115411dde0f181e913022d04558411b942a0b4c24d801726ce01cc1ab811b109e2ac42788fbf00de274c3bb8431227633f40408ee68eef01cc2518493085207b48e989b3124a16b4773816124b1046e1ab8a1505a6126c00b936700e612942498c7b0872046c56781f327d61bb456486cd154614e63709260823731ec50a82d30fee1e0c6ef81fb03ea364c31c89d30a7201bc524811b1ecd1c9e0f1834d0eee09041678bdf116a232c393893b1b0d25ce52a8a09119227222a6cd3312e6154c2a68aac92e725dc568897e8ab315644b98d4f12e115662ac8d4f0a862a0a2acca990a9a29f22a0c5411b0a2a642ac8a9e8a8325dc4bf854112e537fe25184450936110c296853101e617626edc0b1020537661229678883310641504dc5868e599455b4d319a62276a6d1c445088603cc29a4d998946008409b8c710269363e56985b51559361e1a687728eaf1d5c3a58a2c9b0b151c2a18aac9a9f14f429b89769a87005c24d93ad039609149b34d1d93624d9a686c1f1030e221a5e9c493124a33f45e94cf38dca578253dc04d14f533be67781e303ca2952677c96f03d225da648c26505493126bd882c0988f4d9c7219462987348f431b925e982311e49264c0b86961044465893b0f161d2c3a68ac096b73eec2368fbe965b1114221946090732b0452c8abd139628a23aac839015a298a1aac0ad06aa2b5a33fc0ad103625ec5438a5914521d540f183490cfd1a262528493088e2cb43af823716b519fe1cc80b1188d01ce0398443088e19d49fc825f0cfe06f4605468589e22aa233fc6750cfe1a243428ac7165a38e2605c67514e619f433b8a77165a29c25adc6d30c9501ce1358072964b13bc88e48af815a28041cc838713f627fc2078b5a80e7129424980730d9a48bc24d84a50886111c9fc8c0b05ba1bb400b936705c601cc24986cd18222b0455c8a59141a1b84809806f139a2c942498925051a22bc945838714813046221844727f2124c35e8ac9142a1b849598b25125a3fb2605c073094a124c366806718161d6e608875b13ed304636086bf1581302e79d804108864b64958959125f901ce2528493088e126c2218c0b103620e4056835514c62b5c17182e107e21b4c03993f90c961bb4396881280e7129424d82610d1e538c0394c0b9822111c221938504d6302c64887490906110c22393f918721aec277929a987329dc61c8a729817129424986d3181530e616482e305ba2934501834b0dc21e2c655871e982309ac3588c0b84be193a5f5c1e50f1d2e2e4df838d13752e263708aca970f1dec5474b5d87320e1c50c4b5baa9e216a5a5c6bd26052cd6b4381c8965b111c7114b25802e126c22182a70dc24d9c95990852ed23cf23ccc02d0f312c662378da28b5716acbb6473586661cd2384c15f0e11055e1f8815695c7177c67749178ebe245a568c54b1a392a96a8e8d8695471c6c5ad496d86ba2cb249ec18116b9247614796d2852f131c14b4655807e19522c5c34d0b150e761ce8bea91db20b4bd448e589a25942286c0fb0a190d6e1a68c38848f0d6c12348b190aa55b22e6c4fb0b99226e1f89748815b1ef4056489387f60b12448c2eb1bb1222669495069083051cb4b411f80aa047a41bc4b7238920d601388908f8300bc679479984fe226a3b1c0311ae51d1625b95f48e6b0cac8de4709897a580237bc26521dd1bae24b95748d230504be94645828259fa312c25f1b09183e30791c680eb12f403a458f8c4a2b8a0b9c77b02e514360178aa487cb110447243b1ae764f321d4c2732b9d0a1e0fa89d283e7111c22197ec815b31ec1d48ddf18f620c40f98c7b06aa0ea41f283f1015a2a4c0f984a509260a1c17186d2850f07cc0568493050e1d144498066850f1434235807f002e163c24d93672ed20ea463d8e0506aa0f940f984a5088e110c14386750e121bf47308f4100de1bb44e8866f0b960cec60842878a1a11ac03f80170b1e126c9b39769075231ec05684a507621f0437b86bd0d821c3c55e86eb1e3e1bb4346864f050e3be22c7c1f305c2163a1d8ce090761163e1d481f318f60d541f283f1015a2a4a286c3a903e602b41aa8c7b07ca0fc454983a91162) (ReplayFast.packedGroup 6 0xb1403c877d02362b3c33e835514f21a6c24143559b12110c23596b724a508ae08c844708864ca456480730456046c567867d06aa49ec34d8a7909de49821aac22b0232091403984a3002e126c01082d905b627dc5319489046e0d5ca22826f00f21a6c57e8a79009e04d42778b791c363864aaf422b82320914039822b05b659e45314287846a28ba115c119088e110c9948ac9158219dc25284930d9a01cc924927d24f618dc13291a882af207c1f387a711de32d208cc073094a126c08c86ef03860d5440d8157023608ac50a8ac915822b5c16986e30cee2e3c93d84ef0d3a29e2115c4a50926055c08d86cd0936046437781c300e608ac29c82871596285c2dd8ac4850f01cc24d84a502321bbc0e181570236124c366822b0a720a1c371927d0d7a498427797290d3a29c2143ca0f141a1b7c206422b894a124c366835509361bbc039885704560f8c5048a0f141a1b7c2788b4a84572ad41b68a1682af04641aa849b094a1bbc0e1801726ce01cc249885b10b2055c366822b050e2b2c50b8ac505a616ee370840c850f206c24d801726ce0a1c5078a0d0b761b7c35e901724fa021c8c242878f420a1c55c82d30dc6103635e927c850f33cc4ad89210dca0b4c3c68fcb157a01bc33e89cd07d207d4044914684570d5440d849b094a1bbc50a8ac915822b5c16986df0cee2e3c7e5808900de0a1c8a341578936129408c86ef0386005c9b3807310b2055c50a8ac9081a2b3a0abc11910b2206c24d84a50dde070c00b936700e608ac19783d902ae0fbc3b685c70b922b2c2068ad28b93070c2e489cf05a61b8c33cc06f1f9517263d08cf312ba229416993268b8f285c5098a0f13f61b7cae685558cfa255465a422b90360d5c24d84a50dde070c00b93670b8e285c5098a0f0dbe1e8433e85bb08620dfc67e855505b227645d2823713f61d6411545bb8946124c2228021088610a4309861503f607d42968925131604c44dc8a070b76351a2e3c49b094a1bbc00b93670b8d15567e58555228d171e1ab81c305a61724370840d1f9601bc2e389d08b930b4c56586e31f9601bc4e785c783ea10c48a38cfd0aab0204779440d85a61b8433e927b1f961a6c037926109de02244e181f5228d046e34c8688823304641f887550236212c404880710360fdc01084a307fa04dc1ec849b002e4d9c03985390aaa17245008a151426171c4dc89ff03b22e6c2068a0d0d365ca22e4d42303861d5440d89d3138226fc4e789d109de19f41c386e113862ee493d869b1399155629c849b002e4d9c1bcd0d524c23efc92d81a1055226e208dc77d02320cbc223844507e21d544018747100e070c03988610d0a14e432185c924c104663be8073094a111c24d8443023602b440d8119109e21341bc86d90dda1ffc124866f0cea1a543478c0f0c8619e41698a091426280c50685550d7a53e4655871c8cf302b440d8447088a3624390925f0e8e24bc35e8749127629c45538abd0aaa1e22321c4ef09e229b22e3c4ef14050de608d80ad0232213c426877d06f22064a7b872d0c86171c2788a088c87070c1f180ad0936005c9b380731426283c4ff867d0c8619e47df464386ae02b424d801726ce0b644ec864319fa10a4a37874b810e020c7534643a3d60e345d189fa86f3070c039811b015a0464427884d0efa126c00b93671002171c5048a13141e13c433e864324c23ff416c8087010627648b58f1f08520de2321c49b002e4d9c03984a50926111c222874b1a1e3efc7fc87470df6190c7fd474b86ae02b424d801726ce01cc33c86fb05b2020c4ec874b19fa10c41bcc37923d51d2e2528493088e111466c8f1b279e46b2321c6430d990de6249892526fe0594ba5837913f60e344ff467986ae01cc92e8679086201cc6c484a509261f24132869b233a1b3461c8a0c8cf333f421486599dce020489d45c783860f8a154cfab055247621f1c49b002e4d9c039849305a60db455486e124c23f2c042808900de3bcc8a389c903da24921b6c2d3058713c48ec41c3888e110c6c041198236126c00b936700e6110c29c82c30cb2232408c8f7b227201bc4e081c32282368c52885212279070e2e5913b09e2295208cc0731b1202b422181190eee29cc52681258efa005c010844309061a14a38804d0b96171c07b4119888619e44b28fc1015a206c03789c10392070c073811919de25bc42581dd14be265c3a58d87024a24dc51a88bb0f460f8c1b64965888a110c2968a510a423f14044925a9193196429c82c30936005c9b380731192126c00b93670886447c4b2867914e72d6c0448a49a47a11bc92b4965a23e078c3be91d91b12126c00b9367094a02244b286ed1f96292402686e114e52926370897c92cb111c22182490cde1a54b5b89c2916b0924457c6950cdd1dde89c86799f7a022492546598a720b0c24d801726ce01cc2218a010cf244e40ec81e9115e196233cca010a720b0c08d80ad00e619e43bb913d03b207a4457c9b90b9628223bbc53900e61ddc50184ef08de48f23bbc6851096171c5098a070a8e01344b446858886218434e84828cf3126c00b9367088a110c32c9141227a14842968a068cb3078c0ec896928a626e229cc2d31a890e861698a068587046c05687f70936005c9b38073088a110c8ec83a10bbe212c30986152e7e14b432c82c32c82))) (q (ReplayFast.packedGroup 6 0x374056811900e612942518447088a0bac14c823501960ed41dd867f06121d1c3dd87ff07f60b1405d980e8613037411d829901960f1c3588235069a0a8c0398493124a02b41dd867f0042128c08c83b5026a09141a8826f05d6111c24d84430f221dbc184885b0b5e4cac1fd869f024a53c41d5871319863352151c023002e008435e82a2875759049fe95e50d0e14244cf434d888e2d4214cc4a5088e1d6c11c876d0429032e175823b0d6204640398493002e08d45eb840f054a4dfc9bc9587124a032c027812507da2e92092c0dd015a046442d886107f6049430c423b894a124c2e386cd0da60a641a6835104750d3624984a50b8e037405683ab0d9a046c42d82992a9e19bc14c807323a6037425284930b8e1b3408d875707560d3408c80ad10b60fec33f881b048a111c22280172aa2518c1b68b2d0ffe1d1c3b582db0b910d3617582ed19fe19bc8f542998232037405683ab094a124c2e386cd0236216c1fd844710c21b4c33f834d048a01cc2228017057a5544a3185cb0ffe0a642a783d327420df43b58aa5034a18622a7c447088a0baca5f42998b960a6422281ef0c7609bc9f88d891aca33fc2a7463b83de0cac0e281750c3117264b78a1d14be29446ed8a4e8b8f0eac1a680dd015a046412280730926005c31d85c906560c9c1af835110b62184aa885cb053e019c2e383d6853f01cc1da829f07a605c40be81c48b8f037405683ab0b920d7c42d886106a218ec039801709360f442e385cb1651172608c824500e6124c2e48119048a01cc1a6826f0c76385c1d58493002e0a7c4928189030605f4344869d009e4ecc19b836c8d130374056867f02320914039801710b621841fd82bd2aa2557c30c43b589260ed4492829e8c7718ec8fa83ab01ba02b41af835110b6553c337467793c20e644ed463b869a04641228073053a18ea337cb5d1ab918ee24985c980ce16ea1d5c34d01ba02b408c824500e612942498447088a005c24d835707da09bc1d58e170b7624940338cfd17a62bf4218804f00f201949bf81fb0d3a1a6ca22851517ae216465087ff28c90eae08c824500e60d5c13783ed01ba02b42528493002e1b34369868f0d36013c5e9829b07da09142518017093600841d583c12aa2518c09a8b7d100a2de21aad1f5232e58d4967434d8232091403984a509260d3411b80670da60d541ab85bb8c7646b21aac493094a0d3411b86d300ce03740568119048a01cc33f91ad04c616ea1a6c0dd015a172433f8355094a124c366821902320914039849b0cee19bc11a834d03e60d7c9d485bb05790d3605684470886216c995822b069919fe3bd877d10b519de16080bb256e4a74383840c8cdf124c0118067047a46b41a885ba8b93129424986cd0232091403983570b92511431dc0bb1be216ea2e4c357094a124c3668119048a01cc24d8ca127da16ee70b8017093601e405d892b248e5a7494e4355894a124c366811900e6005c24d835507da2f4c2dd85c780f246b22ddc3ed17a6385c686436d848a129400b849b2aa2518c650888686ab099424d8017094a124c3668e1702320d543bd888700f2091403982bd0ce20b021aac4a509261b3470b80dd015a04641228073002e216c3be83fb110e55421a6c8390ea602b440d834d14b6297c50e863b11ee31621a6c75315d20d345638a2d073222321a6c753015a206c3c589cb127e28ac486863a863b08643ad82350d7a20e2143ca5905b619fa123cabd12f6151c54e422b9c6619dc33e8abc837b1ba415f40dd8886111c08c828726562b24039822b037a0b6c531831d048e2b3c33e835705b227dc2528493009a260406e82eb145e1d441a6824b0d621b3467f869b1c250d361a683ed00e6124c4928cfd15fa5ce421889d3109e073406f878f15610376567804d13020d34221844726562b2433e83ed06ae126c2528ca1048a11141a0835501ba1ffc427874715621d245f5424786ae126c2528ca1109a1a7412394271bf631ec6f9953519fa16ea18ec119037a0b6c53183ed093612941158ca1048a01cc53c84ef06da0c722ddc71123590db600b849b009e2f4c2dd8cd919ce01e4046836c8b77005c02784432d5e4d0c3a58e28863b126c1f684a519420c72143c119037a0b6c53183ed093612941158ca1048a01cc249844708861ba433783e30d1e29e436684ef050e0c766f08017009e5abc5e99640850f091405d82bc837b08ac08c824500e6129424984470936110c0de86e90cde0f8c3478a790d9a2b042778c3904ca46720dec073088606f453c84ef1492492a0dec443088e04649958ac900e6362424d84a50456328436c8493037a19d434d869d0d9a2b04567874d06aa206c18e8a63109e2ac4278925f187244743ad919d068e0a1a18ec34b2fee24dc48f95df063a2e6c0f181d91302221c4e9435587f631ec6ef8c5106a90f8e2238443115d0d56122801700421d546c6835703fa07d49d2422b823201cc2528493088e110c9948ac904561b7c56b83fb058a0d5436683e3081b02ecc07924687c701cc38386fb01764a721aac49b002e01cc08c844708864ca4564822b0dbe2b5c1fd82c500f21df412283550e0a0b6416d8c7b13ee298c11b835715fa213c13789b315621a6c0f096b7009e0db60f88d6486ab126c00b80730232111c2219329159208ac36f8ad707f6) (q (ReplayFast.packedGroup 6 0x5ca25422393de11244f140cb819601cc63d885510921294223844509360d5c13582230efe09240e1869510461bbc321829f08621f7c67e82c5849650d214fc3570a06005c24d82bd00f253c40f881ed18be37846038d2e8533005c02787c917a63362111c29900e631ec42988550a06124c00b849b00420994163822300f2568c0d281f103da368c2a680d7124a301c4d6898f135e258c4d087511bb5088e1328c7b053210a420f80731092126c25286e904d60d5c33a885509260b1414f806712323664111810913d627e44ec89dd09e21e9c1f4422399b2129416284a30926111424d82230da20cfca1c96550d36072c3218378853f09ac20f80731092126c25286e9058a01cc1328429083e09ac33a885310aa21242818493053a0a6c48c87dd26fe2f4c6ff854d2f4a0e841698a131412285c41389fe853301cc63d884909361294374826b06ae0a64132825b288a0a7c1e18bbf06720cbc58d829c853f01cc42a8493088e1114033818719b22c6ca1a8109086227ac4ec83ef09e22ff44db4299802e126c6234287954e2ab4512874d1b89032e0398c7b10a621242498447002e126c22180ad0cd6032c213842f083a2efc170806726ce367c12f822b2042345a065c07318f6214c4248287085a107c2218447015a19ac63d80cb04560a6414f925d29864bf214fd3190e4d0a6603986b105321b5c58d4299867a370c70a826f01224df467840cb80e6111c3b2864b0196194414c8b1b053e0a8eb2a8d0719b602146da429f802e126ca3193668533189466c42878886111c0398849015a19ac4298445050e08ac1ab87650c96032c32887cb0fbe061cb42832f08610a1e039801709363264721828701761f7ca414287a48a399c94d4247a47e49a431b919e8477293c0ef899e842b25c40f18a4e83e72fc492341bd81763f2a0abc1fd268d046e05d8ee282331be47794117805654ba074d19921764684a77904481bb065ca0c40cb888e19449be864a815b129400e8017093600842218b8516fe1ba2039c073094a126c08c824501ba02b411d80cb01d2086408b83ed023608dc10a815703e621340de42158d7a005c51483a3071a0a8c5208be12aa1055e056881b088e110c35e8abd1452289c33a813ba7f208aa08dc119022e0fb41ab80e90432032c11d80dd015a01cc24980670eb6046c09d8859042a02b440d84a50936110c36081570cea1c3438586f5194a498210ac0ad094600841bf84310d8207ec0fe81f50c2a034c098839282771d6c1f68219015a124c223844508864cac427813b06fe1f1421886c113d627c44fa8d3109e219f49d093370c8e1dacad992ec827702b440d813b0d82055e4ed8a2713e904ee36089f10cfa27d208bc0e90432032c11d80dd015a04642238443022e1d6c08d885b26561b04056881b13b627c44fa86770cfa289a08bc0e90476037408c824500e6129424d8237022e07cc09286e90232037411d80e9022e02b442583fb0cfe1ac41228073024a0af405d813b0c863784b57413b81ba1a140564125802e126c6244117815a111c221885b265608ac18e40e9822e03a4065823b0d62037408c824500e61294223801709360494152875b042a046c327869b0e5609b4027888700f204ec1f69343086104ee22384a50d620a943ad82150e5602b442d813b07f64d0a09dc6b1054a2d8433b8eb905022e02092c0e904761ac403984931af1045e07480cb04761ac406e8119048a01cc22382ed064a1ccc6c4826f0ca61d6c15281170cde1c4c8f54117892624946c4832f064a0ccc2228017088610c45e981fb009e14c434e85410e26381a074c23b0d6203a467e824b01d20464122807306ae09bc1f68017022e1a6c1b6804e822f037405680e9085233f408c80cb04761ac41228073094a128c249849b00421d6c1da83c1026a0a8c08b83e3009a034c09d818b017616b4a22884f0dd1045e08c824500e603a41ab826f01ba02b42148cfd04761d6c35883b5022e19d4065844708861a7c339932b0db21af455e8a291482055c562411784761ac406e80ad0232091403984a5002e126c3bd81f3109a1a743749445049626c2074c0cb04761ac406e80ad0232091403984a50946111c2228017093619fc074835f023609bc3ad869d0f220ed402783d3022e1d1c44387bb0ffe01e44494117824a362419984931a76356408b80bb1a1e48d40418ce681d3032c11d86b101ba02b408c824500e6111c221885b10c24cac1fd80e905da0ccc192873307a609bc329869f009a31440928d3b1ab21bdc7038637048d04960be824a81d303740568861019608ec3588119048a01cc00b80e9050e0ed4092875b07ae09bc34d94d6850f110c22280dd015a218407486130a5a128c249893d0232216c1fd844704761ac433f80cb048a01cc00b849b00420f4c0fc817903de145403c80f7058a0d043ff87470ee209b432740e981d20cac09280cb07a2046406e80ad10b60fec430823b0d620914039801709360af403c85cb053d0496195811901ba02b442d83fb0cfe08ec3588073076a1d6ca38864e81d3046406e80ad10b60fec11d86b10cfe032c122807304de0d0409283b501d20f5a092c0dd015a046442d83fb0196091403983d301d30af406e80ad10c219fc065823b0232005c24d89b101d21a6c09285a10d7a0a1a065c23b0d62) (ReplayFast.packedGroup 6 0x1f9c2d48223821e14620e9c42900fe01cc1e183bf0316124c06f892500fa111c222802101a6074c3b3851b0fd2088c084865312ce27bc15386371a6e34d43ea422380e601f406f8493124a0efc1e1802303a61d9c01080d3088a146c3f48447047a099432541d38042034c4cf89e7138e017c73641578042128c09a815703ea074c069899f138a28e44f389c727e907760c5807303ba21541ab843283bb062ca41818b0926037c492807d00e6005c24d81dd1506267c6038223152a13c48f5829f03e2360c03c834c853f008406a93e3138e2c340b08e748447037c0ee8c0700fa267c0c58073002e2124adf843328ee568c0d482c71a7907760ee8223053d0b1e0109490844701cc06f80210886043c0698cb3058d077641d807283a71d9c222802102ae167c069851a839f128c01087af0f9a04d44a5418b8316109c20e842f177e0b24039818b10aa1054213842f1092124c06f892500fa128c24d80210886074c4d28a8313d61d9c02f822303ba073c4bb82e11391088e22384451d4633441c787470f5e28f20e9c2c900e6062c42a8415084e1074217849301be24940e9898909e247ac18e8e9f050a088a18ec07d01be267c0c5842700e6215442484a30936008422181e503b6258c4c282e1a806174cadb8b788447359c58d916883a7128c249802103c23a7c27891eb21664c7cb85418b831631ec0e983251056209455641d383160b2420a807304461d9c55d8c7b156a20f40e98ad28447062c164841518f601f40398a83105620f454a8a8f03fb1d7455d418b8592105424980df124a01f40398447088a005c010818b05a22a544cf877d07e2226cadf863903fa4ef406c8a2105c2109411142e1b0322e7c51c861107162d82168c0730533111433d418b8fee0b2420a8c7b0926037c492807d00e6128c22384450042209414c83bf075a0f0c212813505a21f5417088e328e6267c06b818a85c3111417042d1904a1fdc2498925094a126c3bf877b194238844d78dcf0dbe017c67c429980e60b4414c87f085c32c8419042d180fa01cc2cf831c85330b2420a807d00e612942498447003a126c14c859f170e4a1a14cc2c9082a124c06f892500fa01cc251802105322a3c4cf947305a2035409a8b9e853337f403940df80e6111401083c501be0e84164836d082a0b842d188b1053235f419e958b2cd22c8406b42e187420b241b6841505c2037c03983c500fa2a0c2d287f11afa0cf41a2436d85c201cc03e844506d90e8617080df00e60f1403e8445086e0db642a836d15050e4e278913a868b0d5c21a433d878a12942518493088e007424d833907d60fbc943965285c301cc222836d00fa0b844b881e501be13c489342e18bbe037c03983c500fa4e640668a2107262a54170881b10a634cc54784f1156e0d1449b895706790b8654a85df0946126c51f85d905c227121c9c8492cd9033606683a086f30ce41978b1b08310d163fb85df0946126c4e285d903b616e48b2433d97c628e49e985b30b6a368c53e40df80e60f1403e849303f607dc0f6837907264dfc032816507422a0c4b8833d27c628841a289c501be2a0c251849b0fee17642dc91f10756206c08284f125324bac87b8d2b211d0eae4158c7a87431d9c184439380e607ec03e839315061694039807d1bfa2a0a1c9c1fb0936005c0f6807900e601f42518445067a1fdc2ec836d069b2714278882b0b7231ec78c8ff7085e020c92d433d80fa01cc19e82eb29461da455d8a94867b01cc1bc81ed03ee073403e834d10362124429898314620cf4569888f12864e9a1a6c073069a0de60fb81fb088a074c2a6836d8ece1694289434d98f601cc03e883d09e2074c7038a8f15a61d9c55d433d952a275c4c187670612037c1a293c0863b074c5474309888a169428d42e183b66072153c447088a346468d87d4853301cc42a83c503f6168c4588d7d0329088e3ea818a83fb4f8c42a80212b1620cc0fe80d4815b111c22180ad0cd5032e22384430f3e1ebc1f48a4514260f9cbf4407d894a111c24d84430196206c03e822305c21bb413593f88447208c1ab807f00e612942518493002e126c010843308720f141d683c3026a088c12293ed2aa2568c0d58d43085602ec05686e90d1e1b42111c82306ae10e424d84a51942111c00b844326ce1bb49fc8695053101f640d850300e6226c0e1822300fa37646d7836d0a06206c111807d0f06128c24982a7124a019c67e94092d5a07dcaec937f0a9a0b4cbd242a78936005c15393670f06070c039889b0612373c1e182a10d9208ac14d826524f6404c04592fe80fb1e0c0e180731136124c16482e305c210540338dcf06f236bc1b68da700fa0d32111c1c300e6226c2818493063a0b8c170806704460de419e877b158e2b4c50986e51b4d0de63d783eb075a0dda19ec2e305c20b2420a81c3113601f41bc8a13142e283c9d786df04c20cf21bcc1c311360d341b6c6e31711088e03f89f5275e1a7434c8222869b097c19ed1951dbd01f62518447088a00841bf83bf084a0f143ea80d9026a062c4c58993135626d403e8988863b3764039831d07860eb41bf81c311360c945638ad3142629144fa807d8dbe090403e432583a601ca18ec1c300e6226c1ab801709365ce4219936707de074c5638ad31426274436f82d30cf10c2616691e4853f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9620fec44508862064add8337138214d44828a5083ab004c03981f103fa062a070c01300e634a458d407d802601cc22180e118f634a403e8a5509e20a9c14f81d50d622c6c6c487c71c16339c6fb82d91aea381a0eac0e118f6004c694807d054e295415081d4854f01cc22384450fbe0b1214fd1eb23a602440458cdd1dea394458d80ba80fb004c0708c7b1a5201cc03e8b1b050f0b6c6c440af80e61d943ae8769145228b416d8b9a80fb01cc03e80af079a0a82057c01301c231ec6948073088e111416d8d89286a2c6c057876918a60a1c16189ea850f474c1c195a5147a13c477340af85b6111400980e118f634a403984471b1250d48e98b1b015e073403e80231a720a1c3ae891718a608f414f89dc850f0b6c222801318f634a403984471b1250d48e98d391636008c42f8abb0eca08f4123829f13de0a1c1ef8b9a853f0e541aa86bf14510a1e4ee8be3136d091e516839513e9088e06680b1156e1dcc0f9c74f144107861f083db14950346068830881c3004c070818b905e078452a40e1903601f40098073094a124c3ae93eb03e21ea43f593ef0fdd02be05780e1002601cc0c58abb03e32b8c6718a54831736246ac8d651c16101c6e540e1802601cc223844518f6062c07041099b462a7a070c0af01c231ec084801300e634a41118b1b03e2075416d81e90725075600989e109e20b648f581d503e5088e6c48d590a8907c60098c7b1a5201cc58d82a083bb1b6436f813da652296a084c01300e6111c2228a55155a1dec16d8d8923a61d1c3d78a3d07020e0c51283c913d50386057801300e61e0c0808c7b01c2359455d885e820b16cc6d180de82031e0c41e81f081c301cc03e801319de03343c180b12732206c07081e9149e28740ed874f068e2adc4e0893917c622ac51a8101032a02ac6e282fd04320a6c6aa4101802601cc1bf83cd0fbe0d9c4f0821902110386039801319de03343c180b12732295451281d9156e27244a18be322f228f416d891a815f01f400980730e921d9c3b2875d0ed202bc67781010162038440d87db0fae0654055810503d22a9c51282870432087c15289ea820b296450e8dc50432087c15289e08203004c52f81e91559038663d80af00e61d9c3ae801319de02c403e80e10bfe498c0468f2281c301cc3b487650026008c52a8aa7080a101c8e983cd0fca08f412340b38a9a02c669996bd016502be039875d015e02c40098c7b01c220fc52a40e1907a31ea058c01318f6364452f40af80e61da43ae876700fa00843ed819501ae02c40578d332d7a02cc067caad0a6e2a7a059c54b027902c603987d70fb61da43b2801300462874059823d13b60b548cb8ea0815f453c03987db032a1f5c3b4875d0eca004c01180b114be2af405780b3047a27d416a911481671f6c3eb82a0816302ac03987d70fb6206c3b2874900262adc6e283471272086445582a505fa02bc4f7839514b102be31b917480fb004c039802100fa33bc10480af103602cc3a487670fb61d943ae87692a721f5c2a68b8312c6267c4d489af131e02c481b90410c6e3712059c0cf002601f467782091aca01cc55d80af1036128c2238445004202cc4cb8963136a073ca1a8b1b0e8e314c3cf8135215a37fc1a489b50946126c2e989a10a8603842da810123e2454c0828d2b22ed073e251849b0f0250e46b685b5134102ce057801300fa33bc1048d6500e6061c2238445286a02ca067c0af002601f467782091aca01cc2238445134a077458280b3839e1d1a057c01300fa33bc1048d6500e631ec0578a5501662aec67140b380e61d740f840af98f6210c009807d041233bc0398dfd12de265c01080d5149e1624057903c80fb004c039802100fa033c3b387db0eba1da463d80d903e2210c4cb8a4f14be28742c4854b0165033e03e8073019e077463d941d03e3004c6cb8a5483bb004c0398447088a062e3ef824b1a5250d2067c07d00e6111c222818b019e004c63d81dd03c320f452f41dda83a01ca0c5c18b12f1074e3bd877d1051062e03e8073088e1114067c7df049650d455d84a3093650e40098187040a0a8c0d28339067e1e0468996b5019e37ac68589a0819f072cb5a80ce80fb01f40108073094656da059c0b32131055e37889e681bf29442da8a6680fb01340098023002e126c010807d1296265c4d28253030e07a42768d6522760b3c3a5898b13623dea03ec0730046005c010810f2d7a37f45cf899f134a094c4d084ed0a7e4a5436292de8027055c0ee841f18f6074c06f802109460fac09a83f1002e062c249892500fa01cc00988cd009e4dd40f0859f064107866fe8021133e03545cf401382ae07741f583ef002e126c72183370926037c492807d00e611141008013054e1d9c11141dd83a6037c251815707e20fbc24d8327066a0cbc19c83370316124c4928073088a110c21b885506f22c6c2ec85bb0a6a2ccc4c48b9113d6078489641d382ae0fbc1f580170936390c19783390926037c492807d00e6111c22283bf0faa0b1a0abc18b02ae2a4c0ab81dd0316124c06f892500e6111c22287df030e50d466c8d5908cd055e03981dd07860eb41df818b0926037c492807d088a005c24d842902ae074c0f88079053e0b1e59082a78042128c09a899f138a036451c82df27da281214fc1d300e6037c2518493088a) (ReplayFast.packedGroup 6 0x27043908539110e33bc18d896e81bf004c04b8a1d00e6124c03e8067124a0f340578a67019a297c1a387a917da296452a86b109e2062c63d86832fee038449f832f1262206436c871c819b1ea43ae94f4815f004c04b8a5500e6128c24d87f7015e07c463d87d71bfe174c06f80cc815f1fdc0098097015e28d450e8a5500e6124c03e8067124a0f34251849b0fe2206c07f895b127637fc2e980df020a1cb4066c01314aa01cc249807d124a13c409e8309019a4dfc6779164827b004c52a813d25c1041603987f11036004c5f287f3027a1d7455b8a5e81ff1e9c1f387f711521fec08289c0815f004c52a8073092601f40338925079a005c24d87af17c61bc403c89c11402076c0378f7b02ca0dea04bc097144a02bc63d8259068601cc249807d00ce24941e682db036e28f41ed838123ea47ac3858b95155a1d7442287f301fe2ad20dbc0af18f60964039849300fa019c49283cd00261ebc14f9456815f01cc249807d00ce24941e6881b0fe207541488286812f210c0f48073092601f40338925079a31ec12c80970f521fcc0578343053e06dc039849300fa019c49283cd18f609643d487f30e922fb45f2884503d20b6c5228a39148202cc27895090d062e6c4a0911d07ba244436c89ff0c1616cc209429f80e6124c03e8067124a0f3400983f71b1502be03980af07be0f6c4dd8be31431055e1228124821328b40848a44812f31ec12c809702ad096603e8291050e038204bc073092601f449281e900ce0f3402e844708861e7c3d781e1012e0d0c0db82db149610444638957134e1fe44ff86d90dbe4ca4521409783d228c416d84f1054e257443d8096836f0e04150415798f601cc249807d00ce24941e6801328ad04261a18ad30702572c463895727a622a42d98d8f0212274207fc79f053d03461cb831680fb01f4164801300e6128c2238445082a075463d8d2901c250d40ab94570f3e1ebc06880ff14aa2ad451e89c903c20a7c0ec8a2504b20e140db89a481ff13c407f41b7aca64e6410340ff894601cc03e82c9082a075463d801301c211142238d29286a055ca2b87af01a2126c2ec91eb00fa004c0398dff1bfa03fc2ac82c3027a0e141c081b70a6e28849cc899e836f26849cc8a22827b294429b8a4e81a301cc03e82c9082a075463d801301c211142238d29286a055ca2b87af0f3e217c3ae844301a206dc5338a3509e20f9c162867507d25f84bf58a010db204f207fccf501fd0b165338447015a192c52d97f114b106de03e8157059210540ea8c7b002603842228073088e34a4a1a94570f3e1ebc06881e9036e13c407f82c39bfe37f451d8537147106de03e8157059210540ea8c7b002603842228073088e34a4a1a94570f3e1ebc06881b7054313c48f541b7870a0e041c1807d02ae0b2420a81d518f6004c070844500e6111c694943528ae1e7c3d780d103d2078427881b7131e0a844b583490822231c4ab82ab94620a9e2238443134e1fe44fd86d90dbe4ca451542a1888607ac8a6915b2efa3a9a0dbc07d02ae0b2420a81d518f6004c070844500e6111c694943528ae1e7c3d780d103d206dc9cc83c9131106de03e82c9082a075463d801302ae111403984471a5250d407094570f3e1ebc06884f11bfe37f42ac80ffa5ca4a5478a858322c1034603982c9082a075463d801310be1d7422284471a5250d40708a55156a28f40f081b7053e289445e80ab04b20e144d2939901a225dc07f8dff0ab109668f58259062d0a7e1c0891b23d609668fa88c70df25bb20dbc01314aa0b2420a8073002e126c0e68cef03be0d8407389a529364e645b083811449055e03e82c9082a075463d801300e6005c24d884515761d943b4825902ae2ab45128aa70696316449b89391286247c45591791976246c4f58a3d0de24d9c5048bdf0f1a07346778aa912da25ca0abc25900e601f4164841515761da43b2844503aa31ec22380131a5250d407087a926d221140f4829f036e2a3c5108a8709e22e6c8f583dd07b60e54502815714710a7e12c81e9053e111403e82c9082a075463d8073088e004c694943501c21ea49b482a1040e043caa78de8854301cc164841515761da425181952ca65a1c1fb9334853f126c00b807904b201cc03e82c9082a2aec3b48765088a075463d8447002634a4a1a80e10f524da442284a300420364102813117062d8499b90ad135e26a44c98363173506de12c81e900e601f4164841515761da43b28749088a075463d8447002634a4a1a80e10f524da4422801700420ff40db88190db24ef414f80d905422e0c5b082ab135e26a44c782f709e25f32150c01700e61ea41fe8819277a1114164841503aa31ec22380131a5250d42518021231256dc0e5429f85921054010829f03d6035caf78192853f2cd40ca41b787fa0964039807d0592105455d87690eca11140ea8c7b088e004c694943501c21ea49b488450ba20a7c1508191036e4cd2150c02103d606a4a3d429f8b66008406c829f170606a45cf429f935e26a44d0834b0d062e6c18f894c84b301cc03e82c9082a2aec3b487650e9211140ea8c7b088e004c694943501c21ea49b4884514aa297c5278a59143a13c4341834718b2152c88e893712821b649c9891103fa16cc404860b039a076c0208d9f1382096499f899684b30b2420a8191036e)) (q (ReplayFast.packedGroup 6 0x12942498447088a091c4fa840b1196231c456895719761fe455e87250eca0bec3a382191b92377448e865280fb0074039884710a22b4c01b86df00420b6c40d8447088a0bac3b4807d148a1ebc1d98747012b0ce41bb407d87c21e9c3fc895f22f202541a4897f07924e644fa89af07062fea01bc021003a01cc4238851103600dc5698ac705b602b433a807d019613bc34a8a76812b102c208838503c626bc9cc897e80fb00740398851006e2b1c3bf8447088a01f451682eb0ed21d1a03ec01d00e6214401b8ac70efe008416d884715a6206c223844505e6025452282ed286a2c6c3a38765157a01f43788247181a27d203ec037003a01cc4288ac7108e129424d807c812b0f84223844312361e9c46389571df61fe4bf38a1280fb1bbc0e14037806e025403e809701661dfc010801d00e6211c40d84a5088e111424d81c30d2a1a3c36c86ef082a50d4066834b019e1d4465a911d127213bc4558a711976278a066c0210696206c03986f105ba474c06680cf9452287c3a68b24819b0d2c3a88381223a13bc51b40b385b6008204bc02105b60074039884700421dfc3b48447088a0bac3a387af03c20d2c40d8097126e250c4ab917908221dfc3b48447088a0bac3a387af03c21e7c22181df03c6076405993991306269c3fc97e712d102ce3cf89b512c626144d3835301ce4d444c540b185d224cc4b140af802601cc11d93990429025e039877f0ed2111c22282eb0e8e1f34010834b10365fdc3c5874f26e61a3c543407d806e00841a5801d00e6211c40d8acb05b60f8403e8a2b012e1044465893b0f161d3c14c8a8a812b00dc010834b003a01cc423881b015a2b2c16d83e100fa28ac3b48095128645e4208809783be078c4d5939912f9025640d84472fee1e2c55c874f0c962a2c3ee8dfc80fb0d2c65a8b9512860e5c1c091791356290c2088be303b2273a01bc021003a01cc42384470cea1a0c0568e390eca192c32886c905b608e43ef89f104be28ac1ca91d28043007403988510026297c04a8013103601cc00e884714ce00844288a5f012e111c22280af0e8e1ebc51a807d12b624ec3e680371a7e0d6c6f640af80260074039884714ce214452f881b0ece1d943b48a4f14b2287462c8937127e247c4ab890d00fa28d40578a5b0f1a280437889e1043e4cca057c073003a211c05680131036299c4288a5f0ed228743b28a5918b224dc4ab807d146a0d1c3418767149e1d240108097163611142239435094a124c24d81c30d2a1b643778a4d0de213bc224806713c24a1488e409785d60bb450e8a35068e1d4403e895b12761e2c04ac6750cfa38ea03ec7a707ce111c22189a70ff20774500402180260074039884714ce129424d877f1942296c36f8df5004238dc716801300e6141401bcdfd149d0086009801d00e6211c533877f14b61b7c3c08a5109361294650885114be167c527853b1c590076039803700fa31ec3e687d9003a004c0108a55088e111469484f10e8e378420a82c9049602ec0328d0f010e359203ec01d03aa368470b401d804200dc0098073094a124c223801d09361ac43f487dd0fa231ec03f810103a6297c9438df305da33fc8f593eb0d3a39cc52c8a4d19ee31e411f4021804201f4201809480fb008403e8407012b10540ea407d80fa00840ea803700e6169425184151aca57640c0864d23d501f6010881b002601cc04a807d1aca5dec0c5407d83aa008601b801300e6111c2228c7b0fc21f643e6807d012e2aec3a380210b4a02540578d410a3102be251849b28721e046b68d5f015e02c41cb81cf136902c651885b5144502be5128397134902560ef81e91349008601b8c0718f6025403e80730946126c3c0833f06721dec3be9439015e00845128a83156a2a645568343156e041c49b89c911762f8c0f58a3d038a0e041b5402198f61df43bd8781012a01f401b857f00e607a4010834b0446250448886090c1a13b4058804d14d502c62da8a7a8043128c24d94390efa1dec19c878100422b4c54f81090b6a2f8c1dc96091ad902be3bd87810162033c6994095812a02bc3c0877b124e0254251849b2872008403e80d7002633bc01b80730fba1f842498d691ba234b47128e2b1bce081caec95b30972065c6768d4d050a0442057c073006e1f343ec8447088a1d1c04bc2db0829025603e803700e61f6422280210b4a21aa03ec073006e1f343ec87e10026111c22282eb0e8e1e04196877b062201f46778541012a16941048d68812b1dec3c08541180e05ec6b4407d8946124c9cc93e8806f01cc249807d00ce0f24039849300fa019c49283cd0026025c0578a670efa033406f80370522062c63d8b1b100a0cc46c481250a7100de06f85b30026025c039849300fa019c49283cd015e299c0668a5f0f522fb452c877d143a295402e87f117ca1fcc40d8805149e02cc3998ab7126e24fc4a084f1123e4e4c43d89311222182c3038cef03b616142c089c10ba2294427995c90a4600dc0708095149a112494a409594b2297c341872312c211ac97384d307ca21e446f845d0f1a589c04a40e18026221c29c40df888a110c2968013012e124c03e806700e624941e680af14ce1ea45f68a59019a297c06f87f10d06295427887f30e662f94527881b0efa28745288105126e24fc4a09393126221a40fe89050db2) (q (ReplayFast.packedGroup 6 0x56da119c01309864d64316829b2b6908ae13f81168453078474f422383c207ca10fc6352fe908564cc8ea1011639220fec99b1d4107ce4cd8e9e83c3078489241e7ac2616c20f0c1e103ce0a340318171215a551c4709123225640c40e885f52251079e89181e103e613140338271125a4de40f3912108da12cc8899031006218dc6b841f383c2097c89181e708da44ac89087c50966444c01882810c6e5c84278848b2cf6141489441f1abf6112a0f3c1e1052244c20dbc1b71ef5077e3e2828103bd07860db81dd1ef5077e278944883bb022c88f41d585125a8a0e9c4732f9d074623694ee839f142c2c941b7808206da084c0132afa139cac1951100f6015c9be96fb038a0cac19f810904dd070e0099511098e4d640938924836f06dc35880bb224506de0db9125098e249409c934d26fa448c8899121095e11b401881c326f255f481890ad01360be48948b4d0a1253aa0e1d37d222600c42638925027244ac0e190ad0ace44a40e4c5050bea1d120e1c925027206ecac3912d206215942f189e4836f5ad48ab418b89fe5a120c2c8fd10fe02e20abc70b232104f62b285e30e89042600986a7098e4d6427380572df60424316865d1f0e540cbff8b7c82771a9c27382b71942197408441258ad656ba08fc1612929042600986a709ce01642618b712a29041e398857c820b1f2ca8241018686104207fc87f2e2103c62538a0a81c70614a5480570ae2033a070c1471629037e17c8c2c81a30be4b888228819f004c04f8d5b026255c40e48b4301ce03c4a9c823301a50336bd280cd2482142483540cd8a0a141c83140bfa1e6422c7f992e12a4e3c5205cc0bf000602e2065c0132ae65bec1ba40b386a22c3a058c0b101660244041914d01763e0a059c0b12276256489b40b18102023c0468fbf2d6a48f2057c02702860182056c4410aca527204bc1a10bd6536204ac0811f7d01fe0428fbc80fb10a443040739fa6060c7ac406f848a1bb201bc32b28cd008e30085f7237100860b89680803b11bc23c92c2802f0b2c9c88cba8027005c0118675004231ec0098073088e110c38b8dab082a2aec3b2813a802f008400e8073002e51cc9ba804e8047008403f801d002602540118a59006e079c5278449081100de00980370046287404a8a59004201fc63d801d00e6129424d8dab14be1ea499e834700fa27045278449149a314452880e3129a16cc9f3830f0ce21a549d44023812a00dc010807f18f60074039883f05b6105404b933d157601f43a4875d151e28b455e89d108920b9c1a181d907be29dc6288a9f0ef2038c0568ac70162284c1fd802300de087c4fa86f105ba29141c081d123a60f344d74023848a008c11e82dd002e5542037c073082a2aec3ae849b002e007499e807900de382405740b184821b8445140af957a01cc3d4802109260fec16e881300ce27d4a7686bf1d8d01be039801d267a008403f841515761d744e8849b002e01e47c9911500de284c1fd95bf0c22585a056c447088622d204bc02118f620b403f801d002636ac0f383ae812b008463d801300e61d9404a841515764fac6d5409580e61d94009844705b60b644f082372c2901f6168801c806f01cc3b482eb1576008463d801d002638046d5402180e600744288037012a1da406580b305d6008403e834b0936129442386570dd2206c223843d088a025c1f080ad081610441bf81df03c602c4057874f0f1624dc49f895712621b7c3fc87fd223a1c7c3cf87a70f4a13a4275808f0e8e047c67c86b10fe655f46ab40cb8cae111c33a8391045502b64638957119624ec01083e100fa0d2c01b881b0f161c9436f87f8812f0254010807d06960074039884710360b6c04b80ad128645e420881df03c626d49cc8982815b01f401b801d00e6211c33e80210696206c3c5874f05322a5204bc073012a1da41758021003a211c2498447088a0f7c1ee81e113ae285c3d783b317c61bc43a38925136a27e402f839b19bd025603e803700420074039884710360254518867d05b632d44a191791236292c04b83df13ae2f8c4da81df01a1025e65a894322f2246c525834b172a10441cb81d9136a2f8c4eb409580e6007404a80130592126c2528847006e195c37481570a71025601083e100fa00dc40d8095012e155403e875100420f841a58073003a126c2528847006e195c374881b09261b7c33e911d0ff21ff465a8b950e5216cc49b8943072e105448f91790cb6104412081cd03c6076404780ad124a258c4c2898b19f2221a056c01d00e6168c30c4097804201f41a58037003a01cc423881b143219f404b82ab0e4a1e2c4a191790822077c0ec898f17c626ea04bc34b12b6257c49d91790f1610443a781df03c628844c78cfb12d5025601083e100fa00dc32b801d00e6214440d87a7012e025415340978696111c1c0891b172a232c33a822b115a1d94328821906cd02561a5895b12be24ec8bc891b081610441c281e30cfa263c4b5878b19f607ca03ec03700420074039884710a2206c56982db0dbe0f8403e8a2d012a29143d396ef12350256010801d00e6214403e8a2d0686211c56983e1006e1b7c16d849b094a195c374881b088e111417687af012e0edc3788a13048202543a3876504562af45c7878d124645e4453841101120ab204bc7af05da28b41a183e11036) (ReplayFast.packedGroup 6 0x2240f0970123a6131c2368455011207849bf808b124a019409c84f723ba34ac86144f788da022c822901f20d600c42b381c920d113960388085095b022c7654461895e11b4ba281d1085217ec8f3445d9b9a159c187c1c92bc901c6038830f04d64d3404b430f84d60c3c038434f81064762187d1d92e02079e0418ed280e301c414881e705ef476410ec087224d079e8fe8071098e4dfc03296a923d64844907846f085501c60388ed300d606c633a8e0880e301c404bc74b0cb101c6035964100e236948f5803509aa025c27181e714de12b417b8f15121e3af474785050062159c0a6844d0e8a23442fb88dd1e4206c422e41e7812e01acb2080711b4a47ac26981e7128e0bdc78a8ee7121e3af47908b4d02be100c18788d883cf134c6d2806b23d600d42208d3d03ce243c74784ad1a55079e0178053010613a4030919d24b24354436886f0a16254c04d887f0439025e038806b2c8247ac04b810f03ce058c04f8579088e12b40698197069e08242ef82f7121e3c643db8f1485ef01ac04184e924b235d4af241e780d647ac01a82f7121e3c64747814d03cd0bde03580350106496492d8dcd3016579204bc06b2c8201c48f5803509a6025c4878f1902be079ec058f148197057c20187c3289e230c17b409780d6020c274925924b60abcaf240958106496ca9e90d480e301ac66c80710e963b9c04a913a80e3130c035964119b20a8c35380cb00e205ec0878b49095a025c02d857126da027c223828701a60d3c6a0859f053651aa04bc0970106139204bc06b24b643548f380972bc9032e261806b19b20a8c35384e3053e4b44308829b0f92375c368868d0d2e101c71f8ab31a023c82038c06b2c82134c01784c319b20a8c01a84d508aa1a9c230805b0ae205a4a99968f095a14cc14d86d10da618bc3b2863d0fa21d1c053850109ee582428180cb032e1144468887711ba079c03844f380d6020c2ed95e488c3134c035964123d612b423082711bae13a4272c4e51e3113a6041827f2339118603584612006176c78c4461805e118475e8e8f1e2a0be404d81450a124cc443e80bc88c312ec2ed846089cb3a3c7908f15012f15a404b44d39cea020c83344ad88aa1f3c23780831e29129e0a68e8e880b17e420244a5854e51c2251c46f000d126e353828708321eb43d986cd0d1e1ba2084c06500ae00e4153810889271dacbc48518874b06741d24467828605248124461a1e654f484540959b6a11848ce863f0129118602e821902760252223c09f02c654aa17ec1b3128908ce11982fc86470c8c352412783860d54b8084c7024e0b1217dc6a71ea639d402c84e7098e0a1c9a6812681a30bec48088fd0f7a227c43f8f870c5e0342222cf53038639d2221d0bd237646dc23b97b8887b16ac0ff443bafb2569a21ac275231510ae8fe90c91a564152209d633082510662be862b09fe0092209c73b0afa1cc4328440f8142027c2be440b8f52211c3f7440980b6027c01244078dda4ea415e41078542041c3f744058a0a1d120c7c03108761d12093c4e700b200e4af39441124a0ae4093818f2a6e06ac315802509fe02a21fbc273231509ee162827b193d0fae263806686c30d8493c43e9a48a02ec7e34305860a05e406943e788e611b423a92a287cb05e45918305021e4d8a1f1ca8916ad0f86261942487bf1444ab043dd8e3639921edc2952e850f36282863108950f2614a8524878f4b442178d29024a2314ac281ad0f26460cb0e866326750ce62618338878712c42f19014877f393466b930c877311541dc43bb895e12c478143b988ea39da1dbc5070ac10ed60d295fc87670ad41a0934328350ebe1898860875b026c0a280bc875717ec73243a7a6864e921d0c17b0b56331a1cdc28f2c190e5e9c28860872709fc7d243919f8a0adc7e5438f9f8214147e143858c2a375c1048181053506c640281b086f73f94a9b92ae86f31f2c42d436d8d6233fc09d436b8d4e51621b3c16529a50cfe245833e831306244924363814a5cca1b0c70b0dfe49f21adc197148d0d56263934d2b010d4e020900c869b34acb7b97448697074469597450bf6474c21491e686931f7495c8b48868f1c2c38c9270868b043cbab433f896617d428286b68467138c119433d9ab655c4ac442e787fa565a119c5750d5e0a1a09dc4e709861a9c09d82c5194208cc91982e686731a9ca8041bf837e1394a31945e86635104a2f95831b760712196c329049d0c962b584e5050d0c863148bbe82331c4c08c431f9f6601048f0431d9f2e01048cc4171851a05c4031431b8072347218bd2072d6a3ed2068c02d04e6054406841b18cae2df2089d7350682044c0d8430f91820bda184c0392692579a17ec4e319424d4c14342fb82b25b6c2ca42f784e60be43e183a685db0154ace42e988f653fa173c7e90d990b869ae8cc48027004c627427b802609ea16fc0130fd90b5600994c885a3004c45f424f8026093a07ac01301e90b3e00984608597004cb1e42438026090a163c0132cad0b1600993588587004c44842b780265bea156c01320350aae009951e854f004ca1742a180261eaa14fc0132b790a66009934e8513004c9974287802612b2142c01326390096009802484b320343dd4247900a1862120d17f22f908a6052968483c308a44cd81e1047f010464a423bab6a)))) (q (q (ReplayFast.packedGroup 6 0x5e0476943dd85223b4c1488391075332741b291fc87235cc478d4145812a0a441c883a9010a3b3474381451cd90ea68f584671da50e4604a8291072202147668291010a3a1c0108291010a0ee42728edb075209c47678d2b1dae375c1d5c7151dc10ea601080851db63ad40108085077200b417c8ecf095e35ca1c8c02123d60e3c90a8ed32f023b4c8fe84710976045c2ed8635236d0e3e848904920f239d4821836d88e20d9631a80d18976045a04ac021012a131cb07970126fe0342191c02d05f20ea444e80bc81a301940688fab07ce0c8a1a8c53b1f750c8e7d78f4b1eca3e946958fa681a31154191808b23a6034423a80dd20a10346837925301a24372191d1eb242247f490a847108550bd6214861685e71f7c5b14095812a087c121c4ad1c99087e042820f81223e8a0cfc10f1e2a3c64bdc8e8f01675d9c1a88446812b590476986d90d62008404a80b323d636940cf820f069e3fe47df8f991fea3db4238863504ea052c08b420f82f2016c04f95e9041b090c137419f869e3fe47df8f991fea3d4c23891a68167369422084550166043c10f8ee71cae243c75e8ce91e36389c02984d50c6a00c4139973d269658fc468800b041a083c17982f526825d9c747814d0ace04740908867033e0d94191435b829a24d210fc35b1ff23efc7cc8ff508e209e410f435b810613a48ce925924ba18d423897f4816711541b68ee71d7a3c6c713835b1ce90256261802108aa1a9c05994550fd2060413886cd012a043c241944b298200f4af4826e812b18bcb039641012a124c1f040959da612ec04a81170286134c7cf4095897611542389087012a3fe2059c4c308aa0a6c368838f021e05ec24194c10166034a1c7d1eb2c823b4c1b6c02b09760db47fc8fbf1f323d4c23882730c6a35c21b6c4bb010613a4269919d24ba056c31a8471022d0d6e13982f90ec50cce7448dcd0ace0724774413b8d9e56d4acf40dda18603468ee8d2b23a901c6258846d10810086132826b00e21154353813b01ba131c0e1960f2afa561c14c8067004209c46ea80d103c2024c7dd8b5b1f863f149d88f4c81a31a9c26382992c1e070c02e8f991f063f6c7df8ff7088a3fd4200915f0a160be425b80d081bb04ec02d80dd0d4e139c65080391c8601e40da830f8072129217dc08d152109b62618571058903760388fa301ba01c40488e4c81bb5904136845500e20ccc09d8e571f323efc7fa82751c523fccb738f53021e29bc2bc80dd1fed088628582f9044202f2136c45500e20ccc66c82a3027605a45a4836d07ba3e8a09dc35b269a0d6c187807108aa061c09d833309ce00e403c819704da0bec1118093011e3a247718eeb1cde11b4b7c42fb830e476417d914d011a3c02136c4e70072390c03c936700f6016435382a71a3a013434a826d0d3651c4374955f05a20274b0882170d9e5fcc59342fb85f642b40468e8e85f73694273803900f2065c72182fb26aa0e3c6739470871f023421a916314ca40e217dcda5071e2d1c75382fb1e32179ca66438f811a10d48b2811120710d6e353835b00ae131c1c784e70212510403d803919420a9c136955f09350e3e1ad84c7124a04e4187807108aa0db40f080931f763d9c7c98b5b095e00c41c88fc30bfa159c1c787448723015c03886d926f20e447a68b191efd0db60388faa86b70c3c038845502760ccc27380391c860d6c1118093011e3b2a1adc29b129606448ec91eb07ee0b6c58b826d08610cce56a836d28dd04ee187835b00b2139c09d803906660cbc03c82b703890d6e038845515aa0d6c1b6c09303c10d6ea368522861f1a9c22e9701061e14c4b20430f8a6a1ac467f86a70a8614d4236845d06da5c04038835b1ece393c7e185670056052c187435b80e214d422e970106da0eac048890f1c96391c01885671cb2024423684af0bea1414b3d95eb07ba1ef4468842928b623a4bde835b1cb90eae1d580911ece3f0c23093fc875711b4257890f1c8a391c017884103a210a41d5436dae021ac467f84c900e21a9c26196070fd206041b686cd054659043179233169212bc23685ad0b5e177c281844b11a2235c47488f507ba3d9c8f38fc51f82156c2b48521104a16f21eec09107b9117629a807108ba131c9bf8065024e3e9c2638925027201949bf846d1f5e14fc7b48fcf1e9e15062fa94ee8a7f3d940c7c5671a563d247aa85f5031d14ee7b38fc30a7e3d3222ec53500e21a9c29d853105465904236854108ba243c7258e471ca2053401885670392396222ec6a70a625904048802b1ece11747e145418d6233fc0bd8b490a820f74727454182f6130c257810f012200ac7b38f9323a60524873827f10de045c46a862f2bd61b3428197c901b514ee358853519fe1a9c29d85432c8114ee29d86b10a6a33fc03886a708da15042a1c4e728863284ba945418a8202444878e451c8e34ac72845419ece3f0c9fe853f9a56474a29dc53500e20db4b2084af08da14e47228e4b1c8e58ec7288e59005e0be40a2850929d6542a29cc0911f264ff48e98fc10a6f09fc2ed453580e21a9c7d5853180b2139c01c944319420a9cba9452399ce04ec72b407184ca01c228dc10f27c2058c2bc81a7112d144e0af8cc480e309ac03844f78ace0722272c0851cd901c603884550112078427284c72d52022c8ea808b08aa) (q (ReplayFast.packedGroup 6 0x32843588cff2bb600fc1a6827108aa0f761ee821f0d4e10bc12b8267266a4e0c9a18bcf08e2064c10494b1073e177c0cb8ef71d1653347384471ad0e0274bc597f30da2085c24c802488ab00fcaed834d088709c43588cff02750f761d58eda8277016c10f84df0d4e328401f8257266a068c051813b186e00921a6c5b307760d3430b8b9308860f7421dcef90e2a47e21eec3bb0876512c2358ed70aca11541ee443b877614540c98b9f08762dacbd78ebe869b0eec40d84431d9a0eec1a6944b08d63b5c2f185651d6a115676a83a3806214140e4967b1aa20e8c3b1434d887646447608e851cd611ec1a64443871e3b3421d91911d8239ac23d813d82be04f221dced5006211e4bd6844d11ae4d747368ed7083b057c561403b851e087c292803b2f165b940bc9734863b008490680211da200840428fa880e31094038407f84ea475a016c02d28ba492a016c02d1caa022c772402d812201fa010c41d26fa0c74273802d0042115402082ad0072061c21d441d883a115418e802109060c2221dc4831a391076020831c833b00d40ce918c863b00b418e841d05ef0bdc7d5441d805a0a4464a431d805a11540f0809301123e8c016845503c2023c1488bf485cb201c20e95d6843f0ad420d82e4805b00b410f831d055a3654986431d843e0c747d543f78bca0efe2b28094863b0c74016825f043e0d3a18ec02d26fa087c769411d8c26047210fc02d0d4e1ac467f821f09ce3284986421f863a00b412f821e877302147d14391811639321b6c17b0ae25a3cab89732863b00b49be86b119fe0c7404583be863b00b49be825f1d95047627186a728b220145be82512f560af204ac50b005e1d12016c02d07225c0404a84e7004211541da95372886065c21d811d063a467475e9049235e42f48dd84350976044218ec4e72886065ca9b83b523b23b4c13a91fd0976352c82a814306d9047622a8021005a02541c8843b09ce510c0cb9537076a5c0403583b907ee464438c97011d6e0c7482290bb234612d46ce8b5f08c2026c2b48111023a468413888950fd22354bc343b988da11d41dc809124890fde22a8021005a01ec04a83910876139ca2181ab032e0ed4b8094bd07ee0244736844308e23a1c83a96f9022a108438a8ed7070a3b82238c6b119fe139ca218197076a5c0403d94bd19e23a5ca7893432df2108479783850e363cfa221c02107225c0404887191e0d0fde22a8021005a02541c8843b09ce510c0cb9537076a5c04765905123c2475486191df096a00a45af82e90753026c2b48d04872300b41c884c700ca4dfc0934391805a0ed404a802108aa0e448ec8ed3087647ac1fb8467242a0ea48c54391812a00b41da802108aa0e4421dc4832d410e461c880911cda3ad40488ecd01220ee413982f91db63b3c25787628723474c765839116be461c13f91e123aa11b41b24391a3a6418c822901f20de410c23680d582920d9204ac041005900f60b083648077109414797710fbe58ccb1b9706805b008422a86a7012a0a44016803d01aa00ea0cfd78123d647f4b9895f706ca462a01dc10f0592105422a84832896530401d826708763eac223952b02f6067c64e86bb2535067e8f5819f07225cc20cfc19f1e2d0e46a87921102c2110c3fa886d11ba483cad39212807b00b404a802108aa1a9c01e80d5adc60e6c0bc82b5021e0b2420a848329824e7466080d4807b00b404a802105221a9c1c88085265a0f9c01e445d82c2052c7b4403d821e0b2420a84550906512ca60803d0076099c644843b09ea11747d885211f591176645867d0d06321a1c8c095052239340108095052200b435383911da910ee2718ca104ae4cd427182b5087511163958cce85cf043c2d581ff05a20b9c99a43dd87ba46421c8c3b9021e0b2420a84550906512ca60803d0076099c223952b027205ec1c883b309c6328499a91830877189c9d443b39e0a3b0ca168f2d1d2a141401885670e890e46be78e87071f043c1338446844f057c21d40ff85f2334c3cc80ff10dd00b604a82c9082a008414886a7005a089cb7184250736099c7d5932d08ea0e3c6658e451ca6396c1dd974500e2391a1c7c4b504ce0e6c21286a72dc63e9c1c78d0300e3059c038438f9f5e3d2cba28f64844f00b401080950522089c9968e4d1f2211d47d38f4b0726414c1b242279cae47ac7ed8ff91f323d4cbc0815b06d9051611381451f21089e0a18b131e9d05161c983651f4d00b604a82c9082a008414886a7028a5b8c14784250736099c016816700e21cac39b8743194101c615883b2805b0084113808507760ee4736802d1d0a3aecba28ec0805b3b3c743802d00e23b5a113d055242a0e3cb968227217a46bc25091b8871f3a3c7808f1708e23694ba24227ae5a47f40168471219221049084145812a0a440a28227071e021476680210522089c1c78085027239b40af8edb010a3b5c2b8953307550e3e8f5905502b63b4a113c02105220e3c0428ecd00420e3c1488085077239b41c882271d7604f476081690ae254cc1eec7151d9104f6257802f0a1653f446b935d198a3b244a3813d1d85089e1488021071e0e440428e6d005a0be42758ecf0c6a538446c88d7113e2204113800b017a142476a43918042021476d438f852247ac1c7839107ba3af48d7978108e24b121eec29107ba) (ReplayFast.packedGroup 6 0x2fa0eec03b033e07747bd829101263e8a0eec0890076067c14881dc84670934234421fa70a216a0cfc03b192901fe03f8ed0831f00840164145a51e1aec948403b8076131c49281392e024dfc032960f0522015c35381452bb6527c2b1819f031e47ac8fe821f232246e48db9049217a12dc23e8d24843f087c97692df21ea423492c863501361424191421fa42a483c23e842a840711f4695418f831e0b848c8418f8342080c0c7808b1f5d063e018808b041e3f3c7b7900508f6063a107c4790391080e01884af23a603348f381cb089a235c440935d198a436445c906a839711ec23c9266834347540458fa6833f1a9ca4f95db09be00fc0cf85730c260dac402811d26922df40f58c850bad067e353949f09be104c36687cb083215f427d8048828b0084906803b052200848eb808b1f5102fea4c88ff039d02ce7fa89531ea501c62858ca2807702cc18e95db007e00ec03889f30406590405f819f13e63324aed84df039605147ff87171f7d051604186350976581c01f91e724ae435492d878708fa13642f5856903425cf446c88d110ca23a42df851f08d2195c34540bfabb60512038c31d0076332405995db00e20b9cb208145017e067e0cf8f98817f47ac05f81cba4ba04f60418ff8817f02fcb64411781063fca05fc27f007a05247b6808321a901c605991eb063a00ec66495db0592105409e82e523fa3b4c25d802b08ce5e04030886d268202fc06a80711ff1035601584bb00c221bc46a8a8d007a4122038d2f521f206846a5403d88fa0d9201dc0b3063a576c01e803b1a1e395c7f98f991ff23fd47ed83b32e5a11f431a8fbf04ea045cb73814b1ea60e4c7b6403b807a02cc18e95db01aa00ec038834f028b3c6c77387171e4101c618e80b3007a035401d95db09be1a9c164828f084a0e6c20a8ca1043e0ac41339377266a4d0c03882330c2e5dd410385150eea04ee493920e80773694aed84df0d4e0bcc650803b1da6576c0e596c7005611f40418d8924b2496c28285650bc21d144a8815d21aa04861c990668077379401d40d5816647f201dc28f0076087c99a403d81660c74aed91eb01aa395c7f98f991ff23fd47ed847d04fe00f206ac0b323d60c74aed803f02760484b96814501aa072e041925c81ab03540cfc0832339035601f863504fe0354121827f0c6a020cbfa9258828b0c7401f95db016604ecb2041219d7a3c6c7738f151e2e3c04018863504e611f42828da5089e58fc9a588d111ae0be4005820b26824d7473a84091d1e05342b39603024104ee76991fd242a5e04b9691eb0276035431a9049236e11f42ed413b871e512c235819e81ab035496f89532115035623e97f50bb64232059c31d2bb600fc059820f01aa27cc101813b05c258ba09dce5f0e2a399206ac20f063a02cc66495db03960514b17964108f6024409d91d31f2603547b341458396083c18e80b319921ac467f813d2e62592c0a241cb841e02cc18e95db1cbe072c17382e083970c74aed820f1cbe02cc66486b119fe0b940e5420f863a02ccaed820f010a27cc1d1963084071fa40c0960719920ce430a84292c56217443086510cda201cabd877504050e8e4f987e903020b8419c8615085258ac104866d10c1083e18e80b3041e0b9caed808505c258c2173c29b1bad083e18e86b119fe02cc17295db010a083c76d42e589be1a9c15b92d100320b9408681ad008d0b966509334841f0c74aed80b31992072e1d583390c2a1f7421781cb10c20cac3af879a83970ce430a87dd085e0b9443081cb0ebe19b4a57413d89be1a9c650810f02f6099c12b952b0032007c04e82e681671ac467f813d01660e8c10783b3863a137c353828f0736328410f82b126864cd41198267084a0c74aed803f0076185c3ce97752312081c28a813901e6218c493846b1fba4004805900307ee3d521d1c08502790e4e0b3810f0af25d9c9f0809f2a72069c0d1830119825c0c115c049068102ce09e831d016602141d9822b074604ecaed845d2c5e00ac23d836507b908ae25a9731072611ec7ce8f711fa218d40a4822a87271174015973108f60f741c9836487bb3e6c27b8f62876704f40428fa6848711aca25413baf363e5413c8f9281670c7409e8243010a576c09d80b2874702447e140b3ac5e02cc23d853882770e3cb98847b02763e748008fd10a6e3d5a09dc38f0d6233fc23d83a304e204ea1d1d6e71e9200f47a742e18e3232c2121c13d063a590425a838f048602147ef8f971f9a3f747a88fe902c2334c28382e110e1090e1c786b119fe251c09d8271010a3f7c7ee8f51055e3f8209ec13d048502ce08780b2869b09cc765413d8d6233fc18e84df0d4e328409e828f0736087c1588267266a4d0c0388233051e087c1cd831d2bb600ec1a6423389be1a9c6508735035a14ac33386e7008e177400c84952e0a1f94119434dabb64ddc133842509be00fc30b9775040e14543ba80ed08d2249c12686e71e56009428e8a60827b3b3c18e84df0d4e32843588cff2bb600fc1a6813d04e2110c1ee413dabb604f471e83b308763b3476b8eb51c7a3b541dd85f50746159c1d58e96887710bc30988052bad0ece7928d47076504f6aed838f1db2251c21d89471c7a1154760813d1cd511561dd8ed51dae00c4282844d11ae4d741d58e7b0a263cfa1a6c4df0d4e))) (q (ReplayFast.packedGroup 6 0xb9e1808ca11c820dcc09342e59c82594c3b38d7a821758743ba85d1170904265c282bd0ddd032617991ea8187137c3538ca10076084c08482eb0616042c19b93a906024524172809f014203240618747101a1bbc1f681ff05cd0ba60e5924485cf00fc185894b009e08d448a845f2b6a177430c8bab0b6e400a172c03b02121a9c01f801b845e08d400d8024848708040ff88550816090a085c1090076137c3538ca102150ac617291ea82170c0c1759549061608bcb99823502165cd43688499013a0b54158410989be1a9c10b82e7064e0c0418782e70d4e137c1808217021200fc15d809685cf00ec26f86a71942095413197772a6200fc173410989be1a9c10b82e9064e0c04084830f821e07fc134c41f2e720fc4acb4243ae721bba084c03b02121b3c11e801f1a22034c121804d0ca9042626f803b042e0ba401f86a706020aec116840912960424026886304a62054134880f15fe1bbc3ae83ed07e6367c5b09641169e11ec59d425389de094a134c4df0d4e006440a880f0dde0fb418795d700d20f8c2768268861f187c2e1885b0d965502084c4df0d4e4ea405580db1972523c9c087490ece117c3668495061218640848b7506d22dec0818ada8613137c180880f04810c061fe83f90ddd01be6508bd5085a50cc99c806e85e721848e9871b23f10ba601d86b119fe137c3538ca1007e5ccc173c09d282e042cb6580f685cb57dc2538f168573382478d4131aa2e04c2158d70301ed09ce25a83ba84db2014309885e84d32d4c41f8b6484871d9cb81424189be1ba422f85dc83e707cc5da839d18520e24622423b98ea1ce4476883118ed088e11d86ce842f097c01d41fda90a5a1ca2641f387fe30745da41c5813e5f4406c41c3ad86090209dc15f017d049eaa796f306ed04268b885e3197d02560af8094818f545caa0407f8c8a3a2201dc0210076010403f80c7098e070c0848925058a049c0f995e705720104a88817700ba228401c8059241a358c0e285cd110e09bc1af85c52af6085c01294050275031e0fe80c7011a01fc0db803a83fb01fc76940c780fe088c89380c70076016417781fc844701fc01d8041044644648ce8ebd23720ed4a9b84bf217a46ec21a91af029600ac030887126ba2b0c8db4223818e01fc01d81b704463694769912704ea00c4aed83b52a6e090c97690f925ea052c03092e32ec221c2121d21104ea090cb50846b06ca052c864424384ea18d44a99054844701fc8fe41b780824762063c07f0042483203fc03b00720104273806b00421ac467f807f018e131c0e18109124a5444af381f3058a049c0bb82b9232206dc6b18dc103ba558c1ab85c50b9e575c17041b7836e024c8cd41fd80b209b46b180390082139c11140c780fe00ec01080c701223ad2063c6b119fe01048cd8eb72bb64644063919908f607f4b3e80411aee00e42738059044752f4a2182232a6907f60209199005642ec8d0814b0ace07248cf40c780820ed4b3e407f8d6233fc01d80390082139c02c807f098e070c08489252a22579c16281270272065c15c856326fe07cc184846b03fa090c1348d631b821734443826f06be0774abd85c5042e009406389270e32024c8b9426980d6024c0db42438082090c8a1926f21ba191493342438062010488f91dd0486476a0fec041098e0424093937f2246067e049819e83e7579c15c80410212139cac181c3098e00e402c86a719420c3c9aa849a8227576c922407f8226023c089809100fd0776542807880ff07cc089803b00fe077402081fd1ac61ac467f80390082139c02c94bd288654d4111804104d209cc1584223aa7615bc2e6837d04450ac602091dc84e700a42b3814b041e476a134c041218507ce089803b0122067e02091d4822701fcaed81dd0076010402c8113039a067c0f982b7168e38f4aad84af2e7a235c9ae80931d125c9c77441f3822600ec03f81dd039a576c0e2c0390082139c03d80791c8637040e2419f822600ec04981f2822700ec08995371d3d044e03f95db03ba00ec0208ecf0226067c75687191d41067e6b195db0d6233fc01c804109ce0164a5e94432a6a01ec0d58115033e1c641348f2e833f1ac467f8eef1dd61c548f394330709044e0cf8d632bb61ac467f84e7297a510ca9a807b032e09cc2bf8031095e38f438c8f371d2e3c9c2b485e32df2083c2828e7b02723544b3d811308420c043de96aa84e700c425780411dde3a24776847b2e7a159c26585e311a223a42e0835f06ae0ccc3fb975d05c109a6a9d856f0ada0df42978223aa7615b426186a72af60aac94386cd2b821db414d8421259907ce0208ee280ff008401d804100fe07cc111407f83ba1ac467f803b0082008403f8269095e09cc04884e72886065ca9b804124a2434c6d881112ebe4192139c0211da109a60208eff012248ea0eec03b03760ac40ee803b04da1ac467f827304d2024caed83b500822e9a134c031095e18d417488d726ba024c0208269011e3baa134c08f0bfa358c1da80390082139c776915f1cda102403d8079049a30dca46861906be09a465e427383ba09cc01d42b183ba00ec0208093011e3b8a139c02103e7024c020808f1dc9077601d83b5033f01040f9403b83ba067c01d829105ed070617c81c0812f025ca378ad4848711f420240ff8052141c07f40bf896e) (q (ReplayFast.packedGroup 6 0x43c30f823701921b1c9ea82a126e6006406c40c980761a9cb8281c5069e0e7c06440eb807601bc32482170426137c3538cb90cda043c06086c90d8e029c1a780c7873e040a060c861048e216a053c4df007e031402d82ef00b6031a037c4df007e031401d806f0182085c35380ed032a064c172826300b6029c36795b501d604da053c06f0076030407682630f3a085c11a803b032a145426f803f018a0b9466c819300b6098c10986a704aa08b4142836b080e004c0958129014e1dc499c82590e8d03b6060803b01da1b3c08382630621041e076803b042e040c03784df0d4e08f4131801f04460d3c1cf8383086d040e26f803f018a47ac8e983030122024c1728ea281db00ec11a803b007e01bc060821709be1a9c1318103022e1b2c0938b9f069e03b402c898d132226541c0830281db1b2c01d822d09be0a14aa084ff020e02a49aa80ed058e07fc04b4127807608b426f803f018a1a9c02d829900260bbc14295412e6604b41af9659012d045e01d822d04c6137c01f80c50d4e1b3424c849528620a140808b9f069e374c199846906060e1403c410184c6004cb998101060204ca081c43704d22f52080c1270f6a0dcc5c293ac81d71a9c18081a9034a56fc5c293ff0ddd01be10b84df00761a9c650806f007e095402688632afe03ac080810319b250ca081c06f09be085c060803b06ba013401f8863020203acb4c86a702061f5c3e583110cda09b409388150a5e5e8427d933906025c4c35384df0f9600ec09385152afe00fc1098379173e59041818b59073e0b6c116825323b1040e35386cd0d9e516c24c881505090406abf8096814700dca1f406f89be1a9c65080c1042e00ec03787d70f9600fc027826304aa145405182e5080e117c081824302024ffc42495968207098c188803f09be1a9c65082130326016c1b582ef2b6a08f43a3801f0a0104063eb86a7048608249ff88472b2d028e35384df00de00ec1318ca1042e028c42483890861028e04b825504c600fc26f80792a1a390c156955f2e665e9c30c93230dce575a037c4df0d4e328406082170076551436686cf093209c401f804f04c609541778285045a08d416882e5080e0e1405182070402107c03780130325028e353803b04c609542038385023a20540e6851508d6328440d82190bbe0e1c0ff8139032604a4051973307b2201c42d89150e9259041818101022e010c08185db05b6243c1df8eec8087400caf283bf00850406b14810305b604047e384f31ddd0e1e42793ed0ddd0e16180936e85a300ec116803f050a0bbc12a826309be1a9c1688385070e2efc426838987da1bba1c3c6a7194200ec42e8807012e5ccc0768078870b218442c8807177d0b4626f86a71942242c30c82d1100a090209bc311047a007c09b436b80b61a9c365836b05090e0e134843286fb49040b08ee286f3137c02d82ef0d4e32843eb87cb2a2e049c9fb436b8256527a1b4cdd3004904de26f89fd026e553c09386ef06e60af21afc4df060245221a7d54f2de64e0a199cb4f166e2cfc1c38b38865f00fc117823509560092191ca811556154c4ba430f85764ba2185c2bb24350bfe64d8ee085d700acb7a42e79b4a43fc97989511e410726042809100563f0c0e48fc08577479c04580911cc9058e2ba8da881fb4c8404b40c58f025772061ce43012d030601d86a7018600fc06282e709be058c0878217064e09a401f80c3039a00ec06082eb01fa0b8418791d881fb1a9c26f830105760c0c9d4845f07b20cbc65080ab0076084c10c881b100e1bbc1f980fd15fe15243ae8749022f040408195e50e32045c78a410382060bfc1c68c6515e214f463542ff95ce307c29e8c20820730ec576853d1879040616d95e50202040c1c38c33186214f45754101868604049da82fe82072b9460a853d182503f640d830301560c2c0508011050a03f416c95e506460ccc341878515de040c6344333984e0e246214323872a0e0c60d8683183103f607e91d905b60c8a07ec71901fa0c8e5e38683179103f657484111196222c07e8381175e2ecc2c58adc81fb2e3407e8ade80230044a1082db0d062972181c30323d50c3e38b921a85d71a9c26f81630602085c01f82bb05d504f692e813d1e350c2e1bc950510b50b9e26f86a702c600fc18082bb042e025a060c4df0d4e0cbc180803f0426512c02781910182016c17382850e5a56d4093965283fb4c3c23c92b482c700fc01d80c30d4e058c062c0c50035058e01d82170d4e07f40b181ed89be3284172803f28960954203845f2ba65ccca9896d682c700ec26f86a7194207f417280c302c64e0c087803f042e07bc0f6826304aa0af4203936f19120bac185830f050a476418ec2d905b60b4c5d4430f8022508434182d314210c2e181830b050a0c3c18e83890706309c3418c24863b0c3c18e8c430d06310218ec39509e2305a187c30f09e22f12187cbbd07022ec2185c71928410c0e8e9808b01223942175d21523c2022c0488e5e85cb5c7498641fd807600fc06184df0d4e32840c8805b013e102417789fd03fa0bac17242f385e61d0462a42f385e60e641c68c3e85e7305c1c38c2285cb064402d82ef013e137c3538ca104264dcc09382e485d7030c0c8805b05de137c3538ca10076027c4fe821704c6523404bc097042b08544cc809308ad) (ReplayFast.packedGroup 6 0x8bca8b82c306de069c099401b82ce0a54b86823d07ae0f3c00f87e506de04c40d19732802f03ac01d84df007e0314172825f00260a54b45806f0792005c064801b045e029c0128dd308c601341878515124d029e25583cb1345006e01d801300de0f2414a968b002e097c07584df007e0314172825506fe1a9c28a80ed009a006c05340ed807e137c103804f27fe0c3c493845f26ca1bca053c0ed1919006e0c9921a802f00ec009806f052a005c00d804d04120f2c367401b807e1a9c4318dd30035005e075803b09be00fc06282e504be004c14a968b039a01bcb86825506fe041c026934310c60f6428f8c6d07f6005cb20831d0396029a083c03b00de004c14a823d003e098c26f803f018a0b94b868213040e145436787e50fa61d1c35395b50602042c28040eb8076004c03783c926ed005e6468c2b18ba30141a1801717a1029e7df925b1dce435483384d92fb50276570977f17b501be01d806f014e027412f803b09be00fc06286a701d604dc0968109293d0276053803b00de004c14a979d013a097c131843907de45249be80968203045c08081072f2a4592084c057012d03aeaea82ad19b1029e01d82130c9201bc0538013052a5e7401086b104c61e5c0758109082e049c67f88a10f8e2edc7058d491c0e384c70e847d0bee3452093c4df007e031435381c5025a5ccca4f81ad0032011a084c03b04be1ac4093851704aa137c01f80c505ca1a9c096949f003204a43e996850a4e062c1d385cb021104a614a95c0824f00ec26f803f018a0a54118825505ca097cbce86a70da61f4c09384a915660bf48f382bd063903ae009806f013a00ec26f825f007e03141728417052a1a9c36996110211028619196c4813b00ec009829500de5e7430b803b00260a54037979d260e1924131879704be1a9c36987d30462049c4f48a5315660b5c8f3406f8076192426f803f018a004c3538499092a1b1ca18806f013a0284485861f100a2e14094879b0182207421380eb0482557c9ff412980de027401d801309321254363803f2862028430f8423270a0302050c64909be00fc062829504261a9c050881d038a07d4027824105125ccc40582288143137c01f80c504720a241e883d703f207bc027824106120d8c9d0409d80de1b1c01d86490026137c353812903861e6c04e881d042e50a421c409d807600fca1886c7098e126432484df018a0a54109823905120f4409580a1013a5a141b8973282570f5c1e885151a3e06346cd9673274104a601f9431092a137c062825f05fa04ac40596850a4e17540d6973280df004c094806f05ea1862037c03b0c92070c3cd86a709be04a440e803f28621b1c24c80c503da085c21c8859046201ba0f6c03b0c92070c009879b0d4e137c094881d007e50c42638499018a097c1728429260e0714075823105125ccc2358815013a0b5410085150272249c021c0432c81071612a9342825300ec01f94310d8e125424c864909be031400981c30f3604a430b861910b62d9c03787ff100e145400f82112d0a552c1a04129807619240e180130f3600fca1886c7098e126426f80c5052a1a9c43081c504be08e412a828907a20f5c0948375031a1bbc04e95630aa1071601d81c3093200fc26f86a7051220542318469009a0e1410341c384c600ea0c9c1fd08fe11ec95341918d4e328436787e51291062e180880f0bb904de6b1827a825b15cc5ff412b892a137c3538b851b361bbca7293fe822f070ca5a916c820f17cc2f29162820318148bf85ef22ed03d617392a081db30ac6478bbb17a103264de8e9b028640ba037c7ff100e5a14aa48025014a13f4115401380764df426f806f00764e14064803f018a18bc10b80210d4e040440e80d7002604340769732802700ec01f80d704c610cc26f80c505ca19249e5862f0042013c11b823108d603b4b99801303262e7c07a93c3130e26349e4810281eb145416a80f50402177c309964100865ed456c8b6f0a8e2da2021c0431661040603780c9042e04ac26f803f018a00ec3248213025a0434080819303d607e402d80a705de125402682892e66045c4314101825a043401d803f0c5e008411b8231009a03b40838863059613f408080a8825b00ec01f826309be0314324862f042600843538255046e08c4076812d0326016c05380132a2e0a24363834105e204a412c412d83fe041c18082d52e6504ae064806f042e065401f803b0c5e137c01086a704c608dc0768107051204046e98469070a03f2080c23109be00fc062864904261a9ca8b8100824f137c01f80c505de00940c59540822f251440a41078a2a016c5cf8987132a267416b80cc81db1ac467f841511421f1c705961b2f2103ae26f803f018a218c11880f52e65032601d806f0472032401d806f042e137c32486a7103a035c0878263197231c40f640d784c610c2064c03b00de08e401d806f0192137c0758191021e03b4363810727aa0a849b9801901ad041e01d84df007e0314064806f01d606441728217046203b436387bd289611ac9c2810f027218bc13687cb020e00642079540820f00fc01280d70a06040cb208da50896235c9ae8107121e07c42cc84f12da9041e2298279284103b6353803b00de08dc07584df042e0d3c0f9810281d700fc1188408819300ec03784df0c92085c07587951972))))) (q (q (q (ReplayFast.packedGroup 6 0x3f47d580fd03ce041e07591d901fb03f47d8808b01d6477c07ec0fd00ca03f4263881b01da041c045970126fe04242578fa51f223ebc0658f4a82133f7c7cb8fcd1ea212c4065410781d63e8c2f780fd098e03ac9bf91d523ba041c5bb9050820f583c861410381220e4207ec0eb0e06004407e8fcb0122398a07ec08501163bca075c29101d63b4c0758011021103ae0d8881b01da03ac083801101fa47ac081810b022e1bf415c411784fe004470d92ff022e0d940ad8149212a43f408786ab0b1e0ec4241803f0811045e97f847d25cd042e008881b01da041c8e086fd2321040e08391fc81fb206c3f496e303020a3c21297070f62546c11d40eb82163b4c135810b103603b407e91bb25d64a6497a80eb23d6058413f803d25c103ae008881b084a03ac1cd40fd8216206c076810301fa47ac90897092ee5040e08580f5103603b494b91af01fa040c8f5410b8022041c084c7030e2a09ac79e41078e2a3822081c02904fe563a07ec81b002210941cd826b01d75bf407e93af2e0203b40758011051e1094367963310224fac11d40eda6fa097c185826504be03ae00880eb01da04f2080c167026503f630b8c6c81ef428c0a5902c81eb5cb46d282731e0103b637e871724c103ae38d82e10e0649ea01dc4912f85004601d826500210396b94836081c312dc0e740d7897a0f32064c5f9076d031e25e811e818700bc070406f80aa01ba060c4bb05d502a613f834c814f130ca9240a581161d2a050c4b71615027636c980880df10fc41b4069866a189a023c0530e7d010e25f895080430abc8414019896e07c2008c6b1004200443408018803f07848ad401b884e030200cc03b26fa085c00880210032006c6728db1012237e200dc4832d5d006610b8011031d005e0a286bb25190046aed801080270cec297804880231ac428b801300220adc01d80170fba4ddc3f484df19924e243e887e300ae006402c856b007e031410987470a4e555c2d2859f0a1e175400d89d519020c4455991f9073e0a2c04b401b89be004401f80c50026005c3e887e30076084c3a385270ad60adc00c95570b3e5f7c2ea40178026004415b8059098600ecb2e8057012e004c261803b2cba004415b80592856098c00b811d03d6231200bd2d10c22581c261803b2cba0adc02b805926ee10cc0e3830a80231ac428b821709be00ec0098011002e1f743f4801f086d005e00882170026137c01d86a7002e006c6eb881d052a035a00dc4df007e031401d80130986084c353843707b65294324948b058a025a00bc03b0026005c19c82371bad005e01d84df007e03140098011042e1a9c00b953b0032006c00fc2630705006e26183db0302105c2d785ad038a07d4182946901ee5cca00bc01109be00fc062803b0026130c10986a70ade15b4a4596850daa23cc00b859b2c9d005e01d80131992004410984df007e0314a45856f0ada5a1447982170d4e0f6c1318433066e005c297846307de013410040178ada05ec2ce80a9065e1dc2008c2170036016402b809709be00fc0628013003e1f8c01d82130fa21d1c00b801b19924e243ee84a900ae006402c821709861a9c131937700d21b4400885a30b3e0d1428083110a525ccc9d4845f14ea010c081804705764c02008c05700b22acc15d8011260101a600987dd00764ddc664938900ae1b2411c80691566168c063406980ae479c17f82db13bd011e9f2840314360e2c519404380ae479c92e906f1dde2d7c9f2401f8036015c02c8217012e004c00f83390c2a0e5a012d23f0bd2490a00fc01b00ae016410b830b26ee2b3200dc4df007e031401d80130986084c3539287293e15bc2b696850d99005e10b84df007e031401d80130986084c353829507b61fa4a52864929160b1404b818104720f5a009c03b09be1a9c009806f0792005c00d801f06ae097c40e8438803f00ec1e4861f052a5c3426f803f018a084c012880f003e010c3a385272d4d010e14a83070fca0f441fa8912804b4d3401d826304be0a54b86825509be00fc062834126aa025a00dc0170076004c03783c90d4e006c1ab802506b2097c04b4025aa860f1414b401b8076004c00b84df007e006c12f934d0185006e075803b002601bc1e480170202186c14a970d09be00fc062821304be5ccc9a6801b08c611ac02686cf0fca1f4cb088747014a56d428085030a2a31b4072806901e9006e07980fc802f00ec009829500de5c3412a83c909be00fc062821307ca005c28a937704c6006c0129343068206b402380a50321009626f880f0366007c3a385272ec5007e35387d306e2058a00bc03b002601bc1f282952e1a09541e484df007e03141098017082e4d0cb9988f30c2e4c1c28a8043047a009400f816703465a3c09887e52d25010e11783bd01420b541004025802e00ec26f803f018a0b9403793ed00260a541f282552e1a105c28a83c9260e185c47997332686097cb45837f0d9e1f941e28025124e26b45978b1f16d60b340664025807e137c062803b04aa5c349a1804f08d61454983861705ca097c10986a70db2117c3ba85290de608043a3837502721e7cb208043013a5ed46268c09050632a200bc03b002601bc1e48617002d006e18387e50ee1005e01d82130026137c01f80c500de006c1f283c9260e005a00dc2952e1a016c0b3801b060e) (ReplayFast.packedGroup 6 0x380c7748bc1005e0382025c119024e00048f38009005a3b9477185e30aca10a405d846d1c9e014c36193fd2f7a065ca6c8ee8805b10a4259841500961f8430a81812aa601f4063867f10ba140c3b080851a82053c8c48209040a208428c879301f20ff4670873d0682206403d802d2c823f042368521005603862f4855c809712cc025812d01c202ec990818d034a418c0cb97a302224342070c08500a212cc26596411f864ff421f85650bc6057428580e10b261ae4ab5412d807e512c240812d01760182096c0850e16324a025c085025a06b405d9241247e418c02582ae835b0214b20802d1f86600c9fe412d88521054bde8197025a02ecb5081ab035e36b4a388482825b59040168fc32832579208cc001023202c4773412182f2082208cc0011dce00248f381270852130491e80bb1f7e046430a955300fa031c0a78d411042419c92b8ce1025a492a08cc4d9247a00ac92c856524ae17840d68505249600fc08c925d09020994a25919d0b0e419a08cd23d24b2495c282802b087e130402884150c6211f4473874500861a8c0ae90d502424982063c491093a24f2004c00123ce049c0048119018e185491e8ee32c824e5c0db818d054a4a942408060836f590477193971b5a031c30a923d2476018491f80250a42324420a8be7081a14cc1959534823302c477140c79dc6046491e91d309660df492085650bc6031c48188750fea09948cc4119a47a01863859244801302ec04b8119017600048f38127036e018472781c51d125bfc004802d03a657920e2c0bb00c25bfc004802d08da00b472782a3097210545e08ee92c0a058c46f8eb711a60db4a8593fc80c302ec25c843f23a601440159397010a07147b3856902920184436886f0cc2571446a8fcb2c8e3f1caed8e290d6603420e2d3970c2a071c0e2848119224a920e3c1690ae25a3c042939701760a8c30a91d3082a00b42368fc10a6617a42ed852127fa2f9c1b682a4838b021405d870b1f8d06de00091d88233000408c8126826f49bcaed92728233476405d86f90e1613bc08c8137028b00247774137810a5efc6494119a3a6046401684b9121e393c3e280b32bc904660428fc30aca05840e44009abb60462000c001001204dc310929d00ca5a7209bc713026d04ee0c086150fc210a403e8d4110ba0c4c0a24137a3fa002609d80090176000409b81b282771c4c004c0bb00123fec0db8009000204de0328bf08013002405d82f68013000405d812702760994004412d91662d32004c0650012395c75e8f1502c600b4aed86fb1e3d0026032812d01063e6400495db0df63ff2004c083005a134409b8e2926b6234446e845b001208920e1c0651da504ee00080bb02760194041870d1e3506ce0498abe800306cc000808b062d06de04391688367000490b41ad896e1414998846f29bd0006389800082631c2447f94fc806714142f08cae800347f49088001017608747d540018066049c000813104ca086a09dc70d1ff104c601f821b0902576ca25813123d605f44928491032104c637d813a8003049c2b280bb006604c414991eb0f8a06b40008fea835b0a4c8f587c509724834059920e826302ec7d58127241e4834098918a8327057c038419189023384b4c824d059d04ee2b291c125ce425431b85e10275058e2378c6e82971414a9088ff02c500067f98e290a0a17840b18caf000223e2056c6b5015902ce01a805309a202ca098cd2326625374a9040b388de4cc40569523090d00ce3898ed323fa02ec0a58127005a02c40418ff50066064404184d111ba04dc7148f11026100ce05d80831fea00b413e80b300660646468971a806700cc26880bb11ba04dc714845a831f13ec27e813482971c4c093803f031e04b40c880bb012e3b4c059c0831f323fd431b80b3289611ac11280d10416052c2048f6c8323092c01f8f01252e378cb2091af0162138499080292fba390c0cb81ab21d6052cb66887310da566c44f9341253658643199478831f00fc0c780bb012e3b4c098c27d01063fd47f981310a0a1784a25851b08d6010c7b6418f9e025904058818d8abe4c82076c0ed2bfd053e30a8181085201f40a79552828b53dc1e9413382664ba206cc815028a0362010cf0d00424af203ec6150fc201f20c5d2e325da0abc8484101834e0dbc0804187830e0c6a0b1c565097a17843e28590828b4e1c069413d8852325a09bcff30a423faa099c2af212d04c67a982af1fe904b613b827d1d79008601092ba824f477c909808b024e3ec2095c5050bea55740af9370825332bc35a88e6824f02ec901411f890255fa07bc29b0d9d03b607680f71cfd03b60a18f33028e3a62065c0ed0196004490c870523b1032e14880cb01da01047d580811da5032e06580ed224d045e0458f8c81db1c6c07680cb00221c0c8f280410022045a08ec2710da5045e3818291199903b638180cb0022045c02080ec822f032c008808f2e3d03b60479146819703b438280ca82135b542b490f48197032c08481b6821711b460841098e0603b2070c15d294e4d7c07040ed81da004490c40ed8e3603b406541078022479207ec46b08da354c92a40ed802201048f240eb80824922065c0fd2426032c38281068197042407e80eb1036004494f926101da47040328011098e4bc425b970123d6032c9bf90948213)) (q (ReplayFast.packedGroup 6 0x28430a84c30fba511c00880d123b647948ef86ff087e12d4837955d11a2236c43a80ac80ef012c01c80050002004404891e701b201dc050d2450dfe492203bc07724ee1bfc93a40778056033407495eb11ae4d7425a809d0bd201dc0d280a10dfe49bc86e94ef20dd028683980ed24e501de25a80e900560334af5809d0996235c9ae88d1087e1454028932100ee120c6df8c7f2eb61594561815d10ce41cc36e9064813b499c37f926a8097001401683b8804f043c013402d81220012013d7cb2ece069c0d194d0800b00148ec402184e2065cbc94005800200b40258021013a1ac405087c72542378c5a486150fba04e40c0816921d6099483c809b23d609e40138de30d621f1c26191af01ee0be431792330b4e140c05e8883113e0012050c001013a486c90782650c2a130c3ee94472572004409d80f723d618bc13c846708a6140c28485a71a4e48ca04ec03900b2043cb50817b2f1a0a9c240869b0a5a568470f975303fe574c31494708043012c016800101ea008497d8e0f1c224a649758079211e0274270932104ca5f740cb91bb21ee5b5413a8af2813b4afc16c96e680f35a84132869b2ea601e2010d1fd009600b40008011013a4ba4982930725e6135c28280a105ce11acb5080208143159402881a52f965f7484b81330922057413880a0813b483c04e80af004309940848039016611ac23780211ac61384990966b1c8606acbd09470816702cc84691b90286142413a80c0816700ac28285e100861d140a19024815f00e402c96a1054e0994240869b00f2065cba98e0d283237e203cc039007701e4a7996450075027690781a52f9609940d2932101ea0084908852108de00ac28285e12f7615748f580f90279008601082752369012e01680010166012c38092f48097000401680b3013a02bc00080110096035490d8615029e03448f5846704f200d206ac46b1aa61aea068c6150fba4ae401c8059021e5a840bd8d41054e120ca9995a10402107c21684e10b9a188c5a2404b8ae205a4a99804a813b000401680b3013a02be380929a813b000401680b30096004405780d101b203540c6848304aa2f6416c809c81ab035413a9191237242f423e80e281ab062c23e80d50286423481280e38a0a178402140d98072016408796a1054e120c6b184e12a1a4c84721824503565344a1995f12d06036c06c97f3264a11a2057c1a52f965f749908491093e120c06880e317b2095404e827104f202bc369409d8316027401040e3807206949a4807681a31c0497140b380224c1497c92e7253e4bfc23e80b325e2185426187dd029e511c8f590fd04f2052401a40b3a53e00ac97385650a0a1784021874521fa05740d297cb212902be3ef91ea80fb01f493940ada1ba41bcba680af0d42047203ed073300649da025c011260a1c0498040358fba130c5f480f101a100ce3de827128d500b68ec800381063eaa000c0010006478a004c52121a5000e00180090002049c0198035009601f404480ad005a3eea056c08901763f047e1957d26f23d9ca5d8f4c80fb44dc89e913f017613147be9379206655f4492955d215a0e9409c83a8809744ec91e925724b24de4abe906721aa2abca9f850c806b00d426581e1009601f405d923b247e4904290937920c655f444c90d080fb078406381e1096602247e18fbd1f824de458c8f4c806b44ec91e924b24ae496405d84b9163200d4833856901c64352019c00100fa049c00080030066476405680b3018f02247dd40b381121be438581bd2bb60fa2056c6f90e16451caed8c98806700cc03ec0bb23a900ce2b2803503c2035c04480331f7500d689d923d2496495c7df87cf0339000e093800100124764032800302fa0a4c4928491006a0644b954035806a493c9319241234202ec0b18fc2806b035c8ea80338176476c7d184b30996014c8eb80b3006a02b2001c06523a6031c089807d04ca000c385926e800747543e280650262476c28280330e160f0c00183e920de23e428d934106b6437203ec06500fa1be4385813680fb474c089807d00ca12cc26585650bc61f1408c8481022203840298515019a29a46418bcd2b522fdc3598c7c8233018408c814b02ad046638592668227019423580e1019a03a413295db0226498c23c92408227474c3e283c311fa235408986f92491044e23c9521233d03a60e582e908fe48fa063c06501ae031c074924f24c6490405d8fc303a6569c86c88df0a36234c83580cd2c4503a606380d723a612cc08980e90e1609941f4411399660382074c0e920c648fc113923a81d31f14098906901664192070c177021e523c03140c781ae474c03280e101d2031c088d1d323aa02ec7e0814b1f2503a603280e924c649040b191a081d300d403285650bc61f14074923f03a627b4a6c90d111be065c47d94a10786027c06640e98f8a178c2b284b3016604c48cf90690062077c657814d0a064f8486b40e1a476493c8cd814b2499035e0858318818f1cbc920407d80ca09c41408063234205dc0b285e301d100ce2b287c5006501ee23e80d68013000408c800900f6046c10a407b801202c2025c5e90be244f2016c0bb0e16044c2064009824e0464004800123ce012c016870b0289012e093800123ce002408c802d085212cc0258eeb0c2a0604aa98d410412140c7718e6f01f2) (q (ReplayFast.packedGroup 6 0x11bca55403ba686081a019c7c51fda2fe2012c079214d000e0128003006600448ec870323c900ce0198025000600443829218806b133c2658e5c804b00d48f180250e1e000a01ac02500671c6c0014025a3b2485c3888002800b01445f992de8007001400180252a6e3ee2012c00300fa479a001c04300ca000c0029537004a1ac400884c72c1e5c0467f937f006600ec03b80b308d60d4401a8fa6807700cc0218025098e4dfcb80960f0022001403280032a6e3e9c7148351006b3ebc257870701a900ce0218025098e4dfcb80960f00ca000c0458034804b00143098043000654dc2d98061007600cc01295d5007e13742408465018a0282019c0af1f75009600280430c2600cc0308065004a000c15995371c5201547de8fc31ece3d34230835080ab0014a9b8e290086184c019802500ca000c7d780ad0bea1c4c7f88f5b03a23dd201dc0610086019400280032a6e015405b8fbb00763f0a05bc7190e264042056cf6f1eaa030cba284291f9d0156030804300ca00140128613000654dc2d9803300aa02b47e4870b07d102b615980ad015f1c4c1bd40ad816e1c640684061800a184c02180af2baa00fc26e80c5015a0182050c0a10f910186001807d01ae018492340d78086019403e80af000600ec1a3926e8077010c0028025016611ac00180e50db2251c01d870b24d2437c2a09070807700ec86e854120dd02de38c8713262502ce01f84dd018a57543099699009e0454086824904de5ccca1988092bad02be001804300ca001401282b30c2600cc06b808b0166033405b9247247e4344831924115f6603c47c88dd015d02de22084cf0c26036446f85b1015e02dc8859270816f02dc37c86db21be01bc83840d991f6234cb11906920e241ac80f833f05d9035e04580d681ab3ddc7ae80c31fa903467b98f5901865d142148fd280ab0f9c02a40b7a0e60d2c87040b3a476493c869906501865d1421491d2815f16c4a59960480fb022c001404380863b2c00180052a6e010c1dc4077807e1374062861300ed01c623c847b200901567ec847b1fdd010e00295370206000a01dd26b2bb6499a001c00323b10096309810f02ee0824214807c8007000c002803b098e4df4b80937f00220194a9b92110a2a47ac160805120aa5a3490c82a9004a300200ac463002a0da201dd21b000a184c0018065008605f4214803b004e4844032851500a2015482a81472191015616d8b54808700140018065242201f430980552baa00fc26e80c500e2010c056c4810f925a64050c809083e1a4c42f4043825e01448f591fd096e010c01780a10f8a02b42b38d2b0136165c23588fd009e21fca5b40ad8e1a43e2050d0fb25fa080c9724043896e424c812908b21221f142b3804280e3184c0b296a90352578caa78d9a80ab01f402880650a2a54dc05091fd0c2600cc09791eb00aa1ef405692c321da420c2b380710c6e09948da40ad896e184c019953720aa5e5c06194fd21f63db446888d70df623749ae90fd2c0a56ac2cb4055896e04bc8f5861300aa4b0c95d90ed21061f142b38d2b013600bc65685970aae559202ac4b7025e47ac309953700aa02b405780c321f638c437d81f728b643f2057c46f25ca1bec71892e703ee516a056c4b723d602b406194fd21f63db487988d10f8a2374656980715f102b68f5846f04ca4b948db968d0f8a0be46184055896e424c812908b1ea61f1402a856708de135402586b303e1028624191fd0d760b4c16d8c0327da316a019c1652d5215dc0d48033161101f6309937f021e05dcb8a943b0402018cbef829c80ef120467080772d3101e62ab80b680ef14ac293865f0cca50cc082888880a30144283850b25290146845850520f1000e00191d8809710fc282848e8007000c76940438a0a11f431881f0807706a40b38204806703bc6db4003800a54dc0014027821e0482002c00100220014263960f124a4dfc032817d004e00cc8ee8707245500ce0198035a3a641442c680dc806700cc38384b12412488c86691f708f2030a019c70720bd00b683986ff20dd009e0008005098e019c138892502fa04e4032937f26fa47ac908920f20aa47f4909802f1586240447e889f10fe08848c5402585f2462a010c5e9004900160028ecb000a000400880210e0e3b7a012c52108e61b7401940219da6001600080110d6201440028cff096a012c01c80770142233c01680d723ce009c012923f1b5a490c924923b0dba110429080332482130c30a87dd1692511c0bd90d120c624240108834806711042b294ad11be241c22c86df0b79009e3588cff0142035c01386150fba0d2409c8181006a5e6c1389675230d009e3588cff0142035c25a802724da499492885f50a0a4fec02188d721b64d740d297dd2f9641b40ae96e700661662013c02b0d6233fc05080d700f217a4013924f0aca1414021820f21a605740d297cb20c9009e03c85e900561ac467f80a101ae12d42908027019a01f4af5855d0dba234446d80f9015a4b5c43a8265234241ac86c8cd3027a474a013c0790bd21ac467f80a101ae00e425a96a104ca1a6c12d80270dba02b46de803a815b10fc02885652d7e4fea013d2731b921414013804321c101e63588cff014236e4931924d300601e4834403baea600ea050cd632ea901de02580050002004403b802d23ce) (ReplayFast.packedGroup 6 0x1bfc001826b0002000c1488eda8003000401a96b500560b2400181b28057015401a96b5000202247da400b85f200ac05c80b50892002c3cc40558002015401a96b5012a55bc0428c4a812b015412f8055006a000427884ef012a0284aa3817111c25a448bd90ad29de410204ac001244213bc2788095000244c204ac00123ea00d405080b7012a4dfc24a80bd018e00c405890ca818f00048c940bd82ee01940634095806a1414032800123ea12bc28a80950062113446b888126ba033cb548165092a02f4000905c817b0be40af80bd167a02641868315026a0c9cc0a40cf806a00c40588505095e000481582f9025610743de87c32212443c309842f075e30b204ac0350a0a12bc000904d0256057c06180950f8642fc2b291cf02ca54a48e640c7867a4f8205bc00100ca48a2058c567016d02860008edc80ab00040019144806b481c000c001011e000402a80a10162000402a80a12d6a00d4ab78f848143160c001405580aa0244000408b89c2061a02ac001011e00d402a913700823e0202ac03500aa000a01ac085000100ce4039334800300cc01a800080e713140c440638116451a02ac0411f4d00d6135803300aa00d4031800080e305c4856406380c61c2c164912f01120c7a031c0630e16097cb4891f32d2201c49bf810f02ee5f1424884970df2099c17182dd246254ac0ff83850dd901c68c88071029601a484d407180ca489a034c2810a16057c02840638e1648b201ac0552d6a015c12f80552d6a00cc01a8e3d00c601a438580e51cbe3c9c79780530aca033a034c0552d6a015c02a8ec50c9e5ad4019870b01de03940508e5f1e4e0224756842f0c2a053c6a08ef901da142417c8ca71ad630d2031c0331db101563859204806701a404980690066015403180bb01a901a601980550e26000c0f095db0df2451a031c00303424754049811f03c1015601980550176000c08c40578006025a02ac033021a000c891403384be09ac019404d8a160152019c64f00d23fb407b8041018e00cc026805700e2018c06f870b01ea02ac044807281eb17f403181390a2a03d4944909b02e2142c02a910081eb11e428297ef0d822f7206fc0630272037c0c1870b2295037e28a8bcb17ba1c2c8b985f508f21b04bf7407180820a343858fd30112452a02bc05700c604e40ab84ef03bd015e3e2804104e2055c4a785fd02b251240448070809b0134044912a809b1c2c1a940338c9e01a47f680f7018e5a4406f80f90a2a00cc8f685f50a0a329c3098af6806703e428a96910c9e3fb402b80f500c6019c09c8165092a0414133830d009a184c0fd87f118e600ca082cfed0d76120c63e81df0a16141482540f581f209c407a40f9ad220384081848281eb193c7f6851501ea00fc082846b08f211ec027909b232203e40af81c0820b1f1438591912596487c244848b091a033a07acfed0d76120c63e850b0a0a415a06fc0f72d22073403480c701be47bc13396910206193c07a404d84ae137401f80c505921054082804d26860bf400a410589ba00fc06282c9082a582c10385d5083614ac99a410389ba00fc06282c9082a040a07acfed0a2a0c3490e9059231e142417c8c2e81bf0b2407a406984be09ac07b80c7020a01a4020870b1fc602248aa406985921054034803f09ba031408182672d22145418691ff01be1c2c83f40df8bea5a44283870f0e164ad494191910c26037a034c4830592105437c870b0e1e4acc6f792b5273a0ad40348d20820b031c9004103821e05dcb05843c81ef08fc13586f901ee1c2c79e40c78206031c08281092afa4de408880bb0226576c08cc70b1931044e0f0809301123d347b394bb1f810446891810d81264752084c111020b031c08181052afa4de4084810d011201047b28f4b29763eb2086c1e12bb6253a084c0410211031e081810d0226031c08c80bb0236045e04981168237451c04481bc823345640499248818f5d0406380bb04ca1bd464c40c7837e448c04980c68227040c08681188223040c08981030221046608881138176025a088cea5042a024c08d410d8082040c37c8fb7011244ca084cfa70112448a082c10300822fd2081c109020a576c0814109800609ac032870b0df23cf2082c003059207342bf80f5882a078400186f90e1603d4082826b244d0416387800300ca184408183c71dc1040e032800301ef10ec07740f5a456019476f40f384d6000a078c4252c165ef2030c50705f203ec03040ef8e161c3c79f40ed9cfa1c2c73d40e5a3221c2c76340e3a1c2001c93b40dda0da001c80f40d9a176001c8d140d7812603560448fa280fb01f430b40d181a217f496d40d1a98e3aaa03ec28f00fa1f7c10f9770819f17d428284af087e00c431b8128817f015c0b5958700c6125406740b3898a05fca1586410c2215ac02b84e328720b7c059860e808b0114270932103ba03cc11982d4816f053410740b3898a015c14f86ad09be05fc320861128561bac16f8527024902be17c8adc815b1e4ca7d40a19e4e17a479b407da9ee205c3ef83d480f3011427093212a1a3f5c72181b502460cb203bcdbb09c201146b18059057e0ca41288469102a093a000c70f000101860a9818500e9015604d802f0ace050405f94991b66075c9c740518f8a12dc31b952100a22364245971880a312dcafd95208087)))) (q (q (ReplayFast.packedGroup 6 0x184466383a12856060c44d82e302be09fc5f7402181da04ec37e8020814b4efc54d80da810b05ec0029191011202c408783a102763184065809c805300a40428003014900a6014810183620012041c14b0b0600aa014c02900060014041911e80530b2420a8029022a050c1f095c7006a05d42b8968f02024cd20a1c005028603a4002813b2245050e076813b00550456049800501ae04740c1827f02b604c2014c0930052050c01a828f0fd2130c21281812e0e0f543dc979903fe04549d596f0828700140cf815122aa40fc8c08509028613e20cfc0ed024f04ec37a81268053024c014800482a304ec37a9156827711f4bb440298052060c09d962d021204940b18cd30a120be4437887f075904ee0c1827f203a04c601e802a81db04942c181568143018c00380a104d603b2088d009271a1432050c0a101a2131449680ed810e038a05cd3792afa044424280ec81430344027813b039a3264098979f010e060c05081370c6a11f40189379022100c601880fb02a20be42848451271a02e209dc04f039a326404386f5027504c60438130809f0a4402740af81f602ba0cecb99071a2e5a0cbc4772815018e06f800580c600d2000c0010009064600082b0831b0004b6a418b80025aea0c4c0011b8d061e000970a830b00047064183800247aa0bfc0011e3d05f60008f1c82ef000478a416980023a3a0b1c0012121057e0008e1e82af000497e414f800246fa0a5c001242d052600092f6828b00048b4413d8002424a09dc00124bd04de000923c8267000493041318002495a097c0011b6904b600092ee82570004976412980023c62093c00125390496000929a824700048a64121800241e208fc0011bc5047600090548237000484741198002423208bc0011ce9044e000903882230004833410d8002422a085c00125e1042600090f8820f000481241058002432207ec00121f503e600090bc81ef000487a40f5800243fa077c00121d903b600090d481d7000492e40e98002459a072c001241d038e00091d881bf000490840dd8002483206cc0012425035e000921481ab000490d40d180023eaa067c001243103360009082818f00048da40bd80023c3205bc001249502d60008df8816300048d740ad800246ea050c0012339027600091c2812b000488c40938002462a048c0012371023e0009048811300046bf407f80023b9a03cc0011e3501de0008cea80c700040e1405789ba15ac143404f8002485437a9216806b0004893402d80024a5a015c00123f9008600092a08013000478040079da60006000808f0112000402e802b00ad000604a809300c6010404a8009000e00b4000801124e6013c779926b098e4574492811f037e46a409c925524ee00c4aca4009804202440044021800e0084015808f006900ae01686752e6100860278007005a0004008802100560104779811f24d65e7cabe81bf01fa495407191d28057001c01580010022398c1488fca809f001c0158001002203ac7f34021800e00ac0008011009e00d41488e62800f001c047802d0042010400180768043001c04780790042001a03cc007036200b2010c09100f1001e01680630082000c004809d0042047c0f080930082476c000934d0082474c016811f021600440df84c7124a04e48ae870323ce001cac3807e800f000c0f091d701b200c4003959523bd01fe0208003000200440df8619005a047c0f09225098e019c9a6832106aa14540668c6303c6076457a8ba1037202b4ae84007a4da001c86c4021812a024c0318041000600b400086b119fe0084240808a8043027403180411dd20024775850500fe3bb4001861901a213347728bc1004229fc52b8a9680ff02540048063013a024c0208eeb1dd211e402080392b1a06ec0cb807e8013018c020802d0002004404a809d0142047cbcf93792afa06fc04984af0216474c8ed860301625ac4b92800921b502c606e906481430254031809300823b2a04ec095033e018a04ac06301130104001802d00ef078424080010022354a031c06300ee035a031c07700c501e601580031ef901de000802b05223932016c02d00ee01e4020808f000600040088091228d01e6016802b000200447db4077805a01dc04480930082000c02c80010d6233fc0088d6f03c23ac427084c7124a06fc03c833081130104044404f8082000c000801103c2013c7584089820e000203bc02d005600040088e630522000c08b8fca805b00b4048802d012600b404482c900060784270803f00021ac467f80112a1a390c74f81bf00ed022601682c900c7000c0158f7a809f13840df957d066100b6031808f000200b49be80b4805b018c044802d012a03a40008011016202d40df84c7124a04e404e86ff232249bc93a80312af100b6031804f0142018c016804f811e02d2016c0b1007200042618095095e018c044941501d2073400881bf26f255f449280450272120c01691db2ace013c04c835d041902d604486ff1ddd02c6044802b0dfe3f1a050d37d000102568ea808980c6023c000829100560104726406380c60216001911e80c700ac00082910dfe4cb202ac07d2ee900d600080110006451a015c089010a00aa005c15b001500ae0008055052200ac008806300020154148802b006901560158e9e806b1c1c88f402b8002000c14880111dbe) (q (ReplayFast.packedGroup 6 0x4e04680068003003c0718013030600d42fc8401002e006426380670076249402186190a2a318c00080288033060c2008159032a045c28380fb0a2a2b640518b54802f00d400b803b0306131c9be9587008a0564015818d1dfa23e447480dd020a239406c4017800e004e0718013011a048a009c18304f2061c02e85051aea0304235808d1aca022c00f400f817600aa002c0e5001e00440a580050042001400d8003082a004c00b96910166060c00e8a6f01be024c0158505003200b200ec0032d22105405980df0306024c01580690239005e01180048027004c07980048027004c00e80050006097c002800300365a440c180df0f8a0634002802b1fda005c0c9847d01aa058a00bc7c5002e00660a68104802f3fb400c4013800a03cc002801b02ca007401384952d1e5b3c24b84910026120c00b80032d220d9c070864f0a2a009430b940f0fe232340b68fed16e500962178173273a0ad40124027ad520012009c0050036007426f816500065aa4aea803f092a125c06282672d1e460c012861727ba0d04334804900261bcc1ba818e804b00cc377401d80360194002401b800a000c0038083000900662828018800b001401a400980b615c4143400580120074148801b010e001200ec01d00370044004c087001100362b8809f2ae2011a004c01b00120016002813280130094006801b026e002405c4025a822006e00d800e803b0204002817e80370034015804d2c424de4aa3957d0306009c09e801b004a576c00e4027804e576c017846f0312033408880c6805f009408e402780360472012c48501fa03e431b80308037006c23e802f2321006e24280fd01f23fb4018400d801a038a004c46f08fa0022006c0df00560134006800f800a033a006c06b001a006c01280fd001e1a42012c8e1013e05ac05f857729a655c409a83770e5a4dcca5c9474803723840c181590a0a17e403a802d11fa235403d801b08de097c0c5401b8a0a17e4470818300ea23f446a807b02b21f1434897ef04d604240ea8fec801b00340a5400f88fa09ac0ab400d8a0a12dc2fc800d08de11f412f818b2a42235c9ae80751ac2060c0b8802f2bb60622006c5f90a0a1a44006800f00f6235c47a935d00ea060c0b8810718ae012c06487bd01ea1e0c00d400f82c604240a98171004a060a006c5f90cea576c00780cd001a03ba007c5f9004e060c2bd800f0239013604080068097141c0a980fb04ba23acabb4009816e576c0754005800a021c0044047a8a22e94069400981c600240408004805f055c084811102c500a628381208013097c004402782e20412012c5f90f8a315cbf7863102c500160028034801f054c07d802f0bf212dc282846f0052315c3e088d70f7e1f1447a8a270191003662b81710f8a060a004c26b005600140038291001223849bc8183001a003c2fc8159029614147f687c5005a5fbc23e9190801f051437a80e8801b04ac37a812c8013001c1488025001e00340b88183009e1bd409e8009029d0036006813d029e055c07e8635009900362fc84b70a0a136c351800d0209003e1488005022602540a2802f00d2003c0388182804b001c148806b00c6028408c812b025a0244088847d0c6a03dc0188171030500360a08199001a3582004c5f900c2052a002c00300120734035829104be0012004c02b039a002402e8063004a000cb488183004e534c1b397c702720634023814901fa04f42f08b76808f12dc26d80530d461f14025402780060024b488183039a0174031802b004a014c0a584b70a0a10fc35187c5004e02b42f08b10804f18dca9082811251002601080092ad210fc0e6806b000a009400180270252018c0be85650d4623c4468807b04c201e2013c003004e160c09d8156801304dc0418008804b008c015806b039a00940019691008e040c58080e0808f011c0e6806b004a000cb48818305220174031826b009f058c8c8806902ad011e0e6806b004a19d40278002808b0164022404387820c82005c4bb001500ee14881be805b0a040284029896e010a013c6751c12000a012c0050047097c001400f8d46141425b843f09b6014c2b3806f028e026c0078867110a23e401240218592000a007c4bd008d001601a80030126001c0078005059210540108e09024e008c14781790cea009c08f84451982141431a8bdd00be2db2013c6d902f21094078807d004d008e0c1816104fe04c2010c2c9082a001c049800f000a1b640168583025a0614087826b04ce04ac010842502f203c402a4021830609fc22381910079003e01a8003001e06c4003400f800600141648415000e008406b811d1b3a037c28a8023084a141c0ae8053005610fc23e94fd2dce5ff446b88db020a22049ae8167158603640d4936b16060264036800e8047057425f818301fe18d401540219b3a4644048808f0a0e12fc0ae80b108fa53f446888d711ba22049ae81972bfe031c05684dd0042060c21297fd01f2059c0d4936b2a9a07fa010c09129fa235c9ae95ff015a141c04480c3004203e404e81a90aee10bc30995ad04ae00ea010c09100465daa002c0050042040404b4021800609ac002c0350052000c002808502f61b640878c61014a008406d80ca81ab11aca25803f002f1aec00b84770249032e065817b021e318406a40db898605ec0878c612c0e) (ReplayFast.packedGroup 4 0x401596b500820394261850f0a2200e402c82a700ee54b401481290bda0dfc00284e1050e00242ce859b02d22d5c0cd80372fca2c1a002c01d000200acb5a84c30a1e144401c8059054e01dca9680290252010407280ab06fe02f452b85210946001414d8b1c80530164192401f8002002c288850f0056007401c8059054e039404680128033130c01c8059054e13846b1969900ae0aac32f8cb680270074b5a8041015200042818059025e01fc0aa80c1007a11ac23780eb016e1384b4c865f0555002e1bf8219000235ac00e80410152140c14d801302aa039401580c1023a12ec00f886f10fe03ec005401381520dfc0e6811700fe05dc17c80af0802028c5d64005822e05bc0b44001800a000400e80410006004c01a4005803a010407140018042024c00e804101c60074020800300565ad41f584c7124a010c9a68183004a008401a84010002047417c80292afa0064285968d183d00060029379000100a600e8105004a00b401480d8805b01040df4029803a00ac0208003006a2abc44a887f0a1a0392013c0050002009600e801100475ad40154021803a4574015401f82aa1fd200ec00501a1006600c810a803700140004019800a1b64000401784f2038a007c6a926490006068804101be0394001800f01c60bec000934d000d))) (q (ReplayFast.packedGroup 3 0x143c288801904ca1aea006c021003a010403f802b02aa0004281800b0182007402080e508fa0994075400b802e001a002c02704320dfc0e6801d0002010400293792afa5f5c26285a10b4a019c021800b037e004414e400b86fe08640008d6b003a073400582f303d20794006801305f22b9cae880e72aa9004e08685ed0235003617981db03d206745ce400ba72a5b445954005803a016401c8041000208641bf81cd0152002c288850f00560a9cb5a84c301ca004c200801f00ee54b401481290bda001409c813f00124f1c27088b7017a1484016861d001a0a6c5e1400d801a029a016cbe7001a319a002c01d039a) (q (ReplayFast.packedGroup 2 0x74020808d01c50006002801d004e008c049802100160004015800d04ca11ac2618011003a016401c8e2709c20054684800f00110036049808d0019002e0098001800200ac010801d0a060104005800702aa0302009c0010056007407282ad08de005c1ef8012802f358c05a4013803a0044000802b08d6) (ReplayFast.packedGroup 0 0xc00080348007000c020801c800300140008183004a006c0398006800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36944 : (runProg 6 (evenMask 217) (s36944,get4 s36944 0) p36944).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1.H4 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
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
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [52, 4] (by decide))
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
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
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
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [31] [4, 32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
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
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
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
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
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
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 50] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [58] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 20] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 20] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [58] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 43] [58] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 51] [58] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 54] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 46] [24] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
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
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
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
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h8 h21 h56 h66 h68 h84 h85 h98 h104 h108
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u72 := (R u8 Z353 8)
  have u20 := (R u84 Z989 84)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s36944 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3240,(R Z7152 u108 108),(R u1 Z3 1)⟩,⟨(R Z825 u72 72),Z4380,(R (R (R Z7591 u21 21) u85 85) u98 98),(R Z825 u72 72)⟩,⟨Z1620,Z5512,Z1620,Z1620⟩,⟨Z2452,Z6586,Z2452,Z2452⟩⟩,⟨⟨(R u8 Z355 8),Z3417,(R Z7256 u98 98),(R u8 Z355 8)⟩,⟨Z1113,Z4594,(R Z7691 u98 98),Z1113⟩,⟨(R u68 Z1854 68),Z5758,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2655,Z6916,Z2655,Z2655⟩⟩,⟨⟨Z588,Z3747,(R Z7379 u108 108),Z588⟩,⟨Z1345,Z5039,(R Z7814 u104 104),Z1345⟩,⟨Z2112,(R (R Z6118 u21 21) u85 85),Z2112,Z2112⟩,⟨(R u56 Z2866 56),(R (R Z6993 u98 98) u104 104),(R u56 Z2866 56),(R u56 Z2866 56)⟩⟩,⟨⟨Z713,Z4116,Z7483,Z713⟩,⟨Z1501,Z5181,Z1501,Z1501⟩,⟨Z2330,Z6378,Z2330,Z2330⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7072 u98 98),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3267,Z7177,(R u65 Z32 65)⟩,⟨(R Z904 u20 20),Z4436,(R (R (R Z7615 u21 21) u85 85) u108 108),(R Z904 u20 20)⟩,⟨Z1644,Z5600,Z1644,Z1644⟩,⟨(R u57 Z2490 57),(R Z6630 u108 108),(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨(R u65 Z441 65),Z3538,Z7280,(R u65 Z441 65)⟩,⟨(R Z1145 u85 85),Z4644,(R (R Z7747 u98 98) u104 104),(R Z1145 u85 85)⟩,⟨(R u101 Z1897 101),Z5793,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2700,Z6934,Z2700,Z2700⟩⟩,⟨⟨Z643,Z3787,(R (R Z7412 u21 21) u85 85),Z643⟩,⟨(R u27 Z1374 27),Z5096,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2175,Z6186,Z2175,Z2175⟩,⟨(R u56 Z2884 56),(R Z7015 u104 104),(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨Z739,Z4160,Z7506,Z739⟩,⟨Z1518,Z5278,Z1518,Z1518⟩,⟨Z2368,(R (R Z6438 u21 21) u85 85),Z2368,Z2368⟩,⟨(R u57 Z3106 57),Z7092,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3283,Z7199,(R u65 Z125 65)⟩,⟨(R u27 Z954 27),Z4492,(R Z7646 u98 98),(R u27 Z954 27)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5657,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2574,Z6692,Z2574,Z2574⟩⟩,⟨⟨Z486,Z3603,Z7319,Z486⟩,⟨(R Z1197 u85 85),Z4688,(R Z7772 u104 104),(R Z1197 u85 85)⟩,⟨(R u37 Z1915 37),Z5851,(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨(R u56 Z2768 56),Z6953,(R u56 Z2768 56),(R u56 Z2768 56)⟩⟩,⟨⟨Z675,Z3863,Z7429,Z675⟩,⟨(R u91 Z1393 91),Z5127,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2229,Z6248,Z2229,Z2229⟩,⟨(R u121 Z2942 121),Z7034,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z771,Z4212,(R Z7544 u104 104),Z771⟩,⟨Z1540,Z5452,Z1540,Z1540⟩,⟨Z2406,Z6478,Z2406,Z2406⟩,⟨Z3173,(R Z7111 u108 108),Z3173,Z3173⟩⟩⟩,⟨⟨⟨Z272,(R Z3316 u120 120),(R (R Z7226 u21 21) u85 85),Z272⟩,⟨(R u84 Z1028 84),Z4546,(R Z7665 u104 104),(R u84 Z1028 84)⟩,⟨Z1811,Z5712,Z1811,Z1811⟩,⟨Z2626,Z6898,Z2626,Z2626⟩⟩,⟨⟨(R u27 Z522 27),Z3645,Z7341,(R u27 Z522 27)⟩,⟨(R u84 Z1232 84),Z4959,(R (R Z7798 u104 104) u108 108),(R u84 Z1232 84)⟩,⟨(R u101 Z1997 101),(R Z6062 u98 98),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u56 Z2813 56),(R (R Z6970 u21 21) u85 85),(R u56 Z2813 56),(R u56 Z2813 56)⟩⟩,⟨⟨Z691,Z3930,(R (R Z7461 u104 104) u108 108),Z691⟩,⟨(R u91 Z1430 91),Z5151,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2249,Z6314,Z2249,Z2249⟩,⟨(R u121 Z2975 121),Z7053,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u8 Z792 8),Z4328,(R (R Z7574 u21 21) u85 85),(R u8 Z792 8)⟩,⟨(R u27 Z1560 27),Z5478,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2436,(R (R Z6538 u98 98) u104 104),Z2436,Z2436⟩,⟨Z3200,(R Z7132 u98 98),Z3200,Z3200⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3247,(R Z7156 u108 108),(R u1 Z10 1)⟩,⟨(R Z829 u72 72),Z4396,(R (R (R Z7595 u21 21) u85 85) u98 98),(R Z829 u72 72)⟩,⟨Z1627,Z5552,Z1627,Z1627⟩,⟨Z2458,(R (R Z6604 u104 104) u108 108),Z2458,Z2458⟩⟩,⟨⟨(R u8 Z362 8),Z3433,Z7264,(R u8 Z362 8)⟩,⟨Z1133,Z4602,(R Z7714 u108 108),Z1133⟩,⟨(R u37 Z1880 37),Z5763,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u56 Z2664 56),Z6920,(R u56 Z2664 56),(R u56 Z2664 56)⟩⟩,⟨⟨Z592,Z3753,Z7389,Z592⟩,⟨Z1352,Z5067,(R Z7822 u108 108),Z1352⟩,⟨Z2132,Z6126,Z2132,Z2132⟩,⟨(R u56 Z2870 56),(R Z6998 u98 98),(R u56 Z2870 56),(R u56 Z2870 56)⟩⟩,⟨⟨Z717,Z4132,(R (R Z7490 u21 21) u85 85),Z717⟩,⟨Z1505,Z5191,Z1505,Z1505⟩,⟨Z2342,(R (R Z6402 u21 21) u85 85),Z2342,Z2342⟩,⟨Z3073,Z7078,Z3073,Z3073⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3271,Z7182,(R u1 Z41 1)⟩,⟨Z908,Z4448,(R (R Z7620 u21 21) u85 85),Z908⟩,⟨Z1648,Z5606,Z1648,Z1648⟩,⟨(R u121 Z2529 121),(R Z6642 u108 108),(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨Z455,Z3563,Z7289,Z455⟩,⟨Z1158,Z4656,(R Z7755 u98 98),Z1158⟩,⟨(R u101 Z1902 101),Z5797,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u101 Z2732 101),(R Z6939 u108 108),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z650,Z3813,(R (R (R Z7416 u21 21) u85 85) u108 108),Z650⟩,⟨(R u91 Z1380 91),Z5101,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2211,(R Z6204 u104 104),Z2211,Z2211⟩,⟨(R u57 Z2923 57),(R Z7020 u108 108),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z754,Z4168,Z7510,Z754⟩,⟨Z1527,Z5420,Z1527,Z1527⟩,⟨Z2377,Z6450,Z2377,Z2377⟩,⟨(R u121 Z3132 121),(R (R Z7098 u21 21) u85 85),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3294,(R Z7207 u104 104),(R u65 Z130 65)⟩,⟨(R u91 (R u84 Z971 84) 91),Z4508,(R Z7650 u98 98),(R u91 (R u84 Z971 84) 91)⟩,⟨Z1726,Z5670,Z1726,Z1726⟩,⟨Z2585,Z6886,Z2585,Z2585⟩⟩,⟨⟨Z495,Z3615,(R (R (R Z7324 u21 21) u85 85) u104 104),Z495⟩,⟨Z1201,Z4704,(R Z7776 u108 108),Z1201⟩,⟨(R u37 Z1959 37),Z6030,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2797,Z6958,Z2797,Z2797⟩⟩,⟨⟨Z679,Z3873,Z7438,Z679⟩,⟨(R u27 Z1400 27),Z5132,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2234,(R Z6262 u104 104),Z2234,Z2234⟩,⟨Z2946,Z7039,Z2946,Z2946⟩⟩,⟨⟨Z775,Z4228,Z7554,Z775⟩,⟨Z1544,Z5461,Z1544,Z1544⟩,⟨Z2415,Z6488,Z2415,Z2415⟩,⟨Z3181,Z7115,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3337,(R Z7231 u108 108),(R Z298 u66 66)⟩,⟨(R u84 Z1033 84),Z4555,(R Z7670 u108 108),(R u84 Z1033 84)⟩,⟨Z1817,Z5726,Z1817,Z1817⟩,⟨Z2639,Z6902,Z2639,Z2639⟩⟩,⟨⟨(R u91 Z546 91),Z3665,Z7349,(R u91 Z546 91)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4988,(R (R Z7802 u104 104) u108 108),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u56 (R u8 Z2021 8) 56),(R Z6071 u104 104),(R u56 (R u8 Z2021 8) 56),(R u56 (R u8 Z2021 8) 56)⟩,⟨(R Z2853 u120 120),(R Z6975 u108 108),(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨Z701,Z4068,(R Z7465 u104 104),Z701⟩,⟨(R Z1469 u21 21),Z5157,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u37 Z2291 37),(R Z6324 u108 108),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2979 121),Z7057,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u8 Z797 8),Z4342,(R (R (R Z7578 u21 21) u85 85) u98 98),(R u8 Z797 8)⟩,⟨(R u27 Z1571 27),Z5482,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2440,(R Z6548 u98 98),Z2440,Z2440⟩,⟨Z3204,(R Z7136 u98 98),Z3204,Z3204⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3258,Z7167,(R u65 Z24 65)⟩,⟨(R u65 Z859 65),Z4410,(R (R (R Z7606 u21 21) u85 85) u104 104),(R u65 Z859 65)⟩,⟨Z1631,Z5587,Z1631,Z1631⟩,⟨Z2465,(R Z6612 u104 104),Z2465,Z2465⟩⟩,⟨⟨(R u8 Z369 8),Z3441,(R Z7268 u104 104),(R u8 Z369 8)⟩,⟨Z1137,Z4614,(R Z7737 u98 98),Z1137⟩,⟨(R u101 Z1889 101),Z5772,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2681,(R Z6925 u108 108),Z2681,Z2681⟩⟩,⟨⟨Z603,Z3762,Z7397,Z603⟩,⟨Z1356,Z5088,Z7836,Z1356⟩,⟨Z2162,(R Z6140 u104 104),Z2162,Z2162⟩,⟨(R u56 Z2874 56),Z7005,(R u56 Z2874 56),(R u56 Z2874 56)⟩⟩,⟨⟨Z721,Z4142,(R (R Z7497 u21 21) u85 85),Z721⟩,⟨Z1509,Z5214,Z1509,Z1509⟩,⟨Z2350,(R (R (R Z6412 u21 21) u85 85) u98 98),Z2350,Z2350⟩,⟨Z3089,(R (R Z7082 u21 21) u85 85),Z3089,Z3089⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u56 Z3275 56),(R (R Z7189 u21 21) u85 85),(R u1 Z45 1)⟩,⟨(R u84 Z913 84),Z4468,(R (R Z7628 u21 21) u85 85),(R u84 Z913 84)⟩,⟨Z1653,Z5623,Z1653,Z1653⟩,⟨Z2553,Z6662,Z2553,Z2553⟩⟩,⟨⟨Z475,Z3569,Z7296,Z475⟩,⟨Z1181,Z4668,(R Z7763 u98 98),Z1181⟩,⟨(R u37 Z1907 37),Z5815,(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨Z2753,Z6944,Z2753,Z2753⟩⟩,⟨⟨Z666,Z3829,(R (R Z7420 u21 21) u85 85),Z666⟩,⟨(R u91 Z1384 91),Z5109,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2220 u108 108),Z6214,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2933 121),Z7024,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z759,Z4182,(R (R Z7524 u98 98) u108 108),Z759⟩,⟨Z1532,Z5436,Z1532,Z1532⟩,⟨Z2381,Z6460,Z2381,Z2381⟩,⟨(R u121 Z3142 121),(R (R Z7102 u21 21) u85 85),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3302,(R (R Z7215 u21 21) u85 85),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u91 Z980 91),Z4524,Z7655,(R u91 Z980 91)⟩,⟨Z1736,Z5677,Z1736,Z1736⟩,⟨(R Z2591 u98 98),Z6890,(R Z2591 u98 98),(R Z2591 u98 98)⟩⟩,⟨⟨Z504,Z3632,(R Z7333 u98 98),Z504⟩,⟨(R u56 Z1210 56),Z4726,(R Z7780 u108 108),(R u56 Z1210 56)⟩,⟨(R u37 Z1969 37),Z6044,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R Z2802 u120 120),(R (R Z6962 u21 21) u85 85),(R Z2802 u120 120),(R Z2802 u120 120)⟩⟩,⟨⟨Z683,Z3878,(R Z7447 u98 98),Z683⟩,⟨(R u91 (R u84 Z1422 84) 91),Z5137,(R u91 (R u84 Z1422 84) 91),(R u91 (R u84 Z1422 84) 91)⟩,⟨Z2238,Z6272,Z2238,Z2238⟩,⟨(R u57 Z2950 57),(R Z7043 u98 98),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z780,Z4244,Z7566,Z780⟩,⟨Z1548,Z5466,Z1548,Z1548⟩,⟨Z2427,(R Z6508 u108 108),Z2427,Z2427⟩,⟨Z3192,Z7122,Z3192,Z3192⟩⟩⟩,⟨⟨⟨Z326,Z3376,Z7235,Z326⟩,⟨Z1095,Z4568,Z7675,Z1095⟩,⟨Z1821,Z5737,Z1821,Z1821⟩,⟨Z2645,Z6906,Z2645,Z2645⟩⟩,⟨⟨(R u91 Z555 91),Z3716,Z7369,(R u91 Z555 91)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5010,(R Z7806 u104 104),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u56 (R u8 Z2031 8) 56),Z6088,(R u56 (R u8 Z2031 8) 56),(R u56 (R u8 Z2031 8) 56)⟩,⟨(R Z2857 u120 120),Z6979,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨Z705,Z4088,(R Z7469 u108 108),Z705⟩,⟨Z1477,Z5163,Z1477,Z1477⟩,⟨(R u101 Z2311 101),(R (R Z6350 u21 21) u85 85),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z2998,Z7062,Z2998,Z2998⟩⟩,⟨⟨Z809,Z4352,(R (R Z7583 u21 21) u85 85),Z809⟩,⟨(R u91 Z1586 91),Z5492,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2444,(R Z6560 u98 98),Z2444,Z2444⟩,⟨Z3208,Z7142,Z3208,Z3208⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3263,Z7172,(R u65 Z28 65)⟩,⟨Z883,Z4424,(R (R (R Z7610 u21 21) u85 85) u104 104),Z883⟩,⟨Z1636,Z5592,Z1636,Z1636⟩,⟨(R (R Z2483 u104 104) u108 108),(R Z6622 u104 104),(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩⟩,⟨⟨Z406,Z3449,(R Z7272 u108 108),Z406⟩,⟨Z1141,Z4624,(R (R Z7743 u98 98) u104 104),Z1141⟩,⟨(R u101 Z1893 101),Z5780,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u84 Z2688 84),Z6930,(R u84 Z2688 84),(R u84 Z2688 84)⟩⟩,⟨⟨Z618,Z3776,(R Z7403 u104 104),Z618⟩,⟨(R u27 Z1364 27),Z5092,Z7849,(R u27 Z1364 27)⟩,⟨(R (R Z2167 u98 98) u108 108),Z6178,(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨(R u56 Z2878 56),(R Z7011 u104 104),(R u56 Z2878 56),(R u56 Z2878 56)⟩⟩,⟨⟨Z726,Z4150,(R Z7502 u98 98),Z726⟩,⟨Z1513,Z5247,Z1513,Z1513⟩,⟨Z2355,(R (R Z6426 u21 21) u85 85),Z2355,Z2355⟩,⟨(R Z3101 u108 108),(R Z7087 u104 104),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R u56 Z3279 56),(R Z7194 u104 104),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u84 Z924 84),Z4480,Z7640,(R u84 Z924 84)⟩,⟨Z1657,Z5641,Z1657,Z1657⟩,⟨Z2562,Z6670,Z2562,Z2562⟩⟩,⟨⟨Z482,Z3579,Z7304,Z482⟩,⟨Z1193,Z4676,(R Z7767 u98 98),Z1193⟩,⟨(R u37 Z1911 37),Z5837,(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨Z2760,Z6948,Z2760,Z2760⟩⟩,⟨⟨Z671,Z3859,Z7425,Z671⟩,⟨(R u91 Z1389 91),Z5116,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2225,Z6226,Z2225,Z2225⟩,⟨(R u121 Z2937 121),Z7030,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z764,Z4200,(R Z7540 u104 104),Z764⟩,⟨Z1536,Z5444,Z1536,Z1536⟩,⟨Z2392,(R Z6468 u108 108),Z2392,Z2392⟩,⟨(R u121 Z3150 121),(R (R Z7106 u21 21) u85 85),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),(R Z3311 u120 120),(R (R Z7221 u21 21) u85 85),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u84 Z1022 84),Z4532,(R Z7661 u104 104),(R u84 Z1022 84)⟩,⟨Z1786,Z5705,Z1786,Z1786⟩,⟨Z2600,(R Z6894 u108 108),Z2600,Z2600⟩⟩,⟨⟨(R Z510 u66 66),Z3639,Z7337,(R Z510 u66 66)⟩,⟨(R u56 (R u8 Z1217 8) 56),Z4912,Z7791,(R u56 (R u8 Z1217 8) 56)⟩,⟨(R u37 Z1973 37),Z6054,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2806,(R (R Z6966 u21 21) u85 85),Z2806,Z2806⟩⟩,⟨⟨Z687,Z3882,(R Z7451 u98 98),Z687⟩,⟨(R u91 Z1426 91),Z5142,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2242,(R (R Z6298 u21 21) u85 85),Z2242,Z2242⟩,⟨(R u57 Z2954 57),Z7049,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u8 Z785 8),Z4316,(R (R (R Z7570 u21 21) u85 85) u104 104),(R u8 Z785 8)⟩,⟨Z1553,Z5471,Z1553,Z1553⟩,⟨Z2432,Z6522,Z2432,Z2432⟩,⟨Z3196,(R Z7128 u98 98),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R Z348 u72 72),Z3384,(R (R Z7249 u98 98) u104 104),(R Z348 u72 72)⟩,⟨Z1109,Z4584,Z7682,Z1109⟩,⟨Z1829,Z5752,Z1829,Z1829⟩,⟨Z2649,Z6911,Z2649,Z2649⟩⟩,⟨⟨Z565,Z3742,(R Z7373 u104 104),Z565⟩,⟨Z1324,Z5027,(R Z7810 u104 104),Z1324⟩,⟨(R u121 Z2100 121),Z6096,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u56 Z2862 56),Z6988,(R u56 Z2862 56),(R u56 Z2862 56)⟩⟩,⟨⟨Z709,Z4098,Z7475,Z709⟩,⟨Z1496,Z5172,Z1496,Z1496⟩,⟨(R u101 Z2320 101),Z6358,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7067,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z816,Z4368,(R (R Z7587 u21 21) u85 85),Z816⟩,⟨(R u91 Z1596 91),Z5497,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2448,(R Z6572 u104 104),Z2448,Z2448⟩,⟨Z3233,(R Z7148 u104 104),Z3233,Z3233⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3241,(R Z7153 u108 108),(R u1 Z5 1)⟩,⟨Z826,Z4384,(R (R (R Z7592 u21 21) u85 85) u98 98),Z826⟩,⟨Z1621,Z5542,Z1621,Z1621⟩,⟨Z2453,Z6588,Z2453,Z2453⟩⟩,⟨⟨(R u8 Z356 8),Z3418,(R Z7257 u104 104),(R u8 Z356 8)⟩,⟨Z1114,Z4596,(R Z7693 u98 98),Z1114⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),Z5759,(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨(R u56 Z2658 56),Z6917,(R u56 Z2658 56),(R u56 Z2658 56)⟩⟩,⟨⟨(R Z589 u4 4),Z3749,Z7383,(R Z589 u4 4)⟩,⟨Z1347,Z5064,(R Z7815 u104 104),Z1347⟩,⟨Z2117,(R (R Z6120 u21 21) u85 85),Z2117,Z2117⟩,⟨(R u56 Z2867 56),(R Z6995 u98 98),(R u56 Z2867 56),(R u56 Z2867 56)⟩⟩,⟨⟨Z714,Z4120,Z7484,Z714⟩,⟨Z1502,Z5184,Z1502,Z1502⟩,⟨Z2339,Z6382,Z2339,Z2339⟩,⟨Z3052,(R Z7074 u104 104),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3268,(R Z7178 u98 98),(R u65 Z33 65)⟩,⟨(R Z905 u20 20),Z4440,(R (R (R Z7616 u21 21) u85 85) u108 108),(R Z905 u20 20)⟩,⟨Z1645,Z5601,Z1645,Z1645⟩,⟨(R u121 Z2516 121),(R Z6634 u108 108),(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨(R u65 Z443 65),Z3539,Z7281,(R u65 Z443 65)⟩,⟨(R Z1146 u85 85),Z4648,(R (R Z7750 u98 98) u108 108),(R Z1146 u85 85)⟩,⟨(R u101 Z1898 101),Z5794,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u37 Z2703 37),Z6935,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z645,Z3792,(R (R (R Z7413 u21 21) u85 85) u98 98),Z645⟩,⟨(R u27 Z1377 27),Z5097,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2191,Z6188,Z2191,Z2191⟩,⟨(R u56 Z2885 56),(R Z7016 u108 108),(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨Z751,Z4162,Z7507,Z751⟩,⟨Z1519,Z5279,Z1519,Z1519⟩,⟨Z2371,(R (R Z6440 u21 21) u85 85),Z2371,Z2371⟩,⟨(R u57 Z3112 57),(R (R Z7095 u21 21) u85 85),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u56 Z3284 56),(R (R Z7202 u21 21) u85 85),(R u65 Z126 65)⟩,⟨(R u91 (R u84 Z964 84) 91),Z4496,(R Z7647 u98 98),(R u91 (R u84 Z964 84) 91)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5660,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2578,Z6706,Z2578,Z2578⟩⟩,⟨⟨Z488,Z3604,(R (R Z7320 u21 21) u85 85),Z488⟩,⟨(R Z1198 u85 85),Z4690,(R Z7773 u104 104),(R Z1198 u85 85)⟩,⟨(R u101 Z1939 101),Z5854,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2771,Z6954,Z2771,Z2771⟩⟩,⟨⟨Z676,Z3864,Z7430,Z676⟩,⟨(R u27 Z1395 27),Z5128,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2230,Z6250,Z2230,Z2230⟩,⟨(R u121 Z2943 121),Z7035,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z772,Z4216,(R Z7545 u104 104),Z772⟩,⟨Z1541,Z5456,Z1541,Z1541⟩,⟨Z2409,Z6480,Z2409,Z2409⟩,⟨Z3174,Z7112,Z3174,Z3174⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u72 72),Z3317,(R Z7228 u98 98),(R (R Z294 u66 66) u72 72)⟩,⟨(R u84 (R u68 Z1029 68) 84),Z4548,(R Z7667 u108 108),(R u84 (R u68 Z1029 68) 84)⟩,⟨Z1813,Z5718,Z1813,Z1813⟩,⟨Z2627,Z6899,Z2627,Z2627⟩⟩,⟨⟨(R u27 Z531 27),Z3647,Z7342,(R u27 Z531 27)⟩,⟨(R u84 Z1238 84),Z4960,(R (R Z7799 u104 104) u108 108),(R u84 Z1238 84)⟩,⟨(R u101 Z1998 101),(R Z6064 u98 98),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u56 Z2815 56),(R Z6972 u98 98),(R u56 Z2815 56),(R u56 Z2815 56)⟩⟩,⟨⟨Z698,Z4052,(R Z7462 u104 104),Z698⟩,⟨Z1450,Z5152,Z1450,Z1450⟩,⟨Z2276,Z6316,Z2276,Z2276⟩,⟨(R u121 Z2976 121),Z7054,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u8 Z794 8),Z4332,(R (R Z7575 u21 21) u85 85),(R u8 Z794 8)⟩,⟨(R u27 Z1564 27),Z5479,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2437,(R (R Z6540 u98 98) u104 104),Z2437,Z2437⟩,⟨Z3201,(R Z7133 u98 98),Z3201,Z3201⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3251,(R Z7157 u108 108),(R u1 Z15 1)⟩,⟨Z830,Z4398,(R (R (R Z7596 u21 21) u85 85) u98 98),Z830⟩,⟨Z1628,Z5557,Z1628,Z1628⟩,⟨Z2460,(R Z6606 u104 104),Z2460,Z2460⟩⟩,⟨⟨(R u8 Z363 8),Z3434,(R (R Z7265 u104 104) u108 108),(R u8 Z363 8)⟩,⟨Z1134,Z4604,Z7728,Z1134⟩,⟨(R u37 Z1885 37),Z5765,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R Z2671 u20 20),Z6921,(R Z2671 u20 20),(R Z2671 u20 20)⟩⟩,⟨⟨(R u68 Z593 68),Z3754,Z7392,(R u68 Z593 68)⟩,⟨Z1353,Z5070,(R Z7826 u108 108),Z1353⟩,⟨Z2135,(R Z6130 u98 98),Z2135,Z2135⟩,⟨(R u56 Z2871 56),(R Z7000 u98 98),(R u56 Z2871 56),(R u56 Z2871 56)⟩⟩,⟨⟨Z718,Z4136,(R (R (R Z7493 u21 21) u85 85) u104 104),Z718⟩,⟨Z1506,Z5192,Z1506,Z1506⟩,⟨Z2343,(R (R Z6404 u21 21) u85 85),Z2343,Z2343⟩,⟨Z3074,Z7079,Z3074,Z3074⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u56 Z3272 56),Z7185,(R u1 Z42 1)⟩,⟨(R Z909 u20 20),Z4452,(R (R Z7621 u21 21) u85 85),(R Z909 u20 20)⟩,⟨Z1649,Z5610,Z1649,Z1649⟩,⟨(R u121 Z2532 121),(R Z6644 u108 108),(R u121 Z2532 121),(R u121 Z2532 121)⟩⟩,⟨⟨Z459,Z3564,Z7292,Z459⟩,⟨(R Z1170 u21 21),Z4662,(R Z7756 u98 98),(R Z1170 u21 21)⟩,⟨(R u101 Z1903 101),Z5799,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u101 Z2734 101),Z6940,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z651,Z3816,(R (R Z7417 u21 21) u85 85),Z651⟩,⟨(R u91 Z1381 91),Z5103,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2214,(R Z6206 u108 108),Z2214,Z2214⟩,⟨(R u121 Z2930 121),(R Z7021 u108 108),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z755,Z4172,(R Z7512 u98 98),Z755⟩,⟨Z1528,Z5431,Z1528,Z1528⟩,⟨Z2378,(R Z6454 u98 98),Z2378,Z2378⟩,⟨(R u121 Z3136 121),(R (R (R Z7099 u21 21) u85 85) u104 104),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z175 68) 84),Z3296,(R Z7208 u108 108),(R u84 (R u68 Z175 68) 84)⟩,⟨(R u91 Z973 91),Z4512,(R Z7652 u104 104),(R u91 Z973 91)⟩,⟨Z1733,Z5672,Z1733,Z1733⟩,⟨(R Z2588 u98 98),Z6887,(R Z2588 u98 98),(R Z2588 u98 98)⟩⟩,⟨⟨Z497,Z3616,(R (R Z7329 u21 21) u85 85),Z497⟩,⟨Z1203,Z4708,(R Z7777 u108 108),Z1203⟩,⟨(R u37 Z1960 37),Z6032,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2799,(R (R Z6959 u21 21) u85 85),Z2799,Z2799⟩⟩,⟨⟨Z680,Z3874,Z7440,Z680⟩,⟨(R u27 Z1401 27),Z5133,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2235,(R Z6264 u104 104),Z2235,Z2235⟩,⟨(R u57 Z2947 57),(R (R Z7040 u21 21) u85 85),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z776,Z4230,Z7556,Z776⟩,⟨Z1545,Z5462,Z1545,Z1545⟩,⟨Z2418,Z6490,Z2418,Z2418⟩,⟨Z3186,Z7116,Z3186,Z3186⟩⟩⟩,⟨⟨⟨Z300,Z3339,Z7232,Z300⟩,⟨(R u84 (R u68 Z1034 68) 84),Z4560,(R Z7671 u108 108),(R u84 (R u68 Z1034 68) 84)⟩,⟨Z1818,Z5730,Z1818,Z1818⟩,⟨Z2641,Z6903,Z2641,Z2641⟩⟩,⟨⟨(R u91 Z548 91),Z3666,(R (R Z7354 u98 98) u104 104),(R u91 Z548 91)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4989,(R Z7803 u104 104),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u56 (R u8 Z2027 8) 56),(R Z6072 u104 104),(R u56 (R u8 Z2027 8) 56),(R u56 (R u8 Z2027 8) 56)⟩,⟨(R Z2854 u120 120),Z6976,(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨Z702,Z4072,(R Z7466 u104 104),Z702⟩,⟨Z1470,Z5158,Z1470,Z1470⟩,⟨(R u101 Z2304 101),Z6328,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2980 121),(R Z7058 u98 98),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z804,Z4344,(R (R (R Z7580 u21 21) u85 85) u104 104),Z804⟩,⟨(R u91 Z1580 91),Z5487,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2441,(R Z6552 u98 98),Z2441,Z2441⟩,⟨Z3205,(R Z7137 u104 104),Z3205,Z3205⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3259,Z7168,(R u65 Z25 65)⟩,⟨(R u65 Z866 65),Z4412,(R (R (R Z7607 u21 21) u85 85) u104 104),(R u65 Z866 65)⟩,⟨Z1632,Z5589,Z1632,Z1632⟩,⟨Z2471,(R Z6614 u104 104),Z2471,Z2471⟩⟩,⟨⟨(R u8 Z373 8),Z3443,(R Z7269 u104 104),(R u8 Z373 8)⟩,⟨Z1138,Z4616,(R Z7740 u98 98),Z1138⟩,⟨(R u101 Z1890 101),Z5774,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u84 Z2682 84),Z6926,(R u84 Z2682 84),(R u84 Z2682 84)⟩⟩,⟨⟨(R u68 Z605 68),Z3763,(R (R Z7398 u21 21) u85 85),(R u68 Z605 68)⟩,⟨Z1357,Z5089,Z7837,Z1357⟩,⟨(R (R Z2164 u98 98) u108 108),(R Z6142 u108 108),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u56 Z2875 56),Z7008,(R u56 Z2875 56),(R u56 Z2875 56)⟩⟩,⟨⟨Z722,Z4144,(R (R Z7498 u21 21) u85 85),Z722⟩,⟨Z1510,Z5215,Z1510,Z1510⟩,⟨Z2351,(R (R (R Z6418 u21 21) u85 85) u104 104),Z2351,Z2351⟩,⟨Z3096,Z7083,Z3096,Z3096⟩⟩⟩,⟨⟨⟨Z88,Z3276,Z7190,Z88⟩,⟨Z914,Z4470,(R (R Z7630 u21 21) u85 85),Z914⟩,⟨Z1654,Z5630,Z1654,Z1654⟩,⟨Z2554,Z6664,Z2554,Z2554⟩⟩,⟨⟨Z478,Z3570,(R Z7299 u104 104),Z478⟩,⟨Z1182,Z4670,(R Z7764 u98 98),Z1182⟩,⟨(R u37 Z1908 37),Z5817,(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨(R u56 Z2754 56),Z6945,(R u56 Z2754 56),(R u56 Z2754 56)⟩⟩,⟨⟨Z668,Z3830,(R (R Z7421 u21 21) u85 85),Z668⟩,⟨(R u91 Z1385 91),Z5112,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2221 u108 108),Z6218,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2934 121),Z7025,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z760,Z4184,(R Z7525 u98 98),Z760⟩,⟨Z1533,Z5440,Z1533,Z1533⟩,⟨Z2382,(R Z6462 u104 104),Z2382,Z2382⟩,⟨(R u121 Z3143 121),(R (R Z7103 u21 21) u85 85),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3303,(R (R Z7216 u21 21) u85 85),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u84 Z1016 84),Z4526,Z7656,(R u84 Z1016 84)⟩,⟨Z1737,Z5685,Z1737,Z1737⟩,⟨(R Z2592 u98 98),(R Z6891 u98 98),(R Z2592 u98 98),(R Z2592 u98 98)⟩⟩,⟨⟨(R Z506 u66 66),Z3633,Z7334,(R Z506 u66 66)⟩,⟨(R u56 (R u8 Z1211 8) 56),Z4728,(R Z7781 u108 108),(R u56 (R u8 Z1211 8) 56)⟩,⟨(R u37 Z1970 37),Z6048,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R Z2803 u120 120),(R (R (R Z6963 u21 21) u85 85) u104 104),(R Z2803 u120 120),(R Z2803 u120 120)⟩⟩,⟨⟨Z684,Z3879,(R Z7448 u98 98),Z684⟩,⟨(R u91 Z1423 91),Z5138,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2239,Z6282,Z2239,Z2239⟩,⟨(R u57 Z2951 57),(R Z7045 u104 104),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u8 Z782 8),Z4248,(R (R Z7567 u21 21) u85 85),(R u8 Z782 8)⟩,⟨Z1549,Z5467,Z1549,Z1549⟩,⟨Z2429,Z6510,Z2429,Z2429⟩,⟨Z3193,Z7124,Z3193,Z3193⟩⟩⟩,⟨⟨⟨Z345,Z3378,Z7236,Z345⟩,⟨Z1106,Z4572,Z7676,Z1106⟩,⟨Z1823,Z5741,Z1823,Z1823⟩,⟨Z2646,(R Z6907 u98 98),Z2646,Z2646⟩⟩,⟨⟨(R u91 Z557 91),Z3726,(R (R Z7370 u104 104) u108 108),(R u91 Z557 91)⟩,⟨Z1307,Z5021,(R Z7807 u104 104),Z1307⟩,⟨(R u57 Z2067 57),Z6090,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2858,Z6980,Z2858,Z2858⟩⟩,⟨⟨Z706,Z4092,(R Z7470 u108 108),Z706⟩,⟨Z1489,Z5164,Z1489,Z1489⟩,⟨(R u101 Z2313 101),(R (R Z6352 u21 21) u85 85),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7064,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z810,Z4358,(R (R Z7584 u21 21) u85 85),Z810⟩,⟨(R u91 Z1590 91),Z5493,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2445,(R Z6562 u98 98),Z2445,Z2445⟩,⟨Z3209,(R (R Z7145 u104 104) u108 108),Z3209,Z3209⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3264,Z7173,(R u65 Z29 65)⟩,⟨Z888,Z4426,(R (R (R Z7611 u21 21) u85 85) u104 104),Z888⟩,⟨Z1640,Z5595,Z1640,Z1640⟩,⟨(R Z2485 u104 104),(R Z6624 u104 104),(R Z2485 u104 104),(R Z2485 u104 104)⟩⟩,⟨⟨(R u1 Z411 1),Z3491,(R Z7274 u108 108),(R u1 Z411 1)⟩,⟨(R Z1142 u85 85),Z4626,(R (R Z7744 u98 98) u104 104),(R Z1142 u85 85)⟩,⟨(R u101 Z1894 101),Z5788,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u84 Z2689 84),Z6931,(R u84 Z2689 84),(R u84 Z2689 84)⟩⟩,⟨⟨Z621,Z3780,Z7405,Z621⟩,⟨(R u27 Z1365 27),Z5093,Z7850,(R u27 Z1365 27)⟩,⟨(R Z2168 u98 98),Z6180,(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u56 Z2879 56),(R Z7012 u104 104),(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨Z728,Z4152,Z7503,Z728⟩,⟨Z1514,Z5251,Z1514,Z1514⟩,⟨Z2356,(R (R Z6432 u21 21) u85 85),Z2356,Z2356⟩,⟨(R Z3102 u108 108),(R Z7088 u108 108),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3280,(R Z7195 u108 108),(R u68 (R u65 Z116 65) 68)⟩,⟨Z927,Z4484,(R Z7643 u98 98),Z927⟩,⟨Z1658,Z5654,Z1658,Z1658⟩,⟨Z2563,Z6672,Z2563,Z2563⟩⟩,⟨⟨Z483,Z3589,Z7308,Z483⟩,⟨Z1194,Z4682,(R (R Z7769 u104 104) u108 108),Z1194⟩,⟨(R u37 Z1912 37),Z5838,(R u37 Z1912 37),(R u37 Z1912 37)⟩,⟨Z2762,(R Z6949 u98 98),Z2762,Z2762⟩⟩,⟨⟨Z672,Z3860,(R Z7426 u104 104),Z672⟩,⟨(R u91 Z1390 91),Z5117,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2226,Z6238,Z2226,Z2226⟩,⟨(R u121 Z2939 121),Z7031,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z765,Z4204,(R Z7541 u104 104),Z765⟩,⟨Z1537,Z5445,Z1537,Z1537⟩,⟨Z2401,Z6470,Z2401,Z2401⟩,⟨Z3155,(R Z7108 u98 98),Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),(R Z3312 u120 120),(R (R Z7223 u21 21) u85 85),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u84 (R u68 Z1025 68) 84),Z4536,(R Z7662 u104 104),(R u84 (R u68 Z1025 68) 84)⟩,⟨Z1787,Z5708,Z1787,Z1787⟩,⟨Z2616,Z6895,Z2616,Z2616⟩⟩,⟨⟨(R Z511 u66 66),Z3641,Z7338,(R Z511 u66 66)⟩,⟨(R u56 (R u8 Z1221 8) 56),Z4914,Z7792,(R u56 (R u8 Z1221 8) 56)⟩,⟨(R u37 Z1974 37),Z6056,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u56 Z2807 56),(R (R Z6967 u21 21) u85 85),(R u56 Z2807 56),(R u56 Z2807 56)⟩⟩,⟨⟨Z688,Z3883,(R Z7453 u104 104),Z688⟩,⟨(R u91 Z1427 91),Z5146,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2244,(R (R Z6300 u21 21) u85 85),Z2244,Z2244⟩,⟨(R u57 Z2955 57),Z7050,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u8 Z786 8),Z4320,(R (R (R Z7571 u21 21) u85 85) u108 108),(R u8 Z786 8)⟩,⟨(R u27 Z1554 27),Z5474,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2433,Z6526,Z2433,Z2433⟩,⟨Z3197,(R (R Z7129 u98 98) u104 104),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R Z349 u72 72),Z3395,(R (R Z7250 u98 98) u108 108),(R Z349 u72 72)⟩,⟨Z1110,Z4588,Z7683,Z1110⟩,⟨Z1830,Z5754,Z1830,Z1830⟩,⟨Z2650,Z6913,Z2650,Z2650⟩⟩,⟨⟨Z578,Z3743,(R Z7374 u104 104),Z578⟩,⟨Z1329,Z5029,(R Z7811 u104 104),Z1329⟩,⟨(R u121 Z2102 121),Z6098,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u56 Z2863 56),Z6989,(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨Z710,Z4100,Z7476,Z710⟩,⟨(R Z1498 u85 85),Z5175,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u101 Z2322 101),(R Z6362 u98 98),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7069 u21 21) u85 85),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z819,Z4372,(R (R (R Z7588 u21 21) u85 85) u98 98),Z819⟩,⟨(R u91 Z1597 91),Z5500,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2449,(R Z6574 u108 108),Z2449,Z2449⟩,⟨Z3234,(R Z7149 u104 104),Z3234,Z3234⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3245,(R Z7154 u108 108),(R u1 Z6 1)⟩,⟨(R Z827 u72 72),Z4388,(R (R (R Z7593 u21 21) u85 85) u98 98),(R Z827 u72 72)⟩,⟨Z1622,Z5544,Z1622,Z1622⟩,⟨Z2455,Z6594,Z2455,Z2455⟩⟩,⟨⟨(R u8 Z357 8),Z3420,(R Z7258 u108 108),(R u8 Z357 8)⟩,⟨Z1115,Z4598,(R Z7694 u98 98),Z1115⟩,⟨(R u37 Z1875 37),Z5760,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨(R u56 Z2659 56),Z6918,(R u56 Z2659 56),(R u56 Z2659 56)⟩⟩,⟨⟨(R Z590 u4 4),Z3750,Z7384,(R Z590 u4 4)⟩,⟨Z1350,Z5065,(R Z7817 u104 104),Z1350⟩,⟨Z2128,Z6122,Z2128,Z2128⟩,⟨(R u56 Z2868 56),(R Z6996 u98 98),(R u56 Z2868 56),(R u56 Z2868 56)⟩⟩,⟨⟨Z715,Z4124,Z7486,Z715⟩,⟨Z1503,Z5185,Z1503,Z1503⟩,⟨Z2340,Z6390,Z2340,Z2340⟩,⟨Z3066,(R Z7075 u108 108),Z3066,Z3066⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u56 Z3269 56),(R Z7180 u104 104),(R (R u65 Z34 65) u66 66)⟩,⟨(R Z906 u20 20),Z4444,(R (R Z7618 u21 21) u85 85),(R Z906 u20 20)⟩,⟨Z1646,Z5602,Z1646,Z1646⟩,⟨(R u121 Z2523 121),(R Z6636 u108 108),(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨(R u65 Z447 65),Z3540,Z7282,(R u65 Z447 65)⟩,⟨Z1147,Z4650,(R (R Z7751 u98 98) u108 108),Z1147⟩,⟨(R u101 Z1899 101),Z5795,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R Z2722 u21 21),(R Z6936 u98 98),(R Z2722 u21 21),(R Z2722 u21 21)⟩⟩,⟨⟨Z647,Z3799,(R (R Z7414 u21 21) u85 85),Z647⟩,⟨(R u91 Z1378 91),Z5099,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2193,Z6198,Z2193,Z2193⟩,⟨(R u57 Z2915 57),(R Z7017 u108 108),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z752,Z4164,Z7508,Z752⟩,⟨Z1520,Z5286,Z1520,Z1520⟩,⟨Z2374,(R (R Z6442 u21 21) u85 85),Z2374,Z2374⟩,⟨(R u57 Z3116 57),(R (R Z7096 u21 21) u85 85),(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3291,Z7203,(R u65 Z127 65)⟩,⟨(R u91 (R u84 Z967 84) 91),Z4504,(R Z7648 u98 98),(R u91 (R u84 Z967 84) 91)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5661,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2580,Z6884,Z2580,Z2580⟩⟩,⟨⟨Z491,Z3613,(R (R Z7321 u21 21) u85 85),Z491⟩,⟨Z1199,Z4692,(R Z7774 u104 104),Z1199⟩,⟨(R u101 Z1940 101),Z5868,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2778,Z6955,Z2778,Z2778⟩⟩,⟨⟨Z677,Z3866,Z7431,Z677⟩,⟨(R u27 Z1397 27),Z5129,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2231,Z6252,Z2231,Z2231⟩,⟨(R u121 Z2944 121),Z7037,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z773,Z4220,(R Z7548 u108 108),Z773⟩,⟨Z1542,Z5457,Z1542,Z1542⟩,⟨Z2412,Z6482,Z2412,Z2412⟩,⟨Z3178,Z7113,Z3178,Z3178⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u72 72),Z3326,Z7229,(R (R Z295 u66 66) u72 72)⟩,⟨(R u84 (R u68 Z1031 68) 84),Z4550,(R Z7668 u108 108),(R u84 (R u68 Z1031 68) 84)⟩,⟨Z1814,Z5723,Z1814,Z1814⟩,⟨Z2630,Z6900,Z2630,Z2630⟩⟩,⟨⟨(R u91 Z541 91),Z3661,(R Z7343 u98 98),(R u91 Z541 91)⟩,⟨(R (R Z1251 u72 72) u120 120),Z4979,(R (R Z7800 u104 104) u108 108),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u101 Z1999 101),Z6068,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2824,Z6973,Z2824,Z2824⟩⟩,⟨⟨Z699,Z4056,(R Z7463 u104 104),Z699⟩,⟨Z1457,Z5154,Z1457,Z1457⟩,⟨(R u37 Z2278 37),(R Z6318 u104 104),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2977 121),(R (R Z7055 u21 21) u85 85),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u8 Z795 8),Z4334,(R (R Z7576 u21 21) u85 85),(R u8 Z795 8)⟩,⟨(R u27 Z1565 27),Z5480,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2438,(R (R Z6542 u98 98) u108 108),Z2438,Z2438⟩,⟨Z3202,(R Z7134 u98 98),Z3202,Z3202⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3252,Z7159,(R u1 Z16 1)⟩,⟨(R u1 Z833 1),Z4400,(R (R (R Z7597 u21 21) u85 85) u104 104),(R u1 Z833 1)⟩,⟨Z1629,Z5570,Z1629,Z1629⟩,⟨Z2461,(R Z6608 u104 104),Z2461,Z2461⟩⟩,⟨⟨(R u8 Z367 8),Z3437,(R Z7266 u104 104),(R u8 Z367 8)⟩,⟨Z1135,Z4610,(R (R Z7733 u98 98) u104 104),Z1135⟩,⟨(R u37 Z1887 37),Z5768,(R u37 Z1887 37),(R u37 Z1887 37)⟩,⟨Z2676,(R Z6922 u98 98),Z2676,Z2676⟩⟩,⟨⟨(R u68 Z596 68),Z3756,Z7394,(R u68 Z596 68)⟩,⟨Z1354,Z5071,(R Z7827 u108 108),Z1354⟩,⟨Z2140,(R Z6132 u98 98),Z2140,Z2140⟩,⟨(R u56 Z2872 56),(R Z7001 u104 104),(R u56 Z2872 56),(R u56 Z2872 56)⟩⟩,⟨⟨Z719,Z4138,(R (R (R Z7494 u21 21) u85 85) u108 108),Z719⟩,⟨Z1507,Z5210,Z1507,Z1507⟩,⟨Z2345,(R (R Z6406 u21 21) u85 85),Z2345,Z2345⟩,⟨Z3075,Z7080,Z3075,Z3075⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u56 Z3273 56),Z7186,(R u1 Z43 1)⟩,⟨(R u84 Z910 84),Z4460,(R (R Z7623 u21 21) u85 85),(R u84 Z910 84)⟩,⟨Z1651,Z5618,Z1651,Z1651⟩,⟨Z2537,(R Z6648 u108 108),Z2537,Z2537⟩⟩,⟨⟨Z471,Z3566,(R (R Z7294 u21 21) u85 85),Z471⟩,⟨Z1173,Z4664,(R Z7758 u98 98),Z1173⟩,⟨(R u101 Z1904 101),Z5800,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u101 Z2738 101),Z6942,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z657,Z3823,(R (R Z7418 u21 21) u85 85),Z657⟩,⟨(R u91 Z1382 91),Z5106,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2217 u108 108),(R Z6208 u108 108),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2931 121),Z7022,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z757,Z4178,Z7519,Z757⟩,⟨Z1530,Z5432,Z1530,Z1530⟩,⟨Z2379,(R Z6456 u98 98),Z2379,Z2379⟩,⟨(R u121 Z3137 121),(R (R (R Z7100 u21 21) u85 85) u108 108),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z187 68) 84),Z3297,Z7212,(R u84 (R u68 Z187 68) 84)⟩,⟨(R u91 Z977 91),Z4516,(R Z7653 u108 108),(R u91 Z977 91)⟩,⟨Z1734,Z5673,Z1734,Z1734⟩,⟨Z2589,(R (R Z6888 u21 21) u85 85),Z2589,Z2589⟩⟩,⟨⟨Z498,Z3619,(R (R Z7330 u21 21) u85 85),Z498⟩,⟨(R u8 Z1204 8),Z4722,(R Z7778 u108 108),(R u8 Z1204 8)⟩,⟨(R u37 Z1961 37),Z6038,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R Z2800 u120 120),(R (R Z6960 u21 21) u85 85),(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨Z681,Z3875,(R (R Z7445 u98 98) u104 104),Z681⟩,⟨(R u27 Z1404 27),Z5135,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2236,(R Z6268 u108 108),Z2236,Z2236⟩,⟨(R u57 Z2948 57),Z7041,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z777,Z4232,Z7558,Z777⟩,⟨Z1546,Z5464,Z1546,Z1546⟩,⟨Z2421,(R Z6496 u98 98),Z2421,Z2421⟩,⟨Z3187,(R Z7118 u98 98),Z3187,Z3187⟩⟩⟩,⟨⟨⟨(R u8 Z305 8),Z3372,Z7233,(R u8 Z305 8)⟩,⟨(R u84 (R u68 Z1035 68) 84),Z4564,Z7673,(R u84 (R u68 Z1035 68) 84)⟩,⟨Z1819,Z5735,Z1819,Z1819⟩,⟨Z2642,(R (R Z6904 u21 21) u85 85),Z2642,Z2642⟩⟩,⟨⟨(R u91 Z550 91),Z3670,(R Z7362 u104 104),(R u91 Z550 91)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4991,(R Z7804 u104 104),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u8 Z2029 8),(R Z6076 u108 108),(R u8 Z2029 8),(R u8 Z2029 8)⟩,⟨(R Z2855 u120 120),Z6977,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨Z703,Z4076,(R Z7467 u104 104),Z703⟩,⟨(R Z1473 u21 21),Z5159,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨(R u101 Z2307 101),Z6332,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2981 121),(R Z7060 u104 104),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z806,Z4346,(R (R (R Z7581 u21 21) u85 85) u108 108),Z806⟩,⟨(R u91 Z1584 91),Z5488,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2442,(R Z6554 u98 98),Z2442,Z2442⟩,⟨Z3206,(R Z7138 u108 108),Z3206,Z3206⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3260,Z7169,(R u65 Z26 65)⟩,⟨(R u65 Z872 65),Z4416,(R (R (R Z7608 u21 21) u85 85) u104 104),(R u65 Z872 65)⟩,⟨Z1634,Z5590,Z1634,Z1634⟩,⟨Z2477,(R Z6616 u104 104),Z2477,Z2477⟩⟩,⟨⟨(R u8 (R Z376 u4 4) 8),Z3445,(R Z7270 u104 104),(R u8 (R Z376 u4 4) 8)⟩,⟨Z1139,Z4620,(R (R (R Z7741 u98 98) u104 104) u108 108),Z1139⟩,⟨(R u101 Z1891 101),Z5776,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u84 Z2683 84),Z6927,(R u84 Z2683 84),(R u84 Z2683 84)⟩⟩,⟨⟨(R u68 Z608 68),Z3764,Z7399,(R u68 Z608 68)⟩,⟨Z1358,Z5090,Z7839,Z1358⟩,⟨(R (R Z2165 u98 98) u108 108),Z6162,(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨(R u56 Z2876 56),(R (R Z7009 u104 104) u108 108),(R u56 Z2876 56),(R u56 Z2876 56)⟩⟩,⟨⟨Z723,Z4146,(R (R Z7499 u21 21) u85 85),Z723⟩,⟨Z1511,Z5221,Z1511,Z1511⟩,⟨Z2353,(R (R (R Z6420 u21 21) u85 85) u104 104),Z2353,Z2353⟩,⟨(R Z3099 u108 108),Z7084,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3277,Z7191,(R u1 Z101 1)⟩,⟨(R u84 Z920 84),Z4472,(R (R Z7631 u21 21) u85 85),(R u84 Z920 84)⟩,⟨Z1655,Z5632,Z1655,Z1655⟩,⟨Z2557,Z6666,Z2557,Z2557⟩⟩,⟨⟨Z480,Z3572,Z7301,Z480⟩,⟨Z1183,Z4672,(R Z7765 u98 98),Z1183⟩,⟨(R u37 Z1909 37),Z5820,(R u37 Z1909 37),(R u37 Z1909 37)⟩,⟨(R u56 Z2755 56),(R (R Z6946 u21 21) u85 85),(R u56 Z2755 56),(R u56 Z2755 56)⟩⟩,⟨⟨Z669,Z3854,(R (R Z7422 u21 21) u85 85),Z669⟩,⟨(R u91 Z1387 91),Z5113,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2222,Z6222,Z2222,Z2222⟩,⟨(R u121 Z2935 121),Z7026,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z761,Z4188,(R Z7531 u104 104),Z761⟩,⟨Z1534,Z5441,Z1534,Z1534⟩,⟨Z2388,(R Z6464 u104 104),Z2388,Z2388⟩,⟨(R u121 Z3144 121),(R (R Z7104 u21 21) u85 85),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3306,(R (R (R Z7219 u21 21) u85 85) u104 104),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u84 (R u68 Z1018 68) 84),Z4528,Z7658,(R u84 (R u68 Z1018 68) 84)⟩,⟨Z1765,Z5691,Z1765,Z1765⟩,⟨(R Z2593 u98 98),Z6892,(R Z2593 u98 98),(R Z2593 u98 98)⟩⟩,⟨⟨(R Z507 u66 66),Z3635,(R Z7335 u104 104),(R Z507 u66 66)⟩,⟨(R u8 Z1215 8),Z4730,Z7786,(R u8 Z1215 8)⟩,⟨(R u37 Z1971 37),(R (R Z6050 u21 21) u85 85),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2804,(R (R (R Z6964 u21 21) u85 85) u108 108),Z2804,Z2804⟩⟩,⟨⟨Z685,Z3880,(R Z7449 u98 98),Z685⟩,⟨(R u91 Z1424 91),Z5139,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2240,Z6286,Z2240,Z2240⟩,⟨(R u57 Z2952 57),(R Z7046 u108 108),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z783,Z4250,(R (R (R Z7568 u21 21) u85 85) u98 98),Z783⟩,⟨Z1550,Z5468,Z1550,Z1550⟩,⟨Z2430,Z6512,Z2430,Z2430⟩,⟨Z3194,Z7126,Z3194,Z3194⟩⟩⟩,⟨⟨⟨Z346,Z3380,Z7237,Z346⟩,⟨Z1107,Z4578,Z7678,Z1107⟩,⟨Z1824,Z5750,Z1824,Z1824⟩,⟨Z2647,(R Z6909 u104 104),Z2647,Z2647⟩⟩,⟨⟨(R u91 Z558 91),Z3727,(R Z7371 u104 104),(R u91 Z558 91)⟩,⟨Z1318,Z5022,(R Z7808 u104 104),Z1318⟩,⟨(R u121 Z2093 121),Z6092,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u56 Z2860 56),(R Z6982 u98 98),(R u56 Z2860 56),(R u56 Z2860 56)⟩⟩,⟨⟨Z707,Z4094,(R Z7471 u108 108),Z707⟩,⟨(R Z1494 u85 85),Z5165,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u101 Z2316 101),Z6354,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7065,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z813,Z4360,(R (R Z7585 u21 21) u85 85),Z813⟩,⟨(R u91 Z1591 91),Z5494,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2446,(R Z6564 u98 98),Z2446,Z2446⟩,⟨Z3210,(R Z7146 u104 104),Z3210,Z3210⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3265,(R (R Z7175 u21 21) u85 85),(R u65 Z30 65)⟩,⟨Z892,Z4428,(R (R (R Z7612 u21 21) u85 85) u108 108),Z892⟩,⟨Z1641,Z5596,Z1641,Z1641⟩,⟨(R (R Z2486 u104 104) u108 108),(R Z6626 u104 104),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩⟩,⟨⟨(R u65 Z434 65),Z3493,(R Z7277 u108 108),(R u65 Z434 65)⟩,⟨(R Z1143 u85 85),Z4628,(R (R Z7745 u98 98) u104 104),(R Z1143 u85 85)⟩,⟨(R u101 Z1895 101),Z5789,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u84 Z2693 84),Z6932,(R u84 Z2693 84),(R u84 Z2693 84)⟩⟩,⟨⟨Z640,Z3783,Z7408,Z640⟩,⟨(R u27 Z1371 27),Z5094,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R (R Z2169 u98 98) u108 108),(R (R Z6182 u21 21) u85 85),(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨(R u56 Z2880 56),(R Z7013 u104 104),(R u56 Z2880 56),(R u56 Z2880 56)⟩⟩,⟨⟨Z733,Z4154,(R Z7504 u104 104),Z733⟩,⟨Z1515,Z5266,Z1515,Z1515⟩,⟨Z2362,(R (R Z6434 u21 21) u85 85),Z2362,Z2362⟩,⟨(R Z3103 u108 108),Z7089,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R u56 Z3281 56),Z7196,(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z934 u66 66),Z4488,(R (R Z7644 u98 98) u104 104),(R Z934 u66 66)⟩,⟨Z1659,Z5655,Z1659,Z1659⟩,⟨Z2568,Z6676,Z2568,Z2568⟩⟩,⟨⟨Z484,Z3591,(R Z7312 u104 104),Z484⟩,⟨(R Z1195 u85 85),Z4684,(R Z7770 u104 104),(R Z1195 u85 85)⟩,⟨(R u37 Z1913 37),Z5840,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨(R u56 Z2764 56),(R Z6951 u104 104),(R u56 Z2764 56),(R u56 Z2764 56)⟩⟩,⟨⟨Z673,Z3861,(R Z7427 u108 108),Z673⟩,⟨(R u91 Z1391 91),Z5118,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2227,(R (R Z6244 u21 21) u85 85),Z2227,Z2227⟩,⟨(R u121 Z2940 121),Z7032,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z768,Z4206,(R Z7542 u104 104),Z768⟩,⟨Z1538,Z5447,Z1538,Z1538⟩,⟨Z2403,Z6472,Z2403,Z2403⟩,⟨Z3158,Z7109,Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z247,(R Z3314 u120 120),(R (R Z7224 u21 21) u85 85),Z247⟩,⟨(R u84 Z1026 84),Z4542,(R Z7663 u104 104),(R u84 Z1026 84)⟩,⟨Z1788,Z5710,Z1788,Z1788⟩,⟨Z2621,Z6896,Z2621,Z2621⟩⟩,⟨⟨Z512,Z3642,Z7339,Z512⟩,⟨(R u84 Z1228 84),Z4953,Z7793,(R u84 Z1228 84)⟩,⟨(R u101 Z1995 101),Z6058,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u56 Z2808 56),(R (R Z6968 u21 21) u85 85),(R u56 Z2808 56),(R u56 Z2808 56)⟩⟩,⟨⟨Z689,Z3884,(R Z7454 u108 108),Z689⟩,⟨(R u91 (R u84 Z1428 84) 91),Z5148,(R u91 (R u84 Z1428 84) 91),(R u91 (R u84 Z1428 84) 91)⟩,⟨Z2245,Z6304,Z2245,Z2245⟩,⟨(R u121 Z2973 121),Z7051,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u8 Z788 8),Z4324,(R (R Z7572 u21 21) u85 85),(R u8 Z788 8)⟩,⟨(R u27 Z1558 27),Z5475,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2434,Z6528,Z2434,Z2434⟩,⟨Z3198,(R (R Z7130 u98 98) u108 108),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R Z350 u72 72),Z3412,(R Z7251 u98 98),(R Z350 u72 72)⟩,⟨Z1111,Z4592,Z7685,Z1111⟩,⟨Z1832,Z5755,Z1832,Z1832⟩,⟨(R u56 Z2652 56),Z6914,(R u56 Z2652 56),(R u56 Z2652 56)⟩⟩,⟨⟨(R Z586 u4 4),Z3745,(R Z7375 u104 104),(R Z586 u4 4)⟩,⟨Z1330,Z5030,(R Z7812 u104 104),Z1330⟩,⟨(R u121 Z2106 121),Z6100,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u56 Z2864 56),Z6991,(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩,⟨⟨Z711,Z4104,Z7478,Z711⟩,⟨(R Z1499 u85 85),Z5176,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2325,(R Z6370 u104 104),Z2325,Z2325⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7070,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z822,Z4374,(R (R (R (R Z7589 u21 21) u85 85) u98 98) u104 104),Z822⟩,⟨(R u91 Z1598 91),Z5501,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2450,(R Z6576 u108 108),Z2450,Z2450⟩,⟨Z3236,(R Z7150 u104 104),Z3236,Z3236⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3246,(R Z7155 u108 108),(R u1 Z9 1)⟩,⟨(R Z828 u72 72),Z4392,(R (R (R Z7594 u21 21) u85 85) u98 98),(R Z828 u72 72)⟩,⟨Z1626,Z5545,Z1626,Z1626⟩,⟨Z2456,(R (R Z6602 u104 104) u108 108),Z2456,Z2456⟩⟩,⟨⟨(R u8 Z361 8),Z3432,Z7261,(R u8 Z361 8)⟩,⟨Z1132,Z4600,(R Z7696 u98 98),Z1132⟩,⟨(R u37 Z1876 37),Z5762,(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨Z2661,(R (R Z6919 u21 21) u85 85),Z2661,Z2661⟩⟩,⟨⟨(R Z591 u4 4),Z3752,Z7385,(R Z591 u4 4)⟩,⟨Z1351,Z5066,(R Z7818 u108 108),Z1351⟩,⟨Z2130,Z6124,Z2130,Z2130⟩,⟨(R u56 Z2869 56),(R Z6997 u98 98),(R u56 Z2869 56),(R u56 Z2869 56)⟩⟩,⟨⟨Z716,Z4130,(R (R Z7489 u21 21) u85 85),Z716⟩,⟨Z1504,Z5190,Z1504,Z1504⟩,⟨Z2341,Z6394,Z2341,Z2341⟩,⟨Z3069,Z7076,Z3069,Z3069⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3270,(R Z7181 u108 108),(R u1 Z40 1)⟩,⟨(R Z907 u20 20),Z4446,(R (R Z7619 u21 21) u85 85),(R Z907 u20 20)⟩,⟨Z1647,Z5605,Z1647,Z1647⟩,⟨(R u121 Z2525 121),(R Z6640 u108 108),(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨(R u65 Z450 65),Z3543,Z7287,(R u65 Z450 65)⟩,⟨Z1148,Z4652,(R (R Z7753 u98 98) u108 108),Z1148⟩,⟨(R u101 Z1901 101),Z5796,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u101 Z2729 101),(R Z6938 u104 104),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z648,Z3809,(R (R (R Z7415 u21 21) u85 85) u104 104),Z648⟩,⟨(R u91 Z1379 91),Z5100,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2207,(R Z6202 u104 104),Z2207,Z2207⟩,⟨(R u57 Z2918 57),(R Z7018 u108 108),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z753,Z4166,Z7509,Z753⟩,⟨Z1526,Z5296,Z1526,Z1526⟩,⟨Z2376,(R (R Z6444 u21 21) u85 85),Z2376,Z2376⟩,⟨(R u57 Z3118 57),(R (R (R Z7097 u21 21) u85 85) u98 98),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3293,(R Z7205 u98 98),(R u65 Z129 65)⟩,⟨(R u91 (R u84 Z970 84) 91),Z4506,(R Z7649 u98 98),(R u91 (R u84 Z970 84) 91)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5663,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2582,Z6885,Z2582,Z2582⟩⟩,⟨⟨Z492,Z3614,(R (R (R Z7322 u21 21) u85 85) u98 98),Z492⟩,⟨(R Z1200 u85 85),Z4700,(R Z7775 u104 104),(R Z1200 u85 85)⟩,⟨(R u101 Z1941 101),Z5872,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2796,Z6956,Z2796,Z2796⟩⟩,⟨⟨Z678,Z3868,Z7432,Z678⟩,⟨(R u27 Z1398 27),Z5131,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2233,(R Z6256 u98 98),Z2233,Z2233⟩,⟨(R u121 Z2945 121),Z7038,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z774,Z4224,(R Z7549 u108 108),Z774⟩,⟨Z1543,Z5458,Z1543,Z1543⟩,⟨Z2414,Z6486,Z2414,Z2414⟩,⟨Z3180,Z7114,Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u72 72),Z3327,(R Z7230 u104 104),(R (R Z296 u66 66) u72 72)⟩,⟨(R u84 (R u68 Z1032 68) 84),Z4552,(R Z7669 u108 108),(R u84 (R u68 Z1032 68) 84)⟩,⟨Z1815,Z5725,Z1815,Z1815⟩,⟨Z2632,Z6901,Z2632,Z2632⟩⟩,⟨⟨(R u91 Z544 91),Z3663,Z7347,(R u91 Z544 91)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4980,(R (R Z7801 u104 104) u108 108),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z2000 101),(R Z6070 u104 104),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2850,(R Z6974 u104 104),Z2850,Z2850⟩⟩,⟨⟨Z700,Z4064,(R Z7464 u104 104),Z700⟩,⟨(R Z1468 u21 21),Z5155,(R Z1468 u21 21),(R Z1468 u21 21)⟩,⟨(R u37 Z2285 37),(R Z6320 u104 104),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2978 121),Z7056,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z796,Z4336,(R (R Z7577 u21 21) u85 85),Z796⟩,⟨(R u27 Z1566 27),Z5481,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2439,(R (R Z6544 u98 98) u108 108),Z2439,Z2439⟩,⟨Z3203,(R Z7135 u98 98),Z3203,Z3203⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3257,Z7162,(R u1 Z18 1)⟩,⟨(R u1 Z840 1),Z4404,(R (R (R (R Z7605 u21 21) u85 85) u104 104) u108 108),(R u1 Z840 1)⟩,⟨Z1630,Z5579,Z1630,Z1630⟩,⟨Z2464,(R Z6610 u104 104),Z2464,Z2464⟩⟩,⟨⟨(R u8 Z368 8),Z3439,(R Z7267 u104 104),(R u8 Z368 8)⟩,⟨Z1136,Z4612,(R (R Z7734 u98 98) u108 108),Z1136⟩,⟨(R u37 Z1888 37),Z5771,(R u37 Z1888 37),(R u37 Z1888 37)⟩,⟨(R u84 Z2677 84),(R Z6924 u104 104),(R u84 Z2677 84),(R u84 Z2677 84)⟩⟩,⟨⟨(R u68 Z602 68),Z3757,Z7396,(R u68 Z602 68)⟩,⟨Z1355,Z5072,(R Z7829 u108 108),Z1355⟩,⟨Z2150,(R Z6138 u104 104),Z2150,Z2150⟩,⟨(R u56 Z2873 56),(R Z7002 u108 108),(R u56 Z2873 56),(R u56 Z2873 56)⟩⟩,⟨⟨Z720,Z4140,(R (R Z7495 u21 21) u85 85),Z720⟩,⟨Z1508,Z5212,Z1508,Z1508⟩,⟨Z2348,(R (R (R Z6410 u21 21) u85 85) u98 98),Z2348,Z2348⟩,⟨Z3076,Z7081,Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3274,Z7187,(R u1 Z44 1)⟩,⟨(R u84 Z911 84),Z4464,(R (R Z7627 u21 21) u85 85),(R u84 Z911 84)⟩,⟨Z1652,Z5619,Z1652,Z1652⟩,⟨Z2541,Z6654,Z2541,Z2541⟩⟩,⟨⟨Z472,Z3568,Z7295,Z472⟩,⟨Z1180,Z4666,(R Z7760 u98 98),Z1180⟩,⟨(R u37 Z1906 37),Z5805,(R u37 Z1906 37),(R u37 Z1906 37)⟩,⟨(R u101 Z2740 101),Z6943,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z665,Z3828,(R (R Z7419 u21 21) u85 85),Z665⟩,⟨(R u91 Z1383 91),Z5108,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2219 u108 108),Z6210,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2932 121),Z7023,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z758,Z4180,(R (R Z7523 u98 98) u104 104),Z758⟩,⟨Z1531,Z5435,Z1531,Z1531⟩,⟨Z2380,Z6458,Z2380,Z2380⟩,⟨(R u121 Z3138 121),(R (R Z7101 u21 21) u85 85),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u66 66) 68) u72 72),Z3300,Z7214,(R (R u68 (R Z189 u66 66) 68) u72 72)⟩,⟨(R u91 Z979 91),Z4520,Z7654,(R u91 Z979 91)⟩,⟨Z1735,Z5674,Z1735,Z1735⟩,⟨(R Z2590 u98 98),Z6889,(R Z2590 u98 98),(R Z2590 u98 98)⟩⟩,⟨⟨Z501,Z3620,(R (R Z7331 u21 21) u85 85),Z501⟩,⟨(R u8 Z1209 8),Z4724,(R Z7779 u108 108),(R u8 Z1209 8)⟩,⟨(R u37 Z1962 37),Z6040,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R Z2801 u120 120),(R (R (R Z6961 u21 21) u85 85) u98 98),(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨Z682,Z3876,(R (R Z7446 u98 98) u108 108),Z682⟩,⟨(R u91 Z1421 91),Z5136,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2237,Z6270,Z2237,Z2237⟩,⟨(R u57 Z2949 57),Z7042,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u8 Z779 8),Z4236,Z7565,(R u8 Z779 8)⟩,⟨Z1547,Z5465,Z1547,Z1547⟩,⟨Z2424,Z6498,Z2424,Z2424⟩,⟨Z3188,(R Z7121 u108 108),Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u8 Z308 8),Z3375,Z7234,(R u8 Z308 8)⟩,⟨(R u84 Z1037 84),Z4566,Z7674,(R u84 Z1037 84)⟩,⟨Z1820,Z5736,Z1820,Z1820⟩,⟨Z2644,Z6905,Z2644,Z2644⟩⟩,⟨⟨(R u91 Z554 91),Z3708,(R Z7363 u108 108),(R u91 Z554 91)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5006,(R Z7805 u104 104),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u56 (R u8 Z2030 8) 56),Z6080,(R u56 (R u8 Z2030 8) 56),(R u56 (R u8 Z2030 8) 56)⟩,⟨(R Z2856 u120 120),Z6978,(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨Z704,Z4080,(R Z7468 u108 108),Z704⟩,⟨Z1476,Z5162,Z1476,Z1476⟩,⟨(R u101 Z2310 101),Z6344,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2982 121),(R Z7061 u108 108),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z807,Z4348,(R (R Z7582 u21 21) u85 85),Z807⟩,⟨(R u91 Z1585 91),Z5491,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2443,(R Z6556 u98 98),Z2443,Z2443⟩,⟨Z3207,Z7141,Z3207,Z3207⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3262,Z7170,(R u65 Z27 65)⟩,⟨(R Z878 u85 85),Z4420,(R (R (R Z7609 u21 21) u85 85) u104 104),(R Z878 u85 85)⟩,⟨Z1635,Z5591,Z1635,Z1635⟩,⟨(R (R Z2482 u104 104) u108 108),(R Z6618 u104 104),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩⟩,⟨⟨(R u8 (R Z379 u4 4) 8),Z3446,(R Z7271 u104 104),(R u8 (R Z379 u4 4) 8)⟩,⟨Z1140,Z4621,(R (R Z7742 u98 98) u104 104),Z1140⟩,⟨(R u101 Z1892 101),Z5778,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2687,Z6928,Z2687,Z2687⟩⟩,⟨⟨(R Z614 u108 108),Z3775,(R Z7401 u98 98),(R Z614 u108 108)⟩,⟨(R u27 Z1363 27),Z5091,Z7842,(R u27 Z1363 27)⟩,⟨(R Z2166 u108 108),Z6176,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u56 Z2877 56),(R Z7010 u104 104),(R u56 Z2877 56),(R u56 Z2877 56)⟩⟩,⟨⟨Z724,Z4148,Z7501,Z724⟩,⟨Z1512,Z5236,Z1512,Z1512⟩,⟨Z2354,(R (R (R Z6424 u21 21) u85 85) u108 108),Z2354,Z2354⟩,⟨Z3100,(R Z7085 u98 98),Z3100,Z3100⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u56 Z3278 56),(R Z7192 u98 98),(R u1 Z103 1)⟩,⟨(R u84 Z922 84),Z4476,(R Z7633 u98 98),(R u84 Z922 84)⟩,⟨Z1656,Z5636,Z1656,Z1656⟩,⟨Z2560,Z6668,Z2560,Z2560⟩⟩,⟨⟨Z481,Z3575,Z7303,Z481⟩,⟨Z1184,Z4674,(R Z7766 u98 98),Z1184⟩,⟨(R u37 Z1910 37),Z5825,(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨Z2758,Z6947,Z2758,Z2758⟩⟩,⟨⟨Z670,Z3858,(R Z7424 u98 98),Z670⟩,⟨(R u91 Z1388 91),Z5115,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2224,Z6224,Z2224,Z2224⟩,⟨(R u121 Z2936 121),Z7027,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z763,Z4196,(R (R Z7539 u104 104) u108 108),Z763⟩,⟨Z1535,Z5443,Z1535,Z1535⟩,⟨Z2389,(R Z6466 u108 108),Z2389,Z2389⟩,⟨(R u121 Z3149 121),(R (R Z7105 u21 21) u85 85),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3309,(R (R (R Z7220 u21 21) u85 85) u108 108),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u84 (R u68 Z1021 68) 84),Z4530,(R (R Z7660 u104 104) u108 108),(R u84 (R u68 Z1021 68) 84)⟩,⟨Z1773,Z5700,Z1773,Z1773⟩,⟨Z2594,(R Z6893 u104 104),Z2594,Z2594⟩⟩,⟨⟨(R Z509 u66 66),Z3637,(R Z7336 u108 108),(R Z509 u66 66)⟩,⟨(R u56 Z1216 56),Z4732,Z7789,(R u56 Z1216 56)⟩,⟨(R u37 Z1972 37),(R (R Z6052 u21 21) u85 85),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R Z2805 u120 120),(R (R Z6965 u21 21) u85 85),(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨Z686,Z3881,(R Z7450 u98 98),Z686⟩,⟨(R u91 (R u84 Z1425 84) 91),Z5141,(R u91 (R u84 Z1425 84) 91),(R u91 (R u84 Z1425 84) 91)⟩,⟨Z2241,Z6288,Z2241,Z2241⟩,⟨(R u57 Z2953 57),Z7047,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z784,Z4252,(R (R Z7569 u21 21) u85 85),Z784⟩,⟨Z1552,Z5470,Z1552,Z1552⟩,⟨Z2431,Z6514,Z2431,Z2431⟩,⟨Z3195,Z7127,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R Z347 u72 72),Z3382,Z7242,(R Z347 u72 72)⟩,⟨Z1108,Z4580,Z7680,Z1108⟩,⟨Z1826,Z5751,Z1826,Z1826⟩,⟨(R u56 Z2648 56),(R Z6910 u108 108),(R u56 Z2648 56),(R u56 Z2648 56)⟩⟩,⟨⟨Z560,Z3729,(R Z7372 u104 104),Z560⟩,⟨Z1319,Z5026,(R Z7809 u104 104),Z1319⟩,⟨(R u121 Z2096 121),Z6094,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u56 Z2861 56),Z6986,(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩,⟨⟨Z708,Z4096,Z7474,Z708⟩,⟨(R Z1495 u85 85),Z5171,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u101 Z2317 101),Z6356,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7066,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z815,Z4364,(R (R Z7586 u21 21) u85 85),Z815⟩,⟨(R u91 Z1592 91),Z5496,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2447,(R Z6570 u104 104),Z2447,Z2447⟩,⟨Z3211,(R Z7147 u104 104),Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u56 Z3266 56),Z7176,(R u65 Z31 65)⟩,⟨Z901,Z4432,(R (R (R Z7614 u21 21) u85 85) u108 108),Z901⟩,⟨Z1642,Z5599,Z1642,Z1642⟩,⟨(R (R Z2487 u104 104) u108 108),(R Z6628 u104 104),(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩⟩,⟨⟨(R u65 Z437 65),Z3495,Z7279,(R u65 Z437 65)⟩,⟨(R Z1144 u85 85),Z4640,(R (R Z7746 u98 98) u104 104),(R Z1144 u85 85)⟩,⟨(R u101 Z1896 101),Z5790,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R Z2694 u120 120),(R (R Z6933 u21 21) u85 85),(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨Z642,Z3784,(R (R Z7411 u21 21) u85 85),Z642⟩,⟨(R u27 Z1372 27),Z5095,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2170,(R (R Z6184 u21 21) u85 85),Z2170,Z2170⟩,⟨(R u56 Z2881 56),(R Z7014 u104 104),(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨Z735,Z4156,(R Z7505 u108 108),Z735⟩,⟨Z1517,Z5272,Z1517,Z1517⟩,⟨Z2367,(R (R Z6436 u21 21) u85 85),Z2367,Z2367⟩,⟨Z3105,Z7091,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R u56 Z3282 56),Z7198,(R u68 (R u65 Z118 65) 68)⟩,⟨Z936,Z4490,(R (R Z7645 u98 98) u108 108),Z936⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5656,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2571,Z6682,Z2571,Z2571⟩⟩,⟨⟨Z485,Z3596,Z7317,Z485⟩,⟨(R Z1196 u85 85),Z4686,(R Z7771 u104 104),(R Z1196 u85 85)⟩,⟨(R u37 Z1914 37),Z5841,(R u37 Z1914 37),(R u37 Z1914 37)⟩,⟨(R u56 Z2766 56),(R Z6952 u108 108),(R u56 Z2766 56),(R u56 Z2766 56)⟩⟩,⟨⟨Z674,Z3862,Z7428,Z674⟩,⟨(R u91 Z1392 91),Z5125,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2228,Z6246,Z2228,Z2228⟩,⟨(R u121 Z2941 121),Z7033,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z770,Z4208,(R Z7543 u104 104),Z770⟩,⟨Z1539,Z5448,Z1539,Z1539⟩,⟨Z2404,Z6474,Z2404,Z2404⟩,⟨Z3172,(R Z7110 u104 104),Z3172,Z3172⟩⟩⟩,⟨⟨⟨(R u8 Z261 8),(R Z3315 u120 120),(R (R Z7225 u21 21) u85 85),(R u8 Z261 8)⟩,⟨(R u84 (R u68 Z1027 68) 84),Z4544,(R Z7664 u104 104),(R u84 (R u68 Z1027 68) 84)⟩,⟨Z1799,Z5711,Z1799,Z1799⟩,⟨Z2623,Z6897,Z2623,Z2623⟩⟩,⟨⟨(R u27 Z518 27),Z3644,Z7340,(R u27 Z518 27)⟩,⟨Z1229,Z4954,(R (R Z7797 u104 104) u108 108),Z1229⟩,⟨(R u101 Z1996 101),Z6060,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u56 Z2811 56),(R (R Z6969 u21 21) u85 85),(R u56 Z2811 56),(R u56 Z2811 56)⟩⟩,⟨⟨Z690,Z3886,Z7457,Z690⟩,⟨(R u91 (R u84 Z1429 84) 91),Z5150,(R u91 (R u84 Z1429 84) 91),(R u91 (R u84 Z1429 84) 91)⟩,⟨Z2247,Z6308,Z2247,Z2247⟩,⟨(R u121 Z2974 121),Z7052,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u8 Z791 8),Z4326,(R (R Z7573 u21 21) u85 85),(R u8 Z791 8)⟩,⟨(R u27 Z1559 27),Z5476,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2435,(R Z6534 u98 98),Z2435,Z2435⟩,⟨Z3199,(R Z7131 u98 98),Z3199,Z3199⟩⟩⟩,⟨⟨⟨Z352,Z3415,(R Z7253 u98 98),Z352⟩,⟨Z1112,Z4593,(R (R Z7690 u98 98) u108 108),Z1112⟩,⟨Z1835,Z5756,Z1835,Z1835⟩,⟨(R u56 Z2653 56),Z6915,(R u56 Z2653 56),(R u56 Z2653 56)⟩⟩,⟨⟨(R Z587 u4 4),Z3746,(R Z7376 u104 104),(R Z587 u4 4)⟩,⟨Z1331,Z5033,(R Z7813 u104 104),Z1331⟩,⟨(R u121 Z2109 121),Z6106,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u56 Z2865 56),(R Z6992 u98 98),(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨Z712,Z4112,Z7482,Z712⟩,⟨Z1500,Z5177,Z1500,Z1500⟩,⟨Z2329,(R Z6372 u104 104),Z2329,Z2329⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7071,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R Z824 u72 72),Z4376,(R (R (R (R Z7590 u21 21) u85 85) u98 98) u108 108),(R Z824 u72 72)⟩,⟨Z1606,Z5507,Z1606,Z1606⟩,⟨Z2451,Z6578,Z2451,Z2451⟩,⟨Z3239,(R Z7151 u104 104),Z3239,Z3239⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36944 ok36944)
