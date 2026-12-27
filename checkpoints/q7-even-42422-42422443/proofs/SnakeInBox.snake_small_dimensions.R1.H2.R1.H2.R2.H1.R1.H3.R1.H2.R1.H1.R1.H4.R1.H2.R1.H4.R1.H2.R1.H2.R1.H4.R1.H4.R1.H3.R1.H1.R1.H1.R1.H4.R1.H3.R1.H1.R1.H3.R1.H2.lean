import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1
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
private def s29504 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293521) (lf 57349) (lf 57349)) (node (lf 15235063971) (lf 9150593952646429409308) (lf 15235063971) (lf 15235063971)) (node (lf 1581121) (lf 639585922467348488) (lf 1581121) (lf 1581121)) (node (lf 15504007367) (lf 15972958318) (lf 15504007367) (lf 15504007367))) (node (node (lf 7379382255801213173892) (lf 116561319952468) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 33538393350181) (lf 720650710592782344) (lf 33538393350181) (lf 33538393350181)) (node (lf 1695949) (lf 7305550241306580729868) (lf 1695949) (lf 1695949)) (node (lf 1007667) (lf 8781442902787499622436) (lf 1007667) (lf 1007667))) (node (node (lf 14429659287) (lf 878307492936286266) (lf 14429659287) (lf 14429659287)) (node (lf 864788446912544936) (lf 12013928496) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 16711950551) (lf 76974404534284) (lf 16711950551) (lf 16711950551)) (node (lf 14020102025499227619420) (lf 999920069864292432) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 34636831121423) (lf 864785696119324716) (lf 34636831121423) (lf 34636831121423)) (node (lf 16711622809) (lf 990888681219186736) (lf 16711622809) (lf 16711622809)) (node (lf 53332690001951) (lf 999877191192526862) (lf 53332690001951) (lf 53332690001951)) (lf 3408153))) (node (node (node (lf 1335443) (lf 3277149) (lf 1335443) (lf 1335443)) (node (lf 125906229502117) (lf 7084387486198430908456) (lf 125906229502117) (lf 125906229502117)) (node (lf 869299194305118368) (lf 7305631303900850290696) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16711753897) (lf 882790194729222170) (lf 16711753897) (lf 16711753897))) (node (node (lf 918828891648401540) (lf 878294296783290396) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 103915728511117) (lf 135798813884424) (lf 103915728511117) (lf 103915728511117)) (node (lf 7449747535) (lf 130851279847436) (lf 7449747535) (lf 7449747535)) (node (lf 2007157) (lf 8191345250811324891172) (lf 2007157) (lf 2007157))) (node (node (lf 828750302635278472) (lf 1026930679290298440) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 11363464596172608782372) (lf 1048695) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 1117015867253129368) (lf 122055320911886) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 140203773386943)) (node (node (lf 122606352326799) (lf 1116998270368809024) (lf 122606352326799) (lf 122606352326799)) (node (lf 68723570860085) (lf 1071964475467087940) (lf 68723570860085) (lf 68723570860085)) (node (lf 9371954918371161129118) (lf 10738073632) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3309861))) (node (node (node (lf 13221798021) (lf 3424615) (lf 13221798021) (lf 13221798021)) (node (lf 8486285992611741450374) (lf 9371954890327439704108) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8412670172896167502018) (lf 8781442887394336833544) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16913105068) (lf 8191093047033168429088) (lf 16913105068) (lf 16913105068))) (node (node (lf 927837191354310790) (lf 1144021518340046878) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 12819243183) (lf 882803942651101196) (lf 12819243183) (lf 12819243183)) (node (lf 1513262256791076936) (lf 720652914783420428) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 16980549813) (lf 990888681219424304) (lf 16980549813) (lf 16980549813))) (node (node (lf 1286173) (lf 1135030264486920288) (lf 1286173) (lf 1286173)) (node (lf 93696104730989123072213014) (lf 1112496870838009888) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14698569883) (lf 6936714440123032567822) (lf 14698569883) (lf 14698569883)) (lf 8658067521)) (node (node (lf 18144022470681) (lf 6420178592157042720796) (lf 18144022470681) (lf 18144022470681)) (node (lf 103916399665309) (lf 135804450734160) (lf 103916399665309) (lf 103916399665309)) (node (lf 15101321377) (lf 11811815472) (lf 15101321377) (lf 15101321377)) (lf 3359031))) (node (node (node (lf 13355901063) (lf 3187075) (lf 13355901063) (lf 13355901063)) (node (lf 11879653541) (lf 9371954905720602493000) (lf 11879653541) (lf 11879653541)) (node (lf 44535120453701) (lf 999873890375827464) (lf 44535120453701) (lf 44535120453701)) (node (lf 139654017630382) (lf 8117459193125526880288) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 1204243) (lf 1144021519279570988) (lf 1204243) (lf 1204243)) (node (lf 1450033) (lf 135799082319884) (lf 1450033) (lf 1450033)) (node (lf 16443482325) (lf 8117414146134136815628) (lf 16443482325) (lf 16443482325)) (node (lf 1693419988264583224) (lf 1071964470836330564) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 121506572230797) (lf 810733704497758236) (lf 121506572230797) (lf 121506572230797)) (node (lf 3825639465) (lf 90165322604580) (lf 3825639465) (lf 3825639465)) (node (lf 139103053766813) (lf 882783597659455502) (lf 139103053766813) (lf 139103053766813)) (lf 3227913)) (node (node (lf 106113677893785) (lf 7084333436405832597532) (lf 106113677893785) (lf 106113677893785)) (node (lf 4362592315) (lf 7231754255613330292744) (lf 4362592315) (lf 4362592315)) (node (lf 15369789637) (lf 130855037943876) (lf 15369789637) (lf 15369789637)) (lf 3195205)))) (node (node (node (node (lf 286727) (lf 3473749) (lf 286727) (lf 286727)) (node (lf 24741763391523) (lf 8486258965512056012830) (lf 24741763391523) (lf 24741763391523)) (node (lf 35738221944865) (lf 96766150443016) (lf 35738221944865) (lf 35738221944865)) (node (lf 131407143526599) (lf 7305649328194964455450) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 7379454317793767399556) (lf 126456924602470) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1351112876781576228) (lf 882803942382665736) (lf 1351112876781576228) (lf 1351112876781576228)) (node (lf 1794255) (lf 8781289767206029213708) (lf 1794255) (lf 1794255)) (node (lf 2056437) (lf 882795692287361060) (lf 2056437) (lf 2056437))) (node (node (lf 1253401) (lf 1144021520219095098) (lf 1253401) (lf 1253401)) (node (lf 864788446778294416) (lf 13288128563) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 15101239497) (lf 8781650055176219508748) (lf 15101239497) (lf 15101239497)) (node (lf 139105067049149) (lf 122054381387856) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 34636696870927) (lf 1116987275252531244) (lf 34636696870927) (lf 34636696870927)) (node (lf 12819341499) (lf 891816085010481203) (lf 12819341499) (lf 12819341499)) (node (lf 105785658228184424664186958) (lf 103364428267546) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 3162395))) (node (node (node (lf 1089541) (lf 3277151) (lf 1089541) (lf 1089541)) (node (lf 8412526037914533249156) (lf 6862999537914772619308) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 565315) (lf 6493992579054663139336) (lf 565315) (lf 565315)) (node (lf 1117019166727536808) (lf 891797393983979546) (lf 1117019166727536808) (lf 1117019166727536808))) (node (node (lf 9961448981879698046982) (lf 1008913529384468508) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 12684992677) (lf 16577036300) (lf 12684992677) (lf 12684992677)) (node (lf 5302181903) (lf 7305604284502109274124) (lf 5302181903) (lf 5302181903)) (node (lf 8389566565) (lf 999889285820432420) (lf 8389566565) (lf 8389566565))) (node (node (lf 85232590831888008332066826) (lf 1144024269602144328) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 134702859460773) (lf 84667764465690) (lf 134702859460773) (lf 134702859460773)) (node (lf 6241869907) (lf 6936669404126758780942) (lf 6241869907) (lf 6241869907)) (lf 1148553160883421374)) (node (node (lf 105014032031887) (lf 1117002668415320136) (lf 105014032031887) (lf 105014032031887)) (node (lf 33538661785629) (lf 135802840416324) (lf 33538661785629) (lf 33538661785629)) (node (lf 53332690051153) (lf 96768029491236) (lf 53332690051153) (lf 53332690051153)) (lf 3506473))) (node (node (node (lf 1543626759) (lf 3441003) (lf 1543626759) (lf 1543626759)) (node (lf 26940786647049) (lf 9371810779537410097204) (lf 26940786647049) (lf 26940786647049)) (node (lf 1630279) (lf 7305793433487435923464) (lf 1630279) (lf 1630279)) (node (lf 8523735147) (lf 792721500716531744) (lf 8523735147) (lf 8523735147))) (node (node (lf 88520417992841) (lf 1008913530189774888) (lf 88520417992841) (lf 88520417992841)) (node (lf 131403519221927) (lf 1112497969007476748) (lf 131403519221927) (lf 131403519221927)) (node (lf 14698586323) (lf 738667310071709708) (lf 14698586323) (lf 14698586323)) (node (lf 2023543) (lf 8781650074967428808752) (lf 2023543) (lf 2023543))) (node (node (lf 33537051025421) (lf 1135032463510175844) (lf 33537051025421) (lf 33537051025421)) (node (lf 1515671) (lf 990879885126164512) (lf 1515671) (lf 1515671)) (node (lf 53332555817045) (lf 8191093037137563779086) (lf 53332555817045) (lf 53332555817045)) (lf 8657838145)) (node (node (lf 53328528777241) (lf 9150296715071022415900) (lf 53328528777241) (lf 53328528777241)) (node (lf 106115557138605) (lf 8590590003) (lf 106115557138605) (lf 106115557138605)) (node (lf 7181492323) (lf 11812208688) (lf 7181492323) (lf 7181492323)) (lf 3506487))) (node (node (node (lf 40134926082057) (lf 3383707) (lf 40134926082057) (lf 40134926082057)) (node (lf 12416589993) (lf 9298276029010826690656) (lf 12416589993) (lf 12416589993)) (node (lf 1477224663142137864) (lf 8781641045777941495816) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 8657952849) (lf 1071944679627030560) (lf 8657952849) (lf 8657952849))) (node (node (lf 10403111059) (lf 1026927929101942830) (lf 10403111059) (lf 10403111059)) (node (lf 4362477615) (lf 806234502782550030) (lf 4362477615) (lf 4362477615)) (node (lf 52232641372183) (lf 8117450174931155845132) (lf 52232641372183) (lf 52232641372183)) (node (lf 8389615675) (lf 8781650085962545086532) (lf 8389615675) (lf 8389615675))) (node (node (lf 121508719763613) (lf 1008892088102420508) (lf 121508719763613) (lf 121508719763613)) (node (lf 4362543129) (lf 1112510065246175268) (lf 4362543129) (lf 4362543129)) (node (lf 139103053717661) (lf 882783600880680974) (lf 139103053717661) (lf 139103053717661)) (lf 3195149)) (node (node (lf 106113677861009) (lf 9150422815860589019164) (lf 106113677861009) (lf 106113677861009)) (node (lf 4228341791) (lf 8190984947447971807240) (lf 4228341791) (lf 4228341791)) (node (lf 1876165) (lf 122059079008326) (lf 1876165) (lf 1876165)) (lf 3162439)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408215) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 55528357437477) (lf 8264916051025648255006) (lf 55528357437477) (lf 55528357437477)) (node (lf 106115691421857) (lf 9127460872) (lf 106115691421857) (lf 106115691421857)) (node (lf 15504023753) (lf 7231916395095520575514) (lf 15504023753) (lf 15504023753))) (node (node (lf 1155085) (lf 878287699444989976) (lf 1155085) (lf 1155085)) (node (lf 1450157) (lf 135798813491208) (lf 1450157) (lf 1450157)) (node (lf 1679557) (lf 90169349013516) (lf 1679557) (lf 1679557)) (node (lf 2056439) (lf 882795695508586532) (lf 2056439) (lf 2056439))) (node (node (lf 1261038684137005078) (lf 1008913531800387648) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 417827) (lf 2023504) (lf 417827) (lf 417827)) (node (lf 16711950537) (lf 87970459942926) (lf 16711950537) (lf 16711950537)) (node (lf 16980353213) (lf 1071977666184069212) (lf 16980353213) (lf 16980353213))) (node (node (lf 86441664369572614550798358) (lf 900818891184865332) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12819325083) (lf 1071960072789655603) (lf 12819325083) (lf 12819325083)) (node (lf 123710025195735) (lf 120956614574106) (lf 123710025195735) (lf 123710025195735)) (lf 3359007))) (node (node (node (lf 2483134469) (lf 3375461) (lf 2483134469) (lf 2483134469)) (node (lf 3154452519) (lf 7084387488397454164012) (lf 3154452519) (lf 3154452519)) (node (lf 1728707) (lf 8117306057544056471560) (lf 1728707) (lf 1728707)) (node (lf 8255299691) (lf 891797397205205018) (lf 8255299691) (lf 8255299691))) (node (node (lf 81605370723245044522893318) (lf 1144021518205829148) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 26941189316623) (lf 720652914179440652) (lf 26941189316623) (lf 26941189316623)) (node (lf 14966972615) (lf 6493974566855176880140) (lf 14966972615) (lf 14966972615)) (node (lf 7852564533) (lf 882802289357127728) (lf 7852564533) (lf 7852564533))) (node (node (lf 120407194837147) (lf 1135023667417153620) (lf 120407194837147) (lf 120407194837147)) (node (lf 1098979476296319140) (lf 738678303241830432) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 6376087579) (lf 6493974567954688507918) (lf 6376087579) (lf 6376087579)) (lf 70927023808609)) (node (node (lf 122608365592719) (lf 1117015862554853472) (lf 122608365592719) (lf 122608365592719)) (node (lf 95509714830349899919687724) (lf 1112510067527876678) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 53332689952801) (lf 11006509092) (lf 53332689952801) (lf 53332689952801)) (lf 3178801))) (node (node (node (lf 4765048839) (lf 3482023) (lf 4765048839) (lf 4765048839)) (node (lf 10920724719606218145800) (lf 9371954898024021098554) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 98531217785703672605851654) (lf 8781532959386884407304) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8523735087) (lf 8117414157129253093408) (lf 8523735087) (lf 8523735087))) (node (node (lf 97316510998665) (lf 1144021519011135528) (lf 97316510998665) (lf 97316510998665)) (node (lf 11745419407) (lf 1112511163147206668) (lf 11745419407) (lf 11745419407)) (node (lf 8043744303020015894674) (lf 738667313292935180) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 974935) (lf 8781541995173441486908) (lf 974935) (lf 974935))) (node (node (lf 51129505521677) (lf 1144040762276560998) (lf 51129505521677) (lf 51129505521677)) (node (lf 1564839) (lf 1112519960582537248) (lf 1564839) (lf 1564839)) (node (lf 68725987057693) (lf 792711605111881742) (lf 68725987057693) (lf 68725987057693)) (lf 3227907)) (node (node (lf 10625756967207516209176) (lf 7084306414808068325404) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 139101174472877) (lf 130853897240686) (lf 139101174472877) (lf 139101174472877)) (node (lf 1876069) (lf 120958896275516) (lf 1876069) (lf 1876069)) (lf 3440955))) (node (node (node (lf 92918464454791) (lf 107212853870620) (lf 92918464454791) (lf 92918464454791)) (node (lf 12550791341) (lf 135800423866400) (lf 12550791341) (lf 12550791341)) (node (lf 13490512009) (lf 1071931486695702536) (lf 13490512009) (lf 13490512009)) (node (lf 202318730346576) (lf 990879887542419488) (lf 202318730346576) (lf 202318730346576))) (node (node (lf 1677910035) (lf 878307492533633076) (lf 1677910035) (lf 1677910035)) (node (lf 11215908654132681343016) (lf 135799216537614) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14967038163) (lf 891789697402585100) (lf 14967038163) (lf 14967038163)) (node (lf 16980598971) (lf 999907975236288582) (lf 16980598971) (lf 16980598971))) (node (node (lf 990895282853224602) (lf 783713206245113886) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 12416622761) (lf 1071955128611618852) (lf 12416622761) (lf 12416622761)) (node (lf 9298167940976811344028) (lf 891790800135438350) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 3326221)) (node (node (lf 8264866511433774596240) (lf 9371810766343270563868) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 12953575583) (lf 6051171642093026263048) (lf 12953575583) (lf 12953575583)) (node (lf 16443547813) (lf 14898937936) (lf 16443547813) (lf 16443547813)) (lf 3490121)))) (node (node (node (node (lf 1597573) (lf 3539287) (lf 1597573) (lf 1597573)) (node (lf 88255274378863047984037892) (lf 9371954882630858309662) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 106115557105825) (lf 9127854088) (lf 106115557105825) (lf 106115557105825)) (node (lf 15503794345) (lf 8781442897289941483546) (lf 15503794345) (lf 15503794345))) (node (node (lf 9887652997285959254020) (lf 1116999920173121560) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1548461) (lf 1071955126732570632) (lf 1548461) (lf 1548461)) (node (lf 1679501) (lf 108861046964236) (lf 1679501) (lf 1679501)) (node (lf 2056371) (lf 891802894763343908) (lf 2056371) (lf 2056371))) (node (node (lf 10268893321) (lf 1135014321366990912) (lf 10268893321) (lf 10268893321)) (node (lf 1466531) (lf 15972810803) (lf 1466531) (lf 1466531)) (node (lf 1117015867253227720) (lf 107761669537806) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 70927023726687)) (node (node (lf 122606352326811) (lf 1035930178541109306) (lf 122606352326811) (lf 122606352326811)) (node (lf 35738222026805) (lf 107764152664132) (lf 35738222026805) (lf 35738222026805)) (node (lf 140202699579551) (lf 96767761055776) (lf 140202699579551) (lf 140202699579551)) (lf 3277089))) (node (node (node (lf 11074084997) (lf 3506533) (lf 11074084997) (lf 11074084997)) (node (lf 11745435815) (lf 9298023798844391161900) (lf 11745435815) (lf 11745435815)) (node (lf 11953868501719538221060) (lf 7305703361494888349704) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 16980222125) (lf 6493992592248802672672) (lf 16980222125) (lf 16980222125))) (node (node (lf 783713206245908614) (lf 963877533244899358) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 61027123585039) (lf 792710508217499660) (lf 61027123585039) (lf 61027123585039)) (node (lf 14966972559) (lf 720652911562194956) (lf 14966972559) (lf 14966972559)) (node (lf 16712114389) (lf 891809488611885104) (lf 16712114389) (lf 16712114389))) (node (node (lf 981871590655615122) (lf 1135024766928781398) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 516147) (lf 846764694902824992) (lf 516147) (lf 516147)) (node (lf 14832853147) (lf 8191075022739054264334) (lf 14832853147) (lf 14832853147)) (lf 70927023611969)) (node (node (lf 8191210140627843104910) (lf 1135043455203901560) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 106115557187765) (lf 108860241657907) (lf 106115557187765) (lf 106115557187765)) (node (lf 70925010313249) (lf 11006902308) (lf 70925010313249) (lf 70925010313249)) (lf 3391797))) (node (node (node (lf 13355786375) (lf 3375481) (lf 13355786375) (lf 13355786375)) (node (lf 11879653543) (lf 9371954901322555981888) (lf 11879653543) (lf 11879653543)) (node (lf 7896134315035445444742) (lf 8191246156226359771144) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 69826438291503) (lf 8191237162221244547104) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 792713258540826760) (lf 1008913530458210348) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 16040452239) (lf 1112519959240359948) (lf 16040452239) (lf 16040452239)) (node (lf 1531287651155091538) (lf 8117360102938608271372) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 2023639) (lf 8781541999571487998020) (lf 2023639) (lf 2023639))) (node (node (lf 88521223397517) (lf 900803498022076440) (lf 88521223397517) (lf 88521223397517)) (node (lf 2023591) (lf 846766893926080548) (lf 2023591) (lf 2023591)) (node (lf 12839492374438441861148) (lf 7231970431693979353102) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 3547567)) (node (node (lf 106113677910161) (lf 6420241642551826022428) (lf 106113677910161) (lf 106113677910161)) (node (lf 7084401006900703232156) (lf 5682227753418909384712) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1603345245797105700) (lf 108864805060676) (lf 1603345245797105700) (lf 1603345245797105700)) (lf 3309885))) (node (node (node (lf 92919001391241) (lf 107214464483380) (lf 92919001391241) (lf 92919001391241)) (node (lf 12483674284) (lf 1112466082901360648) (lf 12483674284) (lf 12483674284)) (node (lf 13490495625) (lf 6051171644292049518604) (lf 13490495625) (lf 13490495625)) (node (lf 958563) (lf 7231916400593078714404) (lf 958563) (lf 958563))) (node (node (lf 5838659603) (lf 1026927929504596020) (lf 5838659603) (lf 5838659603)) (node (lf 106114751783057) (lf 10738393120) (lf 106114751783057) (lf 106114751783057)) (node (lf 14430036119) (lf 891789700623810572) (lf 14430036119) (lf 14430036119)) (node (lf 1144052860663316666) (lf 990900778263347270) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 18144022454287) (lf 864783497096069160) (lf 18144022454287) (lf 18144022454287)) (node (lf 12953526425) (lf 1112496871911751728) (lf 12953526425) (lf 12953526425)) (node (lf 1826911) (lf 8191345238716696985614) (lf 1826911) (lf 1826911)) (lf 3260687)) (node (node (lf 8265006124671490523280) (lf 9298113862040845713436) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 17114325179) (lf 639585919246123016) (lf 17114325179) (lf 17114325179)) (node (lf 13208400242012121219142) (lf 130856648556636) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3178833))))) (node (node (node (node (node (lf 155653) (lf 3342673) (lf 155653) (lf 155653)) (node (lf 1368227) (lf 9298167905236374257692) (lf 1368227) (lf 1368227)) (node (lf 35738356162593) (lf 84671522357256) (lf 35738356162593) (lf 35738356162593)) (node (lf 16040911047) (lf 6936696432321592819738) (lf 16040911047) (lf 16040911047))) (node (node (lf 7379454313395251101828) (lf 117660831580246) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 26941055082509) (lf 738665109102297096) (lf 26941055082509) (lf 26941055082509)) (node (lf 1679555) (lf 639588118269378572) (lf 1679555) (lf 1679555)) (node (lf 811091) (lf 7231970443788607258660) (lf 811091) (lf 811091))) (node (node (lf 14429642899) (lf 1008913531397734458) (lf 14429642899) (lf 14429642899)) (node (lf 797232803100295312) (lf 11812134960) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 16711868617) (lf 8191345237617185357836) (lf 16711868617) (lf 16711868617)) (node (lf 14020088513050675216444) (lf 1071977664975962192) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 52229017165839) (lf 900814493138354220) (lf 52229017165839) (lf 52229017165839)) (node (lf 1531963) (lf 1112510066051481648) (lf 1531963) (lf 1531963)) (node (lf 69825498701855) (lf 1071934785230585870) (lf 69825498701855) (lf 69825498701855)) (lf 3473689))) (node (node (node (lf 1597587) (lf 3342685) (lf 1597587) (lf 1597587)) (node (lf 6641602578041397330052) (lf 9371846801737359360040) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 869299194305052832) (lf 720650712538939400) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 136354878750920) (lf 8117450182627737239578) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 918828892453732493) (lf 878300893853155356) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12685025453) (lf 806222408020246540) (lf 12685025453) (lf 12685025453)) (node (lf 5436465167) (lf 9396289548) (lf 5436465167) (lf 5436465167)) (node (lf 8389599349) (lf 8781641061171104284708) (lf 8389599349) (lf 8389599349))) (node (node (lf 17044376608787) (lf 1035937878545055816) (lf 17044376608787) (lf 17044376608787)) (node (lf 93091568025198314593337380) (lf 2023552) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1117015867118911640) (lf 130851414065166) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 1148555360443678942)) (node (node (lf 122608365609119) (lf 1135012668878323776) (lf 122608365609119) (lf 122608365609119)) (node (lf 68723570860077) (lf 1112519962998456388) (lf 68723570860077) (lf 68723570860077)) (node (lf 9371954918370892693662) (lf 120957017227296) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3375401))) (node (node (node (lf 1105927) (lf 3457383) (lf 1105927) (lf 1105927)) (node (lf 1384489) (lf 9372080991117006307372) (lf 1384489) (lf 1384489)) (node (lf 7822338331541218279556) (lf 7231970428395444469768) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 138553767592108) (lf 8781388857392947822624) (lf 138553767592108) (lf 138553767592108))) (node (node (lf 79724190736521) (lf 878296496611885096) (lf 79724190736521) (lf 79724190736521)) (node (lf 11879702671) (lf 882782500765073420) (lf 11879702671) (lf 11879702671)) (node (lf 5839167571) (lf 6493992581253686394892) (lf 5839167571) (lf 5839167571)) (node (lf 16443547861) (lf 999895880608383024) (lf 16443547861) (lf 16443547861))) (node (node (lf 18143888236557) (lf 1144037459110920203) (lf 18143888236557) (lf 18143888236557)) (node (lf 1515699) (lf 1112497970349654048) (lf 1515699) (lf 1515699)) (node (lf 16846119067) (lf 7231862345302922264590) (lf 16846119067) (lf 16846119067)) (lf 8658034785)) (node (node (lf 53328528793629) (lf 7084261378811794538524) (lf 53328528793629) (lf 53328528793629)) (node (lf 139100906021045) (lf 122053777408080) (lf 139100906021045) (lf 139100906021045)) (node (lf 15101304993) (lf 120958090969136) (lf 15101304993) (lf 15101304993)) (lf 3408183))) (node (node (node (lf 13356032135) (lf 3219847) (lf 13356032135) (lf 13356032135)) (node (lf 101716168319113) (lf 9371972920119112007752) (lf 101716168319113) (lf 101716168319113)) (node (lf 40136939708425) (lf 1071931485487497224) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407076245678) (lf 891800695740088352) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1812127763) (lf 878300895061114926) (lf 1812127763) (lf 1812127763)) (node (lf 26941189365801) (lf 9529876494) (lf 26941189365801) (lf 26941189365801)) (node (lf 16443416773) (lf 8781496932788888633356) (lf 16443416773) (lf 16443416773)) (node (lf 2040053) (lf 8191345268403510935620) (lf 2040053) (lf 2040053))) (node (node (lf 121508719730843) (lf 837755302262030364) (lf 121508719730843) (lf 121508719730843)) (node (lf 3825639449) (lf 98417297195044) (lf 3825639449) (lf 3825639449)) (node (lf 139103322218709) (lf 8117450176030667472910) (lf 139103322218709) (lf 139103322218709)) (lf 3293449)) (node (node (lf 106113677893777) (lf 7084360458003596869660) (lf 106113677893777) (lf 106113677893777)) (node (lf 4362592287) (lf 7305541231908302716936) (lf 4362592287) (lf 4362592287)) (node (lf 15369789605) (lf 13154385988) (lf 15369789605) (lf 15369789605)) (lf 3227973)))) (node (node (node (node (lf 548871) (lf 3490133) (lf 548871) (lf 548871)) (node (lf 55528088969251) (lf 9371702681051725103134) (lf 55528088969251) (lf 55528088969251)) (node (lf 70922862567473) (lf 103363220307976) (lf 70922862567473) (lf 70922862567473)) (node (lf 131407143297191) (lf 738675006653104154) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 106507) (lf 136352529252472) (lf 106507) (lf 106507)) (node (lf 11879686309) (lf 1112496869227397128) (lf 11879686309) (lf 11879686309)) (node (lf 1794243) (lf 639588121490604044) (lf 1794243) (lf 1794243)) (node (lf 2007267) (lf 8117450188125295378468) (lf 2007267) (lf 2007267))) (node (node (lf 18143619768329) (lf 900827140743299136) (lf 18143619768329) (lf 18143619768329)) (node (lf 1466419) (lf 655411) (lf 1466419) (lf 1466419)) (node (lf 16711950549) (lf 999876091680899084) (lf 16711950549) (lf 16711950549)) (node (lf 16980549853) (lf 130850474541136) (lf 16980549853) (lf 16980549853))) (node (node (lf 52228882915343) (lf 1144008873016803372) (lf 52228882915343) (lf 52228882915343)) (node (lf 12685107355) (lf 891816088298897468) (lf 12685107355) (lf 12685107355)) (node (lf 105784551419033653416149022) (lf 107762474844186) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3195163))) (node (node (node (lf 872488965) (lf 3318163) (lf 872488965) (lf 872488965)) (node (lf 8412526040113556504708) (lf 7084360466799689891884) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 581699) (lf 7231862342004387381256) (lf 581699) (lf 581699)) (node (lf 136354878521512) (lf 8117459189826991996954) (lf 136354878521512) (lf 136354878521512))) (node (node (lf 9961593097067773902854) (lf 1026927927893983260) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 11611185293) (lf 806229005090111500) (lf 11611185293) (lf 11611185293)) (node (lf 7449862223) (lf 693631313797922828) (lf 7449862223) (lf 7449862223)) (node (lf 8389566549) (lf 1071946879858491428) (lf 8389566549) (lf 8389566549))) (node (node (lf 85232590957989897477251082) (lf 963886881576763476) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 846777897163571364) (lf 135800021450778) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 8255152219) (lf 693632413309550606) (lf 8255152219) (lf 8255152219)) (lf 9408965512754617893054)) (node (node (lf 122606218076303) (lf 1144024266179592264) (lf 122606218076303) (lf 122606218076303)) (node (lf 68723570810909) (lf 108863664291910) (lf 68723570810909) (lf 68723570810909)) (node (lf 70925010329693) (lf 103365099356196) (lf 70925010329693) (lf 70925010329693)) (lf 3391789))) (node (node (node (lf 2617368583) (lf 3285391) (lf 2617368583) (lf 2617368583)) (node (lf 31338833158153) (lf 9371846808334429126708) (lf 31338833158153) (lf 31338833158153)) (node (lf 56630687899719) (lf 882780299124572168) (lf 56630687899719) (lf 56630687899719)) (node (lf 7449960495) (lf 8117360113933724549152) (lf 7449960495) (lf 7449960495))) (node (node (lf 97316511015049) (lf 1026927928699289640) (lf 97316511015049) (lf 97316511015049)) (node (lf 105015240155279) (lf 98415686582284) (lf 105015240155279) (lf 105015240155279)) (node (lf 14698602707) (lf 8117306059743079727116) (lf 14698602707) (lf 14698602707)) (node (lf 991351) (lf 7305793462074738245692) (lf 991351) (lf 991351))) (node (node (lf 51129237069837) (lf 1144039662764933220) (lf 51129237069837) (lf 51129237069837)) (node (lf 2023609) (lf 1112510064977739808) (lf 2023609) (lf 2023609)) (node (lf 53332555816989) (lf 738668412804562958) (lf 53332555816989) (lf 53332555816989)) (lf 116061638510497148659564608)) (node (node (lf 53330676293657) (lf 9371657643955939688476) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115557138589) (lf 8590909520) (lf 106115557138589) (lf 106115557138589)) (node (lf 15504023779) (lf 107764756545596) (lf 15504023779) (lf 15504023779)) (lf 3522871))) (node (node (node (lf 9740061028098481635332) (lf 3441023) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 11879653513) (lf 9372063005305799114848) (lf 11879653513) (lf 11879653513)) (node (lf 13490512069) (lf 990866693402886152) (lf 13490512069) (lf 13490512069)) (node (lf 8657952817) (lf 87969520812064) (lf 8657952817) (lf 8657952817))) (node (node (lf 14161207443) (lf 1116999921649516590) (lf 14161207443) (lf 14161207443)) (node (lf 3288703017) (lf 1112496869630050318) (lf 3288703017) (lf 3288703017)) (node (lf 12618104422856248672278) (lf 8191237151226128269324) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8255266875) (lf 999906878006476868) (lf 8255266875) (lf 8255266875))) (node (node (lf 121508719730829) (lf 1026906486611935260) (lf 121508719730829) (lf 121508719730829)) (node (lf 3825541145) (lf 999889285216452644) (lf 3825541145) (lf 3825541145)) (node (lf 139103053652125) (lf 8117459183229922230286) (lf 139103053652125) (lf 139103053652125)) (lf 3244301)) (node (node (lf 123705863905425) (lf 8265006121918684200988) (lf 123705863905425) (lf 123705863905425)) (node (lf 4228243487) (lf 8781280757807751200776) (lf 4228243487) (lf 4228243487)) (node (lf 1876133) (lf 130855172161606) (lf 1876133) (lf 1876133)) (lf 3211591)))) (node (node (node (node (lf 1106053) (lf 3424599) (lf 1106053) (lf 1106053)) (node (lf 55528894308389) (lf 9371720695450234617886) (lf 55528894308389) (lf 55528894308389)) (node (lf 106115691323553) (lf 120955406614536) (lf 106115691323553) (lf 106115691323553)) (node (lf 15504023721) (lf 7305703371390492999706) (lf 15504023721) (lf 15504023721))) (node (node (lf 1206980094170578948) (lf 878307490654584856) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 11611185293) (lf 1112510063367127048) (lf 11611185293) (lf 11611185293)) (node (lf 13758931085) (lf 96766418878476) (lf 13758931085) (lf 13758931085)) (node (lf 2023635) (lf 891802891542118436) (lf 2023635) (lf 2023635))) (node (node (lf 1261038683667218440) (lf 1026927930309902400) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 417811) (lf 14764703795) (lf 417811) (lf 417811)) (node (lf 15101141145) (lf 90169483231246) (lf 15101141145) (lf 15101141145)) (node (lf 1139548161054572732) (lf 1071978765695696990) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 86441664369572614550765582) (lf 1008905282241953844) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 16845856923) (lf 1112519962461585468) (lf 16845856923) (lf 16845856923)) (node (lf 140202833862871) (lf 130852219371546) (lf 140202833862871) (lf 140202833862871)) (lf 3440927))) (node (node (node (lf 4630618117) (lf 3391845) (lf 4630618117) (lf 4630618117)) (node (lf 6912548903) (lf 9297996777246626889772) (lf 6912548903) (lf 6912548903)) (node (lf 1859779) (lf 8781388844198808289288) (lf 1859779) (lf 1859779)) (node (lf 1630370142700265570) (lf 990876586591518746) (lf 1630370142700265570) (lf 1630370142700265570))) (node (node (lf 96216999387271) (lf 878300893987373086) (lf 96216999387271) (lf 96216999387271)) (node (lf 34637904994319) (lf 806234502648332300) (lf 34637904994319) (lf 34637904994319)) (node (lf 16040714439) (lf 6936696424625011425292) (lf 16040714439) (lf 16040714439)) (node (lf 7852433461) (lf 8117450194722365145136) (lf 7852433461) (lf 7852433461))) (node (node (lf 102814874558611) (lf 1144030866671910996) (lf 102814874558611) (lf 102814874558611)) (node (lf 1098981675319574692) (lf 1112479278651703328) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 14967087323) (lf 7231844330904412749838) (lf 14967087323) (lf 14967087323)) (lf 70927023808577)) (node (node (lf 7010483411371519295630) (lf 1135030261064368224) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 95509714830349899919622172) (lf 999907976914124870) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 70925010329633) (lf 120957285662756) (lf 70925010329633) (lf 70925010329633)) (lf 3211569))) (node (node (node (lf 9597689991) (lf 3391859) (lf 9597689991) (lf 9597689991)) (node (lf 97318121824421) (lf 8265042170506912530496) (lf 97318121824421) (lf 97318121824421)) (node (lf 98531217821732469624815622) (lf 882780302345797640) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 69826438324327) (lf 8781496943784004911136) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 97317584773261) (lf 878297596391964716) (lf 97317584773261) (lf 97317584773261)) (node (lf 16040452263) (lf 1071933684510515212) (lf 16040452263) (lf 16040452263)) (node (lf 1744981) (lf 7231916387398939181068) (lf 1744981) (lf 1744981)) (node (lf 2040055) (lf 8781641074365243818044) (lf 2040055) (lf 2040055))) (node (node (lf 51131384602653) (lf 1135043458626453624) (lf 51131384602653) (lf 51131384602653)) (node (lf 1564823) (lf 87969520574496) (lf 1564823) (lf 1564823)) (node (lf 68725718556701) (lf 8117360104038119899150) (lf 68725718556701) (lf 68725718556701)) (lf 3252619)) (node (node (lf 88521357631633) (lf 7822176177757792567324) (lf 88521357631633) (lf 88521357631633)) (node (lf 139101174472861) (lf 135805658988654) (lf 139101174472861) (lf 139101174472861)) (node (lf 55531981545509) (lf 122058407919676) (lf 55531981545509) (lf 55531981545509)) (lf 3506491))) (node (node (node (lf 110510650499207) (lf 107212988088350) (lf 110510650499207) (lf 110510650499207)) (node (lf 12550774947) (lf 135804450734131) (lf 12550774947) (lf 12550774947)) (node (lf 13490512009) (lf 78074720927756) (lf 13490512009) (lf 13490512009)) (node (lf 202318730346544) (lf 8781650066171335786528) (lf 202318730346544) (lf 202318730346544))) (node (node (lf 2080579607) (lf 900827139937992756) (lf 2080579607) (lf 2080579607)) (node (lf 106114751783085) (lf 10335182874) (lf 106114751783085) (lf 106114751783085)) (node (lf 14430134471) (lf 8117459182130410602508) (lf 14430134471) (lf 14430134471)) (node (lf 17114816731) (lf 1071965570347958342) (lf 17114816731) (lf 17114816731))) (node (node (lf 8117414157133615939724) (lf 864777999537930270) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12416622745) (lf 98417297588260) (lf 12416622745) (lf 12416622745)) (node (lf 9298167940976811278492) (lf 990869989521752078) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 3162383)) (node (node (lf 8265006124671624773784) (lf 9371846795140289593372) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 17114341567) (lf 6493893499862860808200) (lf 17114341567) (lf 17114341567)) (node (lf 15369543845) (lf 15972810832) (lf 15369543845) (lf 15369543845)) (lf 3162443)))) (node (node (node (node (lf 1204359) (lf 3178845) (lf 1204359) (lf 1204359)) (node (lf 88255274414891845003001860) (lf 9371720700947792756776) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 106115288670369) (lf 7231817306008113594376) (lf 106115288670369) (lf 106115288670369)) (node (lf 16711983305) (lf 7231970438291049119770) (lf 16711983305) (lf 16711983305))) (node (node (lf 95118293082253) (lf 1135014318682636312) (lf 95118293082253) (lf 95118293082253)) (node (lf 1417357) (lf 1112519958971924488) (lf 1417357) (lf 1417357)) (node (lf 1695823) (lf 9395896332) (lf 1695823) (lf 1695823)) (node (lf 1859763) (lf 990882084149657636) (lf 1859763) (lf 1859763))) (node (node (lf 10805780617) (lf 1144021520621748288) (lf 10805780617) (lf 10805780617)) (node (lf 1466515) (lf 16577839214) (lf 1466515) (lf 1466515)) (node (lf 1008923978503880856) (lf 108861181181966) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 69827243663455)) (node (node (lf 88521357582479) (lf 900825488254632000) (lf 88521357582479) (lf 88521357582479)) (node (lf 68723839311931) (lf 135802840023108) (lf 68723839311931) (lf 68723839311931)) (node (lf 9371954918371161194702) (lf 103364830920736) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3326241))) (node (node (node (lf 13221568645) (lf 3539301) (lf 13221568645) (lf 13221568645)) (node (lf 11745419427) (lf 9371810775139363586092) (lf 11745419427) (lf 11745419427)) (node (lf 11953940559313576148996) (lf 792708306576998408) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16913301708) (lf 7231862355198526914592) (lf 16913301708) (lf 16913301708))) (node (node (lf 927828394321764486) (lf 1008913529518686238) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 11142112670088899641358) (lf 1112485874379390988) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 16040714383) (lf 8117288045344570212364) (lf 16040714383) (lf 16040714383)) (node (lf 16712114357) (lf 8117459201921619902512) (lf 16712114357) (lf 16712114357))) (node (node (lf 981886983952629915) (lf 1144031966183538774) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 417815) (lf 882793492458659872) (lf 417815) (lf 417815)) (node (lf 14967070931) (lf 8781370833098833657870) (lf 14967070931) (lf 14967070931)) (lf 8658067577)) (node (node (lf 8191210140627843072142) (lf 1144050654458658936) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 106115557187757) (lf 108860242059334) (lf 106115557187757) (lf 106115557187757)) (node (lf 70925010214945) (lf 103365904662576) (lf 70925010214945) (lf 70925010214945)) (lf 3473717))) (node (node (node (lf 10134610055) (lf 3408249) (lf 10134610055) (lf 10134610055)) (node (lf 11342766217) (lf 9372062987713613070400) (lf 11342766217) (lf 11342766217)) (node (lf 8486430125394151096454) (lf 8781541966586139164680) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 140203773452463) (lf 8781532972581023940640) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 792721505079378060) (lf 1026927928967725100) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 131403384938639) (lf 76974404296716) (lf 131403384938639) (lf 131403384938639)) (node (lf 14832804051) (lf 8191147079233580695564) (lf 14832804051) (lf 14832804051)) (node (lf 2039929) (lf 891820486949388356) (lf 2039929) (lf 2039929))) (node (node (lf 103914654638235) (lf 756690508969213980) (lf 103914654638235) (lf 103914654638235)) (node (lf 2023575) (lf 882803944261713956) (lf 2023575) (lf 2023575)) (node (lf 12839492372788973043740) (lf 7305757407988951777294) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 3383707)) (node (node (lf 123705863954577) (lf 9150359765465805717532) (lf 123705863954577) (lf 123705863954577)) (node (lf 9298023808194401697964) (lf 6051162634893771505672) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1603336999258325028) (lf 13153992772) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3350935))) (node (node (node (lf 110511187435657) (lf 107214867136570) (lf 110511187435657) (lf 110511187435657)) (node (lf 12483657890) (lf 9127223304) (lf 12483657890) (lf 12483657890)) (node (lf 1646729) (lf 6493893502061884063756) (lf 1646729) (lf 1646729)) (node (lf 958515) (lf 7305703376888051138596) (lf 958515) (lf 958515))) (node (node (lf 5838725143) (lf 1116999922052169780) (lf 5838725143) (lf 5838725143)) (node (lf 106114751766697) (lf 11006271524) (lf 106114751766697) (lf 106114751766697)) (node (lf 9076798001593970114710) (lf 990868890010124300) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2072701) (lf 8781650087062056714310) (lf 2072701) (lf 2072701))) (node (node (lf 52229017165851) (lf 1035920282936459304) (lf 52229017165851) (lf 52229017165851)) (node (lf 16711688377) (lf 891809487940640816) (lf 16711688377) (lf 16711688377)) (node (lf 53332690034775) (lf 8781641049076476379150) (lf 53332690034775) (lf 53332690034775)) (lf 3326223)) (node (node (lf 1335331) (lf 8265105201110486532124) (lf 1335331) (lf 1335331)) (node (lf 12819226783) (lf 8117206978352254140424) (lf 12819226783) (lf 12819226783)) (node (lf 13208400242012121219110) (lf 14764998748) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3211601))))) (node (node (node (node (node (lf 548869) (lf 3391829) (lf 548869) (lf 548869)) (node (lf 1859747) (lf 9371954881531346681884) (lf 1859747) (lf 1859747)) (node (lf 70922862583841) (lf 87970057289736) (lf 70922862583841) (lf 70922862583841)) (node (lf 16040911015) (lf 720660608143589402) (lf 16040911015) (lf 16040911015))) (node (node (lf 7379454317793297612932) (lf 123158389719136) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 33538393350157) (lf 1112479277041090568) (lf 33538393350157) (lf 33538393350157)) (node (lf 1794253) (lf 8117206980551277395980) (lf 1794253) (lf 1794253)) (node (lf 111830139851395718072385586) (lf 7305757420083579682852) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14429708439) (lf 1116999922454822970) (lf 14429708439) (lf 14429708439)) (node (lf 864788446912544912) (lf 12616958003) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14430052505) (lf 8781641047976964751372) (lf 14430052505) (lf 14430052505)) (node (lf 16980599005) (lf 120954869743696) (lf 16980599005) (lf 16980599005))) (node (node (lf 52231030448159) (lf 1008900884195442732) (lf 52231030448159) (lf 52231030448159)) (node (lf 11585104751533025091634) (lf 1112511165563125808) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 52232909938719) (lf 87971265249306) (lf 52232909938719) (lf 52232909938719)) (lf 3490073))) (node (node (node (lf 1597603) (lf 3162463) (lf 1597603) (lf 1597603)) (node (lf 8412526040113757855906) (lf 9371954888128416448552) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 869299194036617376) (lf 8781370829800298774536) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 136354878750888) (lf 8781532969282489057306) (lf 136354878750888) (lf 136354878750888))) (node (node (lf 918828892453707908) (lf 878307490923020316) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 11879686285) (lf 1112467182681440268) (lf 11879686285) (lf 11879686285)) (node (lf 6375989319) (lf 5903651734897633214476) (lf 6375989319) (lf 6375989319)) (node (lf 8121131093) (lf 990882086565675044) (lf 8121131093) (lf 8121131093))) (node (node (lf 32437673631771) (lf 1117002671837872200) (lf 32437673631771) (lf 32437673631771)) (node (lf 11363716799950966136882) (lf 720660606197432346) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1794139) (lf 9530507278) (lf 1794139) (lf 1794139)) (lf 1148555360443678910)) (node (node (lf 87421577519247) (lf 1144019868133081152) (lf 87421577519247) (lf 87421577519247)) (node (lf 68723570860061) (lf 107760730013747) (lf 68723570860061) (lf 68723570860061)) (node (lf 9371950412022486253726) (lf 130852622024736) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3408169))) (node (node (node (lf 1006706695) (lf 3506535) (lf 1006706695) (lf 1006706695)) (node (lf 22542605918217) (lf 9371846805035894243374) (lf 22542605918217) (lf 22542605918217)) (node (lf 8412634141899923931268) (lf 8117414143935113560072) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1957999) (lf 738678308409212960) (lf 1957999) (lf 1957999))) (node (node (lf 88520417992845) (lf 878300894658461736) (lf 88520417992845) (lf 88520417992845)) (node (lf 16040468655) (lf 1112496869495832588) (lf 16040468655) (lf 16040468655)) (node (lf 5704933395) (lf 7231862344203410636812) (lf 5704933395) (lf 5704933395)) (node (lf 16443547829) (lf 8191345257408394657840) (lf 16443547829) (lf 16443547829))) (node (node (lf 33537319477275) (lf 1144037463741677664) (lf 33537319477275) (lf 33537319477275)) (node (lf 1564857) (lf 87966299349024) (lf 1564857) (lf 1564857)) (node (lf 9224371956933029675162) (lf 7305649321597894688782) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 8658034753)) (node (node (lf 35736342749209) (lf 7895918118056491204636) (lf 35736342749209) (lf 35736342749209)) (node (lf 103916399599773) (lf 130849266335795) (lf 103916399599773) (lf 103916399599773)) (node (lf 123709958095008) (lf 122057602613296) (lf 123709958095008) (lf 123709958095008)) (lf 3424567))) (node (node (node (lf 7305658333200028598407) (lf 3375485) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12416524453) (lf 9371981927318366765128) (lf 12416524453) (lf 12416524453)) (node (lf 44535120453641) (lf 74775381278728) (lf 44535120453641) (lf 44535120453641)) (node (lf 139654017433774) (lf 990879885126402080) (lf 139654017433774) (lf 139654017433774))) (node (node (lf 5570256915) (lf 878307492130979886) (lf 5570256915) (lf 5570256915)) (node (lf 3288719405) (lf 9530433550) (lf 3288719405) (lf 3288719405)) (node (lf 1098999269653364932) (lf 7305793435686459179020) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2039993) (lf 8781641078763290329156) (lf 2039993) (lf 2039993))) (node (node (lf 103914654638221) (lf 864776900026302492) (lf 103914654638221) (lf 103914654638221)) (node (lf 8120639541) (lf 135800692539428) (lf 8120639541) (lf 8120639541)) (node (lf 139103322218701) (lf 8191237152325639897102) (lf 139103322218701) (lf 139103322218701)) (lf 3326217)) (node (node (lf 123705863938193) (lf 9371756723147742019612) (lf 123705863938193) (lf 123705863938193)) (node (lf 8523358271) (lf 630578719991365640) (lf 8523358271) (lf 8523358271)) (node (lf 15369789605) (lf 13288210502) (lf 15369789605) (lf 15369789605)) (lf 3293509)))) (node (node (node (node (lf 286739) (lf 3539285) (lf 286739) (lf 286739)) (node (lf 55528357404707) (lf 6420241643651337650206) (lf 55528357404707) (lf 55528357404707)) (node (lf 70922862567457) (lf 107761266884616) (lf 70922862567457) (lf 70922862567457)) (node (lf 9076870067985174806694) (lf 8191093043734633545754) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 122891) (lf 138551552508028) (lf 122891) (lf 122891)) (node (lf 12685025453) (lf 891811141637423112) (lf 12685025453) (lf 12685025453)) (node (lf 119860593524930) (lf 84671790792716) (lf 119860593524930) (lf 119860593524930)) (node (lf 2007251) (lf 8191237164420267802660) (lf 2007251) (lf 2007251))) (node (node (lf 31338296188937) (lf 954870336271843392) (lf 31338296188937) (lf 31338296188937)) (node (lf 434227) (lf 1466448) (lf 434227) (lf 434227)) (node (lf 16711852233) (lf 1071933685718958092) (lf 16711852233) (lf 16711852233)) (node (lf 16980549821) (lf 8781650099156684619868) (lf 16980549821) (lf 16980549821))) (node (node (lf 52228882882575) (lf 864786795630952494) (lf 52228882882575) (lf 52228882882575)) (node (lf 16845873339) (lf 990895278289027123) (lf 16845873339) (lf 16845873339)) (node (lf 105785658228184424664121374) (lf 108861986488346) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3277083))) (node (node (node (lf 2483101701) (lf 3342687) (lf 2483101701) (lf 2483101701)) (node (lf 8412526040113757855876) (lf 9297969755648862617644) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1614019) (lf 7305649318299359805448) (lf 1614019) (lf 1614019)) (node (lf 136354744303784) (lf 8191246166121964421146) (lf 136354744303784) (lf 136354744303784))) (node (node (lf 9961593105863866925062) (lf 1116999920441557020) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 12684992653) (lf 1112473779751305228) (lf 12684992653) (lf 12684992653)) (node (lf 6375989263) (lf 8117261023746805940236) (lf 6375989263) (lf 6375989263)) (node (lf 8389566517) (lf 7231970450385677025328) (lf 8389566517) (lf 8389566517))) (node (node (lf 85232590957988797898440714) (lf 1008922877850550356) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 9002857885867424759972) (lf 990876586591281178) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6241869851) (lf 8191048001141289992206) (lf 6241869851) (lf 6241869851)) (lf 8658083965)) (node (node (lf 122608365592731) (lf 1008922874427998292) (lf 122608365592731) (lf 122608365592731)) (node (lf 68723570745373) (lf 108859637760070) (lf 68723570745373) (lf 68723570745373)) (node (lf 53332690051105) (lf 107763145932836) (lf 53332690051105) (lf 53332690051105)) (lf 3440943))) (node (node (node (lf 4764852231) (lf 3441009) (lf 4764852231) (lf 4764852231)) (node (lf 10920724719606218145828) (lf 9371954894725486215220) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 98531217821735768226848834) (lf 8117450172732132589576) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 8523735143) (lf 8781442900588476366880) (lf 8523735143) (lf 8523735143))) (node (node (lf 97317584773263) (lf 1116999921246863400) (lf 97317584773263) (lf 97317584773263)) (node (lf 131404458762415) (lf 135799081926668) (lf 131404458762415) (lf 131404458762415)) (node (lf 14430134419) (lf 8191093036038052151308) (lf 14430134419) (lf 14430134419)) (node (lf 1040503) (lf 8781532987974186729532) (lf 1040503) (lf 1040503))) (node (node (lf 51131384569883) (lf 1117019164512288870) (lf 51131384569883) (lf 51131384569883)) (node (lf 1564851) (lf 1071944679626792992) (lf 1564851) (lf 1564851)) (node (lf 68725987057749) (lf 7231916388498450808846) (lf 68725987057749) (lf 68725987057749)) (lf 3162371)) (node (node (lf 10625756950164884652056) (lf 6346436651858344083484) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 139101174472885) (lf 16576938064) (lf 139101174472885) (lf 139101174472885)) (node (lf 15504007331) (lf 108864268189756) (lf 15504007331) (lf 15504007331)) (lf 3359035))) (node (node (node (lf 9740205143286557491204) (lf 3309953) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12416524425) (lf 9372081019704308629600) (lf 12416524425) (lf 12416524425)) (node (lf 13490512069) (lf 8781650052977196253192) (lf 13490512069) (lf 13490512069)) (node (lf 7449747505) (lf 8191345248612301635616) (lf 7449747505) (lf 7449747505))) (node (node (lf 14161240211) (lf 1135014320159031342) (lf 14161240211) (lf 14161240211)) (node (lf 4362477613) (lf 135799216144398) (lf 4362477613) (lf 4362477613)) (node (lf 12618104419007622332438) (lf 8781532961585907662860) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 17114833147) (lf 1071964472044535876) (lf 17114833147) (lf 17114833147))) (node (node (lf 846764701413228684) (lf 1116978479159509020) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 8120639529) (lf 1112511164757819428) (lf 8120639529) (lf 8120639529)) (node (lf 9298167940976811344076) (lf 8191246159524894654478) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 3260685)) (node (node (lf 123708011454617) (lf 8412580074508629049372) (lf 123708011454617) (lf 123708011454617)) (node (lf 12953575611) (lf 630578723212591112) (lf 12953575611) (lf 12953575611)) (node (lf 16443547845) (lf 13288603718) (lf 16443547845) (lf 16443547845)) (lf 3227975)))) (node (node (node (node (lf 1204357) (lf 3473751) (lf 1204357) (lf 1204357)) (node (lf 55528894341157) (lf 8265006123018195828766) (lf 55528894341157) (lf 55528894341157)) (node (lf 106115557171377) (lf 122054918258696) (lf 106115557171377) (lf 106115557171377)) (node (lf 16711999689) (lf 792718202181648410) (lf 16711999689) (lf 16711999689))) (node (node (lf 1206988890263601156) (lf 900827138058944536) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 1417381) (lf 1112511162878771208) (lf 1417381) (lf 1417381)) (node (lf 1810637) (lf 103363488743436) (lf 1810637) (lf 1810637)) (node (lf 2056419) (lf 8117459195324550135844) (lf 2056419) (lf 2056419))) (node (node (lf 1261038684137005064) (lf 1035935129564659776) (lf 1261038684137005064) (lf 1261038684137005064)) (node (lf 1482931) (lf 14764925020) (lf 1482931) (lf 1482931)) (node (lf 16711950489) (lf 96766553096206) (lf 16711950489) (lf 16711950489)) (lf 2089087)) (node (node (lf 88521357615255) (lf 1035926880006225972) (lf 88521357615255) (lf 88521357615255)) (node (lf 9224227824150620029082) (lf 891820486345408580) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 140202833862815) (lf 10335813658) (lf 140202833862815) (lf 140202833862815)) (lf 3178785))) (node (node (node (lf 4630814725) (lf 3424613) (lf 4630814725) (lf 4630814725)) (node (lf 6912598055) (lf 9371783753541599313964) (lf 6912598055) (lf 6912598055)) (node (lf 1613893) (lf 738665114269679624) (lf 1613893) (lf 1613893)) (node (lf 16980418733) (lf 999883785980477466) (lf 16980418733) (lf 16980418733))) (node (node (lf 96217938927759) (lf 878307491057238046) (lf 96217938927759) (lf 96217938927759)) (node (lf 61026184060943) (lf 1112479277309526028) (lf 61026184060943) (lf 61026184060943)) (node (lf 13893165199) (lf 7231844329804901122060) (lf 13893165199) (lf 13893165199)) (node (lf 16980582645) (lf 8191237171017337569328) (lf 16980582645) (lf 16980582645))) (node (node (lf 120409073901723) (lf 1008923977362178134) (lf 120409073901723) (lf 120409073901723)) (node (lf 466967) (lf 792721498770374688) (lf 466967) (lf 466967)) (node (lf 14832853203) (lf 720654011073822734) (lf 14832853203) (lf 14832853203)) (lf 8658083937)) (node (node (lf 8191075032088930599054) (lf 1144037460319125600) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 95509714816837451367415836) (lf 1071965570347876403) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 70925010313297) (lf 122056797306916) (lf 70925010313297) (lf 70925010313297)) (lf 3309873))) (node (node (node (lf 10134560903) (lf 3473779) (lf 10134560903) (lf 10134560903)) (node (lf 92919941079177) (lf 9150593972437638709312) (lf 92919941079177) (lf 92919941079177)) (node (lf 98531217821735768159698950) (lf 891787498379329544) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 61030076833839) (lf 882793493264105504) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 97317584773257) (lf 878300894926897196) (lf 97317584773257) (lf 97317584773257)) (node (lf 12819226767) (lf 1071955127001006092) (lf 12819226767) (lf 12819226767)) (node (lf 51132995625029) (lf 7305703363693911605260) (lf 51132995625029) (lf 51132995625029)) (node (lf 2089207) (lf 8117459212916736180292) (lf 2089207) (lf 2089207))) (node (node (lf 51131384569869) (lf 1144050657881211000) (lf 51131384569869) (lf 51131384569869)) (node (lf 2023615) (lf 135800424497184) (lf 2023615) (lf 2023615)) (node (lf 12839492374438441861204) (lf 8191147080333092323342) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 3326211)) (node (node (lf 106113677910173) (lf 8264898035527627112476) (lf 106113677910173) (lf 106113677910173)) (node (lf 139100905971885) (lf 5239505895649074839560) (lf 139100905971885) (lf 139100905971885)) (node (lf 64328208785445) (lf 130854501072956) (lf 64328208785445) (lf 64328208785445)) (lf 3195197))) (node (node (node (lf 92918464454789) (lf 107213659177000) (lf 92918464454789) (lf 92918464454789)) (node (lf 102266259734690) (lf 630578718045208584) (lf 102266259734690) (lf 102266259734690)) (node (lf 1646789) (lf 5682236762817187397644) (lf 1646789) (lf 1646789)) (node (lf 974965) (lf 999887086797176864) (lf 974965) (lf 974965))) (node (node (lf 5838675991) (lf 954870335466537012) (lf 5838675991) (lf 5838675991)) (node (lf 106114751783081) (lf 10737836064) (lf 106114751783081) (lf 106114751783081)) (node (lf 14967038151) (lf 8191246158425383026700) (lf 14967038151) (lf 14967038151)) (node (lf 17114816699) (lf 108860241739846) (lf 17114816699) (lf 17114816699))) (node (node (lf 990895282853224588) (lf 1008893187614048286) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 16711622837) (lf 135800692932644) (lf 16711622837) (lf 16711622837)) (node (lf 9298154428528259072156) (lf 999877188910710798) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 3211535)) (node (node (lf 8265006124671624773776) (lf 8265096193911231774748) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 12819325103) (lf 7231763262812585050120) (lf 12819325103) (lf 12819325103)) (node (lf 1892455) (lf 1048656) (lf 1892455) (lf 1892455)) (lf 3195211)))) (node (node (node (node (lf 1335431) (lf 3195229) (lf 1335431) (lf 1335431)) (node (lf 88255274414894044026257412) (lf 7084360464600666636328) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 7121298999747529801888) (lf 7305604282303086018568) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 16711983273) (lf 8117414153830718210074) (lf 16711983273) (lf 16711983273))) (node (node (lf 774704907479523460) (lf 1144021517937393688) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 97318390243469) (lf 74775381041160) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436465223) (lf 120955675049996) (lf 5436465223) (lf 5436465223)) (node (lf 1728691) (lf 999889283538616356) (lf 1728691) (lf 1728691))) (node (node (lf 12416458905) (lf 963880284506996808) (lf 12416458905) (lf 12416458905)) (node (lf 1482805) (lf 1048627) (lf 1482805) (lf 1482805)) (node (lf 1117015867253227672) (lf 9530114062) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 115457138711704186634747966)) (node (node (lf 122606352326807) (lf 1008911879311720512) (lf 122606352326807) (lf 122606352326807)) (node (lf 33539064504365) (lf 1112510067393658948) (lf 33539064504365) (lf 33539064504365)) (node (lf 8265145767599913156766) (lf 107762877497376) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3195173))) (node (node (node (lf 11074117765) (lf 3359079) (lf 11074117765) (lf 11074117765)) (node (lf 15503515811) (lf 8265042159511796252716) (lf 15503515811) (lf 15503515811)) (node (lf 97926681115941660810297348) (lf 8117360100739585015816) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16913301676) (lf 738678305187987488) (lf 16913301676) (lf 16913301676))) (node (node (lf 927837190414786694) (lf 1116999920575774750) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 11142328850567662002214) (lf 1112492471449255948) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 1071978770998018190) (lf 8191075021639542636556) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16980549861) (lf 8191246178216592326704) (lf 16980549861) (lf 16980549861))) (node (node (lf 981886983818403986) (lf 1026943873429831776) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 974887) (lf 882803943993278496) (lf 974887) (lf 974887)) (node (lf 16846151899) (lf 720654014295048206) (lf 16846151899) (lf 16846151899)) (lf 70926889590881)) (node (node (lf 8191210140077751713934) (lf 9371846792941266337816) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115557187741) (lf 135802974634054) (lf 106115557187741) (lf 106115557187741)) (node (lf 15101321437) (lf 107763951239216) (lf 15101321437) (lf 15101321437)) (lf 3506485))) (node (node (node (lf 11208351879) (lf 3449251) (lf 11208351879) (lf 11208351879)) (node (lf 101716705222821) (lf 9371900862525073948744) (lf 101716705222821) (lf 101716705222821)) (node (lf 8486466157489704943750) (lf 891787501600555016) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 140203773255855) (lf 882793496485330976) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 792721505079378056) (lf 1116999921515298860) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 131404458745999) (lf 98415686975500) (lf 131404458745999) (lf 131404458745999)) (node (lf 14295916741) (lf 8781442889593360089100) (lf 14295916741) (lf 14295916741)) (node (lf 1693423836756623476) (lf 990899676335702084) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 121506840682651) (lf 774704907478728732) (lf 121506840682651) (lf 121506840682651)) (node (lf 9076653869361316282518) (lf 1112496871106445348) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 12839492374438441811996) (lf 8117414147233648443406) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 3178761)) (node (node (lf 123708011454623) (lf 9371720694350722990108) (lf 123708011454623) (lf 123708011454623)) (node (lf 9298023808194401632412) (lf 6493884492663606050824) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1603345245796859940) (lf 120959433146436) (lf 1603345245796859940) (lf 1603345245796859940)) (lf 3547567))) (node (node (node (lf 110512261177481) (lf 107215269789760) (lf 110512261177481) (lf 110512261177481)) (node (lf 12483674274) (lf 9127780360) (lf 12483674274) (lf 12483674274)) (node (lf 745551) (lf 6936615359831718608908) (lf 745551) (lf 745551)) (node (lf 974931) (lf 8117360116132747804708) (lf 974931) (lf 974931))) (node (node (lf 10671562903) (lf 1135014320561684532) (lf 10671562903) (lf 10671562903)) (node (lf 106114751766673) (lf 16577232932) (lf 106114751766673) (lf 106114751766673)) (node (lf 16711868629) (lf 999876089399083020) (lf 16711868629) (lf 16711868629)) (node (lf 70926889607261) (lf 999907977518104646) (lf 70926889607261) (lf 70926889607261))) (node (node (lf 18144022421519) (lf 783720902826508332) (lf 18144022421519) (lf 18144022421519)) (node (lf 12416524441) (lf 891809491229130800) (lf 12416524441) (lf 12416524441)) (node (lf 53332690034719) (lf 990869991937769486) (lf 53332690034719) (lf 53332690034719)) (lf 3391763)) (node (node (lf 2617548835) (lf 9150548916650155622428) (lf 2617548835) (lf 2617548835)) (node (lf 17114325167) (lf 8190993954647226564616) (lf 17114325167) (lf 17114325167)) (node (lf 13208400242012120989734) (lf 130856782774366) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3244369))))) (node (node (node (node (node (lf 155655) (lf 3424597) (lf 155655) (lf 155655)) (node (lf 1351717) (lf 9298275991627431346204) (lf 1351717) (lf 1351717)) (node (lf 35738222010401) (lf 90169080578056) (lf 35738222010401) (lf 35738222010401)) (node (lf 15503777959) (lf 8117288053041151606810) (lf 15503777959) (lf 15503777959))) (node (node (lf 7379454317793767399558) (lf 125357412974692) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 33538124849165) (lf 846751500763291656) (lf 33538124849165) (lf 33538124849165)) (node (lf 1695939) (lf 8190993956846249820172) (lf 1695939) (lf 1695939)) (node (lf 2023669) (lf 7305793448880598712356) (lf 2023669) (lf 2023669))) (node (node (lf 7895918115861830975622) (lf 1135014320964337722) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 864788446912512144) (lf 12617441340) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 16711868569) (lf 990868892426141708) (lf 16711868569) (lf 16711868569)) (node (lf 16980598973) (lf 1071978764487606352) (lf 16980598973) (lf 16980598973))) (node (node (lf 17044242358287) (lf 1035922481959714860) (lf 17044242358287) (lf 17044242358287)) (node (lf 94905178124558541550665754) (lf 1112496872717058108) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 69825364418591) (lf 96767358402586) (lf 69825364418591) (lf 69825364418591)) (lf 3522841))) (node (node (node (lf 873787397950718084) (lf 3211615) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8412490009117514285188) (lf 7084333445201925619756) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 869298094524989600) (lf 720650715760164872) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 126459139653800) (lf 882790197950447642) (lf 126459139653800) (lf 126459139653800))) (node (node (lf 1171471) (lf 963877533110681628) (lf 1171471) (lf 1171471)) (node (lf 103915460010125) (lf 12013633548) (lf 103915460010125) (lf 103915460010125)) (node (lf 7449731143) (lf 6936669403027247153164) (lf 7449731143) (lf 7449731143)) (node (lf 8121131061) (lf 8781650068370359042084) (lf 8121131061) (lf 8121131061))) (node (node (lf 85231410240267290920763402) (lf 1135017070347386952) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 11363716797751741530148) (lf 738675004706947098) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 6376104027) (lf 6493947546356924235790) (lf 6376104027) (lf 6376104027)) (lf 1148555360443547838)) (node (node (lf 122606218076311) (lf 1008916277358231624) (lf 122606218076311) (lf 122606218076311)) (node (lf 68723839311925) (lf 107760730431556) (lf 68723839311925) (lf 68723839311925)) (node (lf 1843297) (lf 10738466848) (lf 1843297) (lf 1843297)) (lf 3457321))) (node (node (node (lf 4764803079) (lf 3539303) (lf 4764803079) (lf 4764803079)) (node (lf 26940786663433) (lf 9371954891426951331886) (lf 26940786663433) (lf 26940786663433)) (node (lf 8412670172895966150788) (lf 8781496930589865377800) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7449960551) (lf 7231916398394055458848) (lf 7449960551) (lf 7449960551))) (node (node (lf 97316511015053) (lf 878307491728326696) (lf 97316511015053) (lf 97316511015053)) (node (lf 97318524477583) (lf 891811141905858572) (lf 97318524477583) (lf 97318524477583)) (node (lf 6107619411) (lf 7305649320498383061004) (lf 6107619411) (lf 6107619411)) (node (lf 16443416757) (lf 8781641067768174051376) (lf 16443416757) (lf 16443416757))) (node (node (lf 51129505521691) (lf 1117018065000661092) (lf 51129505521691) (lf 51129505521691)) (node (lf 1515687) (lf 135800424103968) (lf 1515687) (lf 1515687)) (node (lf 1810525) (lf 8117306060842591354894) (lf 1810525) (lf 1810525)) (lf 70926620958785)) (node (node (lf 53328528793625) (lf 8264852999531353325596) (lf 53328528793625) (lf 53328528793625)) (node (lf 139100906021021) (lf 135805658841168) (lf 139100906021021) (lf 139100906021021)) (node (lf 6913040483) (lf 130853695766576) (lf 6913040483) (lf 6913040483)) (lf 3473719))) (node (node (node (lf 1122313) (lf 3416479) (lf 1122313) (lf 1122313)) (node (lf 11342749833) (lf 9372081006510169096264) (lf 11342749833) (lf 11342749833)) (node (lf 44535120437257) (lf 8191345235418162102280) (lf 44535120437257) (lf 44535120437257)) (node (lf 1144045712428351662) (lf 999887084515360800) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 10109185075051814371347) (lf 900827139535339566) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 3288719401) (lf 1112477078420455438) (lf 3288719401) (lf 3288719401)) (node (lf 1761367) (lf 882782498147827724) (lf 1761367) (lf 1761367)) (node (lf 2056315) (lf 990899678751719492) (lf 2056315) (lf 2056315))) (node (node (lf 121506840682637) (lf 954848892573876252) (lf 121506840682637) (lf 121506840682637)) (node (lf 4362543145) (lf 990882084149420068) (lf 4362543145) (lf 4362543145)) (node (lf 139103322218653) (lf 8781532962685419290638) (lf 139103322218653) (lf 139103322218653)) (lf 3178765)) (node (node (lf 123708011454621) (lf 7084387479601361141788) (lf 123708011454621) (lf 123708011454621)) (node (lf 4228341807) (lf 8117197971152999383048) (lf 4228341807) (lf 4228341807)) (node (lf 2007269) (lf 120959567364166) (lf 2007269) (lf 2007269)) (lf 3342661)))) (node (node (node (node (lf 548883) (lf 3359063) (lf 548883) (lf 548883)) (node (lf 29140078370853) (lf 7084324430306089467934) (lf 29140078370853) (lf 29140078370853)) (node (lf 70922862469153) (lf 108860778528776) (lf 70922862469153) (lf 70922862469153)) (node (lf 16711999717) (lf 738675009874329626) (lf 16711999717) (lf 16711999717))) (node (node (lf 221195) (lf 139651064135806) (lf 221195) (lf 221195)) (node (lf 11879686285) (lf 98415418146824) (lf 11879686285) (lf 11879686285)) (node (lf 14832738501) (lf 87970325725196) (lf 14832738501) (lf 14832738501)) (node (lf 2007219) (lf 8781532974780047196196) (lf 2007219) (lf 2007219))) (node (node (lf 1261025489527685128) (lf 963877535526600768) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 483379) (lf 974928) (lf 483379) (lf 483379)) (node (lf 16711852185) (lf 84671925010446) (lf 16711852185) (lf 16711852185)) (node (lf 139104664395965) (lf 999920072146010204) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 52231030431759) (lf 864790094165835828) (lf 52231030431759) (lf 52231030431759)) (node (lf 138001394393243) (lf 999902477677985843) (lf 138001394393243) (lf 138001394393243)) (node (lf 105785658228184424395685918) (lf 10335420442) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3490077))) (node (node (node (lf 4630585349) (lf 3514795) (lf 4630585349) (lf 4630585349)) (node (lf 1368103) (lf 9371756731943835041836) (lf 1368103) (lf 1368103)) (node (lf 1630403) (lf 738665111048454152) (lf 1630403) (lf 1630403)) (node (lf 7449960547) (lf 8781541976481743814682) (lf 7449960547) (lf 7449960547))) (node (node (lf 9961593105864873598986) (lf 1135014318951071772) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 1433647) (lf 720652909616037900) (lf 1433647) (lf 1433647)) (node (lf 7449731087) (lf 6051252709085342334988) (lf 7449731087) (lf 7449731087)) (node (lf 7852564565) (lf 7305793455477668479024) (lf 7852564565) (lf 7852564565))) (node (node (lf 102815008792731) (lf 1117009268907638868) (lf 102815008792731) (lf 102815008792731)) (node (lf 1098981675520925874) (lf 1071941381091909658) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 6376087635) (lf 6051252710184853962766) (lf 6376087635) (lf 6376087635)) (lf 8658083961)) (node (node (lf 122606218043535) (lf 1135023663994601556) (lf 122606218043535) (lf 122606218043535)) (node (lf 95507501207548606221221916) (lf 135802974240838) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 70925010329681) (lf 108862657576996) (lf 70925010329681) (lf 70925010329681)) (lf 3522863))) (node (node (node (lf 4764917767) (lf 3457393) (lf 4764917767) (lf 4764917767)) (node (lf 10920724715757726105608) (lf 9371846811632964010042) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 98530627489893313900199942) (lf 8191237149027105013768) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7449927727) (lf 7231970441589584003104) (lf 7449927727) (lf 7449927727))) (node (node (lf 88520417976457) (lf 1135014319756378152) (lf 88520417976457) (lf 88520417976457)) (node (lf 131403519221903) (lf 1112510063635562508) (lf 131403519221903) (lf 131403519221903)) (node (lf 14698569875) (lf 8781388846397831544844) (lf 14698569875) (lf 14698569875)) (node (lf 974951) (lf 8117459208518689669180) (lf 974951) (lf 974951))) (node (node (lf 33537319477261) (lf 1135033563021803622) (lf 33537319477261) (lf 33537319477261)) (node (lf 1466535) (lf 1071944680231256096) (lf 1466535) (lf 1466535)) (node (lf 53332555767837) (lf 7305703364793423233038) (lf 53332555767837) (lf 53332555767837)) (lf 3195139)) (node (node (lf 10625756967207516225564) (lf 6862945485923151052828) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 106115557073053) (lf 1071977664975962163) (lf 106115557073053) (lf 106115557073053)) (node (lf 1035953273856082082) (lf 12617121852) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3391803))) (node (node (node (lf 9740205152082650513412) (lf 107212585435160) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 6789194545579406164104) (lf 135798813253640) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1646791) (lf 999873892657643528) (lf 1646791) (lf 1646791)) (node (lf 8657707057) (lf 8781641058972081029152) (lf 8657707057) (lf 8657707057))) (node (node (lf 945853788618670227) (lf 1144021519413788718) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 4362477609) (lf 98415821193230) (lf 4362477609) (lf 4362477609)) (node (lf 12618104422856248573974) (lf 882782501369053196) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16980599003) (lf 990900775847329862) (lf 16980599003) (lf 16980599003))) (node (node (lf 990879889489084556) (lf 1134992877669023772) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 12953526453) (lf 1071946878650048548) (lf 12953526453) (lf 12953526453)) (node (lf 8265136760400524181660) (lf 8781541969884674048014) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3293453)) (node (node (lf 123708011454609) (lf 9298023790048298139676) (lf 123708011454609) (lf 123708011454609)) (node (lf 12953575599) (lf 78074452492296) (lf 12953575599) (lf 12953575599)) (node (lf 16443547813) (lf 14764703824) (lf 16443547813) (lf 16443547813)) (lf 3342663)))) (node (node (node (node (lf 1335429) (lf 3490135) (lf 1335429) (lf 1335429)) (node (lf 88253503491431971867082756) (lf 9371846796239801221150) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 106115557171361) (lf 130851011411976) (lf 106115557171361) (lf 106115557171361)) (node (lf 16711999657) (lf 8117360110635189665818) (lf 16711999657) (lf 16711999657))) (node (node (lf 1206988891270258698) (lf 954870333587488792) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 12684992653) (lf 1071931485487259656) (lf 12684992653) (lf 12684992653)) (node (lf 14832738445) (lf 107761535320076) (lf 14832738445) (lf 14832738445)) (node (lf 2056403) (lf 8191246171619522560036) (lf 2056403) (lf 2056403))) (node (node (lf 10805780631) (lf 1116999922857476160) (lf 10805780631) (lf 10805780631)) (node (lf 1532083) (lf 14898937907) (lf 1532083) (lf 1532083)) (node (lf 16711753881) (lf 103363622961166) (lf 16711753881) (lf 16711753881)) (lf 70927023824959)) (node (node (lf 88521357615247) (lf 864793392700719162) (lf 88521357615247) (lf 88521357615247)) (node (lf 1548349) (lf 1112497972765573188) (lf 1548349) (lf 1548349)) (node (lf 140202699612375) (lf 90170691190816) (lf 140202699612375) (lf 140202699612375)) (lf 3211553))) (node (node (node (lf 9463472261) (lf 3457381) (lf 9463472261) (lf 9463472261)) (node (lf 11342766243) (lf 7379562415175108132908) (lf 11342766243) (lf 11342766243)) (node (lf 55531042054213) (lf 7231916385199915925512) (lf 55531042054213) (lf 55531042054213)) (node (lf 15369609389) (lf 8781641055673546145818) (lf 15369609389) (lf 15369609389))) (node (node (lf 113811198713999) (lf 954870333990141982) (lf 113811198713999) (lf 113811198713999)) (node (lf 61026049777679) (lf 792710503654096908) (lf 61026049777679) (lf 61026049777679)) (node (lf 16040845519) (lf 7305631306099873546252) (lf 16040845519) (lf 16040845519)) (node (lf 16712114405) (lf 8781532981377116962864) (lf 16712114405) (lf 16712114405))) (node (node (lf 837756402579759250) (lf 1117010368419266646) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 974905) (lf 792721503333777440) (lf 974905) (lf 974905)) (node (lf 16846135515) (lf 8117288046444081840142) (lf 16846135515) (lf 16846135515)) (lf 8658083905)) (node (node (lf 8191210140627843104918) (lf 1144039659342381156) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 95509714830349899516968988) (lf 1071965574978715718) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 53332555735073) (lf 130852890460196) (lf 53332555735073) (lf 53332555735073)) (lf 3375413))) (node (node (node (lf 11208302727) (lf 3252619) (lf 11208302727) (lf 11208302727)) (node (lf 11342766245) (lf 9298167925027583557696) (lf 11342766245) (lf 11342766245)) (node (lf 8486466157489772093634) (lf 8117459179931387346952) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 69826438324271) (lf 8117450185926272122912) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 720655664502898824) (lf 878307491996762156) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 16040583343) (lf 1071933685114978316) (lf 16040583343) (lf 16040583343)) (node (lf 64327672045637) (lf 792710505600253964) (lf 64327672045637) (lf 64327672045637)) (node (lf 2023655) (lf 8191246189211708604484) (lf 2023655) (lf 2023655))) (node (node (lf 10478164998020239958042) (lf 1144052856904466556) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1368215) (lf 792723702357032996) (lf 1368215) (lf 1368215)) (node (lf 12839366271999406669852) (lf 8781442890692871716878) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 3514795)) (node (node (lf 106113677910169) (lf 9297915703657241051164) (lf 106113677910169) (lf 106113677910169)) (node (lf 139100905906333) (lf 76974940848136) (lf 139100905906333) (lf 139100905906333)) (node (lf 1603345245797105732) (lf 12617515068) (lf 1603345245797105732) (lf 1603345245797105732)) (lf 3277117))) (node (node (node (lf 110510650499205) (lf 107213927612460) (lf 110510650499205) (lf 110510650499205)) (node (lf 11678351522) (lf 630578722608611336) (lf 11678351522) (lf 11678351522)) (node (lf 13490495625) (lf 5903597691702104670220) (lf 13490495625) (lf 13490495625)) (node (lf 1007733) (lf 1071944680835235872) (lf 1007733) (lf 1007733))) (node (node (lf 2080563219) (lf 1008913530995081268) (lf 2080563219) (lf 2080563219)) (node (lf 97318524493969) (lf 12013797408) (lf 97318524493969) (lf 97318524493969)) (node (lf 14967038103) (lf 8781541968785162420236) (lf 14967038103) (lf 14967038103)) (node (lf 16846119099) (lf 8191345269503022563398) (lf 16846119099) (lf 16846119099))) (node (node (lf 1302559) (lf 774711504548495400) (lf 1302559) (lf 1302559)) (node (lf 12953526441) (lf 882803945067020336) (lf 12953526441) (lf 12953526441)) (node (lf 9298167940976408625308) (lf 1071934784022380558) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 3244303)) (node (node (lf 8265006124671624741008) (lf 9150539909450900865052) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 12819325087) (lf 7305550239107557474312) (lf 12819325087) (lf 12819325087)) (node (lf 61029808365639) (lf 122060555403356) (lf 61029808365639) (lf 61029808365639)) (lf 3342667)))) (node (node (node (node (lf 1597575) (lf 3244381) (lf 1597575) (lf 1597575)) (node (lf 99517413531813) (lf 7379508369780556333096) (lf 99517413531813) (lf 99517413531813)) (node (lf 869299194305118384) (lf 693629114774667272) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15369576617) (lf 7305793443383040573466) (lf 15369576617) (lf 15369576617))) (node (node (lf 918820095555379332) (lf 878288799225069596) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 11879686309) (lf 98415418540040) (lf 11879686309) (lf 11879686309)) (node (lf 6376005711) (lf 122055186694156) (lf 6376005711) (lf 6376005711)) (node (lf 9224480056518695862450) (lf 90168544067620) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12416393353) (lf 1008916280780783688) (lf 12416393353) (lf 12416393353)) (node (lf 33538930286629) (lf 1466496) (lf 33538930286629) (lf 33538930286629)) (node (lf 1117010369560772760) (lf 120955809267726) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 140204578824415)) (node (node (lf 105014166282383) (lf 1026926277821235264) (lf 105014166282383) (lf 105014166282383)) (node (lf 33539064504349) (lf 1112511166905303108) (lf 33539064504349) (lf 33539064504349)) (node (lf 9371954918371161194654) (lf 108862389141536) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3227941))) (node (node (node (lf 13221601413) (lf 3408231) (lf 13221601413) (lf 13221601413)) (node (lf 15503581351) (lf 9371846803936382615596) (lf 15503581351) (lf 15503581351)) (node (lf 11953940565910645915652) (lf 8191147077034557440008) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15302492332) (lf 8117306070738196004896) (lf 15302492332) (lf 15302492332))) (node (node (lf 927837191354318991) (lf 1135014319085289502) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 11879702695) (lf 882782497342382092) (lf 11879702695) (lf 11879702695)) (node (lf 6510223433) (lf 8781370831999322030092) (lf 6510223433) (lf 6510223433)) (node (lf 16980549845) (lf 8781541988576371720240) (lf 16980549845) (lf 16980549845))) (node (node (lf 981886983952621714) (lf 1117015865977405536) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 974871) (lf 882793495881351200) (lf 974871) (lf 974871)) (node (lf 14967070875) (lf 6493992582353198022670) (lf 14967070875) (lf 14967070875)) (lf 8658067553)) (node (node (lf 1318945) (lf 9371954879332323426328) (lf 1318945) (lf 1318945)) (node (lf 139101174472891) (lf 120952453726259) (lf 139101174472891) (lf 139101174472891)) (node (lf 123710025212065) (lf 108863462883376) (lf 123710025212065) (lf 123710025212065)) (lf 3522869))) (node (node (node (lf 13355835527) (lf 3473785) (lf 13355835527) (lf 13355835527)) (node (lf 97318121808009) (lf 9371909869724328706120) (lf 97318121808009) (lf 97318121808009)) (node (lf 1646665) (lf 990866690986868744) (lf 1646665) (lf 1646665)) (node (lf 139654017630414) (lf 891800692518862880) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 792721505079361672) (lf 1135014320024813612) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 8781505959783715618958) (lf 76974404853772) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14832804037) (lf 7231970430594467725324) (lf 14832804037) (lf 14832804037)) (node (lf 13872528070710259515448) (lf 999906875724660804) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 103914386186381) (lf 783712106733486108) (lf 103914386186381) (lf 103914386186381)) (node (lf 1515577) (lf 891811143516471332) (lf 1515577) (lf 1515577)) (node (lf 139103322218715) (lf 7305793436785970806798) (lf 139103322218715) (lf 139103322218715)) (lf 3211529)) (node (node (lf 88521223381137) (lf 6641611578635998052380) (lf 88521223381137) (lf 88521223381137)) (node (lf 1564735) (lf 6936606350433440595976) (lf 1564735) (lf 1564735)) (node (lf 1876195) (lf 122058944790596) (lf 1876195) (lf 1876195)) (lf 3178821))) (node (node (node (lf 6198790635083801870468) (lf 109964250185800) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1417261) (lf 693629112828510216) (lf 1417261) (lf 1417261)) (node (lf 12175328519692063621130) (lf 7231763265011608305676) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 1007699) (lf 8191147092427720228900) (lf 1007699) (lf 1007699))) (node (node (lf 10268893319) (lf 1144021519816441908) (lf 10268893319) (lf 10268893319)) (node (lf 106114751733905) (lf 11811577904) (lf 106114751733905) (lf 106114751733905)) (node (lf 15101255881) (lf 1071933684510752780) (lf 15101255881) (lf 15101255881)) (node (lf 70926889361469) (lf 1071965571556163654) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 52229017165847) (lf 810742500590780460) (lf 52229017165847) (lf 52229017165847)) (node (lf 16711622825) (lf 1112497971423395888) (lf 16711622825) (lf 16711622825)) (node (lf 69825498701911) (lf 8781650056275731136526) (lf 69825498701911) (lf 69825498701911)) (lf 3375385)) (node (node (lf 1351843) (lf 9371909845535072895004) (lf 1351843) (lf 1351843)) (node (lf 17114325151) (lf 8781289765007005958152) (lf 17114325151) (lf 17114325151)) (node (lf 16040911075) (lf 14899216478) (lf 16040911075) (lf 16040911075)) (lf 3260753))))))
set_option maxRecDepth 524288 in
private def p29504 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x34c24b905ca0d30354044c47b011102b6026808d08561d7c3ba87eb00da01bc05580ad089e03d41f582310f59419e378827aa0cb02343af877500da02ac084817703e1418e2fa8626a0c3034c24b816720bb0a3c0514f37819e41723d6cff700da0dac79b42bd86821f1442e87ad0579417e25b85330b7e167282ec49702ce416e01b809e8ecb1f6c3b2505982ba2742044c11b04d6021e04380130111415e162827684cb011c7fb422d84ca0d72112c22d002e089282ac05d05b602f281ec1a506b93ef629a869e9eff3dfc25284a71e0d3e2e136835c9c0b38140a7903c9c0b32e40a48e048f970d043ee87ca8f17218c3c54e519ca205340a98e049ca339940a28e32903b3e2c40e45cb8c5a18ac2e5860c9c3b00e4133822c9c0710b4247847900763ef2653ce031966329c0a38ce09c07380c0a181511c39380e728814b1c05414e3af876990c61da2828c4310919413e216804108893c9618b8f248e63244448d8731122d32b63798726872b0c5c1fb8394994b32940a7814502a632b2703c2d91e4532967038155029a3292703ccbb0292381a826c5b90ab1412e18b8394a09307fc13d484190ba2102823cc9b208b05546f7504383ea07c41bc841e90a7214c3425041803a089a81fc40b1cd540f60a28caaa07705146c75039a0221fea409c85d102540de02980c3017940d616c86649fb314cc7ec479b8fb61e6a819c409039d40c621189649eff3bec77984ab1de13bee250849f1df520167bf8804a05f0664801453d8a7a1232816c023091940ae29f813aa0531c842d050278de209f2812c89f03b22292809c03d2025408e219869ea0430a4c50e501f83fe088a80cc1592032027a3eac8630fa940762d58558a0370ddc20f5019890a04e280bc0150279403e01e81ff201d1f5e42587d68ee31f6c3b8501589be15ba809c29301491e664258798a023218c40e500f8526088a806c05301bd402e02980c3017540260a98558a00f03ec407500580a6032405d50038a7e04e2800c02b01293ffe36c86d50b353ff60b481f89ff703347fcc2cf01793fae0d08fea9fef00ac037478d90961e327fac1ff04f93fce0ff82269fe30c6c18c80269fdf092410b4fed8c0611b422d4feb85b203027f4c2d901791ed641587b49fcf06842ce4fb980663ee27f2c0151fc712640524fe1892a12327efc19b033e0d7278ac2331e29168e24980a48b3f168c244859e8f831b541fc87c08e4f1b543934fdd862a0dcc19747738ee621843ae4fdb9962052c7254fd98b7e15ca3fbc7f708fd3f5e3f087fa9fab00cc7e9c09509823f463b887db10053f3e1f9841e9f9b02543b5806f0ec3215c3b04e1782a2385a1c3c30f024a0e1a7e5c30f070d3f261a4834503653f1e298818b02513f161a984249f87079c2114fc19f6e02527dfc7750fc3218c3f04fbd89be110a7ddc7890ecd3ee604984391f6f1dc43ed87e69f6b0d5c0d94fb38fda215c3bb4fb1904a21843fc4faf8d9e3c523e6c8690f99362e0a58d8a9f5b0d4c0904fab9b3a325c0a18d8a9f53177c34f4fa781f6130c2764f8f9f1e0c927c0cf8106493e9608d80809f4713d42ce4fa189b61a7a7c8c6cb06ca3e427cdc3fd0cc5203e36586a51e521b847cd880e9e6f09341a08f370f451efe36083308eb31d643df4325861a0c92391c6d50dda1c8a7cfc86710093e7618a83cd06de1b041974f9b90d221623d3c8510f4d3e662a781251b213e5e35e871286670c54199485f8f4e214442f4f95862a0dbc1974f9386da1b2c18686a7041e3e4637083231f1f1ee442d41b987fe06ca0dac1b506a606e27c6c7691f17218c3cb4d899b12052c6e84f898d821c4a7c3c6c10dda1c4a7c2c3f308493e0e40a884390a2210a7c0cf7902213dfe43387809efb1dfc0884f7b9ed21dfa7bcc7810f73219c3dc47c18dea1c9a3adc75b0f820d0241ec86910793dde08883411e6e1dfa427c851109d3dd60a88d849ee71a641ae4f718d8a0cc27b7c47b02360212546c46115193db637682a30e251e160a581431b451d5e3ab87849ed70c5c36a86f50d3d0cb618a832c86630c5419843e787ce1ba41c2c30f07093da6434880e97c71bb43924a2197ca2f842308be2943b07fc13b49d18a7204e2195c3150655109e4e88a1d073e2882211c427068a108a7b3c03f013d3d961f987269ec713d422c4f618556126401e80a08fc7215c3f14f5f86a2107a277c6d109dd3c8601f8f209ebb0d043d6885d0f89116e217845a9eb700fc24980a09eb30a740504f57858a198a3a9c0950ed61d4c3f1843a9eab1db4410c84b10413d4e3f287a190561e827a8c53b0d3d3d3e15a8f469e9b14fc246479f80621e7c04ac08b01293d2e01a824908c63d26023806e9e8f02340564f458522260a7a1c2c301793d0600e801704d6020a79fc37908493cf627586851022219c42947e990c21fa279dc79d10c61d7a79cc3410f6e3cde43487c09e6b009400e860308b53cce02680ac9e63099c0414f2787fe1bb47934f2f8ece3cb643087728f1321843c44f2b8f16218c3ba479f84321dac42b879e9e53130c2754f278daa16543934f2587f21bd41ca4f1b8d5e3c6a791c4bb018115ae1e3856b02e93c8624984449e3f1b5432d823f0c193c76327823505793c6e2e385d89e3309a412c835c9e2f018422e4f158b8e17ea36ec6cb0db9) (ReplayFast.packedGroup 6 0xd74372862ca2db05ec2988128a2d71004180516980b601741ae45f3892217ca81ec1a92079209625a842f1fc1202626185c709b2176441288089023130c27584d91f3e20428b3c52d02f21e340945165803a08a28b1c39107261c9283bc42f20ed45868ab81cd22bf1e643bc515d8bd211028adc0390102021412f80daa2b3018c1ae5157895a060c055515589e213428a9c04d095205e40a1915181563cbc049507983fe41e22f9c5f321bd453e022806ca29b3edc049514b84ee09ec11c914987ea0b7a8a3c4992271451601f829b0b45450e2f48f20a28309dc00b80a4a27f00dc067809ea27b180c313513b8932404a89cc29b014944de14d80a2a0bb1264069905ca26b0a0c04a51338c0244c610285cea25f4474799512d857e09da895c4ad031602ba894c6f10729449e1f7841ea24b068425c9004a247032425d90551fbe4012890c0c900a63fa625d8fe89ff712ec7fd511f812a3ede7db843aa23b1dd43b48094a237088c11385f1065d446622882af222f17d433151158df61552889cfbd0919444625d90f58bd643d2887c2d904f944362e8843aa21710b4248848ca2131ad438951078a860e4c09e5105848601ba881c2910c7d413e248904ea2030abc7d150d7895a435a87fc021044d427e257909f1e8d413e2f9904ea1b70a0c12490db04c943f61ba832ea1f73cb487cd09f1e6543de2288fb31e6543d62f190e4a1e70a5411350f185060924877d00120a63fda876c29104ed438624a85f10bca43827b1c5410d3d066e0668f63059e41540cf819b1fbe3c6420d8306a1d70b6450e50e98b8e08cc2fd86af21cf20fc3f985d8a1cb125431d90518e161c147de90510d3d438e24a85e70bbe43867de85730ade1c147d050df853e18fa86ec2831e96436e8299000a1b31f843b090a9a152400286bc18b0155435614a863ea0e701042f99072a1a7126401b80cf21a30a6c05048638966218a867c29104d60c0a852c29503fe099c85250cd89ce146a01dc4910bd200ea865cf2f1e6543261489096a18f1bec31d50c5808217cc22350c38dde1a7a860c3f90dea1caa85fc7f50f013ea62f38fa8a17b42d421d46858bb2209434250bb890218fa3e1c8430f8542e605d805b06b942de82586f10c81420e2579082a16b174431f50b389ba138c34f50b18a5a04b2857c5270aad42b63b880929f4b117c7d250ab89f2041a854c03308c60994853c2110875429601c90a38bd6089a850c5eb0c7d427e1578a1ca13b0fd4825509b8fd61da404950998d7e1c4a84bc4910bd218fa04ec03d053a027284ac6f70729424e2398082a1233cb4055478d8f1a1de4055508f8b8615ca846c28f20ad422e3018456a113111422184dd0d86178434f4f4d896e3d32843d07b0875421608d80869ecf124c7b35083808a3d3a2f1c2010bc5420623d8522a06b17d42738454a053149c3fb4fed8a5a04aa7e3c01704ed3ee626985569f4f00ac0494fa38966180c3314f91808a02aa2f1c5e31eff17fc2e74f63819a0b3c25d80be9e5301147a34f15896a017c06042418c0a090277dc2b51e6521b60c5883710d3001c055486788de116a431c60308b5218625a805f0175217602287671e5a3d1a42bc4b10a663e8a3d6c02b0f5921560458fb88ea700cc3a948538d4e3e42428c4b7205121263688fa6906f023c7e348358d9e3c52419c4b11ec517f636785fc8bf31b3c2fc45fb8d9e17ea21cc429087110f6214843c887f10a421f443b885210ea275c6d109d51b7e3688f288d971b2c36f46e18d961b82276c6d109d91c76366871c88ab10ac22a4127811e049a096c08f025904ae047812a889b10ac22644538856114a228c42b08a104a60478128815f02340574321861a0c82191c30d06450c9e18683268153023405440b1811a02c2055c08d0155113e215844e8127022c04940978116025a04cc08b013120ae4158f7e905f12ec81a482b893a3bea3eec4b31fd91ebe3ee87ae8f0f1f743c3477d90ba1df2403c85d10691f6e42e88068eab1f6c3aa477b8fb61dea23fc86308fd004643180108f3b218c3ce4817905e205a405c82f10151fc641787f08f1f20bc3c7482590a220da3fac86710a5039e43380e68fe7219c41947cf90ce1f3a3d5c8670f551e4643487908fdb20ac43647d990561f623a8c8570ea11f2642b87ec8f8b21843e2474d90c21d323e3c86110491a1642a86848c672124319447f8fea11fa3e2c7f308fd0d063e483408f871f1c1a0477d8f8a0d023a7c7c30681039e3be80e680231d3c00847558eaa00423a8c75100211d363a680109e6712a40468f32807700ec2224be38daa2f8a7b2c6d51ec91176217845c88af10bc22b4f17885e3c5a395c6d50e551c9636a872489a310c42684443885a110a394c6d50e5103be18d80ee865f0c54197460d8dae183222cc42f08b1173e21985ce888310b42204447885a111a222c42d08893cd62598f3489f71b6427d50558976415250ec29514393c862168f20a0ff134c2b7484b80be12d47a14829909620a2139c02104e604f283ec28b143941ee3f0875ea0f30a2c1134f9584461b147ca50158b86405283bc4b309193ef629b8fbca02b123c80a507589623e8a2f6c5e10bda1a7a839c48f085a137c223507185160b0c50e45bf897214cc2df8fe6a0df12ec836c2cf0cc53fe625d8ff8a0d7)) (q (ReplayFast.packedGroup 6 0x48a295bc04902fa02aa8e3d1c700d941060099040a56b129c9465079807241e2959c19f1e314ac6296817902554abe37f83b29ffb10647fe52ad892e058482d40a982f2073c3cb87950f163cb405780a908fa04a60038128832b03a40ca8138a557017c431528f85524a3a954c5f10bca1a7a953c3c304494a9625c80baa3af12748eb52a3890a18fa950c30f07d21f2a94fc183074d06060c08f90a05b0e2c13c438f8a860e3c816529389524a4a824c29520911a163188684a53b12548f18cad09194a6e2f5919f89320aac31f5119809a3cb43f491191e8d3f1e06382c3233e3f1c050519f8902467a94cc28f0932028485bc01704ee09ec16090b6a52f126415680a2a43314b40a38128a06f00bc2338438a01740dc8059218a52b00cc21c4a3388ea137c51951978a4e1f1c79685ad22ae060c0219196a5271fa4796804d242202ac273922aa523011490682111fed4a3e0ff838b04f54a360238450a0ff050483f527ba4f637ca945c5eb0c794a260a890ad8ab242b4411528781da1342942c42f08d620ca941cfbb01254a0678c835d24ff10541805225a44a025a93dc49d1bd6128c691805f093e462c93d527da322379293dcdf1094237f219ac3630221045607d86de821f045419a810ea2b301848ac51d182c2474293cc86d0ecd49de29984b10b35406e17f901aa103046c840527588ce011425187670ed63cb43b08f47015601bc92880f307d608c4939c36b1eed047608e806ca4e3011c231806ca4df457c0e7526d849a1b8642f86e0a4d7130c26c526987e206dc1a48420a4cf01142518f910ee64942932c14323fd498e02f84b508b1422e259908aa4c30de421043b78422084c1db502da05a04f292fc4670981497600991649f5b0de47d68420a4b70bf421152598952484292bc4a3098149560c58f9094730a1c04c4a33891e1102518c49702ce028a516c3ff0e5128ae24b816b014928a64c284bf130501060208446874f01148e3806e87370e6c51c8a2d073228ca1cdc39b14620e84515439b87360e9c5145253805e421c92847af8f5e211a928c467005e01b2927c033012949362518f468bc317842ff913090db1e2479684ad10d9492e2ef8fbca4931b64369851ca29b00cc8a65247863208147de5245808a02a2921c3fb07ee09f2920c4e11f7948fe25180ae8d971a9c365523d80663f0421c523b891248e636b86d50cbd48de0169235808a01ba919c485014a005c13d523180c2116a3a9c4290ea53efe7df8f329e573cb47994837a2563cac41b522f8ece0252848c04521221d9a916c15b241148ae0bb859ca453017c419522790d204a2912cf550aad488e13d827707ea0b4c1ae52218a4e127c23f521f8ed61da43f187fb0872130426985a70ae1487602684508aef483480045718ae212142bb521b8066472290cc081010608e408c5185806e461290bc7190b19485600a809ea4270b0c20c8304a4230134227520f853609ea906c02b008a3ca40558ff700da0fac07982e304621eb2905c46123754826242838b240f04f4902c02104f5480e023844ea403052c8ffc033012547f629c848ca30b12648c251fb897640da8fcc3271ef2044a8fbc6ed23eb164c7b246ef8dde12328f9c47300b2218a8f8c461098147be35386e0a3db0fb482551eb83ce0f2c21051e980be12d405e51e78d821bc4825834507ea287419651e5825e0e527d8cfb10b11407637687268f57149c80e4289849a0a243d587a4a3c714cc25b848ca3c316a42938588a3bb130412280f523b90a7614e80a4a36f05448db91baa3bf1bec32051dd8b5216d48ed4f59807a3d628edc673109a476642088130bf61a0c2755199808e149c8cc51cf8f4e1eea2ecc24d239e17628ebc047005e10a43af87eb0ff601b422784c1021616c40e4809310aa1dac40887e30d5e10ea8eac0cd034207da8e9c15d23a314e42b751cf8fe61e928e6d1cb1fa246ea8e5c02b23930544049411d8e9e130208bc11d022e0d728e3d0910eb947163698624a3871d443b551c18972068405d51bfa1221fe2401c77b100546f63fc8f2d1f2146ee2db84c08e9f1d9440140e78022039c3a751b98f921ff28dbcfd1012546d6296847e8f633cb43d851b3895a060c0574f539ea610ea8d8c01b010946be29f81baa35b00bc25484631f223efc21d47e588761f943f387a10eca0864004806ea3571bec32151a98de2412a79dcf3b04313c862f484751e41434624c90d0a34f3d4c10c519f818e467a8d2c2430605467e147919ea3471d9403751a1835e02ea8cfc2c3017a007413b519d809a12a4055519b89f211628ccc52b0a5200bc231844f00da03d48cc43858f9a0e128ccc4390876113c22884d70b8e3cf223cc47b010d00ee23c803aa017402c1fd9036a32f162c2738458a32b0ad4057519384ce08a28c8c059085e11c44194f4f895e3d3a365c3650d95463e2378862a31b017c8c5c42f08de20ca1fcc6f507f21c928c4c13f22c616928b0c1830b5a45828c3d0af22ae1dec411518581a2460e14780a0892700fc24984df08ea110a8c0c5ff21c945fe2de856c9f17125431f411f84b63e2a08cc11f02320d72065c0cb0586433a8bec5331fc145ee25587c4a2f310dc489517785b60b741ae50f383fe43ca8bac1af03620d72857c5ad215d45ce3af87691f4d45c63b88094a2df) (ReplayFast.packedGroup 6 0x29cc23391cc843709e49a8902d26460e3454085d113ca0c04121821b152e2d8210dc311061a00cc53f821b168a2ca43d081430ede024a4f2c645061a0efc1de83b90e4a19044ef849513c92a5e5418b31164e119c0a1914c9503191431e8be3152d29fe188830d0066086c42587a108ce1dbc54092c114fd2a5e186863f0c7a12541e183c713be279654b8b2526722d224efc9e50ca2277a54bc15102862cb2425c311061a3d4a0d7c2c304ee00749a88313062200cc214808b035e3fe44258303152e2f145da824308ce011c1328b2f8e9a1d720d7d071019a06bc5978b6f169a2e445e7c14f26992cbe1618277003a09e44178f231e4a06ac3e041af85860c2c81681af165e4ce49a08bce835f0b0c99182770406007413c84bb247220bc7919281035e1f029a9c61306013d4e7a9821aa6a308740658ae29faf10ec7eb9316a69f0b0c3208279077e0c129a6c03301261dbc3ec830f061a0a1c58b83b50ba24d2e37d863ca34f00d48d352bf838a4afa8fcc36323f1422623a9088a2cf051c8b352f38d664bca94fc4ad253d47f624b91fca4171274905525388ce494a99fc29f21253fbe0168feea42312a490852b1828e4ac28f5c36f23d5214e1868852a6470a64991401b818a006a90ec4a92439479e1e191e6a3df0d948f751558a764552153c497054d4b7e1e692dea677035420c8308a6670cbc11253278a7241da84fcfd70875424e24a90a0962f00cc143933301292c26258842f22f929ee2e1856e843b0874585475187de0b7a10ed093213e29ec3a88b0900b24cec5898495043a2bec01c8091014e2c5c22f930d04ce036c0414b17a1262bd499d8b13213e29ec3a88b09264e1fec9809191162d4c9e24a80330ed21f848ff8439029e050c2698b0515e643e63889326a127427c53d87511612016410e8afb007243e457f825f01aa424a87ccb0b21f24ba63368b18a26b1c4432150f9a13e29ec99f8751806610a40468313062201343a88777043a43e457d421da6762c4c24a803326962c14143913515fe0a44974828700660c4418690b5043944d69a58b05050e4cec589849500660c3c188830d226a1dbc3d087d9043a174431d86fb07630ec42058b1ca6974cec5899349892a1c4414c8640a6671dbc3d09332a13f4cec5898033085202341898311008a1d343b3900104fe427c57d82872691427e9a58aff085200cc0468313062201143a88777213e41f458c509f808a427a9a5c429006602341898311008a1d343b3900104fe4cec589828526932c149a0c495259d4cf6293858a8caf195c2c6533ba6764cf48c88b0b26822c5a902c38b240a04da9a0c08d26822c6425793490a4e16a4336864915fe41a457a921b03061d9c3e3858ca693149c21487f70ee2486c3368af520d22bfa9a3c6510b194d163258f46a67b2c2c99e8b08a68716ac90b532d850a4cb29a0cb0b267a4cec99fd1f3161120ce2178832a67b128c0198429011a0c4c188804d08c21d348e187df0ff210e42a784c0a6772c2c53d84a3006610a40468313062201143a691c30fbe1fe481b854f24bd4ce60a592011f7642c299bc2c5205942c6189830f2161470e18983110066470c8ff4f9b9f36197a99ac7df08754cce188830d0062087283fd29520fe47fa998c42910a9168e01f85a29fdf0c441868feea65f0c441868031042d4cb6187830d029e4cb22f6c5370bd94cb620483aea657011c9285329893a1194946517f8a6645fa993c53902c615d2992c1990a7e056c09c5323871209e2990c11901094c7e258848ca63b04e424480baa6370abc7945065808a419298cc4950add157e2af848ca62f127c2d484c0a62b13d4237908aa627017c8c75301893e4c02988c04522ad43f635d90fca61f149c2ac530d853e4282811c431204546ae8d58558a57b4af4799530ba2321d728d2c2af23493cd679a9056a61310ac29384a50f894c1e84c8440946717a4519530589a611ae248846b22b9465e2569196a18b124486251bd894646f48dd53038fbe1f9c79687651e8e0b9c03751d1892e474284ac1352129469e8d3843aa60316c4260521188c6484297fc4f50a354bf625191baa5f712b405551a3a3461f9a8bdc52722f54be627b859ca5ef1974246507d858a41f2976c6b10649329e358839d25d932966528ca6a5eb160408a52f38a9e49aa978c6c71fb94bbe11a864f1f5d4bb610a8322a5d73da443252e98f421dbc04a52e7909e19ca972c06904a14b8e118824ca5c31ab419252df86de0cb6360832c9f971ba47e552dd87fa1ca296dc4a3212342447d352d98aea1744269843ea2e700ac022917300dd4b5e2e8914ca5ab0fc421052d386ea1aec196511989524462968c099076a1f5e3eb876ca59f1c443205019910a009a7e7c37b1f9d006e0cb81592032027c00d848101754b3611f82de905b1dec416437d86fa0d72965c3cf084547ee16c91faa59305e40a180af0eea1da43c580930006049a153c16b054d4b1e0b080a4a58b00c489a52c38e1e1a7a960c14301254afe03481c714a54af61579020a4ab12b492a42a7807a0a9c05252af88164aba95dc37d04dd116625a805f10c211640bb84e70b150cae1b9832aa57313d493b518989ea14fc00d918884eb0e4413a5039a0721562939cf2904620114055802b00da03cc1f592729f8f0a3c7e35229885e))) (q (q (ReplayFast.packedGroup 6 0x1ff43b48f2d0ec23e9c7c881c1229d29ce5398ef508c63192539c46108ce31721cac2cf04fa20bc14686f507290f765d58463151d01760668a73059617040d092af2382017425c83dc94df0db493643dd822e29bc20d91d487b30f743df83d8a6d312b43e25367858a0a341805365803a005c0405363878609ea83cc25f20f11eb63d68092a38f01148e353618daa19829afc6e522b14a463f087f90ffa10ec7968761252148363af877524194d762e193209fdf3fbc422535b82aa37ea89ec46f22794d668009053229d447e2e8911e8f5b12bc02287670ed63cb43b080ab1e8e1eb40365357858a0c029aacb2d027d4d468348bf88bdf17bc3608224a69f05dc0f947ad81e60fac15b87aca69b12cc3018f56a0ff1da43f0907e9f4313847d0533985b2445a5d8cb3917614c3e2d6930ea65f05546e74c2582ba3092996c46304c93fa606f8fe8a50740f478a50d982864a0c86c532796c62d9408f516d8a7204fa86cc14322d92bce8c88af2a1731fec3fe90d921714c860b48570a63b0dbc1ae52e9862e0c6413e4f3180723cc2960c6e50a41006e960801aa5bf196c31252d189ce05dc99e52c180260054062819702b24c72959c5d10c494abe36c86d50b3d4a0642292418eae0442919c8190f0e0442342c047005e1a14037500ba4d6402c41a4867896a219a857c6e506b91a169018451265603d4857462f8c5e1a127f5c4b91fd5479632d859ea38b1b1419751a1a5e20cbc3608570a2831b4c290513588521fa48cc87c49e7b135c26a8f3ca227205c275445988de116287fc3f30e5143a61578660a1cf13c434f50b9808e127401787fb0ff21ff43f087e90ec240dc21d928d21d201ba857c6df1f0620d2366c6cd0da2163a84ed2a11031080610085cea10b05dc0954ff3807a0a4c7f950178b8e439c2fd47f58fea20fc41a500b90162112333c4bb0daa1b5c16c866681d303a40134e0780a6381a131c40f14a50956131825506b93fbe40b86de9fb311ec9904b39896a2ce27bac22d16c10a5e24b816b052e45027b1c497258d090610182409eab103c2d981ce9ea7096c302862a845b095c1164f0f88ce303a2c5c17b0a62162a739c2970716057c9049233202e0292612c539027519ee047867a979f0fc420e4bc580a6030c01b900a977f125c993470f976a15bc3878fbc976b15cc92085709723053c0e74b8f8b722e3620681ce9703053c6d04b6f859602fc1f883048f0b1e147ba8d9096cf08947ce830896c3005487f4b599eaa02625a9c05b23412d26296814b0ab12d16242864096731b5c36c805f08b90b1e14f85eb04c2277c1128315058d2cc66d181551b352c9e72981551cdd067e06682cb033e02e2592c5a90b6a31ba589c4191bad0b1e06690bb16260b1c1658a6f083609a41844b13819a02f405f830300b64aca582c2a3162d2bee72186691c892bd66128669184d2bce73b85af1ce52b8e2d485b51ce92a7636b845c950f0a8c9a04a83892a444a540c151215d219624a863a8faf12043204791894e480a380d09f26011a0624f867b8a621f121dac52d0a4e38d21d8c53102f604aa1d7c2c304f10cee2ac855d08fa10dc2604339858640b210ec31b062e04f20d7c4a124f5064e2d885bb1e1d049e10e8ae316c22d9c58581af04fe00cc04a876f0fb2049c09686fb061e0c341d8412d8cde375a093c1af04fe00cc04a83130ece1e243b787d90f421f5c24a8547043a0cec34083390cf60c3c1868a81037e2a0c58283b5075e102c38088650f222a1c0938295164e0bbc9974127825a049c2988192950f05745a94a8395021f5c24a8141150605245a98af295072a043eb84951fb206bc13f8033012a1dbc3d08b8f052a127c5ac921f1fde4cbc22f8a87048603248424a81835e09fc01980950ede1f6457a8b0493cb16ec6eb47d796ce1f5c5b089e5177e373c54186ff179127965898b25035e0a54589827f006602543b787a1160a2a0c37f89e5153a3fbc57d49e5832e401425d92e88faf2d9c5b089e5168a1f5c6e749e585c22a044f281af04fe00cc04a87690ff61dbc3ec87a1052a2cc47f78b4916722a1a5a4c1af04fe00cc04a876f0fb20c3c5a44b399672482c5c491f30cda2e425b3caff052206ba5b0c299035d2d4e29c908e8faf00cc3eb4b49a65a4abc5a94b3196b24cb459849e582aa279459c4b2d8a863d8a594c27b213a09da57ad32d15e92c9699c8af2962f125489a4a97890a190a541c30f061a00cc142815525a12a060198b8d17022d243ebc285265a1f5c04a41af961606bc57f866f163906be0d7821d15c529fe279869e94e712e40d080be94e312043214a6f9fbe42e24efc6d723890c2e1b792d48437180c83741af858609dc00e8279035e02e405e8303060a0fc42408269269e190437891ed032e10820d7c1af20e20b0c9a880cd04360c2c5418b6116622d6423384a1029e47348a68b67109717447c5430b858609dc00e9071035e033410d827910960c2c18089df0ba22c5c58249df8c8a0c3431f863d0902125437892df018247b48f281ab2182277c4f28b3902aa2d224f2c14f02a22e32425cb45179e373a185c243058641c40d780cd04364d44019830b0ba22c5c4258467150d0c2e0d784a1058641c4066821b04ee007413c9351061618fc31e8481092a1bc406083f7072a069478c8a6f14e2) (ReplayFast.packedGroup 6 0x84450f47ad892a4cfc42a81af00661eb49d549e593ca4c042dd8dff232237b24f2cda71b3e19a48f98af28f5b125488185d1006610ec3f187fd229a2a1c3d6925713060a1c4f28d9a930736ac0a78d96866f0a7c19b47ad9b9e0a1c6d841af82461eb48348d1d1a22347c4c185b704fe3f540d7849d23e6346a572c5bb14fb12748f849839a3a344468f85b702a2486c9cb914c8f5b00cc9c885d108761f9c3b887ac90ab41a409147ad80663ddc04a433f82a23742091c33f18221eb419f8033024602543b587e3087617443b087671e5a049c0489359246a2c3c8818495160e213c0df80d713051eb668e833f8246049c17087ad272600cc04a87690ff60cfc92b47ad8246049c9c987ac867f0cfc97f8c128f5b00cc04a87690ff62fbc68f8d2515ca4c5c2da86691a423e7c9a78d228d9305049048784866f09842f58b672515048e79a827f024e00cc04882e10246035c19b8c11161e1b246e78b81050e45cc53e87ad04864df493d46c9950e37bc5838854866f049c19b910d1e8a128c364937b15f22cc453e510d894609fc019849527464e5219bca87066e3d16602937b18250cde54383970946049c170833724ae1b249bd8b158b6a369a364c4a3162a368c9cd8a7c8247049c364812318222c3c6f78b0714fa21549974b07895212bc256927b1bca4c546f84855808a2c3c13f812710aa29f6019920c90ab00cc0a0814b1b1e48149048177220644340554123824e00cc214808b0946048c5838a7d1816304c1438155180e2154049914d20fa135426b87670ed2305c3fd862f248a495a583c4a3024e3d1492b9291037e00cc7d3914d0eda49d44108b07162a4ebc590529184fe00cc948828702aa05246d98d9104c2412494583930bde1c4a948c1411ba216d42a78b1327313d1601987fb25221da45838b1502aa024a091c12318263d143fd925725ff16d460c4f4584fe00cc3b487e10126480421d814118060cf62e892090c7d048e019841904fe0cf40a08f45087617441cb84a3024e022c17083370246440a19ec4a322e63e9c121876706023cb498d4123a4ae1064251827f02823d1490484390a9e37ec6c88669024637e483e8db2866f00cc3fd87fd25221f843b08337067a10ec91a828984220a22364c495150e4bfc24a86c9272b302c143930d180d1b2613f80450946170c24a81bf024e00cc9d091030282174421d92530fbe1f9c7a293951e5a1d9417c923525d2213c36490e2a7333d1421c529180664a443fd52ff9b9e0a1c9868db0965f125431e8b45165e15ca79ac12717de34747bb8d1f25fe3cd468b534fa62a346a97fcae50852022c14381551a263e9c42a914d20fa1d9c3b484d509ae348c0d787fb0c5e1304922c5490f893cd67bb8d1f15ca09fc093803321723e7c68d846f1e6a06bc92f87fb0ed21f8404992010876050468785d12412440a7cfc49d1f3e497a85cc5b51a493e7e24e803301161fec3fc87fd0ed21f843b090a9217210ec21c91350d5e13543174f77892a2a1c68b8287261a344a7a2c0450fbe1f9c3f18f2d0eca1ff49a74e5fa0ce2ca2610c6551e7a14ac3e24a3da32211c42e28a3c964b0a8c9694983964a0a4401990010ed61f8c21d85d10ec248d4121876d10421d9c7969359234a18f44c1830308fa12a437d846f055e397c777924502a24e62592c12705c24ea419f8f4518424dec62b433f80664dc419f484f86d6011479480ab04623dda3c1c46f25fd19f65928c670b5e31aa19fd23d006602543b587e308761abc3b087671e5a128c7ea842901164d6491a93a51e520dac19f867d02221e0c3c0884f1f3e13642da85490ce6192c3e253b58522190299dc26b05464cea9d9c2a30c7d4ec62d78fd496b300cc0aa8b590f553d162378f44a75f16d437f833a8f571bfc3d552ff8b824bfa342c49d26521a143239134a75b16ec7ea4d2b82f634aa9d5c0950ed61f8c3aa5393806602543b587e3272610ea6bfc4a11afd418e2e89062a75300cc04a876b0fc610ec3b487fb0ece1fa4796923d273a495a9d3cf2d0fd24e729d2d00100664dc493a4f7781e60fac7bb480589b2201408853a3a72a1d529bfc6ff0ab94b5e91c937e965f050496b4755887608262e89102824701142148b2f08761f7c3f38f2d0eca02ac91a812304121d52597c211041a2cba9d0d2d722054e7e2e88700a73b4ddc9c3532385824c8a906d14d012645cc3b4821124194d2e9a5833aa737128c01991d524be471e0e181c9238d4e660e38558a72f17443b687690c7a20843fd86fb06754e563ef87e71e5a1d948d253938ba24e4624a9102a69f453c2519257015604242d3934ea34b48d48d28f28a71f011491a84a3234a3d1a9c6c2af04860c029c5c75d04c9485e25785310316485a597c045074e01bc0918b2ea713060c8ce50e98bea43a29c3d21d24b2467479982351f5e4e167c192f4a6ff0d749bf830727070fcc3324b819702373a574cae91e662d7a9bfc2c926fd4e0636b86d30c554dfe166835ca6fb0b14181537ba5fa4de67e8921aa6ef3ccc327921c988b053c0a88c44a6eb3c64181516f9e3245ba9b9c0f510214c7618a931ca21b44343ba5371812a1da43fd87671e5a128c9ac8f91038e495a9b7c2c50cc94db682b801d1e454dae1618f14872b0e5482b526d86f61082886c7e12219475625187fb0ff2)) (q (ReplayFast.packedGroup 6 0x21ac4b049ed82b241724f1c467213e497a4cfc29f04c217ac112499788de265a4b0c9611601265e301862a931f059494b421d82ba08724bcc49523c525863378b1e86330c6418a85eb2325109e24884268f6311d48274639892217a423a8444884f17a42368444876f0abc974417386320c5c8874073a34a01ca098c4bb1e46403405f412d8066453404a8141243d039601792c280ef12442f4863a80e727bc0968af71fa201cc0a78aa680e727bc57b840906320c5c13e82e1069a0d0c20e8fd100e6436406d82d913de19bc3368bd080e704c403b89ef15ee102418c831704fa0abc8b6904905c20d341a1841d238e1a6c1a786fb0c6a05cc16c860d01ca025c3b787b50fb20bc4336824315322dc41db8627122601cc4cf40e59fa203920b9cfd113de0b8418a80db131e267c0b9809715662a8c1098f330f620bc20b9c76f0ece1ed43ec8f2d05e20edc574413180ee27bc57b840906320c5c13e82af22da4124170834d068610748e38fd1062a2b1c5af814f012e1dbc3da82f10cda090c5db82d901b643644bc8635133d01de4f78af7081245b418c831704fa0b841a68343083a3f449078131016a05cc213807702da2a340ba4077862e0c5403b89e2884f0c5c18d8141029e051409b8aaa82e73f444f782e1069a0d0c20e916d15ee1024907813101be0c6418b827d016a10bc02f8ff100ea12d416c9049063618d431c848d23aa04dc0b9814f028a32320b9c317062a278c21389ed0cda084c5b84131896a10bc18b831521b2263c4cb88610c720e7c24689610ac204c40b9520f885e45b418c831704fa0d341a1841d069e0c5406d82df21b2263c4cb84b30c720e7c246896123ab15840ba51c784fe45b28d2c29922d9387615485eb1c39270623393a492e3270404d8970a2db0c6418b827aa1b30c5c18a898f132e0e844d14a99953209245b84fd186320c5c907497992f2084c4c74ad59e5e47fa38ec0910946019c015846501ae475438e84c1238e3e9a546c317063645b24f7cb0110d70c6418b8813852209ea38ec02b09461d9c3b58f2d0ec24692375c46702451a063b487e10eca42a233dc4671519162e7e8925e81cb2b543348adc801f14c40bd85b1093e00ac34090d90286003c07280e31f4e1d9c3b687690f121f1c33d87990ff60ec42c5858d0dd6073c98083e10e6e1c74232886b102613b24f3c5c50a35258e0b0821c80ef27bc1d089e680e701cc03b8ff092c30c5c18a896312c20e644b25395855a3f8a10ec53904394e4e2f38a82a6f3050c715534f868e0d4421041cd8f2a073299ec1cd267a1f1c3ca4fcd9e1216b4782425d89e609722bdc02b0116119402384a708563f3404a87670ed61da43f487610ff64ca43c8806d0982191c07a836b0af61f12925c5e724954cbe3348d06a63719a47735291805e118c04a876923ad260e7e3898284bb03b412e51a186e646828d7cf9d060127660769154930741c48d789d91b6232440658d97180e2bcc019846123ae36cc3b487e11f4e10ec4c185d1160927668d7843513b24a4497fc66919454b0e02384610ff61fe43fe87e10fd21d8421d932900de17442fa82430c494a468d7927d2522032c961828715e6304c5438c0aa5874a4401a8af308c20254334876b0fc610ec2e880cb272231aa948caf30116118401a842b008e475c3b487e1012a42a481b843b0eba1d842ea820d0fd21ff43a68791260203e607c881090cb1744432527d8cd2369a919c27f212d15ee263857b0bdb48cc27545358a6a17b2922c4750bd2189a90cc0c105ee02ea8d7d0c9235d48361c183aea2fb12e48be5209892217a49d951f189a64576248847522b946be6d6910d13b144d65438e4ea21b19a46f1504d8cd2314a4eccfc713b13e5624c91829eef05ec2c649d99bb63e547bb8da113b2326c1518463094e049c50f91ff229a1d9c3b5876d0ba22c3c6f787e90ec21f8c410863d233237d437d904c93b305d464d8dcf006a129c0458b81024e0a1c04a87670ed62c3c6f782c305221d843f189d90c9644d27cacddb1eee2a1c24a8c9b08c62e049d04f778196304219cc2a306713dce146902c9e8b0db41264f359f8e32fa1d7c291075d37460a48da28d0314c40bd8143011612ac86c8093001e1d9c3e386810c9216326d1c0311471236e148830291ab235410988da9b13325c65ec0311b592d4e25c8b5296cf0b0c8764b158b6e16a465e4b079b1205240aa8d9095f300cc3f086c887b73dc41ed4af3a6f2482a384c7092585064e2db8192947b16e47804a1f82a237ba348c6911ee527968d7813c84bf097c01c81ff1f2a41e212ec4db09a1094e12e825306b909d6160827490d305e4434921890ab0ef409f47ad8cd2375a364c43b035f174431e4123824606bc42a87ad00661b2404a876b0fc610ec2e887670fd209ac4f28def1b4211ec3138df50bea16e490e8de5052228f24f2c033012a1da43fd93a913ca495a364c27f04d61b246f78da102a2486c8a687670eda17443f488210c7a11ec37d8627261e17d46f8921d24f91b2685286c9143e4dec6d982871ba1287e6cb82871b351b2601986c90ba210ec3f187fd24ae287c9bd85bb1bf5287e58a8da28d9309fc13580330c7a287c9bd8dfb0b76495c88187fb0ed21b240494a1f9b46365c6d385b524ae11ec3fd862d0fc21b9421d87bf042a) (ReplayFast.packedGroup 6 0x11bc30641e1857e080c13e41d79ad2048c645404183c2010412f82e105164bc41b9831506560cbc7ce82070d0e1a8435d86890a26048420981e903ae141408b8253045e0db435186a5140e27244fe89db140227a437492f50746153497587028d4b29bc4e789d7139a27541d1873d1bad1a8e4fa89f713a627e439e86a28d130dcc19786c520f20caa0f0c68904be07840b886a502da0cac24b807b1eb11a961b98f748d13097c1b986890d490db610382e105e60db2344c373065e1aec3448f9d0082097c14581ed0826075c0f0902b0e4e14144e28a031bfd0276343832e808302741b991c500811b86241848b0add08fe0a38d28813b0984195404184be010428b86248083010412f8373047e0c0c0f4807b024101060a082fd0dc207b404e91a10516097c22f82fd05e61b8420981d70082088658389ff192901060a092f1184a04ec8158489090a32b419580bf013a1994110804112be2794651495f824627ec6e5409d813a0caa370c25f06e61a9623d812086db256c4b3895f12da08c47a2836d0d4a1b8265bccbf130632da12fc25f065538167028dce84bf3f7435d935906e607a417e825f02414d66130862d0c56088411f8302a3db17ac3164a0394061cfc3968a049407281c3a18a02826f0fc409b423f87de1b5c11f931c826f04dc0d94f7583c204824ffcb07191a053464e49fb82aa37724f2cca10cd2326a09bc9e5026d271e012827c935b154c2a8892c85170a2c195485f80564d6236ec5530aa226b2351cf450d46217c36e428b87da0a2c93049c5938a271c4fd85871409271e2c1858113fd27164e389c50afe272a4d7c6f123d90a2e0f081d703d207b41f68f750516410a4b4c96f12d215344b3496f92de26bc2a789b2901f0db44074f7587da0dcc19786870d8a0c547ba93faa7fb193c80b53fb83ae07841b9832f0d8a1a248f68f9d152e04e2939c76b0ec21d9c7969272a7c7052c9f14479823611e20e6c17910da0732956d2ad10454d1e0c18527094616dc3ba8827268e02ba963c7e121794b060b09146a457023479687c50156149491542278556089a88ec033223a455a2f6c6472519047624e802f08c6011c53e811d0ff61fe43fe87e10fd21d8421c920300de135407a836b0bd917c67cd901c8bcb0a5482481ff0c7e19042f885e51cbe1bc4811869f0a8212327dbc02f1f6e400287bc04d095243da846c497054a4b1c00b908ca0ab045c960437d806e030c05040ff83064652040c4bb00a641540408083158e03fc1be53f9821214829fbc4a30fbe1f8c79687e90ffa467492c858109814fd63e08660a7e70b1413c421f843e3e3a9f8c141228d3d7611c82de85773d7415d5277897612320dcc5bd0a6613d4419907524ee01840dc406b805a01aa9f7c6f716514fb62ca81b6a7d7112c62d435186a20d1413753e983160e9a9f3d29b1c8921a6251886925f94f8e019871d0b1f4cc48a687690b1e4f8a9f2d19d100629f29f1c7fb14f9426e015909b24394f8625b910aa7bf0f0c32153dd9f364a729edc14310da1d9c93253d9808e04729ebc371043e1efa9d3c6010b9d163e9d387668a5f1f2c3e2858f103214bc27653d589c245fa791c4851e454f4e010813ea113015c08c4f23885a14f484442dd85ba3c8a93cc71d029649e27c7c37106591b2e10f92d28d4f1a9c7c786caa7a34c044019156a79f00fc14d91471eb64f360b380dc9e9300b41248f48a79706fc4c1536d85b24db2120c2d30481481614c920495c716dc57151fd803e47f218cc039063109762a0825c997b00cc65e486780be219a9e4c29f251502b625480aca3af2bcc8eb53c78eea4f163b492c4a7873e348ff53c180264a129dfcf2d0fd24e1a9dec179237f128c02291bf24bd4eee2c08dd2a1ef199432f82af0bea43da9dcc5d1048644f29dbc4ad011a3cb43e2800b22ad4ece23093a888ef11dc82748698ff621a43fc53af806e451a9d5c02d049201ba9c9c5df27254e9601f8426a523040c94853a382ce404a91bc249246d4dd67fc805b059e2dbc9ba50a7805e1d843f190a724694dc601593709e7700b479d92348fbb1f740098426823b1274232811ca743197c7cd8caca333118c98547f7885600bc231843908763d2c8cc84d509ae18bc3fb539b881e375a8cac4af23294e662118a52a66f118494a428d851a4cda7efc31506e23f7a9cbce111d6a062c6a6531f87ea09ea97dc2f506ee449a1ecc34508220fd41ec52c3893244fa516c06f109e453a4bac5b30e3225d451689b4a30f2a040a8918710460004956c7712391487e06192aca27f056489f511589a64452907c82d0b1147565a28572a38f0f140ba51938a7e10bc98f5165855a28aa434c78b1e5a21a2887c7750fd64dda86cc19920b14036050801716513fc60a58fa697a300ac04c4bb782f246725b8c0cb0245093e19191cf049d1fd636785c70fe92d7e5af828505063a0a5afcead050e39e2535c7d70cc9296e5af8a5b14aa1cdc535439b85020e6a52dc7350e92296a5afc7450e861cbc52c40ff81fa03fc05d4ae986fe4562131c4230b76098a563c0bd07f602ea559c03922ca021238ec14b0125133601584650e3a09fc9b8410388ca12748e640ef899a040c077429d807a0a72555c04525f52a9e1f98aa387da1be254cc05f096a116a546c165227527be2518f2892c3)))) (q (q (q (ReplayFast.packedGroup 6 0xa241718a4b07960ee44f98a4f03920f9c53087d10a1614043ed8a5d14be1aac2a9926a85c71ab410782e306450c861b583cd1496083c19082e3a39e0b8a144ca2306f6055c4b68a45046228fc1758041137a0dac0e183250512298a1d6c3b9149d0c961bd815712da2914371860f14ca198432793c91c8650541988a4a862f1e3c21041c3872e15341bd839702ae10841f68a4f073a4b8451f415786f61b8c36989ab03c607bc0ab81c3072e0c94527831707da1bc420f871305221254871863e864b27cc1cf83248387055c0e183259f3a292a0e1c041137a06fc4d581e313e6076450b8157075a03cc1bd830d06c604443bf87810f720c9419092ed0cea505453181c3102d0eb607983cd077e292c527836302221dfc3c087cd0f7219da0abc041137a26ac0ec8a1701e607bc53081e313e606fc1bd8a670aa20eac52583ad0ae20ee452783e9024a055a2b8c9ab03c627cc5338041137a06fc0ec8a1701e60eac2a6d0fd14950eb61cb83ad074a28fc52782fd07da107a1d5c3630d5a0eac7c0432b846a4ff20e1c41f224e0f7c52282310eb5040617a91c48083504c28a8a610a9a292c195804113e603f40808a170b3e297c2c081c30a1e29747ce854f0ae239b22a6d09d0fa6288c1b0851514c20dec28784210a0e29741cb8a5f0d660c943de880b25e649ac4f9854d07a6299a84ec7d314460d8428a8a6107de0fc41f68a45142e293c118850f0a0e4b8c52e8a5f25ea1b4484e47d38a2a29841bd850f0c3a185c2838a5d14c6299452f93850fa610929c2c3ef07e2291450b938525dd505617f82fd1446083c51f541383d226aa971c0f301f626f42838a5e940f04bc1fb8a068cef0c9433b809ca5c3496c4d54fcb86ee0bec20e48178c3a288a3e9c2ff13551e3e1f783ed04f10b8e17192e289df14cc2b9415782ae3f2a1a0c6d10682205c27741578fa61e3c0ab5169a2d203027bcc36325c128ae2a98d909157224481288a3115e0d8c5158f7925c1228645088a3042622aa79fc1e91e7d4a8607992a090b321648f74fc986de0f2420f4bcf9f922f3a64ac15319294dfe01882870129439e29384a3011a16dc9a392210c961924057882d0b1919e6291851b0dc6439a2eec5b926fd09061208fd88bb7176c33c85dca8230d8c3e151418db245027dec495097648e48118fbd24ed503ea049276a81b0aa458b535d89be4d72717c6691b9110fe269843e8e1f1c44384857308661224a064709976a1c3c26d8708952f38942318e2e88af1b6436b84568a6b14d454b540d85323f84a048b16a8170d241a281baa81312249c95407804a50161f683ef04f9500e24182ad28034fec32053ff8cd234f2350d3fb05521a82353c3650d4d4fee383870d20451f9601787e485a3080c1688276a71f119c97590bca6f30a6c25d82d904ee09e400e8025018242549175375849200b43b95369818a263a9acc49d08ca46ea88fc0330e224d0431d827f223d196611a86591f5d4cce0ad9204a3fb0f143214803894602ac40192fc837306e48c584b123f94c763f387650fbe3cb49c751dfa022477c2ac530b90421ffc98b5303896e44643ef52f180b211cc04250db88ca436a975c045094600bc23393028d0b119c98b87e90d094a4e26585970a8949ce72f8640a45f126424651e78dd202728e2c377047209ba8ccc4610fbe1f8c9498b438ffa169c53e4ae795ce2ce45a147858f0a0a0c2f58d969b3729fc93147858f0a0a0c6cb478584fe0a148cc8d9b012207fc824928f0f0a05bc8e2822b007218f41df809105c2037c8eac2ed12c9471613f82851b364a3c82491e70c7946a6360832ea3431bc47c45199962e366a843c467008a429c3bb924ca0f3412450e8499227617ac1fa8a070c8508ee11d82dea0a700cc7bd4ac7958e06da7fac02f210e48d2305c0630c16116a5e2c4b917893f7614d82769f8319b480b93289ef744649174f75a33248d27b8c43b1eb3174414d863e9e8b126414d837c8ee7011491a87731e9d398625d93749cab0dac15e4d29808e4c2c0374cad8e0e1a7a646c08d26d115961f683bf0841157e2b2855e86eb0dd435d933325a50c2e1e5830a960f079404d817494df1aec1ba833086570f2c1954a2b81e6071c19a4a1f81ea130c2768f7b0225281e1e391a894071c8c3204a018e2247524ffc6fb215910fe2e8843e93fb118c09149fb854a42ea4fcc5270b5242b24fbcf2f155527d64b08b0c93af01144eb49e9818e3d6a42ec85d2001279638c85b31431276e015809520a64cb24ebcf2d249916662cc83ff020a1c9c34b84fa93ab0114251809526e249cc87749d3808a494a4e7c5b50b7239524e6c6630e4910fe0198fc1087d2726218842d090615cc27249c58df2408a4b7c4830c8125b61f782f9084925ae730937919e5259e4af8c9686e71e144b38c9c808301041b985eb1ee125a63798f5092cf323c0a38c8c92bf37740a88d9c8e7b00dc5154703806e3f8a36eca1f1b410e8e1d189688d4b37ec0a58ca28d4725ac108895c8d43120c321404180820f341e4863c870f07b4212409d87d20e1a020c041013a0dcc7af46898bd61892195c3730d760cba145cdcf18861194765409d813a0a2c7fa832a8b9b126431d4505804209f21d1c1410dba25ba1b6cdcf029a363a12fc481090a168204ec37307de027498e42538b9a) (ReplayFast.packedGroup 6 0x10b41cf8cef1bea10bc67c846103ae33046eb8dc90846102443e890b08f6037a1d2cdd7073e075c17084090846036c43e439f879637d210fc901114a0e941cf821f11e11ef60eb8da68f1f45e448643cb885a378c1e58dc900323e540638d25079637248c282a500323e5406387bd085e29cc251878f18ba00bc3e887df0fce1f8c79687650ffa3e448a781c724bd1e3e1e58dc9230a0a9400c8f95018e1ef43fb878f0fa11fde2178a73009a4f4424584870fbe1f9c3f191991e5a1d943fe8c6f233a29f40e3932a8fa30f2c6e49185054a10bc539848321791ef62178a7303ae120c6138d11005e42f40eb842f1cc6122c24393f7233239d23aac39d0742237a384c1d7085a10bc73184611cb90f2e14d866d0796075c03985e48d4344643fc45e589060094218863f0c82419c7d443cb890e1f420ebc483085e1ef43c081d7079637243aa87090bca03140678aef15e2300494d94031a96375c12482811eb21f922f2c1d715ba2b843fb85eb0d42120c24385e48fef1e040eb87bd085e1d543848c8b01922fb41e58d0119f212746e4848719a23d2c3ae87e90cda4a3499c8d0c8eab29cc0678d0108c233e2384c0a70796075c3c087bd0906121c21787090eaa1fdc56e8ae119f20364686883f137a334401a843b08721744269911921ee18ec3fc86ed14fa408c2d386b5210126f621781d70fee33e43848d0d014e0f2c3de80d915c22b741338483004a006424385eb0d4243d411490f71f0e18ea3fbc7810eaa0f2c6e487bd019e1fdc4de8db9005e120c155938e937b4a6c61a47f78fa61fdc3c080350f7a033c3aa8709079637242418c71102f0a6c9c747f78f0200d4241848722321f7c7b847558e120f2c6e481d70f021ef4243842f1dea340478580cf18ca00bc3aa8e9f04923dd23aac7810f7a075c68080cf18ca00bc2178ef5257a1dd43bb87e10ec210ec91a85d10486075c7f98d008e13023405383cb1b921e043de8483085e12bc384806726ea420c06c87750eee1dec3f087610f9219b45e58ef517923a7c3fb93a31e09089e01280190bd6089a384c3cb1b92075c3de866d18ca033c68043cb83ae1e043de8483085e034c06a80cd1a0229cc5f68c8b107e00bc3aa41d78f021ef421781d7014e0f2c06a8a7302450f2e6fa87d31b92075c3c0848b0906163c3e7814109a60f2c6eb8a7b26b50f2e3c081d70fa6163c0a08dc90f9e134c0488b1f1646120c21983cb1b2a1a942e1870887971e043de848b0906008c09c932502ee076c6ff93e523a616a41e547cf88c200cc21c923d0fbe0b94795458f88c2163c8ff41d7885e37b40eb8dc90f9e1e043de8483085e34940648a73137a3a7c5ba8b73186a205c13f9401064126f621787810f7a34940648a7303ae37240198433003e121c86e828318ca2a8454f8753093a17443368fd321ca31c47f5867c83af02443c087bd085a10bc0eb4817a49e1d4c91e89db0ece1f6e35782470fd23f023e7c78101221ef4216842f0f9e075e06a80cd14e6075a3e7c78101221ef4241842f0f9e0a543ed80c914e642d43a947dba14a03623e7c27f0642009413d85eb0906009400c93df04551ef621687bd09061f3c6e487db261a3a423edc42d0f7a1f6c6778ba90f9e27d46e4880b1bae0a1c14888769017120c15194008f7b202c40b87cf1b921ef409180191f2a328a41fc42f19f2122c24393f72332342a40bc7cf1b92007c2438f4290171f3c6e4801f090e10bc3ed8d0110163d0c091455189161542405d06914e51f6e3e78dc9090600648c147d3885e37b23e7c7cf1946006486847bd885a10bc3de87da8f9f10b421787cf1bea1f4c3edca731db6119462947d39bea1f3c216842f18321f4c6f690db1b722c7c58e8b211646378c0158483003e121c3368e0121ea18fc6fd827f1f3e27542d48d25238237fa3e9c87f085a174430f887504920bac7db85eb1d211f4691c8bd28f9f1ef423d887e8f7b006400f8fa48f773cbc800478f805e30623c0c42d1bc50e964528901074a2462354c3491f8919de1c5829927a609ea33ac38b0532481a2b8c1992055154624a8705211d1536252804d030602ac1f3d15f20650f8e0a987aa879b00bc2338fd68637477c3fd40ed863603b495443ad8a4e0eb21e5cdfb0b5e37da144cd8b1bb9070e14481c3029e054c64e43ad8b5642b219fcfa122a90c9636985188643375c1428dc8862f141409e42fb8ad24262144cb31191d070e0e1833f192a33820e1cb31196503a602a80e882af03cc1f1875a80830dec0ab8289008229141f782f30849010614481c302ae01044de837b05f6288c11882e725c20dac1e883cf07760f2453389f3149e292c7bc87b70f761f343d391e7049a285c1f889ab282a109217dc28902ae01044de837b05f6187430b8423084a298c53283bb07920fc4367823525de293c5258a17108e0d8c95042898386055c02089bd06f628fc18b82890c3a185c5318a65064629149778321107e299c3dc83cd077e292c5278363194d0c8e1f782f508490c86354823525de4ff441f82150f9e292c1f383ac851301044de8a2306d60dec0ab81c3062e28fc17589ab12da0a2452284251b9208c419083df07e20fb45338a17149e1cfc079830f07ce29843e885010efa1b4452f4289808226f4511836b06f6055c0e18317147e25b4522832114ce)) (q (ReplayFast.packedGroup 6 0x164c2eb88cd126e23bc3e887410c36249a477c42d1d6210b42178eaf08ca23ba49bc593090618ea477c8eb186d23362c984830c76179421685d70b2610041fe824300f6006400f87d10c3623340428c370e821f4e3e98926919b01ec2c984010fa210b428a8a4b139e1d044a045d785de0ff22c9c5e500f610b42c985d7062a1b0446688ef20461bb44de48ef96f2102c5c348cd804a0f549b145d787fa090c2f2807b085a1fcc2eb88c9119a23bc9fd8b77081e2cf2477cb79081e2d02466c24311d5232621688cd27f62de4545824916b9175e1fe82430fe6179403d842d0bae2324756840f1c9e23ae00c801f1edd175e2f285d700f5164e3698593062a4fec477904925a5164e36983fd0486179403d842d0fe6164c23d88ea8b270ff412187f300f61794369842d0032007c2c98515010a23ae2eb88c927f623365bb8a8904922d6a2ebc42d0bad23267568c4304923a0a3f9c025003217ac11445938d6a1b4c1fe82430bca01ec2168019003e2a9c9fd902311de1bb44ea87491206164c1cc80851d5a046c5774593885a10bc48f890307320a2a1fec5e500f623ac3f9859307f91b2e3658a668b271b4c21685930baf102c6de4593885a2b746e543fd8fe623ac466807b090610cc2178af111923c7c1fe863f0c4a188c80e93d70e8a15e44a3894d11f61d242e386b1127e175c7938593106222f449b8f690a12045449748c991921fdc03d4af1919201ec3fb88eb14cb18d42f38433004a10c442dcf6b04f51fce47588c900f6120c21888c70fe6299c3fb86d50dda18fc8b68fa88fe72324463807b085a121c21787f30fee246c31086170e6a242c32f8915122219342808ed90896243a3f9c8c911d6231c9eb88f10c6a244c35888cd086610b421786d51e3e1bb448a85c70bae1fcc42d91ef122e1ad4553902291d7232403d88eb163e1f42475c8c900f62bc446348cd919223ac463807b004a4ba413e8a65164223bc3a288cc964301ec578c741119d23be36984830866121c3789051221123ae2198025090e4ba413e8a6511d61b4c30e8b1f21ca1bc488448eb94ca009413e8a1d119201ec219843111d6245c3fb8f250f823dac8b1857915e23e3c35f874311e2243448883651e4e164c45a9007121d23ae46488eb0bca10b41748dbc91d72994012827d00f6121c472873711de3c948b186630e8a185c4754b1f8906187431d4b1d8e8a22b2577c40f1c9d23262f2802511920ddc5318aef053225ba578c483090e198c309863a95df23241bb85e5004a501c54fc41f077e0f4413d4a678906187431f48c9953e23444648a6700f6009439788cd0da650142f2842d083e2b769fd8aa792c22e6254fc8c914ce179436a83f3083e4fec1e8916c9193299c2f2807b06960d0c1a2837b27f62334211872f0e86234446485c12039299e2f2807b119e1cec396873f119a2344464837b14ce3e12530ca61119d298e8938a63083d29ee14c841e94cf07bc43a4a65804a0a6413b4a6387da09f2530c73b119927361a38f5e847308e44e64a5f8daa1bb48114a5d96be337c6698281198901fe28b807e91db23ac39d88ec8bcb01ec21684870bca2e6c91c86691745293e03d8f8925a61bb43fb48e1890610c431f88e10dda3ea24e7c9cf1dba16ec72b4a4b8916120c28785150ad92916245837b154e1082511c42d1446313250bca17127e1cec4a04a3f915e1cec4564a23885a10bc76e84651da9285e39f874312a527ce48f873f124d275647b873911fd179643585e491c3238439788dc9027009440947f78fee26f639b874512a9179614885e4907f1cdc3a089568fef246c39789168fa701a444d47d18fa2246439d89168fa31d143a089528f7b1d1449f478191161cec446439f873e1cec3a088ad03ce245a1cfc8af12a6079c3a2891883af060c8a8407b885e37b41cf8ca3085a378c3de81d71bae053c6fa807b09061184384d0b52299075e0eb8da7073e328c2168de31bea11845798483223e37ea191c377064501ee1cf8ca304fe1e04927876b0fc601ec26987d3266e37d203dc7bd0fa61e043848dfb0fa609fc3c0924f0ed21fec03d848b09061f441eb856d0b4e29f46fa47d18916120c38885748e132bcc6fa43cb8ed24b1474843a59e5a1fa49bb433b809a44720e5c1530a99025e444864d111d01ee6fa807b04fe025c1d282911b91025e1cf81d7085a10bc6608e631cba1c249d48d1080f7075c6d38df50396075c1cf8dd704fe10bc0a780970eda1da43cc87fb06763724211840910fa037c3e8866d079602d445a807b14fa0b6477f407b897e071c485807b11250f2e204887d003e121c1e547d1885a37d40e581d7073e09fc6eb814f012e0cec6e48423081221f406f876d0f32007c243866d1dda0b641e5c0c111ca05dc1739033118e12fc03e890a867709fc04b87670fd210b4243842f01960cec76d8c5327964ca477685f520d90cee04b876b0fc610bc0198a730876174404b87690ff61db44108483079616dc863833a8797075c03987d125222a841e547d18866121c2178bbd21ca3be21e5c433090e439463541cb83ae0e7c6fa842d003e121c2178cef198233e424e84610796032c9e58bed1a1a00bc7fc82cf24b6030483686650bea166499487eb0fde1f243f087650ffa40dc21d932b14fa46ec98086af0216072c408890e8797) (ReplayFast.packedGroup 6 0x108c1cb82e70462094417987a486c70bf413b430f8e762552179c7b91ef1079e0f680a08083079c285810706f61b4c04f8747014201045228421069a0fcc81186b70a221ce2020c1e70a2201020eec8d51196231410a88c28083079c28581070e8e02840ee86f900821ce449988ff0c3a183c280851511a2254449d889d06c21ef20eec10706f61b4c04f81dd1f0907b6443887f086e22020f5c7331259079e04f810706f601ec3a3883b1f0a1b4c1f981e1884207764fa880a821f062c6c241078bae0d9c050807b0e7e244428585010a2a1444486890f1126242c21b84c301ea244c30e860f11de231c48a84ed06d608cc40a88430f4e17f433592e4813f0d9c03d809f0d720d9c04f8831013e0d9c3ac850b121a1aac280890f037e02842458483114a15d42a981eb121a130c21788931bce136440685110f0e242c231810e813f1d64245848303c2142c0f381ef0aea027c0ee81070d3217047b241dd8e8e223a083c41908220e5c0f380230a1607b40f781dd06f61b4c00f8501020e0d74117830f10f60bcc7e48a6f04ae176a187c0250776488c1fc42f38046122c09c82f31166228c47a812514550bce1878023091604e41b183a30aa6225c45b82f312550e8e6c8812510e50d8e187889f1122229c179c3e906c603cc7bc86d11e71027e0f380230032120c0f7809f0916077409c85a704421fc20f0c7590e8e122c2188487085e07841a9834d07e60fc41f687d10822251448488c10b421aec27d88ff12760e849dd41e192de07843ac837b083e0f3c1fe848b090615cc03d873f115226b46f7866f1b85078641f807b0e8e20ec209875906f60bcc39287290746078434843a38916121c0ce92f885e70e8c17989c7107f01ec3a3883b004a0fe416290ec90771cfc4a2483988ce315a418c1e510f91d663ac873b00f51fc63f881e703de21c23f8c0250032007c01188a903c640621dcc3ed06de0ee420f47d3942e01ea3acc07b06ce245c3e98a168e8f01ec3a387588fa707bc44547d189160d541f689c48eb707bc21247598e5e1cb44a947478e2a01ec3a387590a161d6c37c87d111fa028428085110a2a24e4493889b086e0d8c4a4861d0c1e233c3de894e8df30c5437c47d18e5a01ea3dec0690896287a3adc72d12611d66396873512811be6369848b0d76408c37c83b921f91d1e1b3807b0e5a24621b3c07b06ce1c5441f4551926210dc4a4436780f610041b387d0882f3dac4834367882e255c03d843308621d1c30e86b70c1e233c7b5894f0aa20d9c1778233120e1b3c2808515061e0f8449c889b01ea1d6c3d182510a221f4a3a3c417014201ec4a485510a22249c21b850b12611ce6494894b086e24ca399c437127911a62f284688e63179448846b98e7e24422a8c7410aa1164e2c987308d63122c011813d064e04e20f5c1eb10f917963a48737128916663a487bc8b27164c4a28733127d164e3a3873912a915463a4894088d31cd448d44178e8201ea1fec48b0d7227221d5c48707de4e0a1d1c02520ad0e7e46f873b11b90c9e2ca87c083e325b413b40a1885a2a9c24180a10c76179c193846906f6186c369864107fa090c2f2807b091610cc243902307560e5c1e483cf07760ab41c786f91f0a23ac1cf89f3176a288c0f881e90a1e0e8a0f8c59307fa122c21789c90a3616640f88417115622a220bc42d051226b43e98be0873f0f2428a839e87570dec2458fcf1546107a1cfc37b09160f3c1dd86f91f0a06fc0f781dd111a21e44378871075621ca193c483014218ec2f3864108d21794218839f0aa20c9c7d4835514f50c9e20b83268aa310b45534417890619041dd807b142e122c37c83f3084a07bc3c043ab81e60eaa1cfc4830c8211a42f2807b085a121c1a5834320460c9c1e782ad082e0e3c7d58a3e864f01ec50b848b0906006401184231f8607bc0ee8139013e1544110839e814311a41fe82430bca01ec241842d00320c9c2ed86b10eb20d2c1a193fb11c2108c52e80a503c602823acc469119a0ff403d82eb05ce237446988770e8625b40f788d88d63120c193863f07fa090c2ed8469119a179400c801f090e0dec307861b05d60b9c35888d310ee3e6c8938f3f010a2322358c46906f61b4c46683fd0bca01ec21682eb05ce19ac4698ba127f6449a193c4690bca00941e8832706f6298a193c5e508d20f444e683fd048618d403d8433090e10bc31286b10c1a19941f791271f920d7c3ac832712961cbc4a344e58d7e13923acc8fb0e5e23fa358c3fd048618d423488cd0bca10cc21783f31e3e3f243f982e7085a23a447182131b5911a623482990d6111a623486b18b26235c1fe82eb1199176e01280192145175e3e8807a88d301ec23485d7052a4b4c3e844698bae23342c983fd00f610cc217863512260b9c335866f126e239410385db106220e441e87f1106a245478f87f71236185439a890b122211a428a80691125175e2c983fd11e20d842eb863512260c9e10986b10bb620ec3ac83268baf120c31d859312320ff4121807b085a006400f842f0fa21cfc48885150bae186c44988ef010a01a4624493780f610cc243831525a61f443fb8635149e1b5487248d591aa083c10888f891df246403d87d10c1e1cfc48a89110896140448748cd885a17946de45d79216186c3e8459387fa090c2f2807b0802))) (q (q (ReplayFast.packedGroup 6 0x45b452f40698dca01ec208850100d106b6369916d27f501a6245848700f610442b385c50b4a281c2bc86b50da61c4c34c822702e2069c0d6835d045e0c34449890f121a23c446388d701ea1acc107806923f10c361f0873712a223fc44e893b11a20c341b080f508960d0217dc09f00fe0f5c92d82fb0c6a0f9217dc3d700f6142c17d86ed08210f9603f83d724b6027c35a807b13ea297c1c743c9808201ec0f0809f05ea0e0428783c9083e145428384250c6a0f9421bc1eb0e921e3a212c07f099a0d9c17e8252883f027c17a86b50d6e15421e4c09f09060f2435a86b70c850f261e4809f0702078417a84830a2a141c32083e593ea122c243842f07a6297c21092d50846166c27d8327230a079e0f3846108ce31620f3c1e71de10f2604f807b06ce1ad428a916d14be10421c7c2f50f1e1cdc39c41e193ea01ec04f81e10d6a1b4c17a848b090610cc2188487004610bc34f8a5f27f64144378813d071e0f7c1e484611b1a379c0a68dcc87bf229439b88b0871f1b4c35a843308621a7c37893fb1026108a0f0c09f0da613341b383f306f6078412943158906121c1b9838f0385089e18a86d300fe120c9fd92d30d96089c98680de879339446e7413782be4e5204fc09f00fe01ec26687f7012e07bc4fa813705fe0ddc3ad842306aa4fea09bc09f13ea01ec04b807f0fee07bc2668487085e4e049fd842305f219949a7813687570ad4019912e86cb01ec04bc3ab012e2552193c327128a107c4604327864e22ec2bf88b8864f160c2c38934813f0f24193809f0c5a01fc1b3836507e60bfc3ad43dd8cf60f721e4c09f0fa50d961b383770c5907b603f875b06cd027e216843106ca139403d81ed064e1d1404f436583da100418ec59900f507b636a86ed06f20c9c17a81ed063a23e421b88f50aa60d9403d4379886610c42ed43658e8623da0f6c327013e27d40f6431d8dda0c9c17a89f503da1e3c1f9807b0e8607ac8fa807f03de0c7428f926106f20e5c1e882ff03ba214a193ca6507921f4c193836680f301e495d432780fe0fcc0f7804112a60d94193890707ca496c80d88df0eaa0f7a1f2c48307761902193c041086610c437a8f6b0f820c9c8fa86c30af222fc49c900712610eee020807f03de0fcc17e92cb07763cfc35488af0d62241c44d809d27da22fa1e4c04111fa0d9c1b783f300fe01ec50b81ef08420f244b743df9f26233a191c6bd14bd0bd6191891f0aca0bd44fa83de85eb24a419182f5123d02d605a807e86c70be41b143df94be01ec35a8743124902d617c80b500fd0c8e191892507be24a4397807a87bf0f94191892500fe01ec3a2890b05fe07bc1bb8f8486470c8c4948041038a249a191c3e50c2e248c367837f00fe01044938515112a01ec30e85010e6e248448e890b01ea0bfc0f783231f3a109447388f307be08d432c830d28210f961f285658082249a1f2c3e5124a01fc012807b038a24a439b890b03de0dec4b6856504f9071635a81c487cb1b6c316807b00821cbc4938a65125107164fa8a5e813f24bc4928437128d01fe03d83e500fe027c43e860b0e8a3c9c44588730d6a145452f886f069a071480e85c115ed182e03d807f10fa1cdc44745db862a1b0434f45cb8dda44221f2c5cb00f50f861f283e11211175e503827a8b3316644888743122d172e2e588848823104439845cb80fe1d2443e43ab8e6a1cbc49f407f875601fc03d873511090eae4fa809f07561afc52f888e80ff01fc440809f0aa710b421884e58ac6139227dc3d3090610cc243835520a205d21d5c07f110107b635f8a5e83cf118c63040978e5e1d0c4a2407f813e10cc01280190862007c011807b00fe1b543768097203227d43a1869f0d6a222a04bc09f00fe3c9c43991f7110603ec1f9901d0af21bb436a81e7086610c44fa869f0d6a203c445407f814201ec0f3824309a6121c217888f05ea2214397888b0a2a01fc288850110de07b443f888300d2183c32f8889012e4faa17ac73500f5079e269809f10ea079c1d1888f00f60284397888b0c4218740f641e790ea134c1d581e706ee027c0128a9e83cf121c17a86630c2618640f344ed88c6118461d44d987ea41221b3c36700822462266c0410e8e255a03fc019003e01fc0414469830646b220fc58112750b8e0df82e28827118c8eb44118b4e11a21c3c02f24e10a4e149907886f30de41c343f18daa25a2185c033087507560ea830a84a70dec7c2423d847a094a1f4c5bd10ad0f3e259860a87470fcc5f140418df601021cfc01721a10d7e2308f9e815b00ac056430f805e49d2179c5ad26790b8e05384cc84a3099c993424f8852470a09bd3810b95041e0a98b8e813f2234020c07b0e76010204ec1c1024a3612020c10700f61d1c020830f07e6027c04e88ed026e108c212839706be0ddc1b78a6111f609441718067073e1e0415680de826f0104445809d020e02d60128362813b0104083809d05f2222a04ec041020e01ec3a3830f07e61b5404f8423084a0d0c04e80670f02500c06f409d8082041c03d8747061e0fcc04f842506de23ec356842f08663c7c4a6837714c208cc1bc889906be108c1cb86a90046093c107839f25960eec45689050dd23de43db87cd013a22f43c080b5026d0946020810700f61d1c18783f3013e10941b788fb06f222641bb8a6106be) (ReplayFast.packedGroup 6 0x11d48278d96827b07ac6cf8221027a07cc17ad0db0cde330209ecd9f03d6088409e81f39962391c59b8b35045e0d7a09ecd9f03d608840f9806701be367c33782db08ca0bd498b8e5d0cde0bec3b3813c85f719bc6cf804708ca3cb43f493290bea0c343af806f05d60bec2e885eb0ea632ba186c769027b04f466042fb8cde01cc12182e713be18949268e751a7a1b9425b8b5322ee198a17ac66f05b6011c23287fb0ffa1da43b0806f05d640046604221808e119472b8cbb1c9604f43c28fb721b608820f9c1eb1b3e07cc17a90db0cda32fa0f9c1f305eb38bc72642db805600bc65a41f3808e11940f9866d197e094e09e87851f6e08863b390ef0fb648f2107c2471f8107ce3368e5a83d73c840f58d9f03e600b43228047093a119410782211c8e08e43fd87f90ffa1f843f4876108764ca4901838700de20d407a824b250108e6260822f8b6a3722110c1f3005a081c24e846500ce027c3af875d0ec21f843f487fd0cde4ca490184c10bea139c11082298ba2089e21d8e5c8443126431f863b055a39742d38645087610e426993bf1a7a087e25d865f0cc6172c16d92df25761472107ce4b0cde39c20f9d29b1c7219bc72241f18ba207be21d83a50fbd07ae0f581ed8cda38ba0f5ce4d0cde39da0f4c74f262d079e00c84bb092a503c87241e5818e39820f0d0fd0c49077e4c18d9e83bb12dc9b741d386220c4c3a641ad87aa0cb20abc18b095a052c8a8413d8f0a493a092c4ed1d72119c61c40e58af2060c4ba4003809a12a48b3800322a502d629c9318814b00641fc89790f8102861b481571ef9027e2328f48813b02740a18e16813b3f6c6c24097805634a203fc15103ad01ee36c832480330064050401f8306439a00cc019003e0d9a020c5a927c9009624e8a7d23721142011c49d01ca130200fc041003e006401189530a1a00640d640238db6009400f850b0a12027a00fc01900fe007c1f98023016a02740f780970eb6108c03d804111be0dbc1bb8a61072e254c7c988fc813b008c012c0190fa5008e00f801900fe00941b1804112620dec1f9807f091610cc218802304a63f3c0f681e303b24c844a088af027222fc2a78d910dc6049420b40978776108a03ece730369007e266801980fa04f400c841100f5006600c83d300fe078c05a84228033074c09e807d003e01fc2458483003201ec04b84110da61ad404e89f520461434052856f062a22c439a88a883a7074c24180192271074e0e9813d0dc204f403e801f0a1a0d920e9c13d00fa007c03f807b03a607a428b859283a701ec09e807d003e122c0128019090e008c0e985a1027207cc04b86210c36140c1938f9d045236d445081dd07a208820e9c07b03be01fa0e2ccb719fe4f2c678413d803e01f403f848b090e04f40f2856709fe07142e285a5004a175a0e2c56707ae2c1a09ec07b003e04f403e85110fed04f603f848b004a008c0f7809d038a04f41df827705f2108a0e2c483003201fc0f7809d014a27d400f845f038a4fec3888aa906e61c220e2c07f03de01fc04e80251cbd02761e8925a80fb120c03e89f50646440a03ec01f00fe120c0e2861900fa187c310863f03ce027428981e0813b1b5403d86ed0866121c241905127f6074c0f5834506ee1c9480e85990cc6165435885c104e207c4107821f1132241404e88bc843f19bc3a2821f1b75083e4568745114907c66e78e51163a087a0f5c295090e09bc1a8823883cf09fc121842f06860d3c4b08bab151e09bc15589db1595078603f807b0b320fcc79f41c58866009421881c50bce18d442d41c5838a1b543768379090610cc24381dd03c225849fd905100f6074c450866f1b76370c0aa829b1925078636a81c50866121c0f08b0d21c9078636a86ed06f20774011807f0916074c4508b0d1bde408c9fd836d0d6a01ec09c86b10b32076421141d380fe0f5c04d8b0702ea078c2e5831c838b1b5437683790fe601ec6d8866f1b5101a64b08b62803f071404f86b50da627d481186f1003e078428a8023085e0bd40e9809f0a1601a42e081e700fe07bc0ed848b027a29cc243838f07be183c32f842f0c3a183c280850b14e607ac44e88d11276246c4a8893306d21ef20f5c7190e6e364c45a8125120107862458023013e1ad436989f520461bc421782f5003e074c09e8a7300d201fc216848703c2079c20885e503b20c9c27e86e103e2083c48181eb128a22ec3078719024a300c32f8a96841f12fc2d58dee83e301fc81287f10b0622c20f0c07f0916121c2d081df83b2104200fc069013e006400f81df010a18740f0807b013e01fc28581ef071d078604f8019003e077c04284870c2e197c03f806901aa032435a86d313ea408c378802504b601ec208875104f9077e08d8068838b027c0e281ac83a7027c0d686b500d20bd403f8019003e10bc0f181df03ca01ec0e9861d010a10441ee8a5e83a701a403f81e503a6078c0d6807b013e1ad417a848b090e104452f834d203a167427e8436835b0d9c245802300d201fc0f181d9027207bc02084cd117e2504457848b090615cc04f843308620ff420f89311ed63e644834069813e120c03484250c8101a60f0809f00fe009417d806906f607c2034c1e105f6120c31f81e105f60f2403d809f05ea006400f861d0c1e02140d6820f0822142c034420f8d6a)) (q (ReplayFast.packedGroup 6 0x1c4409640b786c611841a68b71016d0de65718e70825b12741bc827f10ca04b21bccaf90ff629f42d38b2e86df0aa494541af835e45321b1c363191d0d9e0a091de83cf006424a927703ce502434585ff248e173a1b2c01912f109d62da8024810f09ac7a08083010e09d48444363816e00dc868834d01a202da1b0c7e316850d361a68d9886a30454158834f9f063eba1a6c66f1b4d0c8e25b9118862b1bfc2da903924ad0c1e29d8fa885eb118401a82f48083062c02042f5a34e10ec1738fbe85b7194c23f42c987f63ed416f427da7de09ea11dc78d1fd902fe13d83fb047502de09e8c048167006401e8a1d209207fc8cf80b7016648bc01386f7099e4aa202dc2cf097602fc7fc801d248609f402d8f1926de0e5418386f503563d92129c019093249dc25d897903ce50242ff85cd045317c432f41f1805a011c21587f903a61fe411387e90d9e4ca20f5c6d726c1079625d80c7247239820e1c7eb0d021fba09ec1c303d604f46cf846500e607c4543822103ca048c864802d093a1194727828705ea3f4a0f2c1e5191d088625d906f247217fc0f341f1838607940f5813d1b3e11940f8822104a60b248008767074a28cc11442c984a61194110812300ce035c13f828705920b6c2f4913485934324114425388ca28cc129422180ce035c63b8291197e00b4232931d05b617442f4843b196907c609e81c303ca07ac6cf8047093a11940ef8cb703e24004877876704861fa499492030bea08849228e5a844300b4800876b0ec201b407a87e31fa6151c91e843b1cee17542d7881083e30a1c5438e528387088409e81e503d6367c23281f10c8a070c13f831504520b24191834d0b522c540918e58869b32ec0918e56864700b424e84651fa6495c5588aaf044e32ea164c49d08ca12dc88c87670ff20b2218ac49d08ca41bc2fa93290fd61f243b487fd059340042608cbb0b6a33020e1c645005a127423280670386035c114931d0592174421d8b3f1676395c113831509810b260168047093a119403992a30c7a42ec88c90f70eba1fe403784c10486169c181830905920b3432d92df0c4e172c80e850306f60f4c2ce92d7034e0dcc35141c3808e127423282cf097641bc33292390bea181499487eb0fde1f243b487e10eca1ff403784c104860c040e1863d0ba210ec18ac9cf1cb9070e1f984bb059e01cc3768727061a10540e18fa7191d07c60f281eb027a367c232806703e2035c1148253052200b4232931d05b6174421d8cb5221e1da44af8fa685b700b402384650c7a0e943ae806f04860c0c18482af074649343bb87c9265219344c58211136d094e65f81231cb508a663b81231a6507c60f2813d1b3e077c65b8e6f169a2d3c16d8e5a83cb079424981f083cb07c400c813d054a125c0f5802d1b3e127423280730452190431f89790d7a1c142e885df1f7a0794260831504a6119421d8ff50fbe090c18891190cba0c8a18acd390b5e34f20f2c2a50c7e1744320846500e61fec19687e108760792114c13d092e07ac0168d9f08ca0c541a68da5074a19a43ef822922050d369ff8d3a86871604901434188ca0e943fc4227811a00b4023849d08ca10ac3fd87f90ffa3cb43f487611e664674994920300de08d41f580fb04961df43e58793108e17ec2e4847f244214b40c841f18442367c09e81eb03e2191401682e1093a119403982a50932190431f85d1044e0c9c0f2832d098216d472e432d8032011c23287f90ffa44641888761091212dc97b86ed00de090c1914327805a011c24e84650876494c3ef87e70fc61fa43b287fd2652480c8ee806e83cb2d040f28d32844f0a9424c863f0ba201cc72b8b4b0876079469b930327ee39b20f8cd9f027a07ac0f881eb005a04f46cf849d08ca12647e391030ba20c9c26085b51cee34f41d287df044d0c9e3fd87f90fc23cb43f4843b1cb64ddc69941f1805a119472b8e6f0932260c69b81f122050c96152909686473d94180431d8932082218dc3f320390c567e3813c83d707ac09e85f31b2d0c460238f2d0fd2493487493288443432409e41eb83d6088409e8e3b00ce0c4472d86691cb90c368ba9168844308840f5813d1b3e0c3400c85eb027a0a7c95190bb1fc10c36232806706220c344c1866902463302188c3110627035c19b4311853e267c9e48261059e46ba186ccbf1cde2d345a782db86be16d473b422183d60b6c09e8d9f008e11940398b33195e048c0ef8e4320de17d42ff9329004a079c3f58e3f0ed21f847d3854f087107ae09e8d9f04424a6c0f584651c762bec00c8b3309320a94039897903ca18fc7208d2f0ba24fdc21d4221893204f46cf81f304410bee98b85a90635088671f8e3b093a00bc170804708ca440c2e8925308761f7c3f387e31e5a1fa43b287fd2652480c037931724be03d411985b523b6260c9bb8d2e83e71264986413d9b3204f451981f31b3e088409e42f5803225e4129ce590b5e3972110c09f0eba1fa499485f50ec21ff4796875f0fc200b424e84650cda13043378e5d003210ec21c93871cee34f425d93dd0cbd07ce6cc8d9f027a07cc110866f20e63912110c221092a01cc2f5866f04a618fc13f8cc11cba2d549d991111a79094e337866d1ced088602384651c76094c65741f38cde4f9a0f5c02f1b3904f66cf81eb027a0bd46cc413d827a) (ReplayFast.packedGroup 6 0x41bc2414405816e482c3fd87e108c200d421c81c10ba61fe43f48f2d093a10ac2028a7514ee2fac4c18bd5011a01349e88f33256e487492c8f3d0caa14ac23f4405816e482c3fd87e108c200d421c84d5038217543fe87610ff21fa440087ed0b6e12740238023065a4ca4995806f0db61444086810b048a084410984051306120e06b8985164a264a202c6cf1f5e2b4c68688470fea1f2c37e8717080a1d2a196c7fd0ec2011c017910508a10706230920b006a427a0c0c2a5016e3c847e3832d181a12642db849d0856119402393590ff61fe43fe8f2d0fd21d8499492030d9e36b401693d900de043408582451a32023440193d10302074c0e087cb23be206429484ea865b1264230920b0ff61f841968c07006a42f2196d20b0ff61f84230802f217908fe08a80b7065a46140658c85007601346748461090608fa228c7fb0ff21f843f4843b20c61142196c115065a3272241c4cf190a14343fc848314f9133e83785f509060092196c2e1016e01cc15284990aa218fc2e881e50aca01cc0f28499054a190479084cf1d1631346b1802d08ca0cb492b44ff896e0f4427f456588c212742bf804d27a2160c53e85bb18d6159401793348b071fec3fc87e1223210ec25b80351d4115fe2308bfb1a8e00bc380855915ca35f20f2c2a503c915462a88f211bb9154e26991548aa302dc7e385510aa6064c53e455188c20b8424e85790abe154453e85bb1d4a00d42b287df0a79159679687e9074a3ccc95b921d24b208d48ed455188c21fec3fc87e10aa211841d28ea28abf35ec3348d7c8ab300bc230849d0ff61fe43fe87e10fd21d8481b843b24064cac2ea93728aa711843fd87e11b66154601a853d884a10ea28ed119096e33aa28ac1771c0d144e8dd87fb2022054c2ee8bec8a1b01349e89119096e340a218c4092735045608a80b709fa10c2284ccd30a0719bc67744fd807613f46de45018212279a083d15f020d13fe25b92391ea20e3a27ec03b09f719bc6f144ed8cde35a2272c66f1d21133e2dd8ee68863133c2458c93192210c45eb44cf9e42112c6de8f211b5a10c4606444b9d6619bc7734431a6b21d3c04f434f8cd235a218dc281146d08fe9978d04835b4c6c7724115816e10c40d68115047d0ba63378c8a847f324c3378ca2843f31e402693d1223212dc666411588f6191423080730932087c01a808105d216dc90587fb0ff240443f08f2d0fd210ec21c85d10b9a18fc156823f009a4f444018f33243a496408a8235069d08fe37d823f0746348468b8153261d08fe11f85590a4a14b41c784b7261e34b211fc153047d0ba623d808108c20ba46a9804d27a23b1425b91191b921fe457242e988f6020424c84610cde35f422587750fd63ccc90e82af05d20b942fa829b0cc619843208a37096e0c6a225c035099d020625d92390101087e10f920b0ff211ec23080730896000457e80811a264f4488c84b71b69112e225920a899f1f8424c84611ee1087e73e80c38cde3a92040c037018602020d6c431016e087c06f864508c20d4401a848b0b6e482c3fd87f90ffa1f843f48761087610e42e885d509aa133c5ee8ab7008e008c994806f0dca17d4121821104261fd46e486270dfa14444c98985035a26ca267d20b0ffa1d847a584cd8cde2fb2245ccd9086719bc683435197b610cc665421f816e12643228461091600d410f8dc30b6e482c6048aff00461fec3fe8047064e1b8c3f08761004a17442ea843900de18fc2e684d50fea0ab43738712843f00d424c864508c2087c2db920b0ff61ff480887e10ec210ec21c8f4b0ba20d445f7863f0b9a0f8415686fb0a4a4024605421f806a126423084cd14fa19bc6358f4b043e1d7c15692c6843f169c337803508c212747a5875f0eba1f8479687e9087610e49ce93292406174426985f509ce173410f8d7c899b1ff43b08f4b1825122e6d98c07086700bc219444b893211843fd87e11ee110ce230920b0ff61f8421c843b0d5e1ff43b087f90fd216dc2174431886200d421944318862118405b84330822482c3fd87e1087610e4225848b091b19b4649448b88c2482c3fd87e10876174c21c87f90fd23cb424e842b0cda2c0c57f8f451a2a023402693d1256e3ccc90e8c2124b1112e2258ca0890f19bc686444b8b6e11846e38b1b06a211ec2258d2286a3482c3fc87e91e5a118402693d110063ccc90e835124b1120e2dd8d06889701cc0618bc50b8a269a219cdb70cda36a2218c431005e00d4603443188c202dc20885b724161fec3fc87fd0fc21fa43b0843b0872135c2188433181210de3368c16886702dc90587fd0ec23d2c71780b724161ff43b08f4b1b8d10c62178c290cda30ca217c461008e4f64994806f021a171c11990170cda1762216c08f236910962e8841f85364a8c85d83e4882f31a43368c3c81f303e43a6441599b219b46824411882238bc76344118cda19bc78843fd896e0eea05bc0b71b3d0e3625b8f7a827b0e3413d40e98dae1b4c31440b7816e04f401d8c048033006407443f38032157a1f2c019245d0f8600c927687bf00648be43dd80324e4a1ebc01915050f5600c929c87a3006437743c98032478a1ddc0190a790e8e00c8f4c872b00647f0438f80321232013c019004d0e261c482d504f104c60399175026102de05b8d9c86c714fc42a9002869b))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f5a10fc5b7040e05f464b42119a0a260c20a4181819631a20beca7d0ffa1d843fc87e90ff61f84230802f0a0a40dc21d84d7085d008e05b8023030204542ac817d0b7616c41b28d0a82fb01cc10f803508c219142a3849d14fa05f42a887fb0fc210ec2e8837d03ce125423d863b19161c4463e840d036609ac10841b381b606ca0f3c4bb2472079a1becbd514f2079a10fc461156a33442dd8a7d0ff2079c10f41158046060408a849314660cb208ac37d0302008c05b804d08c24f4424a8115199a342433681ef0412336a08ac5650afe07bc2e8866d0a8e045424a8461014e160c88180db0b7a11ec6e485bb134d160e24a910317b915fe0be85bb1a191596667866919a1058e29c816286fb0df401181810ab328cc64b44ed9466334a249ca3319d90df605b802303020df42308493191212f4643930109da1fe2288c539072913b63e385b1093a322c38c83950a4a14e42c6817b18e9124e011818119220df42768493019638bc66e44938302008c2a380b70926260c66d8bdd0b62160a276c1810cda32820b1c1630ce9124e5f58d090b6215421bec3df19120c6e3348c8a8303008c0c08081816e020418d84ed09260df49c487790f3214448c28c0c8a23060c6068dbd1bc600dc9f88f5489f713ec6de44ed88ca01349e8837d89260d861b28dde8637013423093d10c8a0c6c1be817c86370d94026846127a236d2040c08100e60c6c0f285ce86370204039849304c6094e2768d4c810302dc1b0807308c215640408035092e0d9415281e5230a18fc9cf8bfc81030d8401a807306ca0c6c2dd85b104a611ec0408d8084a70d9454a825317f90c6e230849700e629f43fd87e1087614442e8863b084613bc18d847b010234943378d1486370c6c4ce83f309762fba2acc5470c8a15442d8837d8b760d946ff436180e6124c1b08d4316ba094a1b0c07306c20df423d80811a250df65f88a8504a50d862a385050b620d946da431b80e60374131c66704a504560f785d508c201349e8855914fa0e943ae87df265640dc08581c7022906060c080228367108c4cd418186fa0604131831b00e6461415280a7092e124c545841f0c82177c38290511f4206cc25e431b816e0c6c249829b0afe00dc381873d1ec60504277866d1b9238442dd8bb702f249ba18dc49318a24614249803722ca3b342c9829b228e3d8c0a08e251dda2edc0bc85bb07cd098e05b8263063646141b0831d03df00d423081ee86c305f42dd8c70863702dc0f6826302fa0a6c2dd84610aca37246388361086211ec211831b1bad05f6230804d27a200d49f28a7d004a05f43fd87f90fc23cb43f4843908763ccc92c85d3046a1b7c7c185fa84c7124c1318c2b1d1e4614286c66d1cf1098e1319185180d098e230804d27a2098c3368e7f185237242de836108f616ec21184ef14a5098e2308c331d023a9c755847b0b7a0d84131418186fa02dc28681810b2a3c8488645959e423782289c5bd21c50606232804d0a8e4f442ac8a7d084a0602286c4931b5a119402685470a0a4f442dd81810ba23aac3368dc913f6144c75444ef886237242068dba86c3118427783610a210df605b850d06f915fe33685988a1b14342d085950cda3c846de450d806a02dc286857f0bb616ec2d88d811e8a31ba2edc03508c229f42ebc7fb0b371f8429e457f88c20a6c24b807307be06cc26984390fc619043fe856914fa1c0c2dd8c00836716f427784970a3a0f7c14d917f23a21c1472f8021040a455434f835b06aa06cc957450d8a8e14342bf8fc70b3600d42308a7d0ab20c74380450d8a8e15e41ef855914fa16ec692437d892636b414d85470bae14342828c07092e0df468945d788c2151c1ef85bd1a9613bc2dd8d410a0a10345f8918508f64e622d0c2a50b42260c2e7cf211a3116862d084931acd16864f48de08b3716ec2d88d808b33124c61b45958b2619bc2498eec8b273c8475b457f8a8e15fc2c185bb0cda37222c1ca7d0ffa1d8404f8e2e8aff15442b2c5bb0b623c4a2a8c02d008e119424e802514fa1fec3fc87fd0ab21f843f487610e0240dc901806f0baa402a28ec70b27a9144e2998497071d144638882ad22ca00a4364450d8b7616c47544505808e119424e802f14fa00943fd87f90fc21fa481b843b089e1abc40444ef892e1c440b584ee899f46747998177055e141409f42d784f209ec16b82d302324d920e0c04d0b6e11840e0803524164f9401293d10ff61fe40be87e11e5a1fa421c8f3324b23fbc9774483859e07aa228c6cf0da21132202c4b724763ffa11fcfc71a3d06068d681c713a504568ce88110eee1f249084023822a08fc01180b7030200ec8c28c9686a312dc23d826b230a46747998177055e199433183010e4218141a8811906c700548d84351a0060d8c0ba432d8cd233ba108c47b042106069058461093a09ac065918508f6060401a821188a201346394181a30a3242011c115047e060405b80230421084e2898bde842308445eb8465008e4d643fc87fd0fd21d849948c910bea00b4837806f0486491463f93d10a3908465eb8465008e4d643fc87fd1e5a1fa43b09329192217d4016806f04864914676898301ae31fc79982af11b5008e05b823f241604540c085b706a207042028bd7006a1ff43b08461093a011c011832d00de144430a82110426) (ReplayFast.packedGroup 6 0x7c43b48f2d03a61d845ab857683b7112408180b700561194026849d022a076c26085a720ca1da438e900103220bac9c541db8ff61ff43b4876120020bac7fb4115a62e16a43fc8fd31e5a0b947a340c588ca191400d849d0892008c0df80c51986336455b8ab9044e08e2062c01b091619142248023037e045433780c4822b1194026808d093a10ac91b802d049207c43af875d074e4c5c79687e903223d1c9469203030e10b415885c90b3617ec33f91131089031600d8cd0810340049b88fd30ed2084c05b404197ae006e94d80910892006c06280910892059c011401b8046006c83580c480370314048844900363cdc2f2401b864e031402081db0036020490f8d1481030204062804102c20244224913b09260314020808108921652040c01b03b603140208539092e0f8468a401b818a01040b084972026020402080910892045406284490036160a249c01b02290206062804102c2125c80980c500821124249801b0101124e2cc81db818a01040b093af018a01040b0913b01221124011849303b510f62d78eb483b703140208539092e10f4026896302c2127414d914714623f9401489d102ee076c055856f083e1dd426987e108722de4871459582c2125c14d85950b07058429c829b07ca3f9486c84bc887b03140208161275e160c02080c5009a12740538161092e0a6c21e859581ba028a2c1c041018a05848a2443d82c214e479b849722760a6c8a38a311fca00a44e8817703b602ac2b78f8b0eea1ddc26985d10fc21d8421e866f18a64eac7484493818a01040b08539014e3d9c80a80dc80af07fc50e904902660e44013805705bd0316048844902fa0314149d13b02b20a4a062c49301221124062817d21a611842328c0c8927031422f9142864f11842328492818b03140208091089205f400d8d1f0b2a0244224832702f90316048844902fa0314193c9ed008103160208159228a03120c8cf2d0fd20642062c5f1018a182c6e140c58cda17c403380c5008205640539147002e3f741578f330eee1d8491b83271d4503160208159228a17c402081590b06019c8a38029002e3f741578f330eee1d8491b80c50be63a2a2c1c5f1008212641d1860b1d8a3acc9fb85828c17019c06245f1808217c401f8159228d17c624c8041014e44fc2f845f3a28e107c00b85d11fba10ec1578fbe8be30c9c60945e5a536008a020c449008202441498022808301040b380410bbb125c14d9147002e176e9a092728b3319bc69240419e4201042cc8ddc8b9f0e0c13c45998b320a9424c8091089205f40698f95131e42da2d0c1652729166e79687e91e66487415885c90bf621043194599a5361656048844902fa434c79080c489273c84606404181221124020817c85f70f1c8fe4191a33a3ccc90e925907d608d407d819123b21e4a020c0412276059411f42f58fbe1fa4994802f008e1f9c3b2806f0466494424e920301ea4bac1d291da847f126415581ff24e5010617d82f50082034c1528499092608fa17dc2f505f5164e14d92728b0700bc29e42fb9b8619bc6fd42f580820bd406982fb09320a942498fc71a1d0bee0698499054a41740a084931f8e06fc17d90b902390bee29682fa892700bc98e90bc862b1dd43f5939c85eb010403384350189010617a8041230a304a020c2f500824614601404192c214b4020805d20d2034c5f7905d131e05046058315183101068c280d3182a3e54020801716ce2fba17ac2f521a6302217ac2f51e8a124a17ac2f521a62fba17ad0d305ea15fe3378c6a85eb19b417a4565819e4342062c091089205f41938565181a07b49b4857f018a4de475b457fa6f23a3a062d369018a027c3b087fd262e4de477491c1002643422b2c091089205f424981ed012211240be93690aca4de46e34565a6d215947a593791b6d1596017859b0ebd124e604866d26d2124a286c29b073e49ca249d379182d0c9e24983271a310cde0ac902e864f2fbc193866d1a290c9e24c83371a7e0a6c31f85d1064d0cde017866f0a7a1f9c3f187650ffa3d2c98b83371a91124e0df8493181a159428693751c5d15966d6808d093a07c426085b51b92107c2e8809f04921d747968f33055e0b947ee81fb1e75124e24982f50cda302217acc070536126401a90bd0fbe1f8c9fb8f2d0fd21ff48ce8f33243a496453e80fb055e08d42da8fdd083e476c0fd85d105ca0bd2249c29b0932124c3368da9216a07ba249c02f065629f42da841f0ba210ec9758dc8885f0b149f98f250cc10cae017808d0ff61fe40f887e11e5a1fa481b843b1e66487426b832a882b07c498b4337a53608bc7a58d4a86270ff4389422f837e15e4117811c8427169c832421188c211945fa417d82fa4294011417d804605f494d8337016e0c4c1038211093a105484b904f218a0aa422f84d3042510569ac90fb0ff10846026841517c2288443493d117b22fa410883a2882b01342db846526b24f443fc832308290cde011929b18e6008c875817c8627008c94d8c9c8423120423086a1241505f601187b10046084421780b7062642942db820701ae124c336833717ba05f4669449399da05f45f543139a0a19b466c90a5062510be8528f6103e707cc06e441582fa33aa1bec02f0e01087e29f910a842308443d88022842302dc011929b0422087c011929b214a)) (q (ReplayFast.packedGroup 6 0x12742e1805d03823f4c9ec828702123ff46e541c19bc619a42d78ee88367032c4fa8221013904b64fa8031093a28cc5758d690cd2359c2cd8d59050e3f4c2d783651ac9032616781eb033501ee027846500f627d411080cb146602768268c5080f741a45198bf4809f013c03d8404810310ac272407b809e36a4027808100f606cc064407b80f6013c04084610036112405b8af3025a30f4948841304fe0a1c3b487e11b7647fc1858141067a0272064c081009e01ec0648dc90cd207042da8a7d0ff61ff43b487e10ec242a460441c188c2127461e8d531d8e070c94682d90976445a064c0c91b9219a40e081db07be3b220e0cd5506ca355a03dc04f0102112403d93b3050e36ec098820f016e07046e1420f810201ec02781b3a7660a1c6dd81bf0102013402784611b9219a40d993e30b6a29f49f280250ff61fe43f08f2d03220c2c799818f25de1ebc78e41b39b8604c6230834c80f7013c040807b089202dc5798dc3025b118424e812d0e2236ec6e48287275901ee027807b01010326230849d025a1c446dd8dc9050e4ec203dc0c908c212747178dc91b8e04c42da8fd514fa09fc3fd87e100f60c2a098cb01170613746a9407b8ba2085403d8d148193118424e812d0e2236ec6e482871faa16bc68a91251b89013e02780c38cde031203dc0c908f611e44c8826d04b60cc43df868714e23f7c8024053803631ca027c66f009e36e2028d24f0ed61d843b387e908c248f43a986af041e4cb2027c04f0cde436c60c404f8cda02042248051009e014c098807b016e2bcc06141318f9e163c33782e51e663cb43fc8a7d0a9e3a9203dc0810cda0144027866f12c23aac5ba807a80a702043368051009e127423089611faa48f492793b30ea6134c3b3866f0ba21fa40298461247a134c24e8fd50b4e3aac08d924900f713746a5404f893a118414193b3258a3f5491e84d30cde1d4c2e887670fd21dbc3d08961009e014e22480b70b6e169c00d849d08f601ec7888d7d0326014c313862d0bea1814372844d22ea04c427391e480a7014c23d807b04da096c8ba813105ba45dc08c84f70a350146336808108c2014409687110cde3aac19081db2766352a028c66d010211844b0801b08924b14141876f0ece1da43a987a10fd21fec337812d0e22014405b9301086211ec0d981e707be3c4a028c081009f4ecc24e84611faa169c91e8033023606fc2e884d308f6146c273844f089a0024028804f0bea3ebc313884504861d5c10b833512b2032469244058036324a040c4050102371c2028e2e89cb1f143f485ec880b19b4202443d8cd237ea216c66918311016040866f1c01076e4b081e6813f10145cf408189f628cc04f808112c2076c2168475170610f46a9442d92c211d4216915d092217a403b84e3088a005c7bf84ff1aaa2e1425d83d1216510b623a85a90a4e36a40189097047209fc8b8882283b700ec040809f0b0615bc27290db258a1db4410896108ea076c23a842c8adf020404f856f0b07258423a858321b62a4c21e8bfa8b0711d45b4843d1a8d15be23a85a90a4e139496285098eda208411c44e58cde36e204fc0810036027c2728c7f1582079a272ca33013f020400d809f0a111376064912304da11e204fc01b08ea027c5808c7b157610f625d915d092217a403b83d1088a0f2e1e590b2813f11d400d89610076027c8ae84910bd201dc27184dd088a005c7bf84ff190e2b4421e43cb802e3dfa04fc4750796258423a801b22ba12442f4807709c6137422280171efe139429385a90472207c3b0809f099913966428acf087b430c1f043cb8036332c01d85270b522f6c11c84652615020621e80811c0615bc1e584e506ca3ad2272c3cb1c0611242c180b7092a139401891530cde3bac1d18e268b070f2c701849d09ca4b143b385951bbd0f2e7018dbd1c0611242c180b7271219bc1e587748b07258423d8e03009a046c2e191410cde3a4496287671e5a467486b81770b06389a2cdc4950b861c440b490e30c75166600b80848b2b12dc0268f2d0fd23d1c8ce82af02ee198c81a905e8b0714e40ae9059184a06541b18391023d0e361c68c4e89cb0d94746443d803602042b784e5146639e461b802d08ca372421e827f2682297221ec49d1fa60e3421e44e59466139486d85778cde314a272ca3309c915be00d808109da006c519850289fb05543d5408189fa0202193c45509ce03ee2ce85210dc60fc2062c01b194502060408c09018a02044b0804d093a03ec6188a93189a4b140188283092217a43b3863b1e5a1fa47a3919d055e1784193849388be110422290b3002e409a193c49d1fa60e3492c858118cd03ee062808101f6117c25f866f186a4b143b68821064e314c216c2390a4a4f8460a43278a4e314c11cc4910bd201dc88a844083b712442f480770882111435f80171efe13fc33e40fb81f61274260866f186a00c4141838d0cf903ee3fd8769258a301a062c041010301340468645093a10ac23280c5005602040a08fa722e6426c8a887670ed61b3c1198f2d0fd2074c3b08f47240601b41f582e701f63952040c0c50056119400d80a701b2191424e844903b608e4759909704fe020211cc465009a436c745909704fe43bc800821385ce432a0edc465093a076c11c810300561194026808d093a10ac3fd87f90ffa) (ReplayFast.packedGroup 6 0x27d42e1849502ba438c881419b9e5a1fa41a1919c80a703e4224807b0046013c0cd8053017a00b40238465037e006c24e8c87190a4c5c2d487fb0ff21ff401293d90fc21fa43b0843b240601bc274824b048a0444645877f107a19a47d74053809e01ec4fa801b00a6067c1108ca0833f01ec33480c480a701ec029419b81f2112403d8023009e006c0e4819b219233aa0cdc465003607740cd84910bd203340e185af22ba11d422289a70026142c0cf8ffb13521ca439789aa833727d40cd41dda192006c19641c98036432463f419b958a066c67641c393ea3434570819a817b0a4405e41ad86ca32220c8c2c5219d04b610481ee81f3013c224807b0046006c8348bd680f7013c170849d00f6118409180f9025a011c09891ff0322486c9e584130a0a1f842dd81c9252a0c2c3399251109a1d7440387e91e364a320c8c449016e013c03d8461024603e409682e1035a04c6230849d0ece1dac3f487610fc64a34996932b252a0c2c119836b0b8e1abc2ec412d81f2013c03d846116e2301a07cc04f00f61184091803301161274215812d15e64f2c09880472522070c2098551089e1da43f085b1252a0c2c85485d5041a03e43ae4131809e01ec2308123025a4f2c5798b7113ea06448ff937f24ca300c0988c69051a3112098c1e70262311a0c8c04f00f611840918af316e21da43fd8a7d260216ec63593cb13ea079c1ef8c6c825b01ec22480b7025a0644027807b08c206b409141918386118424e8047089e1b44019808b08561d9c3b5876903a61d843f187fb265a4cac94a830b049603d434284c30baa2012096c04f00f611840918b71032204b40d6d24f04fe02f2096c9f50ed21fec0968a7c8323013c03d819126fe11845b8813118150646027807b08c2048c5b889f50ed21fec53e805d182a16bc60c412d80ba19f2086c02b008e1194045849d0ece1dac3b487e90ec21fec946920300da3fdc98084c101ea043411985bb049a476c3d180811ed2131c27541198076301a03dc25900f636b2079c1170cf101ee12c807a813b16a4293823880f704b403d8031009e0b8424e8449013a119417180b701e609fc1438ddd0232130498b85b5162606b4776819104864d5a0c8d17304ca052c0c8875c835b1194045849d0856443c3b480930a9611fc32586471e663ecc946411981160d040f8409d809e04b403d80310232027413f89f5181a1124135906908f64e0405b91c90ece3cb479982af21da09e4180801d002e080c0d6409d814e00c400d849d089202543b387691e5a1fec79982af013a077405b91532376117c4fa829121da09e400e80170406096c06b8c1b060a0c0c1468391041f0ddc21041dd813a00c404a87671e5a46740bb8f33055e1db441087e9041e117c8348a8b13ea013424e90ed040608141368c4f0b82077425b87211eae045c2fa832684db01340ab8c1b2666310c27e8c52813b00c404a87671e5a3ccc3b487fb014e006c24e8449013a02dc8dd845f055e27d414890ed04f2007400b8203040a183412d8c5101ae193c4c3425b84d64e0418081ad87da3f6204ed06901390466018801b189a41a408c896701250466018844920d202dc8a98e2308f609ac5ce89f500361d9c79693891e66467477182af02ee14fc0d684b70cc61994302872102320d8c801813f238e0d4212cd0c9009d06ce25c825904d20c32096c04f219201ec018804f093a04b40df81b308ca011c0818d6313063b9483785f5251a1fac3f787c90ed21d943fe809300da072426041b393ea00c40d9825b019631346288151239216dc3b3876d0f121e648378605059e032c5458291075e4db41c181771fda073c60d8401207a09a4180425b836627d45758bf50422359a120c151037e15e4540930f0a4e134c39687410b1207442738500842309ac14882c521da4fcc180801d002e0fb412041b3837e260c1a7412d80f6013c22480b7025a09fc68c80bd819a0ebc5b382c3003a0c1405e80b908321f5c0cb9128825b10ac22480b7036612742328031012a1d9c3f4928d0bea1da43fd812d0856112405b81b308ca12740188fd30af63bb42da8ee4836741a44fa8031189a2fd454580cd00ba066c6278c51036609fc1439213188506ce04580950ece45ec14882c30c9625f2096cf57097612dc6b193171ac901ee03d804f025a0a1c13f8073089202dc018821105c6454c519825b092a4b3c0d98b871c3609ac162905704f2007400b83910481096e1438a870f5a3b3210ac3dd1f15084613f8073042a084424784df08ea110c00b90568423079c1084215946608444c18a871d9908465438d58825b00c404a87671e5a01ec22480b7025a4e2451983611466378c0edc6691bc104b6519803100f601cc22480b7009e12740ed82111fa616ec09681e71ad104b6519812d1ad1084603984650422260c1108c5083b7032c5198d18825b260c776407b809e4324096804f00f60b840ed80f304fe12542e1821502d2280210ac2871b95076e01881db041f41a424e8fd3012a1d9c796919d0fd249642c083a5071a3142096c04f219204b20edc27f050e41a40d9d341188504b6096804e81e70134018808b0856025442f90ef0ece0e9412582451e5a1fa40e98f33233a48741f580f30d9e0af2096c46520d2303203dc04f2192013c03d812d036627d411080cd0062))) (q (q (ReplayFast.packedGroup 6 0x444606801b0b1e06847968f33055e287400841a188c2006c3ef87f9252a153c53e4103838634640d0810283bb006c015804708ca022c0088207093a3e9c3b3876b0ed21fa43b087fb24064a347fb806d262e08cc1b580f5049a1e8c41e8f6909d61a0c29480810bf5070e08184610036048c0d0d071002104c600d849d03861184045854b0a9e16d42d492950fbe1f9c3f480810eca480c946932d265603d411991da8207004409881031d66358c33690eb1dc9040e098801b02060214098844b12c2006c0ee8465093a3e9c3b487fb0982169c023876b0ec23fdc12187670fd24a342fa920309ce04c422491cd262e16d405b80111ad217ac10086250dc63bac0d084b90b3a0fc42cf41dd826204442bb8c368263077409881030036049c1068dc30036004410380510cda0a1476990eb1ab90836230801b093a05540e480251b760bac2a7932d20f64a520eec1310206006c0888011041a05546054131803647fc0888011040e0774098820d97f643ac20b41dd803647fc3b487fb14fa16d46e4801b0cda47fc3b487fb14fa16d40e18111002230048758c7082630774098410382060834113c01b05124a3c008420d820608346e180110cda19bc78890eb1af908860888c12841b004400d811108c2052c24e81c9041a011c09380250a9e16d494a87e70eca3fdc1758dc8804b011c00d8461004a1b3c1af420da51e300a0e4d23d0a9e3f52081c1c90896006c008849d0892040c05b81f108ca3e9c3b387690fd21fec90184c1262e139c2d385b5055217ac6b48eeb254642ec7f341f182223032081c1110036040c60641c98022006c08891ff040e07c40e481ef0263014409841f1822207240ee81ef8afe30f20eec01b23fe1dac3b084610022081c0238ff705d604c20e4c01b23fe1da43fd8a7d022216d460c81c3893a118400d91ff0ece1fa422887690ff61dac3f18761229a4cc40458047049e1a120d6d0d9097a0e520cdc1511bf103a692e90fd0c59030e0a8814f1da502160aa8dca8083099c8f685e30bd603a401c82a91c3a0dbc8208b6125460ca438380850d3e141c28784d08037006c061933f0021006e00d848d008105f62f5940c823b17ac00840c5892a43e2020c01b1942030c2a38041037e004400d8495023a029c2f590df281a036c277842306ca18ec06285b1030626749f2856309da431428140c599b619bc062411d818612540208011003617ac86f863b023a12542f590df037e503421184ef00e612ec1f0836507e615840be819b0b6227aa0cdc19b0bd650340a28abd2221066e24a83e10a722ab4888417d95a24442061c041037e11240be40418186004483e80408187030c00881818bd603e624a90d481e3046c24a85eb04ce18fc23d91ed055243f455940c38036030c66c801b0865030e0c0801b01f203c40618cd3003611940208645089202dc1959317045e336a078c01b0916060407c804d0022006c0cd8bdd19a617ac133847b08c2189c0788dc88337004400d90a5099906063d8801081f3006c07c811d85d231ea07cc04121d60042078c5f504e9010602080f10036322400880f9214a04b45f540f98082006c07c4111a14a0042020c04102220474096c01104c24f244cf84650bd6127450e9049055e0f0c87e8f330c4a1ddc2fa87c925190476078801b0635044600d848c80830044852804081e3006c0788011089202dc16380f9890e3372078c011089202dc16381ec818b342c1b28d0680f70a64816406f97d6032c644405d89220e8a029c2c527e613fc9fa404f830235ea011d2c51b79004600d801100f63242008c0f9089201ec011804f00a6070c078802d00220174046804708ca06fc21580c5041a4c0c191903708761d743fc85d5265601bc53e824b041616d40e440f180a6013c03d8449004603e40e1849500220f2400d8ca080bb066c00d89f500ba06b2008c579037e04b40ee804703de119401681f100de082c12585d50ba619a40f8932b011a011c232801b093a10ac6838adb15be047417a9037062a13542a4801108fe03c431890bf02210776096819b8af227d40df801b00ba32140cd811c825b1254096801b13ea017418d41c380a603e4224807b004606fc02781c303ba088411389f5037e083411ac5e9092211d4222801722ba138c7bf84ff00ed0836232801b093a2b4c56b8d0d041a3412113c465003612745618abf19d2089c26085b519dd088600d90c906ca33b2106c2270b6a13020eec04f00f607720f8c465074a1d720e1c053009e112403d8023003627d402e8c72833716d46454053889201ec01181bf01f2014c0e1819b0036327a0cdc08d005a011c232849d08564fdc21d81f11e5a1fa40e9819b1e664674946920314fa063c0c686cf046a16143fd87fd08fe1d8432a806f1f5e092c3e141f188ca00b49fb843b206e1abc046804708561d743fc932b00de29f498b824b0416072618a801101e2131440241c380a6023407c8465089201ec01181bf003612740e181c91a0608340f884c10b6a342a106c01b0cd2342a0e4c0f9009e112403d8023037e006c0e4822119d2006c0df82211a0a01dc84b8465093a457410684e30b5e3db426083110ff10886046846508290836232801b041a4c5c683420d811a06fc00d81f11a0d07268648465003633a41a09316838701ec00d8558833f) (ReplayFast.packedGroup 6 0x4c2042c0a700820d940128a33010a01c6008807119fa059c2ee409f855a4d02038c09f002201c42ee409f8022339c254801119922f94655802d0492118c9f4407182ce326a012c041002201c4012827f2682373c1408e3d1d3a382c74f81450b661532012c04100e2004404f80a71cce38d467e8179006e4594012409f814e01040388085836a004403a8084804b373c0da8025084625cc50780db0136270c81d8da0810b4d24012842312e6283c14d80da80eb060c087407180223cdc64d40698292363a020c08500d20104078809680d3021402080971c06068403480f5002201d40388dda80eb09fc142813a80e300442e1811b08f6450468e804d0952049c7018cbd0c8a493c897876f0ece0abc15882b3076e1e8479687e90b3646746e78177013e1224074870500ea19840528f6504f207dc31a8627099e01c41064075809a12a48a085f50bfe11547d090cc80e34504121807500e203bc290851b0c2e44c47d040ef8fd2022c21584e701de115401381fb0e9a03dc0e1420d9c16435c74e41c38d9e085c3cf831f0f863eba074c4950c7610fc2b6409f892a0e3c331924b230101a604291210083021404b80410022380c6ed40418386021404b8011012211ec034809f1b6217ac888803904ce010406d80e90105070e0e180f5012e00441068da10506004419d8d1c841b079c34e868f0d321a6c0ee41c3802237c40d0c365012d04ee9a08dce810b021407ac0111b8102160088097092a0214141813b01ea10d486e81a11846079c5fc804d223a0f24630413b810a0a0c04b8091002203d421a90dd249e068454887671e5a079c06c8bf9095201348ce859502ee318486b8c1f0b86166c29c815d02760e448214181a78a1d7a07ac097002228cc6ed40858022025c0428181185d02160e18085012e118c02384950022191488f8dcf050a493c4ed8fb7247a1d9c3b582470d5e1fa43b09017070e114c94680f5094a20420eecb11161a1a7a0e1c0970022125451981c321aa3a22042c547010906865cc90dd151d027e36b835b06aa1b4c5b282510d1101a618c8068812f00446f78085810a027c04b804d00222c445868dc11bb6124484b803b0bd201dc13f8c1120021d9c3b58f2d0ec23ccc15787b10bc236c424993aa812f004404b8dc0823f0e8c29f9003027e05d42b583c50c79025e042809f0022047c608846321ba36c42f5829520924a2c85d9053012e0a1412192a71b9d047e0088085013e2c345888033009a42946d88283258a44bc3b382af1e5a46740bb847b0342363c09690d7023637c425b85c10cc6199408f81dd0bfe165c07d41a188f6027c8ce817700222c345888085041a06849998df11b9e2d646fa420d88f62c3458880a701221b7406d81c102ea009481842018df647c42ad41c38bd617a474441a1874617040cc811e813f02140088b11161a370468e84bb013e3044023802b0342376c24890970bd201dc13f83d1012a1dac3b087b11b624eac22f8445079611020d0c0111b8243748758db0813f00445868b11010a42946d884dd0dba37d46d08dc1013e4b12042c0111bde068404281c30219072e00b914683874a6c0088dc11b6230440e58249009a070a042c1a1021a00dc0088dc1010a363c10085651b410806008814702f22edc3bc87991bea07c620785b9039d021601b849925860e8c09b8da11be202146e741e18e264264345867883bb12dc1c7411f896e121412f88510b3a4be438f84f1023e3ea4313862d0c0a42ba0e9c29902b618fc0e4c5410a863ea20adc15b0ce9070614c838b05ad06860d081c1021a00446e08c110392072e7908dda839300446d88249008e070e2318425003507060088d1d23f6326a0d0c0112536326a0bec03122a504c60bc83a6825b00446d080031b1d047602680111e5a44648ab84b719f904460b2905c821b004464d41039be230442348da0815b307c9008c4a813f16e4207876d0f3214540e740858b5a072a028c7c1209100966e784ef207e392200dc02f234610ea008c0110f6202140128103003600ac023846501160044103849d08561d9c3b587691e5a1fa40e987611e6611447fb82e701590096008801b004a02140818465093a1d9c3f4928d008e1dac3b08ff702fa090c2fa80510bd607844cf4051813e0144081896104a6112405b808508ca12743b387e92406139c01285bf0ed21fec26080510022070425d923921e9027e00d808508ca127408187690ff613042d3896100a200940088207021a4c042dd866d1ad2027c1ef8ee8813f027c8884103810a006c800827f004a424c0084051810a119400d80510fc20c2c2e88769249e09fc7c5802480a3119400d8011040e12743af87eb08264cb49959203251a03d41b5823300a2093492087a880a3006c3af932d0022081c1758050810b07c4012801b092a021400893b304fe4282042c4610036004404290710245021608880851812044421b4085804a0444008808521d62fca042c961022200443378c0115424442012c103038604b408181c3004a112c23280a70036048c208801b023a370c23293b304fe0bac85d8096804b068400d8103038604c401280848343040c0e18131004a089a098c46500363e9c0ee821322e50096232849d003600ac026808b0856163c0e481a11e5a074c799802505ca04c20e1c2210206)) (q (ReplayFast.packedGroup 6 0x353a0a4c49f004a00c40c88c571ad63aec7158ed5008a062c8a8814924123b3a0c8c0250062063422f818f0a4e16a46c68ff102961d9c3b6886d104208e46af418f983a49e45fb418d8b52127c98b8fd30ff609fc3b4871d212e387a02ec02500ba36fc091846702fb0094607405d804a05f40c68eaf00ba3af20c6c02521923762079c5c101e505f60128031093e063475d8eaf0b52149c0be418d804a06340c7407f808a01fa0c7d0c91da906360128dd90a4e16a424f803102fb48cc7e9809508be142209bc18b0b5246fa073c467085200b4022808d0b524c5c8df87fb0ffa06340c787e10ec240dc21d923509aa092c122820b01cd01e68f9819523e601e205dcac7017501e6012807902fa032c6df4131804a326203cd1f300f104b63cb87950f163cb4913411da39246dc3b3845f232d01e603c819481df502c96a4079804a346c08e9185004a06440968961023a01e401b9185093202dc012829b228e190407791651ec6159c109842309de06d41138a1481df047424c812d12c201e414d8641006e451c0a09185016e00946df80ef026e0842077c0b70df636fc6f4829b030616c40988dcc80f311ec8c28499096e0d941d183fd24720e3c29d80f11f520ab42e680ef06261b8c0b88f530c5a01e482d42118b8a064c0da83d3044e28441768a148383026c4e141318502102481987970f2a1f5479683b303ae48fa08ec0251a3600940968961026204740c84131804a02dc4b0803b08f604c408e80db04220a649a08221096e48e40e082d7070608bc962866f042e1d9c7188789256108be7578ebb1c26486c7dd92b084430a649a080b712c2009411082830b8a28a2113c179030638b2110cb7f1d5e3af40e093db1c2508464b0811d016e08441b2842309de085c0a8817512c908460188961023a043404a876d0f3213bc10982210cde375c1088efc844336ec75e821183062e42098c02512c22b2410880250262335210bcebb0cde3be2109c5bb0b623bf2107c347083908362e8934a826f00dc09b41e19d7621a4709412da3e604b20eccda9050a36aa0ebc2af0b9d046e148811b27e5074e3378d708343043473d82851d0904b6012812d1bc906560128de4832339ec3378e98825b00940968dbf02fb19bc6f6413d9d5e04ee3378eda826319bc67c412d81aa0642086c287021904660a58e12821b0a0c6dd4103893e128c6b640fb8e224d72056c2990279026614c922d03a5025e24c829b012e0564051409789321432026c3931f510096026802513ea07940088d1d009a00941928011012e044404c4097809a00941928011012e02666ed804d0932009415286410c7e1af44fa85df09fe17448c280110205025e026802520ba0564020404d804a41f40868025009a0a34012804d0546425c4fa8011012e026425b9239034204ec167906f0cca181439081b324fe0c3204cc0250546425c0088130812f025c012804d150e04b40088e651d3605f47194097804a013454382a3212e27d4008933b0192026408c819501f61d9c056802b0e3a025a0cac02508320a8c16293f326ce1f049b786610c2642ea08ccedd13fa317a026c10d004a4324008804d023200940ca81c3034204ea0e1c1ab05224db20d0c4b7247227d41084195802201340128131826204ec14893f30f8220ba09dcd6113fa2fe2098c9f5023b09ac23d9381042102666b0812308c64d42026c04d0232026401280a713ea0b1414881eb27e608441c880d726fa083c18240998022373c822809901f61d9c08780928133009414893f307260264240811b8f824dba04cc29122063e5c320404d8022013464d40538b662e32026c119009a28cc24a853907c20044576802513ea3584091846304222fe2026c11b00222e0401290c9009a046c08c84950a720e3c24d83c90022373c02982871d3a3a2471e803303ad014e08c80111b9e00944fa80990ede1d9c3ec8f2d1e660abc29c849505223e2c26786410bce177c1c186fb00a60ecc309916a8237046401289f50a7205740ca8495058a0a447c590ed062e19042f385df04060e4402986d70c260d7420d83008233010401240fb8fd23cb425b923913ea12a40269119233a3ccc22f8177055e198c33285f50c0a17fc390845509ce170408b80fa80830b14148842f27e63c949b78a6b008242ea087c0311b610266927809917a236240188118812f3884091846320d2307a020c9af26a50096012929b00820432012c025012d03d625b838f0a7603d2077c499096e0e3c91c83fd08f63ea407785cd0b220c4c84c86e30a3d03d625b923909323f4414d80f187fa3ea431f40ef87fa3ea40f0863a814b125419986c70e1615d2012c041004a02940088d1d01d30b6414b9378814b00446418acb03cd009600880251b81021624a829b0bba49cc0b380dd073d009624a8025014e0214052816101d2037489b40e98022170c0b089630536107c7f28a3121c6416436986d5179a076452d40a5810a28cc012804100222b346648be51596339c0388f4b08c632e408e875c810b00940208011193600dc96040718a7212542e1815d23a6438c2b984db09c218fc382869f04e63dfa012c0a7092a01040088365004a01c413f864126821c146e78281199217749e6900c80e301041b28025146612a40088071010a318474e8e351dbe399c01784630492) (ReplayFast.packedGroup 6 0x127c016849508ce1bac88f810d20023f4c3b585af0ec235c491b8dc88233009400480c90232046a098c27f050e425c765411b86ca28cc76b411992c2079c24a84670dd6447c08690010ed61d841b28d6d246e3af208ac04521e1032600480238966180c32f8f9b07a9002603c8009180e002401280231d2a332c01580c91a8e045408c8e7d1f461f741578e8b13de119c3ba87770ed21d8480082eb246904660128e950966046a08ac0090046009498a8e9481930024011802526263a52011c0090046324204cc4a3008a00ac23381148047008c00480251b5d008e00480232626026429385a9093e12cc7d187dd0c060abc6a1865f023227ba04cc7dd262a3a32011c00908ce052401193170ff23cb404c8fa3055e27bc6894099830e008e989931508ce049c4b08e7f16da2dac6a489c126f60a141878e411ba63fc404c8e0c801301e400481310276008c54984b312c23e8c30182af1f364c54633849f0192117c1e792ab08b648c41ae8bfb00861b947a389970eea09a43b492c5187903263ee8c4d03de086c0914023804604c409d800912c205340be818101923e8c3ee82af1d664f1c4f740c98966117c22b80c8830305f40c085af0fba3b9a0becfa3055e06320a6c13b00120534989817c829b04c409d800908ce05240a68d53031243c20c0d2570ff23cb488089ee82fb1f746b1414984361baa09dc17d029a04c400480790276060425184b3031e16a42938fa30c060abc32f8715231e11bc02181492115063e2518fa3055e063c96287671e5a06247a3418fa62a30fa0c0c4b317e6180c962865f0ece1c543e3846f262a422c5fe84e7093e478208ec4a3023903260648fa282fb04c40a68031001212cc4b080230af2127c2d485271f461f7430182af2472197c38a8181269a05f40c78f290eea1de4796876910521fe49bf858d24be36ec9cb80991c8d063e0c78d4c82fb127c01892c505061d9c0be8fd2831f00c44b0846724be3f4c3fd8283021a1da4698871d0132349a0c0c5270b52127c8e491b70ece05f622f87c702fa422a011c131029a002409d8fa30fba0abc0118467030206364f790870f75008e0c789ef0eea1da40114181a62a06340c08d54831f4c546b2418d9aaa4eac0c4c043231d061e29385a9093e017c25986032556197c22e845f0e2a139c7d884c08263002403c813117ce00b40a68c85008a3e8c3ee82af19d2493423387750eee1f843b0843b277248d20bec4e70b1104c6098814da6260022098c0090966258409d814d02fa1f7430181311f36061c98a8c86830f180c55283cd0ba2463c237913d15d2188a0bec04502fa1f747d182af0262493423387770ec24c549d58cda82fb1f740988467026e03cc55c8ab701cd053603c800909662f542518fa30c060abc32f8715262a463c2378be90086422c2d4852702934934273920e82774d34004413198fe04c498a8cea8263011425184b30b52149c7d18603055e197c7a381198e2a1de479688290ff2162498b84e708be422a064c60310c60b3491891591e321b944cb405d829a21b2004c0251bce009403c813100ba03240be800908ce046409d8249050643bc02181491fd63fa20a4c0251bd104ee0128dbe823300c424f85a9262e3f4c3fd81a105061da416c807b2402384a004c07900ba04c40648961004a052400485b5031d002603c817d006212ec0128119258a1db4410800908be04ec885852504710026962876d10420a0c124803109763f4c877866f08fa00243cf85d11db6124403b81890df605440aa814b0aaa02dc2698447002a37a46e693251b1904667578ebd092206241d18118829304c403c805d019212ec01292390292117c6df8187258905262d4849f006225847e9818d236e068404c80b6819300c44b0817d0292070c23380c9016e16dc8e481510eda1da48a688210ff60a4410641c389760b3c33281eb20de258401280c90c0a02dc2db91c902a21db441081891dae1c8476d81b3061a064476581c30dfe2d2470f4191854649fa0c4d10b00ee14944ff414982fa00c429385a9093e12ec16786650e2a0b844b080250c8a032405b91c9239a1d9c3b6845f0f8e1e64410858d0b122a04424824125ce205202ec02500ba32646f392c50ed61d8403c802502920624233923703a50626012818912c219bc0c7cedb046a37a20c4d2c50ed21fec98b845f030f19bc3b68821013a3b6a0a4c66f18b903ce0f4923680bb01e40128c9900ba315c75d90c90dd63b5202ec079004a326402e80f3024e052461c8d4f16fa049470981e1061e3fc20a4cf0f024503ce03c8025193201740a48961030e06240128961031e06447f8814b0a5a1db4410820101e608d46af40f3896e3fc43b688210ece3cb4296814b08be00c44b08025094601148a881791e5202dc15781eb0cc61994390871f04163b6c30285ff0b6a3ee4079420b896e199438f8491212e01dc2f482a3260d080676b820100ed064670f82351c59063e4b08c59046a31220c3c961031e061c0c4ceaf046a3af20c3c961030e357c11a8d6c830f00c44b08645094601140c88ff102961d9c3b4917322a21e243fd824b048a061c0c490b124ae16d4339884d0efa2e5411a8bb28323432470f418f9892432461c4149804a05240c78c570dd63aea0c7c49f006216a40c7846724be048c7e987fd214e)))) (q (q (q (ReplayFast.packedGroup 6 0x2494d804101b200940c380eb00f203e677a8cf91ae23b6c62e8bbb17720c844e04051801217ac07c8025030e002494d804101d6036402840eb80ba02660048295001217ac945863f217612542e5865f0c2e0dd4112405d80120aa42f185eb004a061c0c490bb02fa48e4951940d2536010406c809909e201740c78257045a03ac8aa84d30326047c0b783730202335475781252661047e0d3811e8327170408b819d03ed026600485eb004a061ca06929b008203640c980518132014403c40999dea3be467c8d711db631746e480991df9064e004836f0bd60aa485d82290c2e00240c7c5eb05520dbc11283c32091063677788391da901c682491a100e106264b08baa830f04f498a84b30c0608a209ec00902770a549454023804604ec09e8a3d1ccd060603a8d2b1a6905f691c863d0e1a32b202ec05d0e4216920a6c14d0e821d144dc414d93421cec4d14149877e4122011c0231f9a39aa09ec5b30b56399209dc5bb15c616bc7364137826e34740228c10826f326c68e80331be2363c0ab8dee82631a946ca411b933a1cdc4da41198e861cd44dd4111a2b2466c1ae410392ba0bac4ad4101a3aa257203cc0790e8a1cdc4dd40f5a08e373a079c033215903c60788a690e8a295a078c7410e7e1cec52a40e98e5a1cfc52c409fa1d60022042c6d9153901e64d0872f134901c60ff8295045501761ff83fb0cc9010683e80088047064c1bc40098012008c0ca40098012126483b931500e1008e0428025008200240118079185a017473d896104c635140788e8708ce00bc975853c810b01e40208025181e008c004809f12c2098c0208079004a017404280250082008c004805d01e204dc07440f1804600244b0826300f24f3a074c16100ba00b41b2896104c6040c0888dbf049203a46af929f074e0a6c05b81771fca4162074c96104c601746df802d0932205c0e9405d92c2098c1b29061211a0c9405b82131bd2346c03a91bf1bb101060048023013e00244b080230082017403c849920ee2efc29b8499053609f4806801701ba059c8a3405d801203a40114041893241dc2598365054a190491c90510c124e82011c025008236bc0048023055a258424c907701e201c2011c04112c2002403c802500463a546168e8526f2351402e8e97053603c202ec045094603cc3fc8f2d00ba3d1c9888e09055e02dc14d827702b2072a079c5a9262e497c22f91431d0d01064b0800900820ab407980f1893212dc1c7853b247203c2079c079004a03d40798c0e81eb002402082ad0932009401680f301ea3bdc77c849f0b5e425c31f8ed50ba2278a07ac0f3001201041568499004a425c31f85d101ea040408883cd1bb1044608d8d6c82030ab424c86410e0e18fc2ef85e712c212ec1f0936924724e8459685450b8a183c30884cb0992146207ac137055a258424c811103ca18fc05b85d11bd20df46af8183237903ce004849920ee01c625986032741010601181190012010424c80f4808301c40118009004a01040798ebb1ad604047908ed4820300b424c881681e7002479080250012040408d813101e604de2338dd882632df45bd80e71d5d046e01684991d7a205c76b41019abe35b421283cc808300940118071005a002424c82a50c7e17440208ef71ad60c9476a846706fa10ec05b80d326390106020800909320a9432086fb004a008c0388101064a046c4f680b68237040c0a985b71bd24c3c40d88211e5a1ffc988925f1abd04067678d5b1ba62e2c5c480e71e423b2a073c13701cd008e0118009093241dc080801d0b25040625986030cbe1174379929281933d6c2d1815901b901c69bc80088047002424c90770a8612cc91c89610a823ea420f8009801236c40048195001201e40118acb0966180c7cd9239269a335c8c7846f003a456484580710dca13cc6e78623015a3ea2038c4b30c063e6c32f92391f46463c237915921161b9427989970c463ea408083710de61bb437a90770c6e0e6a011c02326924c4c0118031001201e49a680d9019209fc1418ec1187635440388e15071609ec00e918e80e301140ab8070819300c425986031f3648e47d182af004a02543b38f2d0192469414c846f0c06261c322886322b2046c12182ef0c560dec4c0411b92ee046c1b8837f107a25fc42c89888047008c0048dcf0966180c7cd92391f460abc3ee8079004a4c4c9a680d926fe1d9c79680c90262090c1248a8f18be312c0aa913d0ba2453422f886326be18aa098d37f0ede1ed414382af0c8a0b4c178840b0ce22134420811b12f6261c137837104e226541cc8998823717f42fc81fd0b8e1e7a064cc3b1aa201147a384ad00e34c54761400980f200944b0800900e203246638c2d03ce046c5198e8682373514022849508ce1bac88f8e7b03424004877876705ce275a038c071019204660128079181d04560c1814f00a501c60048961004a00b408a80c91592079c640811b0232335412492370eba3cb41b28cf524aa4a7c6548071016d046e2338a3319c904660128c8106ca33d4543804527a202dc0208ac9033d0456004896100f203240f38119022a28cc012811b027904568648a87004a045408d8b971abe0a2c9bf87671e5a49549888e1f033e02da08ac11b005a04c45198d5f022a3aba098c49f150e04ec0988fd2827716bc5198eda8237) (ReplayFast.packedGroup 6 0xa40208dc70cd23cd40538073009e00547e3806e802b16bc24f8f3524be03e43fd85d12022025424c80c7054a27ec501801516de49b408d40959a0a0f8c671404f8196305c15185af01f2174431e87230e1a1c1c02780c7252e0f4c08d404f80222b6467b886708de18046cd4041805219a46768fc71d6d00a63348de11b8e19a42d780290cd216bc0208c17230a3282020c49f24be1fe479693111a4500a658c849f197e39bc5a78d3b09324614152852715ea039c92f8e430ff60d9c89d400f809e00a401a80090cd2003c0208e4d00223afc25a93491b76053c8ff876d0f32014c0bd85111c3101060198669093e16bc03980090196030c00880d9023a09fc04a8fd5026e1db422f8c4718b62a6c3cc9263029e017c25a805309e605dc1ee92190081047606c80110196127c2d78009027a053c8ff87690ff6497c62d8a9b023904f60088b931da2047625a821481b3032c004871105462c143eb85d101f22a6c1ee40c380e62d4405b8af5096a04dc13f8214801f19a40278029006a002472d8eb7019600446288ed9001e12d42888e24809f00a404885af006a0024334804f023a355c72680db0022060c75f91bf188211cc02c8f3101b24d240618dba823b013c3348029006a00246d28a871a4602ac0048dd4818704547c6937e815704540a793c28083189c31686010dc60f5c34f87050081013e3348029006a002472d8d671d6e4d247668115029e1e5c3b48da3267e3a3a014c669006a00a424f85af00120474019804f1d8e02ac726404f8066029c24f85af001205240618169027a47fc2c5804e82d3030c2d78e6f1ca6149c37f90ac8293029c0048da5027a013c00783391c6d04f6019849f0b5e02ae8e480ab236d047624f85af1cb63adc77280cb18a2472c8e680ab8ece1db422f87c70f3220841204029806a127c2d78009005202ac019811d02463b1c8db8e4c823b030c22f91ff0ece1db43e387991042047409e8d7b022a3b4a09ec49f0b5e090208ece6f09fa394a055c0c31cb6359c7668ee5022a20743d54029801200a46e3803305461bac0918461015609ac24f8da5033647fc3b3876d1e5a1e646918183015e073c157916a81572bd45ff8c690156316a014ce5b1ace3adc772801103060a8c0a88ed925b6314413580ab000200a48b0810925e102ae0a889f9023a1bec3eb4035815619ac01a4139876a14c47194035827200d405e8dc0827319a4055c1030cde02aa09bc4671fa902ae01a8009017a371a01ac1370cd602ac01a8dc0826f02ac081411f801219a46fe40d98cde3a02055c035014319a4004866f1b8d00d601a809781a6025a01ac035193600d403cc0090cd2328201ac03500f202ac06c8db120d237c468e80a102061c6408f413193ee400208fc4ad1b9e0a1c21484950012170c60890010ece0a447968a0314822aac2be8148820700246f940f78522085206ccddb0157040c33486eb20d2002460b40a1892a1c440b482a3168a423a01ad069006901ae86092dd04f100d603c8009026204f421480350832373c06c806b0832373c00490ff080210a49bf82870ede1d9c08f87d91e5a02846308d751e0212bc79486ff02aa0abc1d982910b9d028620c8dcf26fe1db441087671e5a0a1c255871909fa317c6b9925515563ca47198177055e0a4413b898b004205240f18525027100d609e8429026201e400481371b9e036401a806b97ca33ec6418cff19fa149c022806b1b9e33ec67e881b01ea1eaa035c4af1e5a4d146464035a6fe0a1c3b787670ed61db43ec8761104200d462f8b5918c100d60048287023e3cb40918127011600d421481bf08c605bc5e18d751e0212bc0228f290dfe055405582af056e0a4413c827706020e0c0fd824307661d3403580f7014105be4fa84ab09fa06346b98bc115563ca492a8177055e38cc148827904ee0c041c88021003a08dc78c81172155047e08f8f02826f04f40988136829b49544169216826f0a8c4fa8137162248b40ad81c9220505260458f2d0f8a192c794413d8262376a09dc28716b104c6081866900f2002458c8131027632245f58ad71a0a039c684413b80121bac60b4131999e1bac61941038012076a06ccc2f1d3a332474d802f02aa1bfc1d64079852604ec004814900f200e48248295143a0fd47ae82df203e43cc1a386c507860cba03cc149001204ec39180d920920a5450e83f51eba0b7c1a3814d027a01e46e4909320921bc414a81031f2e46a41124103852a412494783c70262040a09ec29520921ad42f58f8b027a08920a6c3bf1399021623780850221052699f826102760a7c2f7899f209204f637883c30e2504960428a7f08b9047e5ac8f068233287404fc4d91eb90106240863a8013027c0044015823226d439789b08013002402080150bd604f40a49049052a28741dc92fb0449043659c9282820304340ec40f988ce0df2075c4950bb502ce7e880b280b7199c02d405d8d3a0172012c46f0049030e0618b2681d31d040744097931e025a04cc4950a3901c63688f3c80bb1a4c19f405185f6412a012d2290371005600487b100124294028836500a212dc91c805d00124a6c02080d9004a061c2f5818901d6095c07c81010e420264116814d03fe0a540388e5f002a064c08f41018cbe185c03c40eb80ba00242f580eb01324b7c50e40eb80ba)) (q (ReplayFast.packedGroup 6 0x1dd491a938d249902760078d0680ef02cc7b0406f80ee36f4519807700de370a03ec5bd257101de03790c91bba004403b800f1bc501de5848dd880df03a460480e900fa01bc0748dbc80df01bc2368a990c0212d459c89f5092211ac85983d100ed01be07493a5001201bc08a842727823712037c101014203cc248806f1a6247348e5845f0eda20848c9809d1aa901be080806f020a3712037c0a101e601bc6cc410181e632c4080810519b504062db8c7b008a3374293934727a2404422f823881e7040408a89f501e6371208acc930a4e16a408a8d271fe2052c3b68821260a155a08ac02b008a055c6c3410180120402050c4a30141040624891931b8a16a429387b108d6035c2698dbb19260554080922482073cb40c1810301d90416258821e800b001400f41038c9648fa07ed20926d612d41d79095221503ce23684b1250a13d42e0845700c603cc0d19055022102e61618b67003a02e2074d0c901d103ce25885c1250a41d40098f2281df00246b740e9a21a03a2073c1770962039a076c527276d03a60048de081cf46248c540e58586010206cc0bd016d035e8d2829900f60e2c13d80210406081416f875106aa0d141fd867726aa121438683db0c85026e51389e10136263205dc1530b5a02ea00cc1ff209200e41c9801901da09548794057a27600e402b81708177060c1f380fe814312846ab4095893e025203fc0111a3500d601d80a100fe464401a40a1814201f46e080a180760282052c7070c81028605290a521a60282055c2992295028664d8db100fe00d4892800905060282052c66f00fd014e8c88052814337cc6f28d1d0756376a04ac4a31afd01fe6e480091bea19b4700407d802236fa03cc011190101ce256806f805601fa02ac34705bd014e0088dec8083498c9688f14802b0054020807d0082040a027c6d70da6188a020c0a1002b4324007c00f1be2047c007c015001e025200ac053092a013c2d9800f006a00249a48dcf081a01041528df30e3201544c180c71f2a028c0098161002a379202ac49500120a945018dcf00aa14e40b0829d1fca02944e8940b25aa27c451d83a9149101566e78009207606040da80bb00dd01061488053006a003c02780730156015429c80091be6010441281c4808312540048a0313061c649a48dcf081a16cc093814f00f2010406b81a901b228ec4ee91eb0ace04bc5178a43074228d206cc5391b9e0a1c1ca9071096a3a4a06bc0d914250106501804114b2281450c812f03aa29441ce8a4c80f3373c0a784950012280c4c18719081a16cc0c2817f01ae05dc38c849501b201e44ee40d99b9e0a1c838936b1d25035e0bb80091406032c05382e114b23eb44df89b505fe0be45128a471e2a08c41b58bad0575015614893491c0a00246e78df313061c6420684950b66035c4c187192692373c20689f50012015424a8a0302f602ec93486410ace27c202ace29096a01547c540d78012280c52c9269143205ec9b58e288157003c027805300e64d2464d8dcf0156347205dc4951406272c03cc5670c8101be0c081b500de43fc50a406f830206d450c405596560f72029c04f0b66003c01a80090b8a01546e7840d00de02ec21180d702a61bfc03c87ab14ae126440d88230e461fa43cd8a5914b61c6435a871307a2126c06c8d77096a3bcc0298f4518c5014e23192030b0e014a06cc18300a5035e781866b1d8101e620685b30a4e1bfc52b872314b21c6403c8cfe817701bc027800f00aa373c20680350b8a16cc00480bb09320a9450180d71e061c6452c8fc71ae6060c0778a1881af0a940048499140610a46e7840d0b66149c0a987ab1036035c38c84ab128629643e2864b148e0be44da40d782a646140048c6301863f1c6bb40bb80de013c00780551b9e103401a85c50b66002405d871901ae33ec0a780d90196260c62f8eef096a017c8ff876d0f322e440e8817710c23c5490c846f25ba0be495f8a2481b333ec0a78d7323fe3e3408a40d7817612ac38c85b30012149c0a987ab1036208c3e387710b1a05dc0c180d701b24dac0e240d98196054c3d588230ee204ec8e59071185d035e0a991ff190502ee2d980091e0633fc29381530dfe03ca037c04f001e01546e780091dba01bc0a980bb230a312c0618fc71ac1030e0c1931122be014a05dcedd02a6339c3d588230ee21e6c6d181151d1241c46b04055801e015404ac10300fb19ac6e0406f9d6219ac7704055854600d402785b3001e002402a84991406040c38c84ab00de031c94b814102be04e46f791df1b1e209c7bb406f8e3217142d9806f1ce60602037c07d1431015603980350b8a013c2d9800f001202540818055017633ec9918339075e1ca4655814700dd02ee2d9800901764c8c19c83af0e5238cc0a1806e817716cc004815126460ebc394806f80de281202ac2a300124c8c64d85c50246117c68e87290b66060c0728a1901ae06d40dd902d0716015407e82f70b3209ea04ac5b30e321cb47818cff0a4e01e6019928880e7003c6ed406f877a0f1c0748a6c809f00d40078da08083280c520400f8cde003a014c4950066493c8ff827f028218f45a292d8802b12d443080bb24d2041478b83090c32498a007c015001e00d400486691bc2371c00486691b4a01e48c282a5182e212c07c4015806a171400780090cd2) (ReplayFast.packedGroup 6 0x1d603a8110828b102414082f081371d441f7820e80170e5c0df8179028a002c5e7809a81eb060c04c4005800a03d2034c00500d1043e002810e82af00141da414f800a07720a4c0050db904f6002836c827700145c04139800a373a09bc00519fd04be0028e6882470014680411f800a2f1a08ec005168d046e0028f04823300147804115800a3c22088c0051ccd04160028dda820700145874101800a37c207cc0051be503ce0028dee81df001460840e9800a326a073c0051be903960028b1081b700146d040d9800a2c2a06bc0051b8102de0028f06815f001478140a1800a39aa04fc0051b1d02660028e34812b00147194089800a38a2041c0051de101fe0028de480f3001462a4057800a33c2029c0051ddd012e0028bae8077001477a4025800a36c2008cd1d000b00140258078800b012c0048025000a032c6e340058022012c0028009007600940779191001e360a025c0250096032c0f6404b8096014c2bc80050141012e01d807f012a012a029c00500760d3a025c011016e001601290a5000901268248a1d00ae07fc018c3c1013e088a00fc0db0232020a005c9711419001601d800b001e00240028e008017039c002c66d0cd23724334808900920014214800b003e37fa005c00b0879001602480e5007619a404480050062012c8e4876702063baa025c03b00164c6a002c04901ca002c044803b1d16001474640498cd2014c012400b8cd219b46e480a701d2002c09184bf0066049c21480990cd2022400884a32692375c0a791ff0ece1f1c0258dff03061b34024404b892a4ed43829103001603a404c8669011200444b08ea901b22dd49ed8fa904ba383a005c0e9013219a40448011094600ec9a48e9101ae3bac5d38ba51bae00c40c1814f0092002c8a84049830602340a7937f22a21d9c3b6804900963cb43e38799015e2e4415c864b0ca2101c29740e98cda19a46e480e58cd200948c28ca2813319a43368dc9013216f4012919101ca024429984950cd2022400881bf12c2440c9a493b5177a177c87187050ad21a7c278928702d90396334866d002200948c88cf9230a0392073c011001200948c88dea81cb00948c88dbe81b319a474c40d7807600942d885bb1db6464477540898112002493e8da481ab12648a3919302e102de3348d708113009401a80d5004a022401a409d8a7206b201dc03b0049001608181510ece00140494095a322009202ac0552235009604a8009004a305a031c45f10660a6c0314095804a10b203ed28f01ad018e00e806304f6452413b404d884a1f92012c04d004a01e6337806f80123802026c66d004b00940048dc71c5e00960128fc7004a0134037802f08ce10d44fa800907be01f400880791056084c92f87fb013a003c04a409d802210d40078cf8812b1da43f091ff0876053c2e88b051bad01f606c8079896a2ce407b4025809a01bc03c802500fa025424b809d041203e2050c435001e349204ec435001e360204ad061086a003c69e407d804a01e4026806f08ce011403e93d1086a01fe0078dfe80fb4184073402580fa013403c9061004a01fa03ec06f009a01e483085bd004a02dc1528497005e119c03e81611ec602d4051801709a63f7481b82f90fc2028203ec0111b1a37b42dd93bc80f301bc233812300f201bc21a800f194501e603784670246013403e8b0900f101f6008804d00de27d404a800900f902560268b09002219a467c407d95b233dc03e85bd07d2462c27a846f07fe05dc8ac92670dca4fe2026c04d1f8e002404e804d00de27d407280e9012a00bc2338101054a1264017846720ba05040ac8d210b523f5c2e880f31a1d04062eb9317237634e2074c0e91a4503ce92f80f30ff503a604b80e881e7404429691aa81d300bc250801108ce03a42eb91ba81d32b9c07480b681cb0274026809701ca01bc017846701ce175c97e40e7886a03ca072c06f009a027404b80e50022119c6d28869237a37ac0738d9281d312c407440e580de013404e8097008a128c233842901ca1f7c3f18f2d0ffa493497e925f016e192c2d384b109ea48aa072c02f08ce14f204ec0e5009a01bc04e8d79012e34dc18e80f8813b01bc23380e5008a013404b8101013a119c0228499011a00bc21491030ba210ec4e987df0fc63cb43fe8f91249a497c32581c70f8a15f473641019cde4f4478640e580de0134072855e81d312641dd841f060e0f92072c09d1bf200443348ef9008a02340178467085212c420f85d108761f7c796924d0c961f1429283e4813b128c2508d7a809b0024074806f13ea0274026846701ca02f46d2927b239903962338011014e10d425091cd017a02dc57380e501e7003c6d3404d817a0134008843501e6003c77c40f3897200445d8846705862d9c14882d1003a0814060860d035606c48ba896b03661b94959914c809b02f407984b500222ec49b583af05220b441fb846f02221b94931834904d218b4279804d036d03ce0088bb108ce0396161936b075e0a4416881ab036245d40d98191194a44a40d7409d81d201bc04e80f301ca10d4080800f1a190406008918d19ed03960088c99094210d4237918d162a003c92f87f90f8e039468540f3817a03a204ec01119e6017c21a918b013903a6037846702463284037846702464bfa059c4d302121e0a050c0450ebe))) (q (q (ReplayFast.packedGroup 6 0x4e400480a70536451c0648019002e09ec8a590c1020202247a7877b095e02340128105050205bc017824901dd00be3248a1a800f001c06d81651ce6035c00480a7055a2a342d085a3002e02b47ee80ab07b24b3416f8357000600d404482b5095e002404680a702ae1cac0de809f020203bc01281052256062c12484290eea282416d8a0a800f39cc00f81bf0112035c15a8397095e029c0a3815700ea46543ba87790f1620a404f8101106e4ac42d6800701c60734054858d06d2100c38d83850efe044c03380dd0065009e077847b006e0a3c0688086803f000400f84990112009c021802f232600e402440598bbe42ea024c04500ce0a6c25780a701ba03241cf8fdd055e3d1c3bb8761020a01fc0128f4b01ad00e600f80db0002126401c802f23264ed420f829b0a7e04e42a3807f1f2e0e4c13d8021027e05dc08380e6805f007c00080390a8e029c0b8829b09323f8c38180a3002e00ba021c001011203bc8c280d70cd6039a01cc0011ce612bc01c8043028e03bc04f91850a5a05e406b812d03e2039a021c01f01b500e600f80db008a019c0008e7305363f442578499003e029c07281470066037404f80e70a5a05e48b385b9016208ec070881b070609ec102841f276a029437d86bd0aba154c34f40339ce60a6c1cf8fdd04f60abc1c18f470eea1e2c958809e804f000400480a7004e00c61558f61227600f4810904900620f0417b900e805f05a406e40278002007c0048547014e44ec0b882ab1ec200f4810904903fe00a401880d5057e0bdc099911b004e0d24032402985361c0c01b91850091007e0008003803e035c06989f50b82000c09c816508320a840fa81f901ca068c0af8116800700242e0800301a60e5c94c400381a606640ac857100060fe412f401f801203e401482e10012029c031803321061ddc3b087750fc2007c0178045005210e4059806c80670b840be402985c200d400f800901de00a4231807e805303e484187750fc200bc9ba87730876090c2e88ff30049007e0828f2100030004074401982b23f9419b4005807a0152001c159242a0cda000c0030002029c07980ef000a006403f89fd1466041200cc001000603cc5848028800b00040778029000603cc2de85330112035c8418775000a2c2403f4005892a28cc082846320fd000e04484af0c8a000405380ef0006027c00280d7056a2174142807d0271001600080290006027c29f80ef0056151c04880190eea1da48e5809301b6056c0024019800203bc04484af0052029c79482af052243b400e918b00fe27f400c4003800203bc01580d902060224257802902961c7484887670ed205e4796806921063ca422f80d7055e0a44876801d106601fc0018019a12e0412000c00901f20004019801f012203cc08780190292036c03c809302021d9c8c88f2d00fe03fc8ce8f3302ee0abc7b98175200600848764019a0d2007a000c01f20d200cc07980db02a2007c00084af13ea019c01c8775003100e63b491ff08ee0412000c0330122029c02c84712322456c080814901b6042403c800122c100ce01991911c06003c0734033803e03940b680a7003e00247018105006641a406d80ff01ca27d424a80f7276a12f438280431f51007e00f803500e6002407c80db01ae009414192c507561d9c03f8f2d232202fa00fc07b08e2016401a803900120244053801e80f700d403980330012029c07c80db01ae01fc08880ff028201ec09d4073820a01cc0808e03006a02248c880db01ae01fc77d87750ed203cc8e48477021d01ce01a80db001203e40828e0301e6461c03c84d3218a043a034c02b008a1d7c3ba8a2c805301a4012810101de01cc92a87750fc21da40c580b5011227d425790911ba240040a08143027209fc01484df091e1c4407d8575023a14d2014c029020901ce039809e816b03bc03980b5020101a6080807301de01a405ac02b013e49e40794069a0e6040403980ef011212bc04f80e513ea04140c593db0262424406d827f028201a42e1813921c22c5a039c10100e602d4077802b01b64c443ba876901da041426f90c5018a04a401240eda3fe058c09d40b58a7208740ae85c3092a02d42b984e109b61c140a780e501121914053839521c644cc25e407381e601cc09c80ef02aa00ac0b9809280e703bc03980ed02ee4ccc06d40ed81de02242578aab0ef220a407385272685000e015871d0ed61d843b38f2d09520e1c001884f2659022600480f880f347243b387c71e5a12bc076404389b6276200cca1d209207fc15782c107063d1c79992c9008601e402580890072006401340ed8b5a149c0c180ed0cae46ca088cad51df502de0ef812e8107044405b93cb0105060614d8171039609f2016c02d049242d410c417f881e1024353417d806a03ba0b9c76d104213f40734147828e027a014c7110051041e083919c81eb108c27780f482df10a481440f58382283a03ac0f500e903fe03f9153013d00c68248a1d03fe00c402a40bf81fe040203dc299071601ec05f92048137260404d897c81eb05e407a416d852242ec07b40a585460292094c139027628e2058c789025202c202ac295209228740ff914b07ea01520b4c29124e503de43580f6802b15e400a405b82e6016a02ec69700b9057e101912c8257177c9d340b19e5a1e2405881d70255) (ReplayFast.packedGroup 5 0x5d4080840912ca256c95281b11f95002e3d88104800b001400880ef01b6002c07280770049002e03f80e908c60024214808b024e05448e59331229a1d9c3b584d509ae1fa43b083870216040c07c862f094e4ad43c887c5261217dc2958070800b036c008800b01de00143ae80d71e9601fa002c011001603bc00b80d7000a037c0068139050201fc1248463009900360048e7300fe03e404f8463094e006a002c7e9001a09241038019050204e41c480e909320e7c0518e7300fe09ec0568463008e0014028401b811e14b4040400d80120a6414d8139026e015c23192b51e961d8c3da864f0019005e00880ef002e437403f401985a225dc137837106ee0dfc4bf898102fe262200bc00b01ad004600580110122037c00480ef01b603e48e587670f8e463408085270b5a12ac22c4011896a00244fa80e907ca0a6c8c680171e2a3f7413c8205026a1bdc008401781de002c06b8b3901d201dc012918d096a0f9415780171ce60b5414d82d1096a036c04f810102f6002407c89f5000e06dc073806b0b8a279200bc0db027206040a9800d0a7e1ecc08090110f56039a008c4b500be151434684cb024a08f4931400b9f8e03a416180ef0016017c06d91cb00121d9c07c87c72316040423785ad09560102005c07f0012000e4c180f880030044000801b000603cc24c8009014e007c005829b1fa2451c0518fe50e06005c06e8277263e0b7c1ac85c30032441c8e9809d02563e8200cc5c30536451c00b8fd109321c3c00c8e5f1769002e010816b027205840b38141003e0024053829b01f2035c04f82b5050210240bc800b01360b2407a402182ce036a00fd06101b60a948c284990012029c07780e7004e05040b581610272030c080853307ca01649da80eb0042007a013c2a50b4627d407380e52722144c007401f93ea41848c2870b0e0a15842b3856907ca007c34f835b06960484924401f80ba134427984bc803700940008009014e006c01881388037006c7b0803d0012029c1cb801f01a6015200fc0091ec2029c0f98f61019e00a200dc2a7055600f47b1823e80331a54594400d84920512003c34906a6018404240058ba2006a001c0010006025c00f80050112036c080809f0b5a001c077814d01cd001e8c28002800b000c00289f501ca009a002ce730272036c001828f000a054c29385ad26221dd424c91de8007035c00180070272036c04480bb000b007c0804003806a000c02280ee8007001c00480a700060014012400381ae001c09c829b003204f424c80350006027c14080891e9e1dd43ce82b5106e03bc006802c8007000c080401982b244ec06b8035000e)) (q (ReplayFast.packedGroup 4 0x48341d8400b80160002001c001231a000400480030002002405b800107be0014029400d802603a2003c001000e065c06680b8800f002407c8001000e002e4c1807e800f00044fa88670c0e12d40108009000e11bc005800f07ba005a005c0090002002c8c6801a80170004005800d002a046c00280a0801f0064000400b8002002c41787c1001e0bf49f9400f80b60002005c00b00120036000811513ea020c433846f24c613e400786070bd2008400b400b8002002c00e85c513ea032c077801f2626219c237926309f2181c010872906ba1b9429184d30026296c091811b014200ac0064021800227d41a282cb0219007e00080150076260c037401d80020b0c00080cb003e0084283801d0a2e498c00a80828043008c2e280f114b640741a983450241007e6ff806f0002028408d8109130612ac01d91e91e2a11bc063817724c6048c273814905e5007600080cb0702002c4fa84bb024200041a48353034a45a200dc0b7000a0004057898300a5002e000800b1306120c08f40198016260c08f4017809e45ba009cfc700010046292827704f200741c19085018100369568a8080172ce402540058196151c0df8005020a03bc002800b01b6432406b8639007e03a48e5876d10420544012828301be004c124915d0032134c14c8a810272) (ReplayFast.packedGroup 2 0xe70012000433580f88003035c00080bd01b6002407c800b000603f4000400380020414001800b096a003400380130ece003c3c4809902860b0c148800500220e5408c4013801a001c932809e801f0004322800f001612d40038013000a03dc04a4013800200343b387890286))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29504 : (runProg 6 (evenMask 217) (s29504,get4 s29504 0) p29504).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1366 := (m.upC 26 0 [27, 58] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
  have Z1375 := (m.upC 26 0 [18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [10, 58] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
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
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 50] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [24, 58] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [24, 58] 0 1 (by decide))
  have Z5930 := (m.poolC false [45] [24, 58] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [24] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [24] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [58] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6103 := (m.poolC false [6, 9] [58] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [24] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 15] [58] 0 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [58] 0 0 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6191 := (m.poolC false [9, 29] [58] 0 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6211 := (m.poolC false [9, 45] [58] 0 0 (by decide))
  have Z6213 := (m.poolC false [9, 46] [24] 0 0 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6229 := (m.poolC false [9, 63] [24] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [58] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6383 := (m.poolC false [17, 46] [58] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [58] 0 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [24] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [58] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 46] [58] 0 0 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6597 := (m.poolC false [34, 63] [24] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [58] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h38 h56 h74 h85 h104 h108 h116 h118 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u52 := (R u116 Z2647 116)
  have u117 := (R u118 (R u101 (R u85 Z2736 85) 101) 118)
  have u54 := (R u118 Z2753 118)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s29504 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3694,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z866 65),Z5175,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1606,(R Z6747 u128 128),Z1606,Z1606⟩,⟨(R u116 Z2623 116),(R (R (R Z7292 u10 10) u74 74) u128 128),(R u116 Z2623 116),(R u116 Z2623 116)⟩⟩,⟨⟨Z189,(R Z4016 u8 8),Z189,Z189⟩,⟨Z1106,Z5969,Z1106,Z1106⟩,⟨(R u101 Z1889 101),Z6892,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u57 Z2925 57),Z7510,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R u91 Z548 91),Z4472,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R Z1249 u120 120),(R (R Z6186 u10 10) u74 74),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u108 Z2255 108),(R (R Z7015 u104 104) u128 128),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R Z3179 u54 54),(R Z7803 u104 104),(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨Z732,(R Z4802 u8 8),Z732,Z732⟩,⟨(R u91 Z1430 91),Z6469,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2389,(R Z7166 u128 128),Z2389,Z2389⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3746,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z927,Z5352,Z927,Z927⟩,⟨(R Z1655 u128 128),Z6784,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u116 Z2693 116),(R Z7354 u104 104),(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R Z296 u69 69),Z4128,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1135,(R Z6028 u128 128),Z1135,Z1135⟩,⟨(R u37 Z1961 37),(R (R Z6915 u10 10) u74 74),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2946,Z7552,Z2946,Z2946⟩⟩,⟨⟨(R Z612 u74 74),Z4568,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R Z1328 u10 10),(R (R (R Z6231 u10 10) u74 74) u128 128),(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R u108 Z2274 108),(R (R Z7048 u10 10) u74 74),(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3257⟩,⟨⟨Z759,(R Z4856 u8 8),Z759,Z759⟩,⟨Z1507,Z6562,Z1507,Z1507⟩,⟨Z2432,(R (R (R Z7194 u10 10) u74 74) u104 104),Z2432,Z2432⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3787,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z985,Z5493,Z985,Z985⟩,⟨Z1759,Z6827,Z1759,Z1759⟩,⟨(R (R u118 (R Z2803 u117 117) 118) u120 120),Z7406,(R (R u118 (R Z2803 u117 117) 118) u120 120),(R (R u118 (R Z2803 u117 117) 118) u120 120)⟩⟩,⟨⟨(R Z352 u69 69),Z4252,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u85 Z1176 85),Z6062,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R (R Z2033 u8 8) u38 38),(R Z6945 u128 128),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u121 Z2979 121),(R Z7661 u104 104),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z671,Z4668,Z671,Z671⟩,⟨(R u27 Z1377 27),Z6312,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u101 Z2320 101),Z7084,(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u56 Z3279 56)⟩,⟨⟨Z778,Z5059,Z778,Z778⟩,⟨Z1532,(R Z6608 u104 104),Z1532,Z1532⟩,⟨(R u108 Z2468 108),(R (R (R Z7230 u10 10) u74 74) u104 104),(R u108 Z2468 108),(R u108 Z2468 108)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3866,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u116 Z1028 116),Z5773,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1819,(R Z6858 u104 104),Z1819,Z1819⟩,⟨(R (R Z2854 u117 117) u120 120),Z7455,(R (R Z2854 u117 117) u120 120),(R (R Z2854 u117 117) u120 120)⟩⟩,⟨⟨Z406,Z4368,Z406,Z406⟩,⟨Z1201,(R Z6100 u128 128),Z1201,Z1201⟩,⟨(R u108 Z2155 108),Z6986,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R (R Z3076 u44 44) u52 52),(R Z7746 u104 104),(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨Z706,(R Z4755 u8 8),Z706,Z706⟩,⟨(R u27 Z1396 27),(R Z6369 u104 104),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2365,(R Z7129 u104 104),Z2365,Z2365⟩,Z3353⟩,⟨⟨Z815,Z5104,Z815,Z815⟩,⟨(R u27 Z1554 27),Z6721,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u116 Z2570 116),(R (R Z7255 u10 10) u74 74),(R u116 Z2570 116),(R u116 Z2570 116)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3712,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z884,Z5203,Z884,Z884⟩,⟨Z1620,(R (R Z6752 u10 10) u74 74),Z1620,Z1620⟩,⟨Z2632,Z7311,Z2632,Z2632⟩⟩,⟨⟨Z193,(R Z4032 u8 8),Z193,Z193⟩,⟨(R (R Z1117 u21 21) u54 54),Z5990,(R (R Z1117 u21 21) u54 54),(R (R Z1117 u21 21) u54 54)⟩,⟨(R u101 Z1895 101),Z6899,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u121 Z2931 121),(R Z7523 u104 104),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z565,Z4512,Z565,Z565⟩,⟨(R Z1253 u120 120),(R (R Z6197 u10 10) u74 74),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u108 Z2260 108),Z7029,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨Z3194,(R (R Z7811 u104 104) u128 128),Z3194,Z3194⟩⟩,⟨⟨Z738,(R Z4810 u8 8),Z738,Z738⟩,⟨(R u85 Z1475 85),Z6497,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2403,(R (R Z7177 u10 10) u74 74),Z2403,Z2403⟩,Z3441⟩⟩,⟨⟨⟨Z35,Z3754,Z35,Z35⟩,⟨Z933,Z5431,Z933,Z933⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6794,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u116 Z2697 116),(R Z7362 u104 104),(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R Z321 u8 8),Z4164,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u118 Z1139 118),(R (R Z6036 u10 10) u74 74),(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R u37 Z1971 37),Z6923,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u57 Z2951 57),(R Z7560 u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z640,Z4588,Z640,Z640⟩,⟨Z1351,(R Z6261 u104 104),Z1351,Z1351⟩,⟨(R u37 Z2281 37),Z7057,(R u37 Z2281 37),(R u37 Z2281 37)⟩,(R Z3262 u128 128)⟩,⟨⟨Z764,(R Z4865 u8 8),Z764,Z764⟩,⟨Z1517,(R Z6568 u128 128),Z1517,Z1517⟩,⟨Z2437,(R (R Z7203 u10 10) u74 74),Z2437,Z2437⟩,Z3514⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3805,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1001,Z5607,Z1001,Z1001⟩,⟨Z1765,Z6839,Z1765,Z1765⟩,⟨(R u56 Z2808 56),(R Z7426 u104 104),(R u56 Z2808 56),(R u56 Z2808 56)⟩⟩,⟨⟨Z384,Z4288,Z384,Z384⟩,⟨Z1181,Z6068,Z1181,Z1181⟩,⟨(R u121 Z2096 121),(R Z6951 u104 104),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2999,Z7680,Z2999,Z2999⟩⟩,⟨⟨Z679,Z4688,Z679,Z679⟩,⟨(R u91 Z1381 91),Z6325,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2330,Z7090,Z2330,Z2330⟩,(R u56 Z3284 56)⟩,⟨⟨Z790,Z5070,Z790,Z790⟩,⟨Z1537,(R (R Z6625 u104 104) u128 128),Z1537,Z1537⟩,⟨(R u57 Z2499 57),(R (R (R Z7237 u10 10) u74 74) u128 128),(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3578⟩⟩,⟨⟨⟨Z161,Z3881,Z161,Z161⟩,⟨(R u116 Z1033 116),Z5850,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R (R Z1844 u44 44) u52 52),Z6872,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u56 Z2867 56),(R Z7466 u104 104),(R u56 Z2867 56),(R u56 Z2867 56)⟩⟩,⟨⟨(R u65 Z443 65),Z4400,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u56 Z1210 56),Z6114,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z2188,Z6995,Z2188,Z2188⟩,⟨(R u57 Z3112 57),Z7761,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z713,(R Z4761 u8 8),Z713,Z713⟩,⟨(R u27 Z1400 27),Z6380,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2374,(R Z7136 u128 128),Z2374,Z2374⟩,Z3373⟩,⟨⟨Z820,Z5135,Z820,Z820⟩,⟨(R u27 Z1565 27),Z6726,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u118 (R u116 Z2579 116) 118),(R (R Z7260 u10 10) u74 74),(R u118 (R u116 Z2579 116) 118),(R u118 (R u116 Z2579 116) 118)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3718,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z896,Z5215,Z896,Z896⟩,⟨Z1635,(R (R (R Z6756 u10 10) u74 74) u104 104),Z1635,Z1635⟩,⟨(R u116 Z2676 116),Z7333,(R u116 Z2676 116),(R u116 Z2676 116)⟩⟩,⟨⟨Z247,Z4052,Z247,Z247⟩,⟨(R u118 (R u85 Z1125 85) 118),(R Z6000 u104 104),(R u118 (R u85 Z1125 85) 118),(R u118 (R u85 Z1125 85) 118)⟩,⟨(R u118 (R u101 Z1937 101) 118),(R (R Z6903 u10 10) u74 74),(R u118 (R u101 Z1937 101) 118),(R u118 (R u101 Z1937 101) 118)⟩,⟨(R u121 Z2935 121),(R Z7530 u128 128),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R (R Z588 u10 10) u44 44),Z4528,(R (R Z588 u10 10) u44 44),(R (R Z588 u10 10) u44 44)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R (R Z6204 u10 10) u74 74) u104 104),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2266 108),(R (R Z7038 u10 10) u74 74),(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u118 Z3204 118),(R Z7842 u128 128),(R u118 Z3204 118),(R u118 Z3204 118)⟩⟩,⟨⟨Z747,(R Z4828 u8 8),Z747,Z747⟩,⟨(R u85 Z1487 85),Z6525,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2409,(R (R Z7182 u10 10) u74 74),Z2409,Z2409⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3775,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u27 Z941 27),Z5443,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6800,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u37 Z2714 37),(R Z7369 u128 128),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z326,Z4188,Z326,Z326⟩,⟨Z1154,Z6043,Z1154,Z1154⟩,⟨(R u101 Z1995 101),Z6934,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u57 Z2955 57),(R Z7644 u104 104),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z648,Z4616,Z648,Z648⟩,⟨(R Z1357 u74 74),Z6293,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u37 Z2291 37),Z7070,(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3270⟩,⟨⟨Z770,(R Z4886 u8 8),Z770,Z770⟩,⟨Z1522,Z6580,Z1522,Z1522⟩,⟨Z2444,(R (R (R Z7207 u10 10) u74 74) u104 104),Z2444,Z2444⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3830,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1014 u52 52),Z5692,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1788,Z6846,Z1788,Z1788⟩,⟨(R u56 Z2815 56),Z7438,(R u56 Z2815 56),(R u56 Z2815 56)⟩⟩,⟨⟨Z391,Z4312,Z391,Z391⟩,⟨(R u85 Z1186 85),Z6084,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z2112,(R Z6958 u128 128),Z2112,Z2112⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7703,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z686,Z4708,Z686,Z686⟩,⟨(R u91 Z1387 91),Z6344,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2345,(R Z7110 u104 104),Z2345,Z2345⟩,Z3321⟩,⟨⟨(R Z803 u8 8),Z5077,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1541,(R Z6710 u128 128),Z1541,Z1541⟩,⟨Z2541,(R (R Z7242 u10 10) u74 74),Z2541,Z2541⟩,Z3593⟩⟩,⟨⟨⟨Z173,(R Z3980 u8 8),Z173,Z173⟩,⟨(R u85 Z1070 85),Z5894,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u108 Z1853 108),(R Z6883 u128 128),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u56 (R (R Z2880 u52 52) u54 54) 56),(R Z7478 u128 128),(R u56 (R (R Z2880 u52 52) u54 54) 56),(R u56 (R (R Z2880 u52 52) u54 54) 56)⟩⟩,⟨⟨(R u27 Z515 27),Z4428,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R Z1222 u8 8),(R Z6168 u128 128),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u108 Z2197 108),(R Z7001 u104 104),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z3138 121),(R Z7771 u104 104),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R Z720 u74 74),(R Z4770 u8 8),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u91 Z1422 91),Z6394,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2378,(R Z7144 u128 128),Z2378,Z2378⟩,Z3380⟩,⟨⟨Z825,Z5147,Z825,Z825⟩,⟨(R u91 Z1585 91),Z6734,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u118 Z2585 118),(R (R (R Z7267 u10 10) u74 74) u104 104),(R u118 Z2585 118),(R u118 Z2585 118)⟩,Z3658⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3724,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z906,Z5297,Z906,Z906⟩,⟨Z1646,(R (R (R Z6763 u10 10) u74 74) u128 128),Z1646,Z1646⟩,⟨(R u116 Z2683 116),Z7341,(R u116 Z2683 116),(R u116 Z2683 116)⟩⟩,⟨⟨(R Z272 u38 38),Z4112,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u118 (R u85 Z1130 85) 118),Z6022,(R u118 (R u85 Z1130 85) 118),(R u118 (R u85 Z1130 85) 118)⟩,⟨(R u118 (R u101 Z1941 101) 118),(R (R Z6908 u10 10) u74 74),(R u118 (R u101 Z1941 101) 118),(R u118 (R u101 Z1941 101) 118)⟩,⟨(R u121 Z2941 121),(R Z7538 u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u108 Z600 108),Z4548,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z6225 u10 10) u74 74),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2270 108),(R (R Z7043 u10 10) u74 74),(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z3219⟩,⟨⟨Z754,(R Z4844 u8 8),Z754,Z754⟩,⟨Z1501,(R Z6538 u104 104),Z1501,Z1501⟩,⟨Z2427,(R (R Z7190 u10 10) u74 74),Z2427,Z2427⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3782,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u91 Z967 91),Z5462,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z1734 u38 38),Z6820,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u118 Z2799 118),Z7399,(R u118 Z2799 118),(R u118 Z2799 118)⟩⟩,⟨⟨(R Z347 u69 69),Z4224,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1168,Z6055,Z1168,Z1168⟩,⟨(R u101 Z1999 101),(R Z6938 u104 104),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u121 Z2975 121),(R Z7652 u104 104),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R Z666 u69 69),Z4644,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u27 Z1367 27),Z6305,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u101 Z2311 101),Z7077,(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3274⟩,⟨⟨Z774,(R Z4901 u8 8),Z774,Z774⟩,⟨Z1527,(R Z6597 u128 128),Z1527,Z1527⟩,⟨Z2451,(R (R (R Z7214 u10 10) u74 74) u128 128),Z2451,Z2451⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3858,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u116 Z1022 116),Z5737,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1813,Z6851,Z1813,Z1813⟩,⟨Z2824,Z7448,Z2824,Z2824⟩⟩,⟨⟨(R Z402 u104 104),Z4344,(R Z402 u104 104),(R Z402 u104 104)⟩,⟨(R u85 Z1190 85),Z6096,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R (R Z2140 u10 10) u44 44),Z6976,(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7739,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z699,(R Z4741 u8 8),Z699,Z699⟩,⟨(R u91 Z1391 91),Z6357,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2353 u38 38),Z7118,(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3339⟩,⟨⟨Z811,Z5088,Z811,Z811⟩,⟨Z1547,Z6715,Z1547,Z1547⟩,⟨(R (R Z2563 u52 52) u54 54),(R (R Z7248 u10 10) u74 74),(R (R Z2563 u52 52) u54 54),(R (R Z2563 u52 52) u54 54)⟩,Z3603⟩⟩,⟨⟨⟨Z184,(R Z4000 u8 8),Z184,Z184⟩,⟨(R (R u85 (R Z1092 u69 69) 85) u117 117),Z5956,(R (R u85 (R Z1092 u69 69) 85) u117 117),(R (R u85 (R Z1092 u69 69) 85) u117 117)⟩,⟨(R u116 Z1860 116),Z6887,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u57 Z2916 57),Z7502,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u27 Z528 27),Z4448,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨Z1235,(R (R Z6175 u10 10) u74 74),Z1235,Z1235⟩,⟨(R u108 Z2205 108),(R Z7008 u128 128),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R Z3155 u117 117),(R Z7786 u128 128),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z726,(R Z4788 u8 8),Z726,Z726⟩,⟨(R u91 Z1426 91),Z6456,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2382,Z7158,Z2382,Z2382⟩,Z3386⟩,⟨⟨Z829,Z5163,Z829,Z829⟩,⟨(R u91 Z1592 91),(R Z6740 u104 104),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2615 u52 52),(R (R Z7281 u10 10) u74 74),(R Z2615 u52 52),(R Z2615 u52 52)⟩,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3696,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u85 (R u65 Z868 65) 85),Z5176,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1614,(R (R Z6748 u10 10) u74 74),Z1614,Z1614⟩,⟨(R u116 Z2626 116),Z7296,(R u116 Z2626 116),(R u116 Z2626 116)⟩⟩,⟨⟨Z190,(R Z4020 u8 8),Z190,Z190⟩,⟨Z1107,Z5973,Z1107,Z1107⟩,⟨(R u101 Z1890 101),(R Z6893 u104 104),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u57 Z2926 57),Z7512,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u91 Z554 91),Z4488,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R Z1250 u120 120),(R (R Z6187 u10 10) u74 74),(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R u108 Z2257 108),Z7022,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R Z3183 u54 54),(R Z7806 u104 104),(R Z3183 u54 54),(R Z3183 u54 54)⟩⟩,⟨⟨Z733,(R Z4803 u8 8),Z733,Z733⟩,⟨Z1447,Z6472,Z1447,Z1447⟩,⟨Z2392,(R Z7172 u128 128),Z2392,Z2392⟩,Z3436⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3749,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z930,Z5381,Z930,Z930⟩,⟨(R Z1656 u128 128),(R Z6785 u104 104),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R (R u116 Z2694 116) u120 120),Z7356,(R (R u116 Z2694 116) u120 120),(R (R u116 Z2694 116) u120 120)⟩⟩,⟨⟨(R Z297 u69 69),Z4140,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u118 Z1136 118),Z6030,(R u118 Z1136 118),(R u118 Z1136 118)⟩,⟨(R u37 Z1962 37),(R (R (R Z6916 u10 10) u74 74) u128 128),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u57 Z2947 57),Z7555,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z619,Z4572,Z619,Z619⟩,⟨Z1329,(R (R (R Z6232 u10 10) u74 74) u128 128),Z1329,Z1329⟩,⟨(R u108 Z2275 108),(R (R Z7051 u10 10) u74 74),(R u108 Z2275 108),(R u108 Z2275 108)⟩,(R Z3258 u128 128)⟩,⟨⟨Z760,(R Z4857 u8 8),Z760,Z760⟩,⟨Z1509,Z6564,Z1509,Z1509⟩,⟨Z2433,(R (R Z7196 u10 10) u74 74),Z2433,Z2433⟩,Z3508⟩⟩,⟨⟨⟨Z88,Z3789,Z88,Z88⟩,⟨Z989,Z5508,Z989,Z989⟩,⟨Z1760,Z6829,Z1760,Z1760⟩,⟨(R u118 (R Z2804 u117 117) 118),Z7409,(R u118 (R Z2804 u117 117) 118),(R u118 (R Z2804 u117 117) 118)⟩⟩,⟨⟨Z380,Z4256,Z380,Z380⟩,⟨(R u85 Z1177 85),Z6063,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u57 Z2067 57),Z6947,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2980 121),(R Z7662 u104 104),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z673,Z4669,Z673,Z673⟩,⟨(R u91 Z1378 91),Z6316,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 Z2322 101),Z7085,(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u56 Z3281 56)⟩,⟨⟨Z781,Z5062,Z781,Z781⟩,⟨Z1533,(R Z6611 u104 104),Z1533,Z1533⟩,⟨(R u108 Z2474 108),(R (R Z7232 u10 10) u74 74),(R u108 Z2474 108),(R u108 Z2474 108)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3868,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1029,Z5778,Z1029,Z1029⟩,⟨Z1822,(R Z6861 u104 104),Z1822,Z1822⟩,⟨(R (R Z2855 u117 117) u120 120),(R Z7460 u128 128),(R (R Z2855 u117 117) u120 120),(R (R Z2855 u117 117) u120 120)⟩⟩,⟨⟨(R u1 Z417 1),Z4372,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1202,(R (R Z6101 u10 10) u74 74),Z1202,Z1202⟩,⟨(R u108 Z2157 108),Z6990,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u116 (R u108 Z3092 108) 116),Z7754,(R u116 (R u108 Z3092 108) 116),(R u116 (R u108 Z3092 108) 116)⟩⟩,⟨⟨Z707,(R Z4756 u8 8),Z707,Z707⟩,⟨(R u27 Z1397 27),(R Z6370 u104 104),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2367,Z7131,Z2367,Z2367⟩,Z3357⟩,⟨⟨Z817,Z5116,Z817,Z817⟩,⟨(R u27 Z1559 27),Z6722,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u116 Z2571 116),(R (R (R Z7256 u10 10) u74 74) u128 128),(R u116 Z2571 116),(R u116 Z2571 116)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3713,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z887,Z5207,Z887,Z887⟩,⟨Z1621,(R (R Z6753 u10 10) u74 74),Z1621,Z1621⟩,⟨Z2639,(R Z7312 u104 104),Z2639,Z2639⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),(R Z4040 u8 8),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u85 Z1122 85),Z5992,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u101 Z1898 101),(R Z6900 u128 128),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u121 Z2932 121),Z7525,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z570,Z4516,Z570,Z570⟩,⟨Z1254,(R (R (R Z6201 u10 10) u74 74) u104 104),Z1254,Z1254⟩,⟨(R u108 Z2261 108),(R Z7030 u128 128),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u118 Z3201 118),(R (R Z7817 u104 104) u128 128),(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩,⟨⟨Z739,(R Z4812 u8 8),Z739,Z739⟩,⟨(R u85 Z1481 85),Z6499,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2404,(R (R Z7178 u10 10) u74 74),Z2404,Z2404⟩,Z3443⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3756,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z934,Z5432,Z934,Z934⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6796,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R (R u116 Z2698 116) u120 120),Z7364,(R (R u116 Z2698 116) u120 120),(R (R u116 Z2698 116) u120 120)⟩⟩,⟨⟨(R Z322 u8 8),Z4168,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u118 Z1140 118),Z6038,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u37 Z1972 37),(R Z6924 u104 104),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u57 Z2952 57),(R Z7566 u128 128),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z642,Z4592,Z642,Z642⟩,⟨(R Z1354 u74 74),(R Z6264 u104 104),(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u37 Z2284 37),(R Z7060 u104 104),(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3263⟩,⟨⟨Z765,(R Z4867 u8 8),Z765,Z765⟩,⟨Z1519,(R Z6570 u104 104),Z1519,Z1519⟩,⟨Z2438,(R (R Z7204 u10 10) u74 74),Z2438,Z2438⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3823,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1003,Z5616,Z1003,Z1003⟩,⟨Z1773,(R Z6840 u104 104),Z1773,Z1773⟩,⟨(R u56 Z2810 56),Z7428,(R u56 Z2810 56),(R u56 Z2810 56)⟩⟩,⟨⟨Z385,Z4292,Z385,Z385⟩,⟨Z1182,(R Z6070 u104 104),Z1182,Z1182⟩,⟨(R u121 Z2102 121),Z6953,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7688,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z680,Z4692,Z680,Z680⟩,⟨(R u91 Z1382 91),Z6328,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2333,(R Z7094 u128 128),Z2333,Z2333⟩,Z3287⟩,⟨⟨Z796,Z5072,Z796,Z796⟩,⟨Z1538,(R (R Z6627 u104 104) u128 128),Z1538,Z1538⟩,⟨(R u121 Z2516 121),(R (R Z7238 u10 10) u74 74),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3579⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3883,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u116 Z1034 116),Z5851,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u108 Z1846 108),(R Z6873 u128 128),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u56 Z2868 56),(R (R Z7467 u104 104) u128 128),(R u56 Z2868 56),(R u56 Z2868 56)⟩⟩,⟨⟨(R u65 Z447 65),Z4412,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u56 Z1214 56),Z6132,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R Z2193 u44 44),Z6996,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u57 Z3123 57),(R Z7762 u128 128),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨Z717,(R Z4762 u8 8),Z717,Z717⟩,⟨(R u27 Z1402 27),Z6383,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2375,Z7139,Z2375,Z2375⟩,Z3375⟩,⟨⟨Z821,Z5141,Z821,Z821⟩,⟨(R u27 Z1570 27),Z6729,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u118 (R u116 Z2580 116) 118),(R (R Z7263 u10 10) u74 74),(R u118 (R u116 Z2580 116) 118),(R u118 (R u116 Z2580 116) 118)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3719,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z898,Z5221,Z898,Z898⟩,⟨Z1640,(R (R Z6758 u10 10) u74 74),Z1640,Z1640⟩,⟨(R u116 Z2677 116),Z7334,(R u116 Z2677 116),(R u116 Z2677 116)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z4080,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u85 Z1127 85),Z6008,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u101 Z1938 101),(R (R Z6905 u10 10) u74 74),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u121 Z2937 121),(R Z7531 u104 104),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R (R Z589 u10 10) u44 44),Z4532,(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z6209 u10 10) u74 74),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2267 108),(R (R Z7039 u10 10) u74 74),(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R Z3207 u128 128),(R Z7848 u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z749,(R Z4831 u8 8),Z749,Z749⟩,⟨(R u85 Z1493 85),Z6528,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2414,(R (R Z7186 u10 10) u74 74),Z2414,Z2414⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3776,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u27 Z945 27),Z5452,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6804,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R (R Z2722 u21 21) u54 54),(R Z7371 u104 104),(R (R Z2722 u21 21) u54 54),(R (R Z2722 u21 21) u54 54)⟩⟩,⟨⟨Z332,Z4204,Z332,Z332⟩,⟨Z1156,Z6046,Z1156,Z1156⟩,⟨(R u101 Z1996 101),Z6935,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u57 Z2956 57),Z7646,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z650,Z4620,Z650,Z650⟩,⟨(R Z1358 u74 74),Z6296,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u101 Z2304 101),Z7072,(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3271⟩,⟨⟨Z771,(R Z4887 u8 8),Z771,Z771⟩,⟨Z1524,Z6583,Z1524,Z1524⟩,⟨Z2445,(R (R Z7209 u10 10) u74 74),Z2445,Z2445⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3835,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1016,Z5710,Z1016,Z1016⟩,⟨Z1789,(R Z6847 u128 128),Z1789,Z1789⟩,⟨Z2817,Z7442,Z2817,Z2817⟩⟩,⟨⟨Z393,Z4316,Z393,Z393⟩,⟨(R u85 Z1187 85),Z6093,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨Z2117,Z6972,Z2117,Z2117⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7721,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z687,Z4724,Z687,Z687⟩,⟨(R u91 Z1388 91),(R Z6345 u128 128),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2348,Z7112,Z2348,Z2348⟩,Z3322⟩,⟨⟨Z805,Z5079,Z805,Z805⟩,⟨Z1542,(R Z6712 u128 128),Z1542,Z1542⟩,⟨Z2551,(R (R Z7243 u10 10) u74 74),Z2551,Z2551⟩,Z3595⟩⟩,⟨⟨⟨Z174,(R Z3984 u8 8),Z174,Z174⟩,⟨(R u85 Z1073 85),Z5930,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u116 Z1854 116),(R (R Z6884 u10 10) u74 74),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u56 (R (R Z2881 u52 52) u54 54) 56),Z7481,(R u56 (R (R Z2881 u52 52) u54 54) 56),(R u56 (R (R Z2881 u52 52) u54 54) 56)⟩⟩,⟨⟨(R u27 Z518 27),Z4432,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1229,(R (R Z6169 u10 10) u74 74),Z1229,Z1229⟩,⟨(R u108 Z2198 108),Z7003,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u121 Z3143 121),(R Z7774 u104 104),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z721,(R Z4773 u8 8),Z721,Z721⟩,⟨(R u91 Z1423 91),(R Z6398 u128 128),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2379,(R Z7146 u104 104),Z2379,Z2379⟩,Z3382⟩,⟨⟨Z826,Z5156,Z826,Z826⟩,⟨(R u91 Z1586 91),Z6736,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u118 Z2586 118),(R (R (R Z7270 u10 10) u74 74) u104 104),(R u118 Z2586 118),(R u118 Z2586 118)⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3742,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z907,Z5326,Z907,Z907⟩,⟨Z1649,Z6769,Z1649,Z1649⟩,⟨(R u116 Z2687 116),Z7343,(R u116 Z2687 116),(R u116 Z2687 116)⟩⟩,⟨⟨Z287,Z4116,Z287,Z287⟩,⟨(R u118 (R u85 Z1131 85) 118),Z6024,(R u118 (R u85 Z1131 85) 118),(R u118 (R u85 Z1131 85) 118)⟩,⟨Z1958,(R (R (R Z6909 u10 10) u74 74) u104 104),Z1958,Z1958⟩,⟨(R u121 Z2943 121),(R Z7540 u104 104),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u108 Z609 108),Z4552,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z6228 u10 10) u74 74),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2271 108),(R (R Z7044 u10 10) u74 74),(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3225⟩,⟨⟨Z755,(R Z4849 u8 8),Z755,Z755⟩,⟨Z1504,(R Z6540 u104 104),Z1504,Z1504⟩,⟨Z2429,(R (R Z7191 u10 10) u74 74),Z2429,Z2429⟩,Z3475⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3783,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u91 Z973 91),Z5463,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R Z1735 u38 38),(R Z6821 u104 104),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R (R u118 (R Z2800 u117 117) 118) u120 120),Z7401,(R (R u118 (R Z2800 u117 117) 118) u120 120),(R (R u118 (R Z2800 u117 117) 118) u120 120)⟩⟩,⟨⟨(R Z348 u69 69),Z4228,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R Z1169 u21 21),Z6056,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u101 Z2000 101),Z6940,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u121 Z2976 121),Z7654,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z668 u69 69),Z4648,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u27 Z1369 27),Z6309,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u101 Z2313 101),Z7080,(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u56 Z3275 56)⟩,⟨⟨Z775,(R Z4902 u8 8),Z775,Z775⟩,⟨Z1528,(R Z6599 u128 128),Z1528,Z1528⟩,⟨Z2455,(R (R Z7227 u10 10) u74 74),Z2455,Z2455⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3859,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u116 Z1025 116),Z5751,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1814,Z6854,Z1814,Z1814⟩,⟨Z2850,Z7451,Z2850,Z2850⟩⟩,⟨⟨(R Z403 u104 104),Z4348,(R Z403 u104 104),(R Z403 u104 104)⟩,⟨Z1193,(R Z6097 u128 128),Z1193,Z1193⟩,⟨(R u108 Z2144 108),Z6977,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨Z3052,(R Z7740 u128 128),Z3052,Z3052⟩⟩,⟨⟨Z700,(R Z4752 u8 8),Z700,Z700⟩,⟨(R u91 Z1392 91),Z6362,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2354 u38 38),Z7119,(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3341⟩,⟨⟨Z812,Z5099,Z812,Z812⟩,⟨Z1548,Z6717,Z1548,Z1548⟩,⟨(R (R Z2564 u52 52) u54 54),(R (R (R Z7249 u10 10) u74 74) u104 104),(R (R Z2564 u52 52) u54 54),(R (R Z2564 u52 52) u54 54)⟩,Z3613⟩⟩,⟨⟨⟨Z185,(R Z4004 u8 8),Z185,Z185⟩,⟨(R (R u85 (R Z1093 u69 69) 85) u117 117),(R (R Z5961 u10 10) u74 74),(R (R u85 (R Z1093 u69 69) 85) u117 117),(R (R u85 (R Z1093 u69 69) 85) u117 117)⟩,⟨(R u116 (R u108 Z1864 108) 116),Z6889,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨(R u57 Z2918 57),Z7503,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u27 Z531 27),Z4460,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1238,(R (R Z6177 u10 10) u74 74),Z1238,Z1238⟩,⟨Z2222,(R Z7010 u104 104),Z2222,Z2222⟩,⟨Z3158,Z7789,Z3158,Z3158⟩⟩,⟨⟨Z728,(R Z4794 u8 8),Z728,Z728⟩,⟨(R u91 Z1427 91),Z6457,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2383,Z7161,Z2383,Z2383⟩,Z3390⟩,⟨⟨Z830,Z5165,Z830,Z830⟩,⟨(R u91 Z1596 91),Z6742,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2616 u52 52),(R (R (R Z7282 u10 10) u74 74) u128 128),(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3708,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u85 (R u65 Z875 65) 85),Z5177,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1616,(R (R Z6749 u10 10) u74 74),Z1616,Z1616⟩,⟨(R u116 Z2627 116),(R Z7299 u104 104),(R u116 Z2627 116),(R u116 Z2627 116)⟩⟩,⟨⟨Z191,(R Z4024 u8 8),Z191,Z191⟩,⟨Z1109,Z5976,Z1109,Z1109⟩,⟨(R u101 Z1891 101),Z6895,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u57 Z2929 57),Z7513,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u91 Z557 91),Z4504,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1251 u120 120),(R (R Z6189 u10 10) u74 74),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u108 Z2258 108),Z7025,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u118 Z3192 118),(R (R Z7807 u104 104) u128 128),(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩,⟨⟨Z734,(R Z4806 u8 8),Z734,Z734⟩,⟨(R Z1469 u21 21),Z6476,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2395,(R (R Z7173 u10 10) u74 74),Z2395,Z2395⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3750,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z931,Z5402,Z931,Z931⟩,⟨(R Z1657 u128 128),Z6791,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R (R u116 Z2695 116) u120 120),Z7360,(R (R u116 Z2695 116) u120 120),(R (R u116 Z2695 116) u120 120)⟩⟩,⟨⟨(R Z298 u69 69),Z4148,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u118 Z1137 118),Z6032,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R u37 Z1969 37),Z6917,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u57 Z2949 57),(R Z7556 u128 128),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z621,Z4580,Z621,Z621⟩,⟨(R Z1330 u10 10),Z6233,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2276,(R (R (R Z7052 u10 10) u74 74) u128 128),Z2276,Z2276⟩,(R Z3259 u128 128)⟩,⟨⟨Z761,(R Z4858 u8 8),Z761,Z761⟩,⟨Z1510,(R Z6565 u128 128),Z1510,Z1510⟩,⟨Z2434,(R (R Z7200 u10 10) u74 74),Z2434,Z2434⟩,Z3509⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3791,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z992,Z5550,Z992,Z992⟩,⟨Z1761,Z6833,Z1761,Z1761⟩,⟨Z2806,(R Z7410 u128 128),Z2806,Z2806⟩⟩,⟨⟨Z381,Z4264,Z381,Z381⟩,⟨(R u85 Z1178 85),Z6064,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u57 Z2074 57),Z6949,(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u121 Z2981 121),Z7673,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z674,Z4672,Z674,Z674⟩,⟨(R u91 Z1379 91),(R Z6317 u104 104),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2325,Z7086,Z2325,Z2325⟩,(R u56 Z3282 56)⟩,⟨⟨Z783,Z5065,Z783,Z783⟩,⟨Z1534,(R Z6621 u104 104),Z1534,Z1534⟩,⟨(R (R Z2485 u104 104) u128 128),(R (R Z7233 u10 10) u74 74),(R (R Z2485 u104 104) u128 128),(R (R Z2485 u104 104) u128 128)⟩,Z3575⟩⟩,⟨⟨⟨Z139,Z3873,Z139,Z139⟩,⟨(R u116 Z1030 116),Z5782,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1825,(R (R Z6862 u104 104) u128 128),Z1825,Z1825⟩,⟨(R (R Z2856 u117 117) u120 120),(R Z7462 u104 104),(R (R Z2856 u117 117) u120 120),(R (R Z2856 u117 117) u120 120)⟩⟩,⟨⟨(R u1 Z424 1),Z4380,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u56 Z1205 56),(R (R Z6103 u10 10) u74 74),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R Z2168 u74 74),Z6992,(R Z2168 u74 74),(R Z2168 u74 74)⟩,⟨(R u116 (R u108 Z3098 108) 116),Z7757,(R u116 (R u108 Z3098 108) 116),(R u116 (R u108 Z3098 108) 116)⟩⟩,⟨⟨Z711,(R Z4757 u8 8),Z711,Z711⟩,⟨(R u27 Z1398 27),(R Z6372 u104 104),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2369,Z7132,Z2369,Z2369⟩,Z3359⟩,⟨⟨Z818,Z5126,Z818,Z818⟩,⟨(R u27 Z1560 27),(R Z6723 u104 104),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u118 Z2574 118),(R (R (R Z7257 u10 10) u74 74) u104 104),(R u118 Z2574 118),(R u118 Z2574 118)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3715,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z890,Z5208,Z890,Z890⟩,⟨Z1622,(R (R Z6754 u10 10) u74 74),Z1622,Z1622⟩,⟨Z2646,Z7315,Z2646,Z2646⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),(R Z4044 u8 8),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u85 Z1123 85),Z5994,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u117 117),(R (R Z6901 u10 10) u74 74),(R (R u101 (R Z1904 u69 69) 101) u117 117),(R (R u101 (R Z1904 u69 69) 101) u117 117)⟩,⟨(R u121 Z2933 121),Z7526,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z582,Z4520,Z582,Z582⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R (R Z6202 u10 10) u74 74) u104 104),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2263 108),(R Z7036 u128 128),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u118 Z3202 118),Z7835,(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩,⟨⟨Z742,(R Z4815 u8 8),Z742,Z742⟩,⟨(R u85 Z1482 85),Z6509,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2406,(R (R Z7179 u10 10) u74 74),Z2406,Z2406⟩,Z3446⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3757,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z935,Z5441,Z935,Z935⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6797,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R (R u116 Z2699 116) u120 120),Z7365,(R (R u116 Z2699 116) u120 120),(R (R u116 Z2699 116) u120 120)⟩⟩,⟨⟨(R Z323 u8 8),Z4180,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u118 Z1141 118),Z6040,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R u37 Z1973 37),Z6926,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u57 Z2953 57),Z7633,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z643,Z4596,Z643,Z643⟩,⟨Z1355,Z6269,Z1355,Z1355⟩,⟨(R u37 Z2285 37),Z7063,(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u56 Z3266 56)⟩,⟨⟨Z766,(R Z4869 u8 8),Z766,Z766⟩,⟨Z1520,(R Z6571 u104 104),Z1520,Z1520⟩,⟨Z2439,(R (R Z7205 u10 10) u74 74),Z2439,Z2439⟩,Z3539⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3828,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1011 u52 52),Z5637,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1786,Z6842,Z1786,Z1786⟩,⟨(R u56 Z2811 56),Z7432,(R u56 Z2811 56),(R u56 Z2811 56)⟩⟩,⟨⟨Z387,Z4304,Z387,Z387⟩,⟨Z1183,(R Z6072 u104 104),Z1183,Z1183⟩,⟨(R u121 Z2106 121),Z6954,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7695,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z681,Z4700,Z681,Z681⟩,⟨(R u91 Z1383 91),Z6341,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2341,Z7108,Z2341,Z2341⟩,Z3317⟩,⟨⟨(R Z799 u8 8),Z5073,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1539,(R (R Z6628 u104 104) u128 128),Z1539,Z1539⟩,⟨(R u121 Z2529 121),(R (R Z7239 u10 10) u74 74),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3589⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3891,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u116 Z1035 116),Z5852,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u116 Z1847 116),Z6876,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u56 Z2869 56),Z7474,(R u56 Z2869 56),(R u56 Z2869 56)⟩⟩,⟨⟨(R u65 Z450 65),Z4416,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u56 Z1216 56),(R Z6140 u104 104),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R Z2194 u44 44),Z6999,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z3132 121),(R Z7768 u128 128),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R Z718 u74 74),(R Z4765 u8 8),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u27 Z1403 27),Z6384,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2376,Z7140,Z2376,Z2376⟩,Z3376⟩,⟨⟨Z822,Z5142,Z822,Z822⟩,⟨(R u91 Z1580 91),(R Z6730 u128 128),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u116 Z2581 116),(R (R (R Z7264 u10 10) u74 74) u128 128),(R u116 Z2581 116),(R u116 Z2581 116)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3721,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z901,Z5261,Z901,Z901⟩,⟨Z1643,(R (R Z6759 u10 10) u74 74),Z1643,Z1643⟩,⟨(R u116 Z2681 116),(R Z7335 u104 104),(R u116 Z2681 116),(R u116 Z2681 116)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z4084,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u118 (R u85 Z1128 85) 118),Z6012,(R u118 (R u85 Z1128 85) 118),(R u118 (R u85 Z1128 85) 118)⟩,⟨(R u118 (R u101 Z1939 101) 118),(R (R Z6906 u10 10) u74 74),(R u118 (R u101 Z1939 101) 118),(R u118 (R u101 Z1939 101) 118)⟩,⟨(R u121 Z2939 121),Z7533,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R Z591 u10 10) u44 44),Z4536,(R (R Z591 u10 10) u44 44),(R (R Z591 u10 10) u44 44)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z6211 u10 10) u74 74),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2268 108),(R (R Z7041 u10 10) u74 74),(R u108 Z2268 108),(R u108 Z2268 108)⟩,Z3211⟩,⟨⟨Z751,(R Z4833 u8 8),Z751,Z751⟩,⟨Z1496,Z6535,Z1496,Z1496⟩,⟨Z2418,(R (R (R Z7187 u10 10) u74 74) u128 128),Z2418,Z2418⟩,Z3469⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3778,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u27 Z954 27),Z5453,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1712,(R Z6805 u128 128),Z1712,Z1712⟩,⟨(R u118 Z2797 118),(R Z7372 u104 104),(R u118 Z2797 118),(R u118 Z2797 118)⟩⟩,⟨⟨Z334,Z4212,Z334,Z334⟩,⟨Z1158,Z6048,Z1158,Z1158⟩,⟨(R u101 Z1997 101),Z6936,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u121 Z2973 121),Z7647,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z660,Z4624,Z660,Z660⟩,⟨(R u27 Z1365 27),Z6301,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u101 Z2307 101),(R Z7074 u104 104),(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u56 Z3272 56)⟩,⟨⟨Z772,(R Z4888 u8 8),Z772,Z772⟩,⟨Z1525,Z6593,Z1525,Z1525⟩,⟨Z2449,(R (R Z7210 u10 10) u74 74),Z2449,Z2449⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3839,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1018,Z5735,Z1018,Z1018⟩,⟨Z1791,(R Z6848 u104 104),Z1791,Z1791⟩,⟨Z2819,(R Z7445 u104 104),Z2819,Z2819⟩⟩,⟨⟨Z396,Z4320,Z396,Z396⟩,⟨(R u85 Z1188 85),Z6094,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z2122,Z6973,Z2122,Z2122⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7735,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z691,Z4728,Z691,Z691⟩,⟨(R u91 Z1389 91),(R Z6348 u128 128),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2350 u38 38),Z7113,(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3327⟩,⟨⟨Z806,Z5081,Z806,Z806⟩,⟨Z1544,Z6713,Z1544,Z1544⟩,⟨Z2561,(R (R Z7246 u10 10) u74 74),Z2561,Z2561⟩,Z3599⟩⟩,⟨⟨⟨Z179,(R Z3988 u8 8),Z179,Z179⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5953,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u116 (R u108 Z1858 108) 116),Z6885,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R u57 Z2914 57),(R Z7482 u128 128),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u27 Z522 27),Z4436,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1232,(R (R Z6173 u10 10) u74 74),Z1232,Z1232⟩,⟨(R u108 Z2201 108),Z7004,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u121 Z3144 121),(R (R Z7775 u104 104) u128 128),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R Z723 u74 74),(R Z4777 u8 8),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u91 Z1424 91),(R Z6400 u128 128),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2380,(R Z7147 u104 104),Z2380,Z2380⟩,Z3384⟩,⟨⟨Z827,Z5158,Z827,Z827⟩,⟨(R u91 Z1590 91),Z6738,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2594,(R (R (R (R Z7271 u10 10) u74 74) u104 104) u128 128),Z2594,Z2594⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3743,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z908,Z5341,Z908,Z908⟩,⟨Z1653,Z6770,Z1653,Z1653⟩,⟨(R u116 Z2688 116),Z7347,(R u116 Z2688 116),(R u116 Z2688 116)⟩⟩,⟨⟨(R Z294 u69 69),Z4120,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1133,(R Z6025 u128 128),Z1133,Z1133⟩,⟨(R u37 Z1959 37),(R (R Z6911 u10 10) u74 74),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u121 Z2944 121),(R Z7541 u104 104),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u108 Z610 108),Z4560,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1307,(R (R (R Z6229 u10 10) u74 74) u128 128),Z1307,Z1307⟩,⟨(R u108 Z2272 108),(R (R (R Z7045 u10 10) u74 74) u104 104),(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3233⟩,⟨⟨Z757,(R Z4852 u8 8),Z757,Z757⟩,⟨Z1505,Z6548,Z1505,Z1505⟩,⟨Z2430,(R (R Z7192 u10 10) u74 74),Z2430,Z2430⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3784,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u91 Z977 91),Z5466,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1736,Z6823,Z1736,Z1736⟩,⟨(R (R u118 (R Z2801 u117 117) 118) u120 120),(R Z7403 u104 104),(R (R u118 (R Z2801 u117 117) 118) u120 120),(R (R u118 (R Z2801 u117 117) 118) u120 120)⟩⟩,⟨⟨(R Z349 u69 69),Z4244,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R Z1170 u21 21),Z6060,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R Z2009 u104 104),Z6941,(R Z2009 u104 104),(R Z2009 u104 104)⟩,⟨(R u121 Z2977 121),Z7655,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z669 u69 69),Z4652,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u27 Z1375 27),Z6310,(R u27 Z1375 27),(R u27 Z1375 27)⟩,⟨(R u101 Z2316 101),(R Z7081 u128 128),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3276⟩,⟨⟨Z776,Z5020,Z776,Z776⟩,⟨Z1529,(R Z6600 u128 128),Z1529,Z1529⟩,⟨(R u108 Z2462 108),(R (R Z7228 u10 10) u74 74),(R u108 Z2462 108),(R u108 Z2462 108)⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3861,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1026,Z5760,Z1026,Z1026⟩,⟨Z1817,(R Z6855 u128 128),Z1817,Z1817⟩,⟨Z2852,(R Z7452 u128 128),Z2852,Z2852⟩⟩,⟨⟨(R Z404 u104 104),Z4360,(R Z404 u104 104),(R Z404 u104 104)⟩,⟨Z1194,(R Z6098 u128 128),Z1194,Z1194⟩,⟨(R u108 Z2145 108),Z6980,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R (R Z3073 u44 44) u52 52),(R Z7742 u104 104),(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨Z701,(R Z4753 u8 8),Z701,Z701⟩,⟨(R u91 Z1393 91),Z6364,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2355 u38 38),Z7122,(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3351⟩,⟨⟨Z813,Z5101,Z813,Z813⟩,⟨Z1550,Z6719,Z1550,Z1550⟩,⟨(R (R Z2567 u52 52) u54 54),(R (R Z7251 u10 10) u74 74),(R (R Z2567 u52 52) u54 54),(R (R Z2567 u52 52) u54 54)⟩,Z3620⟩⟩,⟨⟨⟨Z186,(R Z4008 u8 8),Z186,Z186⟩,⟨(R (R u85 (R Z1094 u69 69) 85) u117 117),(R (R Z5963 u10 10) u74 74),(R (R u85 (R Z1094 u69 69) 85) u117 117),(R (R u85 (R Z1094 u69 69) 85) u117 117)⟩,⟨(R u37 Z1879 37),Z6890,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u57 Z2921 57),Z7506,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u91 Z544 91),Z4464,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1241,(R (R Z6180 u10 10) u74 74),Z1241,Z1241⟩,⟨(R u108 Z2252 108),(R Z7011 u104 104),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨Z3161,(R Z7790 u128 128),Z3161,Z3161⟩⟩,⟨⟨Z729,(R Z4799 u8 8),Z729,Z729⟩,⟨(R u91 Z1428 91),Z6459,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2386,(R Z7162 u128 128),Z2386,Z2386⟩,Z3403⟩,⟨⟨(R u1 Z833 1),Z5169,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R u91 Z1597 91),Z6743,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2619 u52 52),(R (R Z7285 u10 10) u74 74),(R Z2619 u52 52),(R Z2619 u52 52)⟩,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3710,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z883,Z5190,Z883,Z883⟩,⟨Z1618,(R (R Z6750 u10 10) u74 74),Z1618,Z1618⟩,⟨(R u116 Z2630 116),Z7301,(R u116 Z2630 116),(R u116 Z2630 116)⟩⟩,⟨⟨Z192,(R Z4028 u8 8),Z192,Z192⟩,⟨Z1112,Z5985,Z1112,Z1112⟩,⟨(R u101 Z1894 101),Z6896,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u121 Z2930 121),Z7522,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z560,Z4508,Z560,Z560⟩,⟨(R Z1252 u120 120),(R (R Z6191 u10 10) u74 74),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R u108 Z2259 108),(R Z7026 u128 128),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u118 Z3193 118),(R Z7810 u104 104),(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩,⟨⟨Z735,(R Z4808 u8 8),Z735,Z735⟩,⟨Z1470,Z6496,Z1470,Z1470⟩,⟨Z2401,(R (R Z7176 u10 10) u74 74),Z2401,Z2401⟩,Z3439⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3752,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z932,Z5420,Z932,Z932⟩,⟨(R Z1658 u128 128),(R Z6792 u128 128),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R (R u116 Z2696 116) u120 120),(R Z7361 u128 128),(R (R u116 Z2696 116) u120 120),(R (R u116 Z2696 116) u120 120)⟩⟩,⟨⟨Z300,Z4160,Z300,Z300⟩,⟨Z1138,(R (R Z6034 u10 10) u74 74),Z1138,Z1138⟩,⟨(R u37 Z1970 37),Z6921,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u57 Z2950 57),Z7559,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z639,Z4584,Z639,Z639⟩,⟨(R Z1331 u10 10),Z6237,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R u37 Z2278 37),Z7056,(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R Z3260 u128 128)⟩,⟨⟨Z763,(R Z4861 u8 8),Z763,Z763⟩,⟨Z1513,(R Z6567 u128 128),Z1513,Z1513⟩,⟨Z2435,(R (R (R Z7201 u10 10) u74 74) u128 128),Z2435,Z2435⟩,Z3512⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3792,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z995,Z5571,Z995,Z995⟩,⟨Z1763,Z6837,Z1763,Z1763⟩,⟨(R u56 Z2807 56),Z7424,(R u56 Z2807 56),(R u56 Z2807 56)⟩⟩,⟨⟨Z382,Z4272,Z382,Z382⟩,⟨Z1180,Z6066,Z1180,Z1180⟩,⟨(R u57 Z2076 57),Z6950,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u121 Z2982 121),Z7676,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z675,Z4684,Z675,Z675⟩,⟨(R u91 Z1380 91),(R Z6320 u104 104),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2329,Z7089,Z2329,Z2329⟩,Z3283⟩,⟨⟨Z784,Z5066,Z784,Z784⟩,⟨Z1536,(R Z6624 u104 104),Z1536,Z1536⟩,⟨(R u57 Z2490 57),(R (R Z7236 u10 10) u74 74),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3577⟩⟩,⟨⟨⟨Z141,Z3875,Z141,Z141⟩,⟨(R u116 Z1031 116),Z5788,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1831,Z6869,Z1831,Z1831⟩,⟨(R Z2858 u117 117),(R Z7463 u104 104),(R Z2858 u117 117),(R Z2858 u117 117)⟩⟩,⟨⟨(R Z429 u10 10),Z4384,(R Z429 u10 10),(R Z429 u10 10)⟩,⟨(R u56 Z1208 56),Z6112,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z2170,(R Z6993 u104 104),Z2170,Z2170⟩,⟨Z3105,(R Z7758 u128 128),Z3105,Z3105⟩⟩,⟨⟨Z712,(R Z4759 u8 8),Z712,Z712⟩,⟨(R u27 Z1399 27),Z6377,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2371,Z7135,Z2371,Z2371⟩,Z3372⟩,⟨⟨Z819,Z5127,Z819,Z819⟩,⟨(R u27 Z1564 27),Z6725,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u118 (R u116 Z2578 116) 118),(R (R Z7259 u10 10) u74 74),(R u118 (R u116 Z2578 116) 118),(R u118 (R u116 Z2578 116) 118)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3716,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z894,Z5211,Z894,Z894⟩,⟨Z1626,(R (R Z6755 u10 10) u74 74),Z1626,Z1626⟩,⟨(R u116 Z2675 116),(R Z7319 u128 128),(R u116 Z2675 116),(R u116 Z2675 116)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),(R Z4048 u8 8),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u85 Z1124 85),(R Z5998 u104 104),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u101 Z1936 101),(R (R Z6902 u10 10) u74 74),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u121 Z2934 121),Z7529,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R Z587 u10 10) u44 44),Z4524,(R (R Z587 u10 10) u44 44),(R (R Z587 u10 10) u44 44)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R (R Z6203 u10 10) u74 74) u104 104),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2265 108),(R (R Z7037 u10 10) u74 74),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨Z3203,(R Z7836 u128 128),Z3203,Z3203⟩⟩,⟨⟨Z744,(R Z4827 u8 8),Z744,Z744⟩,⟨Z1483,Z6513,Z1483,Z1483⟩,⟨Z2407,(R (R (R Z7180 u10 10) u74 74) u104 104),Z2407,Z2407⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3763,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z936,Z5442,Z936,Z936⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z6798 u104 104),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u37 Z2712 37),Z7368,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R Z324 u8 8),Z4184,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1148,Z6041,Z1148,Z1148⟩,⟨(R u37 Z1974 37),Z6932,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u57 Z2954 57),Z7643,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z647,Z4612,Z647,Z647⟩,⟨(R Z1356 u74 74),Z6285,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u37 Z2287 37),Z7068,(R u37 Z2287 37),(R u37 Z2287 37)⟩,(R u56 Z3269 56)⟩,⟨⟨Z768,(R Z4874 u8 8),Z768,Z768⟩,⟨Z1521,(R Z6572 u104 104),Z1521,Z1521⟩,⟨Z2443,(R (R Z7206 u10 10) u74 74),Z2443,Z2443⟩,Z3543⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3829,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1013 u52 52),Z5671,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨Z1787,Z6843,Z1787,Z1787⟩,⟨(R u56 Z2813 56),Z7434,(R u56 Z2813 56),(R u56 Z2813 56)⟩⟩,⟨⟨Z390,Z4308,Z390,Z390⟩,⟨Z1184,Z6080,Z1184,Z1184⟩,⟨(R u121 Z2109 121),Z6957,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7699,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z685,Z4704,Z685,Z685⟩,⟨(R u91 Z1384 91),Z6343,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2342,Z7109,Z2342,Z2342⟩,Z3319⟩,⟨⟨(R Z801 u8 8),Z5076,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1540,Z6665,Z1540,Z1540⟩,⟨(R Z2537 u117 117),(R (R (R Z7240 u10 10) u74 74) u104 104),(R Z2537 u117 117),(R Z2537 u117 117)⟩,Z3591⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z3976 u8 8),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1036,Z5874,Z1036,Z1036⟩,⟨(R u116 (R u108 Z1852 108) 116),(R Z6877 u128 128),(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨(R u56 Z2879 56),Z7477,(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨(R Z455 u74 74),Z4420,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u56 Z1219 56),(R Z6166 u128 128),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R Z2195 u44 44),(R Z7000 u128 128),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u121 Z3137 121),(R Z7770 u104 104),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R Z719 u74 74),(R Z4766 u8 8),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u91 Z1421 91),Z6393,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2377,Z7143,Z2377,Z2377⟩,Z3378⟩,⟨⟨Z823,Z5146,Z823,Z823⟩,⟨(R u91 Z1584 91),(R (R Z6731 u10 10) u74 74),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u116 Z2582 116),(R (R (R Z7266 u10 10) u74 74) u104 104),(R u116 Z2582 116),(R u116 Z2582 116)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3722,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z904,Z5276,Z904,Z904⟩,⟨Z1644,(R (R Z6762 u10 10) u74 74),Z1644,Z1644⟩,⟨(R u116 Z2682 116),Z7337,(R u116 Z2682 116),(R u116 Z2682 116)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z4088,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u85 Z1129 85),Z6021,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u101 Z1940 101),(R (R Z6907 u10 10) u74 74),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u121 Z2940 121),Z7534,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u108 Z598 108),Z4544,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z6213 u10 10) u74 74),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2269 108),(R (R Z7042 u10 10) u74 74),(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3215⟩,⟨⟨Z752,(R Z4838 u8 8),Z752,Z752⟩,⟨Z1500,Z6536,Z1500,Z1500⟩,⟨Z2420,(R (R Z7188 u10 10) u74 74),Z2420,Z2420⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3780,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u91 Z964 91),Z5454,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1726,Z6819,Z1726,Z1726⟩,⟨(R u118 Z2798 118),Z7386,(R u118 Z2798 118),(R u118 Z2798 118)⟩⟩,⟨⟨Z336,Z4220,Z336,Z336⟩,⟨Z1167,Z6053,Z1167,Z1167⟩,⟨(R u101 Z1998 101),Z6937,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u121 Z2974 121),Z7650,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z665 u69 69),Z4640,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u27 Z1366 27),Z6303,(R u27 Z1366 27),(R u27 Z1366 27)⟩,⟨(R u101 Z2310 101),Z7076,(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u56 Z3273 56)⟩,⟨⟨Z773,(R Z4893 u8 8),Z773,Z773⟩,⟨Z1526,Z6594,Z1526,Z1526⟩,⟨Z2450,(R (R Z7213 u10 10) u74 74),Z2450,Z2450⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3854,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u116 Z1019 116),Z5736,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1812,Z6850,Z1812,Z1812⟩,⟨Z2821,Z7447,Z2821,Z2821⟩⟩,⟨⟨(R Z401 u104 104),Z4328,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u85 Z1189 85),Z6095,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨Z2134,(R Z6974 u104 104),Z2134,Z2134⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7736,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R Z694 u10 10),Z4732,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u91 Z1390 91),Z6355,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2351 u38 38),Z7116,(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3337⟩,⟨⟨Z809,Z5086,Z809,Z809⟩,⟨Z1546,(R (R Z6714 u10 10) u74 74),Z1546,Z1546⟩,⟨(R (R Z2562 u52 52) u54 54),(R (R (R Z7247 u10 10) u74 74) u128 128),(R (R Z2562 u52 52) u54 54),(R (R Z2562 u52 52) u54 54)⟩,Z3602⟩⟩,⟨⟨⟨Z180,(R Z3992 u8 8),Z180,Z180⟩,⟨(R (R u85 (R Z1091 u69 69) 85) u117 117),Z5955,(R (R u85 (R Z1091 u69 69) 85) u117 117),(R (R u85 (R Z1091 u69 69) 85) u117 117)⟩,⟨(R u108 Z1859 108),Z6886,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u57 Z2915 57),(R Z7488 u128 128),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u27 Z524 27),Z4444,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨Z1233,(R (R Z6174 u10 10) u74 74),Z1233,Z1233⟩,⟨(R u108 Z2203 108),Z7007,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 Z3150 121),Z7782,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z724,(R Z4784 u8 8),Z724,Z724⟩,⟨(R u91 Z1425 91),Z6454,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2381,(R Z7150 u104 104),Z2381,Z2381⟩,Z3385⟩,⟨⟨Z828,Z5162,Z828,Z828⟩,⟨(R u91 Z1591 91),Z6739,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2606,(R (R Z7278 u10 10) u74 74),Z2606,Z2606⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3745,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z920,Z5342,Z920,Z920⟩,⟨(R Z1654 u128 128),(R Z6771 u104 104),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u116 Z2689 116),Z7353,(R u116 Z2689 116),(R u116 Z2689 116)⟩⟩,⟨⟨(R Z295 u69 69),Z4124,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u118 Z1134 118),(R Z6026 u128 128),(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R u37 Z1960 37),(R (R Z6912 u10 10) u74 74),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u121 Z2945 121),(R (R Z7545 u104 104) u128 128),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u108 Z611 108),Z4564,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1318,(R (R (R Z6230 u10 10) u74 74) u128 128),Z1318,Z1318⟩,⟨(R u108 Z2273 108),(R (R Z7047 u10 10) u74 74),(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3251⟩,⟨⟨Z758,(R Z4853 u8 8),Z758,Z758⟩,⟨Z1506,Z6552,Z1506,Z1506⟩,⟨Z2431,(R (R Z7193 u10 10) u74 74),Z2431,Z2431⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3786,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u91 Z980 91),Z5472,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z1737 u38 38),Z6824,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R (R u118 (R Z2802 u117 117) 118) u120 120),Z7405,(R (R u118 (R Z2802 u117 117) 118) u120 120),(R (R u118 (R Z2802 u117 117) 118) u120 120)⟩⟩,⟨⟨(R Z350 u69 69),Z4248,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u85 Z1175 85),Z6061,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u56 Z2028 56),Z6944,(R u56 Z2028 56),(R u56 Z2028 56)⟩,⟨(R u121 Z2978 121),Z7658,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R Z670 u69 69),Z4664,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u27 Z1376 27),Z6311,(R u27 Z1376 27),(R u27 Z1376 27)⟩,⟨(R u101 Z2317 101),Z7083,(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u56 Z3278 56)⟩,⟨⟨Z777,Z5041,Z777,Z777⟩,⟨Z1530,(R Z6605 u104 104),Z1530,Z1530⟩,⟨Z2465,(R (R Z7229 u10 10) u74 74),Z2465,Z2465⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3862,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1027,Z5767,Z1027,Z1027⟩,⟨Z1818,(R Z6857 u104 104),Z1818,Z1818⟩,⟨(R (R Z2853 u117 117) u120 120),(R Z7453 u104 104),(R (R Z2853 u117 117) u120 120),(R (R Z2853 u117 117) u120 120)⟩⟩,⟨⟨(R Z405 u104 104),Z4364,(R Z405 u104 104),(R Z405 u104 104)⟩,⟨Z1199,(R Z6099 u128 128),Z1199,Z1199⟩,⟨(R u108 Z2154 108),Z6982,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R Z3074 u52 52),(R Z7743 u104 104),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z705,(R Z4754 u8 8),Z705,Z705⟩,⟨Z1394,Z6366,Z1394,Z1394⟩,⟨Z2358,Z7128,Z2358,Z2358⟩,Z3352⟩,⟨⟨Z814,Z5102,Z814,Z814⟩,⟨Z1553,Z6720,Z1553,Z1553⟩,⟨(R u118 (R u116 Z2568 116) 118),(R (R Z7252 u10 10) u74 74),(R u118 (R u116 Z2568 116) 118),(R u118 (R u116 Z2568 116) 118)⟩,Z3632⟩⟩,⟨⟨⟨Z188,(R Z4012 u8 8),Z188,Z188⟩,⟨Z1095,Z5965,Z1095,Z1095⟩,⟨(R (R u37 Z1888 37) u38 38),Z6891,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u57 Z2924 57),Z7507,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R u91 Z546 91),Z4468,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1244,(R (R Z6185 u10 10) u74 74),Z1244,Z1244⟩,⟨(R u108 Z2254 108),(R Z7014 u104 104),(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨Z3174,(R Z7796 u128 128),Z3174,Z3174⟩⟩,⟨⟨Z731,(R Z4800 u8 8),Z731,Z731⟩,⟨(R u91 Z1429 91),Z6460,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2388,Z7165,Z2388,Z2388⟩,Z3432⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z5171,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u91 Z1598 91),Z6746,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u116 Z2621 116),(R (R (R Z7286 u10 10) u74 74) u128 128),(R u116 Z2621 116),(R u116 Z2621 116)⟩,Z3692⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29504 ok29504)
