import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1
import Mathlib
namespace Q7.Orbit112466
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
def fstPort (b : Bool) : Nat := if b then 0 else 52
def sndPort (b : Bool) : Nat := if b then 3 else 56
def common (b : Bool) : List Nat := if b then [1,2] else [48,60]
def exclL (b : Bool) : List Nat := if b then [4,8,16,32] else [20,36,53,54]
def exclR (b : Bool) : List Nat := if b then [7,11,19,35] else [24,40,57,58]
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
    (degree : ∀ p ∈ [0,3,52,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit112466
namespace Q7.Orbit112466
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

end Q7.Orbit112466
namespace Cert112466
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
end Cert112466
namespace Cert112466
open Q7.Orbit112466
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,3,52,56]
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
  if b then [13,14,21,22,25,26,28,31,37,38,41,42,44,47,49,50,55,59,61,62]
  else [5,6,9,10,12,15,17,18,23,27,29,30,33,34,39,43,45,46,51,63]
def which (s t x : Nat) := if x = 1 ∨ x = 48 then s else t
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
end Cert112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 3 52 56 = [1,1,2,4,6,6] := by decide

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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,3,52,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit112466
open Q7.Orbit112466 Cert112466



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
private def s40771 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3326229) (lf 999913476552523798) (lf 90117)) (node (lf 55528357437477) (lf 139654083960944) (lf 55528357437477) (lf 55528357437477)) (node (lf 14564270279) (lf 1026933977221201998) (lf 14564270279) (lf 14564270279)) (node (lf 15101272225) (lf 1022435873809694758) (lf 15101272225) (lf 15101272225))) (node (node (lf 1646745) (lf 3359067) (lf 999907979665391648) (lf 1646745)) (node (lf 33538393350181) (lf 138546787287084) (lf 33538393350181) (lf 33538393350181)) (node (lf 122609573945487) (lf 1144040762880344140) (lf 122609573945487) (lf 122609573945487)) (node (lf 893003) (lf 138003609256028) (lf 893003) (lf 893003))) (node (node (lf 1543675923) (lf 131948911886343) (lf 7969840217733447778360) (lf 1543675923)) (node (lf 103915996995733) (lf 131953073193044) (lf 103915996995733) (lf 103915996995733)) (node (lf 102762974726248130400632852) (lf 9298194964217533874272) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16175177937) (lf 8559964868217642598414) (lf 16175177937) (lf 16175177937))) (node (node (lf 12550627467) (lf 139651801792517) (lf 12550627467) (lf 12550627467)) (node (lf 4094107681) (lf 1144052855897817140) (lf 4094107681) (lf 4094107681)) (node (lf 9224371956382669815962) (lf 124809469132820) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16443449529) (lf 6789140490831622602772) (lf 16443449529) (lf 16443449529)))) (node (node (node (lf 1335431) (lf 3440941) (lf 7969786158045244817434) (lf 1335431)) (node (lf 1324080283297005574) (lf 17047076908) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 14698520779) (lf 1080981570796257366) (lf 14698520779) (lf 14698520779)) (node (lf 107598678076771388835266596) (lf 846777891659677752) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 11476885643) (lf 3506533) (lf 8117360116132747804708) (lf 11476885643)) (node (lf 792729753094504590) (lf 1135032458745249836) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 62127843434573) (lf 9298239990318203011150) (lf 62127843434573) (lf 62127843434573)) (node (lf 1859755) (lf 5903633720499123699724) (lf 1859755) (lf 1859755))) (node (node (lf 10182836929063844724740) (lf 17047076999) (lf 7969930291925018607676) (lf 10182836929063844724740)) (node (lf 101717107859607) (lf 139654084280432) (lf 101717107859607) (lf 101717107859607)) (node (lf 122609976631447) (lf 1022401787203895308) (lf 122609976631447) (lf 122609976631447)) (node (lf 2007219) (lf 8560009904213916385294) (lf 2007219) (lf 2007219))) (node (node (lf 10805747853) (lf 17046757460) (lf 10805747853) (lf 10805747853)) (node (lf 55531042054213) (lf 139651668426828) (lf 55531042054213) (lf 55531042054213)) (node (lf 15101305037) (lf 138003608682518) (lf 15101305037) (lf 15101305037)) (node (lf 14020088513050675216444) (lf 8117414150532183326740) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 1351813) (lf 3195205) (lf 999889287967440928) (lf 1351813)) (node (lf 8486322024707295297670) (lf 131953610063916) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114912724082885) (lf 1135033562417823846) (lf 114912724082885) (lf 114912724082885)) (node (lf 108203214782563847118798918) (lf 972880880249536572) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 9961593089371192508422) (lf 3441009) (lf 8560081975002093977638) (lf 9961593089371192508422)) (node (lf 131953275027624) (lf 113261912899662) (lf 131953275027624) (lf 131953275027624)) (node (lf 132506252353743) (lf 1080987063388209236) (lf 132506252353743) (lf 132506252353743)) (node (lf 16175177957) (lf 999889286625263628) (lf 16175177957) (lf 16175177957))) (node (node (lf 963853893275631750) (lf 17047142533) (lf 7969930297422576746566) (lf 963853893275631750)) (node (lf 12416639157) (lf 139650460450868) (lf 12416639157) (lf 12416639157)) (node (lf 53332287332377) (lf 1022398488803180558) (lf 53332287332377) (lf 53332287332377)) (node (lf 7852564565) (lf 7674692289463813898254) (lf 7852564565) (lf 7852564565))) (node (node (lf 2214813719) (lf 139652607565914) (lf 2214813719) (lf 2214813719)) (node (lf 56630687948871) (lf 1135024766056366166) (lf 56630687948871) (lf 56630687948871)) (node (lf 1144037465621479638) (lf 1022407286104293408) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 2072801) (lf 6936696430122569564182) (lf 2072801) (lf 2072801)))) (node (node (node (lf 335897) (lf 3260753) (lf 8117396142730743578656) (lf 335897)) (node (lf 11879653541) (lf 981896874993221676) (lf 11879653541) (lf 11879653541)) (node (lf 8707800064226900869260) (lf 139651667624012) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 62129454243913) (lf 1022431477910601798) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 5435957261) (lf 3506557) (lf 999902483180912688) (lf 5435957261)) (node (lf 12550824083) (lf 927853685101936716) (lf 12550824083) (lf 12550824083)) (node (lf 6107603027) (lf 1144046261109653590) (lf 6107603027) (lf 6107603027)) (node (lf 17114718415) (lf 8117540246923703418892) (lf 17114718415) (lf 17114718415))) (node (node (lf 10805780631) (lf 963882479503720524) (lf 10805780631) (lf 10805780631)) (node (lf 4094074925) (lf 1135006070466052148) (lf 4094074925) (lf 4094074925)) (node (lf 104576584816600607743361050) (lf 138003608616974) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 17114783959) (lf 6936651393026784149524) (lf 17114783959) (lf 17114783959))) (node (node (lf 15100813465) (lf 1035953267547095140) (lf 15100813465) (lf 15100813465)) (node (lf 8486466154191170060422) (lf 139653413257318) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15101321437) (lf 1022418281489170468) (lf 15101321437) (lf 15101321437)) (node (lf 3260681) (lf 7674638250666331865110) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 155659) (lf 3293463) (lf 6493974574551758274586) (lf 155659)) (node (lf 88255274378863047984037892) (lf 139654889267324) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15638012101) (lf 139651802677326) (lf 15638012101) (lf 15638012101)) (node (lf 843875) (lf 1022418282294476848) (lf 843875) (lf 843875))) (node (node (lf 1006739467) (lf 3490139) (lf 999913477223612448) (lf 1006739467)) (node (lf 59926403915789) (lf 139652338729004) (lf 59926403915789) (lf 59926403915789)) (node (lf 122609439694991) (lf 981897974504915022) (lf 122609439694991) (lf 122609439694991)) (node (lf 614443) (lf 5903597691702104670220) (lf 614443) (lf 614443))) (node (node (lf 10403094675) (lf 17046741036) (lf 999907981276004408) (lf 10403094675)) (node (lf 101716973625493) (lf 1080981569990950998) (lf 101716973625493) (lf 101716973625493)) (node (lf 12618104419557713788998) (lf 1144052858850607200) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 16175145137) (lf 7674539167076483022862) (lf 16175145137) (lf 16175145137))) (node (node (lf 120409073868939) (lf 117656804573268) (lf 120409073868939) (lf 120409073868939)) (node (lf 1597507) (lf 117660227911766) (lf 1597507) (lf 1597507)) (node (lf 68725987057755) (lf 1022405086409916438) (lf 68725987057755) (lf 68725987057755)) (node (lf 15638143161) (lf 8560027921910960783380) (lf 15638143161) (lf 15638143161)))) (node (node (node (lf 1597579) (lf 3375413) (lf 999902481704517658) (lf 1597579)) (node (lf 96218610196643) (lf 981883680853491756) (lf 96218610196643) (lf 96218610196643)) (node (lf 13893197963) (lf 1035947773545726042) (lf 13893197963) (lf 13893197963)) (node (lf 134705812644005) (lf 1022431476971077688) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 42334217707533) (lf 3457383) (lf 8117396144929766834212) (lf 42334217707533)) (node (lf 1071953480082833550) (lf 139654083772460) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 62128917192777) (lf 1026938369496236116) (lf 62128917192777) (lf 62128917192777)) (node (lf 9224444023323630321834) (lf 5903651734897633214476) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 10182981059645284720644) (lf 963869285229969460) (lf 999917877149237308) (lf 10182981059645284720644)) (node (lf 135801968320663) (lf 963870387895713844) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804653068439) (lf 1022413881831981068) (lf 135804653068439) (lf 135804653068439)) (node (lf 2023603) (lf 7305658328797149446158) (lf 2023603) (lf 2023603))) (node (node (lf 14832377997) (lf 1026938371845161046) (lf 14832377997) (lf 14832377997)) (node (lf 97926681115941660810297348) (lf 1080977172481310798) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 123710025195735) (lf 1022413882771505178) (lf 123710025195735) (lf 123710025195735)) (node (lf 16980484285) (lf 999913476418306068) (lf 16980484285) (lf 16980484285)))) (node (node (node (lf 188423) (lf 3342661) (lf 6789194540624220913696) (lf 188423)) (node (lf 3825541159) (lf 113262180548652) (lf 3825541159) (lf 3825541159)) (node (lf 112713566560397) (lf 139654889685116) (lf 112713566560397) (lf 112713566560397)) (node (lf 135805324288167) (lf 122058407960636) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 783705509597364358) (lf 3359091) (lf 6936804530807277813808) (lf 783705509597364358)) (node (lf 131953274978448) (lf 125356540805220) (lf 131953274978448) (lf 131953274978448)) (node (lf 132506252353741) (lf 139653278367828) (lf 132506252353741) (lf 132506252353741)) (node (lf 16980484301) (lf 7674638245168773726220) (lf 16980484301) (lf 16980484301))) (node (node (lf 1253401) (lf 12483338324) (lf 999917877820325958) (lf 1253401)) (node (lf 12416622745) (lf 8043699249423435006004) (lf 12416622745) (lf 12416622745)) (node (lf 12691792317210438467608) (lf 1022407284896333838) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 2007269) (lf 8117459183229922230286) (lf 2007269) (lf 2007269))) (node (node (lf 270359) (lf 1035951066443415559) (lf 270359) (lf 270359)) (node (lf 98531217821735768226848774) (lf 1080983769551077466) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1843297) (lf 846764697520144416) (lf 1843297) (lf 1843297)) (node (lf 3162371) (lf 7969714098252183502870) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1187975) (lf 3424597) (lf 7305757417884556427296) (lf 1187975)) (node (lf 15637815465) (lf 1135019264605519916) (lf 15637815465) (lf 15637815465)) (node (lf 1695823) (lf 8855401037858544992332) (lf 1695823) (lf 1695823)) (node (lf 13282160193960348811304) (lf 138003609075782) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 9731956877) (lf 17046757381) (lf 8117450194722365145136) (lf 9731956877)) (node (lf 29140480991253) (lf 1008918478394753100) (lf 29140480991253) (lf 29140480991253)) (node (lf 14430134467) (lf 8855446081551400173658) (lf 14430134467) (lf 14430134467)) (node (lf 62129856913489) (lf 5903624714399380570126) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12416393365) (lf 1080976068271767559) (lf 12416393365) (lf 12416393365)) (node (lf 12685107381) (lf 1144031965176578100) (lf 12685107381) (lf 12685107381)) (node (lf 122610379350171) (lf 1022405086275698708) (lf 122610379350171) (lf 122610379350171)) (node (lf 16577650871) (lf 6493947549655459119124) (lf 16577650871) (lf 16577650871))) (node (node (lf 2617548835) (lf 139653278638180) (lf 2617548835) (lf 2617548835)) (node (lf 4899528773) (lf 927853685907243084) (lf 4899528773) (lf 4899528773)) (node (lf 123710025179297) (lf 1022425978070679588) (lf 123710025179297) (lf 123710025179297)) (node (lf 3195149) (lf 7674674279463350894614) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 548883) (lf 3195173) (lf 7674566195271317061658) (lf 548883)) (node (lf 125906229436579) (lf 112161863598124) (lf 125906229436579) (lf 125906229436579)) (node (lf 8560262142083443769540) (lf 126456320278612) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1892579) (lf 1130506872374657072) (lf 1892579) (lf 1892579))) (node (node (lf 1812062219) (lf 3408225) (lf 8560262115688654241824) (lf 1812062219)) (node (lf 90673421238057828838834188) (lf 1135026961187029036) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8781650092566125297862) (lf 1144031966921408590) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2056429) (lf 8117206980551277395980) (lf 2056429) (lf 2056429))) (node (node (lf 12013723795) (lf 12483674245) (lf 999920075904090168) (lf 12013723795)) (node (lf 6936804533563976614036) (lf 1135026964542750810) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311441748119) (lf 1144052859119042660) (lf 119311441748119) (lf 119311441748119)) (node (lf 974965) (lf 6493974567954688507918) (lf 974965) (lf 974965))) (node (node (lf 12684894363) (lf 123154362794068) (lf 12684894363) (lf 12684894363)) (node (lf 14161584323) (lf 138550948839548) (lf 14161584323) (lf 14161584323)) (node (lf 53332555767885) (lf 846759199962005526) (lf 53332555767885) (lf 53332555767885)) (node (lf 2072827) (lf 999895884231999508) (lf 2072827) (lf 2072827)))) (node (node (node (lf 7158066364012550996100) (lf 3277113) (lf 8560280126788628873242) (lf 7158066364012550996100)) (node (lf 100617059360931) (lf 139650056749100) (lf 100617059360931) (lf 100617059360931)) (node (lf 51132727140421) (lf 1026943872825852000) (lf 51132727140421) (lf 51132727140421)) (node (lf 9003074085041039229124) (lf 138003608961080) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 9887797121270128132100) (lf 3260777) (lf 999902482375606308) (lf 9887797121270128132100)) (node (lf 3288702993) (lf 98967724130356) (lf 3288702993) (lf 3288702993)) (node (lf 101553901350691461298454544) (lf 1008926169741606996) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7584194637) (lf 6789122472035066576908) (lf 7584194637) (lf 7584194637))) (node (node (lf 1237015) (lf 139650057412660) (lf 7674737355146901635140) (lf 1237015)) (node (lf 9076626847213796245654) (lf 1135007173736103988) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076798002144061571222) (lf 1022424876948422668) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1859795) (lf 7674638246268285353998) (lf 1859795) (lf 1859795))) (node (node (lf 14832607381) (lf 1008926172224684122) (lf 14832607381) (lf 14832607381)) (node (lf 125907840311491) (lf 123157516910676) (lf 125907840311491) (lf 125907840311491)) (node (lf 140202833862871) (lf 1022424877887946778) (lf 140202833862871) (lf 140202833862871)) (node (lf 17114783967) (lf 6936669408524805292054) (lf 17114783967) (lf 17114783967)))) (node (node (node (lf 1237127) (lf 3342663) (lf 7969786161343779700768) (lf 1237127)) (node (lf 7046766629) (lf 125356808634412) (lf 7046766629) (lf 7046766629)) (node (lf 130306960662733) (lf 1144027568740614220) (lf 130306960662733) (lf 130306960662733)) (node (lf 9076870068535266394278) (lf 1044959920737026108) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 927837190347636870) (lf 3449251) (lf 8117396151526836600880) (lf 927837190347636870)) (node (lf 12282405043) (lf 113262181335118) (lf 12282405043) (lf 12282405043)) (node (lf 8855446076609906966728) (lf 139654083772500) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 7584211023) (lf 999902480764993548) (lf 7584211023) (lf 7584211023))) (node (node (lf 5972893719) (lf 138550948438140) (lf 8560262142076933308496) (lf 5972893719)) (node (lf 103916399583387) (lf 8265069185507607035956) (lf 103916399583387) (lf 103916399583387)) (node (lf 14564384921) (lf 846754801915494414) (lf 14564384921) (lf 14564384921)) (node (lf 16443547829) (lf 8117540248023215046670) (lf 16443547829) (lf 16443547829))) (node (node (lf 221199) (lf 1080987064931844192) (lf 221199) (lf 221199)) (node (lf 118211393167559) (lf 1035951071812173920) (lf 118211393167559) (lf 118211393167559)) (node (lf 53332287299617) (lf 1022431475360464928) (lf 53332287299617) (lf 53332287299617)) (node (lf 3293443) (lf 6936714444521079078934) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1187973) (lf 3473751) (lf 999902482107170848) (lf 1187973)) (node (lf 3020251147) (lf 1080977167783411756) (lf 3020251147) (lf 3020251147)) (node (lf 12322920480632667160590) (lf 9298140910026889052236) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 15638257865) (lf 124809469624400) (lf 15638257865) (lf 15638257865))) (node (node (lf 10805715085) (lf 98964972404780) (lf 8117504237917893689392) (lf 10805715085)) (node (lf 33538661720085) (lf 1008919577906380878) (lf 33538661720085) (lf 33538661720085)) (node (lf 981902380672499858) (lf 9298194960918998990938) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 13577312605488510795824) (lf 6493929531958414721038) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14564139161) (lf 113258758045774) (lf 14564139161) (lf 14564139161)) (node (lf 138551150198964) (lf 8412724202890844700724) (lf 138551150198964) (lf 138551150198964)) (node (lf 122610245066955) (lf 1022418280415428628) (lf 122610245066955) (lf 122610245066955)) (node (lf 16577798361) (lf 6936696429023057936404) (lf 16577798361) (lf 16577798361))) (node (node (lf 12013838499) (lf 1135033558256893957) (lf 12013838499) (lf 12013838499)) (node (lf 5436416069) (lf 1008918479200059468) (lf 5436416069) (lf 5436416069)) (node (lf 123709890961617) (lf 1044959919126413348) (lf 123709890961617) (lf 123709890961617)) (node (lf 3326221) (lf 7969840199041750106134) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1204357) (lf 3162407) (lf 8560009910810986151962) (lf 1204357)) (node (lf 8412526037914533249156) (lf 119858445107244) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 6107553867) (lf 981902378993926230) (lf 6107553867) (lf 6107553867)) (node (lf 57731139018789) (lf 1022435874480783408) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 13624254603) (lf 3375461) (lf 8560036937906308562980) (lf 13624254603)) (node (lf 131403519221927) (lf 1080987063388209196) (lf 131403519221927) (lf 131403519221927)) (node (lf 8781650092566125265038) (lf 1144037464479629390) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2056431) (lf 6789068428839538032652) (lf 2056431) (lf 2056431))) (node (node (lf 7748434236364146507923) (lf 126455514972165) (lf 8117450201319434911804) (lf 7748434236364146507923)) (node (lf 9002857884217955877012) (lf 139653010538592) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804250415303) (lf 138001326563388) (lf 135804250415303) (lf 135804250415303)) (node (lf 2023669) (lf 7674566188674247294990) (lf 2023669) (lf 2023669))) (node (node (lf 14832328853) (lf 131950455947348) (lf 14832328853) (lf 14832328853)) (node (lf 8338874188302428700867) (lf 963882482657837132) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15101305051) (lf 1022431474689376278) (lf 15101305051) (lf 15101305051)) (node (lf 2072701) (lf 8560117993903508357140) (lf 2072701) (lf 2072701)))) (node (node (node (lf 303109) (lf 3473729) (lf 6789140497428692369440) (lf 303109)) (node (lf 6715398561535624495238) (lf 117659958689836) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 100344827939109294114947140) (lf 139653010636896) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9003074083391570215076) (lf 891816086956720188) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 13758505101) (lf 3506539) (lf 8560280132286187012132) (lf 13758505101)) (node (lf 11216124826914660876304) (lf 1135006073821823028) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 132505178595533) (lf 1135026961187029076) (lf 132505178595533) (lf 132505178595533)) (node (lf 7315693613) (lf 7969714092754625363980) (lf 7315693613) (lf 7315693613))) (node (node (lf 118207768879251) (lf 12214902868) (lf 999913479639531588) (lf 118207768879251)) (node (lf 3825639465) (lf 981886985428484148) (lf 3825639465) (lf 3825639465)) (node (lf 1777753) (lf 1022438071088152588) (lf 1777753) (lf 1777753)) (node (lf 2007157) (lf 7674674275065304383502) (lf 2007157) (lf 2007157))) (node (node (lf 990895282853200020) (lf 1080983766396960858) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 1026930679425286276) (lf 138550679928916) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 140202699612367) (lf 1022438072027676698) (lf 140202699612367) (lf 140202699612367)) (node (lf 17114833121) (lf 999883789738131478) (lf 17114833121) (lf 17114833121)))) (node (node (node (lf 204805) (lf 3457359) (lf 6936804522011184791584) (lf 204805)) (node (lf 11342766245) (lf 17047175212) (lf 11342766245) (lf 11342766245)) (node (lf 121509793800333) (lf 1026932871938080844) (lf 121509793800333) (lf 121509793800333)) (node (lf 1908841) (lf 1022438074846249028) (lf 1908841) (lf 1908841))) (node (node (lf 3288473615) (lf 3391869) (lf 7305757426680649449520) (lf 3288473615)) (node (lf 12550856883) (lf 123157785985120) (lf 12550856883) (lf 12550856883)) (node (lf 8855446076609906933904) (lf 1144037465016500310) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 16175194287) (lf 7969885229540465754124) (lf 16175194287) (lf 16175194287))) (node (node (lf 3825475609) (lf 17047175303) (lf 999920078051573848) (lf 3825475609)) (node (lf 1126003273486385306) (lf 981883680853753908) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 1794139) (lf 1022431474152505358) (lf 1794139) (lf 1794139)) (node (lf 2023655) (lf 1044957168870948878) (lf 2023655) (lf 2023655))) (node (node (lf 270353) (lf 139653010202720) (lf 270353) (lf 270353)) (node (lf 127008023044291) (lf 1035953270835429476) (lf 127008023044291) (lf 127008023044291)) (node (lf 1585320401323032608) (lf 138003608764448) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3383707) (lf 7305658333195195957270) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1253521) (lf 3227993) (lf 8117450185926272122912) (lf 1253521)) (node (lf 12550758563) (lf 119852807913516) (lf 12550758563) (lf 12550758563)) (node (lf 122609573945543) (lf 8855446073854818779212) (lf 122609573945543) (lf 122609573945543)) (node (lf 15638241449) (lf 124809469689944) (lf 15638241449) (lf 15638241449))) (node (node (lf 14027071633) (lf 8926167084) (lf 999917876343930928) (lf 14027071633)) (node (lf 103916265447603) (lf 1135020367472984142) (lf 103916265447603) (lf 103916265447603)) (node (lf 48933972254741) (lf 1144052858447954010) (lf 48933972254741) (lf 48933972254741)) (node (lf 132507191877809) (lf 7674521152677973508110) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 6107127819) (lf 1035941170838618119) (lf 6107127819) (lf 6107127819)) (node (lf 466993) (lf 9298185932829023305780) (lf 466993) (lf 466993)) (node (lf 9224371956933029675210) (lf 1022425976996937748) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2007257) (lf 8117288049742616723476) (lf 2007257) (lf 2007257))) (node (node (lf 8338730055520019054755) (lf 139653412872294) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7047094345) (lf 139651668459596) (lf 7047094345) (lf 7047094345)) (node (lf 123709890896033) (lf 1022420480646676518) (lf 123709890896033) (lf 123709890896033)) (node (lf 3195157) (lf 7674737329858134196246) (lf 3195157) (lf 3195157)))))) (node (node (node (node (node (lf 90119) (lf 3162391) (lf 999917874599100438) (lf 90119)) (node (lf 55528894308389) (lf 139654889177093) (lf 55528894308389) (lf 55528894308389)) (node (lf 15638012103) (lf 1035941176475959374) (lf 15638012103) (lf 15638012103)) (node (lf 15101206689) (lf 1022438072832983078) (lf 15101206689) (lf 15101206689))) (node (node (lf 1646761) (lf 3391835) (lf 8560181050895361425440) (lf 1646761)) (node (lf 26941055082509) (lf 17046339628) (lf 26941055082509) (lf 26941055082509)) (node (lf 131405666967695) (lf 9298239989218691383372) (lf 131405666967695) (lf 131405666967695)) (node (lf 892971) (lf 1044959922884509788) (lf 892971) (lf 892971))) (node (node (lf 1812111379) (lf 138546786959365) (lf 8117414170323392626744) (lf 1812111379)) (node (lf 99517816152213) (lf 138550143058004) (lf 99517816152213) (lf 99517816152213)) (node (lf 102762974726246480931749908) (lf 1144040764222521440) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16175177905) (lf 5903651735997144842254) (lf 16175177905) (lf 16175177905))) (node (node (lf 14698111115) (lf 139651802243150) (lf 14698111115) (lf 14698111115)) (node (lf 4094042145) (lf 112162669772876) (lf 4094042145) (lf 4094042145)) (node (lf 1810525) (lf 138003608666132) (lf 1810525) (lf 1810525)) (node (lf 1908953) (lf 7231862348601457147924) (lf 1908953) (lf 1908953)))) (node (node (node (lf 1597575) (lf 3457325) (lf 8117360110635189665818) (lf 1597575)) (node (lf 10847144904496058220550) (lf 102266661404716) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 13758980235) (lf 1135024766324801622) (lf 13758980235) (lf 13758980235)) (node (lf 130307766132933) (lf 1022420481854636088) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 13624369291) (lf 3359079) (lf 999895885305741348) (lf 13624369291)) (node (lf 1071953480082866342) (lf 139653278367788) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 62128917192783) (lf 1144046260572782670) (lf 62128917192783) (lf 62128917192783)) (node (lf 2056395) (lf 7674521151578461880332) (lf 2056395) (lf 2056395))) (node (node (lf 10182981044251920580612) (lf 927840488345157684) (lf 8117504244514963456060) (lf 10182981044251920580612)) (node (lf 135802102669479) (lf 139654889586812) (lf 135802102669479) (lf 135802102669479)) (node (lf 118211661586583) (lf 1022405085738827788) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056439) (lf 6936714440123032567822) (lf 2056439) (lf 2056439))) (node (node (lf 12684894357) (lf 981902375437156438) (lf 12684894357) (lf 12684894357)) (node (lf 55531042086981) (lf 1008919578443251790) (lf 55531042086981) (lf 55531042086981)) (node (lf 16980386013) (lf 1044959918186889238) (lf 16980386013) (lf 16980386013)) (node (lf 14020088513050138345532) (lf 999902481301864468) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 1613957) (lf 3227973) (lf 8560027928508030550048) (lf 1613957)) (node (lf 1384489) (lf 138550679928876) (lf 1384489) (lf 1384489)) (node (lf 121510062301387) (lf 139653413290086) (lf 121510062301387) (lf 121510062301387)) (node (lf 108203214782563847118798886) (lf 1022435875286089788) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 113809185431691) (lf 3457393) (lf 8560118003799113007142) (lf 113809185431691)) (node (lf 1080961229026295952) (lf 12215238740) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 123709085573265) (lf 1135030259721961556) (lf 123709085573265) (lf 123709085573265)) (node (lf 16175177933) (lf 8117315066942334484492) (lf 16175177933) (lf 16175177933))) (node (node (lf 7896026202252887867526) (lf 17047142535) (lf 999913479773749318) (lf 7896026202252887867526)) (node (lf 12416639145) (lf 7600977391653600460852) (lf 12416639145) (lf 12416639145)) (node (lf 103971162662587912732344344) (lf 1022399588314824718) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 7852564533) (lf 8117414147233648443406) (lf 7852564533) (lf 7852564533))) (node (node (lf 2214813711) (lf 1026943867054456839) (lf 2214813711) (lf 2214813711)) (node (lf 98530627489893313900199942) (lf 139652339515478) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1144037465621479630) (lf 1022408385615937568) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 16980517089) (lf 7231844335302459260950) (lf 16980517089) (lf 16980517089)))) (node (node (node (lf 598041) (lf 3342673) (lf 999900283083882528) (lf 598041)) (node (lf 12416524453) (lf 1008918473160097836) (lf 12416524453) (lf 12416524453)) (node (lf 8707854109071898132620) (lf 8043744298613848326220) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 62129454243881) (lf 1022435875957178438) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 3288604689) (lf 3539325) (lf 8560136023695180660784) (lf 3288604689)) (node (lf 6863008549520194945170) (lf 112161863663692) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 6107619411) (lf 1144052858179518550) (lf 6107619411) (lf 6107619411)) (node (lf 17114718383) (lf 999920072951300108) (lf 17114718383) (lf 17114718383))) (node (node (lf 12416393367) (lf 1008918475777507404) (lf 12416393367) (lf 12416393367)) (node (lf 8389107765) (lf 139650057011252) (lf 8389107765) (lf 8389107765)) (node (lf 12765696388194831515674) (lf 1044959917650018318) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 17114783927) (lf 7969669061156398088212) (lf 17114783927) (lf 17114783927))) (node (node (lf 15100813457) (lf 1035953267681312868) (lf 15100813457) (lf 15100813457)) (node (lf 8486466157489772093574) (lf 1135039059707527280) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 123710025212065) (lf 846766896543399972) (lf 123710025212065) (lf 123710025212065)) (node (lf 3293449) (lf 7969786155846221561878) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 286731) (lf 3326231) (lf 6789122479731647971354) (lf 286731)) (node (lf 88255274414891845003001860) (lf 98967723868204) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14564335817) (lf 119859250413652) (lf 14564335817) (lf 14564335817)) (node (lf 811075) (lf 846773493613166640) (lf 811075) (lf 811075))) (node (node (lf 1812045835) (lf 3539291) (lf 8560226086891635212320) (lf 1812045835)) (node (lf 90671650296583557193433100) (lf 1008926169741606956) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 122609439662223) (lf 1080977167783460942) (lf 122609439662223) (lf 122609439662223)) (node (lf 109412288176133264657432618) (lf 6493893502061884063756) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 12013707411) (lf 17046011911) (lf 8117504242315940200504) (lf 12013707411)) (node (lf 134702591025317) (lf 139652339449942) (lf 134702591025317) (lf 134702591025317)) (node (lf 12618104419007622332438) (lf 1144040764490956900) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 132506789224625) (lf 8117261024846317568014) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 981886983751221386) (lf 119855693643860) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 4765294659) (lf 123157786050656) (lf 4765294659) (lf 4765294659)) (node (lf 51133398294605) (lf 1022407285433204758) (lf 51133398294605) (lf 51133398294605)) (node (lf 1108019664322756792) (lf 6789194534027151147028) (lf 1108019664322756792) (lf 1108019664322756792)))) (node (node (node (lf 1335443) (lf 3424565) (lf 8117504225823265783834) (lf 1335443)) (node (lf 100617059377319) (lf 1008905279020367916) (lf 100617059377319) (lf 100617059377319)) (node (lf 14698504387) (lf 1080983769819512922) (lf 14698504387) (lf 14698504387)) (node (lf 128108474179749) (lf 1022435875017654328) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 9887652990688889487364) (lf 3506535) (lf 8560118002699601379364) (lf 9887652990688889487364)) (node (lf 1071952929991475342) (lf 139654889177132) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 62128917192721) (lf 1080981565829988436) (lf 62128917192721) (lf 62128917192721)) (node (lf 1941613) (lf 6493947545257412608012) (lf 1941613) (lf 1941613))) (node (node (lf 12147925139) (lf 1008905281637974068) (lf 999920076172525628) (lf 12147925139)) (node (lf 828762948696850582) (lf 981884786405228596) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 135804116066455) (lf 1022418279878557708) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056419) (lf 8117315068041846112270) (lf 2056419) (lf 2056419))) (node (node (lf 14832607393) (lf 1080981567239487574) (lf 14832607393) (lf 14832607393)) (node (lf 97926681115943859833552900) (lf 1135020368009855054) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 123710025195727) (lf 1022418280818081818) (lf 123710025195727) (lf 123710025195727)) (node (lf 16980353213) (lf 999920073488171028) (lf 16980353213) (lf 16980353213)))) (node (node (node (lf 319495) (lf 3162439) (lf 6936768493214165762080) (lf 319495)) (node (lf 7046766631) (lf 12482936876) (lf 7046766631) (lf 7046766631)) (node (lf 121510062301381) (lf 927853679062138956) (lf 121510062301381) (lf 121510062301381)) (node (lf 128108608413863) (lf 124809469460540) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 927820697673220230) (lf 3424627) (lf 7231952435987167510576) (lf 927820697673220230)) (node (lf 1466419) (lf 131953610571888) (lf 1466419) (lf 1466419)) (node (lf 132505178579089) (lf 1135033558256894036) (lf 132505178579089) (lf 132505178579089)) (node (lf 1135039063399366860) (lf 8117360102938608271372) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 1677910037) (lf 117660227510358) (lf 8560262136579375169606) (lf 1677910037)) (node (lf 833265998702641304) (lf 8265060178308352278580) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 12691792317210304249880) (lf 1022408384407977998) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 2007221) (lf 7969930266636251168782) (lf 2007221) (lf 2007221))) (node (node (lf 270351) (lf 1035951068658057312) (lf 270351) (lf 270351)) (node (lf 98531217821735768159698950) (lf 1135026965079621722) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 53332555800657) (lf 1022420480244023328) (lf 53332555800657) (lf 53332555800657)) (node (lf 3195139) (lf 8117288050842128351254) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1253511) (lf 3473749) (lf 7674692299359418548256) (lf 1253511)) (node (lf 15637881001) (lf 139651667558444) (lf 15637881001) (lf 15637881001)) (node (lf 44535523106831) (lf 9298122895628379537484) (lf 44535523106831) (lf 44535523106831)) (node (lf 13282160193960214593576) (lf 1044959921408114758) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 10805715087) (lf 17046740999) (lf 999906881227489328) (lf 10805715087)) (node (lf 33538930286629) (lf 1080976072432812108) (lf 33538930286629) (lf 33538930286629)) (node (lf 14430134419) (lf 9298167939321234718810) (lf 14430134419) (lf 14430134419)) (node (lf 62129454063665) (lf 999880490666328078) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14563877013) (lf 1135019265344110668) (lf 14563877013) (lf 14563877013)) (node (lf 139100906021045) (lf 8265123228703135580212) (lf 139100906021045) (lf 139100906021045)) (node (lf 121510733439179) (lf 1022407285298987028) (lf 121510733439179) (lf 121510733439179)) (node (lf 2023657) (lf 6051252713483388846100) (lf 2023657) (lf 2023657))) (node (node (lf 2885984291) (lf 139653278654564) (lf 2885984291) (lf 2885984291)) (node (lf 5436416071) (lf 112162668970060) (lf 5436416071) (lf 5436416071)) (node (lf 15101321425) (lf 1022431475628900388) (lf 15101321425) (lf 15101321425)) (node (lf 3244301) (lf 999900282412793878) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 548899) (lf 3227941) (lf 7969714100451206758426) (lf 548899)) (node (lf 125906229469349) (lf 113261375242284) (lf 125906229469349) (lf 125906229469349)) (node (lf 1663051) (lf 131953878499412) (lf 1663051) (lf 1663051)) (node (lf 1859779) (lf 1022424879364341808) (lf 1859779) (lf 1859779))) (node (node (lf 9597722763) (lf 3473761) (lf 999920074293477408) (lf 9597722763)) (node (lf 90673421238059478307602444) (lf 139652607197228) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8191291231262545068174) (lf 1144034165944696910) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1941707) (lf 999877191997177868) (lf 1941707) (lf 1941707))) (node (node (lf 14161207443) (lf 11677630471) (lf 8560280143281303289912) (lf 14161207443)) (node (lf 9002857885867424759972) (lf 139652607885402) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122610110881991) (lf 9298240003512342544486) (lf 122610110881991) (lf 122610110881991)) (node (lf 958547) (lf 6789122473134578204686) (lf 958547) (lf 958547))) (node (node (lf 14832378011) (lf 125351037140999) (lf 14832378011) (lf 14832378011)) (node (lf 13624729795) (lf 17047175350) (lf 13624729795) (lf 13624729795)) (node (lf 68725987057749) (lf 1022420479572934678) (lf 68725987057749) (lf 68725987057749)) (node (lf 2089211) (lf 7674674278363839266836) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1089541) (lf 3309881) (lf 1044957169676255258) (lf 1089541)) (node (lf 127005338427555) (lf 112162400469036) (lf 127005338427555) (lf 127005338427555)) (node (lf 44535388872717) (lf 1035951072080609376) (lf 44535388872717) (lf 44535388872717)) (node (lf 9003074085041039229092) (lf 1044959920468590648) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 9887797121270329483268) (lf 3309929) (lf 7674728330355460833316) (lf 9887797121270329483268)) (node (lf 7583703085) (lf 981883686490947636) (lf 7583703085) (lf 7583703085)) (node (lf 101553901350691461164236816) (lf 1026940568519524436) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 7584194605) (lf 6936696424625011425292) (lf 7584194605) (lf 7584194605))) (node (node (lf 5838675991) (lf 139650056749063) (lf 999907982081310788) (lf 5838675991)) (node (lf 1107986675685179542) (lf 139650192015412) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 9076770979996205891734) (lf 1022425976460066828) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1859763) (lf 8117360104038119899150) (lf 1859763) (lf 1859763))) (node (node (lf 14832607373) (lf 1008926172358901850) (lf 14832607373) (lf 14832607373)) (node (lf 125907840344261) (lf 125356540198996) (lf 125907840344261) (lf 125907840344261)) (node (lf 140202833862863) (lf 1022425977399590938) (lf 140202833862863) (lf 140202833862863)) (node (lf 17114718431) (lf 7674539171474529533974) (lf 17114718431) (lf 17114718431)))) (node (node (node (lf 1368199) (lf 3375437) (lf 8117360113933724549152) (lf 1368199)) (node (lf 3825606697) (lf 126456320278572) (lf 3825606697) (lf 3825606697)) (node (lf 121510062301325) (lf 963882476215369804) (lf 121510062301325) (lf 121510062301325)) (node (lf 8781695141208057757862) (lf 1022425980218163268) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1187857) (lf 3187075) (lf 999900284157624368) (lf 1187857)) (node (lf 12550840499) (lf 12483674196) (lf 12550840499) (lf 12550840499)) (node (lf 8265082710607389065360) (lf 139654889177172) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 7449927759) (lf 7674728317161321299980) (lf 7449927759) (lf 7449927759))) (node (node (lf 2214797333) (lf 17047175173) (lf 999920077514702928) (lf 2214797333)) (node (lf 102816351084699) (lf 8486430114392524308532) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101272265) (lf 1022420479036063758) (lf 15101272265) (lf 15101272265)) (node (lf 2023543) (lf 999917874062229518) (lf 2023543) (lf 2023543))) (node (node (lf 188431) (lf 1135030260326170720) (lf 188431) (lf 188431)) (node (lf 127007486189767) (lf 1080987068085960800) (lf 127007486189767) (lf 127007486189767)) (node (lf 1585320401323098192) (lf 1022435873407041568) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3416479) (lf 7674584207470803320854) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1253509) (lf 3490135) (lf 8560136014899087638560) (lf 1253509)) (node (lf 11745452195) (lf 1135020364117164076) (lf 11745452195) (lf 11745452195)) (node (lf 114912858300615) (lf 1144034165810479180) (lf 114912858300615) (lf 114912858300615)) (node (lf 15638257833) (lf 138003609157712) (lf 15638257833) (lf 15638257833))) (node (node (lf 11879456909) (lf 98965106622508) (lf 999913478297354288) (lf 11879456909)) (node (lf 93091568025198314593337380) (lf 1026933976415895630) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 48933972369429) (lf 1144040763819868250) (lf 48933972369429) (lf 48933972369429)) (node (lf 13577312604388730732592) (lf 6789077437138304417806) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 7969822190145161576596) (lf 981897977524863054) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 499769) (lf 8855446060660679245876) (lf 499769) (lf 499769)) (node (lf 122610245066907) (lf 846758100450377748) (lf 122610245066907) (lf 122610245066907)) (node (lf 16577798329) (lf 7231844334202947633172) (lf 16577798329) (lf 16577798329))) (node (node (lf 11476983971) (lf 139653412601861) (lf 11476983971) (lf 11476983971)) (node (lf 5973286981) (lf 1035940076964331596) (lf 5973286981) (lf 5973286981)) (node (lf 15101305049) (lf 1022413883576811558) (lf 15101305049) (lf 15101305049)) (node (lf 3162383) (lf 8117414151631694954518) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1597573) (lf 3211559) (lf 6493992588950267789338) (lf 1597573)) (node (lf 1026919682161262724) (lf 123156980039724) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 6107521035) (lf 1008923976758198358) (lf 6107521035) (lf 6107521035)) (node (lf 64328208785445) (lf 1022438073504071728) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 10403045515) (lf 3391845) (lf 6789194542823244169252) (lf 10403045515)) (node (lf 131403519221903) (lf 1135030259721961516) (lf 131403519221903) (lf 131403519221903)) (node (lf 8781650092016033906830) (lf 8486529207877977800782) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1958091) (lf 7231790286609372577804) (lf 1958091) (lf 1958091))) (node (node (lf 1220629) (lf 131953073365104) (lf 999906882032795708) (lf 1220629)) (node (lf 9002857885867424645268) (lf 139653278974052) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311441649815) (lf 1022395190134030348) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056437) (lf 7969714093854136991758) (lf 2056437) (lf 2056437))) (node (node (lf 12684845197) (lf 138547391594580) (lf 12684845197) (lf 12684845197)) (node (lf 1613893) (lf 1008918478931624012) (lf 1613893) (lf 1613893)) (node (lf 139103053766861) (lf 1022435872735952918) (lf 139103053766861) (lf 139103053766861)) (node (lf 68727329366109) (lf 7231970434992514236436) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 565253) (lf 3522881) (lf 6936714450018637217824) (lf 565253)) (node (lf 8486285992611741450374) (lf 119858981978156) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 100344237589254090412032012) (lf 1135032462906196068) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1892455) (lf 1022425979681292348) (lf 1892455) (lf 1892455))) (node (node (lf 918813498284261508) (lf 3285391) (lf 6789194543922755797030) (lf 918813498284261508)) (node (lf 132503030849705) (lf 139650057748532) (lf 132503030849705) (lf 132503030849705)) (node (lf 114912858316945) (lf 139652607197268) (lf 114912858316945) (lf 114912858316945)) (node (lf 8389501005) (lf 8117288045344570212364) (lf 8389501005) (lf 8389501005))) (node (node (lf 118209782161559) (lf 123157517213792) (lf 8560226106682844512324) (lf 118209782161559)) (node (lf 3825639449) (lf 1008908583192756276) (lf 3825639449) (lf 3825639449)) (node (lf 53332287348821) (lf 124809469067276) (lf 53332287348821) (lf 53332287348821)) (node (lf 8389566565) (lf 7969822180245194080270) (lf 8389566565) (lf 8389566565))) (node (node (lf 990895282853200012) (lf 1135026961791287386) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 1026932878448541828) (lf 17047142484) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 140202699579599) (lf 124809469181978) (lf 140202699579599) (lf 140202699579599)) (node (lf 2089201) (lf 8559982887014198624278) (lf 2089201) (lf 2089201)))) (node (node (node (lf 204817) (lf 3490127) (lf 7231952427191074488352) (lf 204817)) (node (lf 11879653543) (lf 927853678659469356) (lf 11879653543) (lf 11879653543)) (node (lf 130305886822541) (lf 1035940071327039564) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129454243941) (lf 124809469526084) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 5435957263) (lf 3416479) (lf 7674692308155511570480) (lf 5435957263)) (node (lf 12282388643) (lf 131953879007344) (lf 12282388643) (lf 12282388643)) (node (lf 8855446076609772716176) (lf 8486529212276024311894) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 17114718439) (lf 8117459182130410602508) (lf 17114718439) (lf 17114718439))) (node (node (lf 5972959257) (lf 112155823800327) (lf 8560280160873489334360) (lf 5972959257)) (node (lf 9224218816401005428890) (lf 1008905279020630068) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 12765696388745191374922) (lf 1022435872199081998) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 2023639) (lf 5903633724897170210836) (lf 2023639) (lf 2023639))) (node (node (lf 794657) (lf 139653009899527) (lf 794657) (lf 794657)) (node (lf 127008023109831) (lf 1080989267109216356) (lf 127008023109831) (lf 127008023109831)) (node (lf 1585320401054597152) (lf 1044959918857977888) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3178761) (lf 999890386807996438) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1384593) (lf 3277145) (lf 999906880153747488) (lf 1384593)) (node (lf 12550758539) (lf 123151745450028) (lf 12550758539) (lf 12550758539)) (node (lf 131405666967751) (lf 9298167931624653324364) (lf 131405666967751) (lf 131405666967751)) (node (lf 16175145161) (lf 138003609223256) (lf 16175145161) (lf 16175145161))) (node (node (lf 14027202705) (lf 117656670355500) (lf 999920075367219248) (lf 14027202705)) (node (lf 101716973740197) (lf 139651802579022) (lf 101716973740197) (lf 101716973740197)) (node (lf 64327403610133) (lf 8855464099248444571744) (lf 64327403610133) (lf 64327403610133)) (node (lf 16175177961) (lf 7969669057857863204878) (lf 16175177961) (lf 16175177961))) (node (node (lf 1270064574753816586) (lf 1080977169192976462) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 466977) (lf 1144039661758087220) (lf 466977) (lf 466977)) (node (lf 9224371956933029675162) (lf 1022431474555158548) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2007225) (lf 999887088138846228) (lf 2007225) (lf 2007225))) (node (node (lf 1351717) (lf 1135039056419192944) (lf 1351717) (lf 1351717)) (node (lf 7047159881) (lf 963883582437900366) (lf 7047159881) (lf 7047159881)) (node (lf 15101304993) (lf 1022424878693253158) (lf 15101304993) (lf 15101304993)) (node (lf 3227925) (lf 8117459187627968741398) (lf 3227925) (lf 3227925)))))) (node (node (node (node (node (lf 155655) (lf 3211543) (lf 999920073622388758) (lf 155655)) (node (lf 55528894341157) (lf 139654889250940) (lf 55528894341157) (lf 55528894341157)) (node (lf 14027399365) (lf 1080977172749746254) (lf 14027399365) (lf 14027399365)) (node (lf 8302034753247350751392) (lf 138003608813606) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 7379454317793767374980) (lf 3440987) (lf 7969930276531855818784) (lf 7379454317793767374980)) (node (lf 33538393350157) (lf 981902372551442476) (lf 33538393350157) (lf 33538393350157)) (node (lf 122609439695047) (lf 1144046260438564940) (lf 122609439695047) (lf 122609439695047)) (node (lf 909387) (lf 127558584352872) (lf 909387) (lf 909387))) (node (node (lf 1812127763) (lf 138547391594540) (lf 999902483717783608) (lf 1812127763)) (node (lf 103916265447589) (lf 17047076948) (lf 103916265447589) (lf 103916265447589)) (node (lf 1761367) (lf 9298240000213807661152) (lf 1761367) (lf 1761367)) (node (lf 132507057660081) (lf 6493947546356924235790) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14698373275) (lf 139651801792519) (lf 14698373275) (lf 14698373275)) (node (lf 3825606689) (lf 113262181400654) (lf 3825606689) (lf 3825606689)) (node (lf 53332555817045) (lf 1044959918052671508) (lf 53332555817045) (lf 53332555817045)) (node (lf 1908921) (lf 7674584206371291693076) (lf 1908921) (lf 1908921)))) (node (node (node (lf 1204363) (lf 3522861) (lf 999895884634652698) (lf 1204363)) (node (lf 1324114368224616454) (lf 918833285130780716) (lf 1324114368224616454) (lf 1324114368224616454)) (node (lf 13893198019) (lf 139652339548246) (lf 13893198019) (lf 13893198019)) (node (lf 130307766132901) (lf 1022424879901212728) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 7453250302387237781643) (lf 3408231) (lf 8560081973902582349860) (lf 7453250302387237781643)) (node (lf 8781442908838841073806) (lf 139653412601900) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 62127843434513) (lf 1144052857642647630) (lf 62127843434513) (lf 62127843434513)) (node (lf 2056363) (lf 999881590043754508) (lf 2056363) (lf 2056363))) (node (node (lf 83418980840614172431630340) (lf 98961684070407) (lf 999913479102660668) (lf 83418980840614172431630340)) (node (lf 135802102669463) (lf 102266796671028) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804653068487) (lf 1022407284762116108) (lf 135804653068487) (lf 135804653068487)) (node (lf 2023651) (lf 7969732108252646506510) (lf 2023651) (lf 2023651))) (node (node (lf 14832378005) (lf 1008923973335646294) (lf 14832378005) (lf 14832378005)) (node (lf 97926090784102505085681668) (lf 1026933976952766542) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16980353229) (lf 1022405086678351898) (lf 16980353229) (lf 16980353229)) (node (lf 114852565098911132447113276) (lf 999907978860085268) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1105927) (lf 3260741) (lf 999890387479085088) (lf 1105927)) (node (lf 2751782949) (lf 17047142444) (lf 2751782949) (lf 2751782949)) (node (lf 114912724082829) (lf 1135039059975962736) (lf 114912724082829) (lf 114912724082829)) (node (lf 108203214782563297027211302) (lf 990895278759051324) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 113811198713999) (lf 3482023) (lf 8560136018197622521894) (lf 113811198713999)) (node (lf 131953275027600) (lf 117659959410774) (lf 131953275027600) (lf 131953275027600)) (node (lf 132505178595473) (lf 139653009899604) (lf 132505178595473) (lf 132505178595473)) (node (lf 16980484325) (lf 6936768482219049484300) (lf 16980484325) (lf 16980484325))) (node (node (lf 963870386017198214) (lf 113262180999246) (lf 8560226107782356140102) (lf 963870386017198214)) (node (lf 12416639129) (lf 918833285667848244) (lf 12416639129) (lf 12416639129)) (node (lf 12691792317210438565912) (lf 1022401787338113038) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 7852433461) (lf 999902480899211278) (lf 7852433461) (lf 7852433461))) (node (node (lf 270363) (lf 1026943869403299936) (lf 270363) (lf 270363)) (node (lf 98531217785703672605851654) (lf 1008926175513018458) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1144037465621446862) (lf 1022413883174158368) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 1974497) (lf 7305631311597431685142) (lf 1974497) (lf 1974497)))) (node (node (node (lf 598057) (lf 3375445) (lf 8560118000500578123808) (lf 598057)) (node (lf 15637749925) (lf 1035940071326973996) (lf 15637749925) (lf 15637749925)) (node (lf 8707854107422429315212) (lf 8265105227498765598796) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 108807456308923179341512744) (lf 1022438074980466758) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 5436088337) (lf 3383707) (lf 7674728336952530599984) (lf 5436088337)) (node (lf 1482805) (lf 963882482120966220) (lf 1482805) (lf 1482805)) (node (lf 6107586579) (lf 8412724223781565628506) (lf 6107586579) (lf 6107586579)) (node (lf 16040714415) (lf 8560280119092047478796) (lf 16040714415) (lf 16040714415))) (node (node (lf 14563877015) (lf 1026932871938015239) (lf 14563877015) (lf 14563877015)) (node (lf 8389107757) (lf 8412679166894570913844) (lf 8389107757) (lf 8389107757)) (node (lf 122610379350227) (lf 1022399588717477908) (lf 122610379350227) (lf 122610379350227)) (node (lf 16577781975) (lf 999881590580625428) (lf 16577781975) (lf 16577781975))) (node (node (lf 123156108083344) (lf 1080989263820882020) (lf 123156108083344) (lf 123156108083344)) (node (lf 8486466157489704943750) (lf 139654084345968) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 123710025179345) (lf 1022420480512458788) (lf 123710025179345) (lf 123710025179345)) (node (lf 3326217) (lf 8117360108436166410262) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 548875) (lf 3162395) (lf 6936696432321592819738) (lf 548875)) (node (lf 99517145063587) (lf 12215238700) (lf 99517145063587) (lf 99517145063587)) (node (lf 15638077641) (lf 123157785346132) (lf 15638077641) (lf 15638077641)) (node (lf 811043) (lf 1022420481317765168) (lf 811043) (lf 811043))) (node (node (lf 2885787659) (lf 3318163) (lf 8117540257918819696672) (lf 2885787659)) (node (lf 90673421238059478307651620) (lf 1026940568519524396) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 131405532684431) (lf 139651801841742) (lf 131405532684431) (lf 131405532684431)) (node (lf 1958125) (lf 6936615359831718608908) (lf 1958125) (lf 1958125))) (node (node (lf 14161191059) (lf 17046757420) (lf 999913478834225208) (lf 14161191059)) (node (lf 134702591025301) (lf 1008926174976147546) (lf 134702591025301) (lf 134702591025301)) (node (lf 122610110882003) (lf 9298240002412830916708) (lf 122610110882003) (lf 122610110882003)) (node (lf 16174948529) (lf 999883789201260558) (lf 16174948529) (lf 16174948529))) (node (node (lf 10805797013) (lf 119855827861588) (lf 10805797013) (lf 10805797013)) (node (lf 13356277955) (lf 125356809306212) (lf 13356277955) (lf 13356277955)) (node (lf 68725718605909) (lf 1022408384944848918) (lf 68725718605909) (lf 68725718605909)) (node (lf 1024123) (lf 6936768486617095995412) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1597587) (lf 3178809) (lf 999913476820959258) (lf 1597587)) (node (lf 127005338443943) (lf 1026919677798285356) (lf 127005338443943) (lf 127005338443943)) (node (lf 14698504331) (lf 1135026965348057178) (lf 14698504331) (lf 14698504331)) (node (lf 130307497435301) (lf 1022438074040942648) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 9887797105876965343236) (lf 3178857) (lf 7674692301558441803812) (lf 9887797105876965343236)) (node (lf 1450033) (lf 102266662404148) (lf 1450033) (lf 1450033)) (node (lf 101553310987325458780586000) (lf 1135024762163740756) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7584194661) (lf 6125039685380314759180) (lf 7584194661) (lf 7584194661))) (node (node (lf 12147957909) (lf 1035926877187244037) (lf 8560280145480326545468) (lf 12147957909)) (node (lf 1107986675685277862) (lf 1008906384169500724) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 9076798002144061571270) (lf 846753702403866636) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2056403) (lf 6789194530728616263694) (lf 2056403) (lf 2056403))) (node (node (lf 12684796045) (lf 1080981567373705302) (lf 12684796045) (lf 12684796045)) (node (lf 97926681115943860034904068) (lf 139651802644558) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 140202833862875) (lf 846761398985261082) (lf 140202833862875) (lf 140202833862875)) (node (lf 139104664395965) (lf 5903651740395191353366) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 581639) (lf 3211591) (lf 7231916398394055458848) (lf 581639)) (node (lf 3288670245) (lf 117660227125292) (lf 3288670245) (lf 3288670245)) (node (lf 130306155323589) (lf 8412643151291691417676) (lf 130306155323589) (lf 130306155323589)) (node (lf 131407143297191) (lf 138003608993852) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 7600842263877932630150) (lf 3473779) (lf 7674674293757002055728) (lf 7600842263877932630150)) (node (lf 3557187619) (lf 138550680338556) (lf 3557187619) (lf 3557187619)) (node (lf 132506252353737) (lf 139653412601940) (lf 132506252353737) (lf 132506252353737)) (node (lf 1957999) (lf 999895883695128588) (lf 1957999) (lf 1957999))) (node (node (lf 2214797335) (lf 123157785649248) (lf 999920076843614278) (lf 2214797335)) (node (lf 103916399648939) (lf 8855355988668131672116) (lf 103916399648939) (lf 103916399648939)) (node (lf 15101272279) (lf 1022413881966198798) (lf 15101272279) (lf 15101272279)) (node (lf 16980549861) (lf 8117504219226196017166) (lf 16980549861) (lf 16980549861))) (node (node (lf 1812127759) (lf 1080987064797626464) (lf 1812127759) (lf 1812127759)) (node (lf 118210990497987) (lf 139652607950938) (lf 118210990497987) (lf 118210990497987)) (node (lf 53332555800609) (lf 1022424878290599968) (lf 53332555800609) (lf 53332555800609)) (node (lf 3227907) (lf 999887088273063958) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1384583) (lf 3490133) (lf 7969840204539308245024) (lf 1384583)) (node (lf 8560118009301034123428) (lf 981897974504865836) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 12322920481182758551622) (lf 1144031966787190860) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 15638257893) (lf 1022435876628267088) (lf 15638257893) (lf 15638257893))) (node (node (lf 11879456911) (lf 11678031916) (lf 999907980739133488) (lf 11879456911)) (node (lf 33538930286613) (lf 1135019267961356364) (lf 33538930286613) (lf 33538930286613)) (node (lf 14698569923) (lf 1144037465284935770) (lf 14698569923) (lf 14698569923)) (node (lf 13577312605488510992464) (lf 5682272792713718054926) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 12416458905) (lf 139651668025420) (lf 12416458905) (lf 12416458905)) (node (lf 16980091067) (lf 9298140896832749518900) (lf 16980091067) (lf 16980091067)) (node (lf 121510733439131) (lf 1022408384810631188) (lf 121510733439131) (lf 121510733439131)) (node (lf 2023641) (lf 6493974571253223391252) (lf 2023641) (lf 2023641))) (node (node (lf 11208532131) (lf 1080990361923141637) (lf 11208532131) (lf 11208532131)) (node (lf 5973286983) (lf 963882482926272588) (lf 5973286983) (lf 5973286983)) (node (lf 123710025113761) (lf 1022435873675477028) (lf 123710025113761) (lf 123710025113761)) (node (lf 3260685) (lf 8560117995003019984918) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260709) (lf 8117288053041151606810) (lf 77978150488493595035746308)) (node (lf 810740302977712260) (lf 11677630508) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 5302231115) (lf 138550948364372) (lf 5302231115) (lf 5302231115)) (node (lf 1859747) (lf 1022425978875985968) (lf 1859747) (lf 1859747))) (node (node (lf 10403029131) (lf 3490145) (lf 8560280130087163756576) (lf 10403029131)) (node (lf 97318524510351) (lf 1026943867054456876) (lf 97318524510351) (lf 97318524510351)) (node (lf 8781587041621250719886) (lf 8412724217184495861838) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1941675) (lf 5903624713299868942348) (lf 1941675) (lf 1941675))) (node (node (lf 12013756563) (lf 123156980342880) (lf 1044957171689521208) (lf 12013756563)) (node (lf 9002857885867424759956) (lf 1080987067549089888) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804653084887) (lf 1144052859253260390) (lf 135804653084887) (lf 135804653084887)) (node (lf 679987) (lf 6936696425724523053070) (lf 679987) (lf 679987))) (node (node (lf 10403094669) (lf 126450682986501) (lf 10403094669) (lf 10403094669)) (node (lf 14161600707) (lf 927853685638807628) (lf 14161600707) (lf 14161600707)) (node (lf 68725987057741) (lf 1022424877619511318) (lf 68725987057741) (lf 68725987057741)) (node (lf 2056411) (lf 7969822183543728963604) (lf 2056411) (lf 2056411)))) (node (node (node (lf 106501) (lf 3326265) (lf 6125057710773940551712) (lf 106501)) (node (lf 127005875298467) (lf 113261912113196) (lf 127005875298467) (lf 127005875298467)) (node (lf 51132727140365) (lf 1080987068354396256) (lf 51132727140365) (lf 51132727140365)) (node (lf 8707908163813707907236) (lf 882808887701962812) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 9731940491) (lf 3342697) (lf 8117504231320823922724) (lf 9731940491)) (node (lf 7583703081) (lf 1008905284255219764) (lf 7583703081) (lf 7583703081)) (node (lf 114912858317001) (lf 1035947767908483156) (lf 114912858317001) (lf 114912858317001)) (node (lf 8389501029) (lf 7305631306099873546252) (lf 8389501029) (lf 8389501029))) (node (node (lf 10256777027746147745798) (lf 113261912113159) (lf 8560181070686570725444) (lf 10256777027746147745798)) (node (lf 1107986125593821334) (lf 927843789899939892) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 9076798002144061472918) (lf 1022431474018287628) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1728691) (lf 999895883829346318) (lf 1728691) (lf 1728691))) (node (node (lf 846764701211852940) (lf 1035947767908483077) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 918844288368394372) (lf 126456051843156) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 122610245099727) (lf 1022431474957811738) (lf 122610245099727) (lf 122610245099727)) (node (lf 1148555360443678942) (lf 7969687076654419230742) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 1630343) (lf 3457357) (lf 999895885037305888) (lf 1630343)) (node (lf 7046832169) (lf 131953878499372) (lf 7046832169) (lf 7046832169)) (node (lf 130306155323533) (lf 981896874993287244) (lf 130306155323533) (lf 130306155323533)) (node (lf 9076843046387410583718) (lf 1022431477776384068) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1140973581) (lf 3219847) (lf 8560118009296671146032) (lf 1140973581)) (node (lf 12148170915) (lf 117660227846230) (lf 12148170915) (lf 12148170915)) (node (lf 8855378520966094717072) (lf 1144034166481567830) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 16175194343) (lf 999906878811570188) (lf 16175194343) (lf 16175194343))) (node (node (lf 3825410069) (lf 17047175301) (lf 8560280156475442823248) (lf 3825410069)) (node (lf 1126003273486450858) (lf 8855364995867386429492) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 15101272217) (lf 1022424877082640398) (lf 15101272217) (lf 15101272217)) (node (lf 7986798679) (lf 999920073085517838) (lf 7986798679) (lf 7986798679))) (node (node (lf 1318945) (lf 1135030260460388448) (lf 1318945) (lf 1318945)) (node (lf 118211393151171) (lf 1135030263614505056) (lf 118211393151171) (lf 118211393151171)) (node (lf 12986944727638820388896) (lf 1022438072430329888) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3514795) (lf 999889287296352278) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1384581) (lf 3178841) (lf 7674728328156437577760) (lf 1384581)) (node (lf 12550791339) (lf 139651801792556) (lf 12550791339) (lf 12550791339)) (node (lf 122609573945547) (lf 8412724216084984234060) (lf 122609573945547) (lf 122609573945547)) (node (lf 16175145189) (lf 1044959922079203408) (lf 16175145189) (lf 16175145189))) (node (node (lf 14026940557) (lf 112155286667271) (lf 8560226095687728234544) (lf 14026940557)) (node (lf 93091568025196665124454420) (lf 1035941175670653006) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 51133264076869) (lf 9298239996915272777818) (lf 51133264076869) (lf 51133264076869)) (node (lf 16175194321) (lf 6936651389728249266190) (lf 16175194321) (lf 16175194321))) (node (node (lf 1269787) (lf 1008919575289135182) (lf 1269787) (lf 1269787)) (node (lf 499761) (lf 9298167918430513791028) (lf 499761) (lf 499761)) (node (lf 122610245001371) (lf 1022420479438716948) (lf 122610245001371) (lf 122610245001371)) (node (lf 16577667257) (lf 7674566191972782178324) (lf 16577667257) (lf 16577667257))) (node (node (lf 12013854883) (lf 139653412855910) (lf 12013854883) (lf 12013854883)) (node (lf 7047028805) (lf 1080976073238118476) (lf 7047028805) (lf 7047028805)) (node (lf 123709890961569) (lf 1022418281623388198) (lf 123709890961569) (lf 123709890961569)) (node (lf 3211535) (lf 999902481436082198) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1138823) (lf 3309863) (lf 6936768489915630878746) (lf 1138823)) (node (lf 1026919682362613892) (lf 125356003328044) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 13893214411) (lf 1026938375267713110) (lf 13893214411) (lf 13893214411)) (node (lf 107598678076773038304280644) (lf 124809469362224) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 11476787339) (lf 3424613) (lf 6936768495413189017636) (lf 11476787339)) (node (lf 96218744414351) (lf 139653009899564) (lf 96218744414351) (lf 96218744414351)) (node (lf 1712209) (lf 1144039663502917710) (lf 1712209) (lf 1712209)) (node (lf 1958059) (lf 7674512144379207122956) (lf 1958059) (lf 1958059))) (node (node (lf 46732801122323) (lf 138550143131772) (lf 8117459208518689669180) (lf 46732801122323)) (node (lf 101717107957927) (lf 1080990366083973222) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804250415255) (lf 1022398488668962828) (lf 135804250415255) (lf 135804250415255)) (node (lf 2007267) (lf 8117288046444081840142) (lf 2007267) (lf 2007267))) (node (node (lf 14832328845) (lf 138547525812308) (lf 14832328845) (lf 14832328845)) (node (lf 55531042021443) (lf 1026932877441138764) (lf 55531042021443) (lf 55531042021443)) (node (lf 14832853197) (lf 1022438071759241238) (lf 14832853197) (lf 14832853197)) (node (lf 14020088513050675347548) (lf 7674692292762348781588) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 1155205) (lf 3547567) (lf 7969732118148251156512) (lf 1155205)) (node (lf 8486322021408760414342) (lf 123157516910636) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 100344827939107644646129676) (lf 139653279072356) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 65427989127207) (lf 936852083230507068) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 1171471) (lf 3375473) (lf 6936768496512700645414) (lf 1171471)) (node (lf 132503030849681) (lf 12483739822) (lf 132503030849681) (lf 132503030849681)) (node (lf 123709085573321) (lf 1026943867054456916) (lf 123709085573321) (lf 123709085573321)) (node (lf 8389500973) (lf 999887087601975308) (lf 8389500973) (lf 8389500973))) (node (node (lf 118209782145171) (lf 123157517230176) (lf 8560262135479863541828) (lf 118209782145171)) (node (lf 1405154423310975000) (lf 1026922981702271028) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 53332287348809) (lf 138003608600588) (lf 53332287348809) (lf 53332287348809)) (node (lf 8389566549) (lf 999900281875922958) (lf 8389566549) (lf 8389566549))) (node (node (lf 990895282450497676) (lf 1135026961925505114) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 1026932878649892996) (lf 1026938374999277654) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 9371954918371161194702) (lf 138003608715290) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 2089185) (lf 6493974572352735019030) (lf 2089185) (lf 2089185)))) (node (node (node (lf 335889) (lf 3211601) (lf 7674674284960909033504) (lf 335889)) (node (lf 12416524455) (lf 112155823800364) (lf 12416524455) (lf 12416524455)) (node (lf 8707854109071898132676) (lf 1080976068271833164) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 57731273498697) (lf 138003609059396) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 2214731789) (lf 3441021) (lf 7969840213335401267248) (lf 2214731789)) (node (lf 12282388627) (lf 138550948774012) (lf 12282388627) (lf 12282388627)) (node (lf 1728595) (lf 1144039664039788630) (lf 1728595) (lf 1728595)) (node (lf 16040911055) (lf 7969930265536739541004) (lf 16040911055) (lf 16040911055))) (node (node (lf 5973155865) (lf 112159246417996) (lf 1044957174105440348) (lf 5973155865)) (node (lf 1126002723126591642) (lf 1026919677798547508) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 12765696388745191374874) (lf 1022438071222370318) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 2023607) (lf 6493929535256949604372) (lf 2023607) (lf 2023607))) (node (node (lf 6509830169) (lf 139653010219104) (lf 6509830169) (lf 6509830169)) (node (lf 7896134315035445444742) (lf 1135032462637760612) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 12986944727638820388896) (lf 1022408385884373028) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3211529) (lf 6789194535126662774806) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1646737) (lf 3293529) (lf 8560172043696106668064) (lf 1646737)) (node (lf 837765199679471754) (lf 125351037141036) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 114912858267791) (lf 1144037464345411660) (lf 114912858267791) (lf 114912858267791)) (node (lf 16175145129) (lf 1044959922616074328) (lf 16175145129) (lf 16175145129))) (node (node (lf 7674638256168252850316) (lf 125351036813319) (lf 8560280138883256778800) (lf 7674638256168252850316)) (node (lf 101716973740181) (lf 119858445107284) (lf 101716973740181) (lf 101716973740181)) (node (lf 51132995510293) (lf 9298185957018279116896) (lf 51132995510293) (lf 51132995510293)) (node (lf 132507057856721) (lf 8117243010447808053262) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12550627475) (lf 1080977169327194190) (lf 12550627475) (lf 12550627475)) (node (lf 401441) (lf 1144040761269731380) (lf 401441) (lf 401441)) (node (lf 9224371956933029609626) (lf 1022435872601735188) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16443580633) (lf 8560009907512451268628) (lf 16443580633) (lf 16443580633))) (node (node (lf 29140078338083) (lf 1135039056553410672) (lf 29140078338083) (lf 29140078338083)) (node (lf 13490512069) (lf 981897980947415118) (lf 13490512069) (lf 13490512069)) (node (lf 15101272273) (lf 1022425978204897318) (lf 15101272273) (lf 15101272273)) (node (lf 3277077) (lf 999907978994302998) (lf 3277077) (lf 3277077)))))) (node (node (node (node (node (lf 548871) (lf 3277079) (lf 1044957169407819798) (lf 548871)) (node (lf 88253503491431971867082756) (lf 139654889177095) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14564270277) (lf 1135020368278290510) (lf 14564270277) (lf 14564270277)) (node (lf 827491) (lf 1044959919260631078) (lf 827491) (lf 827491))) (node (node (lf 1138699) (lf 3473755) (lf 8117504229121800667168) (lf 1138699)) (node (lf 33538124849165) (lf 1135024762163740716) (lf 33538124849165) (lf 33538124849165)) (node (lf 113813078204559) (lf 1144052857508429900) (lf 113813078204559) (lf 113813078204559)) (node (lf 909355) (lf 138004280361064) (lf 909355) (lf 909355))) (node (node (lf 10134659219) (lf 17046011909) (lf 8560136028093227171896) (lf 10134659219)) (node (lf 103916265447573) (lf 1008923975952891990) (lf 103916265447573) (lf 103916265447573)) (node (lf 48934106488855) (lf 1144046261780742240) (lf 48934106488855) (lf 48934106488855)) (node (lf 16175145169) (lf 6789095451536813932558) (lf 16175145169) (lf 16175145169))) (node (node (lf 120409073868947) (lf 139651802259534) (lf 120409073868947) (lf 120409073868947)) (node (lf 1441184869865881632) (lf 12483739732) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 53332555817037) (lf 1022401787874983958) (lf 53332555817037) (lf 53332555817037)) (node (lf 1777849) (lf 8117306064141126238228) (lf 1777849) (lf 1777849)))) (node (node (node (lf 1335435) (lf 3309873) (lf 999900282681229338) (lf 1335435)) (node (lf 1324114368157466630) (lf 98961684070444) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 14698537163) (lf 1008926175781453914) (lf 14698537163) (lf 14698537163)) (node (lf 134705812644037) (lf 1022425979412856888) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 1155085) (lf 3424615) (lf 7674674287159932289060) (lf 1155085)) (node (lf 1071953480082866318) (lf 1135039055815114796) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 62128917192781) (lf 981902372551442516) (lf 62128917192781) (lf 62128917192781)) (node (lf 1663147) (lf 8559964867118130970636) (lf 1663147) (lf 1663147))) (node (node (lf 10182981059645083369476) (lf 98965106884660) (lf 8117540273311982485564) (lf 10182981059645083369476)) (node (lf 100617327796375) (lf 100067638411316) (lf 100617327796375) (lf 100617327796375)) (node (lf 122609976533143) (lf 1022408384273760268) (lf 122609976533143) (lf 122609976533143)) (node (lf 2023635) (lf 6936723447322287325198) (lf 2023635) (lf 2023635))) (node (node (lf 12684894349) (lf 1026938371710943318) (lf 12684894349) (lf 12684894349)) (node (lf 97926681079912863791333380) (lf 1035941176207523918) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1135030266232520908) (lf 1022407285701640218) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 16980549821) (lf 8117504222524730900500) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 122887) (lf 3293509) (lf 8560036935707285307424) (lf 122887)) (node (lf 3288670247) (lf 112162668904492) (lf 3288670247) (lf 3288670247)) (node (lf 121509793849541) (lf 139654084378736) (lf 121509793849541) (lf 121509793849541)) (node (lf 135805324288199) (lf 1022438074309378108) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 113811198697611) (lf 3506545) (lf 999913477626265638) (lf 113811198697611)) (node (lf 1080961229026295952) (lf 123157517549664) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 132505178579145) (lf 1135032458745249876) (lf 132505178579145) (lf 132505178579145)) (node (lf 15906676941) (lf 7231916387398939181068) (lf 15906676941) (lf 15906676941))) (node (node (lf 963870385950048390) (lf 113262181015630) (lf 8117540278809540624454) (lf 963870385950048390)) (node (lf 12416622761) (lf 7896125296833490157620) (lf 12416622761) (lf 12416622761)) (node (lf 12691760790363645214744) (lf 1022405085873045518) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 2072821) (lf 999906878945787918) (lf 2072821) (lf 2072821))) (node (node (lf 2214780943) (lf 1035951066443415557) (lf 2214780943) (lf 2214780943)) (node (lf 98531217821732469624815622) (lf 1026940574022533210) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1144036915530088654) (lf 1022418281220735008) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 139654890127584) (lf 7674566193072293806102) (lf 139654890127584) (lf 139654890127584)))) (node (node (node (lf 79791760605869320014184452) (lf 3391829) (lf 7231970441589584003104) (lf 79791760605869320014184452)) (node (lf 12416589993) (lf 1080976068271767596) (lf 12416589993) (lf 12416589993)) (node (lf 8707854109071898083468) (lf 8486466156383682871372) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 13282128667113555558440) (lf 124809469542470) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 5436219409) (lf 126452897726469) (lf 7969876242132420296752) (lf 5436219409)) (node (lf 31339638579221) (lf 981896880630480972) (lf 31339638579221) (lf 31339638579221)) (node (lf 14698602707) (lf 8486511200076538052698) (lf 14698602707) (lf 14698602707)) (node (lf 1974385) (lf 5534689832924518449166) (lf 1974385) (lf 1974385))) (node (node (lf 10805780629) (lf 1035940071326973957) (lf 10805780629) (lf 10805780629)) (node (lf 68723570810925) (lf 9298122882434240004148) (lf 68723570810925) (lf 68723570810925)) (node (lf 122610379350219) (lf 1022401787740766228) (lf 122610379350219) (lf 122610379350219)) (node (lf 16577781943) (lf 5903651739295679725588) (lf 16577781943) (lf 16577781943))) (node (node (lf 1335331) (lf 1080989262411497479) (lf 1335331) (lf 1335331)) (node (lf 1646665) (lf 139654889652348) (lf 1646665) (lf 1646665)) (node (lf 15101321433) (lf 1022424878559035428) (lf 15101321433) (lf 15101321433)) (node (lf 3178765) (lf 999895884366217238) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 286739) (lf 3178789) (lf 7231844337501482516506) (lf 286739)) (node (lf 125905424130211) (lf 12483674156) (lf 125905424130211) (lf 125905424130211)) (node (lf 15638143177) (lf 125356808634452) (lf 15638143177) (lf 15638143177)) (node (lf 1876195) (lf 846773495223779376) (lf 1876195) (lf 1876195))) (node (node (lf 5033271307) (lf 3375457) (lf 999917875270189088) (lf 5033271307)) (node (lf 90673421238059478307651596) (lf 1080983764853276716) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 131406606491791) (lf 8855401038958056620110) (lf 131406606491791) (lf 131406606491791)) (node (lf 1941731) (lf 7674485122781442850828) (lf 1941731) (lf 1941731))) (node (node (lf 10403111059) (lf 98967724531764) (lf 999917876880801848) (lf 10403111059)) (node (lf 103915996881045) (lf 1080983769014206554) (lf 103915996881045) (lf 103915996881045)) (node (lf 119311441748167) (lf 1144046262049177700) (lf 119311441748167) (lf 119311441748167)) (node (lf 8892402629997261095088) (lf 8559982882616152113166) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10805797005) (lf 123154228576340) (lf 10805797005) (lf 10805797005)) (node (lf 13624713411) (lf 131953879072880) (lf 13624713411) (lf 13624713411)) (node (lf 68725718605901) (lf 1022413882503069718) (lf 68725718605901) (lf 68725718605901)) (node (lf 1007707) (lf 8117360107336654782484) (lf 1007707) (lf 1007707)))) (node (node (node (lf 1597603) (lf 3211577) (lf 999920073890824218) (lf 1597603)) (node (lf 127005875314855) (lf 1080962874132037676) (lf 127005875314855) (lf 127005875314855)) (node (lf 1679437) (lf 139652607983706) (lf 1679437) (lf 1679437)) (node (lf 134705543946405) (lf 124809469427768) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 81000834017446539126980612) (lf 3211625) (lf 8117414159328276348964) (lf 81000834017446539126980612)) (node (lf 3288703017) (lf 918833291707646004) (lf 3288703017) (lf 3288703017)) (node (lf 101553901283135817486237712) (lf 139652338729044) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8389533805) (lf 6493974566855176880140) (lf 8389533805) (lf 8389533805))) (node (node (lf 810731505810817156) (lf 139650056749061) (lf 1044957171957956668) (lf 810731505810817156)) (node (lf 1107986675685277846) (lf 1026920782679015476) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 8191327264458147414166) (lf 1022420478901846028) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2056371) (lf 6936768483318561112078) (lf 2056371) (lf 2056371))) (node (node (lf 14832279693) (lf 139652339130454) (lf 14832279693) (lf 14832279693)) (node (lf 125907571876035) (lf 119858981978196) (lf 125907571876035) (lf 125907571876035)) (node (lf 123710025162959) (lf 1022420479841370138) (lf 123710025162959) (lf 123710025162959)) (node (lf 9335178535360133824700) (lf 6493947550754970746902) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1171591) (lf 3293511) (lf 7674638256163890004000) (lf 1171591)) (node (lf 3825541157) (lf 123157785346092) (lf 3825541157) (lf 3825541157)) (node (lf 114912724033677) (lf 9298086866831360507980) (lf 114912724033677) (lf 114912724033677)) (node (lf 9076870068535266394310) (lf 1044938474623098940) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 927837190414786694) (lf 3252619) (lf 7969822198936891752496) (lf 927837190414786694)) (node (lf 3557187603) (lf 17047142574) (lf 3557187603) (lf 3557187603)) (node (lf 132506252353681) (lf 1135039055815114836) (lf 132506252353681) (lf 132506252353681)) (node (lf 7584211047) (lf 6936804511016068513804) (lf 7584211047) (lf 7584211047))) (node (node (lf 3825410071) (lf 123157785665632) (lf 999917878491414608) (lf 3825410071)) (node (lf 103916399648923) (lf 1144026467618357300) (lf 103916399648923) (lf 103916399648923)) (node (lf 14564384969) (lf 1022418280012775438) (lf 14564384969) (lf 14564384969)) (node (lf 16980549813) (lf 999913476015652878) (lf 16980549813) (lf 16980549813))) (node (node (lf 221207) (lf 1080987063388209159) (lf 221207) (lf 221207)) (node (lf 127007083520195) (lf 1026943872557416544) (lf 127007083520195) (lf 127007083520195)) (node (lf 53332555735073) (lf 1022425977802244128) (lf 53332555735073) (lf 53332555735073)) (node (lf 3260675) (lf 8560009908611962896406) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1646727) (lf 3424599) (lf 8117414157129253093408) (lf 1646727)) (node (lf 1400875) (lf 1008919572671741996) (lf 1400875) (lf 1400875)) (node (lf 12322920481182758551566) (lf 8265123241897275113548) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 16175145191) (lf 1022438075651555408) (lf 16175145191) (lf 16175145191))) (node (node (lf 14026940559) (lf 11678048300) (lf 7969930285327948841008) (lf 14026940559)) (node (lf 31339638464533) (lf 139651668361292) (lf 31339638464533) (lf 31339638464533)) (node (lf 14698569875) (lf 1144039664308224090) (lf 14698569875) (lf 14698569875)) (node (lf 13577312605488510992432) (lf 5903633721598635327502) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14563942553) (lf 139651668041804) (lf 14563942553) (lf 14563942553)) (node (lf 16980091061) (lf 1144034164199866420) (lf 16980091061) (lf 16980091061)) (node (lf 121510733373595) (lf 1022413882368851988) (lf 121510733373595) (lf 121510733373595)) (node (lf 2023609) (lf 6789122476433113088020) (lf 2023609) (lf 2023609))) (node (node (lf 11476967587) (lf 1080990363466727526) (lf 11476967587) (lf 11476967587)) (node (lf 7047028807) (lf 981896881435787340) (lf 7047028807) (lf 7047028807)) (node (lf 15101321377) (lf 1022438072698765348) (lf 15101321377) (lf 15101321377)) (node (lf 3293453) (lf 7674692293861860409366) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1138821) (lf 3309861) (lf 999887088541499418) (lf 1138821)) (node (lf 1026913085091496068) (lf 117659421818924) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 6107537483) (lf 17047175252) (lf 6107537483) (lf 6107537483)) (node (lf 1876069) (lf 1022431476434206768) (lf 1876069) (lf 1876069))) (node (node (lf 11476770955) (lf 3514795) (lf 1044957170078908448) (lf 11476770955)) (node (lf 97318524477583) (lf 1035951066443415596) (lf 97318524477583) (lf 97318524477583)) (node (lf 8781650092566125297806) (lf 8855446074954330406990) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1958115) (lf 6051198665889813790732) (lf 1958115) (lf 1958115))) (node (node (lf 14161240211) (lf 123156980359264) (lf 7969876248729490063420) (lf 14161240211)) (node (lf 9002839869819446395028) (lf 1135030263077634144) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122610110881943) (lf 1144052859924349040) (lf 122610110881943) (lf 122610110881943)) (node (lf 111830139851395718072385586) (lf 7305631307199385174030) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12684845205) (lf 131950321729620) (lf 12684845205) (lf 12684845205)) (node (lf 14161633475) (lf 112162400534604) (lf 14161633475) (lf 14161633475)) (node (lf 68725718556749) (lf 1022425977131155478) (lf 68725718556749) (lf 68725718556749)) (node (lf 2056379) (lf 8117396136133673811988) (lf 2056379) (lf 2056379)))) (node (node (node (lf 172037) (lf 3350935) (lf 6493992592248802672672) (lf 172037)) (node (lf 127005875364007) (lf 12214501420) (lf 127005875364007) (lf 127005875364007)) (node (lf 51132458639373) (lf 1135030263882940512) (lf 51132458639373) (lf 51132458639373)) (node (lf 9003056068993060733092) (lf 1022424880169648188) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 13758472331) (lf 3457387) (lf 8117540260117842952228) (lf 13758472331)) (node (lf 7583703057) (lf 1080962878293278772) (lf 7583703057) (lf 7583703057)) (node (lf 123709085573325) (lf 1080983764853276756) (lf 123709085573325) (lf 123709085573325)) (node (lf 7315693645) (lf 7674566187574735667212) (lf 7315693645) (lf 7315693645))) (node (node (lf 100615582834835) (lf 113261912580174) (lf 7969930296323065118788) (lf 100615582834835)) (node (lf 1515577) (lf 102266661666868) (lf 1515577) (lf 1515577)) (node (lf 9076798001593970114710) (lf 1022435872064864268) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9224480056518695862450) (lf 7305739393590442262542) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 990879889287708812) (lf 1080983766262743130) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 8412634141899923931268) (lf 131953610063956) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 140202699612375) (lf 1022435873004388378) (lf 140202699612375) (lf 140202699612375)) (node (lf 2089213) (lf 8117261029244364079126) (lf 2089213) (lf 2089213)))) (node (node (node (lf 204807) (lf 3359055) (lf 8560081971703559094304) (lf 204807)) (node (lf 7046897705) (lf 138550948364332) (lf 7046897705) (lf 7046897705)) (node (lf 130306960629957) (lf 1008918473160163404) (lf 130306960629957) (lf 130306960629957)) (node (lf 9076870067985174806694) (lf 1022435875822960708) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 2214731791) (lf 3375485) (lf 7231970450385677025328) (lf 2214731791)) (node (lf 12148170899) (lf 119859251101786) (lf 12148170899) (lf 12148170899)) (node (lf 8855446076609906966672) (lf 8486511197877514797142) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 16175194319) (lf 8560172032700990390284) (lf 16175194319) (lf 16175194319))) (node (node (lf 5972893717) (lf 17047175175) (lf 1044957173300133968) (lf 5972893717)) (node (lf 1126003273486450842) (lf 1144027567130001460) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1008925627905540248) (lf 1022425976594284558) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 2089207) (lf 8560280120191559106574) (lf 2089207) (lf 2089207))) (node (node (lf 270361) (lf 139653009899525) (lf 270361) (lf 270361)) (node (lf 127007486173379) (lf 139653010604128) (lf 127007486173379) (lf 127007486173379)) (node (lf 1585320401323098144) (lf 124809469231136) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3547567) (lf 6936723451720333836310) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1646725) (lf 3211609) (lf 7969876233336327274528) (lf 1646725)) (node (lf 11745452171) (lf 117653516222508) (lf 11745452171) (lf 11745452171)) (node (lf 114912858300559) (lf 8486511192379956658252) (lf 114912858300559) (lf 114912858300559)) (node (lf 15638241481) (lf 1022438076188426328) (lf 15638241481) (lf 15638241481))) (node (node (lf 11879587985) (lf 112159246352428) (lf 8117540266714912718896) (lf 11879587985)) (node (lf 93091568025198314593222676) (lf 1080977171944439886) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 51133264076821) (lf 1144046261378089050) (lf 51133264076821) (lf 51133264076821)) (node (lf 16175194289) (lf 7305586271203111387150) (lf 16175194289) (lf 16175194289))) (node (node (lf 6107127827) (lf 1035941170838618117) (lf 6107127827) (lf 6107127827)) (node (lf 499745) (lf 1144037462734798900) (lf 499745) (lf 499745)) (node (lf 120410684874907) (lf 1022424877485293588) (lf 120410684874907) (lf 120410684874907)) (node (lf 2007273) (lf 7969714097152671875092) (lf 2007273) (lf 2007273))) (node (node (lf 12013887651) (lf 139653412601863) (lf 12013887651) (lf 12013887651)) (node (lf 5973352521) (lf 1135019268766662732) (lf 5973352521) (lf 5973352521)) (node (lf 15101305041) (lf 846767996055027750) (lf 15101305041) (lf 15101305041)) (node (lf 3178773) (lf 999906879482658838) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1204359) (lf 3326247) (lf 7674638252865355120666) (lf 1204359)) (node (lf 1368103) (lf 138550143057964) (lf 1368103) (lf 1368103)) (node (lf 13758980291) (lf 1035945574522470486) (lf 13758980291) (lf 13758980291)) (node (lf 107598678076773038304280612) (lf 1044959919931719728) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 13624270987) (lf 3457381) (lf 7674638258362913259556) (lf 13624270987)) (node (lf 131403384938639) (lf 1080989262411497516) (lf 131403384938639) (lf 131403384938639)) (node (lf 53331750412365) (lf 1144040763014561870) (lf 53331750412365) (lf 53331750412365)) (node (lf 1859787) (lf 5682272791614206427148) (lf 1859787) (lf 1859787))) (node (node (lf 46732801155093) (lf 17047076997) (lf 999907981544439868) (lf 46732801155093)) (node (lf 101717107957911) (lf 1135039059170656368) (lf 101717107957911) (lf 101717107957911)) (node (lf 122609976631495) (lf 1022399588180606988) (lf 122609976631495) (lf 122609976631495)) (node (lf 2007251) (lf 999887087736193038) (lf 2007251) (lf 2007251))) (node (node (lf 14832607387) (lf 17046741076) (lf 14832607387) (lf 14832607387)) (node (lf 55530505183301) (lf 1080976072969683020) (lf 55530505183301) (lf 55530505183301)) (node (lf 16980353243) (lf 124809469149206) (lf 16980353243) (lf 16980353243)) (node (lf 14020088513050675347516) (lf 7969840197942238478356) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1220741) (lf 3178821) (lf 8117306070738196004896) (lf 1220741)) (node (lf 8486322024707362447494) (lf 125356540198956) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 100344827939109294114897932) (lf 1080990366889279590) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 57731273252903) (lf 1022431477239513148) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 5301739535) (lf 3408241) (lf 8117360117232259432486) (lf 5301739535)) (node (lf 97318457376912) (lf 112162401271884) (lf 97318457376912) (lf 97318457376912)) (node (lf 132505178595529) (lf 1035951066443415636) (lf 132505178595529) (lf 132505178595529)) (node (lf 7315497005) (lf 8560009903114404757516) (lf 7315497005) (lf 7315497005))) (node (node (lf 819738705199775878) (lf 126456051843077) (lf 999920076709396548) (lf 819738705199775878)) (node (lf 101717107974297) (lf 1135009372759359540) (lf 101717107974297) (lf 101717107974297)) (node (lf 53332287332425) (lf 1044959917515800588) (lf 53332287332425) (lf 53332287332425)) (node (lf 8389566517) (lf 8560117990604973473806) (lf 8389566517) (lf 8389566517))) (node (node (lf 990895282853150860) (lf 139652607549530) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 1630279) (lf 1080981570527821910) (lf 1630279) (lf 1630279)) (node (lf 1008928926708973774) (lf 1044959918455324698) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 2072817) (lf 6789122477532624715798) (lf 2072817) (lf 2072817)))) (node (node (node (lf 598033) (lf 3244369) (lf 7969822190140798730272) (lf 598033)) (node (lf 15637749927) (lf 963882476215304236) (lf 15637749927) (lf 15637749927)) (node (lf 8117504253868195217548) (lf 1135019264605585484) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 57731273498665) (lf 1044959921273897028) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 3288473613) (lf 3473789) (lf 8117414165925346115632) (lf 3288473613)) (node (lf 12550824099) (lf 17047175342) (lf 12550824099) (lf 12550824099)) (node (lf 5839167571) (lf 9298239994716249522262) (lf 5839167571) (lf 5839167571)) (node (lf 16040911023) (lf 999913475881435148) (lf 16040911023) (lf 16040911023))) (node (node (lf 10268893333) (lf 963882476215304199) (lf 10268893333) (lf 10268893333)) (node (lf 1548349) (lf 1080962874132299828) (lf 1548349) (lf 1548349)) (node (lf 12765696388745191309338) (lf 124809469083662) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 17114783975) (lf 6789077440436839301140) (lf 17114783975) (lf 17114783975))) (node (node (lf 6509830161) (lf 1035953265466703877) (lf 6509830161) (lf 6509830161)) (node (lf 8486430125394151096454) (lf 139653279039588) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 123710025212121) (lf 1022413883442593828) (lf 123710025212121) (lf 123710025212121)) (node (lf 3227913) (lf 6936768487716607623190) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1384601) (lf 3342681) (lf 8117459193125526880288) (lf 1384601)) (node (lf 24741897609229) (lf 131948912214060) (lf 24741897609229) (lf 24741897609229)) (node (lf 131406606508239) (lf 1144039663368699980) (lf 131406606508239) (lf 131406606508239)) (node (lf 8855486620552901755048) (lf 124809469722716) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1204243) (lf 126450682658821) (lf 7674692312553558081592) (lf 1204243)) (node (lf 103915996995749) (lf 123156980039764) (lf 103915996995749) (lf 103915996995749)) (node (lf 102762974726248130400632900) (lf 1144039664710877280) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507057856689) (lf 999881590177972238) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 14698111123) (lf 1135020364855738446) (lf 14698111123) (lf 14698111123)) (node (lf 4094107697) (lf 1144046258827952180) (lf 4094107697) (lf 4094107697)) (node (lf 9224362949183415074970) (lf 1022438071625023508) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 16443580601) (lf 6493992585651732906004) (lf 16443580601) (lf 16443580601))) (node (node (lf 29140078370853) (lf 139654083944560) (lf 29140078370853) (lf 29140078370853)) (node (lf 14027399367) (lf 1008919578711687246) (lf 14027399367) (lf 14027399367)) (node (lf 123709622460577) (lf 1022431475763118118) (lf 123709622460577) (lf 123709622460577)) (node (lf 3293461) (lf 8117504223624242528278) (lf 3293461) (lf 3293461)))))))
set_option maxRecDepth 524288 in
private def p40771 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x493c09d92b98686021295bd0411ef60bbc8314fa59f523bac2358fa4a56b01440298334a56740547e581cd1e394ac619b82f2a46f177446cd23711b120a639d86b50c0e1e3444c882911ae188417a84fd0f494abe39d86b50f3f1e343cf52918c224a42956c58f1bdd208e4628822899300f402184c908cd4aae20c9174a55317a40f252a78782399a952c369007e01043a5918a8f431e343d052918cde1d649484859918a2162951c03f007a006400b81bf036a15a40c5528189f24a02950c50f0e6d4a7e1718736a53b1d2c01f804105a20d0418b529b840a379294cc2451c0d33ae6758066a52f0a541ae529580ce33ac05952938db209d415552918daa1942947c591230d220644088e5111e174a8f3d1e7087118c63078630a51b0b6419646318e9219d4318489f918a227a3efc8cf0fbe019a258c4b124bf497c033528b8e761ad43038317062a07ec1af861f0f3e4a2644e88d111b94a1e0b18084a50b21d4401c8d310054a0e2aa8084a4db05b493647e18fc2019a940d279024649fe43b87f991aa1fe293ec58d19d949ee2c78c7ca4f30fcc2a5527780ce02ac675c7e90fb931ee2c48c7a98df32c42cb8c6e98f7163c2c68c5698e331c46758c7b0b16330a675c5850b0e317a638cceb18e2164465c44cf899e0212465c8d111961c5a43cc8cf10f11fce46987f2a4eb1e4c3ca85c0a4e7162c643527190ba1fa646a87e8a4df05bc936c0f7010949ae07c8084a4d30d8c59e47e18fc2048c45d87fca4cf152c8edc06723b621ea932c0670966497e92f87dea4c70fdc0ad85d10a964986259887924bf233c42f4813919e204a92ec9e913d6021292dc34106e149660778084a4af05c404252558db20a9a929d1750e7a1a043ce525189ce0e541ee524f866a0cb40878163028148f63ca857d0af61a6c91e524d81f2079404084d8a4970b8416f9204a493176426bc4d71101491e8af924581ee0792437c8d110dd216e44b885aa48703ec04248a9918a22a2920c3db0c9d48fe44885d6a47b1c9c3da523b89c6156a91cc0fb09b6020c16447d99102076c3ec888f0bb148de46d88908fa723643e9923591222252901c7970dc61aa42ba842d0856480c1ae51eb8c1247aa919c0ed0195480e16f9202a4631a7c398857e8c830f04320522f8a4e0cd2916c4b9092948ae20e845ca453102404252278f2e45ac1ad916f05be0b84904480d91a62032912d1db00cd45ae3cb86a704f209ec8b54833911a20ca45bc8b70d1548462139210a4471b6415152078f2e1cd416f82e1240e160290fc797243e15ea910c7970b3206142be857b0d4e487e39a835ca43b1f4c46c521b89421bc290cc4c908c5485e13a86a8a42b4814354521391ca220244ac1db0bb1215e1ed91668fab135c42b45358faa2252162c10f028d0b06162807b058108a611482aa8a5f14d4393852ea4231b5c354520f8852109401846458c121912906c25f04b218ca905c6110c2a08ea444c7d5111147d63cb91f49107236c4415209885a481e2158030a40b108c20f8030a4070b84018520185661bba8ffc6130c2a00c28fec8df10ab231442a51fb8dde47e646c88db117d47de270858b0ab547d61b687aea3e70acc37851f18d8e1aa28f7c60f0e9a1b1431951ed84ea0a9a453c8d1114d47ae1e0864490e322a44628870a3d3059409f51e79102239442951e59102239446b51e381a2033c01280790281478611c86df0479477e083812ea3bb014c11c86df232d476e45d87e0a3b30b7439b8113065d475e1c683de8637010412c81ed04310c46188872106354756273857aa3a704340858736a3a30b4c1aa51cf827e1da40a051cd85a20cba8b3c76722cd472e1ff847b09a9472639487350a59145628685150e6d471e8e3904904ae415a8e3c25304aa41928e2c1170ae613c28e1c3fb07ee422a8e0c03f02d20212292c64b08061492326c6110c9a1aa28dfc1ed042e08548dec751062946ee0f68216a3731d2c18a51b78c1e184c1db51b3a36641f41f8908a890b12141c983dca36b07cc13e51b387f20fd483a51afa35e46c41f183e108f20e3422e51b187fa0ffc22e51af890a4592823c171081e46aa821c6dd083a1aa281ad035208e091482150358496094481a452580a614928d6c25504a240da8d5c05304ba02128d4c19503363dc28d3c4210d51149611e802f07c1147e292851f0e6d46961ff847909b1468e02a8403010946863368218a33f0d2c8cec74b0631466e0d081a70631204646a8810a32f09648cb519982da07928cbc05303da08f2000c00d0006000403383c30fb6212e469884aa32b1034042519380f2155a284c4df0a7614228c8c6e50935463e3ad854f0a59135e472888e89a3134403e84d6a2d345a42c0518d893e17628bcc6070e861ae48bc518b85a60c628c4c88109c20e8c3ec886509fd461e29d85d2a30b183c31851838ed21cda8bbc795084215fa41dc79522ed1f5e3eb883aa3030ec4018517f8f2a139c2da84270af145f63ca84e70b6a109c2c0517b8e7e1af41b3879ea2f308143105177884e139c2c051758f1e13842c6855aa2e70e341fe8749077145c635e83650f4545be2bf873506b545b62c884fea2d715fc8b4c4ed09de00c28b3c6110dbe08dc32b516587260f928b1c7630f69458620a83c108d9326e36786d11935457e03c807f0591) (ReplayFast.packedGroup 6 0x4b9604e80d0914b2f245e98bb70b12076c98f8bbf114a4b9232ac7590ca94d1639b934387220ed29a0c6bd06ca1e7a99cc659077e193a32ac66d0c9e195434686df241a4ce411c533f8dbe193a99ec1f104294cee10a8636a67307b43195337871a0f72976d2ed11c14cd6470853525c14cce35b853b0e82137c2c883a309fe10e442a886aa6631b6c3af8401081e193a997c74b06954bf639e92fca65b164c5db532b874a20dc0335329a2de12521d9c6c707664612984c6c526114c9e1d19310a64b026c0645323821e058c09f532186ca290298fc5890a7648fe8b0923e91570da41ad48a5911223844504873a2be216e133834a88e3106427188a51156220c42d88730ac611c40e6850aa63b1f7440e8220a6370a9c154827304794c6612587dea62f09d41aa5315a61e157a989c09b01a148ee35b923aa623162c94188b6a61f47943d2530d8d7a1e928b0c883243a45828b6c3a30a76137c3a0916ca61704d440187cea6131d348c25307813648ca982c09b01954c0e2c3841711854c062c392e8a5ff135c2eb48a191762902436c4ff10da228297ec59525f71aec3ce52f9a3ca1e8297bc49f119d4b9e21392e6a5eb47943ce52f381de033a978c1c30bb14bbe44888830ab94bb629a85d2a30f164c8c352eb89c6163c974c4170ab54b9e2cc8578a5cb16ec2db8ba9252a2f22970c1db0bad4b7e130821ca52f09a433f529589c24a2e20c855aa50713fc4348884a4db484c8ba5263821e04fa929c0eb0109493e2d484e70af148ee1d1861ca4071ad43d24635a30a18d43a88261042947de07680ce89271a6c24951e3871a0f828e2c7c90f9d22de20b88b6a37f013497051af806a4a528d4c78d2515468613a9202a2e3098c8d0516f809e4b7a8b4d2b5249d45863c6925291cb1e548b448db808246fa46ac0e524c519063aa864091a701548d748d18f2e45ba467c6d322c123363ad928291931e5c94b48c584ce49b2461c78f247522ee3c69170917301448f1422984e608a245bc78f23ed22d60c791a8916314348e248a381e60b2230ec6070c39048601b8120841300e4104420b8072082a103c039040d0eae01d83aa874f00ec1d343a580760e921d4c03b075102be01a80ae816300d405840ab806a02aa056c035015902ce01a80b2826b012409a4125806e0492060c0470181088e02582228443012c11042278096089a094c03702510eb601d83ac844b012c1124127806e049a091c03702450f1602683c4878f01341e343c3809a0f0a1e5c04d07950f2602683c88c871824321486791b6219a44dc8db11351f8e47287e2912f2394451401591760052422c8bb1089205645d88148fdb22ec3f64861917622c2421c8bb10c11f3646787cc907b233c42147fb919e1fea412c83d104921ce44b887290db225c43648b3918a22da44ec8c5118520ae468882a90d32344434484991a2227241bc8371091223641b88b490ff20dc43f4863906e218a428c83710a1210644688b2904f2234413481d911a207240bc88d102d1f2e46a87ca9033235442047c991a61f223f2c8d310311c5e46687168fc7232438b468b91721a2a033c7e500cd1f763f180668fb71f7403347cf8fb6019a00ac7cf00291f463e880148f9b1f3400a47cb8f9600523cec78d0f391e963c687a48f471e343d1455f8f1e157a2b1c78f0ac5156e3c7855a8abb1e3c2ae45618f1e158230fc6070c3d18863038620872701541c952c980aa4b22963c04f258d47a602891e8a467013c91952bd89724af2264c6c30991494602a9250a39f01448e751dd84b247728f0c05323c14836307920ca3bf00fc8ef51d780aa475a162c051058947563ca91d4a3a31e5c8e8448580aa12128ddc2592375149612f85248473014c11c423b80a608ea11ec05304790906029824087c301541f043e580aa0f921efc05507bd0f7602a83dc87c701541f1516580aa45923dac7930f69458e3c99162847f014c11f42178082085a2bec7950af915ee3ca857a86bb1e5c1ae45818f2a16022bcc7950af115fe3ca857e83f318540fc43998c260e62066c04f0199034602780d08caf184432b414180a205020a1c0510285051e0288146828b01440a240cf809e033a064c04f0191032e02780ca817700f405d412f807e04ba09fc051027d18ce30786328c6f183c31b46558c221952329c6110ca5194630886508c9f184432742158082085210ec0410439086602082188437010410d43b780860eda1dac04307690eee02183ba8773010c1dc43bd80860ef21aac79706a90d5e3cb835686b31e5c1ac435b8f2e0d6a8bdc78d22f518d630786348c73183c31c47af8f221eba965c04f259518c63608630a4631e54918520b80a6482a8dbc043236d45ce02191728f931f2400a52e181ce4b82971c5e90aad4b861f584b0a5bf032404e92dd813e1aa296dc06702421fe43ee52d9963e0acc50f52d787c2184c1ca8736a5ab1cdc08c92cea5a71a8413d82790e6e4b4627484eb00614b3e35092cea503055c01d9280a59f1a7c05291fea59b06fc0dc809501754b2e0778477258d4b26239839387260f7a963c09f01954b16027805305494b0e35c8205051949063ad86d70c2219bc92052c180aa14ba95fc415093e11ba95cc34525714a0e1a2813b0661154e2a99282a57b1b5c20e8496a5771d7495a8335065a)) (q (ReplayFast.packedGroup 6 0x511e1f4838b0246511c1d254698c7e088aa33c63f04460f24428881ea8cb1f941105463806a03843e745198c8e14641f054618d2a1a9c231545f82da03ac914545d861204baa2dc2030751202e3a88638893321444054493892612627fec04d00923ff2413c6db0f690ae63ee8827057151661d288370fe1515e07d84daa8ab03d426c5453810601fc2ab54518666136a9ddc07f2775513ea238122a89b05bc0f2544b8d1a1a6c231544981020792a23c83710015116041807b09b1510e03f81e4a8831b9c16053ed8d5e4fb2a1fc3ef0fbd50f604182c6a8771abc39f83630f3d50e616893e6a86f1d9c36f82370ca11d3e3a787ae8667111422a86a886570ccc394832aa86b055c0808507026950ce2898556a86311f4066542f8fca088a673c0e919cd50b62ab84b707b950ae08a8736a8530404091542783e20862a12c5f10aad508e3148218a843146c0a0541f8e9218caa0ec5050aad506e192831f0e6d506619387368fdf205c3f75417a77a048aa0ac62b0771504e0f78216a823112c1da540f8206048aa06c66d076d502e23c852707b950263fc8122a80f082ca02c22328071f944075401902e1ffa9ffc1e904454ff61c691e30cda0ee29fdc38d07694fe604480c0a7ef189c1dc53f58fd202b29f9c09301d2032a9f8c7330e4a0cc29f7c26104314fb68fd879ca7d70c5418c93e984c6085a9f3c75d06594f9639e85930f414f8e07b9198a453010c91453e187ee174407284b0a7bf0d8452b4ce7812602ea65acce7197e162465a4ce78b26163467353dd89ce14c29edc4f10e6d4f661b28a4ca7af4a2430e53d581b2035c82753d381ca036c78853d187ee39d29e7ce631c0218fc73e53cd8f0a1c3a9e5c4f702454f263ee88410cd54f1635e873d0f3d4e6e82990f70ba243c2999d2d10a614bf604980c8a3c70ff48f1525383d2081a689cd8505e237c2511c36506c6288a517c043007a1182467c8cf278a166468393c50b3a167c4678a2f0b06345c6688c8503b64bf429a85d70bb214ec24f8ce10b6a328a686c79705b2460a166c2cd03fa0bd266fc2d92771320e92982a698d305840a24b5f81d6033a553c6dd046a195a467c7b70bc21e5c2c193c50ad215942dc85b70b3a1ec43d9938d27922d7c6828ca119be333c6418aa718d2127c20a86bf11264ccc42a88591a1a10e4467860f0e920e6c68987370cda0b7c31b939b0ca14f262c188e10a6a31a441d935f162931a60ed85d70bb231a429d8c8b093e3172634cc8f093e31a29e3c2d9065d4f16517883b26be2c3a9e1c275271d4da61289224a5fb238467b85990b3a341c66892fd19092d7e5af9368a61b1cf498653c185b20d5a9dac53b0bad28be9da8a2f188d4efe35b9390a77b1fb43fe53bb80f20b1a9dcc27506b94ede20b843ca76b28bc41d935f16414a169428546a7672dcc67d8205153128be3db8a2ea70f4b4c1aa4a2f8bc228ba9afc2d9271132ae35d87a2963f043c0a04a2f945e311458f8a2f9956311c6558a2f0b0630d40ed8c13270e4c7c9af4cab8f8e20ec16c8a2f0b0632ac0ba835d04ea07145808b15252a4c7c57b85bb16114e6e12c8214995728bc2c18caa945f28bc6228a2f163f20ec16c8b1f271309d49c49316945f22244708583145e22ec52a4a2f91122384517883a94ff0d049d24a2f85b2160c45d8a7f0e7a1e843ce835f06c62a7c1ab8a2f0e9206649cd53b1980a127c5fa53af8d3a0d729d6c35f0f414eae16c8736a7531b743b283db0c9d4e9e10287430c3d4e9616891b8a7471ddc3275369a6d21e729d0c73d0f414e7e3a48638a73b0b6c11d539b86820c529ccc2d106820c4a9cbc0dd01654e1e6099295180932ae9c38cab0ab92a7e35a86bd153d4e56270855ca7271b8c3da5391874618829b4c6bb26d14e3e1b491d096ab2d3424f8b54a71b0da49b2538b85a64b4c8e85389833e0d729c3c55d0abe138420c8c8aa70b0d3c39b5383a41e1aa29c0d2d306b54dfe3b28736a6fb1b1c9bdc75123094de63a48654a6cf1cfc35e9366a6ef0d749bac19f06a94dce0498030a6e31af43ce536f8eb2195a5afc73f0e7a2d7a9b6c6bb261d4dae0af813ea6d31af4533536786ce1e929b2c2d306ad4d8e13d8358a6c3115c3544cab8b76138c2708caaa6bf16ec610535d82ca0512990c0f108c1400e20e85be977f19643194ba98f6e2f9241dcbe50f6e20ea565c07909b522961698314907720ec4528be50e322b2a41dd34d10752e7e80181c71ea52e3e30185fd211d22860b0813e907720ec4508be3176e22945e9859303b64c84849912b26a206448ea8bbe907722842cc883a95971ed43718aca907722845f18bb7114a2f4c3e387570b3a2e7c39e858326421e84470853503b64d442ec8bbf093e2ea4213883b03264c840ed879526a2375c8388bbf09ce160439b834f171d2f263fc87da91432edc5e4934d11414bd635d92f5116d4d6e36383b891432f8c452858d0f8e1d5c45088d724264a545d493598dc21ed2996c185244d2296452932d0b5a2f929abc18526a94d1e37286a8a65b2f949a388a50f324cb43e35355884216742bf535385a61cda996cbd30b6e4cb45df8bd303b64c845db93518e7a14ec3d0934f91b2175a92fd25f095d2296452934d8f7a2f92452c8a517c94d2e35a873b0f394d262d287ae914b22949a3c7b717c5) (q (ReplayFast.packedGroup 6 0x56c2aedc40b01f2134aaecc38f076d575e20584790a260f72aeac4590769574e3ad875907c15746026838b2655573e17d8218ab9b04bc17e830d0e6d572e1c691e307ba572636e8650ab8f054ca074099812e026435455c58a2e56e2ae1c40b02ca145c2ab541588125052ae0c25929cd56fe03d8083017600a41da47e1806e1f82adec03702ae0fdc3f055bb871618fc1e255b982ca2c7aadbc03d01e2021297ec47709061aa2939c40b0bfa136a63dc493083a1244a2586e525f931c62dd939298ab31ec62a4c6f8b6616ac9398cf898ab31c463785930b2a315263dcc7b18e1121e243848d0d5156d614a829b0d511fbe08184fd288d02c605887ef24a50a4e08182ef024102be14180ae85170a2c3418292ab6718a418d55b182ca145c0a055af80960fbc31f87dd2b5b207411155ab824649fc2a155a98a42044c0a055a7821e47a2ad2c0290199568e24583dca32701f48c955a1848a07a4105559f84d6098c319559d89164c12acdc4d909a61b0c2325599813a0a54066559787fa122c99b519581f64652acac2970476009c066559380760fcc9125411880a5042767c37b06ee3b3aac8cd6d0c7e35e2ac7c37d06ee3832ac6c61919795626ac48e0d070a388aac5cd350ba234daac4c38107063822ac3c09b23fd56166db85d11b69560e1a09502934b01444d253f180a2014c9f8558181da0b1c14b93e6aaff183c30983bb00de01a44d0896f140227ac4ee84db2a4152ee27094ba934b1c9434b869f0e6201bc027805500d2136c24a85330b7a550c4d2555faabe378471182f11ae155f606b8d58aaf71bac6e855799ad2055c6e9557785da055409055758fd607743ef5573913a221aaadc6191bc9555eaab8e5f07e239d294cd55b253237c2ab8c2f124a555be0ad81531af955b6190823caad71ff4091556981d24bf2ab3c0dd2acb022c05553ef8c1e18549f7556381ce03646ac556185e22d72aafd55f1aea0bac6b5555f85da0bbc6f2555d9c7e1744721555b84a2092c6ee5559807600e46f3555787f20fd472a5553aaa61f6aaaac0dd01ca34d2aa9c7f90251554622c83baaa9f0c24a81554d9cea174473e554b8096011c6a5554981260332aa3d5471c3e091c703554784aa092c6f949c38096270c703551588025452aa2cdd72a8739c42e88e78aa8335f42e88d7aaa7f35e42838d64aa7b040c940553b9cde54e63758e1aaa6f0354912553590f6152aa81c60f0c2a540aa99ce291c4a10cc695553188fa0f7aa97c6191b9954b602680491b2d54ae6e385cd1c5954a639287310c22184c299853108f20f7aa93c4fd16b9543ea928dd52a1e374aa92d5250ba2173c73b55259cde173473655238c1e18541328218aa43129c1d18e54aa3f373427c8dd2aa3b12049f9551b89c61572a8cc60f0c260ee2a89d5131b85545e42087dcaa2b1844309851307c1544e31f8dceaa23112c20283b6aa1f172c6e854fd807e53f2a86cdf11b0a0bbc719550b80ce20dc1d65509880a03d422784daaa0f183c3088cc919a2196c66655059c660e1470f49cf9bc2186471249c99baa38b41c28e1a9387183c30889c31392196c4e752a7847a0a8a4e5c7e50f9d269639286970d3e1cc43088051009e01544e58537093626949538974aa07098c10c55019b8e37041778d68a9ff399c73c85071b3d53f6084809523fd53ee307861129f3020403f867ea9ef03ec26c54f58e9a1ebaa79c18302fe00c2942d2850269476e8ed8542a9e31a3434a82a6a9df0e341dc54ed908a21eaa75c427092d14ae291852b0e6d53a612e823ca833473ca0c813ea3bf057c8ef54e783da0852a72c2df04f20d52a71c63904ca4612570c4a709462b82a70c6c7076218e2a6fc18926c54e8e3ac93a30e6d3b4676890b105064382a6ec0f301f61182a6dc76f29b31dec39b532181f24c82a6bc6c3099653560788462a9a706142ce9226a9a303ac99254cf8e0a1be435452078e6a481aa66c6a704f209ec47254cb884215e2a64c2630439531e0158218a6db1d7419752eba5d6163c9b646418c121902a62c1d31e29530e0b08140a9831cd42b28573297f45ac1ae54bd8f3a479494554bb91024a2a978d34123f24802237c4a308321b4435785890f3a237c46b88e110b2484c29a846f25e2157aa5cc5b70f6952de827837920b952d61df849d092152ce0b18144a963225c46b52078b0210b490354af89ce14b2a56c573244d52ae3ae93aaa087184482153ab8f2e4eaaa54c5a923a9529e11d832ca94b196c3679200a9470acc14654a18eca193aa4fc2d906a9480635992008e2f22cc38b549da6860ed41c6852ca937227c443549984ca0872a4bc66d0f15525644488e10f45524e2dc84d0a9231e4c3b1948f85a21cda44dc89b117d52360b7948b81f20792a44c2d702560c5233cc6c708ba11948c280f50cf219dc04254878e4e1e2aa42c75d06824732a41c16b0aad52060c2947f89ce4d529c5c797271551f62c9873d0f3951eea3d947d14f21624540547d8b0a164c548547b94f62a2c2c68a9aa8f3134426d80ef093550b608881130ee11df6a1683b48ee31df43b88736a66700ac0128139266551de1778206a8eb050ca39c11302221cdaa38c02b004e03ac0b080c9046204faa10c165284151be27c8101024951b6346869b08c1119e233869308bd51ae16f827906b5) (ReplayFast.packedGroup 6 0x2140b2813721ba13e4b1887e101ba3b140dc8453017558c6026804b21b258cc85e5617ac3e50247c696312c2e4372b18c0e502a60c3407f802509f21f84026804721b25896797962521c1587e7c686291fbe054ca04830d01fe00b403e80d32c2e437427c87e1009a011c86c8f2f21c2149cad156178c5250b67ef8e0d1c2250b2af3c4f9285a4372a04c6291fbe00b41f395e721b2516c86b83f307e2437486d81650a36578c1ee84c30aad18a6016940921b2516c86b862907e60fc486e90db2bae43828dec16f01f2578a314c02b0c521e2410a821705ae46f2b07c403005a438428995a32c1d18a601590dd042a585c31486171f1a502486c945b21ae13e40a58049006e0c34012801905ca0b5ca3783150ffa211491283ad01a610bc8d180bb02da3b1406e904aac2f502486c945b21ae3e340a58049006e0c34015821905ca0b5ca3787fd244a46e400c80d3234600ac1a48218ac23038486d40bf8a0e012418680250fee1ff442592250786034c23480bf2c295026a0495e787d2516c86b54099f1a5024ae7c78321b9126609a8499078d516e0169414a81300ac0169629286a20143fc814b28b651bc30b82e50431195623480ca861b58447ef830d0a3f0424b0c430d861a432412b90e3049e427412490bd048600ac0168e0d1c223e34a0a90d70caa0864a118617281208f416e851f0ee20c347068e110e4e476228fc243061a432412490bd005608f416e825721c658447ef8065004a007c00c802d1c1a384486e945b21b2589c96887690a3e14c2a2dc4f9071658d2a04c30d2192093c84e825721c600ac12186550cda08628b8c16f2b6d195618682d723710c8e2a3940910ed0c36b088fdf005a45c486c865505ca0b5ca2d830d1f1a585c18c941521ae573c3c490dc861b516c32a82d70646090c0158e0d1c22043418695e70e6e42f4324823cab9f141c032806128de13e4400887f0a8d516e871802b064645c4ae78243049642f43ac823c8cab45c419182430056585ca2d90e304a2092c84e90bd0432195411e545bac2e45c486c83232c223f7c0328243005600b47068e110f124374a2d86172c3e08f485e8245213a505486b838b2c623e3427c9635875220fc4019434ac631dcc8e9562da9da150ab0fc3230ca9516eb088fdf048600ac0168e0d1c22086484e8245217a08f431d864923a63e34b16838b00ca141c1e3884d0ff22064a2d5617a2e20c8c01587190efe573e12190e3049642f411e91e10c9d45c6121802b22e2438c128909d2b9e1d243a58218ab9f090c191802b22e2438c12590bd047a1d64128909d1c1a38448e982151f1a090c191802b22e2438c12590bd047a1d6411c8251213a58c47068e1105ca0bec2758117203a573c3c390dcab9f58447ef806500c203fcae7807d07fa0ffc86b90db09f251bc400887f0a961744b0b904aab9f58447ef8243005a578c1ee80c5250b07347975171864658447ef806500c2090c00c802b005a3834708877308061dfc3c4963323a6437485e8f8d048a4274a0a90d709f24a1433691712b9e0b94a37880110fe587c2a35285ac223f7c012801f003200ac0168e0d1c220f7c1f092d10a621cdc2458115250a3cbab18c7852c6158ce325823cac630d24121802b21c6094410a909cac3f58447ef802d1c1a3844282962721c2191cad187371e5e045c942c1cd20390c8e012801f003200ac0168e0d1c220b74b0f909d048a094485e90e306464a14325962725a21dfc39b561d88ba3152942d61f213a091485e832304a2438c16e96111fbe019403080ff1c1a384486c877f0f12474c86e8f8d0a0e4a1427c961d21ad516e032806128de13e4a2d561dac223f7c0168e0d1c2210241dc86272c3a1cdab17c4592bf63b12b16d0d72c5710241dc561f8eba587ab14d41521ad589e20183e0ac3f384470682dd2c3e1cdc015824305f61d2410c56258916032ab0fd6111fbe587608b9619839e4072b09c1c1209558461218e0d1c22584cb0c90c906420c9485e824b048a438cb08909cac33584cb0c8e0d1c2209241278257217a427487183292c39584e121961f2192058cb09834aac47007c00c840524d5588642583c70a0a0512b0fc24f213a095c8718e0d1c22090c0158249217a08f432494732b671d2cad9561dab6651cab0dc78128e558660839613022246e2b0bc1e50b924a02b09d61921c6584c1218e0d1c22585c1908767217a5844122909cac2f584c0898e0d1c22586c85e82452c2e4272b0dc1632c32438cb0981070222090c7068e110c9258448cf5619ac26044c7068e1104a2095c84e90c92c2f1d6417d5613848600acb0990e30496095c85e956d2191584e7068e112c261d2ca39561581963cbab09c10702221c643b98314ac23044c015947305f6508ab07cf2f2c1b071c0e18fdf021e4072b05c4f92c130ed486b5607805a0e240a08505078558161c683fd0769580e2038556abfb0694afe90deac03038421980acabff17bc0f255fd83420634762901d01c210d4afdc08b015957e63b085bb26b157de1358084abeb05bcaf9c0eb03c957c612e834aabdf51cc0a055ed88020f72af5c107028157a613291a2abcf092412290c906124272a1fc04d287d57963a582d30a29578e00c801f010957860f882e28617005c00e808485f70c2c17d8736abbf10dc05655dda8e6)))) (q (q (ReplayFast.packedGroup 6 0xc3407f801f00323e3405f90e30c8e0e7c86e83fb22e258c43a9816103fa436c07c9623010a435c1ff84f92c2e43620fed1710ea605841cf90dd1f1a58d427c90d703fa013402390d91e5e0ff407595e283fb3e348b8810f203a1d4c1cf90dd2c6a58c405f90e307f6191c01b830d005a1f6c3f481fd00fa03c4b058ec5085e57ea0fecf8d01fe45c4087901d0ea60e7c86e963509f2435c27b90df0c8e02fc87183fb061a58c401b92250ffa048417287db0fd21f3c3f28161003e0064015802d010a06a41fe8ec521b2022c05680ab085e0eec10a909d05de07f48649469217a0c849bc823cac6b45c43a981612c6202fc871839f21ba0fec3238f8d061a03fc00f80190fc2048c02680470006001c3fe90d91e5e1fb442280eb010a0ff486b96012c6a0e923a9c75322e158e607280d701ba436c797951d1d8958c60699171003e0064b18808502c2412c07280d701ba436c7978ec52a3a4382b18c0d3010258c486d80e5209657fc870563181020094b188ec501a64384a8e8f2f01ae412cb1bc5ed03c958c606980d51e5e032cb14c48121c1584627c84f721ae437c1fe96052812112cb088ec4ac1f0ffc23e83dca3b7438429392e2a2e302fc871839f21ba0fec3238f8d061a03fc0168fdf009245c486b84f90fc2476c282850721c24364971d2e307fe436c07080db1d8a3cbcaf3c48b27e5476e1fd8322a2e33f7c02480bf21c60e7c86e83fb0c8e3e3401b830d2c1e579c825962923b645c2b14c3fb2c52583c0249630ac53583c0248037061a101486d80e52c5158c627b90df07f600dc186802d2c1650242258ec521b60374b14c5d12c4f4894b0fc87b0a91583e0248037061a03fc01685050a0e438486c83fd07ba4b8c23484790fbe1f8486d885f0a76582c21784acabcf02fc871839f21ba0fec3238f8d01fe579c76281a921be13dc19155e7abce3f7c05f90e3073e43743238f8d21b20ff41fd830d01fe00b4191960b2c1e13dc86d961b8896437ab07c04928c658264018134abcf3f7c02480bf21c60e7c86e83fb0c8e3e3418680ff005a50d440288030ff2048c27b90df03523b14a3190db080a112cb0555cf90a2019aadbc40528bf113c1da545b885e02b2a06c6170c32086484e51db81ca17448ed52e387ba11e4ad190db01b63cba174c0ef05d146f637384d0a2e3436c707c0252c1a43847978ceb890203bc065439f873e412c67581c91fbd33ae1cf8753a096043c0e2901c8e2f1de43b69472873f191c05f90e31f1a0c3400f801902de189c86d83f90e2e3f7c024875321b20e7cadb80851d8a034c07594631e5e1fcc23593f8873f03fc20390d71c1e0384762839f19d5383e1fc8037061a03fca1f87e10fd613f486f81a903263b1480e808b2c0133ae0d4944709fa437a3a9d0e1080205bc28992e28e2f05bc00f80190e2e4364200851b010a078c2ab4717821e407405f90e30c4e436c0b786471f1a00dc186801f003200b438b90d7080e56dc0428ec501a6022ca1f87eb015a10bc1da4717809a043c80e83f9006e0c3438b8ec50116038467596008e2f043c80e839f0fde58c2323cf8d0296055c0aa8fdf21ba15148644627881646f22a2ce0d1c2213ee3ba961a873f10c4b1840bf9f1a007c05f839f02a6055c825917121b90e7e05f8f8d005a0e7c3c190dd09e713e427b90d721be1024aea439fab9e03fc7c68123100221fc05f802d09e6435c204839f0a9615141f683f70a0a436486d9627089e50321cfc4f321ae102405f945b1f1a0c3407f802d0b920e7cade90db089e542433a83b6873f3e3407f8123100221fc3bb80bf01a6017c1cf854689e73e3407f8123100221fc3bb87fd017e516c18683f32b2649e42a380d3073f0e7c86f81df0352412a1cfc5c91c1a38442e590e121b61dac3839473234a3f7c28390d8817f1ddc05f413789960eda05fcf8d2c523b1409b8f8d01fe007c00c8123017e034c02f80dd01c2035482590db1e5e10348de808521ba0584279839f21b113ce7ef880110fe141c2a3439f804a0ba623e80ca817f3b1409b80ff1f1a516c186802d0fc20f9c05f842f05d20fccb0442e99f1a3b1409b80bf085e516c07f830d0fc20f9c01690dd2c120f9c1f483f121b2436c8de960f20950a2621783e70c2e0e7c1db90d6817f516c07f81230ffa1fb47068e11015a00340458089203a3cbc0878117022a3f7c39b80bf0ee2437205fc0ff061a1f841f38123006e00b4ade80bf21b6436423e864707bd04dea2d8137213a3e3401b830d01fe007c0168e0f1c163834708878321ba055c27c84fb09ee13cc86b90df08120ee41da8627085e112c86d80e107ee48943ed87df235e1ff43f4885f051209fc09080ad05de0ba40458089011e432480e8f2f022e0454a2f873720961d4c2e8871709661b44256545b8092587c7ef5171881e45c2a04c4f92c16116486b40bf87da02fa314c46908d6585209bcf8d0c523f7c09b802d1c1a3844a0a95e721ad04de7c686291fbe58a4b0f813720960584a04830d01fe007c00c945b0fc2435c06980852346103486c90db288e0384b1ac4311d8a58c60d490deac53055c0aa90dd0f124322b0fc02b005a0134025963121b242f409e84030c960f82b0bc04d0fc104de01696291f1a18a47ef810f02a60754a04830d01fe009400f80190056587cb0b90db081a) (q (ReplayFast.packedGroup 6 0x1a543d74ca98afa15fc27385c496cb4d6c231445f88be118c36394ee8fff0b6498b477181d64c12313c4e70b6e15e227dc721065d13ce7a9914f08d645221e4c20521390c3640687f68513052ca1441fda39e56a439b40bf8a4e050200cc3b52c0a0e3c24840139c1a384405f8fdf00261c5c86e40138026141427d80bf1fbe041c7c68037021e407400c8083061a00b40fe82892bfa582c27b853b21b610bc86f94091d8a0384afd87eb0fe21f7c431804d095a189c86c41fd87da07f486c428989f602fc7ef81071f1a006403f807b061a03fc14490d9009a43843f096392096079405f8fdf0512436487084fb009a041c7c680ff061a1f84b1c85ef20950a2627d80bf1fbe041c7c6830d01fe0a241e48f2f008e1f821e4c02d0032020c00985052b464382144c02d017e476c7ef401389f602fc7ef81071f1a00dc00c830d01fe00b400990d903fa0a24871825f04ca09ac85e909d2192012c17783c9024a1ff48ed92248793006414490e304be42f4025801321b20f2486e81fd09f602fc7ef81071f1a00dc087901d01060c34016961109e6582c3ed8ec5085e18a63f495fa8513004c86c81fd09f602fc7ef81071f1a00dc087901d0032020c18680ff005a0a2486e877121ae18a412c90bd00960c8cb08960b09ee1f6c21790df0fd258ba314c77121ae0a2486e801321b207f427d80bf1fbe041c7c68037021e407400c8083061a00b484e86292c22582c27b842f21be116476295fb0fd61fec3ef82930096432412e90bc8c530a2486e801321b207f427d80bf1fbe041c3148f8c8ee302fc7ef828921ba041c7c684f9002643640fe84fb0c5303fc19145458c3232a2144c6590026436405f8fdf020e3e3400c8083005a383470885450a3643241ee83e12ba61b74a39865122e61d243a5825921ae427430c82ef16c907f605f8fdf0222044c00c807f010600b40fe90db0512438c1fd83f521ba435c28d877c851300b405f8fdf022604440fe90db00be13ec0838f8d021e407400c807b01fe009412f826504d642f484e90c905de0f2486e95fd024a1ff43f688152b420a24afd83f31d8a578c86b43c9817e50b2009c0bf1fbe04440898e0d1c22004c1f683ef21ba1dc48714013817e3f7c0838f8d09f6006400990bd04b2427412e90c9021e407414980bf1fbe041c7c6830d09f61ffc4198019002642f412e90c904b24274177833c802718a486484fb017e3f7c0838f8d021e407400c801304ca427414980190026099484e81e9061a51943fb40138c52004c797801900f600940658469043e13ec05f8fdf020e3e3418680ff0056438c136863f0792213442787f91082048417286670c2e086a314c0131e5e009400c807b019611a4186826304d6427487181e928cd004e00c807b004a004c31490db21c2517cb06904aa8bf006403f807b2c6d004e05f8fdf009a13ec0838f8d006e006403f807b061a03fca2f80130786213442587f90f9e035c06d904b21b6048cafe90dd0bfe0792a2fc04d09f602fc7ef81071f1a00dc087901d00320c34a2f83c9078618fc1c590e321ae0994135909d2192582491287fd0525582600c807b004a036c06a90db1d8a578e22780baa8bf02fc7ef810f203a024402684fb020e3e3401b801901060c3407f802d109a212c3e587cf0716036c06a90d721b6517c76244fb817e3f7c0838f8d1c1a38440ab815521ba13ec864542b819611a4a3340bf9c1a384405f814b029e05447c690c9073e43723a9d5170ccd02fe05f85050032020c03f875321ba43842f38556a5c70f74ae483e09c1f045ca154753817e1414024801901060c34016850721b243841ee92e32b4611e479790db07ee1d4c80e81091f1a00dc3ef87eb2c1a383c82553f7886a4a1604493f68ea702fc870850721b200b400c80830a0a568c942451f81aa3b1205fc0bf0ea63e34084901d039a147cb148f2e8ea71d4c86e8151017e03fcafe81230fee200caf155fd8032020c01684f909ee582cb0d90d6abc71d4c86e815122e11d4e3a9904b017e17fc00c940d80fe01ec0f253f781aa02b205fd0db017e052c0a781511f1a432486e8e111c1a0e7a985c6c70c65147e00c807b004a0734b0a40bf817e147c7c640bf806e012400c830d005a4fdc40a930b017e489486b83f921c6097c132826b217a427486481e905de082c30b962aa6171d4c985904aa7ef201c8b8530b81c23b140c79618a2e303fc09a4e0f8326437c0c78ec5086a0224056475380920c3407f802d029a070480e8117022a04247c680371c1e436c07281fd2615191e0f48220817f00ec1f89224803302fc0848107203a3f7c00c96128c4f11a41ee4519880202120fec3e707f20fac87190d91c1a38441f883f721ae146486e4019817e059c00c81fd2bc514669fb85190e6d07f6084901d020e3f7c07592848033006486d80bf00560f9c0fe90dd081e100420390e321b2435c1c5812b034a0684afe90df1d8a1fac21a883d281a0e9a1cfc7750f02474a0fec07d017e041c7ef8109203a00940fe90d9039a58920fec0bf020e3f7c0a8801921b603fc28396090fce57f200cc0bf02ce041c7ef801f0032189c07c962321ba021486b815107ce10341ff90e321b2141c1c5839f107e07f427a81a521bd0e7e05f81071fbe03fcb0441fd817e00ac1d486170c3242740958218817f) (ReplayFast.packedGroup 6 0x529c0c556d18dc6458ab67c0b9016e0322405c80b0c6610241da56cd896e5b2e20e8462a7eb4fd43ed56c9805a062a8d3c6c3234d5ace2c596b2ad8f01fc03c82bead8b03cc05d420f8f8a083ab61c267057d5b061c096bf9fea071c7a256bda0c6595eb2b8feaad7713e482656b989c210642b1521b8da2486aa66c27506b131bea66920706b5116e3a88c6e8893112422d86a8ad6f437c868838120a55ace3a083a32d665ad627084170ac1226e44d86eead67526c31056b18d1a1a6c22e438f871e0eeab57c40707713846708835aad5b19b4b55c7590ca15aa60df80f3259931be363918518de18cab53c211006159fe1ca967f07695a961c783b4ad47019c43184acad431d2433693790c6618dc1fe838d0d8e0ed2b47d68f144159f61fc8752841f083c3e0967cad3f05ac09743d980aa0f6401843c986c20f22b4ec25d0475083e3de820ead371a6c2c05699a3760a8c155969784c24aeab4ac65b1a29083e1b68d17041e0da45558d1117022f9c16c88bd1a2a2c8c11b94370f0a4f9a45ec6ad0cb6529444d93a6912f225c45e53298d3a1a843539328ad2705940a0569184d20b22b47c2b31641433e867837906f64142b35d66b0af15a1e16482a6a19f433c1be905e841f5a1c107568d89c21582b45c0fb05915a261cb84f0a43f487c353857cad0f0db42d18f52ad0b1cd41a7857ead070a8c91982aaad0347248f48536acff0e5404184092cfd4836906823aacff0854319420f841e59f63de8b230ffe2f9ab3dd49f0d3a458aa71c6b3051d11c636983c108e21912a53c02909e14aee07682c8a3031d4401783911016538c18294a6a1af5334903835c98df08448c043958c72538c10a420f8f7a345c5048a050e92183c30b87971646435c5f38cdf0d9e1d749d58e0f041e0b6466f84e7031213b48b482310061083e1b487bd19f2345c55582b30d66183c3ae8749275613743cb8cdf1c1e05d416c8275140a4d7c0c881970302066c1078ca50832158c443889d24021bc432c849d0942321c363944b0766507cae082a3055603b495d420f8eba1ef43a4820f0bce17ac2d7916909e257042128391072a5384b1c8c6f052e59e687b8f8f09f243a2107c6e519f21d745048a050e92083c8b484f12b8210941ca94e10936321c14b858b21f5083e372854d25a2181411881f909860a8c10782c8accf08dcb338335065a00b4b3bc163028159d613a91d083f309cc11881f8890b50dc8b3840324a212142bf461f8d6a1cec30f5209884215f216bc73505ae48242c056738b3259c6b3694f30af615f4277966f885a00c2b36c4ed085615e2b35c7310d5159a636b85ab092d599e8b3943708060f72b32c59926594c560c282d906b5209620b858f2629133e41288e2899b1334267545181ea514233cc7490cf14e063cb9380a70f1e5c9c340a38d46028aa7ac3f329e90c8e0ab8322aba30fa4ae840b1848a02c2ad7c24b2b5d57360b495cca74718449d1523f8b0a48fa3bec3ff0ef94f860ad93e0a6a3164c9a852d38f2e4b4a96bc05525ad151e1f68546a3b71abc8ed55e58f2e5792999c073266552b62b294aca623138498853278e824c9a46dc25911b559463b09650ac630104b18562982aa58a2935c05124d50a4e0aa8292815f037c05755bb87ea56eaae5c3fd2b9555c61229570ab2b03b4aca566382a6048aa37c15128dd51a61259468a8ef093ca3b53fd88124ff25c7c5eb171d45862c69160acc303cca76564d82ca5932979c48125e558d61329634a8bf0dbca2f542384ca508ab2fc15f2bd5570e2f295c2ac67097cb1955d5880e5752aedc5ff2bb531c63b08c70a4a70914929545d82d25172a1cc341287119063698640a8170ffca0553f981aa4fe2b2ec261042d4f5606d93d4a7a7039c9e94a9f8d5e2a7a458c3911161596e13388a2ac9303a4b24559981da5662a77c3fd29dd55260749548acb3101ca8c48278ebe209a99bc3fd266d4b261ff92c8a3bb07b48ee51d787fa475a8ddc0412375028e70780a30315595e0e38f3cac2b0b5cb0a5655a40a492c0be835aab57055cad54aa7884216742be43db855a0e1a117c7670cad030e3b386dd07b6195c1178aa727520b643cb86110f0a4e8c338832f09d61484968813b241e126c061830aaca706340ca80fcaca31b6c41385270cad48be8b38237245d495e1339256ac9f0edc01480baa9db0984164454782a20e2c28383a929da151ab26c51d028557f62e595fca6170ed498583b8ac970fdc07387ceac93024c9f986e50191591e3729324ac8b01240a887dea6f708549bd8216ac87092c30c964183d20822b1fc6d7058d58f613b829f25b958ee0778481260958e63728494ac6b18ac10c53cb8206055c9e55631a37657043a883b2ac5f00ec41e87df000e0e92b16c0ed264958a61778128ac4b1d6c29b55e381ea578a8cac2692329586e05180a10d5158662179604ac2f03e426d561585aa00c2b09c48101de134ab08c6d7083a583636186a8ac17061c01856098d76105c2c78438a4d7058493555fd87e213d421894f5ac5a0e929a9c79726a5519e16a82d7241d517e2d2874ea85b06040be91fea8531b0c20e92bd281356d49adc0ed22dd47e620a8438a3b70acc9a09149a3f21bc2154c3ff07bd0a86154869d0541435e68a8be71646344485ec66d286d3d4e36294f49c23))) (q (ReplayFast.packedGroup 6 0xef2ba0c89d11255cfe3a686c50c715a9e02180410c71202eb53880a89af4b8426b88b6ae7b03ac8b7532789c24c9a061c7c501855cee0348030ae6f1084231573182d204bab96c6592e432e4ca1b8c42ae230614b8656cd830a0da40dd56858e5a1cc4b0855eb8ed24b4a295c05525a214ac08c54d98ff6217a107c5970b1a31ca061c7bd0186083c62354bf85ae4d3634f8736841f083c3de80c3269952961fd9626a69b06145f292f599be2c82107c0c30f7a311c107873d0f7a030c67b858d25ea2dfc1b187a111ae484c5f28b2109c25c4466f52f581861ef4623934d041e1ef406192f5190a33dc2c683690b421ffc554968f05820d9486f534d81864d3297ac20f0f7a030c67b88cb8e7a163497a486f8eb61d2c16992d311550b5e16a82d68c8b1b743274555ac2a1cda285c74b05a20d04a428317025a57aa242c4270af907e63ad93dc818752fc10787bd01862e4c3ae8adf294a25644aa86af0e7a1e342cc92312952309426f8555168250ec46f88dd115221bc0fc85ab181212143688c430eaa232c1e082cb0a161914098821f066907e62cc96730afa009c16d81f9046207bc34d84272d051556612875d0f2a25644aa874b05a20d04a42943923b2050411b82310aaa057c6219673245e46e42d5865906be302432094b10f3d52fe10780c30f7a52945c98adf297e2d04a1d88df113a25644aa86af0b3205fc0c191ff29b253ccb3985ef0bd616ac60496850b2e486c250837d210d5a164aa89592ce616ac60486d117f229649008659286e310c32d8c3d0d8e0ec4a5a54d98eba1e5416d823122d24f9c27394d8a97f1d743ca895912aa1d2c16894852872043c118818329e647fc2768736a94b030c3de8c2f041e1ef4061873d0d5e16343ce88df1046235c9099739113a17249558179116e45d434486852e4a2964159920123b60a3c938c3f924e148be3ae874b06821e2a910d6f121a1288630c83a681871ef40619221030a16642f785ab075e1bcc567875d05b24ad4a5f46f384ea0d741ac82df05c25a1434d842d08565a0c0298030875f00f401f81b68187083c3de80c30bc217bc2f385eb0de60b643ae92b50d5e1cf451087ff04ea337c1af8369033605d40be81810f3e237c46b889d24265ce44df8a93075e31cc233944b2d9a171cb41922f046233cc01894a5076233bab66c5af2d9a45a4363823719de529467943af95260acc3ae82d9256a26fc8ff8cdf085e486c64985af22d2570411b823119e600c436794a50dde33bc32c87490c6e4eac1d7934294431cf4b4782c114424d0446b921316261634b9c81c520a51bce3cb86af0e7a2b3c5e682750b1a13843ce88df11ae208c909855d22ea05d434486852e620d74b968a450e521ccc39a82e127da0a3c32c80a72e3657340db40c38f7a083c357873d01865c8416c86f319be4e341ae968f14425cac13786952682237c46b882324260a3c0538b1315de4aac2d096cd15f51bce10787bd01865c8416c86af0e7a05d40be973705664d0446f88d7113a484cb9d87ff26be06442aa8605093a476c37986850d9e1964a1b8cf32d1b1634b4645558eba1e1c2aa854d02820cbab9dc17516265ce62c69394ae6f05d439e8a930b1a1e7446b921327295c863cb8acf179a09d4b90835d0e660b7c1708a450e7a1abc2c6879d11ae484c46f889d255625044a18ba1175a481425b86e5092e124435480c70d8e00c45ef83d7294a2f82b90c73d0d5e16343ce88d724265c82938c0e124e202b2b96c2b31489030e3de820f0d5e1cf421785970f3a237c46b8823113a484cb9b82d90186337c9c6835d2d1e0b0455d972b04de1a5434e86a704f2486c57d90fb0bee1244b028a2125862c6ca5ac7490729030e10787bd0e7a1abc2cb879d11ae484cb9b875d05b24ad446f889d115205d40be96b5137e2a4cb96921b1626324c3ff935f0dca06440618cd522d2087c11b823119e6483c36787550c8a52d48ed40c3937e1d7416c92b50a9a030c3028cf3093a1b3c8ed5737916e2f32b9ac7490f15521e38f948691570b4c455573387f21f7ab98d38d2e555cbe1d191f8ae5b0acc9108a92ae570d8cb94c36514615c9e1f99626ae4b0d9452c57239546196c552572182ea4e52b8fc7590c9d5c7690988b6ae371c84394878aae3307347aa4ba78da22e9ab8bc05300aa195ab8ac08304755c4e46e87a0ae2305d42ae45b18ec216c49c956d789c25b5ab87c75126a55c3616993b8a4e349c4256570b83da08eab32c3692cc95c263b094aeae0f1b1c8c2570582060482b81c0370076140ab80c85f107a0e9a9d7c2d9275e458ab7fc7512701225e32088970ddd5bf636886ee9197182446556fb903a1f42b7cc2db03f15bde21385ab0af94a7e016802f253d5bce13b82730061083e10787bd2de5226e3a086b1113648ea374c3a30e82181c20b858b0d62227c42a88b324761ba421c53998e964e62b7ac76f2b995bce3e08c488a03046c28056f186f6414ab77c39b014e119ab76c4f921195bae2738736a76f162c9db56e9805e0ec41ca56e785ba00c2b35c6e5084e16acb3882732cd55b9637284270d515b8e1dc8466a8bf1b24a2f56e186fe0e1483956df99ce06da465c75511955b7636d875f0ca15b6e084812eadb3101c1da56b58b165ad2b6bc4190ac15b562d99358ada7119c1fe845ea94f) (q (ReplayFast.packedGroup 6 0x4be697c855eb0e31b8424d586f87fe0f828f5c75523d515563a587950d3e10b42aa586d834a0c629a6c795269a1602a5fc74b0f2a139c2db8761297e5df2c35d65f2f5d614627684ef0d266142c34c0ed058d10fe05b8464887710fc340843ab0cf5e1c94493beb0cb237c44f93a6b0c71abc3cf586184ca085ac2fc2df04f20d72c2ec41f25cd616e1418d22a3d71b4c8f54bbf8f522efc37758598832157ac2bc09500615bae3ca96eab0ab459c11b848b0541614e3a58041007e0c5a8c5c74b291204ac9f4918ab0a310b42108750a22f3e7c27e9116b09f3c6c0e98fc8afdb1074bf6584d83de09f2c25c6b527ae6102c23d84708b9612635a94bcb08f06cc230583fb07e48eac22c6a708b925e64bc85d8a49f1664927584381da0a5cbaf497991b24d2a49ac979286e24d2c20c58d269560fe9449786b07b0a4406f828cb07760ec2ec80e301ba0a3ac1dc0e701c20a3ac1cc3d5092159a62139668b06f072c7aa427f8d1209fa955d2ab0b1a4c3a433d3b510ce2242c1ac07d28915b3e25c841d0dae4af424896cf29de5d42c19c591305f137cc17583189c20e8c2c58502b05f14ec27f51e78d5a16141d18417116e129c8f3582d91b24ed2a5ec4e10b1a52f2c15c4a328fa23648c3582982ea158ac13d78d28f960962cb923b25121e92bf2c65b2fc9608e27085852979608636c91a6b03b1abca3e580b83b648faa8bc1db27694b9e3619764988716ac9734c4183b630fe9a793e4986753bc24a4c29840a304213fc27f0879307ea8b866894a7310c52987b71881304645b949b277d300e2c292e097e716748bf4a53b03a307cc058c33187e2fcc6088a5327ca235c909982118525d1c60195f918856086210859d0c4e310ac0fc6e109216076c058c3303b630449a88a5386ca294a61fcc112f0e235c9098c3f116e30a2c0dc40107c130fe608978711c214d42cb981b1806109cc058c3303b64ed460f917f0b6a45f4bcf819d085e176475e849d094e10cc61f907b0dae5814248581b982246340618c32a31b076c8c658198eb61e2ac0bc73f08dd605607b82c8b027026c0c555f7881a57da90dc2b324354a3e24f928e8f3b128c35785d311b21e72c08c40528f1603e13996e4b01b0f44249580b81863042c04c7130f39601e2e08490b00b1d5c3da563f809648929adc0ed26b658fc0675803828a04fc3ad9472b003101c021804f01da495a092c15702060492bffc41d09721172babc8d10b3e5d5abfec12f03695fee36893ecaf774d9c1b382052f7623729a3c275268d5fe630f928926955fde08087e0afeb105c45957e9a3de570432857c9848a5f22bb2c7972ec94e463a0939094430fd451056e98d8e5ba2b72c7952dc9469e3ca91a6acd31304b34533380d64ccaba9c4c92ea55c3e307970ea77f1d049df57878e7a5e1aba8c6c32ea148ee3a0923aa74f1ae49d348d18b3e0db40c2835b0e425fa446857f380964c72a15c24b28555fc60a987e0afd71adcbf557ef8816134aba2c75f2e895fb625c8490ad4f1b14b5357eb8746127c8fc57e98d261ebabf3c591190d5f9636786ecafc70e6c32c9308afc321043e8521b8d62486abefd2890f395f761c683b6afb71b5c24a57d989461bc2bebc4a70d621bc2beaca690b222a02be9c5890b2a29829c1c6d727055f4642883c4af9f204445757cd8d361192be5c4a3094e31325e4c4a7168504965e48124af9307a4a0357c78eca1b7c32857c5825a05cabe1c0b70846118a405c6c7240a202c01857c182be050a405c3b108b91d463a8880aa6ff18449bf57bf8dbe5282b7fc2d32dfd5ef60888146843304bc03f8218af7720ac17957538d86010c01e97512ea55ee6357879caf6f099c8e053498d924d22bdac3d507315ece170818706ad4dfe273937ea6731054376933908d95ec6a398146ae1316dcb8457afa3760cc2322c7670c895eb6a77845c8b371b242cd57ab805a00acb3f57a989ce34323a7c36f0e9d5e9e35986b114c55e9635382a6af4752e434d8626af431b643ca86c326a95e7e8bf819322f95e762ce94caaf371b048c2579984620cb2bcbc7352dce10ac2c0579587620e62b37d66d2cde15e2bc9c183085a1602bc8c2312d055dce3a89773062d5e3e2108626af1b4794b9c578b837206fc04a818aab2b096caca578981d6032a54fca9f0f392d465a88b4aaf0f165c97d57858b6e5b42b73c2db2dcd2dce077932496a32dcc2508b50af071d8439b480bad4e202abc0c2ff0e6d5dfe2bc819f0b015df627385b70b015dee0c2917ca20343741c29100aef3010401f8318aeef1b8ca5c57758b724d62a5cc76129715dce109821104755dc650d8b14aedf2cec1b18c368b37166c3d7576d8dae12e438751f38d6647cab79d2312de615fabb5c18519bd5da6bb48b7506c22a6abb4c36306ca28aabb3c19f0336118abb2c6d9242d5d8e2049518aec311740ce8460aebf096c15f575d8f261b8c90b575b88421674313543d80fa50f2bacc36929a55d5e0c2916aaeab0d443545355884216749aa92312de713b427796f30d515d4e03b8043007a01c4acd8a2ead971b0c25c96caaea312e4ba7c41d08c143be2e790ee94370acc50d52ff8b0a4bfcba34f2d838e3cb2ba6ce0f2c36062aba5c8872e8d5d261b687feae8f161494a433f85a204b419f8314ae8b1b6c3275743880e) (ReplayFast.packedGroup 6 0x2aaac71c1a30362638ac6ec6410cb22824502871d0f8a62e45c098db06821cccc5f831731ca041c0d698dcb1cb1c94399832eb1bb190438e86590f8a62e45c08a09140a636c1a08733317e0c5c0cb872530874b3cc21832caa5f54bc6e058dba45e0d0438e87330c1e1854189965d0e661c7418a98c12bea52240d0818d259d62e6307865905ca636cc6e950331722aac1b08de4b1bf55746e558dd85ca19043e2871d0e4a1e2cc6f93ef2abe05ac17293ef1a124914c6e58df8c821a5c347870f291a6302c6dc6410f8a636cc6f58e39a12281450495391392638667c858519a5637e68482e50e4a1a84399860f065a0c6c1b8835d03226372c6dc2e50c821f14684950331b6637630798b903b63702c6dc2e50d421ccc0c898d586ba0dc2b4ad6951a21634e6f882831a7d6316083809323fd62e6688820515552df6307861116f95f7e2c185892a7233ba93dd7df0b1249eabefcced0b2a31ca21fc69f0d1e10faa9cc6150c2663525becb7b0cb62df2a95d7df0c3954867308e53086634ca8c7ca83074629aa320c6410682463c061860f0c22628a8c7c641068262e43078611231e19043c287872b060d043e398b931a65484034807100fa231407c952b2a72129c2e594fb0b4a6372a90c07d0f8e548407d80f52a566314c6d5521aa1e183c30886130b4a0ee4c51952131bb320453555218c1e548425398cb1ba132063078611190231fc45e8b4eb1a762e4320878506860b248cc98d30566636eb9181db1bb5634e70f98d31b8963266b784f91c2563161598ddf1a52371414385cd1c1a58fe3d58e1aaa5739f4a958e18ab131a3c38e81a703521ebaa9cce751c2e54ae1599722a9f754e4741518f99fe340c5bb88bd1539226e1028df0912f06a422e4641b18a635c44b86110c1e53ecc5c87831136463c2e485f70bf654ac70c8e091b8a385c0ae80c301ca0fdc2a5887b0c8219fc121826504be377c6f980392c7d19062f085f70f82196434b869f08061244320552b8bf617dc2e4860f0c2a5624c6480e301860ad41c298612a5563262e48dd11b8e374c1fb825302ba0cf441a887f0186152aac4c5fb0bee1724172952301860adc15a952b070a54040d8837f1b9554ae6f08e2b1b8e38a401c815b07ee152c43d9225009a012c4758e271bea097c8d1518fb18a1f1c44d87ab31ae225ca7d98b92b12463c0f28dc4a31f5a3c15987ff14b1226ec6288970c22183c8c787c10d1e63643c198d729f619649f898b90d3e636c33f9229081a1174a95860f0c222a7467f8d03198a31f415986cf113554ae86798c906f254aac6dd8c50e4a1ccc12f832cb1b3635ca7d81e4b1af183c30898cd80fa01ec33f58c99c32386c2e685cb1b8a522c70b57fb894e2a728c7d8c50f8e326c308860f0cb262e40618a831992333439d8c9f8d9e4bc264dc0c319a5225e308860f318a09a494b807d05911906398860f0c22160c2f0918f0c82342c6888c9d1936337435788968c83190468a8c9f0e765fea320c6ad0d9e1bbc46088bf114e48749a58ca50c82338ac62d8b931921c9438e878b0f826334c6998c4b1ab53cc91858d38c1e1844c65865b31a3076c68158cb83b633fac62d8b90e4a1c743c598c531921f04c6696590d3e1ccc307868f31a2457c9228dc11b9a186467f832d04b60b2407d94dd31963742c68d8b90e4a1c743c598c531921f04c66972305665964c6998d0ae47183c3089722b1a71a5c3078dc51bbe384cafa861923da30f2c68c7250e3a1e2cb2c98c531921f04c66860f2d1e377c709861916356336c6698d11bb605bc9228e1f2d1e1a5c35082a6b1a30dec71958cdb19a57d4c67d5051bb56336c6382c0b197129c63f58c98e4a1c743c587c70bce62c474258c78e4a1ccc14b832cb18b183c30a82170e661c9412c832cb18356246e58dc706fe3712c5fc60f0c2a5972a9dd53b1d0555ee6ed957b1b8962e662398c116fe62e435087330d1e1c74c5f836b06b622940cc87aeb1736304c5c58c3840a2aa2c60cc47317e0b943078d0f0c2a2aa410d8361040a0db46f258bf8f8e62f60618cd0b177183c30a9860b1730d045bf58b79bde186472c58b58d3e183c3478613080a62ce23183baab0f043cac34c838d2e1a84641920ab163030ca8358af81861f1ac56c2ed05de42babbcc40b09b14e2e3a59779271562ae36c91ecb15303dcb61525988164962c53d1e527c962962c290a0b1472d8c6668a8319a222f466458a18566414ac4fc2b312356276183834aa3075b9c8c1589b8cf619f4042514da2a63d54235914ca997139ca65562580aa01442739624b1331d84273897cb0e3109cc3858978dc2107424d589591064874980871325f5624e037806b0aad62460f281db256548b636b8055009e1074916588f8782294a3afc6db0ebe5c5ac46c1c720fe11ac843588b88d63bf2c44c40108161242c43d0970c7e4202c42c66f2e3d57a602095e892fb014402a853692f725f44bd8030ad031ca4b4058838ed20b6c39b5881830a5bde2cc96f6a6ff015427387950e6e4dfc30991ff00ee0f7aa58d4b123d5472eada916e88e70ffc8e584d508e61aa29b5c10726d5146602a8518b0ff1074227838d092961f695995a90afd61ee2c897eab0f35df434d94b8b0ef076c847587582c62c7ac39d1191f4213e489357d1afa2019a97dc58f25f5))))) (q (q (q (ReplayFast.packedGroup 6 0x1ccc6fa835ca4331ccc350835b1beb2434641c909285928c66d48dab070a369217bc60f00660bdc641948d31821ccc38e864127e2486418b8a31033637d401e81b32a722aac3e294b09beb0dc466f8abb164645ec46f889f274e2c6a518c2f70c8200cc9f88c83291a48645188df52ebe0dec6e24a318e661c7418b8a312a02076c54e97df81862a0a90cd8c10d3e1a3c01f81b1035a54e44e497df155652c4549858f243229aabefc9c90d3e1a3c6fa975f1c3e34a438384631c2e10d4643820f18c15d7e1c2985b1b81361e6c38d45038e3692ad7cda71b520a0c690548d990600cc320948d2b5e1c246ed55afab5e0e043848e32a91b0bdc9f887250e661c74a46837130a60c5c0cb812b035a610aa46d48d0d421ccc1ae93f10e4a1ccca16832d00e25d7aa46c35f27e200cc320869f0d42183c66f938f26be50b4ba98a05126227a44b6873f0d6a60944cf4c8385ee184430a8c83291a096c11d97df3156064466f58ab8e661c741b881a3062d5f7e3208c8305ee00cc35087330e3a0c4ca4f8c49144656be3848e50aa27288c6244c838c821f14a4693f10e4a1ccc197816103ca01f403d80711905523639287330659389e70d8def050634e26face091bc20a0c69549f7849e094c6ef49cf8d2e1a3c301870e85ef0bdc32086970d1e62ecc5f870e85ef190432e82f711d717fca46465d8e4a1c74383878a85ef190401982f70e0e1c34a8242f78e0e376a019c6410e4a184438e86590cba00cc3c585390f8a0bdc475849d0e1a273c4fb8df51a0652346e38dc506fe4abc47085db8a6a176a6fac6410e3a1964392878b0f8a27dc20587250e66183c30a8217237601ec03f833124ba0794a8949f78e4a196438e878b0816190438687c50e66183c4fb831b066249743088df531a127de0fd87250cb21c743c5840b0c821c3439d86b50f8a1cccad7831506be4abc46f889f0c4200ec1fa86410dce1c94399860f0c22185410b91bb04860cc492e8df513ee19a4681888d03be07740334df59bea0e1470a863f1be537d66fa863f1c4d56be0ea830f3181273e32087250e3a196401988eb0f8a1e2ca4689cea9632a7454985891391273e32087250e3a196401988eb0e1a0bdc3c59659139e54bc1c28a2f9bbe186470948eb85ee1904392871d0cb200cc3e2878b0d2e1a3c38798e502ca23ac92e98bf2cb228ba93dce650b9e3982517c6970d1e1964320870f27e21b9c34f87330c22185493d825b04760af4c6380852c72614c4988a2f13b224244c1820512da127c6f5527b939e1964aab924524f5497630886130a360f82475c7250cb200cc38e878b0c820bdc3e293f10cba01dc041854f080e100492e88eaa4f7095caac952f02b23774025927b1bd637a4072863f183d49ee30c81e91caa394c07295ae9bbb377430c8dfa91d74d2c46f88a90d2e1a3c32c86410e1e1c9434f87330c1e184430a832d043e08ecc6382172c72273c4758aa514ea47ac544525d8d3e1a3c2c1845d2a723152685c5930b2a3182475c3651a16186472c88eb1c6d342e6f28def11d706ac1bd952e85ef1904392871d0cb200cc3e2878b27e2197434b869f0e66183c34786110c2a342c67f88eb05ee020c2a7840b08023374387832d043e08ecc638aa32c7222eca588c9c85ef00cc32087250e3a19643c586970e661a3c17b870f31ca0594196860f0c22185412d925d057a08ea475c60f13d25f7a17bc60f0c8200cc32e82f70e7a332217bc7250cb21c743c5860f0f8a33fcc65849d0c1e14e42ed8891243a4d04551413786ce4a6a019c6590d1e190434b80330f0e0d04ac1865d11d61cec35a870f066e62ac46f88dd113e20acc6d813724f624c41b18909133e08146f6862109f20bda09bc043026d62ae39d98e6a4f7636c93d86590d1e190434b80330f8a560c475870f257203e4077952f2fd662ac0ed8b18afd7076c61c527b8cb21a3c320869700661f14475870f0cba01bc263927b2fd64d2a93dc5832a7249eabf5c8df10aa190434b868f0cb200cc38784c7097e101403e87c52b06197447586b5093a4664a9781db193231f4b978cc491d7196434786410d2e00cc387865d0c1e27a44f583410f8a2dec67f836319924f942c988e10a6a5fac95c84bf098e23aabf5c60f0c82131426588eb993a463463f41378c1e184c202813725710b3e202951880670ab419b865d0c821b9c34f860f0d1e18441a098db059e010c01988eb126227a44fa83630f8a1e1c386865f255e276451788df11c6267c4b688550fae164c1d197eb070e395c9f08e54b1b71c9439992b4859f0d04ac186410cba1f143c3870d31b601f415683372d86637439d82cf31cf4d04957836314610b3e39988e30fae0b3c5bb8a3106ca639c1c342cf91c61f5c39d86b50e660d8c1c382cf153a639eaae952505e74e241b842cf91ba20ac46f889f040a37b46f5862105e60bdc2e882cf2501637630798dcb1b7190438688c531b563765bd8aa306c61cfc9a088e30fae632c1c358db8f0e19043e283410cba1a8439998db31ba638ea16835ab1bb288c7218e3f1b96174461c58db86821a8439998b986e2280ea16835c8cbb190432c860f1a22184468a865f0cba281450486970d1e1f14c5c8b81068248bcc6d98dd0e1e638c5c083411a12076ca468a07140637146e38d6902aa0cf441892250562) (q (ReplayFast.packedGroup 6 0x1a7c399860f0d1e184c38e849d0e1e099ca8c808106960eec217846324ca466cb91526582b6174407289d724c923563e3803316fa1e1405a95112e52556c2d386970d1e1e143e380b52a221c3c133803316fa1b9cb94951901020d2caad858307da0134689929907361ccc307871d085e2354b9181ab30d923562e888d501ca275c9a555118c1e184ca8857299cea18fc6ff555b9a2600cc5be87850d2e1ccc347871d093a1c3c133955b0ba25c8c0b681ab30da0d2ab91cdc30c7e376aaadc0b50c1e184caad957f885e0eeaaadc59d18f949f63e386e72ab602d4021860f0c2654641dd84051cc249f42ce80b52a32101473086130c1e0eec021955b24fa116469980e10b0610bc6898de9007200cc5be8dfd00961e1473583fb25320e6cabf934b198955fe03e85d12332373a9a5c73d19fe33b4259934b09c2217c46e87df10d2055c281527d9cca172ca9c927d1989556e05a806f2a31541e0409518913718543078216816b226c05a919f860a540a05ac0330c1e02d45ef518f87ea0fec72b4df982d2627230dc61100662f8205ac0b500662df46ee861b139e18fc3088be096fb184430a94e88c37186c3e287310066186c44d80b516fa015434f8df9231e5dfc8cf81ab2a5e541c040808306960da4bf555078c22184c1f085b507bd467e8c79539316e27646858a04a31f169c62a98b69bf31a7c34786110c26611c1ff84b907bd273e72986191bd1226e05a861b0f7e467caa7889b231e467caa7889b0c361efc05a86e70f0a00cc308861505ca0d1c11e92991bf2334c1b289ce9bf338dc6f28df907ea1864ad09219af9e19aa44dc0b50066183c90c889b1bca18645ef489ba432467c30d87bf11361e1c05a95070e1a273cabf955b050a0a1c6ef557f8d421ccc307819506b606bc61e8619316e13d46f655078d3e183c34795072ab606540d781a108ba48c462a98b71baa549467f555b8c1e34944e7861906ca3442a83c69f0d1e029c23089cf050e5d7c1b28c86a433467c30d87bf1136379c71b92190e1a541c6988287139d541e34f868f032a06bc22e8e59279b48c462a52199c6e379c7098281139d467e30d87bf0f0e02d4399860f0e3a344c18c918f319648648cf8de71aee0bc4b948b80a33f18648cf52199a220d8c5bd519f9bda13e46b5518f8c1e334c6648b6306c6556c71b4d138c1e18549f44c819a6234dc27c8d1c91371f1430d40b58f0e1e1472f80331cfa226c05a8081190262746c284f9177532063c28e510c3600cc44d80b501021f141a5807700de2df4399860f0c2a085c6f8919f139e0a1c69f812b035e47fc7419539087e31524e7d2191555226e30d878500f6099c70f889b1ca20e0c6ed89cf2331226e3c2825d1c0e012c1338e1f04c637c41218e5f1cfa0fcc01d860f1136361427c8cc9150608141588283024a34fc0cd8dbe91370974703804b04ce387c1318df104860fcc18391df034606b40d88da31bb634fc741815101c60a0c21b91ae816b2df43c28033190205a4c4e834b1ca200fc30a860f042e02d40429219141102d601f80690c8204ac9f880b5113532063c286150c1e085c6f88e7d1cbe186c6c284f9199226844cf8a83040a2c145b18349010a0af49e64b7d8f7e186e30a860f27d21a3c38e98531902186ca8398b10f0e1f1c3d793492e4655fc5be81af1a2660946f34b7d8e661c7418c98cb06c22df2689c60f007e19045fc83a31879186e64087850c1e1a3c38e8df11cbe394430d87af26921e1c73e8d13035e34fc143918f1545186e64087851cbe614c35087330f0e186c73e8d13035e06641ad889a9a273944399871d0632344c6c284f916c532063c28c810f56067c0d887c70f0e1724c588e5f1cfa36fca9e8d849903614c3c28c810f8e1e1cc58861b8c1e18446f88e5f1cfa3a0c27a8cc9199a334c30d86cf25e22a0a640c7850c1e18441b798a30f0e320472f8e7d09ea3a0a640c36f0f821e1c30786113146614c34f868f2e460accc69846519025d4cc6d8e191c2613d470d58db84ce5a2ac69d65b035a6322a8fd51f1ad1614e3c2860f317a1f1c55498d31be2614cc2d58d3b17a341c3078d0f140227fca8398d3316e1614a9c8cf6b1a762f43e38a0113fe1eac3208c46b1a354bc6ed521986be0d9490c9724b197390c71b84f91ae90bde3a082f6b193632470c58c3aa7a36a2c2dcd0f31862dfa320c6a10e66638a019c0330f7e1902c29cdf10e661a3c38e874f06de394418c8287035e34faba9c60f2ea627a44f58cff2a7233bc2c38d391cde10cc72c5753aea662dac21c3831c6d58fe14182871c26383421b963eb04b34c41438e36aebf37ac69284331bcd5d4eb9d8619086237aab9dcd31086a39529e6c6970d1e1c3c9e68e1ea96337141408dcaa79b183c30a807b01ea085cc694df58d2e1a3c9e64c839a5e38dc2198e3e913734fc6f88e51050e296217bc6b5304900ce01982f711360d046fa83711556288c6414df586e231241b28c838f0a394244dc6a10e66226c03880691405226e6418df505ee00cc320860f2b060d041a2891f12422c6c55d989b11354ab66d181c11b7d320e392873319be4ad464187250e664ad466f82f70c821a7c350860f26be4e3c0c2942d2ea6540c4988a0513d226fc4b68205255952366918dc5050637029f8c6150c2601c4b9d4df58d42) (ReplayFast.packedGroup 6 0x36c440287f90356491472c85ff2796395aa86c5ff2489225e6d882b91a6205c440287e92ace4fa4c6b8e12857336c444b82b8a86b012caac8b7d1bf5225e44b8e13286a54d408188050ff2048417282f12a06379aa1ac16d02e203d401e88051022055c0a58e571b2a102c8d5926b1bf6098c6f381a71c6e0a04ab8489782e200f408188050ff2099c44b812102ae052c72b8d95081649aa44bc6150c1e59746f382f12a690ae66e68db12a1a05c4a8e8e5a82e300dc0b88dfb0096201c44b8e13048e50d46e681531caa62acc7382b907064fa471b8d310d3e1a3cc23819b19ce36c4a86c1c31aa950d644b8e13100a201c3fc87e90d3e1a3ca1a8d31031e36c4ac481a91cb2117491893cb2d223152a1ac0a727d255940598db12e76064c72c53e98c1e185414193e8912f201440881711bf6543469888971b9a62fca1a8de6912f225c0e58d54aa1b225c6aa950d033636c40d381c31b99543630a860f2cba379c44b8171100a1fe434b86a11c6e0bc4a8680951b62040c09081531b9a0aacc54550d8d3e1a3cb62845d033a06a46d88dcd02065432c36c2f102414c7634f868f03661174673489782e237ec403986d31ce225c6e68153263962c6b9d989d833e396298ecde7048a4c72c36c2671135225e402881102e237ec6f388971a6250d6a1a8e37050e55c2a1acd31100a201c3f48191035636c472c973b2bf5201e72a80db01c203946aa8d31112e37320b8d8e71caa0974905817101ce036c70982971aa905c6a1a8b7d064236540a5825d2416556401b86970d424894403989d02e2396c15381c91b9a03acaff543584ba482c5be83211b2a50d4709829730d950d6307824d1bce0c6c18283751c6d201601b86970d422014c588b7d04ba0c84c4e955924163654c748e13054e052c0e481cf1cb637346d880eb2c76567472a8e5301ce50d43ed8e5704aa632ac74c6110c260f9cc73929b0f12397c1f78e5307be11e472d529b87ce1c94399872b0c221c7472b83ed2a524a6ac73d8e71ca962c6c588dfab1cf0fdcaab87891cad62ae37598aab1c7180c0f258dd8f0e395ac6bc70d31b5634e07087dab1971e2472f58b19036183c30a98b1044207a49f4d3e91bcd62e629383e4b163092cc55c7851cbd628e6f398bf1c2505c60a58101026a141439287330e56184438e808102e24b5c72b94351ca5627613386110c2a08f49058321052e3654c36c1d31aa9556602580491bf60c846ca552f82de1e2a416c82d029205640ae8dcd1cae1804922482d905a54bc12498bf263b012c6f3955903d24c72a97c60f0c220f9ca978e5f2aae463c1f780fb0e1a17f472991a51cb5614e1f3918f07de609692e8e52a5b7040496d56918c02395a416c2492d22379c0f4946506f6373441696911bce016c1248373067a38dc17781a31aed5fae38682c0ad2362fc70980e301be0dfc6e68d312a6b069c71b48978d3e1a3c44b8ce6aa5f09a4384867eaa1b054c090529ba5ae394a8d4c2ab2f9e0a9a5f0c7430e7e2a824a1c0d701c6353230ec37706f6388a09bd6910382070c6a140b5809e014c1554033aa1a00cc5f08be70d2e1a8409b97cf159e0aac4a089430c1e2f7c05a87250e3a2914c5f83652a6a2f5c3c5861d2536076c8d4529b8066183c5ef80b50e661c74189929aa35362fc35087330e3a46a418b98b8a35362fc399955b2cb22324c55952e8c3b54345f0803317ce183c5ef873b026e29149a088df113e0d94c5f86b523523944c12861caa6b00cc703550d80662f8409b87090f8e381e0618bba97c304dc93e8be1026e62fc0198a450c1e2f7c05a8e331be20dcc102950d1ca12f86019861117c2183c5ef865b30a504de019861117c2183c5ef80b51c0e61b432d8be5026e1efc5f341378d2e1a3c70380330c222f843078bdf016a61b432d8be50e1e12743508acf0546465c392871d026e0d7c95788e10a6a1e2ca9a853917ae6274704837b2fd5627601980b51c0e61b4a9a8bd70e4a1c743c585390c1e2f7c30886970d422b3c1519197026e0d7c95788e10a6a1a3c5f0865b17ca1c3c24e837d2fd75fac2ee586d9c660de470f4e0780661a5c3508e0705462b3ac32cd71070a35bac29c7bf17c949f6384927cafd700cc4a089432fd554361b78b32a35300cc3078bdf016a1ccc38e950d23522ccac12c39b00661a7c34781b1035a3a0c69f8465086e2e82bf5c5830b1254e45e641378066183c5ef80b50e661c7409b529ba5362cca09bc313148a04dc59957cf8c22185412d823caea705bc9225723ac5e1faab48cd89039a351aac8d865255d556e01f86150c26026c0848030aa6b1f14c58527db1ae5a42703c6110c2a186e12f823c816b186c0198b7d0f0a344c94c80b52cb254641f384050f8a62c47038df11cfa39d402580391d0a17242f78ddb02b6039491280c32a69499604080830695281eac88d848c37186c05a803324fa0204041834b0c1e184ca2f83ba8c3702d4307861307761e140198b7d0c22186c68a80b524fa10141fe93d10f8e59649e783e700fa1b9c5038d13253210bc932919926954f46b948e60a6975c8c6e7527daa3202d230dc0b52cb202d430794ef0c35235646a83fb07f239b246ad3d11cf9186e30d87c7016a00cc5be8785279e49f446a934b059e5ca29a5c3ed009a1b9c0198b7d0f0a344c94c80b50d2e))) (q (ReplayFast.packedGroup 6 0x184c1dd842f08b2348c04480ad0fce1fcc0604da79aaa369c0024de79cee141c6ce4da78d3e0efc34b80bd093a125430786131b4e0eec6e6cd770b4236c6c1a95189b4f1a84399860f0c2a1c740c781a9034e06841ad8e471afe4fac3078615043636c46f74d55893a0fac06d8047000a1a3c2c181d11aaa35dc0c781a11ace34c4be18da72a3136c61788b349b4f010c30786150c2601bc0418409080e00c410b8dbf1b6e03fc6d3815709ee09443f04d778d3e183c3478613316535566d28d551aed3656373867e9aef160c06d849d0d3e183c347861308c6348c1db8089086a02b420387f11ba6218c2e584ac9aab046c0e98d889a63183c30983ba9997145c2df48f38c1e53ba43cce7108d6399a416c73b0d6a54aa401c161163d046e028810f06290016002811b0bce396a15cc40124b90016002811b0bd6396a002ce5711e6373415c8e59023617240028d770c22184c72a860507ee03944018db102e206546aa8d312e764a143f88863095a11a4235882d1ca662e46ca480391e6373443c80051aee00fc4014879823623cc15c8dcd1caa039472b83f702b639642e480051aee34c4b9d808b015a20b43f58d9510f2597c282854891e7046c2f78e5a900720b40e18d951aaa0144c6242b98236178472d411b800a35dc72d8e130a0a23cc72b880302be041c2938e53009a0fb46658199036206940d78db11c6e3734698815b006a037408d9567027e1fac43c87df0a92174472a82b91c4a553c19087852531332e0028d771006041c0af8e1311e6340401f8e592a72332a401ce1311e63404392869f0e621a3c38e8d950a66379c6fd8e5910061ebc62a845d236254a2401c8f31bce39640028d771c2634046fd88031b9a065c0e08db09a031c94398805100aa14ca479ce131cb6145c6ca88f31c26396c28b8d951bce39640028d770d3e1cc40c6857f100533c653497d314c5200e34f868f0e3a200a665c03f0d1e47fc097843f0e9e315265accb51a02332c2c28cf09c2700146bb965f1b2a379c7099231031a23ca709c0051aee597c6ca8de71cb21a7c347871d1c263734401c1a10346200a709c0051aee597c4168d949bcf00146f38d769bf700146bb803f2a72379e0d288f3905a3732401c465100523c60279372912f1c34a2b482d800a35dc0e081c71b6205c46aa4807820e47fa402c3ff2a61200e3d78c5482e3013caad41358c22184cc37411b850e0a14c514005800a05c47128253049e628a002c80502e238940aa80051b2a040409a8121100e046a09ac1711c4a183c30a82e511e1046e08080491caa05c47128155006e184430987f70ffa200c91283e707d6394c1f08505026900164028e5502e238940aa803700a2225c47987fd105a00146aa80470fb61fa4408811b1bce0bbc14981211b6203fc0078207062a34c494282872e76627471b43158c2a184c01e98568237201472a882d006e225c0b88e2502aa00146aa80470fb61fa447987fd00a2046c39986150c261c7402093e905ca0c5409080ff020600c46d880951a6262c4942400591e61ff402881711c4a05543078615000a379c02095871b62040c09082e50435001647987fd1bf6384c4028e55105a225c02881711c4a055401b82ef052604846d88005001e561c3ed803d102234c414182069bf701440b88e2502aa62fc6f382ef052604846d880ff2b0e01ccb1698c7027d20b60b88e2501a6039c06d80e11c263554698882d012637ec14b80c891e7201440388f2944f096c14b920a91e7201472a889702e238940aa80370e4a1c74912804d1ca623cc20084030f1523ce01b88051caa225c0b88e2502aa48940238d55009a394c308861307be122c72d489787ce0fdc1f598251cad20160b88e2502aa046c01b87330e3a0ae444b8db1020620141728317024262fc3fe8e1311e6355402380d9244a0e146e680f90c0607940b78161253523ce0b8811b0e661c744028317317e384c712860f0c2a03bc1c28dcd0c06079403f8216900b23cc4028dcc91e705c471280f911e620b46fd97cf31ca0584c7148f3a7d2379c44b8db1020605c4712815511e604843fe87ed1c26397c6988283144d397e70981711c4a069c72f53e98c1e185410d4e5f86fe38da513c08b01be02aa479c1711c4a183c30a88f185de086c6f3489782e238944028dcd112e0bb40c88e36912f20146e6817102361a7c399868f0c2a184c38e88971a624fa46f383171cbe38dc14388f311e2064ca798e5908ca28a4513858b14494fa63078615043605c4399811b0e3a0c5472fc80527d1225e402818f1b9920160b8837b1c490ae630786110486095c1298e5f1c261c2c206867e82e3225c70981711b9a038c0a982b9286a00dc3c28e5f04aa20146ca9853244a21ec3c38e572a1a396427b85cd0a955436709819f3085540e23483c2900b05c46e68153057220143fc81010512048417295031bce0bc471b819f1cb213dcc6e4171912e384c15c8171100a1fa434f87310d1e1c740c8818f032638dc69884651cb21ebc14280df015602246aa963b0af2180c62a53e98322373244bd8d702e10ae6a9a88971b9a20143f48db1057234c49f48e1302da040c0b887f92a1a0482a9ac8050fd236c415c8d3127d254d4709550d82ae543472b53e981be4fa4ab25535912e373417295031bce0bc471b817102da) (q (ReplayFast.packedGroup 6 0xb246d44d6788d235ec6b384b308d61bac6a093071add395e6fe80af02b60cdc67e806710c6395a6cdcd9b000939660b880052a222354729865511e600042348dfd015e056c3078613006e1f6c03387e90ff2218c6a295511caf0014a888d351a6612cc23586e70dd6346c6948e5581da099c1644d4582e202bc00295fb272e02b49428087001204841b0951900fa032c6a2819f1aa500066fe80af02b60cdc00295110086183c3099519077601bc22c955519fa1f6c03387e910c612b47308d352bf636d405692850002356428395871b3133f601b8039006a33f468e4dfd99ae369ca964de7aaa2555232ac0050c1e53bc057800502e2544473a80e52a9a056c46a860f0c2639ac0268db11a7e00d43ed80670fd2218ca8c83bb00fa10bc0569285095a021c32a8d629b6300140b88d9b8c1e184caa84d9782061f826bbcd7b033236d2479c8f300092bd6057800502e2544406e958515ea022c01a860f0c2650fc3f58d969a27183c3088d129aab09ac9144d138cba19fa67ecd252a9e34aa403c051100d05c6002860f0c2658ac0b842cf870a38aa0b8c005059e05c267dc0e301ba34a2665c15b029a366a0b8c0af000a549446a8d13113605c44098cfd1aaa356c6a48ccb02b600e4128806710c63564689860f0c26546403e83fd077610bc25984ad0dce0b2467d4d55839602ba67ec0af02e2072c6b14cfb8dd635342358e1499af01340258dfc95e7298c63c8b4b18ea22f463b4171806602bca928d551ca60014479804f2a3201f402195391a26226c34b87310d421ccc30a86130f6e1eec5798093006203240b882c9054633ec5be8321245e04640cd97691c1a38fc3758e5082e302bc00288f315e64fccafc804f0c2618540218093006254946aa87bb0f6e546403e95391a26226c30781710256041c66b92ad059236c467d865b197a33942c68cfc99f702bca92860f198233ec6748d771a0936c63078e6f1bde53ec9d94cd78c2232d466b8de71cc92bce57980049aab0014392869f0c1e1a3c30980331aaa62ca6bbc73b015e5494c24858d309639bc73b8e651bde386ca7d815b007209448df4d319a6200126aad6d527e5344e0419518999701344798d5690f30564715481381ca55f232fc7250e66184430a832f047902be00280af0cbe204c43c4af3859e35da491c435050a29a243cc0eb0d2e1a7c30795072a3253bc20298b527e657fc2484241848209b2409c0af0bf6001443c865f815e197c00288130bf636c2409c8130bde357a409d50703ca183c309807d124502be32f80050c1e184c6a3962b059e376c6658dc104a200e402780430c2218546e883f915e659646e98d551b8a55ec68980e7015e204cb228d89020e47fc049948d1caa0974ab64e559b86494c709c2e523bd02be07381711b4a1fac42f80af1c263752057c60f0c2655441dd8d23085e022c0574e13acb2374c30786130b9655fc2594d55acb21c9438e878b15e6013c3098615008637446aa80e11a46024c01881071b1259646e98ccb1b82289c6e181e901da376c1fc826723820ff46e78507285535566658dc1144e370c0f48af32cb2374c0b88ddb1ba20fe41288039009e010c30a86131aaa348c0498031020e36240a897f29aab370c0258da51bb637441fc8dc104a200e43078613011635543ed87e91b2f516c1dd4d559b4a022c6e196591ba605740a88dc71b1234c421791df05ca0c1c05882871b952bce6ed8dd107f235a45798d2301c235546cb815502ae371cc008dd29b2f332c6e08a271b8607a46ed82510072289cbf98dc29aab37445798d2301c235a46ed83f9199637041288039009e010c34b868f2af61c3ca4689011aaa561c6c4814b0c1e184cabf91ae9aab24046918d691b4a55943f58d550fbd2bce6b48af31aab055c6aa4af3809e184c30a8043012600c407f8d691ba2376c6658dc104a21ccc3078d9701ce37145138dc303d255a46e695871192384c09087f70fca51a45794e139ad2370417282f12a02372cb2d87bf06e137366e08a271b8607a407f8d690e621ccc08c819b28ca372c3fb986c9b2f184c30783bb1bb6332c6e08251007237441fc8d97244a21ec22c96591baa35a41fc8dd30b9613dc2a54d978c1e01345794d55acb2374a689c7250e3a14e43c54ccb9a263952491c3b70d3e1a3c07c94d490f303aca2495188cbf0014308865f08d2475c4919519080a21e42f78db100092d4e2f4944c9247184423491d71b9e11ac709465f800a183c491865f15e753bc6e7465f800a0b3c002860f0c2658ac5798af5017a1a5c34f87310d421ccc307861111e612547358d7916a606a4698842f031e069c2bf835b1802294c01b83f901b6011c32d865f24be052c0ab8d971cc6399c2f48cca96a737346984af58c1e53bc7304923800a355470982cf12462bce0d081a51aed248ebb182cf0d3e0efc34b80bd092a1a84308892315e62d4c9e882ab15e92d4ebe7832103a63662579ce75017a1a5c350860f0d1e184438782a715e62bd432d8af692471a7c1df8697017a1254714892306f2385a491ce291af6010c39287330c221c74c5f8deb062e0bbc5a989232e52096c3c5840724dd3956b2c8e538e4a1c743c54e3782965fda712c16103c937ee30786111bf5384e1678dd09bf71c2c94b4da786422df26aac0051aaa369c6ea80db0c1e) (ReplayFast.packedGroup 6 0xf9406c8d41020212646ad4543807a185430988f08933017c00084f906450f96000839b1c3235bcc648e1b020256ac6568589194d003e409805b00020e6c2f480df0a86178c2f28135001e38546e28d8f1c32141c1f281a51ade63240809447015229da1f2c00107361a7c347846510be386a007c5ed07ca17a406a881301a6003c51391991a8d003e2f685e31286150c2f2813507ca204c02d805f00ba034c00085f72332374c6e1934b1b9e0e2c28383c70932213c00795ac8bef17b41f2881301a646646c445ed8bc6250c2a18e528bcb1c9439889e10a65178e2a183e50bd2037c070881301a60004399871d1ba2385c73691991c5263940f281671af662fc18b84f9196637aa2a1c5430bd203844098dd102de0f9446a454381a60f94a26840b07ca17a406f80d51026034c6a38dc50a86120438684d88a87204c6eb43e58bd2204c1f285430bfe16be2f28dd68a87038440986011ba10f962f480e110261c9439883e50a6614c42d782a90bde37421f2c5e901be0354409800107ca178c2fb8c670a8636242f685f929fe217c6ce4c67800218446e98d5b1c3217b42fc8943144e53fc73b93cf086e319a2fbc00107361a7c34785f708c9150e2e480df01aa204c02d805f0002183c30886031a8e37146e78943144e0e2c283934b078e319c66d884b074621d42a145e387ca17a4070881300020e6c34f868f08c237446cc8e611cda141c67e85e31ce133f673680011cde217e21b84f518a50f962f480d501c21844309813507ca35642458e708bd3347c2f48d3310be34ec4098d2301a617b469a80db1a3656740e78d2097b304d44f0c3ff2a51217e2f48d330c22184c69d885f026a27841f2485f8bd234cc42f8d1e93c3122c69a80db1a35217e4098d2300020e6c392869f0e661a3c38e81cf1a42064c0c884651a721ebc62a817f030645fc9bf45e990be00041c58d1f1026348c02d839b1a76278469a80e71a5233f45ec85c90bc617a469c8c811a6e10c428394f499fb3474000839b0e661c740b6816f317e34acc728c811a4a0c5c659c2ef164d2f6640988d51a45278669d88131a46278468d885f00b6017c06985ed17b210bca268d1f1a3a0404000839b1902511a5ecc4811a3e347408080010736576c6408d370a0e0c8a4f0cd3b1026348c06980db01b234d469485ed03ca250c392871d02da54ba42fcd1f1026348c42f85071a7634dc2f488131a46059c46ac0d303c9217e000838b10be34d469d88131a46059c02d80d30002069469c95fd255234da42fc8131a46034c0b396371a75204e06e80d71026555468d885f1a3e23540e08d2091ab58ec69d485f81ba204c46a9555128634fc06b8d1b144e349c57a8d330c7e2784027958710bd2786000860f0c2201044f086191a49217e06e8813038a3482409c0e510be0004409839b263a0ddc71f485f90be23544f1c94331ae394a42fc0d710be32cc6ab800111aa250c6b186150c1e59746a48619007a034c308840b19fa331c6a5863f13c6495cc728bd899fb035c42f95c31abd33ee02f805d1082199a663c0532f9e495cc724cb381ae217c15484791abd217e42f8af588fa0aa242fc68f11aa2bd40cd871d033a1ebc02794fd0e621a7cb1d857902ea00f404991ff01fe289c4a186150c1e597406b8cfb08d2217c73f8d8100b6017c000860f09fa048c3fb87fd1096211467e8cb3198e163c1d64cfd80020e6c4e795bb1bb933ee46a809324652bd604988d515ea48ca154c6110c260aa257ac481038a36ea4a1c40d1bf523ce1c583c291ab038c4a18cfb01ca385ca8e8e1c8cab090c12a82510ca9217e6df8d632c763a12259c70709b10eee6ab95151abd077e06e95c7277a57ea002c3eb244900060029659000a5d8c00040af8c1e1854aa3965d2531000600081df0496394c05783bb0002077c1288e531b4e12ca32ac60f0c2a085c6ef44b396fa02bcac181c91b150eee1dd81c91b190eee6d395471b4e62fc94c41df8002090c729860f0c2a085c057929916fa0c840e48da282e339f41288dec800300140b8951111aa02bc3078613000239b473e80e503be1954aa89519077634dc0cc807d010610bc6db95fb0fe2218c25986e70dd60b2470c4655800223cc7318e531bfa077c057800502e2544473680e51cfa235430786132ade35f401b943f0fb61fac42f87f9077610bc22c84ad1a6e11a46a241df800a183ca778e53066e36c467e80011a6e02bc00281712a2239b407288d51bfa34c4217951903be36dcaba95fa83bf00140b8951111aa00046d88d371ca60cdc67e8dfd1a6210bc0578e6d01ca183c30a8083033255bc3ed87e90166085c6f68287033e5572000c0af0002077c05780011ca600140b8951111aa23cc6fe865502b6183c3098d67006e1f6c03387e90ff221441dd800502e2544447980af0ba23984aa185c902b6010c3928731085e116469a8af5015a4a142b48009001a3564b31804f2b0e14ec29995030b7d359e05780010ba2394c00281712a2223544798dfd02b60cdc30786132aa20eec6bb8cfd1a6a10bc314c6290fb50006002860f0c2655fc00281712a2202bc30786131bce05c4002951111aa394c32a88f3000237f4057815b066e39646cd8cfd1cae1f6c03387e910c657ec6b38d79033236ca6b3d5111ace54646bb819900fa020c25986e70dd6)))) (q (q (ReplayFast.packedGroup 6 0x1c4020804300ee16942d1896d09b627641d184a721650f7600d895504ea234200dc99f13c224c401f803d140a24244fa89e9003626fc1ee8599099206f41b88cdf128113260c2895487bb081435e8367133e1d140398071007e00f4020804300ee27642c987a511be227c8bc939112da167421084671f0e566c27c8bf30aae42da00dc909040a1af41b38745007a010c2c687a511be235c44f921322f24e9c9c8896d00362764ba389832ea2279c4a0401b8cb200fc01e801b0082010c03b85a10992119c7c3867f096e13e436f87590c9e42dc2a683dc93eb24c448487450082010c31887490c6e27fc32c866d193e27d24f3c659286e19fa4f0d29d1281273e20e84d892d305647ca49658ec24f7247ed01309f23d9a47ac371036923c603880170dff16e406546fd87be14da33fc9ff0cb627d2326c7690e960b44b7545f7874645e22f4c74d2d4d178e029804f0d4e1a6c155448d8716019c428941d07850efe02580471ffa3f6c77f848d077e193475285e30d861b1c8dd867f1faa401c2f48fe70506240447e85f70c3240042268ff68bc712347fe85e30d82273c37e900100963f6c24685e30d8246ec7ea864d1d4a10cc47a8965050618647f386ff200d1bf60258fdb091a178c36091bb1faa19347528ffd07fe1c1437e97dd1fce401c7fb82830c3223f22f1c0471dfe3ff4478900101de178a478c64d1d4a3ff447890070bee25a44f089e691e323c43268ea5077e12340238eff00963f6c12f86230c4a3fdc7ea843311ea0a0cc348fe693cf19347528ffd12d210cc9fd8ff691e31934752804b1fb63ff48dd867f1faa401c2fb89e712d218644f097dd1fed19fe12f84030c9619fa326c0471dfe55a41dfc3bf0c9a3a921dfc3bf11e2011c77f804b1fb60a5c7f382831faa570418283791fd5193647880471dfe012c7ed82971fce069c32649e187fe0ff480084331fed23c60258fdb008e3bfc14b88f11fcd0efe1df96d1121523c61ba8ff4877f012c7ed88f1232e3f540238eff052e3f9c4f0828305023a947fa83bf034e3ee40e28fcc93c312343469805121523c60258fdb008e3bfc14b8fe7091a3ff4325900711e21b0c36091bb19ce3f54752828311fa18644e7cff7124f0ff4bee48f19ffa012c7ed864b200e011c77f82971fce20ec375900101de0ffc23e84d90c0619361be8fcc891b011c77f848d01d63f34076837d1fcd12360238eff00963f6c7fe8da11b3e23c4326848d22dd17de2fb86eb1fcd19360668029004e027404f864d2e2a0f7a478c0471dfe012c7ed8ffd1b42367c14e963d090e032a46ac4f529e917e614b82c68bef1b9c0258fdb008e3bfc2f6c2970bd3096cc3445e387fe11f426a45af81de0ffc23e95a507bd151601a80472a6d1266a3b83e5a8020a4a1dfc28103363fd21ddc1db26a10c6689c846b2265003e40980010e621ccc30786150e3a003c18c8d89035206840c781a71b3a359408c8d9309fa150c6a180d90776363c6d1965d1b16466c30c956087770c6406d80d91b32250c6c742a988f20aa218cc00f102600041cd869f0e621a84399868f0e3a0c640d08195035e06b46ea87af0afe0d6c1dd8dd108ba036c2188d470a8604ac5fb8dcb06c62d242c68b448777204c007831903420eec0ca8da5026e06844a18733032a1a840d6835b0c22289c57a934b14a50eee0078319032a204c0d087330d4206b41ad87310d3e06bc2bf8dd50002183c30a8dc501b2039c6a38dd10a862bd409583bb09ea374c10d868f0e3a1ebc6ea8dc1296216bca3d43bb87763704a588a4a87771c94399860f0c22553c18d952306624d2c5da4319801e204c00083bb031e066c0ce8d691baa13f418c8dc501b2039c6a38dd12c76375a18cc8131b9635a4000839b0e66183c30a871d2cba12646e083190bc6351a1ddc00f10261cc439981190a8617b4398873302320efc007803d00b6034c34f860f0c2a1c740d481a72b1215fc1dd80db01b215142ff840b07ca59744a18cc7233617a40e68db88bd300041cd8611196a3154217843f23fe015450380550002040427e9447124e38ec1788de887cb07346d443bb8e661a840d3835b0e621a7c0d4857f000256242a1805b0c1e18546a08d5d020213f41f2965d1a9a558c2ff8c55085e511c1dd43e58002150c0d48d5d09fa069c6a987330e3a466c2fc8d48877f003c00086a10e66183c30a871d077e597424c85e90bee069c8cd835b07ca356c6a08d531a9213e42fcc2f1166d0f96399800f077e12642f485f7034e06a438e86150c1e59748cd800101b615144a183e51cfa35f46f68e431cee186417895268a8b07346da43e58c2a183cb2e80010bca04d44a183e51afe35aca9f8d8509ea15121f2c0010736183c27c83e51cd638ec6f489cf2ac10f9608083e48bef204c2f6c1371b4917a630a860f2cba00041cd871d10261ccc0c7819b1ba635a46e08d471b960c6427c85e385e2036c5ae8dd11286634224cc615001e183cb2e881300b6017439887330a8604640c78dcc877f204c1df8dc51ba635a406c80e70202351c6e88af51b9e0f962838498877f003c34f87310e6606a40c795890afe04642a183bf07ca356c28385e287cb141406d80d91c2e386409a85071c290efe02f83bf0bc6036c06c8e170bca0f922f1cd4d1aae2f64ab143bf8e62017c39283bf0a66) (q (ReplayFast.packedGroup 6 0x1340024de785a64e2a6eec7352d01373635b972e8d071d04c24427f8d0609fa6dfc02b231536d639f97ba9b671cf4a5e4d5f8e7a608a352c6a51abd27d605089f4929b01344a6439facb20e7a20ac4a1082936c63cb93469a2710346894da98c2a620a6d1c7413061366e35b96b2807f052c01f48f387d223ca4a5c4291295191e122864692cb16dc4b24d998c2661726c7c4e92f69362e2dc9870867f1d2c19f48a58e9622926c2c74b26a535ee3a594889aef1d2ca4843138e960c4a1dfc049077d35ae2db98989acf1d2ca114d658e4e46026b1c3ef2855357e34a93289abb1d9cb334d538dae50a26a6c6b329451ba63c786e89a970de4b7840a38d3e028a6a4c03b2ba11df61c6877c8243005c207826924dd00fe0808120800710ccb1787eb015a000c006803e9a8b0e44b154d438c964b5a002c0e500093506219899a9a630cd419681132ced34ae00b81852982435a501c0170d42280a68fc6c92085319e3a391f4940b070c77e49bd86da3d4a4c6c98d0b1216144ce498d931a164c4de49ff93fe28143728920940b2774027805513fe281424a841d084e25bc4e0858718ce282446589a099fb18c45004c6798ce1ebe3a387ae98cf27740358069003e0074027805106da062cc484a058d1a1a4c24a49ff93fe34ac4b749ff940a10846548c671412336c4ff4c678e8e1b2463349ff930e27fc67e4cdb93ba164c4d049ff80aa27744c384a314021b544fc8a0500a6013c4ff8d1f0b8a336c6638f491e561e0c31f8f569a57261c4ee849f19fa16444d04d2180aa013c0288eef08d63f1268fc055009e0144c458ffa9a37072c0e98fc699fb013c0288fff1e9a336e035806900aa0794c464cc780aa01442738cac99671b143a74cad8eb614ca653c7832611319e2cd819b2e6d2f660e581c91dfd2ed6035806903c92d260ed8055009e2cde8448f1f08d64202503c5cb211128162e189dd1382261c4ff8585134127fe02a804f229927ee45b949b247527d600b82792c1527a6ada935a893307a424c49e7891e122435443178e960c5a4f2c51726b92786075919893b3058cad4941b027e0514294947293a7005c8ec9214939f1194231840501de13624e6d2cb019e032c26c84d3013a1b64b0649bf802e57da4ddc0ed264a032c20e95b4929b0fbc4a649b780965bec1114629806a18a24d8c61909f22d724d5c24d0c8d0bf612e816905fa0d2a3c0c2630612531ca2e4775806a03543e7439f82d6101c2ab87810eea1e241cf95cd28ba13a498543c3806a1f7c3e787eb10964a141e1842f07120ed24d3c34327cd268e3ae878a933f0cac9ce832e8e17005c8ca870b22bd225e205889681630a1c058499b81ba57ea4cbc3f107f244d24c7c037006a3a52236c6d1113a21642509338882b1054368846c9317005c397924b242d260e077943092db0fcc1d2495581b2037c748495182c64cbcc01494d80724da24a5c277018e02924a0c4a709422ffa49dc10f0669247e36c891d84ea0a8a48dc6df217a5ab4ae096a0922b1b0433a941e9223005c0289286921f00b41f048ed8e7a1634987968c807f00ec21983f12655005e01f8017122100fe952803e80eb237c3d140738d4e118201fc93b123e23b401f4071839601060e98fbc807f00fc4a08017123900fe487891b2876238c3eb87bd06c6005c0388075123e0b1c039803f0082079448a81db1eda40dc1778386922b005c48a491b923e005c48d494985de40da487c017121d25163b1928c923f005c3dd891e91db005cc4f88ec92831edc49dc017123d0c6618c8f468dab1b54c4249398e7a4aaa498c58d0e7a1aec98788b692530e8c2cb88fa920b1eac2f987c691f74d9c944917891f3012471b48f189f244fa42bc2a723c20a82412c2052ff119fe66f82d910ae08dc3b391688baf273c2324285850a428a2d1d24926050ebe35787a280ef1aec412403d839a3f3200dd03905e2416200bc01b002e00f44c5807300e21eec3de87b703ca263c4cd81db0b12265c03a8071127225249af88f90592628201ec0170eae1eec03b8948802f005c03980710f7a07943ab87bb0f6e01dc4a6803d12a101de371939311e201da01ed3930b261b8c47885b7007a0d7c9f288e10a6a01dca8b894a80ef01c403a867e807b00fc01e92a3030a06d2021c19f22f9005e3dd87bd0f6e005c4d889cd13a61cf42c697b911ae484c4a6939502ea337c49d401780e601c43de81e50f6e1eec01f80430b46005c03b89b713f6076c91f931f075e26aa03bc7bb0f6e168c00b87bd00e601c40f2803f008601dc4dd8593303a076c4708535276a175c4d183af8b763dec27c907a80ef01cc03881e5007e010c03a8077075e076c48282c905663db482695f909f2155c82843af80e601c40f286af304e05d41d785a7007e00f4357982702ea06d41af84e10b0a607446b92130ab6104c34488df10464584448804303b64ed42ec849d308e1b1c638894b11f6269c9e182b3258624a200bc6e300e2005c03a80cb128a19fe13a96868b47010402185a3094619fc4dd89098b0a1f4e3ec97468cff128c2f4c5930fa660722d1c9b713f61cf4c24982313ca1aac9cf44c98d5e60aa1eed0792dda3de200dc01b0bd227a44f08931133e0f744df8909040a2424038804100ea1f043df82c913b227fc26482b3314913264ff85e913d2) (ReplayFast.packedGroup 6 0x4680b803d1e3d002694084f9001200447724eaba0360a1c75553e9886e13d45cb53dd8732462a001c3f100054f462519248a77b101426d53b3856628529d8c6b1113a215421c97e30dd94e7e0b680f9137d262e399898aa73b1634b9c91e526194e5e3a59780a4b3013c92c539183de08529c5c15702b605747b753878d3e1a5c24a53838b4e13c4b4481af072211829c0c02501914dfe04d80a1054d12ce20684b2a6e70fc4b8084aca6d318ac8dd5355a8e6530a9a9c50706470404191534b82de155a49dccdf05b209d43b186e3065a0cd415182ab1276058c0768f8326094d1ec6d9110807b070c01e46398c1e18e4a5a802b03e24f6a99ccf052012071c7d7532f8dca601a996c1f5047904c609892b30382071c7854a71893e29c2537c4a714dd4ca61fb854a9d3b03b40424e95a6523a740728e94a653038406e8f74a61f18aca4c52fb883a1b7424a52f980a2014c1954c778cb631da96ac6dd15454b4e029825f01094b462888330a3131d048c496b4a59f07c410d52ad898612f40424ed18e821d145bd4ec19da20a161428281050e3b32142c2851d812c5658a84a115e129be2508a6e9f47446c7d184f922514aa61438e578c322872708c941276230d24a0c94117e2128c5f449b185e226c25f0c4a7188d02d634a868d01692a8e3ac866d2fd12a862f897ee952b00b401782e2951b3ee40e38f0c8f3718641fa93c886d71d2c169836b1c211a0634087130f36156a53ec6c90b4a319a528c599030a3f141ae4a3fa87246ec9544a2d85aa085a50ecaa3152a28745288a2d151a5dac51f4a2d94a228fcba48a51147e337c0ba82d9255a2a849e18a2d17c2395c340982714f938ee1698e3aa59b0b443ae8341273261ac53f52b98856155246cc5d911b21e8a956c58514f92a563de8a94a55701e41a552a985a20d0418b52a58cb64e9a951caa92ff629aa436c3a310da4efa94ec5ab23fd4a6e36f8275046e337c33f968301360aaa565c08115954a36132826b062d47f635d9495260547d61828214a3c70a0cab351ab87220ee28cbc03501be489286bc0e12bf53e0eafc81409dcb580421994589db7061486b4aeb85662baa761c05303da468a4f9c60f0e921cda4f8c2d1062527b601b815301c61f3a4efc16b2c05272e0ce917e938f098418949b586da169a4d5c2592e152656096831692ef026405d46498c92465a4b3d1e3092924fe36086750e1d24b63c797f49017113c05b880a9233107c1cc48ff8eda140a473c6c70f2e1aa413d96e90061116601a8039007600dc7c38e9708b23e0a429cedb1d8618fc77244d5880a1352310c2630695158601c80370ac1140e8e9969e88775c7442942f585ea27c43db89f285eb265447f836505ea24b447f86bd087625dc52989192e2224e44da42f58e7a23fc01c803b006e0d9c8bd88dd10d220ac17a871514a62464281893f0b1a337c0c289b48ac321a441597030e2a0bd221dc035007647f421d89670d7615844e589b480eb215403a4561932a10ec4b386bb23fa00d401c803b0e7a15843d288df10aa208c21e8689135510ee21d86bd11fd10ee4ca873d11ce10ec4f686d70076000431089b5234e09bc8fe803500721e9446f882313570a4447f48e78c4226d42b089948c4326548fe873d0b1a1384b8188692e2515862c18795087627b447385970b26259c4e386c32d9659a48d59568887718844b389952f0e237443488df10aa18844b38561136a00d401d80370e7a165c281843b09ba129c62189c68c43294c47f862111be47d4c3197b913564a344da4621a3ea227c20e86af0076000401c862113be1b1c6d88918a3fb0d9447f456194a61abc01a803b0b1e105c21e885310aa484c46f91fd25f60d7c389873f0ac224b40ba82d306b609d448c528d8b1a26528fec79f23eb1cf44ca49cb8b1e105c3d191fd087926ae4738367125a47d452948078072012c4e589aa802f005c4035259802e4962944c0172b0d4a1e00b942c8c83005c320526f802e54e2935c0173135497600b94be8aab005c2aa4519802e14628c1c0172305435e00b90d6a4af005c9965253802e5992925c0172ead490e00b93829017005c405523b802e5bfa637c01718dd489e00b96e6a42f005cb375215802e5e5a907c0172de5481e00b95eaa40b005cbd0452b802e14aa379c0170de5480e00b935490df005c43751ff802e59ca8fac0172eb10f6600b83d888b7005c22d51bf802e5aa28d5c0172cd5468e00b967085af005c16b44cd802e13328d0c01724d5466e00b9654a32b005ca33518b802e58528c0c01724ad45ae00b94d2a2c3005ca795135802e4652899c017298119e600b8678a1b3005c90350b7802e52b2859c0172701428e00b9386a08f005c9685043802e4b4a7ffc01725993ff600b92d49ff7005c9674ff7802e4ae22a9c0170aa53f6e00b926e918b005c4624fd5802e492a7e2c01722d53e5600b91a09e8f005c9134f2b802e483a748c017240939fe00b91fe91cb005c4724e75802e46aa733c017208d399600b91a28063005c0184085802e021272fd0db21b211ac797448d87d2123272dc73b240539663c997829caf09d49dc835502ea0d7c97c409f84ea1e5cb4182ab0546026c04f82bb0e06232439989e89c770da41894e378e621c9c396871f2f61385600b840b248537ee22795be800b))) (q (ReplayFast.packedGroup 6 0x5114b4550a583963d3a739ce731eb1417682e837320d53b1e763949a9fdb3b4c8524ec7829a05647ee86eb1fd93a9e7538ec69fa70a24b148fd2a97b383cc094e8f81c63a3aa48ce8f01ce037c75b4e97806e00e401a8e96a91b00a4b645033a06607048035371807a4dc4a4886eb2655482e20585d6a2276344a468a1ca07300046948e0d1c3e4aa46ef4eef9dde41227e7d03920a93c8679081d31f9d42e620e8494932f0a9c90543eb87d6265a776d113049e095c85c4ee59dda3b92a5ac02b0315528e34a9844a93705340ac8fe89cff046473f529f8c264a7aa48ce731e1d4f4eb689568a2ab066c0ca9154a01b073c806532ba05a070480051b39f7a1bac7e750f7a0a61bac84a4845908a3dd27ecc6eb2dc24192422d1b3238e2114a4d4fad9a363be27bec0491fb13c0e85590f69dcb3b9478181d31f593dd67be8f749e6356d41604ea59d4a3cc28aac01b292142ae1c296bc9ebf054c7af4f019df21bac7805039a7a63f9a76bc24d04a640e2752c0e722a920f61fa8619107a3a92769c255049a094c9ea90aa9d4f3b5c3758ed29d473a8c3758ea6801b00ec3ef87eb086e577c006932a9ddf3abc8268fbd20ae414c7778f11006a053c1fa94a2a14b4f5485254ada59e086c30a8736a7ab090ca7390baa14b093c12b90a49efb3db43758f7c908b127442286eb27a9419682486eb20c94fe6b70838121c53ce601c861907ea542a3f9c1cb1e711dd63ba87f327f1528e3ef80890fd6577aa4dd1b311f23f1a7ecc04d00963f6263bcc7718e9444e854825122255256408820a9ddf0124777508380a6096c0424f99867a3ac27c4c49d23660fe41f595cb2105006e00d82ed05de40ea7c0cf891f3209447c04f89849e095c7c45491916a3dbc1758f6aa9133fb40e38f3ea8ef5b04b2b4ef383923bca810c0eb1c493f8e81081cf1fc5519e0e881d31f5d519608195bc9d573aac80e483d907a1faaa2dc07103923bc2a2cc5d121f120f641e83aca8931a54139937a8a8f18642a34eef808e3bbaa23c6e12e9950fe01b955292d34e2c4b44fb583923ed27dfc15502a6052c7df543587e20ea274ec04f1d393bb677281cb03923bb274cc37b1d314fee3a583470f153a3e74780dd01ca3b22747ceaf01c2413a020c0411e213a2e7458f1101aa3aba744ce8f1d124feaa15cd1b1e313a2607080db1d114fee75b80d51e313a3e06e80e501ae3a3a9ebc37b1f1543361bd90cca7ab413c82b8fbd07f223e279cc37b1e714f4e0e38f349dd70dec86a4e699ef639a47754f5f82b205347af5339809e03a404250f7807a4ce2798d3d527a63cc2877d3d721de43da9ebc5d10b9a43c2773c1cb03923b9a185c40506152536094894d0ff93a2e06e80d71d154dc67729338a65310bc94241e183c2078c04253218566286296ec2b314390c2e07a830a8d47162446c45d78bae136a348c6910d46118a91bd2af0e764f5a509c2b314252bae5758a10a2b71b7cb8b46238c461b2a726c1531c992c5613b92dd05492b863738ae1162a2ba28aac0d91e31452e3658976a1af0fac8a54f6580aa0ff40424f638ba24ca277bcef70b9e17448ad4ef7a2aa17348a84ea5850602ca743c0471ded3a061418e569cf7036406f8e889ce7071c8034e69838e3d9272ec1c71d4939360ab814b1f9138c60a6815b1ec523be15988ee86170c2caf14dbd8c2a1a3c399937b062d368638b81429b2f03bc9de4d83821e050a6b0c717028134f607a84da9337149c0a348459efa23e47e746998d865ffa334c74923090e9691b9370800f054cae38d970ffa001c42283a4877f368434c86690f2a1e442e48e731b0603942e885cf1cf63a04200816b033235840d78dbd0b4e155c69e87830f0e10bc28d8e871c62266c1df815927f61faa6d0c6991b4239cc2e887871cf536867188da10d32054c01b86690b9239cc07285d10b9e39ec74084011c9a06cc0cf8d3d1b7a39743f585570f06059474383bf27f539766a090d72c3239726d0c6990cd239cc2e885cf1cf63a0428d8da11cd239361c08e4c9cd3067c0e08dbc8d334c846ec4669a8561a8c34c849126421e543c987230f2217246ec8e731cd2173c0728e8128621e1c71881590f06193c74382570b4e10bc6b086691c0b1b9c3e34d61806e00d46c181af1a7919a61f5804d0fba497c420846b0cd2358431f95951c0950ae9908dd91ce6174473d5321a64239cc3c986990d221e442e4942b285250d473d842f0b963a040c981a5035206ac6de8d831a7a393408180e1011602b43f587fb2aee38c43c287c727c61c3aa15d42b0f2a1a8c34887912c3a3a02a15c7950d461a443c885a703521182a14c16f2c054c86a1585c9248a1e442e487930f8e50a4a15872d0e4625f435186990d2250c4387852d0cde49ac8eb9321286b1e543c885c918aa169c74054318f261a6434887910f8e50b63c1870ea85350a4a15c72d0e4605840b78530a8531a8c34c84970b9257caa11c68f0d3e1182a0ed06320aa0dfc83850c38e960c0c39b462f8c5e0ef2860d0c121a2093485450c1849e094c85050bba18242ec12a8247218542ee86090bb04964352860c24904ae094c8605401866602ea9fdc2572e654fae06e804d0c51481e16c9206a22b434c88686eb2229406e1708ddc9dff00bc1ca4ee583a207140e78eee807b004401e81c11dfd) (q (ReplayFast.packedGroup 6 0x1db43c3899f047e1e0c8c986e705921604bbc9515260a3a940cf94771ee93a968c985810cbe60143c187870d1a545498286e72ef2514c164876d0f263a9451f90ab1f9d3a9620397432db24d0ca0f89f32a5e5c3c99e40738d2a01ca6d0d65926c12d96b2c9550947f3a944224a2d88ce00a42118b648b0316048c986e70ef25de432f98050d2e28b451f8da127e622c26d0c6e723265de42c0865f300a1de45168a3f0dc64caca364a3fa85206a4a364a2db00a1a5c34d868d0dce464cbbc944b08ba4fcca1488b1aa223b922c0c7b71162169c8c986e728a60b243c197790cbe601434d858109de28b467381a92d264dc2516c7790f06197cc02868d0f6e22c42d3869b0b0213b4b6c91850dc6624c76d91930dce514c16487872ef21e4c51681ab06e228fc87b4a2d862208744a08f851416436c87a90e51d924aa484f48b1a3261b9ca2982c90f6e1e1c3c197790cbe48f4a8a95268cbf1b9c2f391932ef2197c77588b113be06640ca846691633bac2f38da10bce28b43c187871dd6464ca2686e728a60b24bbc9893101622c47b8480b862235ec8dc907d26fa0b5440548b18bce464c37394530592197ca2693052b8a28b4a4282e50f621ecc3c187870ef21edc7758f5f2ef2624c3c9835f0336119ca30839b2cb2101c99b88b1054e383cba28737272e08fc16a930b21764b6c74894e108c61aaca2d86e725b928b62f387b70cbe1e0c3c38eab2326513498286e728a60b24bbc8f7106e257147c486eb28b628b41b990649dd7179c8c9865f289a1b9ca2982c90f6e1de43c387832ef2624c3d887931d623bac0b589df02121464b4f952724de15d48834eeb8bce464ca2686e728a60b243c397791ee2179c8c9865f289a1b9cbbc945305921ecc3c187870f6e3ac47ff819b1d1e57147558371290a4c1483a97452c0a211477586eb28b541d698d8ae09d6315a42d34eab830a16fa32fc5e70ef21e1c3c186e723265de43d987b10f26197c953816b13be155c998933b11fe474c7558143287258c49cc81ad0362119a755c16b0aae0ecc8c986e728a60b24bbc8eab2a0606947b84eaba90a1b9c8c9977913be4cec0b5855707660f9ca298519085e0b24a8181af034a06c42ce8e8f2ab20c4c99690bb1efa3e243758eb11d8e3b3c83a86291d553ac65168eb1209a4aa481b5559a3a60c0c10b95558e6e549601784f0aa0752144ef91930dce514c164977908ce528c05b81a1035a4f740668ee4a7bb0a8cb4c9524a67755440d79422a54f197c2f392a71b4316742df4a3f82ca1e1c3c18a3f1b7a368296dce8f131e4b6a953c5e70f621de4a8a98930f2606dc2df93f324de4f7247ac4230149197e2f391930dce514c16487b30cbe05ac2ab933116a6597c77280cf0196009495394852d3d197e2f391930dce514c16487b70ef21e1c3c187b30f2623d406780cb0052009c01282772db257b4ad882a32e8a197cb1e823d0d96521499d48f58bce1e0c3c387790f6e5454c499453232655540b295b12a06009408896591b7a02ec50188f4aaab179ca8a8ee4aaa71bac7e74e739ce63c82aa8c68f0d3e1172aa6c37920953efe347869f08c90c4618891b8945b3efc8394311945a0c428d4c6a1235146be37591529cff1ccc3988e7ea0af462c8dc4fd9820e5f027c4d1311dd63f6482b4f75a1765af47af8f751d4a42247c49071006e0bb48d75525a65a0c4a84dd09d05e20bb484d53ddabba3b92758ceb31d5e0dfc75852db9f1246be7ba91b300924b6a883c1830ae64f7439b508798aa549283acecf20ea441a83ed44d037d41d61fc91ae9d0f012474348459eea421c42284fd20fa41343759074aa87101cb52553985aa0c5aa9bd0bb1efa1f7a753c03b006a3a9aa9ac1311f6d54c62038391261554beb36948c9b0705946c1552b8b72549a779d45b03960e147795371a6e20042a94d5691dc9549e62a85a72a4b3e4c843532b880e155c0b290f6a0674cac81986eb2a3b3f9c0e09024aa2b464ca2650d5ab863fb62408ee49da73fb4769909b04a2435287bc0cf1dc9421e87b9086aa230594a81550baa16543634b9804aa171e4c39b834f2d366012a83c2691d3940567e581cf20294fe60e281c91f754176a8a93869f3b3e7482e4c9584b64cb263ad7cb192a5f2c2508c74a20f4fe4883838321a9540e3c9814126ba1d8ca394fbfa0961bac8354f5f9ebe3efaa7ec37906f64152a7dc269257553d613682a303de086aa73d4e72e8953ce5118c3b0792295a96ec6eb25b248dc96e509da13a43241778f8ca54f009c04e92a6957f2afc2538ac694170acc50554e78a26209aa6acbd509462eaaa56d4ad2bc227caa5bcb3509462cea910ca1b26421a8c96c51319f3a52da87fc3f507de44c2866d7410de13e761bd837721fd3e4e1be92209ee352dc7b5c37d2199006e00d8f6b1ede0bac7b84f859f0a3e4c7ce82ef2159442e177910aa9a7076c50d53d786fa4f5a4a4cf6d129241227c2cf9305da0bac7c254c7a09e071480f50a78e7e618a7c9d0a71f260bc487f4f29809a012c0238f28a7df4fbc130933d0e6d52d601394b49d3700dc01d80351d35265e18e87370d42265aa48c25d063a4cb2747ce8f29213a1e0268e869f7f3efc7ad814f1edd3ebe0e281c91f5d530602680491ff12f263738b5109462f22a5fc1cb1ead3bae1be8eeaa937) (ReplayFast.packedGroup 6 0x163458b503786de1f1a7c8d1151daa0de47c84ee38dca5e94b1c4ed59daa454c7718433227d3b5e76b9037049e4122869c29d2369432eaec892723214316a7e90d306fa418a742ce711c3a1bac742502b836e05bc30095f29f2f3e5c8154ed5a18a3b542188edea18b10d421b9138a063570499e832ca04b409407280e321e5409682a80e72111401e7b681032011285e1598a169f2343b4869902521f63e4487581550fdd3d6607c81a724153d3e7a78f350dd63d62800c0e501ae3d3a7f3cfe720021bac8034fa1a1c244bc37591249f2f408c375903092cf4bec4b34f879f423e5c1758f86a177054c7cb50b58d5a1acc50e50ab862208724b3c41d2896259c2334fe98b02424a7abcf5703a240c226ac44f09a93b2e87e8fe91d953a2e357914930c539ee73d8e8aa13f105c476509d8be2134284dd51d20a9421e20584669fd3437c85092a921d12a5e50e865b152d0c0e1818265284d3dfe7bf909c9fa70a247e98fe8a0fb4e4431686a89a37346c7a650758b2a161c5884ae9962e2c342c78ae8a0cb15cca5344a9894612a4be8501980f60d2a801c39109e13ff6a56930a847307cc11c4fa78842400a7c5c41d2c713dfe84d8f8b05d63dfa6c3c71d0e661cc47fe4137826e361a73dc0e31cf53dd61b881b89dd71b9c7754f098d1a5f3277cc24921893bce7678fb303a63c22767c1d1039e3be2548c5871521122624491ca9d934fcc0db4ea78e8e0dbc2814aeba16a442c7d34a1b8dce286c990858715d53a967f29023039a3cca502c69b0cf303cc4bb4131aa6a04c450292b28caf19cc0424581a05e070480242ff8392072c77a423f89160a5c32b423d85fe4cf2020c04102d63b24020965f02d61604373823f0212065c097823d0f7a05ac37085573112109c33c423d8e963dd437085b90b661ec42ab989328a61e1c9988401059208f4c0980a3092908f63a586e123a208f4352423f8f6e01040b585810dc208fc75284850cf305ac37087930f7a1db43bc85573126622434f84250852474c281918b27b508fe7ba87b70082597c0b585810dc21e4c37385b90b661ec44ef878303ca155ca29878707ce4cc420082c90ef219e42d381af036210bc20e970726763a3c7538073092a140ca4293dd047e03240438f891d8e54dc3f580ad1d9d19e63739453059205ac2ab84013126277cb2f8ef3083a119c33c933b294612540d685032ad252149ee4ef38dce514c164816b03ca421a51fcfcf2d7a0acc1c2947b212522c61c090d2904f53ac0518496808301042c0880b8dc2601204ac58923f901062c086e10f2614e437385b90b661ec445895b90f6e3dd4c4994530f061e1ca2682c90ef2025424e847508f2120420584db1016160c0cf844b08a25c1c188821d00826304a23404182ea06040be91ed29ca00c41cc84dd0082516c50d932125de174a020c6e70036010496c8a1b264248fc558480b8b02025424085b30ef23dd4373945305921edc45895b90f6216e437087931016209c15394f10d42511a413c6e7059251343c388270d1e5964905819b3181209e24e87931c1e511cbc586ab06be209a405c6e70b0216cc3c1809508163dd426d848128a60b24a268787312622c4adc86e123da28fc405907d29ca085484f91551416010251fc581012a12047ba86e70b66514c16486e123da1edc45895b931264a1c23a849d289a16e43c9835f06a21aa43558827a13e419204ac5810b661de47ba86e728a60b243db87870f06624c45895b90f6216e43708793012a3ac40ce88270916026c9929745047a062c70796592845209e2c085b311623dd43739453059251343c387832b723bcc80c40958b0216cc3bc8f750dce514c16487870f06624c45895b90f6216e4370879320ea0254245809b264a5d1411e818b16ca383a11ec793250e05f49e38275054608f49969554812b107437382c90b6651343c387830f6216e4370879320ba1254707840108be02540cd818b101647b441394ef147e427ea69945aa0eb16042d98f750dce514c164944d0f6e1e1c3c1952aa0cb1b9c91080409ed73f2c0e98f1c916316042d98f75289a43542c085b30ef23dd43739453059251343db87870f6216e43c988b10b4e10747b595dd0d1e5964c2398c09ed716042d98f750dce514c164944d0f0e1e0c7b550199ee201041bc9064916316042d987791eea1b9ca2982c9289a1e1c3c187b10f2606dc4588ce71ed62d94aee4f6b9f123ebc9fc86eb1ed53e267c48f9d9f8e073c8084f89a3663e1437581cf20313e160e79008916316042d98f75289a1de482e88b09eeb1ef48c94f0386f6432a775ca1b25b216249904ec988163aae2fe85569d4b17cc2ab9889084e10742d3499f883a1b2423145818f7a1602413c6c70c665c1c9c884488cbf3c0c00845818b02597ca2991930b021e1c3c186e72ef20b2432f8827031a065c9828ea4904f514c8c9858102d61db43c186e72ef20b2432f87b50dc6033c0f293708b03209c2c0876d0dce464cbbc94533126197c3da868d0d36267c0b28085080e5d824cfc6e723265de42c088270eda197c3da899f0f0e1e0ca2982c9260a3aac0cd8ea49d57464c2c0865f0eda1ed43739779104e267c982878728a61a6c34687830592118c0cf8ea59f3a554c739499f8d361a340c7942908c1209e2c095b90cbe209cc0286e328a6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x28e05081ad01421b9c3bc875b23fa47743e3879311fe0c3c1808f090a2a1ed2050c0a1033611143c180a323aa193c22f8c5522b9117e373864f0f8e57e43c180a1034e111405193f308be14449b8445f888a2d94373864f0f8e50c43bc85510f06028c05081a708be4a8473d8f748c9f028c05084450c9e143c41380a1034e193c2888783088a028c22f464f81460284222864f0a361a44413c49301d231ec67346918c9e1e0c050844501461de49f98e850f6e50c42a8875b28e639eca0c865f85422b7a327c0a1034e028c3c184450aab40cc7c4445fa7e64dc2136d3f30483145c77240a3888a145c050819b0f06069c0518f8927f21bac7d740a3834e3dc2050c75b0142139c05182410af25894b3685550af606141b842418146028437385b70f8d028e22280a303221edc4ff80a122fe117c92589411ee1028e3a380a109ce1e54222875b0aa215fc918857b0d4e1a6c216842b0b6e144c4ff87832306193c0db81e52bea234403d931b15bd028637380a109060db405140fd929639fa051c0a1088a50c437387790f06117c3ad80a318aa1f1c1b8953b0b761b8407e94bd205503f6249910b092e01548ca40a38f06028422294310ef2117c3ad80a301fa0644120809b03163a1470742418eb6209c24986e50a36286c7e740fd8f6e27fc2a88783275250c43ad902b036e124c88581e507aa01ec56f86e51296489c98d40a386de1edc0508469088a50c43bc878308be1d6c2a785050a26145c07e8191014652347478f5f076a3a6c76988450482604c07f8e0f000254ecaab952d0f9e212c4798d7909fa5fc2120d63915bd03f628987b720563b8c56f40a1888a1e0c22f80a106da31548ae844508be02843c1836d18aa54ec37387c728621de43ad850d0a2e1ecc28a90f7069a40ac1538eeb1d49028622294310dce1de42a8878308be1d6c2a7826d18aa1f1c1b8953b2542197c0c894b51c1e062c00e809b014203f404282411f9e46bc73942418a1a144c3d993971aee5d1415382408cbf40ac0db8f9703ca457403d953b0a1a144c3d98d772e8a4c6c5708ece84db1114a1887790aa21e0c22f875b0a9e1edc3d489ff0b860dbc32f8191296a5234b3f821b0d221444087818b013603f40428e85283209b2348d4b5291a0ed474785c313fe2114348809b0316411c70785370c220f7a348c1cb1e9d197e3db85c3286215443c1875b0a9e40ac0db81e500f6197c28d8f91236e0ef4c01903123dd197e2e189411fcd117e22286e708be5cdcbc78d8e88bf1114a25854f0cbe57d4348841d08be125273dd4ab30051a4673d84450d22512c5b285510dce1de43e38eef0a2e458cc014eef9cf61b9c3e3844528961d6c3da8e7b1dde1d6c9e3865f0ef215443c181e500f60644afa84450a9e3d5a777ce7b0dce1f1c3bc85510f06197c0f28069088a119c348854f145a2d943ad837125423bbc8e586c708b6507c27593969ddf1b9c3bc8e7b0f8e11145b28371254215443c1865f03ca01ec0c895f50a9e1d6c28685131aee3bba7f3cfe71e9e07348164f578a263bbe86a8eeb24163a92775ceeb1f2e3d5c3758ece9cf7111423394610a9e28b4a2587b70e8e1b241b7836d0f06118c20f930b2b825a0c56f4d8f8d921f1a32fc4450d22153c516944b16ca1b9c32f81b7147f1d6c3bc87c71c1e062c1a785153009197e222875b0e8e1b24231836d014606da23fc08523164a32222c54f0dce11fca2a8445090757e43e344458f061b9c2a7847f28aa34f43bc95092e0e02dc22a819b088a03d43c8836f06da1edc0198d8f0aa2522c51f84830cbe154495344838906496497e916f21a653d251fc5512916145c7f6447f8aa2522c373847f2cb23efc268917f147e34a662a89c8947f11fc2a8948b0dce153c34796590bae3efc077807b0d2e1a7c30786150f060dbc10a91131a5251e428d8a3e9a531544a4596590f06183c8898517147f183c308950525b6076c6948ddf18ee58fc54b447f8dce11fc3e38a3f2bf2134251fc6e708fe1f1c3c98551291606dc3bc875b2f1e39ec1a790f70a2a57e42889155147d39ee2a8948b036e1b9c3bc875b08fe1f1c3c98e0f2f1e062c04d8371254228fc37387790f8e0dc4950875b0f26383c0c580a1013652343c1854f0a1a1ecc9cb82a7261640dc73d945b1ddd40de9058d4b06fa418223fc551291606dc37387790f061d6c3c887a906de0db43db903709a245fc23f974ca06f1544a4581b70eb61e4437392b322fe40dcb7594450a264cf48f792dd2f7e2b7a96eca53187a2d0445e8a58a5b70acc1c281db152e5222959c75b0aa2522c2a786e7014652d4a46974d08ca4c2c10a944508ff11fc86252a780a2600c2889182a5431e4c2a898030a2235da910c50d22ee170a905cb0d15fe2c0c2c48afca06f45fca6584d09e9301340238f489ffb4a7c7fe430f880e54643c1877911fe0c3c18090372a6239628fec7910eb63a9c8eed6591f7d286e50d915c8427084c1b851cbad5e53bc2748536a36b26344c889d50b1a26ca8d9d3432c0a14da8c2c34d0d5145768a990fb0dd6457200cc40700313bbe8e38eeea2ab03bcbbc51158ca20f7a885c4932542441e34f8697092d3b4e9ea8ed2a1ef1e5c9c250f58336175a875c58519f14356150933f263647848ee8f09005e4c2a586cb0d0b0a164c5884b0d961a) (q (ReplayFast.packedGroup 6 0x4a5c3c384290c4e31547418e6f316e31d476385bb303e4c7428d8d3931ca10cc5ce4429833e5df42d341f5807a1b9c20594f72bf20286019803f807e00f437382c106da1e443ad87471d4e1eac3d481f50dca45fc05095b52ea65d3420e96de814300fc3d581f522fe00f437382c10dca1ea43c8875b1d4e1d1c1b680a1092e144c24a8f8b2ea65d3421496c5036d125e01e803f0dce1e0c0fa93a905821b943c8875b0e8e0284249910b092e015428783d50d4e10a48c1901a83eb1b9c01e803f0f521e4416081f5094b03b496395b483eb1b9c01e915f248a07d2187cff908c507d601e803f0f6e1e1c3d487ab0f221d6c75380a103ea145c2e1829903365cdc25087f328550a662e181b72442281465441f5807e1eac05086e7007a1edc4ff87870f061ea43c8875b1d4e1d1c2a782c106de0db41878f5f094a066ca978e0f1d1220cc8d98ca71d364b7c0fa974d0dbe0a647f38e732d7a0f7c7948e8504ae39a491287fd09423d8c89c41f583ea5baa419c4831e625d32252c011061f00fc3d580a1007a1edc4ff87870f061e443ad8ea70e8e153c1b7836d0a221c5c9f7873723de07d41878f5709424294844430f861e08a495b94b68453072c114430fa1120dec886403f807e57e4702426d88460332120c0ed24664c1c8fb9507210600a4be383df06e23bbc464403f8dce00fc27387790f8e1d842db8d6b2a163d6495c8370807f00fc01e975301421b9c2d38c55094a145c28985c30f261de43c387830a2a5d14160824101da4c1c9f98f4f060206da120d0331282346a01fc6e7007e0904bc787c6848300fc01e975301421b9c75187c70f261b8c120830f094a09b40db44a59d461b9c3e383eb8dc66012187c6e70a9e1f1c3c980a1033628b451f4241835a0c3c233403f885e00f415686e706be14e42c181ab033e06c40d9859d0f8e1e1c3c187930ec2153c2a88ea30dc609040769599052e48cc9638e9d29ce1ed4a7680872b6a368412185170a261164363832b17560fac4198ba306563df47af86d1094a1f6c01f87e9015a2f541d7873f11be235c9f6882324262a5c14594e3040a1a2465e917519c920cea6a9335075d00fe7af87dd0fb620cc3f487f9015a3e6474c803f2e0a3a7a5d5c32b174e3f4c5ea8bcb175652ec5dc4ba78d9e2e9a120c6e70f8e1b8c3b082410f6940ce3718e6104ea406e64a82aa9d47510401e44a19d4612842518c5085e71c843a582f29ff3107cb714feda2fa169a7acc4e72efd3cc634d868d2ecd3c3635791fb075d120e27384212efd08a60e28f0c81431b9c01e840b29ee03eca2b841d0142457c84184830d921d1c3c885a506da0dbc16098db2d163cc4a76875b0f061b94155832b00da08a48f78277208e1cdc94f82e3077204547ac8ee49fcf424c80281c71ea93f4e3579149075d120e373803d0816515ca7b841d0a2e146c05087910d920b04798919081431b9c01e840b090653da01ec6e7014200f434787310d3e59643d587c71fa63e5c2db977e9fa702840cf80a10dce1eac3e3803d2cb21c94398873303623f4c08c88f50b7625f429b4fd3807a1b9c05086970f561f1c39285170f693e5ec2385a691eb102c35084d911ea4fc27c4c0691b0d14de39287310e661c749a685a70e4a1a7c398872b0d1e14dc0d881b3308e2bd46c34ea3894e1282546d34f0f451a46a33869088870e2c1f483c6807b1e0c2214011807a2a340084555a72e4cf2246c04d0919010e02185a6888702840d58f970f26110c05081b3033e06c43bc87870f5615442aa85111cf64a841b845559ebe155428985b71f12169c7d793f9039210bc37582551ff23a8c7d994c11fa53f76bc992149fa70fbc3144443814206ac7cb95f91f2e02840cf86e70ef24274a22915508a2110c7e992a11dc93f4ea73877901421e4c0cf87870f5615441b8985f2eba08ec4a298031dc93e5e05087ab1c093e4624091549eeb139c8bb4f6389fa3f4a7abc19b291a5b8a47ad15528aa23d42684f4fa7e6032c0db80252d3d3cb69378c54800703840014d318e6a34c2790d6bf20e125a60a98968807b05d401e4ef18d6a48da777c2d920353bae0ad8f629da7162c8c449cb939645f22b0c7450ac111c63aa84709d9f09149ff4dbf86d236fa763d05d220d3a9634b91a89d0b0fe487f4e618ec64f1a718c1531c61377612296409b1f107cbca4d798dae5fb26b2c26323e9225e2fe889694071ccc5014c7b9ad649725dfc04f25110f0e06a83c293a74be44e94a1bb0fa15f247fc74d177d14ae015852a91e71cd46b24125806e0492314c0dd0c5121163ca920e904f1e5490145798d4e466a250cc99094231f20fac4e70f2a15e48d1966d0d3636a40fa91151bb91bf6268945523b91a4677881cf1e09193e7968fdc80e301c477881c91e21117ec1b909281431e1c050444580e23cca051d4bf1e41028605081a3032e1b9c22287c70146139c2db857a81471b9c05081a3088a1f1c05194310ef21e0c0cb81ad061e119c62a953b11fe0c0495085151fd1111605080a328621d6c753800100761edc0d696590f06555c0cb92310e621844309854f0a0a55ec747836f23be3b4c763844508d240cc289952d0f9e212c4798e612a4249ecb5144458b861bf2051c0a10eb6153c37381a3014634f426d84d100d203bc24181970f223a9c7fd8107026d) (ReplayFast.packedGroup 6 0x17441c191530e1a43ea512ccf519da341467a8a249a0b342467accf50b822e7267ad8e106ca164c2c48a78994314ec2794c4186c22aaa61fc5c122b12eae83685cb20d52e7683885cd22512bb633d8d1a95cf17048954a258b1a3312501cf1f03a63f32419c6f5106527360008f391a9237a24e2cc85093e328a4dac255049a091c84c499985de0a0c512497d9a963e4c8304963800210dc2188d3491eb03bc4e648c9a00a5c6481748338e021aa23f9c0f528011de60e881d31f6d1bf683a8ae70b122bb22eec5dd2029189e0e481cb1df917760e481c51f6d17566bc8ce709371b5c24d453781c603747664515a7aa3bb2289c40b2c25140e2039086891b00041fa83e91cd5084e4c889c50746258a021c21300860ae63db80328427084c02182598f7600ca109c043042609645ce803284b3084c0218259106600ca12cc213008600f429c851304b216ec50185d51331096634b916310750906889823d9c3a0e14717421380861a7c10980330b6e3d62109c03d186a153c02195190d3e1a3c10987c72ea6090428b85bb29ee08f4c238c5503b63752120d50d0085084e2a780432a321a7c395868f0eb600f462382130a2e16ec11e86fd308e31540ed8dd5289a069c0d195f503223e2211ec69f0e621ccc34781b1033e3e5c08c88f4842700f460983710a9e010ca8c87830f0e084c11e944d034601ec6de423d9392164c62242138a720d7c01e8c1300861e1c3c1875b0e6225f41b880010076153ca8c869f0e661a3c2a88583036206ac0cf85a703663e5c29b8dbd062e633c518842f093a0ae4121944504b20fd466b8469188a4f9447085350bba204c0ee8629091a34ca021c0430f7e0902021c54f0426010c28182410f7614543ad84e71b0a1e54a40823d198a342454e8b7718fa24a467f423d922a098411e4515808630e2120c503008600f412088331a0d140e281836d0086145431387bb1989189e28a87bb0086145429c835f19da342474e8a9d09c2163439e8c99261a237443484ff073618c467f83a318fa1b0c25c841d1f2e1a6228ac7f30a07010c12087bb1871135e027805509250a6611a80308483189c021c04306da135a021c75b09ae09042738d850f2e084ca40818500865d4c4da85b70a2a32a434982990ef2140a28ac24109ae26d446487970426159c3bc86f70e06461428a49b589ae06143ad962521b21de4b75424191921eec46482130e1a26d44ff84d70ef232841b487970e065d4c2a8854f0a7230fc5d582411882145416f8ce985c20d349214c41987e2eac62042418b8609047f349b589ae1de465088c904265d4c1b485510eb6153c4da819f19d2170c120801099d31e5cb08922d069a410a650c7970aa2144473d4c979eaa070c8174c4183b6424a61fccd3187e32ea464c4d706da135c3f9c79704261d6c01e87c705824e4c63887790f061e1c28685172bca140c28a90f729ce40cc9f988cf2055135e3f987bb0fe61edc01e835f09ae304a3f9c7f30f7e23241b8864d1725232629c8c1706be2eac620455585760af4042421384261eec464855504260db45cec03d198220cc674835f1a0a1cf42c687a111ae484c94a95f9192d232610987bb0aaa189e01e8c348aab15541b682130f761554109803d06be14e44198627199e32dc2c492e11122220c90e868090671d6c27385b70ef2542a313c213007a14e4afc85d583b6175467a8593269e38122ead23f25fe32822aac2130f6e084c01e85550f76304a2aac2130f760d7c29c8627007a311226bc5390c4e3112109c8330f7e084c26b8555198a0d7ca40804319a631844648c8c8aab084c60b44978d76165424f88d8842720cc3df875b09ae139c2ea8d85173a010c109883306be342464c8c7d16ee1cf424b86bb0f4a237c42a8555153a24a467f8b190d825d922aacc7d2a861554318849d1b9a33fa5cec4d72902175661c821389ae20cc109804303b60d7c29c8b9d190e32945558591093e1afc2ea889310aa61ec8fc8e9b1a21084e26b948109ae139c3ca88330eb60d7c29c81db1d32010c5ce82128aab1a4c34d942c842714e46438ca50b22127c2ea889310aa3734688891513e6084c2aa4e999066135c361842103b614e42ce947f0336118c24e8c490b261cf41d28a5889af20cc26b8e989c0b0d7c9d093c528f5135e29c84d7198a32ec7028c3f8b124b845418891243a22ea26bc35f06da14e426b8cf90c4e33b25cec593187d135e29c84e109ae342439e858d1d3a32646d08b9c9d3b163439e84e1251624e444286b510d233fc27f8e9b873618c226bc5391756076c97f923f194a368426b8c869d33305c41987bf06be30e45d585391883310462446818f461a043d04e858e7e2d6a702c36d19a536863c18c749a371b0c33a926b099602e41874ca7a8961c3a63ac6c32ed92eae2c990ea973b31f435d87a511ba21a427f839b074618c467f4a97868e021251fc4e125065d1a516d8a72e8d28161ea8d7891931aec2ca849f03b62362419c7c706da1fce01e8c468a27345c2898cd08c4f164c62045139a0e602c67b450f8d6a24e2241c5b70905125e2cb859318f9010e021917e847b24543a48631047a4d12214c58519e902862c48cb6807b00f43db80a083eb420c155403f8c325f2201ec03d007e62fc0fa869f0d1e00041cd98471c0a183c30886e70a9e))) (q (ReplayFast.packedGroup 6 0x2d8a250c25d23c11116250844496ab01340238f36956f0fdc2a44a0b94162ada5a8cb5516a13ee61ff84d8979344a42838ff496ab17245e48b549f6f01ec9554fb582ae3d82439c87329e1201e12388068d73081435c82908b47129c2d14fb385661acc7ced0cd0bb13e6e89285d120e13e6630c866687671d2433b83b29f27013c02a849a8ecf030c65d42998ece1914ae483d7053118e63a486389f1722ec6558a5c9f131b7cb8f4f6b818632323e1c7c331790f4e36e83d30ce25c7a089c1132d1119ce11686732d553d9e0b194749ec70bdc64e4f5fad3a0cd27abc42d0856178c0184f5584b65a2a236c6b108d93d46957879f0d7a2872742c73d1d093d3e3ac8749292d0afe13a82be9163507445891051e9b0e148704d9f9b3e36ea79cce311c9a3dda798d15f05820dc466f885a885300041cd9422814302842c984289e5309ec0524f1da26615fa78ad0611ef20bbc81f4acb9596522a08bc11720c90bee85582fb04392a7e4918a9e9e274994565901909b53c2e13182149dff020403c84d89dfb1c349de4efbad16636c77bc2690f1539ae7ad81cf1ecd333e7358f9c8143028466747798ef23c2c0e78efc9dd33ba40e88f669ddf0dd41bb90529c3b387480981cf1f9118e677f86389dc309948554ecd98ea35e49fe97509d333a647894ebf880a4d0a75cc4052d493ade02881631fee051275ad2cb0e0a1be4a044ead9cea4b8a753c6930d361c3a6e6c0932ad208c4018499d81f246623bfc77f1b9925764ae899d12ba16444b544918922591c2494ca78d86329a53bc75d1a1514f629f853d14ed3a8e20492d292bb164c2ca895c9d3f1ea438187c697732ee4c274d9f8382367a74ec2e90052583a458c38311611dfe0e281c91f711dce3bf87730e6d3a6e34a869d0e1d2d9e5b0853b16cd3a660e8900a9d2701340238f1695cf2b9caa690589d0f1dbc3bd81632bdd39ae0e281c91f653976b7a810b29b538be24780ed0e06122270ec1c51f6937a675e8e5d1d252a666f498728c4f189c7b54a6f94c629bc54c4de9a22e13d427b8f9a9b7b36f47a84dcda02e073c7e647238e461cbc1974dbd9e9a174478e4a91afa62a446784b5d9d5a2d7475f471b8e361c8c3c54d4b8b96173475b4d49a1de4e6c82785cb20a127163bb876b0e6d128625089c49a7b08dc1954d1b87de4502459c08f011a22ca685c74b291d33d676e8eb90b9e3b82619cef7211642542e5909097830b6c1984bb98392072c77d4bab9ea2072c8464b9d9a165f9c6694b5d8c7e3ad2512cbc10a762ee2491c73d0e761cfc5ae485fa87a515a3bac40507fe0e62106c20d06250dae3548099309908e612e8238814700cc051877510be30e43df87af0d923d4c6768d07198a33fc63e8a9d05660e8c2c5892306d605d4b5a8d9b110e2154503c27f0dd1248e54e8cff16ee0d84512485fa4ae30e43bac0a312462e743ba87af0d921a54349868d1ea61e442e08a1b0cfa217c67a836b259a06043f98c33140e2eac8494a078b9a281c1c09346819b12e40664a078b9a0e0c87d467d940e19f267ac927302130ce847915907060e0450390f931b6443a5d5d07b27d23af242fcacb10be06ec0df817d025d217e3f98d3d004a217a5ced25712452a5e7e5907f0a0e4232512c20521be4b7c857417f975605fa50dcb9d2255248e0518c250f5e1b240ed8c1717f214ec2c8908c91a70b441a093990eba5eba42fc07d010204bc7ff47758f7e028a222c4a11a0d028e3e38a2524ae028a098c2733041028e61c8a2524ae028a074c349152d028e07480a319ea44aa051c0e9014604c40bfd12720de1744891413181d2028c51285c503b6109ca89813102fe06ec0dc8ce7025a286a0bfc1db0f2a05fc2b987750ede61d4b7a8d4b237e339c1ba84448eeb0dcc830467d9a92424a098c6c32e6e108422e86d70cfa06e4413965f2ad204c233ec6d7016e1b0c210879502fe065433e845b18ea53bc4dd8494814703a451287950e1a1c1c2e284690972131423c8481046a3ffc7a4965f0c4e028c222908d1f963c7475d825507f605443ba40e9944a495c0748a0701d22e740ed870d06ea41521e1c4cb098e021211ac6f51a3503a651287950b8a11a436b80e917561c0425c84bf098a11e42408d0517561c3438387951ffe06ecb2f81090ae63a1cb7a823520da3f0483990691e2a3acc8e3815107f6141c1e1885f20cd08d62e6910081d3076c2e28a2501d25b2c6de96cb016e1a6425c86c30dae109c3ca817f032a08d433e8c7508b6502461942358ae65b2c0bf869909721b0c36b84270f2a248c3849409092a61fc46991b122e64584ae99291046a3ff2491cc750f0a2b9a074c5c5144a03a40dd81b919ce597c77240e983b6109c3ca857302fe37346f48923237e3ffc0df8a7f01d20b141ba807092471b5c0ca96f512461c0c38494090d525c6c24a83132c0a07bc702c26126f5248e49185cb2261248e8428eb9124610d42c98bea9bd31c3425f84c51ffe04b4042834715cd373651197d506c22cfa491d0851d72248c8284bab975617342e791209b7b06e4902965f2a5119f63c2867d0cea0c423cdc2510f35352e3ca817f2b9a06fa6a4d1530ba24562573c37506e64122503cae7140e423a573c5cd0b9e453a512ca2515ce28942e083772125346e3808d0581ea25da67ad1592126) (q (ReplayFast.packedGroup 6 0x4399860f01821e14835919d015e374c6b48ddb1b9626c46e040af815e1c74060800b0e4a1efc77d958e81831eac057c00b211a02bc0da84530b4e1ccc38e87310e4a4d34005908d062902be00589e3015d02ce3868efa815f06cc0058dff211a00043c280c10fea10bc0578dd31b4a42146ed8d2307e657ec32a9722815f10bc05980011b0239e46dd80af1a7502ce21787850d421ccc308861506ba0dc41728341060a53a494c82a9000200ec6fe8e3f0fb61fa40ef80b30c5256ba0efc001073634946408d1d1a66253469f40c19026371406f8d22815f13e40ef4033801637fc8468d2700663ce40db80af0d1e1efc38e874f00020e6c39286970d423bdc6a09771258a030421f8e7f1b4e0a8a060c7250d2e1cc4350872b0e3a3c4c6738343132e0a92057c0f52462204c000803b0736184462a8cb5236a10fc73f81631b4e26fc05780c1026a2bd4282954b2e4e42446db40c1800200ec6fe8e3f279e13d49334033818206d43d580329a83355c00040338016635c0194d279be20002019d08d018206d400086970d421ccc308861506ba0dc41a094e900660a8c3dd97711aad1fd639287310e661c742d3934d062b00cc143c7bb2925030615c800b08a6183c000908d042606cc6b786a10e660d6c07a976f069246744df906a80174234000839b1cda002caa8950f01820464843896318ae096627a84fd1af90466000860f042649bc347819b062a1ebc07f8c5520d239da060c00b246200041cd9551211a1a3c79c8c550f6e319c61c400b80164234000839b0d3e1a3c08c95450ad21e1412c98df1a4e099c0ce84611a6e3ac43db87bf317e4aec7448d590112170c23480c10fea1fa40559285050e5d7a693d5450ad20964c6f80010736183c0ce906b20720e0c889425980020e6c34f868f20fd04660058119033a35041bb80088233067c005c11904ce183c30a800b04b206d4b2e8d270e664674c6f86a106b6288a12cc11904ce1eac7008371068209646ad4d6d8a4e05126adc2c125763a9269bd58b1a45002e08c8267211a1a84399860f0c2a002c1ad8d6f036a59748ce976f1a4f1efc451400b8f0a04647368dff317e06cc6b68d27001504663c286a10e66046469b835b036a356c83598df2a8a42346f0859f0b4a1edc6738df58e561c742e08ff90b85356e08c8d37036a1ccc39890949ab3351c6ac85d11ab534de3c2800107361a84399860f03661eac1ae8371060a444c4e1c1c52b0904663c2811920d635bc350873306b60ae46f041198f0a04646d39547211a37d44e18163135239b46ff86a10e6606cc3d58d411a6e14140a2835d24b50466398873302323a5480d81b4a0d700041cd868f0c2a41aa74ac1b31a820df47d749a9902637440738dc493133a5484549618002183c4b08989074626a2725c73306261a84399835b1446392a84cc0f50175425608c901b8a8604da71fd01b000136ae6b88e2b2a7a36aa6d7c6a10e660d6c8ef8a231b27372c6d781c11b25288e51193df167d002673680011c8638fc69780091ae941ae131937aa0d34a046bf48f9800239f484a8e82801f003c000839b1ca235d46f28d931532094447c4df19ba635a4a9e8da49bc31ccc8ce860f14462cfc60a94f3070642126b7c0011c8635d4a9e8dae9aaf3864c618d6e93ef41a44fb824d1bc1332e6658df090f341ac43c8dd29a8339b40008dd31ba235046b44047809a011c6ab4e6d80020fc41f98e6ca12b13d493c50918386356a846c7bd0065422e1b4928700da01ac1a54e958e4a1ccc95a92869c031a84399835c9a4f1c943958053144e369c6c3400b80020e6caab92990016349a6ffd56f2af135b600088131d2a374c6e88d418012348a005c04b000200ec3ed87dd0fd220741108647001637acb008d249a4f00046938e011bfe00246b64d37800200ec3ed97270fd239b46db8d411a6d421e0008e771cde35fc0048d38a10b00041cd951ea0ff1eac7cb50759b82372c69192a91bb541b66ea8db903823672832c001007654b41f9800f244a21ec93c9065294941ae0ae815b1b8d41a64fb8e089be3374c0a88d889b1b012c0248d8c96fb551c12a824d16fa560c6f8506589f254fa82fc06f00d2136a82ec7691a1614848e645298a5214846c2504f890213427ded2751f794126c26953904f940de2e18f750b893ef62e092110b893e167d78f851f793d7e7af832ea05f1e5c15f87030d5140ae7d38494a01b11d44194fb19f6240347e04fb1839207147d8501b87d20fcc73150198866266280ac6c32e6d404e1fc83f721ad402e132979b04350f861f086a4807b00f40204ffda72247c410e4ff98a4e4e1c4ec4ab787ee498455b4ef984ae3be27cdcf9b02b242ea7cdd06102aa3de2760d46108c63f541ae4e57a25e42c488d8ec11cad1d967cd91288a6314bc298876507bd3f3687385d121c939363cb97549c6338c47264f5b85c20462478cfab11e2456279cc0011afe36e4a9e8e769def596c77b88a288fb03bc23e4e4d9c9a3ce40a88f5a8aa33f342a8915107ea44da7e9c28304113f361fb8fcc92d325a49c58fd284db475c136846100fa0e4a136d74f04da118223ec47d1f713f4e82f815502b23dda7e6c3f107f244f279fc24f04a23cfa32bc6572d5515461f983fb2275153e2a8854f01093f2e33686688caf19c432b4f378186) (ReplayFast.packedGroup 6 0x241400340b19c5238243758e32815f054c0ac8d70802f1e0c003400d8e4a1cac2ab989302ca361a005c787000f00041cd860f0d1e1854309908d0016394c003800d002e02c468980af0f5e5544a87821322c2046a058c73300fe099418996da815f00340cc8006802f00340cb8006801b002c060800d000e002c729908d00020e6c347819f002e543a006c00702ea1c740058e53211a0004399860f0c2a184c00691b92a46557c4958b7116b645841d18b6b16964d245159769273a2dd2006c007001642340cf8e5300020e6c347800d002f344c32e840d00f643d2006c0010736183c73695510232084c843928712c62fc2003c00b1ca602c44a198c1211a002c72980070162344c32e800107361a3c03d840d0bae00340d6800b1ca602c4689826504be090c4a180010e660c5c09280171ba635a46d28dc72a0237046e28dc307e6126415880ae802f394c4a185cd002d04960058e530162250c00389c8801b00041cd80070d1e02c4846800b0cba394c689807b081a175c0d6800c823731546ea8e2d0702391a058c00b1ca649f400598c1211a001c000839b2aa248c400580b102360dbc694411b800e4234a878001073655440db92310c1e184408d40b1800e543c000839b2aa2002c0d68d271a82339c51883850386353a023c047144e335a003c0b1000e002cc6040078362001c00580c1b18202c6005927d1ca502be6e98d691b4a4214058400780161eac05780068163249409240af9ca6344c399928d00671a8439998d4802f38ac1c28e18800f1c74392800b0f56394c846800107361a7c39887330d1e3e5c9a681b308c262ec18b80070e12005c2dc800d1386003e6e8950116a1003600580011a4e0dec6d54007801621e400089a913ee001c69b800d1ba24214001400d80020e6c00795412b0a0034a9984330526385c3fe87ed23c5001e0058d271a8226a47368001073628c41c28d711c5654cc27c8006802f1c243e3400f93ee39b4000839b2a82561400384f9059e6322005d08d0c1e002caa7800f002e065c01981950f0a02bc05898d7070640e200bc033002e06ec005954f002e00041cd83070f0a00cc34f868f08ca48c484691df001e41b462a860f31ae444c3df8137209e367a00bc00f0016553c000839b0c1e06b43c298d7002e3704c6894b11439005e30886150066002c0d686a10e660d6c846800f0d1e1ebc3c280c1068253a409585432a9e4a6417280b131ae48c4000839b026a05c40ef8017087e31541c18e1a83bf00041cd918f1026552c01d8ccb0fb60e0c4088ddf1be628bcad041358002183c1c18ddf1c36386470f861909ea32f2060d08d0016553c3c280b10d1e1ebc51140b18002183c6e58e431c8e379472884f50b9a5632019c00b001e06c40d7954f0f0a183c05798d70181003e005954f02d24234000839b0c1e1a3c30886150c26003c0cb81092db60b941a094e900665544a8787af032a084c937803118aa021c7378def1a72391c7018433016100ce0058199001f002c846800107361a7c307868f0c22003c23080332a1e48c40dd83070237477c8368c5512c61efc57940338f0a00041cd869f0d1e003c230800b2a9e423430781b1015e00cc3db87bf0b3e269408d834702563fec95d80c08237183caa780af23be364c1c1903904ce4aec09b40338016553c0078785036200cc057c0010c1e41d2019c00b036236bc1a0936b06ee364a007c00b2a9e4234000839b0d421ccc307868f0f0a003caa8950f246206b41ad87af18aa37bc74186191861003e0d7800a801b37b42e88dea801700046ff800b006602bc3c2800f1ba635a48428dd51bb60fcc09a811b1b4e2efc6918dc31a8e552c12580d5001904d60008dd307e617946c4813526a6373a007c0af0066002c6ff908d03be06fc3c2906b0016003c133870d1145003e846800b006602bc6ff81df0236179409a8e3f0f0a003c152868f0f5e3782152c6a10e660d520efc2b90336467c409898900020e6c34f868f08ca1e141b880010076184430a82e506920d04a749263253217946c681351c7e1f6c91287f910f6077c152895d1e590a960008e771afe51bc6ce41df8002183c10988f924de419462a8e7682e33a0c2e68e7c815f02bc4f1800a815f1e140578033033a00041cd860f20d6444a057c033001606743078785015e1eac3df906b31b6030681c8383016700043078d2f1bca3a0472840af80161c9438e80b3211a002c019819f0f0a41ac0ce860f2072204c06080af0d3e185430985a71d6245847c9806f00d2134a060c19d0c1e40e440980c1015f10bc1c180ae8183185430985a720be4582057c0011c8635d46978de51ca213e441e4033815e06e401980af0f0a002c6ff80010736183c30a82a50f7e3594c6d80c11ba635a46d290851bb63714c6883f3020646b44c98a1d05621f82060c0010736183c40981df0b9a05c46be8db71cfa37b427e8103231e186406042a5815e1e14918800b211a00041cd861505520a946e98d691b4a376c6ea8dc507e64f2c5be87fd28f6359443082b331a219aa154c7250e3a1c3477b81b6854b00cc05787852462002c6ff908d00020e6c30a86131aca077c4c68c550b9a10bc21f8d7d1b6e39e43f78e7f2816398a0efc81300020e6c3078e771afe36e470d8e8307e613e40818b7d316e03064c997f0815f)))) (q (q (ReplayFast.packedGroup 6 0x17ee0008d848133000404c45f3800256d22f8c0011c1d121e00084868bcb000438b45d7800257320fec00103f916f600094ce8b470004a39454d80024eaa2a1c00128a1144e0008d7689570004a5544a980023432199c00106651296000916e893300047ca448d8002474a230c00123b1114e00086a8887f000439b442987160f1a1c1c3f70a9649fc1444381828e0514012807901950dce430961e86b700a4017842b11c90c567ee934c85fb23f480742cfa01e40442198ea8858f3a847e384331f850ae68fb800109490aa65cf908e854b50dc529425980020b4ca6d88a48483030c65742298452405c0e88f1e847f100c928423d987a0bdc60b4213a01608520efc5870b4507761288f988387013c6e641719e3a487a09bc5c9152104d62c28a3e82571cd47ee41258f721f0a08dc0fb1df904663938d3081fb0c7417e40b38dbe19ca058c4411d7102be25584a8813f04349c140478db2027a021c6fd15d1005e36e823e801f1d04436400b82c2522a004c59f0b85001e07d840b2301000600380010c02003a000c009000e2ed40048d0100aa01440038001073617ec30185ef2aa2002a007c009176a001a005d4ff12c10026005800711d60022005c007001203e4005800f1ca6510c689400f8016001c4ce80088017002430180068013011cc5f8043000e00240238121001e005c937800107365544005868f0f5e190462a8733062600041cd860f1c8e38b47418def316e0bac9348b78808f010c00b800b0d1e1ebc007926f00020e6caa880468087001c3008008802f002c003800902de17d49228007035210a40d2800107361a5c399860f0d1e18543c391b90436557c00b87830e1e40e41bf80b12a662d32004c00f1ca6002c021864124de49f4000839b2aa21a3c3d78009008f315402340098d1e1ebc72980070e6617242f780af2372548c0048a23031e35ba057c60f0c2a0634c308e4a808f391c716837f1c35010e0078e5324fa002c399800f000e06948dc81a90bf6394ca918641002e288c3df98d8802f1ccc8dc842900020e6c7068d751bca34bc64189991c45003e005800702da005c937800f248a002c00b926f001e099c00387c53029003e000839b2aa21a3c3d7908d18aa391c1ba8e1a80131ccc0078008802f001c0b685fb248a001c0d4800b0c8206940c985fb0f0a1a5c399860f0d1e1c3c8359039233a02cc51187b70b3e10a4392872b13c2361c6fa91071c2239c2007d19d1445002e0058033000e05bc300919303c9002e00387250e3a002c007878b02da180ca45400f800e002c07c800107361a3c206939f0cba06ac30181a70bad002e00381a300161c9438e800f0f16099c00380f70356010c000839b2aa262fc30781a724de423462a8e771d0639bc69c8d7f316e10cc27c8c58801f49f4005c00703461a3c00b87250e3a1e2c8cf80070d2e1c3c0d5800b00020e6caa8860f0c2202bc0c8836f008e258c0078c5918b62d1452e88bd18b9011e34786970e1e1c9438e878b008e0002057c017000e1c9438e878b0d1e1a5c387919f0356002c8468001073655440c8926f18aa011e73b8e1b1cde54ec6dc8d7f1a72389c06f8b7d120213e4a324017800e068c00b87850e6662ec18b40178f0a001ca9181ab034600041cd9551000e002c00b8963001e06445cb8beb19be2b8a00bc0010736554470d8e2d1bde39bc69c90191afd003e12c80008017069c003c007001618746e383731b9500362f88fed1541001e000839b001a02bc07e80af0c22184c00380333036003c02398bf001a06b43c38783112e123484681190066005c8c99453008504660cb80011baa39bc7168eed1a7236e40ac84330c5102be007800d000e00cc000839b0d3e1a3c0578b6529ba1c342fe80c1a8a60b22057c00d0c22184c00380333036003c02398bf000200ec3c38783211a464ca299893008649bc62a8dd51bde3e6c74188130f361b9c01e87c680871efc164400f800e00cc021800f0816520c0578007001e102c021800d0066624c2ab816502321efc0608f2c8233001c0198043001e102c006855702ca624c8c980c124e503f60d68fbe818300041cd8fbf033610fc73f40af801a001c3c389c8802f065c9e6400f802e0034021800700661e1c00798cf13921a3c34b870f00020e6caab95510c22184cc0d860f0c2a514c0cb8a3126f627dc0d68963222602bc2e7927b03ba4fac69a40af8c1e184463b8c78801f005c0038787319e00344e4868f135200041cd95510086184430980333036183c30a9453001e258c32a937b222602bcc3284fd12b62732007c0070066010c0069453002e1e1c4e4868f0d2e1c3c000839b2aa218540cd923118aa1edc673937b1d8e16f411e800e8087001c2f38dd7000e1e1c2f3823c801b06c400640338a9a010a006c007006617c42058043001a03ec44b870d08a653dc0cf94533126155c163816501f9003600380330be2010c006945311350036003800d03661e0c00580010736183c120400d8366067c00380330be2010c20580c10f763e4400640c18366067c20585f1001a17c428984810b3a16f2007c733062e003a019c00b01821eac0cf8733317e00ca060c0070016005c2f980430d2e183c347870f018204648dd800700821ccc9f3883a8233002c0cf87ab0e6600ce18b803281831a3c34b80170e1e) (q (ReplayFast.packedGroup 6 0x245e035806903ca1e648da893712421abc48b84a30f3924de00f801d009e01447728627119e062a48bc9b3094626e23cecdb312c11d662d389fe80131d643ce87b7140218fc3db89dd0f6e245c09a863f001224f44ff85c10b4a24dc4b7493d8b3e27fa49bc5b5134227043ecc5850fb222da004c63f001204d248bc63f0f6e129c4b785a513fd1e763ac863f026a27f44ea879d0f66245c490c06b00d2013c02881e50661245e02a804f0946129c4bf90b912d51e7631f87c68eb31efc3dd8a08801300244ff468380a234847e3463f8f7a2d2a18cc05500a6261c4fc86dd26dd04d609a87bd026a18fc02780550926014418c897f12ea2ed40088947030a25cc2c48fe7132624da18cc135063201ac03481e516910c6649e96d1122d04d63ac8b4b026a2774282806b00aa013c03785571942268209acb4b0c7e0c64504875913ba26bc2c489a50a72268439e8683026a1e744f5839b19f90c6631f8a0913421d6402a804f1242164c8a689c1004601bc2ce83b52c4a01bc03585c90aae01540278051063206940cc801092432d2c4ee4759809e015424989868c7f1f043df804f00aa124c31f87b7130d18fe02a80530f6e277450084a312421d644fc90c722860f0431f89af22ae1e0c4d247598eb2456a4d6c9ad1ad626e2574cae921d92d2e06189a0968f1c241604b15926232ba587d2ed0f45062636897d8830f45f40c48187084e16d43ca86d70d82114c38b89f504f20f544cc8b7309352bfe363866895eb17f46d04af3a0c63fac0e0902695d33cd423590f295cb13c421f4aa18e96462c21f420d804e462c074820c89af013c02a84d7312e417a3b1c757275201043c543138ec60c4a548c08114c529ee42c846d25ee294a469d28f18291d4625186d11f650cc6a1581c91f5904363a588ab240e0da419f879711a60d041b48a7f0f2e23d408693990eba0cfc3a582d9115648ec34a827b0fde1d4419883911f9626aa53bc3ff28a929a604c894a94cb172c6674a63837206f42d1c0f103c914764508c690ec2168a267c4cf0a3a4d72530c5b70081297e35d909e948f043c45045df8802177ca1948f98c56351447c4a27820e050cb268a26947f1b9cc0a4a3186125702517c04b263128ae0b5965f26d6041c8ef91cf0a22226a180c301087d289e28885d69423103496949f7886a12b4a6c812293d3505c9fb49e788f24cda4f1c4f712c127661358e6493a73cf4886846b2211035606e80d51e3d265e35e8996939b24a4549407799762d8c1b1807686330c647d284f909e5272601998188c37186ca74878a800713e400149c58dca1b7c8eb479f91360b4496844cf8b4647a2146c6bd0f3e133c14649a580a24b024c8c5a3028d258657f8cc511ff2ec460688ff16b626443ff929b19be24ecba4835f197e05d40c2818102fa08c46618a7b196200c4742807718ae36647488cc10c3a22f43638cbc91ff4f0c606450d8a1a010247bcaa70b3a40da3d3c75b0ce51d8e0d883168b671cecc3145b18d660acc411889d11fd153610290ac88e30acc51982b3142229ac37182ad2da2291c13a91ed1276337c94d809b043e05d4532854d12be11c40c28a6088e3527c3c9847114b616cc38e8a630d561ea4534982714b9153649d823104ea527c3b188f72eee31c42d8904714c2296c531854d0e721e9c2378a688c8b0d044b042998c8a015414c48d191a2167c34a8c6692bf31b43de84e48fc32624302455d828e04444d244e597da13949e18ae489cb31944e48c6b18da2fb45cc89c515ca2d1c52f917b11c214d446b921303b60d8c4af935f19be24ec0ba819b030a06440cb95c118c61624970939d0bb2157475d8f79207e0fdc07084e502ae07fc3f049c997da0db44e2cbed15ca1ffc5cc47f58fea14ca3cfc6bd0f3d23fe6a681fb11fd1106226844108a5270ea7584930dba606a4dfd3251e41234e3ae874b0fde234a4ddc721065926c63ae874b0fde52124d4d34313e526969b594b32371143e1b1850e93333cacc1c8030847b08f45fc499786ca24e24c4c7bd1311264eb3d819f275d26361b488a485ef0bdc67749899312030c60b498981862eec9af8b0492ef1d6c82385fa92c74c8458746bf8f221b1431c46b18d621afc55445299792447a000c0010a512586000905c92bb0004806495b80023ff24a8c0011f792536000973c92870004817492b80023932492c0011ecd19e6000867885f7000417d477380021dca482c0011d6924060008e2e91fb000474348f98002430a47ac00114ed23ae000980e8263000409848e780022712472c0011a0920ce00088329137000468548798002536a436c0011cb90dae000836a846b000411a483d800233a23f9c0010fe5204e00090f68feb000473d47ef800257ba244c00109111fb6000907c8f8700048a547b980024e5a3d5c0011ac11e6e0008b148e9f00049aa4741800225da39bc00111cd1cce00089508e6300044ec472b800226ea392c00113d1112600084488e3b00044f34717800236c237ec00113a51aa600092e68d43000447a469f8002506a34bc0011cb11936000864c8d1f0004a044473800211ca339c0012dd519ae00098028cbb00049ad465580025d92320c0012f5114ae000852a8c530004b0d461d80025d7230ac0012dc9184e00091a68c230004b1e460f800258422fec0011aa5) (ReplayFast.packedGroup 6 0x1d849c9430d8f7a049c20a8c1b0d7616ec2db8bff184e36cc47f41278f761ef42178ad71c22134423681db0b2a454c35d88d90bb242241b18891032606940d4921d312a40b47d48edf2f0e022c081817b061a049a236c42f0f7a2b5c708859508da16dc507889515a62ff2236c41517f610542364ad78b2a10541f585b90b76308460c8ad5894e2254569d89511212b462739793137122ee1b28a4a882b10542ca8ad12f0e22ec5254ad18f7610542ca88e10a6a2b44a8b8c1295a3238429a84150b2a129c44a44158f7a2b446138859082a2ffa568c8cb11fd21663ab9774882b1ef43dd8c350eae1b8c4b0978711be216420a4aad8b0e162c4b04a0f8b2a1aec8c68891243a6254a3e89ee88db076c9ec8496882b11b4c4784148d03162434046d38da62b7a484d81d0b2660b2369c75712125dd45688a0f29722b4c36d86d314a5283e48487bd15b21d5cbba8ad10f762b6c56a87b715ba1324569490992121ef456c490995ae242456895f915aa1edc0ed8add263e2b4a484c7bb15b6128c4848ad28da71eec56d8abd0da61ef456c84a315c619343db8aad15ba1cfc8ed8a0e95c72b5426487b715b913ee38c84fa9543076c0ef4a7989462e522afd3950abe105c0224a5dae8e55cc0c44a51a86e1e1469e4a098bc627fa500c2d10e96597c3f78325237127fe3b4889a9153020ca22830e808b318402287b718bd01164ff875717d601144548b450bf62b8c4fec75f272522a64fa89fd18a650ec46f88a9172e2b8c94d893b2eea316c10f91eb189501164fe85c913ea1abc3cc89ef18aa28043d188d7242601140ba8ae319be2e5a500c36514b927f64fe89ff8f7a25824fec7b72bf2312c4fa84a315c6076c62f86af13fa27bc23786a30e7e0d7c5f59675168927f6bbb8ae293f30da44a349f598ba1eec63049ef9816252657e89490ffe2eba4a4ca7906da32e41b48b590e7e0d7c35e8cbb2682238c3eb88df113a1eec3de8cb712c20acc4a481891911252653c82b303b61b9c1c38baf18160cdc16c87ff19be24ec9e1936d0322065c0be822b04622d6410a8f8322be252229bc53720aa037c75e49eb91ce100c3bb864b0a464b5a4eec3f707f645124eac16512d527460fd8d4c8f5705943d549c1856606220c3c48d2e610026004818693730024550420d80120832086c00902192666004899892ef00244bb431580120c521adc00906b5001e0048006936700249cf46578012195a4d7c0091d81153e004854e82e300240b849ad80125eda074c00901d1028e00480a2878700241e1483d801220f22aac0090aa926960048aec82570024095447f801211fa4d0c00920ad078600481e093170024528498780124ab24bfc0091db525ee004929c92eb00246aa473780121cda4b9c00913e925c6004898a92df0024695496b80123852090c00902411c2e004870a92b30024935495580124ae24a7c00930a1251e0049256927b00249294937801231ba490c009244d245e0049216908b0024422490d8012481a413c009104d21be004886e91df00248ff445b8012116a474c00923450b5e00482d6899b00242664579801215e2462c009230122ce004916a910300248b04853801244d23afc00922651d660048de68de3002485b46ed801248a2330c009216518fe00490a28bc7002482345538012410a26dc0091fed1366004855289af00247ed44998012231218cc0091fa90b0e0048fc4816b002424c408580123d1a037c0091e5501b60048e9080d700248e04031801200c2034c009010901562e685cb1e31014e6a58cf480a31b0c309968908a5013ea2c90f2808b1724a8d855f082e1392011d303094e220200fc4a311b100763c388b0801318fc00e890d009e01a4004806f003a007c01187bf14120114269898713ba127435e8365161e14e42f1859d198e1d62027c01d00461efc66d8a08808b277424e922d12de165491a922d12de165490e88bb1219008e004801d003e2774034806f09b6008c50485a50d92319c4ac4023803a28043678009093a1abc035802313d60144bf240238d5e1e3421786cf0c1200744748009093a015402980450046013c57f89a12b6e112c2c9981d10a6237c47088b3113a14d437886ed0ba6255433086630a824fd2035c01d14021abc004849d0cb21bb4028c8bf243a60744d0401f80d2015403789f906321b5423484d8803b01b43de87bb001201ac0348055003e0074027805100de13646c5818b03ca3b92036c7bd0f7601b405a8069001201bc26c82c309ae01540278d8b00d601440f287b700e201ac03481e52ee24b64477893712c51d664d089dd00aa26bcc4983c10a76451a2f1ca091342261c49c89c0816b178c05a861c8c8f0b241504135ab42500c32340218b2e2582004c1350c7e00240108bb50f321f1c027805113fe3b942b48759245a170a010c63f026a01ac0348055009e014448b85591b1616dc0f287bb004201043af8ee5030a253a3afc06b00d2079402780511dca15a4313804f00a22484341c5cb17710086035806903ca1d7c02a801f003a0084011804f13a227bc4bd89ad03b60f0434181d31e2d245e09a87b3001218fc03580690f76079448b89d1137224de2c48936922f245c035806903ca1abc3cc804f00a246d4772862702ea3ac449e85bb12e625d4c138970927b0154027902b0b7d))) (q (ReplayFast.packedGroup 6 0x37dc111881b0fd20ee2176c2e506120bb21dccd19034a06847228d2d011602b4aef842f086a38d471e8ebf0bad043e0878d91029635cc0c681cf1b590e860d08d2c863706346d642ed8416378a087c05900ae0184306860b0c120bb46a8831b01fe043c0838dad1ae602440aa87cb1c42206c190839d844637da18dc06300c2052468c860d0c161824a619421239e14142888e3911360f1c427881d04460c6a176c06300c2052468c860b0c1203ac17694c32842473c28285111c72226c1e3884f103a0b9c18dcdf7064238848ef81551ae50bb60318061029218343058609005a009409e8107019635cc23481551c420c841928df70446207c42883c51c7210044ec8eac85cf18343048222859b03ac12e832128e2399c28c8c6929d21284a50427f8f2e30e2128ce99038a072c7834207963230e466f8bd6815702ac66442038eb600ccc0c81eb89ce52bc398853282f313dc144417789de00c208fc11d0f8a04743df85590c2e01dc08e811f02ee12e436b846901560944a8986c309c2185c768842f189230e45a0895312ae1ad43d281db11be235c91f8979113e208c90985410a7e156c3448179258629620bcc6e7055a039c387925f0cb2080c30f417789721b5c20e86c30f2e195430796cf04f609e42e085e302ee5f6c352890100f21c3c3c1875b0eee1fd20bbc7970c1e09ec13c85e309721b0ca7783d50a4e48acba88031035e06747ad411f8156047412884e10c2e3b4403b842f040e09fc0f58b57130a2604652817902ee1ad453a836726ce081441288fb11be237446b83a1073a208c41592130ab61a2435c92c3307a02b412a87eb0fbe1f3408f82cc83d709fc055811d04a201dc0f5929484ff1efc08e42518b1a16143df8d08840f047405580770f7e4e540f5c88911c2081c0f58e5b18922c8c0928be683d70d8c620411d84a204743e3807714fa2b7a08ec0770b421f040f5827f04a202ac270878f05825a3c08e858d193504763e082050c2e3b44850831b0436532410e9499217e00bc01581e70a2a4344041807f21fa0ee409790e91f1e00ec1ce811d05da0b9c64d82050c0e4d9c41488df0fc6208c31e92c304e226da13fca5900ee29f45558799315e02aa128c25104fe29f403b427f80ee09443c881eb0156311c52c843b04de1f0461c88bd14a6347c604827f2e9510ee10283611a9a208442492a52e5a4e9a13fc6ad113a1f044e08c3884a307ac0558251189216346238a59104a196432d972084a309fc12881eb015610f40ba850f155210ec53a450f82ea163435a836726ce23b446f86890832208c96182b3194510f61288cdf175a07ac055850f04fd10ee2c696d711122384a1d442399be1ffc0ba835f11d909fe12881eb0156345c6528be71556337c0ba929b2d723454443889f254909461288be704a207ac055858d148a08141b3936711be235c411921317ca45d43448d4c84a301dc18686ab0c2e02ac7688cdf0ffe05d41af82510b1a5e343d242518cfe07ac30b8d1715565a549d388491182345c33f8d150d9e5a549008aaa83d702ac03b8b7f16822aec0f58b7704a2161436481db061a2d5c9e8974684a307ac5bb8b4115762dfc0558b81303a235c909973902ea337c59941eb818602ae60b8b6300ee2eec20a80ab19a207ac32d8ccd25362c120f5ccd315060d9cac840ab882a334c5418367040a1d0c30b80ab0cb2187c42488dd1ea102ae20a8cd306ce08143cb874301562c14092c6a91b3209d466f86d9084605f4bc88030815731d430782ad04de0a3200ac0152ad5023627f8cd280ef01dc5fc8077011a305a03bc0770156321c1b68ba10ffe2bba055ca6b024a0d846308aef1742337c0ba939c80ef04943a18559011a10546698b051776337c0ba8076811b0944092827f120e242c2e78aab0876242c483858b07461adc20b87430c2e5ad46cd8ed3110e221410183fb10aa21a421e843903d603843ed87e9015602343df86e930b510ee13f812504a230442c583a30d6e105c3d8843b08791ec6483890b0b160e8c35b84170f6210ec21c47b18116080c3a183f901c202ac3f587df03d65c7443245cf8b160e8c35b84170e860d8c3d28a5f11be237444f885510d24efc21e960903d6080c04583f901c249da13fcc29024909462e7812504a222649d38a6a84a3173c092827f17f2094420c8c5108262e84373861715de5d24365871684a3484c63084e104a2321c3e08c7d0b0a156a128c58d04a117662c288c28b9f27ec09284ff0bb109fe092827f008a173c2ecccd30b1e209454145cf84fe13fe20a8c1684ff09fc4fd87c5190909fe4fd8c850f7e049463e8585190e09464128a6a824b2d3c09285ce83d713842c583a31b46055c27f41258d6e2d8c2c583a3082e24bc49988b713f64c9c6088887110a222412883fb10aa21a44708439276e368c07081570fb620440f586e9024a081ec208b8083d707ac13f82068b9f2d8c5a78b7723ce2dfc46587bf1701015602a8f4b0b9e3c6a2afcb77094e2d3a236c1750abd10563db8b052e922eea186c41d0e2d049e093830d2da21edc5c8430d824e0c343dd87b718890c363d8830d024e1b8c20a85b70b721edc6118c0714f6224c46944158f6e0c340938c2d0b0e105461185bb180e076c3a88a56882b2a84186c1270f7a1edc61b41278f7a049c20a8c1b061a) (q (ReplayFast.packedGroup 6 0xfec09e88ad115e212c3fc8811078e4f2c0af8e391c8a378c295844b0c5d00e602c8107080a0534710811b1b9205848d08853048609847278de30072390409e88af1022057c09cd36b1ae500e60b080591a3200e42f281428237041c0a68e2100b204e47ec8d73023639044ea8d83048609846d6814f1bc5046e083805902723f646b9815b0236391427b8961042f17ac724411b8896262408d4139820e053471080391c8204e40adc5c90b9a3914225811a807305944ea88530486098472780391bc50536133825e8273041c282815b02ba0fec7278853027205320aec0570a91053602c83ed0299056e083887d108204f43858e4e82a70fec1b9813c829b38e44cd8e48820f05346e4810702a5053e1f2815e829b041c7108059029e3904203812109ae056c7278ef904c2378c9ae803980721824303814d02b233ec427414f81ee05840838e211c7a1834304814f210601a46fb824304d2393c09e942f1159053e1fb816100b2182c304840907fa393c71c813d2c4222b2083c0591a32099c39940d793ca392202cc0d71bee05740b1814f1c6a0164121824b048e393c70586ed01ee03b46e481cb1aa101660838d73006e053c71a815d02c6035c6fb804b00b2390402b860d0c161824111881f0fca2074428821704c60914705825f1c7a0fdca3187dd1a5a034c06d8f651aa238e49f984690789097e20280fb122109160ae821704c6183430480d71bee088c3f281071ae600dc0a78e350096016472080572c9638f420291a1044f0df46e442178c1a182406b8df70446206c408814f1c6a05740b180591c82181c6f18ddd042e0fdc1fd8e3d1c9e214c1358e0b06160a0c69642178c1a182406b8df70446181c0ae8107103e223440e8d73006e053c71a81630096015c3ee80d312ea070e3338e4e820f057406b8df70c1a1824303810723be51741728de3048a501a0a7c15d01ae37dc0e18d73020e053c122945d1bc5070e02c8e4107e6035c6fb860d0c120394423881d044d057606b8df700b2390430686091c420924111881b103205746b981c31c6a082e1f980e48387388406b8df7049218343048223103620440ae8d7302be378c9d280591c82207c446813d261e393a0afc60d0c0e0bbc105415d80b23904710860d0c12035c6fb82490446207c446813d1c9e34640a78e3523be05564f8875d11f1053e306860901ae37dc111881b10321f9402580591c82015c305860700760fcc3e783a909ea39140d281af1b920374696413d8c12181c12b83fb0ccd035e1908e21064e016472080570c12181c06b8e4f04ae0fec333888d106a0cf417291df1ae60bbc46d8de281cb182c30384f90751035e1908e2102ba035c09e813b10a638f4072852309d238e40aa80db01c235440e18d2c81cb016472080d70276214c71e83f70a0a053c12f83211c420ca41938d190c1a182c304860713fe10fc8ef95b31ae6378c177820b101e212c1e38e3906f6399407b8dc881af053c1908e2106520c9c02b8d190c1a181c06b843f113656cc8ef8de31ae60bbc1058811105e0cf206bc329064e346438f80d702aa38e42018d4281af0ca468c80d71c7a03943a78dc881af097c20691a11b92037406b8d2d1aa20a5cab4415580b239041f6804d029e0c8471080570c1a181c0aa8e3526d227c46f191df007235cc3ed82ef2929055602c8e4107da013402b860b0c0e00ecac98067106220dc1d484f9067a384c6b9414f864238841278de31a32094c70593691c6a0174194832700b239044f58e3903da097c46d821702be19dc305860710a6541c0348e3d1aa203dc079846b1b9234b42e8843326e5016602c814f02aa37dc1908e21274a093cae08de282ab053c124824b1c421e24727414f859a053c306860902aa37dc11187e51036012c02c8d73006e182cadc8dad02061f2c0458d2d2b7237246b9803702ca015cb49802d0372575471a82dd1c7a03941f887ce85bb102ca12414f829e0b3628b8e48829f183430481551bee088c40d87f9009601646b9803702ca182c4018dad02061f2c048808b1aa234b40d496931c8a053c16e84fd1c6a101c4d3933882ab05546e482cd100636b4300902103a23542166c1551b920c8471080591ae600dc02b860b0c12141428d8e39009a0b3471a83e9078e213442588190f9e018c06984fd1c8a17d4a2642cd880e056c0aec3791c15056e12d84d682b3146c71c804d00ae05341f795ce82ab0c840a9c37b1c41053e02b940e829b182c30485050a3638e41f783c6821f091c1258e0b0242393a031c1650c16181c1d483ab286a0f9c1fa842f1c7a393c030c5ff01f22564b0b40599a3228aa02bc60d0c12018402b8dc902a605640a68d731c42364402c832123be37dca02815c80b3015c6e4814d1b22054c6b981591c42056c72081491a32289a02bc10f00ae291c6c8814b031a35ca02bc10f00ae38840aa814f1ae64dac6c840579b5a0bb46b9814b1b22055c720810300b2015c03081490c1a182c03188ad0fca1f240488d51059a0b9c6fb40638f12393c0318061064b1824303866685db043c02d805900ae3464306860b034a06847228d2d01164dac6c88151020a39043e487e72bbe02b471a8435073e17fc71e415d8c1a181c176410f80b601843068609021e39040ab815102ba35cc6c88e21031a041c19083251b5a) (ReplayFast.packedGroup 6 0x1c71a824301ae388412b82491c9e4da46fb40d782d251740849623037501860038e35004a1014030824d049e382c71080fb1359018606b85cd1b92063403040d780d6015c06b8e4f07f6054c710961f006a001c71a8025080a00146c8804900ae48948cb80d3135a382a06bc035004a001c71a80051b220124306860b0c12035c6e480f902ce06347518dad1bee041404596fb1d9d01ae2828025000e38d40028d910a0e39244f38e38806b001c71a8025006e35cc01a8d2d01c603d4227860905ea10146fd83bd00d63d3a071c0f5080a05ac6fd8068804b00940724091800a364402480570c1a041401b860b002a02446a881230fee212c04386091c925e24af3806388d20f2c71c4025804a018609c8dac804b0094720818d1ae600dc71e80051b22012402b86090c0e063c69680e10f0e1e0c0718e20804b00146c880d71b9200940808105063635ca012c0d71b92046c71e83f7000a3644024860d0c16018409c8dad004a35440a1815d10ea1f2404480628287172c0a640259c7a035c6e48061027236b40128d7300ae063c3b88d2d08d2050c0a6c1931c89050e07083f70b9613dc4fb4139800a073c6c84025804a046c1fb80570b9600e443a8548823700dc01a83a11ae5018606b8dc91c7a00146c880611aa207346d681931c8a015c0c68d7309ee27a4031c18f1a59018672480071c6a00146c885050a0e565c71c404b8c16182428383c6800f182c303804b000e39041f9820b074e35cc0a180071c82181c305804b07e60ea427a8e45041635cc0d2800d821e3722003c04b0c16181c0038d7300c238f4205811b1b9205bc07c85ff00c60e9c1d4842f09fa585c2ab8e450f7e064c006406380c238f4205811b1b9205bc07c80690486001c6b983f507d2018c7278e39103626ccaf488111c42057c6f1411b80c2043c71e40e39c9e095cb3e40618c16181c02583f1074e10cc69680071ae650d427e8e4500c206a46e440618c16181c02583f1074e10cc69680071ae650d427e8e45000a36440ce803b838236b2003c04b0076182c30380611c9e0fd41d3811b1b9204e47108143000a364402480570c12181c0038e0b04aa038c3a941398236372430586070096018472783f5074e10bc1c28e0b0272225c71e411b8c0e182c02580611c9e0fd41d381a11a5a10dc012406182d6012c3058607081e046c1d3842f029a38f44298e0b0f1238841c280611b91053e0cc8dac829b181c305804b023604e41d341439c7a04e621984311a5a06bc722411b82d61834303806507e20fa471e8e3910a6382c0878dc900c603e440d95e91022378c10482830741043e0028d910382071c6d68d512c763922083c60d0c1205ac969839c8097012c072cdc901af00140e48d90809720fc01d804b01ae390427c80391ae5035e423881d00c620dc41f803b000a364402480570c1a182c06b80d301ee03ac07880671c163544696810f04a609340448df71c42378c3e48a31020235ca06bcb531c91018e30483f307e20fd41f48e411c7a393c71c816f01f22844af480599bee3b3c6f1404b906e20040028d9100960a246b9404b907e00ec01cc0051b220124306860b034206346968dad011604143e44025834a3912002c059027201640128a471b5a040c0028e3500ae18246348505007221342218e390a36390427c944f041500e602c8025148e36b408180051c6a00ec306860b1032082c720851b00c638e427e804d1c8a1f2c04581a91a5900966e4805926d635cc0028e350c12009472083f309f20394724883f106e212c40095c72cc636b407f82c5133614142148e38804b016406b400580b2041c71e804b000a37242e880d71c8100160028dad00b24dac6b980391c16346463488a1005a00ac01281110236393c0a1814f1c42268440a96350ffa053208dc05918d214140b080391c16041c71e860b0c12181c12a83f90dd61994456884b1c920f1c6b68e38809701649b581071c7a00e470586090c0e012c63488a10222046c4308815029e393c12a83f90dd619920a7c025005600b46b98d19028638844d0825302be58d46f1411b80b2012c4508111004a00ac0168c69000a36b49b58d731a321ff408d8e4f028638844d09635029b0a4c6f1414389d61dca08dc87b00b2012c634850526d635cc01b80391c16041c71e80e700ae09541fc81590a923902025c039044e382a002c05926d635cc01b80391c16041c71e80e700ae291c99195a7058a37247108e410a0a174412983f702ba21f443d881710820014912815f027a38e40258de31c9e37dc0f69632820f01640838e4102363724523840523d24dac01695b7076a112c0de411b820e390402c81d52b4e47a49b5802d2b6e06d2083c4050072382c0a18dc9020e05340b1811a829b01649b5806924c603d40da411b870a3882083c24300fe01ec0a18dc9080a00e470580590c1a182c931813f028a4dac6d6802501fe04442828d73020e00dc71089751cea393c6fb83fb0096046c4f68d5101221f220a1c4050072382c02c80570c1a182c0b091a1148e03e41218dad18d222849b58505004a03fc0888d73006e041c71089751cea393c6fb83fb0096046c6a880d90122471208dc60d05d2358c71c41079ae6090c3048607020e393c1328a111bc637dc17797c8820f35cc01285051b5a101468c860b0c12))))) (q (q (q (ReplayFast.packedGroup 6 0x1c3475e80d500b203848448477293614da02ccebd01c2422406a85371bb2079c16e82c10972016216ec1e71d7a0384844853710be0b3629b8ebd01c21c3484441e79d7a038484480d50a6e376414b829b052a17cc82285bd24723af406a80e1211211f4840853704d2425c6ec842f08821144363907b21260e2c166840b211e13d44b68847103a51a40f381e92cba4102166cebd01aa0384844847d21020e2c1348537212e53dc23495bb109a2064510969720810a7e049829f053a1fca134c2690f0a43120d6d04120c60bac95b81ad20e109a638580db204a09a438492ba8503183c6734015802a41ec1568537204a036478f80932bc5005684b904501b23c7c156853700b6017c30c82bf0502339c83881ad0366066c2178f7b2126405c08184fd00290afe84b861900be017490c964281b7400484480db1e3d0a4e28889fe85231d2c18042898e960be421f4287ada65812141c671010201f436f8f890cae0f3c11980308387065c0e1426d8f0a5c7a135c6d503b9013e027905484bf287408f8a92821304242eb4259894e29c212bc42d0061094e37280fe849f2f7c12787bb17b5093e1278bdf0f7a1ecc3db8bcf17ba076c1298bbd12122eca129cbdf2bf252e45d28bc7302e2b245c693c3165d093e5ef875727262b22126c35d03360d52076c2d3049203b415f91d082871e5c96580ef0caa050a125c27b006105ae0b581af869204b445241a18e961c1c4d1416b83420d1c0b587bb05a61f14041807b02420d5c452818d035d06860d0875b0eb106863dd84cd07861efc0b582d3291606841ab416b85a605ac3c391b882d705ac20591d129ca09ec4bb8eaa8493099c4e340b38166606a123c6e71dfd09162e589e2844f09dc3cd8611054d088e16d9798843326a41de4217a5c6124c294811b1cbe323a106d8ad21520bc4881420ba1f644ac1bf911084131d9cc5780aa83d705b431041e1830a24da0eec9890f8d07362cb858f13dd071e2a8892701c5070e0cc80a2835f06640c089770145068605181850b4d05e60b496da82df01dc63f415f9fe6074c7a1415d991a3d8c628415ba15e44b48938ff32232447454c854682b310440f041559402157202ac0551b79054ec1e80ad0521053e7e6904c829b597c58f81b48287033c36b84a481bf037c06c851e81bf3cbc06f8e8c827f13b41cc413d8f2a07aa09cc79515a10486017820c8237285c58440538b06014a001c157000504463b4879e821f1e5c12c41078bd60a1a06bc5af01ad0406397883c8137123c04d40ff8c5229a207dc7930a3903961fa81dc81c70fb44ee40dd8e4e27f2057d3a11f15013602680ae81af552413640a78f5a0bca04dc0ed091102463f6821c80db01b439b408981361caa035c16103f901960c0803080c706d475881be80c3344408f8cf880af1b0c22e404b948e0d5c17088a080931c644dd403b9fea073c8144039827e051427581110d2d00deb7c8a08806b1c3491c40259f9213e47e14015a89e0eb2006c157006e0fdcc69400783de6182002c025001a35cc01c8e4100d6043c6e480071c8a13dc0028d2d031e02446d64005807239040068d73000e391427b8025021e372407c806b000a364408080350092015c306860b0c1205e400a87f7010e02244258d5105d2018c0654007804a001c71a84050076043c6e4844b01f2134c23480391c8201ac0028d91001a35cc0808035009218343058609035234b40258e39079621343e5808b032636b2025c02508f2392201dc217004900e601d80391aa2001c71a8025080a346408786a10bfe372201dc025007235442408e48807300ec71c80391a5a00146c8800d1ae6040401a8025000e38d4024860d0c16182404487d10f962074426806108d2012c1e2810f1c9e01946e4822302de03e47518df680c300940028d91006a00346b98101007234b4024860b0c1a02243e687eb021e372499495da80770094003803b1c690166acc85bc8097182c30483ef078900e60038e35004a56dc01495e2801b001c71a8025080a00e40b5800d1a5a113c07a95bf00d100360038e35007205ac0128405000a364402b86070096003470580fb10a625ac841826100b2393c6fb8de3103620741f78811101238e4ad0877d05ca14148b8812e801b012c0038e35007200940068e4f07de38e401dc38d2bae3922006c03b007205ac0038e35004a10143068607001a01a408382651036378c4088fd2801b0034012404b807600e401a80071c6a009420280051b22012402b804b0fca016470580df0fba21040308e4f020e003607c800c80c300ec1924059807205ac0038e35004a101430480fb12d6420c1308058809700ec01c8035000a364402480570c12181c45687cf01ba037c6e48e0b0242070a01dc0071c6a00e40b58025048625ac705825304aa09347108e4f1bc618ac3c04039800a3644720803b1a5a00e472281a51b9207040a7403b800a36440d081950076372201cc583004a001c71a80a700c2378c01c826301ad00e62c180a700c2378c07180071c6a00146c88d190c1a182471080e50072393ca0a862b005e0e441c683030432359c71c843f02aa0fb40258649109e56b46fb403980d600d402b8153027a173445680391b91039601a80071c6a00146c880490c1a182c01680ff021250546d68e4f01165f8409e40e3804a) (q (ReplayFast.packedGroup 6 0x1f0461f42ed85d2011427f841501a90ba63db85a505d226f4a2f8b4085d3517c17487b716f50ba6a2f82dd0f6e047a145c0ff14fa0a2a173c823113a4b0c34397d685bb03fc14a87b705ba5d245e642dd81fe1edc589429581fe0a2e3db8c2e84b309643db828b01fe1f04676811f19fd0a2e3db82590f821414140828b14fa30e2145c7c10d8a1d1c28280ff2f56400c61c84ab17ad0a0607f86bf0ed64c2212cc7b704b21f0461c87c1153a0acca2f8c7d01fe33b455697a712c20b4c45b8887113a486c64c828119fe1b1414a821105164c24b0282dd1a061b74b8f42dd8c121b3c4968b1904de1c5c455817d00dd0a2e32c866d05161bba14accb3052a0c4a140c8b7110e21541d18a07182109663e087bf1a0d03063e080c080bf2b9c1bd805e8183464c060422594de096452d84a314cd080e2b5895481ff1e4407f87c111a21edc56f82e70b8a2e4c3b482e90e8e0b742738da9044a00cc61c8c0903b6167c3df8a591952311c0cb8c170322066c440875101b616441c68bf90406459c29986c9050222a4c66813b0dd90baeb748134844b089446887b705d1049e55e812717050ba617380ff0f8217143268b92844b089407f87c10b3e1edc3d786931951089617385691ea603fc3e0822505d21d1c3db87bf0f5e166c222868d0d2a1344b4c88d114b230f41b0854c85d323443db8b4085cf0b9c07f88d10f6e2e4c56f859f11d21ebc013823104e61a34b4142e781fe1e443a387b706da2b7c5c9875d05ba5dfc5c98adf01fe1cd427381191aba087c60487c1182e294c61c8c2507821d548f588710a110b76353869b085a10acbc889211eae13bc21f40ff8b3e03fa0fcc5b503f10a7e43c91b88537109c372884481ff1edc46880ff168223448bf87c118722344a2f8bf91966305c2c88c25187a45b40ed886681ff1edc3df88d101fe311a145c6cf1a0503fe11288d104c203fc3db8a5884c31f043db8c3881ff0acc1b086e50b3e234437382e5084e1f043db829b1072076c1308b93066e1d7411180ff1ea6086c61e82050792491c81d40ff8b3e23443db917f184a109c372829b17261d7441c81db04c20cdc11188e910d61d1c17287910f52114c42280ff0ae610fc1458a53117a30f414f8395182e2fe41cd874530650a6e44e889f11a20b943db82dd14a62a8c61e829b17250b764688a5905661f0461c859f254a1b3c61e91f32fae1b147a9849d17f25cdc0cd88448497617c125835c819b16dc06642db8b2a164c4fa42cd89ba4c0215fc4a704d3076c13442b194fa30f214fc75d0e8e5ba43648791026a114cacf8785272247ba14dc89f274e1964a1b86d2852b1e148f7428b85b6248413e83d722cd0a06b7482810b8a23ac3728881104d0a063d38f7503062482134c58724924c02130c36105660e1a112c8d10da50886a5485a901ca03620f4c20522f25bbc14541e7963e597c0db40db81b60f7483b84f71ee506b61bb8f2e8273426c9898fce826b088c23086fd04ee00c2072c73505b6045448b40db87ba13d427e8f7681b31da433940d5824e1b4a066c7612cda04e204cc8bb1829024e37191ec80bf2b9c1bb837d219101760e581c51e09016e79a81cb20a901660618044807f16340224015802a036c02c9025007e09846ec805b257500fe6ec8059002a409406d805b007e55a202dd569052a0a049f9403f802a036c81282950536410402c8269212e3764673844920f6186495d801501b6409414b904500b2099c09a4015807e0054822805b1e3e03647aa905480b70054822805901a63764049829f019100fe00a904500b2034c6ec870d20aa036478f809321320a7c0664015802a3c7c06c90552fd6005478f80d920aa01646ec805f007e1c1437c80990fe6578c13981e6807f016c00a8f1f01b2415402c805d01a600fc37284d520f6089440f888d00b209a484b80e52cc2410201fc05f00b6005478f80d920aa016406a8405007d035600a8f1f01b2415402c805f00b6035401fd07b2cc201641349097208206b401f40d5802a376402c805f00b6034c22784d52196185c3a0862d208206b4be4405f802a3c7c06c90550e1a005478f80d931b6415202dc0151e3e036482a826900b6034c6ec863b310e0ffc06a868d0d3a11ec4e286d907be0f8c7dc907b08e600bc1c485050b922624217909303d2231402f41e99e3e036482a81e7a0f6016413490971c0a410430c813481ab18ec134988725920ffc00a8f1f01b2415402c80d31bb2035413b80b70b7a150cc6d81e72cc204d682081ad0269079e30b87c10f85035600a8f1f01b24154134988700b237641ff909701a64264af187f308aa41ec13986352cba410430c824f026a136c0d64015802a09a4c43805901260ba202fc8d5211d005602c956900be01640498dd9002a035482a4015855a431402f805901a6376400a96c30126035614a87f2802b415402c8093043e09a406a86e7002a410413181e72446578ca2441e7812655244c184770ba9035682a805f00b2024c10f826901aa260c32982b71639035682a821f00b209a415182732bc641ec15882b706ea0afc8388d652081017eb24805980b20b343de8ebd01aa14dc06981e701a614dca768ebd01c2422402c90450f822e3c2e4805b00be017482081e90442207c43f98af0a95079e12d85f880b33af407090890a6e) (ReplayFast.packedGroup 6 0x14a4120414b822a15f43c2857b09de517434992090f7a53243348a912685045613180ef0f2a1dbc3bd8115267a19cc47e801d144600ea09ecae915e1045613187950aca042a077c0ef022a51ac7854115928e03bc13187950ada042e99e887881df251c00e808501de49947db94df0ef61e144c481dd2332061449b946b299a159c2db85b92f660d640188695047218ccb6e83e3027e22ccb27810a81df1dec08a40d981b23fc40a58f9e81b305447da4085803a03bc04287c50f2a1dec9f1811514460a2c3bd87870f761f1437b8703022a4f8c1a287950ede096406c831f124204f4215868e827b4f8c7908adf0ad2155405183cd027903663ca877b0f0e21e406c856d0145045616c84ab293e0d5c276897281df007404280ef0f0a3a6c98a8a23022a1dec3dd87c5262a1e5415f89e105173ec4398828a857f495456f42b19ec23f447ef8fd702ae201a133cf231e5e201c7934115803a1f1404280ef0f0a3a6c98a8a23068a1e540c182672332168c0c9807d194e04542738117268618c4a6481e0822b1eec08a42678ede1e543bd85f10f8a1eec3c38267014605fc09e84e71b520f648bf91d710da2a644b042678f761e1474d93150f2a15b408ac879063a488c56f408581de1f143dd87870f0a045404281851d360d6212ac3f907f6346a0b1c255183d02169328fb710b61bdc13389430932058c15889370ace0212158c42b084e15bc2ba85770a62028a14ac17f0ad21d92085c9370de21e5408541158f762e4a077c01d0f2a1f144ce80ef144622cc0c2896f046a042e43681b481df1eec0778b930f8a042c4ce877b0ede03bc3ca89250e021bd4158845304f609e4bd9803109da21e41a98fb0821703bc38087950dea0ac422982950f8a1eec3bd87a702162e4c1a9947f0469042e4ce81f71f6e045408584d306a645f208ac1f709ce4d5c085c2e3021604540da40ef852a1c343dd877b09b603bc15f87a70c820c7432f42bf803a0a5426d80f901de03d41a2834307861f143dd87950ef61e1c05182bf09561a7c511801d0f8a1e5443680631e410afe277856d2ff90ac614a87c50f761e543bd8787084e1084215842d09a603e47db892110f203642b580a2852b1dec3b787c50f761e1c1ff813d052a12fc2e24295803a1f1c20286312992101415884c70f0a18c414a42b1803a25fc1b842958f2a1c3411a81e1803a395c0f08a22851740a40e2907084af0e5c27782568503145c3d5426991724c4c3bf4261838a4ed2106c20d1f0d04260dd81bf022e042212cc6f70e0618a2105ca4504161ef451e420b948a082c3b08259146a16ec9c98a0c84b3291423482610f762902105ca390f7629041058a3b04b209a429d8a3684d3007452185892669082e51c87bb04162902130ca3504b2238429a801d0946290c51b85931129096600e8a43303a28da105c041146e007452185930992607429d8a3511c216e429a9159230e16742538a328133007404c416f84622f0208ec01d0b6e1d6c3e3917f09ce51fc21094d70d86063c0f2944d23325cdc2328161096614cc8b9878a821b0074a3d40ff803a2f9a060c01d0f8d008e2c284a30fa500763db801d01fe1f0454e8a93150613843df802314d64a8c134402394fa296200ec01d0f6e13fa00ec023003a1f043db8a7d18720a2c3df87b728be04742c28a7d188e30943a3934900661d6c0ed8a7d28be169435982b30ea2302461e92d514a61b3c7ce849d133e069c77b90528047008c14a87b70046030407f8bcc8183008c07f87b72e922c4a011c7b7041605bc3e0802309c20304ba48b1881831f0455687bf0eba1d1c00e836d2e920b04b47810d15760d8486f82bf19c2076c060410d868229fc0868199031a5ada105c02304c21edc27087bf05ea09a20d2c127172505be3df8ba902de008c25387d882df1edc3e08bd680471edc5fc836d003a1f04272875b00461edc3ac8b4e80471f0401187b718f9008e011801d0f8213943df82e506c21edc3ad874703b632140b78471137a2e84060c36d2e920b6416086610326412a011c7b717f100763df801d04b20b743db80c1034a082c687802309fd082e12c82dd034a4c0c909888f0f6e161c217801d0f82082c951889484170b7498188870416311c5f297491641082e1b082b305cd069612c801d0f6e030417282dd02de096400e87b701820b9416e811f0561030616e874d018229f49a48c470a0a0b94140839b09fe0d7c2c28745305e21ac43292130bb21a2434285b114b10306060874d0d8a0b9428280ff17f25eac140900309562e82060c2dd2606221c3588587082e1b14172850501fe1e4406081a50a761d14988839b17ca1d7431c41a585ba105c2c386b12606221c66880c19046215417284a7276210e434386cd0d9e0e6c5518aa52e7e0d844e8401d84b20ba4176801d0f821edc3df82f90abe2dfa00ec7b70039008e2c2853b0045007612c82dd05da161428287c105e2514c3df80c1003a4d2c203840f26121e1c1b780ff0f820c440d285c10415007628282f10f820dbc3df80c101fe170400e42f184b20bb429d850505e20bca180cf4f24190be616e85850a76138c2e988931122227444193010bb229ac642868523e50bd65f08bf885e703fc3e085c130ed0bc6282825905ba0bb429d858505e20dbc0d2819314fe4e345c942f181fe))) (q (ReplayFast.packedGroup 6 0x15c434d83490f0a49144ce8ea7300a0302052c795004a0d241a0876f0f0a02940178027005626e419383530b4607944ce807d06da27e40d2436d88ce116c8d54353804a029419389f906821ef45c943278ede00940178795004e26e42b68565154e06ac19340a5814a06ac0c9859d064d0ca600e97751c210c9e012834126ca069213bce111de5029601283490ede0c9c2d1924513c2267405285fb06822e4c1a3812728c2215c55e40a5804a0c9c474834913c2168c1a084ef09da15cc01880a51e5209dc55e43278bde23a20eeca4f06ca096200ec01d03b9082600e820880c300740304063803a018a192c01d315d0c8600e8c9a863f00745b340a1803a028209bc01d026d0c7600e8b9c863700745124315803a288a188c01d2edd0c2e00e920a8607007458642f9803a33c2021c01d00850bd600e8eb085e70074311409f803a027a178c01d19690bb600e976885d3007456642e7803a3152171c01d25b10b7600e8d10859f00745c842cb803a2f2a163c01d16210afe00e8ab88563007460342a3803a308a150c01d167d0a2e00e8c2c84d700745814267803a2f52131c01d16e9097600e8d0884b3007461b4257803a2c5a11cc01d15f1088600e8b22842f00746714207803a31220f8c01d17c507ae00e8ca483c7007464341e1803a345a0e3c01d155506f600e8902837300746224179803a33e20b1c01d06e1057e00e8b3082a300745c0414b803a2db209fc01d0b4d045600e8bf68217007450f4105803a2a1a080c01d14e503f600e8a9a81e7007452b40ef803a1b2a065c01d1875021e00e8b60808f0074540403b803a3052012c03b0ede1dec07780f3004a15cc40940258ef61e54079873101de00ec3c38785010e00943de87bb12ca1ecc3af84ab10f23edc932834d01b2466477286ff019e00a415195a304ba5d149964025803a021c3bd879501e61cc4077803b0f0e1e1419b875f0176617c25588790b06159c2f081dd1f6e4994165834d0b8a1b9c8cc88330a0a3b9470e8ccf27e6033c06586a9008e19540148d6504ba4cb4af880fd052e1b041db8e970c7605247478101004a127c10340259c3a011455b85d11cd6387427c8025039e403a080c01d126a040452d8c4d168636d462741019d1e333c1fb81011f5e058c9fc4101859e073c1634087803a1dec3ca80f30e6203bc01d85590ede1e1c3c28469084e16ac2dc87c70dce061c4b780bb30be12ac43c9357035606cc6b29265069a0b840808ee51c62387474b8915077a257474f848b038e333c747813f04d600c4a4880871efa042c3e7925f27c2203416782c7020a05ea085c9b51f5e40d2079c97f01df00741b8803a81bf48f456f40d9803a3cc205dc2c330be05c41ae842b085a0216170803081071f5495f403b8ef61e1408580830f7a00ec042966d017605b492285a3233201f4985863703c102ee00e803b010a59b43bd876f0f2a061c04187bd021603bc51187870f0a286c4b08a99261649941fe96d12e121e1c47e8529160d021600e877b01061e5439885b90b6e00ec3b781870f7a042c0778a23010a1e1c3c28257030615cc2ba8879017605b40c78771248a4664926807d1f6e0c74b6e83e301be0364079901304ce074c1588ff081e73fbc0e98f408177095c0df93f3017651543ba892124c902ee0df833102be2ee41228150807700743bd879501061ef40778a23007615a42b2873110f202ec7db91991f6102ee1a2831d1f6249144f082a10da500ee00e808301de288c3ca876f0ef602ecb68803b0d3e0c54bba819326263c8201dc01d0ef61dbc0778a2309ce15b407987950e9e00ea079c56d09ce020c05d877b0ede1e540c381b527a623f400840bb8ef61dbc07780bb0f0e020c3de80851f6e466400e859d1e261e540c38a230eca3e8c4b040bb8b3a042c07787950ede1dec3c280bb24ca4c2c54a82188177020cb68801d0f0a1dec08580830f7a02ec3c3859d2c0a5c243b78795030e03bc511808511fa3c84ab48d97036a15bcc0f93128177064c1ad930b00fa4662041c01d0ef61dbc3ca8187010a07743e38083037a06e407885ef0afa482421680ba8107007404281dd0f8e042c0778a230f2a1dec079807d0106499411088fd022a052c2b985ab260a21e418e864715bd054677388b4829701f447796f9137d04562f788ef2df22b7a079c01d010a1f1c07780f303c60452079c01d02f202140ee81bf003a02143e380ef0f2a1e1c07988790ae61f8407a811589b62e4a079c01d0f0e03bc0ca808503ba288c08587c70e6a310c0798a99182d03ce9f9877b0f0a4c2c54a84db063a03cc32f410b84c64cf400e8115010a042c0ee876f0f2a1dec07788790ce615cc76191691725042e3b787950ef604542f880ef021615b42b488792bc21a7cb689775003a15a4511818303260344790410b8ede1e543bd81150be2517408a879504c6052c2b9810a829700743bd8787022a03bc51180850f2a1dbc3c2966d11d23b0c0f888790ce615dc47e87bd04c6052c50d81bf12c22a6479096490121052e3de826303d62674c0a919913c25b4403e8fa1042d0456042876f0ef604540a5823902a216b412bc1b902da298a11cc795091a51720a8c01d0f8e17bc0dc414b822a1dbc3c291d50af615f424282570d3607b432891650296007404287c701de288c3ca878711fa) (q (ReplayFast.packedGroup 6 0x19e7c0806700d630cc33180a080d7258427b806b040207fc5b8406b839640f2033c0551e7e258427b8f2480a72d541bd8e92801b1f6c03387e910a221fc006854900a63c6c1bd8f3a80a74a1476c8edd08d6581a006c055250a014a000c2d900d60d7434a81b5001a4e348ef985f2782000410187b305821ef43c9828102362514058812302c2002c0f285a30356063ca3080bb05ce59e2091c06b0f26080c0da82810236003400082c10f7a048a0d6c1ad27ae13e478141adad763db2091d85f05b20d7434a8945016209ec35393c10f661e4c0d6805d19d605dc25285b9031e41fa02ec05d024640220d6c0bb060625f20c7d4ef00fa01ec8d593a30475048e02e81d11e2102c63a4830080d7003400082030f6606d416087bd0eae1e4c091820f043a57140c2817d05b20b04181806b2cf23524a8480b1080a06fc495844d0431048e3c9821d02fa048c0c28757031e06b4181806b20a506b60c9819f209629fc176418f831e067c0e581ac831f0c0c0c7421da3be1914b2f412385b24c940bb80791f0500360008203036a1ef4006812302fa061410e4235831e414a10ed5c505821d5c3c98961129209ac2c4806b1a92414c979818f83963cca035c2d9281a05840c7818d001606440f2806b2b52527c03e87490eee0beca3083bd1d95048e0068001036a0b043de80bb12c22524091858904d5048e81181d1038a3ccc8109052801b000410181b505b20b043de8793043a4f049c6835d12c20d7c0d881ab036609bc2c182c10502233c0ed90071d5e3db4828815702462ac450a891304d61fe439f86b3051a23640ff800c843b1e4c107c193033e017c08dc77b0e610006106800105c61ef4bb882030f661d5c467820f264252e4bba811b0992284a107c2e30f7a5dc40008203119e607447085350d5e1cf42c1846f304e083cafc8a12841f098408d400185c61ef4bb88001278202ec9c6896314161cfc106835f05c616243d088d724265d1c4708535041e098408d95f914262bda106d3b31601000617187bd2ee2080c0da87570f2605d40c289630b12083c44488e1000223f458f965f00fe26348188a0b041a1cfc9d6400185b2000429089f3153d083e17185892a366164b9c811b2bf24ecc645420385821ef43ab967b13264d644bf93af03220604068805b2ee20b8c4b1858908bd06d616087bd0eae06d4b3d899326b225fc9d78191030203440ee41b585b21d5c73087bd0f2606d4afc85b702ee0b0443c877b09d613a431f824b0322067c0eec0712ee20b8c4b185890c4d06d673087bd0f260b6443c878500221ecca428757066a57042df81b527820d74c2f86950d4e3d7ca0f83d304da46ac245847920fe528c1738778836b16fc16c818102fa0a64a928f5e834b414c0e48fe482ef0294989835c82531cfc39d8b3c8233227441182b30d121a1420c841b29c647cc9389200822b2fe43dd8bf5022a04645f787bd17e2076c5c186d32f0a257c484804482331ef45f881150d5e01146af8be903b64c7c5c186d312be16ecb68410980221e2a083c7490cea268a044cc2f179a2c4c3ff929b19e60da45b78089152633bc08388bd19ed02263ff836916de022419289ee81130b9448a95c1179a2c4c48f875d05b2337c15e82bb065a0cd4c3a854f0111041e5498119179a33bc0838109185d04668bd81788213237c44f8b13179a5be466f818102fa00c44f78d990bee31ca083c2e5043a570496789a681132f3417287490d822454ae08c2f0f2e12ac66f891f2526046404489ef18e605e4061820f2f0e33b43ad88e103b614d48c68c930dae30bc0838b6f06d21d62083cc7302f230bc3cb978711c61f5c1b18107179a0b640848cef0e921b0431889f30f163afc19b83db0e1d04264e68178820f05e432c867505ed037e1df827e80430c7463e802104b9029613a92e4804f0b9496f8f14804b3bcc34886eb004a3c3c0e78f00804b074c0e88fba8023029401287950ede004401385690aca0a24436859d036a037c08382350039037e3bd876f004a009c0bb80110b3a1e542b2886d0ad2029414481b519ce17ec08480df0f7616e413b40df814a1e5400880270aca21b43b780250b3a15a414481b519ce1e1400e80df025105de3ca8730825317ec56f86d929e21c3a06fc6f70e0619e2013c0250ef61dbc1a08795004e0b5c3398925014a1dfa013c0110b3a06140c180270f761e54012834906821dec3358109014a1dbcc0297750dc6134406883290661009e0138024802300944fc802500221eec013c341172500463c38109004a03043ca834906821dec3b780a50cd625941a3878513f200443d985b901be228c9f98ee50ae621e416a802710ae4c6c7c48a77266e528c093402793f20d0455e40118f2a0d241a0866b2eea23a4013801102520fac068412985ca0aa47398fe707f605dc18383051c6239a427b8961025219f42e687fd293637a478f91ad0a8905de7f382a913f225940df8f210612077404c867d0a76164ca4d8285020900464fc93f30022066c0ca8f21013239a431384f7055105663ca817713710426012834113121ef44fc8b9281bf1e54b668109060e0a242b981b6814b06943b78025014a2554210894f071e15dc2b884ef09ce10b4213820302b249448b2828313f2037a0acc603068e1e1c3c28158834b1dbc01280a512aa) (ReplayFast.packedGroup 6 0x2aba025c589003d0006067818500961ffc000806f01d21ef45e287bd0b1a2582037c00100961ffcb3a87bd00de099c043800100964c5c17087210ffe59d437180cf29ca1ef406181db021a0b9c159806d0436052ca06818d302a024c4f08f7e8297086481d406f8f7a052c0378262810f000402596750f7a0264176810d06c2052c037c585010d000602587ff2cea033c0ba94e50f7a030c037821b216a00040c7809902be0d84105418fa15e082c127820516562cb40af9827164d01be025931705c2033ca72806529ca012cb3a93170e421b8c170806d0e6a09d43ff8029123601bcb418c95031d01be13a83eb0dc61d5c06185bb00de010430e81d10c360e6448e82f322be216c3c541d189160f5c11d4001a62e0fac3718001032606640ce897100c5012e00682c1019e1ef40bb81d1158e076c825804b29a23f7c0e98f2e83a3026417440cf8f7a53349e08ac705824d940ed8177019e02640858361057d05de06182e3056603d2067c3590d3a1a543cb901d2096073c0e8804b129a3bd201cc2852bf205dc067872100f200e2142c145028e01e49c042418f7a0902141c7bd1c0d0a063de8f3684ff1ef47b541a181323a2a090c341034101ee03d812084f71ef419041af86d206ba072c0e5025509de04c85b2847b02641d740b5816a0faa0f0c23d040d01463968050815f02640574095813202520dcc5b907d5030e0618bb7018633440068c130187030c0f0883b037209dc623827b030a33da13bc00d18565ddc36941b999c2003461040c38372030c2c9873d01321e8446b921303c228b4b9c8175107609ec0068277184109ee97a8c4684ef57e40068c0483c3030c10681b88187030c61a81e117a509be0c2859d017505c60c2817083e31d6c2fd886f09ba60a20f0c00d018106e60f881e1001a06e2117c6dd045d09b6bde82c52771072e83881cb1e8909869758b1480ef335403b8cdc84bf53bc7a791d684ab0674ba7813e849b081c1108cdf01fd092eb6390c4848b4894a1f87fd2e0a0bf211dc61b055508c616e81c7040a054210cc205049d026e04d82b8841f1a044f741418e92018205fc2df017d04de09b814101f9083604c83ba838706340e1420381ba4d5a100c2372ca229420ffc5c32125077649582c2839340140e49092837f5044225835b027d05060a082f883771aec2ca8a8c81eb06ec07a8187150506ee07a8187013206fc9f281ba837f03d40c388e10a6a06fc0ed8593276a2a2452c9481030a29ac8be918d14e906fe07a81870377030c54e40f581ea5f7c0b4c0f5153a03d40448a830132076c9f28a2d11964c7c46b92132e7205d452c8a7514d62a24437825f0e92082c254890d2d0a030207ac7bd0f7603d40b48a55149e292c0ed931f00462934afc8a4881b3457c06c8039139253ec772418fa99a024c3b893051f6e017a0b4c169030f082c0c781872f0a1b4a0c3c18703b6063c04c8a4d26a2292a0dad87903265e8a0c7c20b0f7600320c3c7bd04161eec0068a4e82d31eec3de818714521cfc0b488e10a6a082c5478a192da22a2c0ed89ef021a4ed444a8a85094616ec53641878f7a2a2c0ed820b0132144c50c94852da21484542935113dd05a604c98630f762a3a0a0c1370b1e2a2a091c6c302d606bc3cb88f5068229fc6bd812328d621bc2bc809f20061172091c79711ea06040cc8195134a0db4281922e81330d7c04c8123028206bc3cb938d29ca4f0c0c0897713622b3a0adc4bf30190506b9581238f76048a097c58915a9048e1b2809901eb00341054099ae4a1eec04c836514a903a62c9858913dd02661b280f5013203a41b284a3303a164c52488e10a6a076c9da95f927b103a61b280e901eb1ef452740e98bd20262038c58911064874c04928a80031a54000873526e9000634a87b30bc21d5c2fd800105ea115c0cf8181001a4e24a7280bf00e23edcace887280e34e24390819f29ca01c48af85df0f1653ecb1982aa80e3067ca72938923da2474ace963300f2177cb8d40018eae17ec16085e10d561a542b4817505ea03a422b8193033e06040be800129ca0d5405f899b00be3edc992807081d35dc41718963304e0832071c185027d034e64b9092816306dc0dd8291025d019e00687bd0eae1e4c033950901ea46943d980110f0a1dec3c3899d0162120423a91ed01d21a5413c80e300fe05a49bd80d281d34e3c1998f1281c747b44ce80f52a121a5447284b501d2061c31080d39dca24ac1858eef02b502fe39a82e1123200c2058c4d1288a3bfc2df8333016e0d2c13c897680cf1ef43ab87930f661dec4ce8067271a061c0db40a185ce189a033d63b23da267400881dc801b1e4c16c80010dc65b4413a935f19be4f0c49d824d030205f40c282312b8200c40068e610f0a21e43bd85e32d120e4431b861d01de119cc6b8ceb054d00360008cdf12761ef43ff82d9045606440cb935f2da21e4cae2811b001a5604b1d805592fa009e8678f71048a4f5c7b783791ed900360008cdf0ffe065c0c887930f7a09d4b68811b2b8a25a40c0817d127608c401882d9049a4f0cae08e970456061494d935f0dc647b4164915f2d16034c0fe8141017e1d243bb850500d600347a48eed17564894b13883100aa072c013833d20c1003603589691d2e0b9c08682f100a610bc033800c80d7404c12a80e322a1)))) (q (q (ReplayFast.packedGroup 6 0x30a026c6c10185010e33d80c2807b1b9c8af40398996030a01ac4c5018500c625f80c2805f12e406140278982030a00bc4c70185003637380ee80071c3c0614001802e0b0400b915f0f7a000c922806d002e1ef400180c3000200f41f587570f2e003472a802e801b030c0018017004e00043de803d22be00d4006924500721d5c38f87352772067c018869307d616fc13a86e30556096c04382c90f160da47db40318f2e05143de83eb0b7e09d438e80430062189a021c3310d06189a01cc0270f7a0fac2df801722be00340a292450006030c000803d0eae1e5c2fd885b005e00e4077871704a6109402193890141010e16f808480731d5c3cb89f31e9e40ca017c09b29f65cd40774027802e000c3ab87970186009c1f59777016a03740088a61001a457c07781450e9227cc7a7903329f60422013c2c1002f00bc00b8177030a009c05d402f802e061400680030eae030c37183eb123a02d40dc86f3299a617c0088a6101de029c7a7861a802f005c1f587bd00aa005c00087bd018600f41f5800301261b8c48e8275001a1d5c3cb8c710e3a122c07793790e92186c017802b05be2b92018cb9b178a163c13340178f7a000c09f8016804f0034000819f035600e200bc7bd0006010c00680c302ee2b1c00b8abf21e1005e3de8003008605dc56581db20a5000e001805b0dc64f0c00687bd0186000401e83eb040609d401387571f4e09b430e86c72d3200c40cf81910b7e189c245801703b640fc54b8b290432082a00bc6270b7e030c13381690566069400b8bd1165a22f4127403180b60fac3de8fa70c3a080c2df800d04da00049dc8031035606cc22b8ee51296122c05f403180b64ee417087350e42617c371827507d61ef47d3861d0d8e5a6410185bf001a09b49e180c3000200f41af8027085e1d5c3cb87790bba1204063848b018a27840d18067006224640f290c12e3611641c4839b02921964a7c863b009a25841338a9f1de205a446f88d719ca0464936404d818601ac0af8aeb009a0c6c8a3406b9de2093a02dc26f00b5012e357804a80b7030c3de805b00d608e4163825702160b8c3598a5d04d501ae06186af00b61ef40068027047a237c44e8177158e0624560405b801a0ba43de800d004e030c11e88e10a6a2b1c0ed95f9158a4ed45614027804e10842c18170804f016c0378c710dc20034136830d0d8e030c020800104ea0fac20e87bd0b061e5c08682b3004e01ac8af8083248a093c058834f033605f423396d320064e8c47382f10cb630ca058ca651c3901ae1f58583012612046a481911fc6172c80f81cf1fc1009e02d87bd0eae01bc638800101860104006826d021a0acc2c1879712c2009c9dc87210e6a0b840338fe31f0a13dc0d18f5d039e3da2033d15f1dee4914058402780b61ef4370806f07d631c400080c3008200341368961021a0acc13a830d0d8e5a6420e84690b0610bc3cb8191069e065c0cd8e311d2e019c38f87390eee1dec0b980270106119c1438967274601ac2f692bb05e23df412186cf017a5a8c0ec80e116b902f60d082668107120425d84b503e9009e1f580932c76009a033c17d0002066c0cb8191018601043ab88132006119c06d84811df6019c1bd864e80df1ef4185405b8f7a0c2c1f580558b7e000e001805b00aa01b616097770f7a457cafc800100da067c98382e70c4e0034931406d8582000466f970d019d015600195f90f7a030c0369777012602f402a82b308e203d409b822501fa040444a86d101050156001806d0126339c371805b2bf21ef40618001007a01bc006836901ae065c02a40d7836e4dac7c2406faeee1ef409f406d80b657e43de800309a200040618ae102ee3dc4008804321e2067ca63405b8f7a503400083690322617c10a9815035606d40d195f900061344061803d05ce016c3718ae102ee43c202dc1b50f7a0b9c00695f909a21d5c061805b06ba4ee42a98ae100de1dec575405bb0be57e43de87570e421cd407d85330ef22d7c4f0891d2c665c6a001d5f90f7a030c000803d0eae0034001805b249a06440d39461135e0d7434987210e6a5b4c07d853280b7000c3ab805b001a57e4000836909061ef4061803d0f2e01b41a881970336060406b805502ee4c4c185823480ab1d5c3da87bd012658ec9828fb700a9035e0ba80c3055a0b048af949b260e5a0c42d926308ce087c12d862704be0b24086853300fa1acc26e85e32356521c11986c70cb20bc422986cf08261bbc46088bf114e220c32185630e22327c165406d801a00041b4806d0582033e06c8721277101b6c2f80030eae016c00695f90f7a030c000803d019e4ee4049891d0e421cd49f9861b036e08b49b58df90a66192cb8d4003801a00040d5819f000609d416080ce800700040cf985f036206cc0d5875700b600343da83690f7a030c01e879726ee1c84170831901b201b4229821b08a2115c00182b30415000ea638f850e62433c0d6896103b6053c7578f6d1dae000a067c17700733e1401c805c80b70004afc87bd018600f4346869d0db61b8c02d81ab033e4ddc3d991c901ae08a202dc6db0d3a57e43de80c3000200f402d835d019e1ecc8e440cf8d361a348d891d71e125154b58405b8dc60b0434d868d00021ef40c8819b139e05dc3d9805a810f0a5c292963880df2ad415f8ab3025e) (q (ReplayFast.packedGroup 6 0x6204b7b952f030625ec213924f0f2a00cc0968173062e0b147618211000e073c117800d01ad00ce26184bd130e11fc0cb807a804b008c25b84c3016a009a011c599310216acb7b952f0306109c00f924f0f7a18144e18023018a2b7a011c49109b202cc064401f8f7a109cc4096f7249e200c5c985ab00a600449b6400b8016020c00080230f7a00cc0128033003e1ef40118083001605a404c80010eae1e4c36980d50dc65b4408a85bf040200ec59d8b351672076c025403b94a61b3c15980990d5e1cfc85388bd23b6238c3eb803b03b6128c1c38c01066e1d2402e403b97fe1e746134033803e1ef40118083001600cc01d81870132000459d8b3503b61b4425184970da6476c08a8049025100ee01980830002007c3de80230132002c85388df113a00ec32c80f5007a47cc36986cf054900f604c90a70566237c411889f00021d5c24e89412eb6167402081e902121d246078c31041a307201dc001007a026407a8163056600ec8719437288100f604c90a711be227444f80010d5e00f433680f505664e9cb7e8c00807b00040c3803b8e7e327c52940338106000400f87bd0046002c3ab8033008200ec01e824f0e92042432c866d174e082c978873f164900f6000809904ee237c44f8823007a1274027859d04160acc0f48b24809f29e45cd403d800200f446f889d23e6082a01ec6d1170900ee000842f024d00ce041800109ce16dcbce8126803f1ef40118099010600040058793006601040e99485004a033401d858303b6007a01dc7bd010600cc02080010c9a2e2a019c74b0f7a008c041800b0eae017c019803d0212196401d8ba312c21b4439e92f1041500ee01e805f0f7a008c04c808300161d5c027873512aa00ec2db8c7b2f3a5dfc8de82948077076c041800b00461ef402f80330e961d5c3c989910075013e0ed8083007a002c01187bd00be00cc3a587570f2610fc3398e37007500f6005808300461ef402f80330002009604c86af004a2e1c0ed8593003f007c5c240338066144c276875705a2193491783410f26013c3d994391362142c0f691bb025a00f40ac8f4f0c4a089cbb9404fa45e144c11f864d0e961d5c3c996d100e222e43f782470162041c027813c80e32d1c083813880bf1d2c3de808300161d5c3c9805f006619343a794848067000401996d10da5017e3de800b0106075401180fb0075007e357801e8077082c000803b12ca08645c5403b85661abc01280711709008e3de80230106000400582cf04b20ac401d81db0da2128c36980f32f0a47cc15188c70a76176a029c0e5032604aa023c0470a760412024c6c70e920ecc3ab87930dc65e1485e801107c604d42768d8e80471ef404180010016096400082b10002008c14540338b7e1e4c32240238002008c01d402597461e745e2400b8106085400586590f0a1ddc01281db2bf21b84c02803310b200043ab879300a60a2c15082a303be045436980f30092294c45e80cb00bb1b1c175405380021b4c04c95f90dc26014019885900021ef43ab879302d20acc0248a530d9e327c786873f0b122ce2024ca5130aa00f43f74025842a002c32c803300021ef41888b3b04b21cfc85388df113e293c64f93a714a619b4618400b842a00cc0008163101616ec020875700160094b8d832e804b002c019885900021ef437087570f260d0c3bd8315004a28fc08581d0804b1b4c01285f126fe062a012cfb1133a2784012400b90161e4c08d880b0b76010401980010f7a1d5c3c58049062a014c11b822b001628fc01e810d0299002e02f90211c4a002ca61807d121e3b8a029d441020e017c00994c280671e4c3a583410a26014c9178763008200cc286811127325b444d54053abf221643de86e110160104168851306821d2c17280010eae1e4c08b943926da26c42858461043a27ac3a7811300f2052419f91bb0c560404278866d0c4a433c4798453053a0944029805d05660adc15a838502d203f40de853d048a3ba210ac08300021ef45c5821501060004afc81db04332e244848b86842b020c00082ce8427058c7ff420f910a23749f2820e8413092451f42058b8207d2101c5c503eb2f6450141d38e960a4c26741b7836e021a0e8c2ff298a3f020e7c2651b2906260da8c1680e31abc0c488bf243a01c4c0e89ee801345f48bf85b50012031c07141b9830a1e542ce88f7058602f20bbc055061a0492000c6e70001041e37381768187041c061415b82b6030a02bc0570185048e09180c2824b0494061416b82d6030a00ec6e70039050e0a180c28243048406141b78dce08220dac6e70649014602880c2835b2bd406140098012030a0d3d0150185069649f80c28347084c06141a192a2030a0c7c9430185063676680c282e3241406141318262030a0afca050185053e4d280c28297126c06141459b42030a09bcc75018504be34c80c2821b1b9c451410b8dce4aea080c6e729d903be6bc80c281c3245406140dd8d52030a06dc91f018503664ac80c281af1b9c23940cf9b32030a063d6cf01850306ba880c2817f184c06140bd8c1e030a05dc5fd018502d6373927281631b9c9dd40a7a482030a050c6310185026e95e80c2812719d406140878dce0302042c66f0185020e3dd80c280df1f14061406d8e0e030a035c6fb0185019e36c80c280b71b5c06140558d86) (ReplayFast.packedGroup 6 0x305a023c00b191900ee0058cae8057002c582401d81ea000c00e803d0b2a4d9c47085350056463401cc00b181100ae00580f5003a00f4001859526ce238429a81db231a2eb4bb587ff26be337c0c881fe803b002c00180f5003a0d9c172816322f6235c909800103b600ac2ce813111d2171408e8c170b2641ba015c00b1812022420c9175182d007600580f522f6235c9098001037203740bb8413011245d400cc00b1775000e005801d0002000c00c976b187100760058bd68033002c58c4017833e15a40c981ca8007002c00b85c10032007400189db04ba33b44eb8cd901ea02640158b770e7e4bac01e8961001609744cb8059193100ae04c879706d206bc0b58155224a3fd4894924521c2039c1fb8133055e12c44cb92668033002c61c4017801625843ad825d19da026461c879701ea1af449c8c9900b6005c3a582d310de154c0ba80bd14be00f200bc00b04ba258435e8797023e33fc5eb804d0e922434229841308462c6200accab23ca4ba2007c01528a60004041800f007a051400c802b0b82005a015c41d000200bc02a805b0f2a16740d38725025e61fcb574019883a0514017805528a6016c05080e107621db400b85c124ea06842ce81a712b6025c0f78158802f00bc06f80ba801f0054a8a94530002020c3c3842f001e013405080e1080e550cb6c89df0aae059400b8019027e0b9c2e0948d1fd1006600a94530002003c02680e1085e0284aa189df080e4d0ca8a919300b61e5401587410032018c3b687b880331e54b0284072686550c000805b0f0e00640a5977f02e222c2015c7950121005e000805b0f2e26349c88452801f10bc0008083002a007c01085390002020c16e842f2e860e8c00b8185042e137c9c68231001d007e0008083040d005e09f82e70b8244fa00ac00100dd000e000806f003a000400a804f010600ec02c800303ea00ac0928047003e00e400b844b089e3adc12581e6803f013c0008083003a005401d8059008e4cdc4b08c990056049400181f52cbe13cc59b8fa509ee007c1148001033e61d458f812313a65b1c1768f4c808f00544b08001009e020c00e803b00b200ac09282d9000607d4185801f008e4ddc114819d00e5011eb2f800102420bb47d1819f045100ae027800303ea000400e8015010600ec02c804880070004027801d002a020c01d805900aa1e5c9f982b9014a050c023826900ce033c4b881a50006010c3c287772c56239c1878051013e00ac0be8dbf0346426c5798b77070a4ada023c8b9024a0e0200fd093008e034c00f8580808f000422f8bd7024a4c4a01dc961007a04fc051835f06d22ddc3a2808904c2097200ac04f03b6005409f82e7212500560ed801d0002020c847805900ba0054838803b0246011a00ac001003a017402f842f03b600548478369033e06c40d9804b202e3dec4c78ebd0142038404995fb02ae06fcae091c3212e1fac517904480bf076c185909280bb0004041801d0f2e019c13a805d014619f41b484410142012a02ec00101ba09d40338083003a111c050804b271a0da46df81c300a2043a01dc03b01a20124101405980aa1e5c04d80bb061a55a40c6404f8002020c2e0404b8002020c00e81db211e011c838804b212603a4030404781320c7c1b08046809704fc217801506be067c0d881b3202e3dec75e810302ae022c05687eb0fce1fc43fd880d10c6503c0bd84f90a7e41ec0df9089095e28b4030404987020b14114401d800200740379514803b0074000804900de56e404187970b8206b407182e7039101263cb80010f56020c3bf806f0b8100763cb800100de020c3d585bf232654543bf93050409004e21385b51eb1001e3a498188003002c0008086800b30e41068c248003012c04c86af0f1a00043a580f50566001c0c4879706d20b4c49e8089036a06bc00e8013000a07f4870400586d210bc15980050bde4382002c36905663f7c002893d0b92412c87081d703b207042f385eb203a437486d838307ee3bac7c6887710f606543f488431d8a02b4256808f04e211a4368868b0b8e22240f8401d800206249e19440800f012c000803d003a001c2cb8c16800f000402580f5007a0074024800701321abc3d188df113a486c13f4049809602640448931182d007607a82b301321d2c3cb836905a624f40e6801d009206bc33590df01da08243134001801600040c4404b84f6021a000c001010e0a0c2e482d90502262c025943b11ae484c07a875d05b200040da879713de06dc3a489f309ba013c0e692e8809f50ec47187d711ae484c46f8001013206d4159803d02325ba40278337160a014e3cb8cdf04461184032404f870e07142b1404b8002023400081b480931ffca20898921bd01160bb84ab059a00f2020c74b028100fe005827b04b900f601e800b03c500f60208115007a061401f8cdf174100fe0208aee807b0104639803f00b20104639804118fa00f446b9213022a2bbc5d0846d19bd01060418001022900f604c93e5008900ee0c09362806702640a88361038d009e02a8462804b024c7704023810e037200fd65f1d91003635386952f5a1a92003d8810b56008c00f8025000e0c54b7b8599084e493c006965f032e3c8474e85290481003625b84c30425001e2d58023004e007c012801118861c9c38f8109096e130c25e87350b32))) (q (ReplayFast.packedGroup 6 0x14049d24007801a193400380a52ed6019a003c00109ce003c04c8003002e4f9447085350b26001c3699357001200f48c680ac800f0004006800f0132000c00b93e501ea23742c9856103b6004446f889f0e7a0074bb58bf322fa45fcbcf80130b6a023c01e89cb0332416400d80070bee3acc19c833b004a14e40549073074a0fe49e4401780560004001800f002e0b6c05788d724260034024976b19be11b404440178002003401581770091003600c8003001a003c106809e801b005c007800d01120064465809701a200f420e8022802f003c0068089013202c400c8015945a000a006c001001e000c00b800d0e961d2404b9481007a0b6c07a80af11c214d48c68014802f5dec04b400d8006076c008800f01320034c0c89c90a72005c4a38096802f000c0ed800f013216740dd803c801b000427387950cb21e0c049801f0cd60584006859d002d0036000806d0cb2000c0bf801722ee066c006401f8002010c04280930f0601b432c84e7195a00b41c980170b3a015a00bc00f000600f424b80ce802b01740388929008d0036000802708ce107cb15400580021e1400a800f0cb201bc00180890b12005cbfc81fb105a0e6c35a80011c76003c04c80890126196402480cb0072001400680c1016e025c39780370da5005e00080150126018c9e18050802b0004037800301121ddc04980cd049e000400785890132248c3d088d72426018c0228050801b00044ca8313029d001e0018007001a003c074875b002e005401081e5000214bc1e880f901d603dc04d88c92ca6007a010c001002a000c00680170eb6408404d815b007a527401080f901e23b52010c015000e079200ac003001a005c00a400daf3e003200bc001000e04fc0af801701260364b1580b90181005e0008003005e0efc05d8136802b0004003875b0006003c8bf867d011200bc018803500da00f4a4e806901424fec46580aa801b0004053875b0f2a139c2da977b22fa45fc009852d2f260f544dc83150eca201400b4007801a001c0fc977b0276025a003c001001a020400a803d004205b40b08029005a024c003402da9de46ac6564029800204bc0d480c0804300040068015007a107401780550eb601e402d8021092a00a4369809702760d14195816f09f61c8c14e86fc8053000402a879700461292010c001001a000c00a803d004210740178055001e03a403c807f00b6149c24586271dca067c0cc825503a205cca778349034a063c18a4021800200bc02a875b00b603bc04d83bf2666121c04e899904f207cc13981f7119a2af200ac001001a1d6c007800301d200844f78099041e005441587130e2a00cc055804b01c21d2404981fb25621e2a010c0891196003a00fc505293a45648028fab11e244fc1f98322801b000c006803d00e60004213800d004200f40168081000600ec1de801f0d2a1b4c0c2801100d60d64b8d94870afe06ac020401f8002020401684270f2a01e402d8453007e007c0d78349025a2654b8d904900da021401483e0803f0004016800d007a008401d8081077a109c02d801f02c61e5403c84a508a6020400181dd030a0d340d58ee51d6e0106029802a803f00b4369800d005a00f401d818500060d5c39087290212196400f802a807f0034016803b00fe504a01dc001084e1e54040805b009a03840508453076a00a40f7807f012206bc13e400d800200b403c805b00aa00bc20e803b0f2a1674b9b80bf01aa0dac070800c807700b403f8001005e0154001805b009e031c04d83bf0cba0692016c001001e00b402a830d000a0122016c0010102000c007803d00421aec01d804d01c20284049839b2d4a58149a1803f005a022409f80c9082e028c24e835f00ea10e2016c001010202841da802d01c2013403f80110c2a030c9c881472f8900fe000807f00b605b40b3871b2e3601cc229939100ee0a7a01dc03d0006003c0308073007e00ec02f8065307e619c020865903f65c6c4ca403f801e083401f40778356064414d4073801e022446580950075018601e800f00220d24044809500ed014e007805300be619c1d1809903b607ec833907920b6265405981b105de3dca029c20d001d0106007805f125202ca01fc0492ed60062019c1af0091007e007983f041a017a007c0870116003c00f818501a5003e000801f001e05dc041400f801e01f400f8041095613a43b4803300a6020a019c00100e601bc00184e1003e00f4980888b0fae076c19b834100c200cc07095c101060e1c15680da801f00fc00085c900e61614282804f0a76003c8ac813f03b64bfc00f805900f5003e00781db25fe01ea01cc9390071002e04680cd00b9001600580048083002c0204033801600ca011c00b00450086005802081ab002c0dc40d38016093203bc00b00ed0226005808881a3002c56740cf80160572030c00b00c102ae00580aa819b002c08f40cb80160782051c00b01450326005932e818b002c61240bd8016324205ac00b161502ce0058b688163002c5d640ad80162bea052c00b1575027e0058bc2812f002c5c9408f8016255a046c00b1925022e005808c810f002c07f40838016088203ec00b042d01ee00581ea80e7002c0bc407180162d5a033c00b168101960058a8880c7002c61e405f8016337202ec00b193901460058b1a8097002c5b140498016) (q (ReplayFast.packedGroup 2 0x31402c80bc800b001c044800d002e003c00185930e7a02649f288dd10d2001427080090002003c04c801509c2001400193e511c214d446b921311be208c2c980f503b6300c98086bd0d46156cb9c83f7007a1a2420d983b095e21743f495fb02a60a3c0fd82ad01c204dc00540098e960d0491789c90a72) (ReplayFast.packedGroup 1 0x201bc0078003002e08340068005000e0314bb580b4800f00040078099002e022400a80050006013c039820d007a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40771 : (runProg 6 (evenMask 217) (s40771,get4 s40771 0) p40771).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4215 := (m.poolC true [22, 41] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 38] [2] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4479 := (m.poolC true [37, 42] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4535 := (m.poolC true [38, 50] [2] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h15 h31 h32 h47 h64 h78 h86 h96 h106 h124 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u95 := (R u31 Z1553 31)
  have u29 := (R u32 (R u31 (R u15 Z1556 15) 31) 32)
  have u27 := (R u32 (R u31 (R u15 Z1559 15) 31) 32)
  have u23 := (R u32 (R u31 (R u15 Z1561 15) 31) 32)
  have u63 := (R u32 (R u31 (R u15 Z1563 15) 31) 32)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s40771 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3420,(R Z7280 u47 47),(R u1 Z4 1)⟩,⟨Z877,(R Z4720 u63 63),Z877,Z877⟩,⟨(R u68 Z1853 68),(R Z5536 u29 29),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u128 Z2499 128),Z6430,(R u128 Z2499 128),(R u128 Z2499 128)⟩⟩,⟨⟨(R u68 Z172 68),Z3733,(R Z7471 u47 47),(R u68 Z172 68)⟩,⟨Z1087,(R (R Z5155 u86 86) u106 106),Z1087,Z1087⟩,⟨Z2012,(R Z5701 u63 63),Z2012,Z2012⟩,⟨(R u53 Z2724 53),(R Z6692 u47 47),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4175 u86 86),Z7692,(R u1 Z389 1)⟩,⟨Z1320,(R (R Z5273 u23 23) u106 106),Z1320,Z1320⟩,⟨Z2159,Z5845,Z2159,Z2159⟩,⟨(R u128 Z2899 128),Z6915,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R u78 Z633 78),(R Z4549 u63 63),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u32 Z1618 32),(R Z5417 u63 63),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2347,(R Z6158 u47 47),Z2347,Z2347⟩,⟨(R u124 Z3094 124),Z7084,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3530,Z7338,(R u65 Z26 65)⟩,⟨(R (R Z938 u23 23) u27 27),(R (R (R Z5072 u23 23) u63 63) u86 86),(R (R Z938 u23 23) u27 27),(R (R Z938 u23 23) u27 27)⟩,⟨(R u117 Z1905 117),(R Z5555 u29 29),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2585,Z6493,Z2585,Z2585⟩⟩,⟨⟨(R u65 Z218 65),Z3782,Z7508,(R u65 Z218 65)⟩,⟨(R Z1176 u95 95),(R Z5181 u86 86),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z2033,Z5748,Z2033,Z2033⟩,⟨(R u117 Z2748 117),Z6749,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R Z461 u14 14),(R (R Z4252 u23 23) u63 63),Z7754,(R Z461 u14 14)⟩,⟨Z1375,(R (R Z5309 u23 23) u63 63),Z1375,Z1375⟩,⟨Z2228,Z5966,Z2228,Z2228⟩,⟨(R u121 Z2934 121),Z6944,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u78 Z689 78),(R (R Z4588 u63 63) u106 106),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1726,(R (R Z5453 u27 27) u63 63),Z1726,Z1726⟩,⟨(R u78 Z2389 78),(R Z6224 u47 47),(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨(R Z3181 u64 64),Z7133,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3633,(R Z7408 u47 47),(R u68 (R u65 Z64 65) 68)⟩,⟨Z969,(R (R Z5098 u27 27) u86 86),Z969,Z969⟩,⟨Z1951,(R Z5579 u29 29),Z1951,Z1951⟩,⟨Z2634,Z6549,Z2634,Z2634⟩⟩,⟨⟨(R Z304 u23 23),Z3828,Z7576,(R Z304 u23 23)⟩,⟨(R (R Z1230 u86 86) u96 96),(R (R Z5211 u23 23) u27 27),(R (R Z1230 u86 86) u96 96),(R (R Z1230 u86 86) u96 96)⟩,⟨Z2064,(R Z5770 u106 106),Z2064,Z2064⟩,⟨(R u117 Z2780 117),(R Z6803 u47 47),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R Z541 u79 79),(R (R Z4366 u27 27) u63 63),Z7818,(R Z541 u79 79)⟩,⟨(R u124 Z1424 124),(R (R Z5339 u29 29) u63 63),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨Z2255,Z6030,Z2255,Z2255⟩,⟨(R u57 Z2954 57),Z6995,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u15 Z706 15),(R Z4648 u63 63),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1782,(R Z5479 u27 27),Z1782,Z1782⟩,⟨(R Z2450 u79 79),Z6294,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨(R u128 (R u124 Z3302 124) 128),Z7192,(R u128 (R u124 Z3302 124) 128),(R u128 (R u124 Z3302 124) 128)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3692,Z7440,(R u4 Z155 4)⟩,⟨(R u68 Z1008 68),(R Z5130 u86 86),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1973,(R (R Z5671 u63 63) u106 106),Z1973,Z1973⟩,⟨Z2672,Z6630,Z2672,Z2672⟩⟩,⟨⟨(R u4 Z347 4),Z3878,(R Z7649 u47 47),(R u4 Z347 4)⟩,⟨(R u121 Z1280 121),(R Z5247 u23 23),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2089 57),(R Z5813 u63 63),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u117 Z2846 117),Z6874,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u68 Z577 68),Z4480,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u32 Z1511 32),(R Z5380 u106 106),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2320,(R Z6092 u47 47),Z2320,Z2320⟩,⟨(R u121 Z3037 121),Z7043,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u78 Z797 78),Z4674,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1815,(R (R Z5502 u27 27) u63 63),Z1815,Z1815⟩,⟨(R u128 Z2483 128),Z6358,(R u128 Z2483 128),(R u128 Z2483 128)⟩,⟨Z3355,Z7232,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3428,Z7295,(R u1 Z12 1)⟩,⟨Z887,(R Z4732 u63 63),Z887,Z887⟩,⟨(R u68 Z1860 68),(R (R Z5541 u29 29) u63 63),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6450,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u1 Z176 1),Z3739,(R Z7476 u47 47),(R u1 Z176 1)⟩,⟨Z1095,(R (R Z5164 u63 63) u86 86),Z1095,Z1095⟩,⟨Z2018,(R Z5709 u106 106),Z2018,Z2018⟩,⟨(R u53 Z2735 53),Z6716,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4186 u63 63) u86 86),(R Z7715 u47 47),(R u65 Z418 65)⟩,⟨Z1328,(R Z5281 u23 23),Z1328,Z1328⟩,⟨(R Z2210 u47 47),(R Z5852 u63 63),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u128 Z2903 128),Z6926,(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨Z645,(R Z4556 u106 106),Z645,Z645⟩,⟨Z1659,(R (R Z5422 u27 27) u29 29),Z1659,Z1659⟩,⟨Z2351,Z6174,Z2351,Z2351⟩,⟨(R u124 Z3098 124),Z7093,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3563,(R Z7359 u47 47),(R u65 Z30 65)⟩,⟨Z944,(R Z5080 u86 86),Z944,Z944⟩,⟨(R u117 Z1913 117),(R Z5561 u29 29),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2601,Z6510,Z2601,Z2601⟩⟩,⟨⟨Z244,Z3789,Z7518,Z244⟩,⟨(R Z1180 u95 95),(R (R Z5189 u63 63) u86 86),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨Z2047,(R Z5755 u106 106),Z2047,Z2047⟩,⟨(R u117 Z2752 117),Z6764,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R Z466 u14 14),Z4278,(R Z7760 u47 47),(R Z466 u14 14)⟩,⟨Z1387,(R Z5318 u27 27),Z1387,Z1387⟩,⟨Z2234,Z5982,Z2234,Z2234⟩,⟨(R u121 Z2938 121),Z6964,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u78 Z693 78),Z4600,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1736,(R Z5460 u27 27),Z1736,Z1736⟩,⟨Z2428,Z6246,Z2428,Z2428⟩,⟨(R u128 Z3199 128),(R Z7160 u47 47),(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3641,Z7423,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z978 4),(R (R Z5104 u29 29) u86 86),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1957,(R (R Z5586 u29 29) u63 63),Z1957,Z1957⟩,⟨Z2648,(R Z6557 u47 47),Z2648,Z2648⟩⟩,⟨⟨(R Z328 u79 79),Z3833,Z7633,(R Z328 u79 79)⟩,⟨(R (R Z1234 u86 86) u96 96),(R (R Z5216 u23 23) u27 27),(R (R Z1234 u86 86) u96 96),(R (R Z1234 u86 86) u96 96)⟩,⟨Z2070,(R (R Z5778 u63 63) u106 106),Z2070,Z2070⟩,⟨(R u117 Z2787 117),Z6823,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z546,(R (R Z4382 u29 29) u106 106),(R Z7824 u47 47),Z546⟩,⟨(R u124 Z1436 124),Z5355,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R Z2267 u60 60),Z6046,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u124 (R u121 Z2974 121) 124),Z7018,(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R u31 (R u15 Z711 15) 31),Z4655,(R u31 (R u15 Z711 15) 31),(R u31 (R u15 Z711 15) 31)⟩,⟨Z1790,(R Z5484 u27 27),Z1790,Z1790⟩,⟨Z2454,Z6309,Z2454,Z2454⟩,⟨Z3317,Z7197,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3710,Z7446,(R u68 Z160 68)⟩,⟨(R u68 Z1015 68),(R Z5136 u86 86),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1977,Z5676,Z1977,Z1977⟩,⟨(R Z2691 u60 60),(R Z6644 u47 47),(R Z2691 u60 60),(R Z2691 u60 60)⟩⟩,⟨⟨(R u68 Z361 68),(R Z3970 u63 63),Z7663,(R u68 Z361 68)⟩,⟨Z1296,(R Z5251 u23 23),Z1296,Z1296⟩,⟨(R u121 Z2123 121),Z5819,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2865,Z6886,Z2865,Z2865⟩⟩,⟨⟨(R u68 Z586 68),Z4499,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u78 Z1532 78),(R Z5389 u63 63),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2325,Z6110,Z2325,Z2325⟩,⟨(R u121 Z3041 121),Z7056,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4690 u63 63),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1822 4),(R Z5521 u29 29),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2487,Z6374,Z2487,Z2487⟩,⟨Z3373,Z7242,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3489,Z7301,(R u1 Z16 1)⟩,⟨Z899,(R (R Z5061 u23 23) u86 86),Z899,Z899⟩,⟨Z1865,(R (R Z5546 u29 29) u106 106),Z1865,Z1865⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6456,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u1 Z186 1),Z3759,Z7481,(R u1 Z186 1)⟩,⟨Z1101,(R Z5170 u86 86),Z1101,Z1101⟩,⟨Z2024,(R Z5724 u63 63),Z2024,Z2024⟩,⟨(R u117 Z2739 117),Z6727,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4198 u23 23) u29 29),(R Z7727 u47 47),(R u65 Z427 65)⟩,⟨Z1335,(R Z5290 u23 23),Z1335,Z1335⟩,⟨Z2219,(R Z5862 u63 63),Z2219,Z2219⟩,⟨(R u57 Z2914 57),Z6934,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u78 Z681 78),(R Z4564 u106 106),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u65 Z1694 65),(R (R Z5429 u27 27) u29 29),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2359,Z6193,Z2359,Z2359⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7115 u47 47),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3585,Z7393,(R u65 Z34 65)⟩,⟨Z954,(R (R Z5087 u63 63) u86 86),Z954,Z954⟩,⟨Z1935,(R Z5566 u29 29),Z1935,Z1935⟩,⟨Z2607,(R Z6524 u47 47),Z2607,Z2607⟩⟩,⟨⟨(R Z253 u14 14),Z3797,(R Z7528 u47 47),(R Z253 u14 14)⟩,⟨(R u32 Z1196 32),(R (R Z5198 u23 23) u106 106),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2055,(R Z5761 u106 106),Z2055,Z2055⟩,⟨(R u53 Z2756 53),Z6782,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z493,(R Z4310 u63 63),Z7797,Z493⟩,⟨Z1391,(R Z5325 u27 27),Z1391,Z1391⟩,⟨Z2238,Z5998,Z2238,Z2238⟩,⟨(R u121 Z2942 121),Z6976,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u78 Z697 78),Z4622,(R u78 Z697 78),(R u78 Z697 78)⟩,⟨Z1744,(R (R Z5466 u27 27) u106 106),Z1744,Z1744⟩,⟨Z2433,Z6262,Z2433,Z2433⟩,⟨(R u128 Z3243 128),Z7178,(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3651,Z7429,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z986 4),(R (R Z5109 u29 29) u86 86),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1964,(R Z5662 u63 63),Z1964,Z1964⟩,⟨Z2661,Z6562,Z2661,Z2661⟩⟩,⟨⟨(R Z333 u79 79),Z3861,Z7639,(R Z333 u79 79)⟩,⟨(R u121 Z1265 121),(R (R Z5224 u23 23) u29 29),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2077,(R (R Z5785 u63 63) u106 106),Z2077,Z2077⟩,⟨(R u53 Z2809 53),(R Z6845 u47 47),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4414 u29 29),Z7835,(R u4 Z555 4)⟩,⟨Z1481,Z5366,Z1481,Z1481⟩,⟨(R u124 Z2278 124),Z6061,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u121 Z2981 121),Z7027,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u31 (R u15 Z719 15) 31),Z4660,(R u31 (R u15 Z719 15) 31),(R u31 (R u15 Z719 15) 31)⟩,⟨Z1796,(R Z5489 u27 27),Z1796,Z1796⟩,⟨Z2472,Z6326,Z2472,Z2472⟩,⟨Z3325,Z7205,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3721,(R Z7450 u47 47),(R u68 Z164 68)⟩,⟨(R u53 Z1033 53),(R Z5144 u86 86),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R Z2003 u47 47),Z5685,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u124 Z2700 124),(R Z6662 u47 47),(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4126 u86 86),Z7674,(R u68 Z371 68)⟩,⟨Z1305,(R Z5261 u23 23),Z1305,Z1305⟩,⟨(R Z2131 u106 106),Z5830,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z2883 u64 64),Z6905,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4516 u106 106),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R Z1548 u86 86) u96 96),Z5397,(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨Z2332,Z6126,Z2332,Z2332⟩,⟨(R u124 Z3086 124),Z7072,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u65 Z845 65),Z4701,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u4 Z1831 4),(R Z5525 u29 29),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2491,Z6394,Z2491,Z2491⟩,⟨Z3380,Z7252,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3498,Z7305,(R u65 Z21 65)⟩,⟨Z914,(R (R Z5065 u23 23) u86 86),Z914,Z914⟩,⟨(R u53 Z1885 53),(R Z5551 u29 29),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2576,Z6474,Z2576,Z2576⟩⟩,⟨⟨(R u65 Z208 65),Z3775,Z7499,(R u65 Z208 65)⟩,⟨Z1162,(R Z5174 u86 86),Z1162,Z1162⟩,⟨Z2028,(R Z5737 u63 63),Z2028,Z2028⟩,⟨(R u117 Z2743 117),Z6737,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z436,(R Z4233 u23 23),Z7744,Z436⟩,⟨Z1339,(R (R Z5297 u23 23) u63 63),Z1339,Z1339⟩,⟨Z2223,Z5914,Z2223,Z2223⟩,⟨(R u121 Z2930 121),Z6940,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u78 Z685 78),(R Z4576 u106 106),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1706,(R Z5445 u27 27),Z1706,Z1706⟩,⟨(R u78 Z2378 78),Z6210,(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨Z3158,Z7126,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3617,Z7400,(R u4 (R u1 Z38 1) 4)⟩,⟨Z964,(R (R Z5093 u27 27) u86 86),Z964,Z964⟩,⟨Z1945,(R (R Z5571 u29 29) u63 63),Z1945,Z1945⟩,⟨Z2611,Z6541,Z2611,Z2611⟩⟩,⟨⟨(R u78 Z269 78),Z3808,Z7562,(R u78 Z269 78)⟩,⟨(R Z1205 u23 23),(R Z5206 u23 23),(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨Z2059,(R Z5766 u106 106),Z2059,Z2059⟩,⟨(R u53 Z2760 53),Z6788,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z523,(R (R Z4330 u27 27) u106 106),(R Z7805 u47 47),Z523⟩,⟨(R u32 Z1405 32),(R Z5332 u29 29),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2242,Z6014,Z2242,Z2242⟩,⟨Z2946,Z6986,Z2946,Z2946⟩⟩,⟨⟨(R u78 Z701 78),Z4636,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R Z1762 u106 106),(R (R Z5471 u27 27) u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2441,Z6278,Z2441,Z2441⟩,⟨(R u128 Z3293 128),(R Z7185 u47 47),(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3684,Z7434,(R u4 Z149 4)⟩,⟨(R u68 Z999 68),(R (R (R Z5114 u29 29) u63 63) u86 86),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1968,(R Z5666 u106 106),Z1968,Z1968⟩,⟨Z2666,Z6614,Z2666,Z2666⟩⟩,⟨⟨(R u4 Z340 4),Z3874,Z7645,(R u4 Z340 4)⟩,⟨(R u121 Z1274 121),(R (R Z5228 u23 23) u29 29),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2081,(R Z5801 u63 63),Z2081,Z2081⟩,⟨(R u117 Z2836 117),Z6864,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4420 u29 29) u63 63),(R Z7843 u47 47),(R u4 Z563 4)⟩,⟨(R Z1497 u95 95),(R Z5374 u106 106),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2295,Z6078,Z2295,Z2295⟩,⟨(R u124 (R u121 Z3027 121) 124),(R Z7034 u47 47),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R Z4670 u63 63),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨Z1805,(R Z5494 u27 27),Z1805,Z1805⟩,⟨(R (R Z2478 u47 47) u64 64),(R Z6340 u47 47),(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,⟨Z3341,Z7220,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3727,Z7464,(R u68 Z168 68)⟩,⟨(R u117 Z1067 117),(R (R Z5149 u86 86) u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2008,Z5689,Z2008,Z2008⟩,⟨(R u124 Z2707 124),(R Z6678 u47 47),(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4150 u86 86) u106 106),(R Z7679 u47 47),(R u68 Z378 68)⟩,⟨Z1315,(R Z5266 u23 23),Z1315,Z1315⟩,⟨Z2151,(R Z5837 u63 63),Z2151,Z2151⟩,⟨Z2895,Z6911,Z2895,Z2895⟩⟩,⟨⟨(R u15 Z614 15),Z4535,(R u15 Z614 15),(R u15 Z614 15)⟩,⟨(R u32 (R u31 Z1611 31) 32),Z5406,(R u32 (R u31 Z1611 31) 32),(R u32 (R u31 Z1611 31) 32)⟩,⟨Z2342,Z6142,Z2342,Z2342⟩,⟨(R u128 (R u124 Z3090 124) 128),Z7078,(R u128 (R u124 Z3090 124) 128),(R u128 (R u124 Z3090 124) 128)⟩⟩,⟨⟨Z859,(R Z4708 u63 63),Z859,Z859⟩,⟨(R u4 Z1837 4),(R (R Z5531 u29 29) u63 63),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2495,Z6410,Z2495,Z2495⟩,⟨Z3413,Z7272,Z3413,Z3413⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3422,(R Z7284 u47 47),(R u1 Z8 1)⟩,⟨Z879,(R Z4729 u63 63),Z879,Z879⟩,⟨(R u68 Z1854 68),(R Z5537 u29 29),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u128 Z2500 128),Z6434,(R u128 Z2500 128),(R u128 Z2500 128)⟩⟩,⟨⟨(R u68 Z173 68),Z3735,Z7472,(R u68 Z173 68)⟩,⟨Z1088,(R (R (R Z5156 u63 63) u86 86) u106 106),Z1088,Z1088⟩,⟨Z2013,Z5703,Z2013,Z2013⟩,⟨(R u53 Z2725 53),Z6694,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4181 u86 86),Z7693,(R u1 Z392 1)⟩,⟨Z1322,(R (R Z5275 u23 23) u106 106),Z1322,Z1322⟩,⟨Z2161,(R Z5846 u63 63),Z2161,Z2161⟩,⟨(R u128 Z2900 128),Z6917,(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R u78 Z634 78),(R Z4550 u63 63),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u32 Z1620 32),(R (R Z5419 u27 27) u29 29),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2348,(R Z6160 u47 47),Z2348,Z2348⟩,⟨(R u128 (R u124 Z3095 124) 128),Z7087,(R u128 (R u124 Z3095 124) 128),(R u128 (R u124 Z3095 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3531,Z7339,(R u65 Z27 65)⟩,⟨(R Z941 u27 27),(R (R Z5074 u29 29) u86 86),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u117 Z1907 117),(R Z5557 u29 29),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2598,Z6494,Z2598,Z2598⟩⟩,⟨⟨(R u65 Z219 65),Z3784,(R Z7509 u47 47),(R u65 Z219 65)⟩,⟨(R Z1177 u95 95),(R (R Z5182 u63 63) u86 86),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2038,(R Z5749 u63 63),Z2038,Z2038⟩,⟨(R u117 Z2749 117),Z6758,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R Z462 u14 14),Z4272,Z7755,(R Z462 u14 14)⟩,⟨Z1376,(R (R Z5312 u23 23) u63 63),Z1376,Z1376⟩,⟨Z2230,Z5970,Z2230,Z2230⟩,⟨(R u121 Z2935 121),Z6949,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u78 Z690 78),Z4590,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1729,(R Z5457 u27 27),Z1729,Z1729⟩,⟨(R u78 Z2390 78),Z6226,(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨(R Z3182 u64 64),(R Z7134 u47 47),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3635,Z7409,(R u68 (R u65 Z65 65) 68)⟩,⟨Z970,(R (R Z5100 u27 27) u86 86),Z970,Z970⟩,⟨Z1952,(R (R Z5580 u29 29) u63 63),Z1952,Z1952⟩,⟨Z2635,Z6550,Z2635,Z2635⟩⟩,⟨⟨Z311,Z3829,Z7586,Z311⟩,⟨(R Z1231 u86 86),(R (R (R Z5212 u23 23) u27 27) u106 106),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z2065,(R Z5772 u106 106),Z2065,Z2065⟩,⟨(R u117 Z2782 117),Z6814,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z543,(R (R Z4368 u27 27) u63 63),(R Z7820 u47 47),Z543⟩,⟨(R u124 Z1429 124),Z5352,(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨Z2264,Z6034,Z2264,Z2264⟩,⟨(R u57 Z2955 57),Z6997,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u15 Z707 15),Z4651,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1787,(R (R Z5480 u27 27) u63 63),Z1787,Z1787⟩,⟨(R Z2451 u79 79),Z6298,(R Z2451 u79 79),(R Z2451 u79 79)⟩,⟨(R u128 Z3304 128),Z7194,(R u128 Z3304 128),(R u128 Z3304 128)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3696,(R Z7441 u47 47),(R u4 Z156 4)⟩,⟨(R u68 Z1010 68),(R Z5131 u86 86),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1974,Z5672,Z1974,Z1974⟩,⟨Z2673,Z6634,Z2673,Z2673⟩⟩,⟨⟨(R u4 Z351 4),Z3879,Z7650,(R u4 Z351 4)⟩,⟨Z1282,(R (R Z5248 u23 23) u106 106),Z1282,Z1282⟩,⟨(R u57 Z2095 57),(R Z5816 u63 63),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2847 117),(R Z6878 u47 47),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z580 68),Z4488,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u32 Z1513 32),(R (R Z5381 u63 63) u106 106),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R Z2321 u47 47),Z6094,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R u121 Z3038 121),Z7048,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u78 Z799 78),Z4676,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1816,(R Z5504 u27 27),Z1816,Z1816⟩,⟨Z2484,Z6361,Z2484,Z2484⟩,⟨Z3357,Z7233,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3430,Z7296,(R u1 Z13 1)⟩,⟨Z888,(R (R Z5057 u23 23) u86 86),Z888,Z888⟩,⟨(R u68 Z1862 68),(R (R Z5543 u29 29) u106 106),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6453,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u1 Z180 1),Z3741,Z7477,(R u1 Z180 1)⟩,⟨Z1097,(R Z5165 u86 86),Z1097,Z1097⟩,⟨Z2021,(R Z5713 u106 106),Z2021,Z2021⟩,⟨(R u53 Z2736 53),Z6719,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4187 u63 63) u86 86),Z7719,(R u65 Z421 65)⟩,⟨Z1329,(R (R Z5284 u23 23) u63 63),Z1329,Z1329⟩,⟨(R Z2215 u47 47),(R Z5856 u63 63),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z2904,Z6928,Z2904,Z2904⟩⟩,⟨⟨(R Z651 u79 79),(R Z4558 u106 106),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u1 Z1663 1),(R (R Z5424 u27 27) u29 29),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2353,Z6178,Z2353,Z2353⟩,⟨(R u124 Z3102 124),Z7107,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3566,Z7384,(R u65 Z31 65)⟩,⟨Z948,(R Z5081 u86 86),Z948,Z948⟩,⟨(R u117 Z1914 117),(R Z5562 u29 29),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2602,Z6514,Z2602,Z2602⟩⟩,⟨⟨(R Z249 u14 14),Z3791,Z7520,(R Z249 u14 14)⟩,⟨(R Z1181 u95 95),(R (R Z5192 u63 63) u86 86),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2050,(R Z5757 u106 106),Z2050,Z2050⟩,⟨Z2753,Z6767,Z2753,Z2753⟩⟩,⟨⟨(R u78 Z472 78),Z4288,(R Z7763 u47 47),(R u78 Z472 78)⟩,⟨(R Z1388 u95 95),(R Z5319 u27 27),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2235,Z5986,Z2235,Z2235⟩,⟨(R u121 Z2939 121),Z6967,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u78 Z694 78),Z4606,(R u78 Z694 78),(R u78 Z694 78)⟩,⟨Z1737,(R Z5462 u27 27),Z1737,Z1737⟩,⟨Z2429,Z6250,Z2429,Z2429⟩,⟨(R u128 Z3200 128),(R Z7167 u47 47),(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3642,Z7424,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z980 4),(R (R (R Z5105 u29 29) u86 86) u106 106),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1961,(R Z5653 u106 106),Z1961,Z1961⟩,⟨Z2649,(R Z6558 u47 47),Z2649,Z2649⟩⟩,⟨⟨(R Z329 u79 79),Z3837,Z7635,(R Z329 u79 79)⟩,⟨Z1235,(R (R Z5218 u23 23) u27 27),Z1235,Z1235⟩,⟨Z2072,(R Z5781 u106 106),Z2072,Z2072⟩,⟨(R Z2805 u86 86),Z6825,(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4386 u29 29),Z7825,(R u4 Z548 4)⟩,⟨(R Z1441 u96 96),Z5356,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R Z2268 u60 60),Z6050,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u124 (R u121 Z2976 121) 124),Z7022,(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R u31 (R u15 Z713 15) 31),Z4656,(R u31 (R u15 Z713 15) 31),(R u31 (R u15 Z713 15) 31)⟩,⟨Z1791,(R Z5486 u27 27),Z1791,Z1791⟩,⟨Z2465,Z6310,Z2465,Z2465⟩,⟨Z3319,Z7198,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3712,Z7447,(R u68 Z161 68)⟩,⟨(R u68 Z1016 68),(R (R Z5137 u63 63) u86 86),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1984,Z5678,Z1984,Z1984⟩,⟨(R Z2692 u60 60),Z6646,(R Z2692 u60 60),(R Z2692 u60 60)⟩⟩,⟨⟨(R u68 Z365 68),(R Z3971 u63 63),(R Z7664 u47 47),(R u68 Z365 68)⟩,⟨Z1299,(R Z5254 u23 23),Z1299,Z1299⟩,⟨(R u121 Z2125 121),Z5821,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2878,(R Z6898 u47 47),Z2878,Z2878⟩⟩,⟨⟨(R u68 Z587 68),Z4508,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1533,Z5390,Z1533,Z1533⟩,⟨Z2326,Z6114,Z2326,Z2326⟩,⟨(R u128 (R u124 Z3083 124) 128),Z7068,(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨(R u1 Z817 1),(R Z4692 u63 63),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u4 Z1825 4),(R (R Z5522 u29 29) u106 106),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u128 Z2488 128),Z6378,(R u128 Z2488 128),(R u128 Z2488 128)⟩,⟨Z3375,(R Z7245 u47 47),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3491,Z7302,(R u1 Z17 1)⟩,⟨Z905,(R (R Z5062 u23 23) u86 86),Z905,Z905⟩,⟨Z1871,(R (R Z5547 u29 29) u106 106),Z1871,Z1871⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6462,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u65 Z202 65),Z3761,(R Z7483 u47 47),(R u65 Z202 65)⟩,⟨Z1102,(R (R Z5171 u63 63) u86 86),Z1102,Z1102⟩,⟨Z2025,(R Z5731 u63 63),Z2025,Z2025⟩,⟨(R u117 Z2740 117),(R Z6728 u47 47),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4215 u23 23) u106 106),Z7728,(R u65 Z428 65)⟩,⟨Z1336,(R (R Z5291 u23 23) u63 63),Z1336,Z1336⟩,⟨Z2220,Z5864,Z2220,Z2220⟩,⟨(R u57 Z2917 57),Z6935,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u78 Z682 78),(R Z4567 u106 106),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u65 Z1698 65),(R (R (R Z5430 u27 27) u29 29) u63 63),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2360,Z6194,Z2360,Z2360⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7122,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨Z35,Z3586,(R Z7395 u47 47),Z35⟩,⟨Z956,(R (R Z5090 u27 27) u86 86),Z956,Z956⟩,⟨Z1937,(R Z5567 u29 29),Z1937,Z1937⟩,⟨Z2608,Z6526,Z2608,Z2608⟩⟩,⟨⟨(R Z254 u14 14),Z3799,Z7540,(R Z254 u14 14)⟩,⟨(R u32 Z1197 32),(R Z5200 u23 23),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2056,(R Z5762 u106 106),Z2056,Z2056⟩,⟨(R u53 Z2757 53),Z6783,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u15 Z500 15),(R Z4311 u63 63),(R Z7800 u47 47),(R u15 Z500 15)⟩,⟨(R Z1392 u95 95),(R (R Z5326 u27 27) u63 63),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2239,Z6002,Z2239,Z2239⟩,⟨(R u121 Z2943 121),Z6978,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u78 Z698 78),Z4624,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1750,(R (R Z5467 u27 27) u106 106),Z1750,Z1750⟩,⟨Z2435,Z6266,Z2435,Z2435⟩,⟨(R u128 Z3245 128),Z7182,(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3671,Z7430,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z987 4),(R (R Z5110 u29 29) u86 86),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1965,(R Z5663 u106 106),Z1965,Z1965⟩,⟨Z2662,Z6602,Z2662,Z2662⟩⟩,⟨⟨Z334,Z3866,(R Z7640 u47 47),Z334⟩,⟨(R u121 Z1268 121),(R (R (R Z5225 u23 23) u29 29) u106 106),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2078,(R (R Z5788 u63 63) u106 106),Z2078,Z2078⟩,⟨(R u53 Z2818 53),Z6857,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4417 u29 29) u63 63),(R Z7837 u47 47),(R u4 Z557 4)⟩,⟨Z1490,Z5368,Z1490,Z1490⟩,⟨(R u124 Z2285 124),Z6062,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨Z2999,(R Z7028 u47 47),Z2999,Z2999⟩⟩,⟨⟨(R u31 (R u15 Z722 15) 31),Z4666,(R u31 (R u15 Z722 15) 31),(R u31 (R u15 Z722 15) 31)⟩,⟨Z1797,(R Z5490 u27 27),Z1797,Z1797⟩,⟨(R (R Z2475 u47 47) u64 64),Z6330,(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,⟨Z3331,Z7209,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3722,Z7451,(R u68 Z165 68)⟩,⟨(R u117 Z1062 117),(R Z5146 u86 86),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2004,(R Z5686 u63 63),Z2004,Z2004⟩,⟨(R u124 Z2701 124),(R Z6664 u47 47),(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4128 u86 86),(R Z7675 u47 47),(R u68 Z372 68)⟩,⟨Z1310,(R Z5262 u23 23),Z1310,Z1310⟩,⟨Z2140,(R Z5831 u63 63),Z2140,Z2140⟩,⟨(R Z2885 u64 64),Z6906,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨Z595,Z4524,Z595,Z595⟩,⟨(R u32 (R u31 Z1607 31) 32),Z5399,(R u32 (R u31 Z1607 31) 32),(R u32 (R u31 Z1607 31) 32)⟩,⟨Z2334,Z6129,Z2334,Z2334⟩,⟨(R u124 Z3087 124),Z7074,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4705 u63 63),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u4 Z1833 4),(R Z5527 u29 29),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u128 Z2492 128),Z6402,(R u128 Z2492 128),(R u128 Z2492 128)⟩,⟨Z3382,Z7253,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3500,Z7308,(R u65 Z23 65)⟩,⟨(R Z915 u86 86),(R (R Z5066 u23 23) u86 86),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u53 Z1891 53),(R Z5552 u29 29),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2580,Z6478,Z2580,Z2580⟩⟩,⟨⟨(R u65 Z212 65),Z3776,Z7501,(R u65 Z212 65)⟩,⟨Z1165,(R Z5176 u86 86),Z1165,Z1165⟩,⟨Z2029,Z5738,Z2029,Z2029⟩,⟨(R u117 Z2744 117),Z6740,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z440,(R Z4238 u23 23),(R Z7745 u47 47),Z440⟩,⟨Z1340,(R (R Z5302 u23 23) u63 63),Z1340,Z1340⟩,⟨Z2224,Z5954,Z2224,Z2224⟩,⟨(R u121 Z2931 121),Z6941,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u78 Z686 78),(R Z4582 u106 106),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1712,(R Z5447 u27 27),Z1712,Z1712⟩,⟨Z2382,Z6214,Z2382,Z2382⟩,⟨Z3175,Z7129,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3619,Z7401,(R u4 (R u1 Z39 1) 4)⟩,⟨Z966,(R (R Z5094 u27 27) u86 86),Z966,Z966⟩,⟨Z1946,(R Z5575 u29 29),Z1946,Z1946⟩,⟨Z2613,Z6542,Z2613,Z2613⟩⟩,⟨⟨(R Z277 u86 86),Z3823,Z7567,(R Z277 u86 86)⟩,⟨Z1215,(R (R Z5207 u23 23) u63 63),Z1215,Z1215⟩,⟨Z2060,(R (R Z5767 u63 63) u106 106),Z2060,Z2060⟩,⟨(R u53 Z2761 53),Z6789,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z529,(R Z4342 u27 27),Z7806,Z529⟩,⟨(R u32 Z1406 32),(R Z5333 u29 29),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2243,(R Z6018 u47 47),Z2243,Z2243⟩,⟨(R u57 Z2951 57),Z6987,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u78 Z702 78),Z4642,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R Z1763 u106 106),(R (R (R Z5472 u27 27) u63 63) u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2444,(R Z6282 u47 47),Z2444,Z2444⟩,⟨(R u128 (R u124 Z3295 124) 128),Z7186,(R u128 (R u124 Z3295 124) 128),(R u128 (R u124 Z3295 124) 128)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3686,Z7436,(R u4 Z152 4)⟩,⟨(R u68 Z1002 68),(R Z5127 u86 86),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1969,(R Z5667 u106 106),Z1969,Z1969⟩,⟨Z2667,(R Z6618 u47 47),Z2667,Z2667⟩⟩,⟨⟨(R u4 Z341 4),Z3875,Z7646,(R u4 Z341 4)⟩,⟨(R u121 Z1276 121),(R (R Z5231 u23 23) u29 29),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2082,Z5802,Z2082,Z2082⟩,⟨(R u117 Z2843 117),Z6865,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4475 u106 106),Z7844,(R u4 Z564 4)⟩,⟨Z1498,(R Z5375 u106 106),Z1498,Z1498⟩,⟨(R Z2316 u47 47),Z6082,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R u124 (R u121 Z3028 121) 124),Z7038,(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R Z4671 u63 63),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨Z1808,(R Z5495 u27 27),Z1808,Z1808⟩,⟨(R (R Z2479 u47 47) u64 64),Z6342,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3351,(R Z7224 u47 47),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3729,(R Z7465 u47 47),(R u68 Z169 68)⟩,⟨(R u117 Z1069 117),(R (R Z5150 u86 86) u106 106),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2009,Z5691,Z2009,Z2009⟩,⟨(R u124 Z2709 124),(R Z6680 u47 47),(R u124 Z2709 124),(R u124 Z2709 124)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4154 u86 86),(R Z7682 u47 47),(R u68 Z379 68)⟩,⟨Z1316,(R (R Z5267 u23 23) u63 63),Z1316,Z1316⟩,⟨Z2152,Z5839,Z2152,Z2152⟩,⟨(R u128 Z2896 128),Z6912,(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨(R (R Z624 u14 14) u29 29),Z4538,(R (R Z624 u14 14) u29 29),(R (R Z624 u14 14) u29 29)⟩,⟨(R u32 (R u31 Z1612 31) 32),(R Z5407 u63 63),(R u32 (R u31 Z1612 31) 32),(R u32 (R u31 Z1612 31) 32)⟩,⟨Z2344,Z6146,Z2344,Z2344⟩,⟨(R u128 (R u124 Z3091 124) 128),(R Z7079 u47 47),(R u128 (R u124 Z3091 124) 128),(R u128 (R u124 Z3091 124) 128)⟩⟩,⟨⟨Z864,Z4714,Z864,Z864⟩,⟨(R u4 Z1838 4),(R Z5533 u29 29),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u128 Z2496 128),Z6418,(R u128 Z2496 128),(R u128 Z2496 128)⟩,⟨Z3415,Z7274,Z3415,Z3415⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3424,(R Z7287 u47 47),(R u1 Z9 1)⟩,⟨Z882,(R Z4730 u63 63),Z882,Z882⟩,⟨(R u68 Z1857 68),(R Z5538 u29 29),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2502,(R Z6440 u47 47),Z2502,Z2502⟩⟩,⟨⟨(R u68 Z174 68),Z3737,Z7474,(R u68 Z174 68)⟩,⟨Z1090,(R Z5157 u86 86),Z1090,Z1090⟩,⟨Z2014,(R Z5704 u63 63),Z2014,Z2014⟩,⟨(R u53 Z2728 53),(R Z6702 u47 47),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4182 u86 86),(R Z7694 u47 47),(R u1 Z398 1)⟩,⟨Z1325,(R (R (R Z5276 u23 23) u63 63) u106 106),Z1325,Z1325⟩,⟨Z2189,Z5848,Z2189,Z2189⟩,⟨Z2901,Z6920,Z2901,Z2901⟩⟩,⟨⟨(R u78 Z635 78),(R Z4551 u63 63),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u32 Z1623 32),(R (R Z5420 u27 27) u29 29),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2349,Z6162,Z2349,Z2349⟩,⟨(R u128 (R u124 Z3096 124) 128),Z7089,(R u128 (R u124 Z3096 124) 128),(R u128 (R u124 Z3096 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3534,(R Z7340 u47 47),(R u65 Z28 65)⟩,⟨(R (R Z942 u23 23) u27 27),(R Z5076 u86 86),(R (R Z942 u23 23) u27 27),(R (R Z942 u23 23) u27 27)⟩,⟨(R u117 Z1909 117),(R (R Z5558 u29 29) u63 63),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2599,Z6502,Z2599,Z2599⟩⟩,⟨⟨Z225,Z3786,Z7510,Z225⟩,⟨Z1178,(R (R Z5186 u63 63) u86 86),Z1178,Z1178⟩,⟨Z2040,(R Z5752 u63 63),Z2040,Z2040⟩,⟨(R u117 Z2750 117),(R Z6761 u47 47),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z464,(R Z4275 u106 106),(R Z7756 u47 47),Z464⟩,⟨Z1377,(R (R Z5313 u27 27) u29 29),Z1377,Z1377⟩,⟨Z2232,Z5974,Z2232,Z2232⟩,⟨(R u121 Z2936 121),Z6954,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u78 Z691 78),Z4596,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1734,(R Z5458 u27 27),Z1734,Z1734⟩,⟨(R u78 Z2394 78),Z6234,(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3183,(R Z7155 u47 47),Z3183,Z3183⟩⟩⟩,⟨⟨⟨Z88,Z3637,(R Z7420 u47 47),Z88⟩,⟨(R u4 Z973 4),(R (R (R Z5101 u27 27) u63 63) u86 86),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1954,(R Z5582 u29 29),Z1954,Z1954⟩,⟨Z2639,Z6553,Z2639,Z2639⟩⟩,⟨⟨Z317,Z3830,Z7595,Z317⟩,⟨(R (R Z1232 u86 86) u96 96),(R (R Z5213 u23 23) u27 27),(R (R Z1232 u86 86) u96 96),(R (R Z1232 u86 86) u96 96)⟩,⟨Z2066,(R (R Z5773 u63 63) u106 106),Z2066,Z2066⟩,⟨(R u117 Z2784 117),Z6819,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R Z544 u79 79),(R Z4378 u29 29),Z7821,(R Z544 u79 79)⟩,⟨(R u124 Z1430 124),(R Z5353 u106 106),(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨(R Z2265 u60 60),Z6038,(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨(R u57 Z2956 57),(R Z6998 u47 47),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u31 (R u15 Z708 15) 31),Z4652,(R u31 (R u15 Z708 15) 31),(R u31 (R u15 Z708 15) 31)⟩,⟨Z1788,(R Z5481 u27 27),Z1788,Z1788⟩,⟨(R Z2452 u79 79),Z6302,(R Z2452 u79 79),(R Z2452 u79 79)⟩,⟨(R u128 (R u124 Z3307 124) 128),Z7195,(R u128 (R u124 Z3307 124) 128),(R u128 (R u124 Z3307 124) 128)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3707,Z7442,(R u4 Z157 4)⟩,⟨(R u68 Z1012 68),(R Z5133 u86 86),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1975,Z5673,Z1975,Z1975⟩,⟨Z2689,Z6638,Z2689,Z2689⟩⟩,⟨⟨(R u4 Z352 4),Z3881,Z7661,(R u4 Z352 4)⟩,⟨Z1288,(R Z5249 u23 23),Z1288,Z1288⟩,⟨(R u57 Z2102 57),Z5817,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u117 Z2848 117),Z6879,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u68 Z581 68),Z4491,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u32 Z1515 32),Z5384,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2322,Z6102,Z2322,Z2322⟩,⟨(R u121 Z3039 121),(R Z7050 u47 47),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z4678,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z1817,(R (R Z5505 u27 27) u63 63),Z1817,Z1817⟩,⟨Z2485,Z6362,Z2485,Z2485⟩,⟨Z3359,Z7234,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3441,Z7297,(R u1 Z14 1)⟩,⟨Z892,(R (R (R Z5058 u23 23) u27 27) u86 86),Z892,Z892⟩,⟨(R u68 Z1863 68),(R (R Z5544 u29 29) u106 106),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6454,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u1 Z181 1),Z3756,Z7479,(R u1 Z181 1)⟩,⟨Z1098,(R Z5166 u86 86),Z1098,Z1098⟩,⟨Z2022,(R (R Z5716 u63 63) u106 106),Z2022,Z2022⟩,⟨(R u117 Z2737 117),Z6721,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4188 u63 63) u86 86),(R Z7720 u47 47),(R u65 Z422 65)⟩,⟨Z1330,(R Z5285 u23 23),Z1330,Z1330⟩,⟨Z2216,Z5858,Z2216,Z2216⟩,⟨(R u128 Z2905 128),(R Z6929 u47 47),(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R u78 Z679 78),(R Z4560 u106 106),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u65 Z1689 65),(R (R Z5425 u27 27) u29 29),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2354,Z6182,Z2354,Z2354⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7108,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3581,(R Z7385 u47 47),(R u65 Z32 65)⟩,⟨Z950,(R Z5082 u86 86),Z950,Z950⟩,⟨(R u117 Z1917 117),(R Z5564 u29 29),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2605,Z6518,Z2605,Z2605⟩⟩,⟨⟨(R Z250 u14 14),Z3793,Z7525,(R Z250 u14 14)⟩,⟨Z1182,(R (R Z5194 u23 23) u29 29),Z1182,Z1182⟩,⟨Z2052,(R Z5759 u106 106),Z2052,Z2052⟩,⟨(R u53 Z2754 53),Z6780,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u78 Z478 78),Z4293,Z7764,(R u78 Z478 78)⟩,⟨(R Z1389 u95 95),(R Z5320 u27 27),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2236,Z5989,Z2236,Z2236⟩,⟨(R u121 Z2940 121),Z6971,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u78 Z695 78),Z4608,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1738,(R (R Z5463 u27 27) u63 63),Z1738,Z1738⟩,⟨Z2430,Z6253,Z2430,Z2430⟩,⟨Z3203,Z7173,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3644,Z7426,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z982 4),(R (R Z5106 u29 29) u86 86),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1962,Z5657,Z1962,Z1962⟩,⟨Z2658,(R Z6560 u47 47),Z2658,Z2658⟩⟩,⟨⟨Z330,Z3839,Z7637,Z330⟩,⟨(R u57 Z1244 57),(R (R Z5220 u23 23) u27 27),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2073,(R (R Z5782 u63 63) u106 106),Z2073,Z2073⟩,⟨Z2806,(R Z6826 u47 47),Z2806,Z2806⟩⟩,⟨⟨(R u4 Z551 4),(R Z4394 u29 29),(R Z7827 u47 47),(R u4 Z551 4)⟩,⟨Z1478,Z5359,Z1478,Z1478⟩,⟨(R u124 Z2274 124),Z6054,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u121 Z2977 121),Z7023,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u15 Z716 15),Z4658,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1793,(R (R Z5487 u27 27) u63 63),Z1793,Z1793⟩,⟨Z2467,Z6318,Z2467,Z2467⟩,⟨Z3321,(R Z7199 u47 47),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3713,Z7448,(R u68 Z162 68)⟩,⟨Z1018,(R Z5140 u86 86),Z1018,Z1018⟩,⟨(R Z1998 u47 47),(R Z5679 u63 63),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u124 Z2694 124),Z6654,(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4122 u23 23) u86 86),(R Z7670 u47 47),(R u68 Z366 68)⟩,⟨Z1300,(R Z5256 u23 23),Z1300,Z1300⟩,⟨(R u121 Z2126 121),(R Z5822 u63 63),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z2880 u64 64),Z6901,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4510 u63 63),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u78 Z1536 78),Z5395,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2328,Z6118,Z2328,Z2328⟩,⟨(R u128 (R u124 Z3084 124) 128),Z7070,(R u128 (R u124 Z3084 124) 128),(R u128 (R u124 Z3084 124) 128)⟩⟩,⟨⟨(R u65 Z840 65),Z4693,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1827 4),(R Z5523 u29 29),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2489,Z6382,Z2489,Z2489⟩,⟨Z3376,Z7246,Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3493,Z7303,(R u1 Z18 1)⟩,⟨(R Z911 u86 86),(R (R (R Z5063 u23 23) u86 86) u106 106),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R u53 Z1874 53),(R (R Z5549 u29 29) u106 106),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6466,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u65 Z206 65),Z3762,Z7484,(R u65 Z206 65)⟩,⟨Z1158,(R Z5172 u86 86),Z1158,Z1158⟩,⟨Z2026,Z5732,Z2026,Z2026⟩,⟨(R u117 Z2741 117),Z6733,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4226 u23 23),(R Z7730 u47 47),(R u65 Z430 65)⟩,⟨Z1337,(R Z5294 u23 23),Z1337,Z1337⟩,⟨Z2221,(R Z5868 u63 63),Z2221,Z2221⟩,⟨(R u57 Z2928 57),Z6936,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4569 u106 106),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u65 Z1700 65),(R Z5443 u27 27),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2362,Z6202,Z2362,Z2362⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7123,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3587,Z7398,(R u4 (R u1 Z36 1) 4)⟩,⟨Z958,(R (R Z5091 u27 27) u86 86),Z958,Z958⟩,⟨Z1939,(R Z5568 u29 29),Z1939,Z1939⟩,⟨Z2609,Z6537,Z2609,Z2609⟩⟩,⟨⟨(R u78 Z256 78),Z3800,Z7553,(R u78 Z256 78)⟩,⟨(R u32 Z1200 32),(R Z5201 u23 23),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2057,(R Z5763 u106 106),Z2057,Z2057⟩,⟨(R u53 Z2758 53),Z6786,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z517 u27 27),(R Z4327 u27 27),Z7801,(R Z517 u27 27)⟩,⟨(R Z1393 u95 95),(R Z5329 u29 29),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2240,Z6006,Z2240,Z2240⟩,⟨(R u121 Z2944 121),(R Z6979 u47 47),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u78 Z699 78),Z4629,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R Z1760 u106 106),(R (R Z5468 u27 27) u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2438,Z6270,Z2438,Z2438⟩,⟨(R Z3263 u95 95),Z7183,(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3675,(R Z7431 u47 47),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z989 4),(R (R Z5111 u29 29) u86 86),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1966,(R Z5664 u106 106),Z1966,Z1966⟩,⟨Z2663,Z6606,Z2663,Z2663⟩⟩,⟨⟨(R u4 Z335 4),Z3868,Z7641,(R u4 Z335 4)⟩,⟨(R u121 Z1270 121),(R (R Z5226 u23 23) u29 29),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2079,(R Z5795 u63 63),Z2079,Z2079⟩,⟨(R u117 Z2833 117),(R Z6860 u47 47),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4418 u29 29) u63 63),Z7838,(R u4 Z560 4)⟩,⟨(R Z1495 u95 95),Z5369,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u124 Z2287 124),Z6070,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R u57 Z3013 57),(R Z7031 u47 47),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z758,Z4668,Z758,Z758⟩,⟨Z1802,(R Z5492 u27 27),Z1802,Z1802⟩,⟨(R Z2476 u47 47),Z6334,(R Z2476 u47 47),(R Z2476 u47 47)⟩,⟨Z3337,(R Z7212 u47 47),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3725,Z7462,(R u68 Z166 68)⟩,⟨(R u117 Z1064 117),(R (R Z5147 u63 63) u86 86),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2005,Z5687,Z2005,Z2005⟩,⟨(R u124 Z2703 124),Z6666,(R u124 Z2703 124),(R u124 Z2703 124)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4143 u86 86),Z7676,(R u68 Z373 68)⟩,⟨Z1313,(R Z5263 u23 23),Z1313,Z1313⟩,⟨Z2147,Z5833,Z2147,Z2147⟩,⟨(R u128 Z2893 128),Z6907,(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨Z599,Z4528,Z599,Z599⟩,⟨(R u32 (R u31 Z1608 31) 32),Z5401,(R u32 (R u31 Z1608 31) 32),(R u32 (R u31 Z1608 31) 32)⟩,⟨Z2336,Z6130,Z2336,Z2336⟩,⟨(R u124 Z3088 124),Z7076,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u65 Z851 65),(R Z4706 u63 63),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u4 Z1834 4),(R Z5528 u29 29),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2493,Z6406,Z2493,Z2493⟩,⟨Z3384,(R Z7254 u47 47),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3505,Z7333,(R u65 Z24 65)⟩,⟨(R Z916 u86 86),(R (R Z5067 u23 23) u86 86),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R u117 Z1900 117),(R Z5553 u29 29),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2581,(R Z6482 u47 47),Z2581,Z2581⟩⟩,⟨⟨(R u65 Z213 65),Z3778,Z7502,(R u65 Z213 65)⟩,⟨Z1167,(R (R Z5177 u63 63) u86 86),Z1167,Z1167⟩,⟨Z2030,(R Z5742 u63 63),Z2030,Z2030⟩,⟨(R u117 Z2745 117),Z6742,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z450,(R Z4246 u23 23),Z7750,Z450⟩,⟨Z1369,(R Z5303 u23 23),Z1369,Z1369⟩,⟨Z2225,Z5958,Z2225,Z2225⟩,⟨(R u121 Z2932 121),Z6942,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u78 Z687 78),(R Z4584 u106 106),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1720,(R Z5448 u27 27),Z1720,Z1720⟩,⟨(R u78 Z2383 78),Z6218,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨(R Z3179 u64 64),Z7131,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3620,Z7406,(R u68 (R u65 Z62 65) 68)⟩,⟨Z967,(R (R Z5095 u27 27) u86 86),Z967,Z967⟩,⟨Z1949,(R (R Z5576 u29 29) u63 63),Z1949,Z1949⟩,⟨Z2622,Z6545,Z2622,Z2622⟩⟩,⟨⟨Z281,Z3826,Z7568,Z281⟩,⟨Z1218,(R (R (R Z5208 u23 23) u27 27) u29 29),Z1218,Z1218⟩,⟨Z2061,(R Z5768 u106 106),Z2061,Z2061⟩,⟨(R u53 Z2762 53),(R Z6790 u47 47),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z535,(R Z4344 u27 27),Z7810,Z535⟩,⟨(R (R Z1418 u27 27) u60 60),(R Z5334 u29 29),(R (R Z1418 u27 27) u60 60),(R (R Z1418 u27 27) u60 60)⟩,⟨Z2247,(R Z6020 u47 47),Z2247,Z2247⟩,⟨(R u57 Z2952 57),(R Z6989 u47 47),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u78 Z703 78),Z4644,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R Z1764 u106 106),(R Z5475 u27 27),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2448,(R Z6284 u47 47),Z2448,Z2448⟩,⟨(R u128 (R u124 Z3296 124) 128),Z7190,(R u128 (R u124 Z3296 124) 128),(R u128 (R u124 Z3296 124) 128)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3690,Z7438,(R u4 Z153 4)⟩,⟨(R u68 Z1004 68),(R (R Z5128 u86 86) u106 106),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1971,(R Z5668 u106 106),Z1971,Z1971⟩,⟨Z2669,(R Z6620 u47 47),Z2669,Z2669⟩⟩,⟨⟨(R u4 Z345 4),Z3876,Z7647,(R u4 Z345 4)⟩,⟨(R u121 Z1277 121),(R (R Z5233 u23 23) u29 29),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2083,(R Z5806 u63 63),Z2083,Z2083⟩,⟨(R u117 Z2844 117),Z6869,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4476 u106 106),(R Z7849 u47 47),(R u4 Z566 4)⟩,⟨(R Z1499 u95 95),(R Z5376 u106 106),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R Z2318 u47 47),Z6086,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u124 (R u121 Z3029 121) 124),Z7041,(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩,⟨⟨(R u32 Z777 32),(R Z4672 u63 63),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1813,(R Z5497 u27 27),Z1813,Z1813⟩,⟨(R Z2480 u64 64),Z6350,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3352,Z7227,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3730,Z7466,(R u68 Z170 68)⟩,⟨(R Z1070 u86 86),(R (R Z5151 u86 86) u106 106),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2010,(R Z5692 u63 63),Z2010,Z2010⟩,⟨(R u124 Z2710 124),Z6682,(R u124 Z2710 124),(R u124 Z2710 124)⟩⟩,⟨⟨Z384,(R Z4167 u86 86),Z7683,Z384⟩,⟨Z1317,(R (R Z5269 u23 23) u106 106),Z1317,Z1317⟩,⟨Z2154,Z5841,Z2154,Z2154⟩,⟨Z2897,Z6913,Z2897,Z2897⟩⟩,⟨⟨(R u78 Z631 78),Z4540,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u32 (R u31 Z1614 31) 32),(R Z5411 u63 63),(R u32 (R u31 Z1614 31) 32),(R u32 (R u31 Z1614 31) 32)⟩,⟨Z2345,Z6150,Z2345,Z2345⟩,⟨(R u124 Z3092 124),Z7080,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z869,Z4716,Z869,Z869⟩,⟨(R u68 Z1848 68),(R Z5534 u29 29),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u128 Z2497 128),Z6422,(R u128 Z2497 128),(R u128 Z2497 128)⟩,⟨Z3417,(R Z7275 u47 47),Z3417,Z3417⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3427,(R Z7290 u47 47),(R u1 Z11 1)⟩,⟨Z885,(R Z4731 u63 63),Z885,Z885⟩,⟨(R u68 Z1859 68),(R Z5540 u29 29),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6442,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨Z175,Z3738,Z7475,Z175⟩,⟨Z1093,(R Z5163 u86 86),Z1093,Z1093⟩,⟨Z2016,(R Z5707 u63 63),Z2016,Z2016⟩,⟨(R u53 Z2729 53),(R Z6704 u47 47),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4185 u63 63) u86 86),Z7695,(R u65 Z415 65)⟩,⟨Z1326,(R Z5278 u23 23),Z1326,Z1326⟩,⟨Z2198,(R Z5849 u63 63),Z2198,Z2198⟩,⟨(R u128 Z2902 128),Z6921,(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨Z644,(R Z4552 u63 63),Z644,Z644⟩,⟨(R (R u32 Z1632 32) u64 64),(R (R (R Z5421 u27 27) u29 29) u106 106),(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨Z2350,Z6170,Z2350,Z2350⟩,⟨(R u128 (R u124 Z3097 124) 128),Z7091,(R u128 (R u124 Z3097 124) 128),(R u128 (R u124 Z3097 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3550,(R Z7350 u47 47),(R u65 Z29 65)⟩,⟨(R (R Z943 u23 23) u27 27),(R (R Z5078 u86 86) u106 106),(R (R Z943 u23 23) u27 27),(R (R Z943 u23 23) u27 27)⟩,⟨(R u117 Z1911 117),(R Z5559 u29 29),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2600,Z6506,Z2600,Z2600⟩⟩,⟨⟨Z228,Z3787,Z7516,Z228⟩,⟨(R Z1179 u95 95),(R Z5188 u86 86),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z2044,(R Z5753 u106 106),Z2044,Z2044⟩,⟨(R u117 Z2751 117),Z6762,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z465 u14 14),(R Z4276 u106 106),Z7759,(R Z465 u14 14)⟩,⟨Z1381,(R (R Z5317 u27 27) u106 106),Z1381,Z1381⟩,⟨Z2233,Z5978,Z2233,Z2233⟩,⟨(R u121 Z2937 121),Z6961,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u78 Z692 78),Z4598,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1735,(R Z5459 u27 27),Z1735,Z1735⟩,⟨(R Z2395 u106 106),Z6238,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R u128 Z3197 128),Z7159,(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3639,Z7421,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z976 4),(R (R Z5103 u29 29) u86 86),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1955,(R (R Z5583 u29 29) u63 63),Z1955,Z1955⟩,⟨Z2647,Z6554,Z2647,Z2647⟩⟩,⟨⟨Z323,Z3831,(R Z7620 u47 47),Z323⟩,⟨(R Z1233 u96 96),(R (R Z5215 u23 23) u27 27),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2068,(R Z5777 u106 106),Z2068,Z2068⟩,⟨(R u117 Z2785 117),Z6821,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R Z545 u79 79),(R Z4380 u29 29),Z7823,(R Z545 u79 79)⟩,⟨(R u124 Z1435 124),Z5354,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R Z2266 u60 60),Z6042,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u124 (R u121 Z2973 121) 124),(R Z7013 u47 47),(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R u15 Z710 15),Z4653,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1789,(R Z5482 u27 27),Z1789,Z1789⟩,⟨(R Z2453 u79 79),Z6306,(R Z2453 u79 79),(R Z2453 u79 79)⟩,⟨(R u128 (R Z3314 u96 96) 128),Z7196,(R u128 (R Z3314 u96 96) 128),(R u128 (R Z3314 u96 96) 128)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3708,Z7445,(R u4 Z158 4)⟩,⟨(R u68 Z1013 68),(R Z5134 u86 86),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1976,Z5675,Z1976,Z1976⟩,⟨(R Z2690 u60 60),(R Z6642 u47 47),(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨(R u4 Z353 4),Z3954,Z7662,(R u4 Z353 4)⟩,⟨Z1291,(R Z5250 u23 23),Z1291,Z1291⟩,⟨(R u121 Z2121 121),Z5818,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2859,Z6884,Z2859,Z2859⟩⟩,⟨⟨(R u68 Z583 68),Z4493,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1518,Z5388,Z1518,Z1518⟩,⟨Z2323,Z6106,Z2323,Z2323⟩,⟨(R u121 Z3040 121),Z7053,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨Z811,Z4679,Z811,Z811⟩,⟨Z1818,(R (R Z5508 u27 27) u63 63),Z1818,Z1818⟩,⟨(R u128 Z2486 128),Z6370,(R u128 Z2486 128),(R u128 Z2486 128)⟩,⟨Z3372,(R Z7235 u47 47),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3488,Z7299,(R u1 Z15 1)⟩,⟨Z894,(R (R (R Z5059 u23 23) u29 29) u86 86),Z894,Z894⟩,⟨(R u68 Z1864 68),(R (R Z5545 u29 29) u106 106),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6455,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u1 Z182 1),Z3758,(R Z7480 u47 47),(R u1 Z182 1)⟩,⟨Z1100,(R Z5168 u86 86),Z1100,Z1100⟩,⟨Z2023,Z5721,Z2023,Z2023⟩,⟨(R u117 Z2738 117),Z6725,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4190 u23 23),(R Z7724 u47 47),(R u65 Z424 65)⟩,⟨Z1331,(R Z5288 u23 23),Z1331,Z1331⟩,⟨Z2217,(R Z5859 u63 63),Z2217,Z2217⟩,⟨Z2908,Z6930,Z2908,Z2908⟩⟩,⟨⟨(R u78 Z680 78),(R Z4562 u106 106),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u65 Z1692 65),(R (R Z5427 u27 27) u29 29),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2356,Z6186,Z2356,Z2356⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7114,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3582,(R Z7392 u47 47),(R u65 Z33 65)⟩,⟨Z952,(R Z5084 u86 86),Z952,Z952⟩,⟨Z1924,(R (R Z5565 u29 29) u63 63),Z1924,Z1924⟩,⟨Z2606,(R Z6522 u47 47),Z2606,Z2606⟩⟩,⟨⟨Z251,Z3794,Z7527,Z251⟩,⟨(R u32 Z1193 32),(R Z5196 u23 23),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2053,(R (R Z5760 u63 63) u106 106),Z2053,Z2053⟩,⟨(R u53 Z2755 53),Z6781,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4309 u63 63),(R Z7766 u47 47),(R Z490 u106 106)⟩,⟨(R Z1390 u95 95),(R Z5321 u27 27),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2237,Z5990,Z2237,Z2237⟩,⟨(R u121 Z2941 121),Z6972,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u78 Z696 78),(R Z4620 u63 63),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1741,(R (R Z5465 u27 27) u106 106),Z1741,Z1741⟩,⟨Z2432,Z6254,Z2432,Z2432⟩,⟨Z3209,Z7176,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3649,Z7428,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z984 4),(R (R Z5108 u29 29) u86 86),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1963,Z5661,Z1963,Z1963⟩,⟨Z2660,Z6561,Z2660,Z2660⟩⟩,⟨⟨(R Z332 u79 79),Z3854,Z7638,(R Z332 u79 79)⟩,⟨(R u57 Z1245 57),(R (R (R Z5221 u23 23) u27 27) u63 63),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2076,(R Z5784 u106 106),Z2076,Z2076⟩,⟨(R u53 Z2807 53),Z6829,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4396 u29 29),(R Z7834 u47 47),(R u4 Z554 4)⟩,⟨Z1479,(R Z5362 u63 63),Z1479,Z1479⟩,⟨(R u124 Z2276 124),Z6058,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u121 Z2979 121),(R Z7024 u47 47),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u31 (R u15 Z717 15) 31),Z4659,(R u31 (R u15 Z717 15) 31),(R u31 (R u15 Z717 15) 31)⟩,⟨Z1794,(R Z5488 u27 27),Z1794,Z1794⟩,⟨Z2469,Z6322,Z2469,Z2469⟩,⟨Z3323,Z7200,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3719,Z7449,(R u68 Z163 68)⟩,⟨Z1023,(R Z5141 u86 86),Z1023,Z1023⟩,⟨(R Z2001 u47 47),Z5680,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u124 Z2697 124),Z6658,(R u124 Z2697 124),(R u124 Z2697 124)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4124 u23 23) u86 86),Z7673,(R u68 Z367 68)⟩,⟨Z1302,(R (R Z5257 u23 23) u63 63),Z1302,Z1302⟩,⟨(R u121 Z2128 121),(R Z5827 u63 63),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z2881 u64 64),Z6902,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4512 u63 63),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u78 Z1545 78),(R Z5396 u63 63),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2330,Z6122,Z2330,Z2330⟩,⟨(R u128 (R u124 Z3085 124) 128),Z7071,(R u128 (R u124 Z3085 124) 128),(R u128 (R u124 Z3085 124) 128)⟩⟩,⟨⟨(R u65 Z843 65),Z4696,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u4 Z1828 4),(R Z5524 u29 29),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u128 Z2490 128),Z6386,(R u128 Z2490 128),(R u128 Z2490 128)⟩,⟨Z3378,Z7251,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3495,(R Z7304 u47 47),(R u65 Z20 65)⟩,⟨(R Z913 u86 86),(R (R Z5064 u23 23) u86 86),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u53 Z1879 53),(R (R (R Z5550 u29 29) u63 63) u106 106),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2560,Z6470,Z2560,Z2560⟩⟩,⟨⟨(R u65 Z207 65),Z3763,(R Z7486 u47 47),(R u65 Z207 65)⟩,⟨Z1161,(R Z5173 u86 86),Z1161,Z1161⟩,⟨Z2027,Z5734,Z2027,Z2027⟩,⟨(R u117 Z2742 117),Z6734,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4228 u23 23),Z7743,(R u65 Z431 65)⟩,⟨Z1338,(R Z5296 u23 23),Z1338,Z1338⟩,⟨Z2222,(R Z5871 u63 63),Z2222,Z2222⟩,⟨(R u57 Z2929 57),Z6939,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u78 Z684 78),(R Z4574 u106 106),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u65 Z1703 65),(R (R Z5444 u27 27) u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2365,Z6206,Z2365,Z2365⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7124,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3613,Z7399,(R u4 (R u1 Z37 1) 4)⟩,⟨Z961,(R (R (R Z5092 u27 27) u86 86) u106 106),Z961,Z961⟩,⟨Z1942,(R Z5570 u29 29),Z1942,Z1942⟩,⟨Z2610,Z6538,Z2610,Z2610⟩⟩,⟨⟨(R u78 Z263 78),Z3806,Z7557,(R u78 Z263 78)⟩,⟨(R u32 Z1202 32),(R Z5204 u23 23),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2058,(R Z5764 u106 106),Z2058,Z2058⟩,⟨(R u53 Z2759 53),Z6787,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z522,(R Z4328 u27 27),Z7803,Z522⟩,⟨Z1394,(R (R Z5330 u29 29) u106 106),Z1394,Z1394⟩,⟨Z2241,Z6010,Z2241,Z2241⟩,⟨(R u121 Z2945 121),Z6985,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u78 Z700 78),Z4634,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1761,(R (R Z5469 u27 27) u106 106),Z1761,Z1761⟩,⟨Z2439,Z6274,Z2439,Z2439⟩,⟨(R u128 (R u124 Z3291 124) 128),Z7184,(R u128 (R u124 Z3291 124) 128),(R u128 (R u124 Z3291 124) 128)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3680,Z7432,(R u4 Z145 4)⟩,⟨(R u4 Z990 4),(R (R Z5113 u29 29) u86 86),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1967,(R Z5665 u106 106),Z1967,Z1967⟩,⟨Z2665,Z6610,Z2665,Z2665⟩⟩,⟨⟨(R u4 Z339 4),Z3873,Z7644,(R u4 Z339 4)⟩,⟨(R u121 Z1271 121),(R (R Z5227 u23 23) u29 29),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2080,Z5797,Z2080,Z2080⟩,⟨(R u117 Z2835 117),Z6861,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4419 u29 29) u63 63),(R Z7840 u47 47),(R u4 Z561 4)⟩,⟨(R Z1496 u95 95),(R Z5372 u63 63),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R Z2290 u106 106),Z6074,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u124 (R u121 Z3026 121) 124),Z7032,(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R Z4669 u63 63),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨Z1803,(R (R Z5493 u27 27) u63 63),Z1803,Z1803⟩,⟨(R (R Z2477 u47 47) u64 64),(R Z6338 u47 47),(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,⟨Z3339,Z7217,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3726,Z7463,(R u68 Z167 68)⟩,⟨(R u117 Z1065 117),(R (R Z5148 u86 86) u106 106),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2007,Z5688,Z2007,Z2007⟩,⟨(R u124 Z2706 124),Z6674,(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4144 u86 86),Z7678,(R u68 Z377 68)⟩,⟨Z1314,(R Z5264 u23 23),Z1314,Z1314⟩,⟨Z2149,(R Z5834 u63 63),Z2149,Z2149⟩,⟨(R u128 Z2894 128),Z6910,(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R u15 Z612 15),Z4533,(R u15 Z612 15),(R u15 Z612 15)⟩,⟨(R u32 (R u31 Z1609 31) 32),(R Z5402 u63 63),(R u32 (R u31 Z1609 31) 32),(R u32 (R u31 Z1609 31) 32)⟩,⟨Z2339,Z6138,Z2339,Z2339⟩,⟨(R u128 (R u124 Z3089 124) 128),Z7077,(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨(R u65 Z854 65),(R Z4707 u63 63),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u4 Z1836 4),(R Z5530 u29 29),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u128 Z2494 128),Z6409,(R u128 Z2494 128),(R u128 Z2494 128)⟩,⟨Z3412,(R Z7269 u47 47),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3506,Z7337,(R u65 Z25 65)⟩,⟨Z917,(R (R Z5071 u23 23) u86 86),Z917,Z917⟩,⟨(R u117 Z1903 117),(R Z5554 u29 29),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2582,Z6486,Z2582,Z2582⟩⟩,⟨⟨(R u65 Z214 65),Z3780,Z7506,(R u65 Z214 65)⟩,⟨Z1174,(R Z5179 u86 86),Z1174,Z1174⟩,⟨Z2032,(R Z5746 u63 63),Z2032,Z2032⟩,⟨(R u117 Z2747 117),Z6748,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z456,(R (R Z4250 u23 23) u63 63),(R Z7751 u47 47),Z456⟩,⟨Z1370,(R Z5308 u23 23),Z1370,Z1370⟩,⟨Z2226,Z5962,Z2226,Z2226⟩,⟨(R u121 Z2933 121),(R Z6943 u47 47),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u78 Z688 78),(R (R Z4586 u63 63) u106 106),(R u78 Z688 78),(R u78 Z688 78)⟩,⟨Z1724,(R Z5450 u27 27),Z1724,Z1724⟩,⟨(R u78 Z2384 78),(R Z6222 u47 47),(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨(R Z3180 u64 64),Z7132,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3632,Z7407,(R u68 (R u65 Z63 65) 68)⟩,⟨Z968,(R (R Z5096 u27 27) u86 86),Z968,Z968⟩,⟨Z1950,(R Z5577 u29 29),Z1950,Z1950⟩,⟨Z2623,Z6546,Z2623,Z2623⟩⟩,⟨⟨(R u15 Z290 15),Z3827,Z7574,(R u15 Z290 15)⟩,⟨(R (R Z1229 u86 86) u96 96),(R (R Z5210 u23 23) u27 27),(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨Z2062,(R Z5769 u106 106),Z2062,Z2062⟩,⟨(R u53 Z2763 53),Z6791,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z540 u79 79),(R Z4349 u27 27),(R Z7812 u47 47),(R Z540 u79 79)⟩,⟨Z1423,(R Z5338 u29 29),Z1423,Z1423⟩,⟨Z2253,Z6022,Z2253,Z2253⟩,⟨(R u57 Z2953 57),Z6990,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u78 Z704 78),(R Z4646 u63 63),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1765,(R Z5477 u27 27),Z1765,Z1765⟩,⟨(R Z2449 u79 79),Z6286,(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨(R u128 (R u124 Z3301 124) 128),Z7191,(R u128 (R u124 Z3301 124) 128),(R u128 (R u124 Z3301 124) 128)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3691,Z7439,(R u4 Z154 4)⟩,⟨(R u68 Z1006 68),(R Z5129 u86 86),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1972,(R Z5670 u106 106),Z1972,Z1972⟩,⟨Z2670,Z6622,Z2670,Z2670⟩⟩,⟨⟨(R u4 Z346 4),Z3877,Z7648,(R u4 Z346 4)⟩,⟨(R u121 Z1279 121),(R (R (R Z5234 u23 23) u29 29) u63 63),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2086 57),Z5812,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 Z2845 117),(R Z6871 u47 47),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z574 68),Z4479,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1500,(R Z5378 u106 106),Z1500,Z1500⟩,⟨(R Z2319 u47 47),(R Z6090 u47 47),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u121 Z3036 121),Z7042,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u32 Z778 32),Z4673,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨Z1814,(R (R Z5498 u27 27) u63 63),Z1814,Z1814⟩,⟨Z2481,Z6354,Z2481,Z2481⟩,⟨Z3353,Z7228,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3732,Z7470,(R u68 Z171 68)⟩,⟨Z1082,(R (R Z5153 u86 86) u106 106),Z1082,Z1082⟩,⟨Z2011,(R Z5697 u63 63),Z2011,Z2011⟩,⟨Z2715,(R Z6690 u47 47),Z2715,Z2715⟩⟩,⟨⟨Z387,(R Z4169 u86 86),Z7691,Z387⟩,⟨Z1319,(R (R Z5270 u23 23) u106 106),Z1319,Z1319⟩,⟨Z2157,(R Z5842 u63 63),Z2157,Z2157⟩,⟨Z2898,(R Z6914 u47 47),Z2898,Z2898⟩⟩,⟨⟨(R u78 Z632 78),Z4548,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u32 Z1617 32),(R Z5414 u63 63),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2346,Z6154,Z2346,Z2346⟩,⟨(R u124 Z3093 124),Z7083,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z875,(R Z4718 u63 63),Z875,Z875⟩,⟨(R u68 Z1851 68),(R Z5535 u29 29),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2498,Z6426,Z2498,Z2498⟩,⟨Z3418,Z7279,Z3418,Z3418⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40771 ok40771)
