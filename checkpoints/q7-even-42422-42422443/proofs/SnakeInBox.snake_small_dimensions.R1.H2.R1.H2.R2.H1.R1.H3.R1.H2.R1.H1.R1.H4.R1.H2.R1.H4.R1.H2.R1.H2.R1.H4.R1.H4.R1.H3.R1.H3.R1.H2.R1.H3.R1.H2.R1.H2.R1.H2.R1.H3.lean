import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def s32740 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3195205) (lf 6936804516513626652694) (lf 90117)) (node (lf 55528894308389) (lf 8322121733) (lf 55528894308389) (lf 55528894308389)) (node (lf 1630279) (lf 9150620984139798331438) (lf 1630279) (lf 1630279)) (node (lf 9224444023323630321834) (lf 1022431474555158548) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1384581) (lf 3424627) (lf 8191147092427720228900) (lf 1384581)) (node (lf 33538393350181) (lf 126452897906790) (lf 33538393350181) (lf 33538393350181)) (node (lf 62127843434569) (lf 100062269636662) (lf 62127843434569) (lf 62127843434569)) (node (lf 2023669) (lf 140754334023716) (lf 2023669) (lf 2023669))) (node (node (lf 14027071633) (lf 139648581017726) (lf 8191246184813662093372) (lf 14027071633)) (node (lf 16174686353) (lf 102265185402938) (lf 16174686353) (lf 16174686353)) (node (lf 9076770979996205891734) (lf 117654455763020) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 141303956054201) (lf 140752723771472) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1270046982567772170) (lf 126450682724357) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 12685107379) (lf 9371765739143089799212) (lf 12685107379) (lf 12685107379)) (node (lf 108203214782563297027211302) (lf 1144050653250650202) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3227925) (lf 1153022669206519822) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1138823) (lf 3457359) (lf 1153011674895384602) (lf 1138823)) (node (lf 88859811084653856798556166) (lf 131950321729614) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4899528773) (lf 102260621656116) (lf 4899528773) (lf 4899528773)) (node (lf 7584211023) (lf 1022439171270885398) (lf 7584211023) (lf 7584211023))) (node (node (lf 2885902347) (lf 3506557) (lf 7969786164642314584102) (lf 2885902347)) (node (lf 103915460010125) (lf 139646433460229) (lf 103915460010125) (lf 103915460010125)) (node (lf 6107586579) (lf 100063880364086) (lf 6107586579) (lf 6107586579)) (node (lf 2007157) (lf 1022431476434206768) (lf 2007157) (lf 2007157))) (node (node (lf 14161207443) (lf 1035922479140667399) (lf 1153040265150922822) (lf 14161207443)) (node (lf 93091568025198314593337364) (lf 10604216398) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16711884953) (lf 131949717749836) (lf 16711884953) (lf 16711884953)) (node (lf 14020088513050675347516) (lf 1153002877862707212) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1548443) (lf 100064484245558) (lf 1548443) (lf 1548443)) (node (lf 1532079) (lf 9150620983040286703660) (lf 1532079) (lf 1532079)) (node (lf 66527500755017) (lf 1144040757646032998) (lf 66527500755017) (lf 66527500755017)) (node (lf 3277089) (lf 7674539170375017906196) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1155205) (lf 3539291) (lf 7969741125347505913888) (lf 1155205)) (node (lf 3825541157) (lf 117656670666838) (lf 3825541157) (lf 3825541157)) (node (lf 15638012101) (lf 139646433083444) (lf 15638012101) (lf 15638012101)) (node (lf 62129454063665) (lf 140752723329050) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 11610988683) (lf 117656804573189) (lf 1153049059096592422) (lf 11610988683)) (node (lf 11142328842320922066958) (lf 95668115456046) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 1613973) (lf 963872580610654266) (lf 1613973) (lf 1613973)) (node (lf 7986798679) (lf 1044959920468590648) (lf 7986798679) (lf 7986798679))) (node (node (lf 118208171532435) (lf 837765192095219717) (lf 118208171532435) (lf 118208171532435)) (node (lf 12282388631) (lf 10604216420) (lf 12282388631) (lf 12282388631)) (node (lf 69825364451415) (lf 131948912345166) (lf 69825364451415) (lf 69825364451415)) (node (lf 17249067257) (lf 1153022669072302092) (lf 17249067257) (lf 17249067257))) (node (node (lf 10805829783) (lf 1144014369366392839) (lf 10805829783) (lf 10805829783)) (node (lf 1548465) (lf 9371765740242601426990) (lf 1548465) (lf 1548465)) (node (lf 136905372803273) (lf 1022420478901846028) (lf 136905372803273) (lf 136905372803273)) (node (lf 3408175) (lf 6936804515414115024916) (lf 3408175) (lf 3408175)))) (node (node (node (lf 598023) (lf 3539303) (lf 1153029267484344352) (lf 598023)) (node (lf 1400875) (lf 126450683117575) (lf 1400875) (lf 1400875)) (node (lf 12249124497688531386380) (lf 1117019159478976564) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 9445818464107210014896) (lf 140752723378208) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 3288473615) (lf 10604306508) (lf 1153040263674527792) (lf 3288473615)) (node (lf 62125695688721) (lf 136350046027828) (lf 62125695688721) (lf 62125695688721)) (node (lf 103367511432038389123694614) (lf 1080966172667314234) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 13872496543863466164312) (lf 1022439174357893188) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 3825475609) (lf 95666572329006) (lf 3825475609) (lf 3825475609)) (node (lf 94300641405253634983526424) (lf 9371729710346070769708) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 193520355377184) (lf 1144031961552732246) (lf 193520355377184) (lf 193520355377184)) (node (lf 3227913) (lf 1153003977508569102) (lf 3227913) (lf 3227913))) (node (node (lf 1318945) (lf 102262903357447) (lf 1318945) (lf 1318945)) (node (lf 17248493745) (lf 95665833754670) (lf 17248493745) (lf 17248493745)) (node (lf 811083) (lf 1022424877082640398) (lf 811083) (lf 811083)) (node (lf 3522871) (lf 1153006177068728342) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 286727) (lf 3342661) (lf 7969840199041750106134) (lf 286727)) (node (lf 88255274414891845003001860) (lf 139646903238732) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 98530627489893313900199942) (lf 9372026949020989390894) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7584194637) (lf 140752723279892) (lf 7584194637) (lf 7584194637))) (node (node (lf 1646737) (lf 3375481) (lf 7674674287159932289060) (lf 1646737)) (node (lf 59927477723173) (lf 1144040758250029158) (lf 59927477723173) (lf 59927477723173)) (node (lf 62127843418129) (lf 100062269653046) (lf 62127843418129) (lf 62127843418129)) (node (lf 2007219) (lf 1022424878693253158) (lf 2007219) (lf 2007219))) (node (node (lf 1543675923) (lf 94566925893676) (lf 8191327249606954909756) (lf 1543675923)) (node (lf 3959857203) (lf 102265185599546) (lf 3959857203) (lf 3959857203)) (node (lf 8120901719) (lf 1144031961552699468) (lf 8120901719) (lf 8120901719)) (node (lf 9445854497302812229816) (lf 140752723837016) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 12550660251) (lf 131950321729588) (lf 12550660251) (lf 12550660251)) (node (lf 33539064504365) (lf 9150422824656682041388) (lf 33539064504365) (lf 33539064504365)) (node (lf 135805189808295) (lf 126452159529060) (lf 135805189808295) (lf 135805189808295)) (node (lf 3162391) (lf 1153030365788028942) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1204363) (lf 3424599) (lf 1153024869035114522) (lf 1204363)) (node (lf 127005875364007) (lf 8926494798) (lf 127005875364007) (lf 127005875364007)) (node (lf 5436416069) (lf 5235114036) (lf 5436416069) (lf 5436416069)) (node (lf 7449927727) (lf 140754333909014) (lf 7449927727) (lf 7449927727))) (node (node (lf 13624254603) (lf 3408255) (lf 6936804525309719674918) (lf 13624254603)) (node (lf 8707655931444491223180) (lf 783720903766032428) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1777875) (lf 1116992771199893558) (lf 1777875) (lf 1777875)) (node (lf 8389566565) (lf 1044959919931719728) (lf 8389566565) (lf 8389566565))) (node (node (lf 1220629) (lf 1116987274514333740) (lf 1153040265822011472) (lf 1220629)) (node (lf 31339772698647) (lf 1080981568917209174) (lf 31339772698647) (lf 31339772698647)) (node (lf 12765696389844703002698) (lf 139646433460300) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 14093884496544902529118) (lf 6493974566855176880140) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 12684894349) (lf 100064618561590) (lf 12684894349) (lf 12684894349)) (node (lf 1499295) (lf 9372026947921477763116) (lf 1499295) (lf 1499295)) (node (lf 62129454227497) (lf 1144050653250683000) (lf 62129454227497) (lf 62129454227497)) (node (lf 3227941) (lf 6936696429023057936404) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1105927) (lf 3473761) (lf 7969786161343779700768) (lf 1105927)) (node (lf 7046897705) (lf 126452897726554) (lf 7046897705) (lf 7046897705)) (node (lf 5302231115) (lf 6711623732) (lf 5302231115) (lf 5302231115)) (node (lf 13577312604388730732592) (lf 1022413883174158368) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 43433863553039) (lf 95668115922990) (lf 8560118009296671146032) (lf 43433863553039)) (node (lf 97318524477583) (lf 1116988375703683118) (lf 97318524477583) (lf 97318524477583)) (node (lf 1761367) (lf 1144016568389828666) (lf 1761367) (lf 1761367)) (node (lf 16712130791) (lf 140754334187576) (lf 16712130791) (lf 16712130791))) (node (node (lf 7895918115861830975622) (lf 95666437718062) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16577388695) (lf 126454441410662) (lf 16577388695) (lf 16577388695)) (node (lf 17047478486) (lf 1080990361923141710) (lf 17047478486) (lf 17047478486)) (node (lf 3162371) (lf 1153030365653811212) (lf 3162371) (lf 3162371))) (node (node (lf 14966595743) (lf 102263641718842) (lf 14966595743) (lf 14966595743)) (node (lf 1515681) (lf 837765194242801710) (lf 1515681) (lf 1515681)) (node (lf 1080992019110232232) (lf 1022435872064864268) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3211569) (lf 7674728321559367811092) (lf 3211569) (lf 3211569)))) (node (node (node (lf 598033) (lf 3391851) (lf 1153030366995988512) (lf 598033)) (node (lf 3154468899) (lf 136347495727111) (lf 3154468899) (lf 3154468899)) (node (lf 44535523106831) (lf 131949717749812) (lf 44535523106831) (lf 44535523106831)) (node (lf 9445818463007429755056) (lf 1022418281489170468) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 5435957261) (lf 126454441484390) (lf 7305757431078695960632) (lf 5435957261)) (node (lf 11216124826914795094032) (lf 100066161950774) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 119311441649815) (lf 8855473085556978401338) (lf 119311441649815) (lf 119311441649815)) (node (lf 141303956300009) (lf 1022431477910601798) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 10805780631) (lf 100064618266676) (lf 10805780631) (lf 10805780631)) (node (lf 12416639129) (lf 94563234906156) (lf 12416639129) (lf 12416639129)) (node (lf 811043) (lf 1035945570361720918) (lf 811043) (lf 811043)) (node (lf 3195149) (lf 7674566188674247294990) (lf 3195149) (lf 3195149))) (node (node (lf 1319057) (lf 8926117964) (lf 1319057) (lf 1319057)) (node (lf 4765294659) (lf 95664223240238) (lf 4765294659) (lf 4765294659)) (node (lf 1941731) (lf 1044959917650018318) (lf 1941731) (lf 1941731)) (node (lf 3277113) (lf 7969714098252183502870) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 548875) (lf 3260743) (lf 8191246163922941165590) (lf 548875)) (node (lf 94569074278532) (lf 117656804573262) (lf 94569074278532) (lf 94569074278532)) (node (lf 127008023060679) (lf 837769590141796404) (lf 127008023060679) (lf 127008023060679)) (node (lf 7315693613) (lf 1022408384944848918) (lf 7315693613) (lf 7315693613))) (node (node (lf 7379454317793767374980) (lf 3473785) (lf 1153024869706203172) (lf 7379454317793767374980)) (node (lf 90673421238057828838834188) (lf 1144046255204073479) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14027391120) (lf 963870381855916086) (lf 14027391120) (lf 14027391120)) (node (lf 2023603) (lf 1130525563401519142) (lf 2023603) (lf 2023603))) (node (node (lf 1812127763) (lf 837764097616855084) (lf 1153049060572987452) (lf 1812127763)) (node (lf 12550824083) (lf 10604019788) (lf 12550824083) (lf 12550824083)) (node (lf 8120901657) (lf 139646433181772) (lf 8120901657) (lf 8120901657)) (node (lf 2056315) (lf 140754334498910) (lf 2056315) (lf 2056315))) (node (node (lf 10805797013) (lf 8321925127) (lf 10805797013) (lf 10805797013)) (node (lf 1423171021246464044) (lf 94566322126892) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 9076843046387410583718) (lf 1144046255204073572) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3293463) (lf 8191327224318187470862) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1597587) (lf 3277145) (lf 1153043560733065242) (lf 1597587)) (node (lf 8486322024707362447494) (lf 139647037456462) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 7047094345) (lf 131948912148532) (lf 7047094345) (lf 7047094345)) (node (lf 16175194343) (lf 1022418280818081818) (lf 16175194343) (lf 16175194343))) (node (node (lf 11476885643) (lf 3539327) (lf 8191201136722760400934) (lf 11476885643)) (node (lf 1433647) (lf 94568604008492) (lf 1433647) (lf 1433647)) (node (lf 1728661) (lf 1035927978175676470) (lf 1728661) (lf 1728661)) (node (lf 2023543) (lf 140754334122032) (lf 2023543) (lf 2023543))) (node (node (lf 1253525) (lf 94567060701228) (lf 1153049062452035672) (lf 1253525)) (node (lf 12416639155) (lf 10604019802) (lf 12416639155) (lf 12416639155)) (node (lf 1826911) (lf 1080981565829988430) (lf 1826911) (lf 1826911)) (node (lf 14093884496544902529118) (lf 8191093036038052151308) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1220749) (lf 1035927978913873974) (lf 1220749) (lf 1220749)) (node (lf 2089119) (lf 819750793317351470) (lf 2089119) (lf 2089119)) (node (lf 66528037642281) (lf 1022398488668962828) (lf 66528037642281) (lf 66528037642281)) (node (lf 3162407) (lf 1153009475469443092) (lf 3162407) (lf 3162407)))) (node (node (node (lf 581639) (lf 3391845) (lf 7969822190140798730272) (lf 581639)) (node (lf 15637749927) (lf 8322236421) (lf 15637749927) (lf 15637749927)) (node (lf 6107521035) (lf 8322236468) (lf 6107521035) (lf 6107521035)) (node (lf 132507057856721) (lf 1022425977802244128) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 6420178585566483398790) (lf 10604306484) (lf 7674728336952530599984) (lf 6420178585566483398790)) (node (lf 11745419407) (lf 102265185058868) (lf 11745419407) (lf 11745419407)) (node (lf 52232775720983) (lf 102262903521338) (lf 52232775720983) (lf 52232775720983)) (node (lf 17114783959) (lf 1022435875286089788) (lf 17114783959) (lf 17114783959))) (node (node (lf 1253401) (lf 963865986829303854) (lf 1253401) (lf 1253401)) (node (lf 31339772813353) (lf 1144046257351671920) (lf 31339772813353) (lf 31339772813353)) (node (lf 139652943757470) (lf 1144046255204073550) (lf 139652943757470) (lf 139652943757470)) (node (lf 3416479) (lf 1153049057351761932) (lf 3416479) (lf 3416479))) (node (node (lf 10671579279) (lf 102263507681338) (lf 10671579279) (lf 10671579279)) (node (lf 2105505) (lf 837765196524503086) (lf 2105505) (lf 2105505)) (node (lf 909421) (lf 140754333827084) (lf 909421) (lf 909421)) (node (lf 3375413) (lf 7674737328758622568468) (lf 3375413) (lf 3375413)))) (node (node (node (lf 79791760605869320014184452) (lf 3375473) (lf 1153040262600785952) (lf 79791760605869320014184452)) (node (lf 11611234467) (lf 139646433263621) (lf 11611234467) (lf 11611234467)) (node (lf 100949364644900102929465414) (lf 139646433460276) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 958515) (lf 1022425978070679588) (lf 958515) (lf 958515))) (node (node (lf 9731956877) (lf 136350046027781) (lf 8191291218610912624696) (lf 9731956877)) (node (lf 11879702697) (lf 100066162147382) (lf 11879702697) (lf 11879702697)) (node (lf 118211661586583) (lf 9372026955618059157562) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905775325369) (lf 1044959921408114758) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 14563877013) (lf 9060319284) (lf 14563877013) (lf 14563877013)) (node (lf 16711622825) (lf 1080958476085526572) (lf 16711622825) (lf 16711622825)) (node (lf 57731139018789) (lf 131948912345178) (lf 57731139018789) (lf 57731139018789)) (node (lf 3326221) (lf 1153011674090078222) (lf 3326221) (lf 3326221))) (node (node (lf 11208532131) (lf 8926298188) (lf 11208532131) (lf 11208532131)) (node (lf 13624729795) (lf 95665833852974) (lf 13624729795) (lf 13624729795)) (node (lf 1958115) (lf 1022405086275698708) (lf 1958115) (lf 1958115)) (node (lf 3440955) (lf 6789140491931134230550) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1138821) (lf 3457357) (lf 1153040261929697302) (lf 1138821)) (node (lf 56628003282983) (lf 9060515918) (lf 56628003282983) (lf 56628003282983)) (node (lf 8486466154191170060422) (lf 1035927976698888244) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16175177901) (lf 1022424877619511318) (lf 16175177901) (lf 16175177901))) (node (node (lf 2885787659) (lf 3391869) (lf 1153040262869221412) (lf 2885787659)) (node (lf 103915728511141) (lf 1144050653250650117) (lf 103915728511141) (lf 103915728511141)) (node (lf 1728595) (lf 9371909859828724056118) (lf 1728595) (lf 1728595)) (node (lf 1859795) (lf 1022418282294476848) (lf 1859795) (lf 1859795))) (node (node (lf 10134659219) (lf 963864887183458348) (lf 8191291226307494019142) (lf 10134659219)) (node (lf 33538930286613) (lf 117658348077134) (lf 33538930286613) (lf 33538930286613)) (node (lf 14564384921) (lf 8322318412) (lf 14564384921) (lf 14564384921)) (node (lf 1007675) (lf 1152999579327774732) (lf 1007675) (lf 1007675))) (node (node (lf 12684845205) (lf 837769595174993974) (lf 12684845205) (lf 12684845205)) (node (lf 1548475) (lf 1144008871808548908) (lf 1548475) (lf 1548475)) (node (lf 66527500755045) (lf 1080990362728530022) (lf 66527500755045) (lf 66527500755045)) (node (lf 3277083) (lf 5903633724897170210836) (lf 3277083) (lf 3277083)))) (node (node (node (lf 106501) (lf 3391835) (lf 6936714450018637217824) (lf 106501)) (node (lf 3288670247) (lf 1035945571099918422) (lf 3288670247) (lf 3288670247)) (node (lf 14564270279) (lf 6040436788) (lf 14564270279) (lf 14564270279)) (node (lf 16040911023) (lf 1022431474957811738) (lf 16040911023) (lf 16040911023))) (node (node (lf 9887652990688889487364) (lf 100064618266629) (lf 8191291208715307974694) (lf 9887652990688889487364)) (node (lf 61026184060967) (lf 1144008873956327468) (lf 61026184060967) (lf 61026184060967)) (node (lf 1777813) (lf 1116992771468492854) (lf 1777813) (lf 1777813)) (node (lf 8121147447) (lf 1022431476971077688) (lf 8121147447) (lf 8121147447))) (node (node (lf 84023517546404981246148614) (lf 1144008872412823596) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 16577405111) (lf 139648580960346) (lf 16577405111) (lf 16577405111)) (node (lf 6376054863) (lf 136347495645262) (lf 6376054863) (lf 6376054863)) (node (lf 17114783967) (lf 7674638245168773726220) (lf 17114783967) (lf 17114783967))) (node (node (lf 88521357615255) (lf 100063880069127) (lf 88521357615255) (lf 88521357615255)) (node (lf 12282355871) (lf 6863008546213539004462) (lf 12282355871) (lf 12282355871)) (node (lf 132506789404873) (lf 1022407284762116108) (lf 132506789404873) (lf 132506789404873)) (node (lf 3375405) (lf 1153012774004375572) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1630343) (lf 3359079) (lf 1153024869437767712) (lf 1630343)) (node (lf 12416589993) (lf 139646903238746) (lf 12416589993) (lf 12416589993)) (node (lf 44535388872717) (lf 136347495727156) (lf 44535388872717) (lf 44535388872717)) (node (lf 141303419314353) (lf 1022439171941974048) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 783713206178758790) (lf 102265185058821) (lf 1153030368069730352) (lf 783713206178758790)) (node (lf 26941189365801) (lf 10603937844) (lf 26941189365801) (lf 26941189365801)) (node (lf 52232641372183) (lf 1035930175722438714) (lf 52232641372183) (lf 52232641372183)) (node (lf 16577650871) (lf 140754334220348) (lf 16577650871) (lf 16577650871))) (node (node (lf 5972893719) (lf 1035923580867362862) (lf 5972893719) (lf 5972893719)) (node (lf 66524279136281) (lf 783720896652492844) (lf 66524279136281) (lf 66524279136281)) (node (lf 6376005665) (lf 117654455795798) (lf 6376005665) (lf 6376005665)) (node (lf 3547567) (lf 7305586271203111387150) (lf 3547567) (lf 3547567))) (node (node (lf 122606218043535) (lf 1080966174210916410) (lf 122606218043535) (lf 122606218043535)) (node (lf 12685025441) (lf 963865983540903982) (lf 12685025441) (lf 12685025441)) (node (lf 909411) (lf 1022408384407977998) (lf 909411) (lf 909411)) (node (lf 3359031) (lf 1153035863748902932) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1384583) (lf 3482023) (lf 6936723459416915230756) (lf 1384583)) (node (lf 1417261) (lf 1080990363466727526) (lf 1417261) (lf 1417261)) (node (lf 1712209) (lf 837769594571014198) (lf 1712209) (lf 1712209)) (node (lf 811091) (lf 1044959919126413348) (lf 811091) (lf 811091))) (node (node (lf 10805715085) (lf 10604290172) (lf 1153049060304551992) (lf 10805715085)) (node (lf 132503030833321) (lf 1144014371514466358) (lf 132503030833321) (lf 132503030833321)) (node (lf 135804116066455) (lf 117653516173388) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905641238713) (lf 1022435876628267088) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 7969822190145161576596) (lf 6040223749) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 33539064422427) (lf 819749695416352812) (lf 33539064422427) (lf 33539064422427)) (node (lf 1892455) (lf 1117024657037197402) (lf 1892455) (lf 1892455)) (node (lf 3260687) (lf 7674638246268285353998) (lf 3260687) (lf 3260687))) (node (node (lf 1351717) (lf 131950321729612) (lf 1351717) (lf 1351717)) (node (lf 55530505183301) (lf 1116988373153382446) (lf 55530505183301) (lf 55530505183301)) (node (lf 1859787) (lf 1022418280415428628) (lf 1859787) (lf 1859787)) (node (lf 3244349) (lf 1153012774138593302) (lf 3244349) (lf 3244349)))))) (node (node (node (node (node (lf 155653) (lf 3227973) (lf 7969822184643240591382) (lf 155653)) (node (lf 55528894341157) (lf 8926494796) (lf 55528894341157) (lf 55528894341157)) (node (lf 56630151028807) (lf 1035923580129165358) (lf 56630151028807) (lf 56630151028807)) (node (lf 1941613) (lf 1022435872601735188) (lf 1941613) (lf 1941613))) (node (node (lf 1646725) (lf 3506547) (lf 8560081973902582349860) (lf 1646725)) (node (lf 26941055082509) (lf 1144040757645852677) (lf 26941055082509) (lf 26941055082509)) (node (lf 7583965263) (lf 100063880249398) (lf 7583965263) (lf 7583965263)) (node (lf 2056437) (lf 1022413883576811558) (lf 2056437) (lf 2056437))) (node (node (lf 14027202705) (lf 139648580960263) (lf 1153030368875036732) (lf 14027202705)) (node (lf 8855234388183685070992) (lf 1035930179480633402) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 9076798002144061472918) (lf 1080981565829988428) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 136904835801273) (lf 140754334384208) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1270064574753816586) (lf 126452763508788) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 12550824091) (lf 837764093925867564) (lf 12550824091) (lf 12550824091)) (node (lf 131407277777095) (lf 139646433460314) (lf 131407277777095) (lf 131407277777095)) (node (lf 3277077) (lf 8191201123528620867598) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1204359) (lf 3490127) (lf 1153012774407028762) (lf 1204359)) (node (lf 88859811120682653817520134) (lf 131950455947342) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5436416071) (lf 102261292744756) (lf 5436416071) (lf 5436416071)) (node (lf 7584210991) (lf 1130525562327777302) (lf 7584210991) (lf 7584210991))) (node (node (lf 9597722763) (lf 3539325) (lf 8191147093527231856678) (lf 9597722763)) (node (lf 130303739076749) (lf 139646903238780) (lf 130303739076749) (lf 130303739076749)) (node (lf 1761491) (lf 1144014369366687798) (lf 1761491) (lf 1761491)) (node (lf 8389599349) (lf 1022435874480783408) (lf 8389599349) (lf 8389599349))) (node (node (lf 12013756563) (lf 1035922481355735084) (lf 1153043563685855302) (lf 12013756563)) (node (lf 93091568007182266614972436) (lf 139648580960334) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1117012018962432152) (lf 1144046255204073548) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 1711436586065756220) (lf 1153003977374351372) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 10805747853) (lf 100064618463286) (lf 10805747853) (lf 10805747853)) (node (lf 1532063) (lf 1035922480617537580) (lf 1532063) (lf 1532063)) (node (lf 66527500754985) (lf 1117024657305698416) (lf 66527500754985) (lf 66527500754985)) (node (lf 3522851) (lf 6051252713483388846100) (lf 3522851) (lf 3522851)))) (node (node (node (lf 1220741) (lf 3318163) (lf 1153012774809681952) (lf 1220741)) (node (lf 7046766629) (lf 117656804884566) (lf 7046766629) (lf 7046766629)) (node (lf 14564335817) (lf 117653784674356) (lf 14564335817) (lf 14564335817)) (node (lf 13577312605488510992464) (lf 140754333941786) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 11611021453) (lf 9060515845) (lf 6936804530807277813808) (lf 11611021453)) (node (lf 97318524510375) (lf 95668115554350) (lf 97318524510375) (lf 97318524510375)) (node (lf 2007189) (lf 102261292892218) (lf 2007189) (lf 2007189)) (node (lf 7986798647) (lf 140749837197368) (lf 7986798647) (lf 7986798647))) (node (node (lf 118209782145171) (lf 837765197128482862) (lf 118209782145171) (lf 118209782145171)) (node (lf 100617327796375) (lf 139648580960356) (lf 100617327796375) (lf 100617327796375)) (node (lf 69825364451407) (lf 136347495727182) (lf 69825364451407) (lf 69825364451407)) (node (lf 17249067249) (lf 8191201122429109239820) (lf 17249067249) (lf 17249067249))) (node (node (lf 122606352326807) (lf 1144014369970962486) (lf 122606352326807) (lf 122606352326807)) (node (lf 1548449) (lf 837765193303277614) (lf 1548449) (lf 1548449)) (node (lf 136905372803241) (lf 1022424876948422668) (lf 136905372803241) (lf 136905372803241)) (node (lf 3457327) (lf 1153022669609173012) (lf 3457327) (lf 3457327)))) (node (node (node (lf 335877) (lf 3211625) (lf 7674737335355692335136) (lf 335877)) (node (lf 3154485291) (lf 126452897726564) (lf 3154485291) (lf 3154485291)) (node (lf 12249124497688531337228) (lf 126452159529012) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 8892402629997261095088) (lf 140754333990944) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 5435957263) (lf 10604306510) (lf 1153043562209460272) (lf 5435957263)) (node (lf 62125695672361) (lf 10604216372) (lf 62125695672361) (lf 62125695672361)) (node (lf 119311441748119) (lf 1116994970223149114) (lf 119311441748119) (lf 119311441748119)) (node (lf 13872496543863466164280) (lf 1044959921273897028) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 5972959257) (lf 1144009971790233646) (lf 5972959257) (lf 5972959257)) (node (lf 11511308765289750265880) (lf 819749693805723692) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 193519952724000) (lf 1035945568885309526) (lf 193519952724000) (lf 193519952724000)) (node (lf 3260681) (lf 1153006176531857422) (lf 3260681) (lf 3260681))) (node (node (lf 158331889188880) (lf 102263642095674) (lf 158331889188880) (lf 158331889188880)) (node (lf 17248493729) (lf 1144009971320078382) (lf 17248493729) (lf 17248493729)) (node (lf 614443) (lf 1022425976594284558) (lf 614443) (lf 614443)) (node (lf 3178809) (lf 6493974572352735019030) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 548871) (lf 3162439) (lf 8191201127926667378710) (lf 548871)) (node (lf 88255274414894044227608580) (lf 139646433067015) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 98531217785703672605851654) (lf 1116988373421981742) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7584194605) (lf 140754333892628) (lf 7584194605) (lf 7584194605))) (node (node (lf 1384601) (lf 3408249) (lf 8560118002699601379364) (lf 1384601)) (node (lf 59927477723149) (lf 131950321827952) (lf 59927477723149) (lf 59927477723149)) (node (lf 7583965257) (lf 1116992771199713334) (lf 7583965257) (lf 7583965257)) (node (lf 2056439) (lf 1022425978204897318) (lf 2056439) (lf 2056439))) (node (node (lf 1812111379) (lf 94561490010119) (lf 1153040264479834172) (lf 1812111379)) (node (lf 3959873587) (lf 1144016570537721914) (lf 3959873587) (lf 3959873587)) (node (lf 5973401625) (lf 6711623756) (lf 5973401625) (lf 5973401625)) (node (lf 9187586568371679461560) (lf 140754334449752) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 12550627475) (lf 136348368306228) (lf 12550627475) (lf 12550627475)) (node (lf 68723570860085) (lf 837764097012875308) (lf 68723570860085) (lf 68723570860085)) (node (lf 9076870068535266394310) (lf 1144040757645852772) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3211543) (lf 8191291195521168441358) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1335435) (lf 3490135) (lf 1153030366593335322) (lf 1335435)) (node (lf 6715398561535624495238) (lf 8322138119) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 5973286981) (lf 117653516156980) (lf 5973286981) (lf 5973286981)) (node (lf 8523735119) (lf 1022405086678351898) (lf 8523735119) (lf 8523735119))) (node (node (lf 10403045515) (lf 3441023) (lf 8560118003799113007142) (lf 10403045515)) (node (lf 8707709976289488486540) (lf 94568603615276) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14564352197) (lf 100063880446006) (lf 14564352197) (lf 14564352197)) (node (lf 8389566517) (lf 140749300326448) (lf 8389566517) (lf 8389566517))) (node (node (lf 1243006692703223812) (lf 1116987273641295879) (lf 1153043564356943952) (lf 1243006692703223812)) (node (lf 11437512781245968695334) (lf 1117010365936238678) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 12765696389844703002650) (lf 117653784674382) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 1720444884832141422) (lf 7674566187574735667212) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 1319053) (lf 100064484425782) (lf 1319053) (lf 1319053)) (node (lf 2089143) (lf 1116987273910353964) (lf 2089143) (lf 2089143)) (node (lf 66527500738633) (lf 124805308178464) (lf 66527500738633) (lf 66527500738633)) (node (lf 3260709) (lf 7674566191972782178324) (lf 3260709) (lf 3260709)))) (node (node (node (lf 122887) (lf 3490145) (lf 8560081971703559094304) (lf 122887)) (node (lf 11342766245) (lf 131950455947354) (lf 11342766245) (lf 11342766245)) (node (lf 6107537483) (lf 126450683035700) (lf 6107537483) (lf 6107537483)) (node (lf 132507192074449) (lf 1022418281220735008) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 9961448974183116652550) (lf 10603626501) (lf 1153022671488221232) (lf 9961448974183116652550)) (node (lf 11879702671) (lf 95668115832878) (lf 11879702671) (lf 11879702671)) (node (lf 48934106587207) (lf 102260621819962) (lf 48934106587207) (lf 48934106587207)) (node (lf 16712130775) (lf 1022424880169648188) (lf 16712130775) (lf 16712130775))) (node (node (lf 7896026202252887867526) (lf 95666437734446) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 135801968320663) (lf 1144040759793533030) (lf 135801968320663) (lf 135801968320663)) (node (lf 14967029918) (lf 126452159529038) (lf 14967029918) (lf 14967029918)) (node (lf 3227907) (lf 1153035863212032012) (lf 3227907) (lf 3227907))) (node (node (lf 87421577519247) (lf 963872583764852794) (lf 87421577519247) (lf 87421577519247)) (node (lf 2105529) (lf 837765194913890350) (lf 2105529) (lf 2105529)) (node (lf 1117020816129196200) (lf 1022439170599796748) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3244337) (lf 7969876226739257507860) (lf 3244337) (lf 3244337)))) (node (node (node (lf 335897) (lf 3457387) (lf 7969930276531855818784) (lf 335897)) (node (lf 3959808043) (lf 136348502524004) (lf 3959808043) (lf 3959808043)) (node (lf 52232238784527) (lf 1144046255204073524) (lf 52232238784527) (lf 52232238784527)) (node (lf 974965) (lf 1022420480512458788) (lf 974965) (lf 974965))) (node (node (lf 3288604689) (lf 126454441500774) (lf 1153024871048380472) (lf 3288604689)) (node (lf 11216124826914660876304) (lf 100066161967158) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 135804250415255) (lf 1035930177198932026) (lf 135804250415255) (lf 135804250415255)) (node (lf 141303956299993) (lf 1022435875957178438) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 12416393367) (lf 102263507337268) (lf 12416393367) (lf 12416393367)) (node (lf 16711622839) (lf 94564040212524) (lf 16711622839) (lf 16711622839)) (node (lf 1892579) (lf 9372026971011221946454) (lf 1892579) (lf 1892579)) (node (lf 3244301) (lf 7969714093854136991758) (lf 3244301) (lf 3244301))) (node (node (lf 1335331) (lf 117656670355532) (lf 1335331) (lf 1335331)) (node (lf 5570601027) (lf 1035923578652672046) (lf 5570601027) (lf 5570601027)) (node (lf 2056429) (lf 140752723230734) (lf 2056429) (lf 2056429)) (node (lf 3309881) (lf 8560009908611962896406) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 286739) (lf 3293511) (lf 1153030366324899862) (lf 286739)) (node (lf 94569275629700) (lf 8926216270) (lf 94569275629700) (lf 94569275629700)) (node (lf 127008023044291) (lf 100060658843700) (lf 127008023044291) (lf 127008023044291)) (node (lf 8389501005) (lf 1022413882503069718) (lf 8389501005) (lf 8389501005))) (node (node (lf 1138699) (lf 3187075) (lf 1153029267752779812) (lf 1138699)) (node (lf 97318390292645) (lf 1144046255808168048) (lf 97318390292645) (lf 97318390292645)) (node (lf 16107839632) (lf 8486466144289054965814) (lf 16107839632) (lf 16107839632)) (node (lf 2056419) (lf 1044959919260631078) (lf 2056419) (lf 2056419))) (node (node (lf 3422740499) (lf 94566926090284) (lf 1153035866970128452) (lf 3422740499)) (node (lf 837769598262853778) (lf 131951999451212) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 12691900403601495359512) (lf 126450683117644) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 1024123) (lf 140753059471464) (lf 1024123) (lf 1024123))) (node (node (lf 10805797005) (lf 9060712500) (lf 10805797005) (lf 10805797005)) (node (lf 1423205656064114740) (lf 1144008871808450604) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 9076870067985174806694) (lf 136347764326500) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3326231) (lf 1153040261392826382) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1597603) (lf 3293529) (lf 1153049058291286042) (lf 1597603)) (node (lf 8486322024707295297670) (lf 117656804606038) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7047159881) (lf 136347495530548) (lf 7047159881) (lf 7047159881)) (node (lf 17114734831) (lf 1022420479841370138) (lf 17114734831) (lf 17114734831))) (node (node (lf 13624369291) (lf 10604306437) (lf 1153024869840420902) (lf 13624369291)) (node (lf 26941189349415) (lf 1035922482899238956) (lf 26941189349415) (lf 26941189349415)) (node (lf 14161584277) (lf 9371981917422762115126) (lf 14161584277) (lf 14161584277)) (node (lf 8523817079) (lf 846777891659677752) (lf 8523817079) (lf 8523817079))) (node (node (lf 1237015) (lf 1144008871808172037) (lf 1153049062854688862) (lf 1237015)) (node (lf 101717107957911) (lf 131951999451226) (lf 101717107957911) (lf 101717107957911)) (node (lf 6376087639) (lf 117656066375758) (lf 6376087639) (lf 6376087639)) (node (lf 17249067255) (lf 1153011673955860492) (lf 17249067255) (lf 17249067255))) (node (node (lf 1548437) (lf 1080963975053443126) (lf 1548437) (lf 1548437)) (node (lf 12550856879) (lf 837765192095268910) (lf 12550856879) (lf 12550856879)) (node (lf 108807751456828358694338600) (lf 1022399588180606988) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3227943) (lf 6125057704176870785044) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1171591) (lf 3424613) (lf 8560118000500578123808) (lf 1171591)) (node (lf 11879653541) (lf 8926494810) (lf 11879653541) (lf 11879653541)) (node (lf 13624688778) (lf 139646433181748) (lf 13624688778) (lf 13624688778)) (node (lf 132507057856689) (lf 936836690067718176) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 711647915559436422) (lf 100066161770501) (lf 8560172052492199690288) (lf 711647915559436422)) (node (lf 16040452239) (lf 10603823156) (lf 16040452239) (lf 16040452239)) (node (lf 48934106488855) (lf 1144016568389845050) (lf 48934106488855) (lf 48934106488855)) (node (lf 17114783927) (lf 1022439173821022268) (lf 17114783927) (lf 17114783927))) (node (node (lf 1677910037) (lf 95666437832750) (lf 1677910037) (lf 1677910037)) (node (lf 31339772813337) (lf 136350046060664) (lf 31339772813337) (lf 31339772813337)) (node (lf 139652943757470) (lf 136347764326478) (lf 139652943757470) (lf 139652943757470)) (node (lf 3449251) (lf 7674512145478718750734) (lf 3449251) (lf 3449251))) (node (node (lf 122606218076303) (lf 102263641899066) (lf 122606218076303) (lf 122606218076303)) (node (lf 12685090993) (lf 9371783754641110941742) (lf 12685090993) (lf 12685090993)) (node (lf 893027) (lf 1022399588314824718) (lf 893027) (lf 893027)) (node (lf 3424565) (lf 8191246162823429537812) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1106053) (lf 3408241) (lf 8560289137286418513952) (lf 1106053)) (node (lf 12550774955) (lf 139646903238756) (lf 12550774955) (lf 12550774955)) (node (lf 100948774286038799349235726) (lf 837769591349788726) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 974947) (lf 1022431475628900388) (lf 974947) (lf 974947))) (node (node (lf 10805715087) (lf 136350046027783) (lf 1153035866164822072) (lf 10805715087)) (node (lf 11879702673) (lf 1035927980457377846) (lf 11879702673) (lf 11879702673)) (node (lf 135804653068487) (lf 1116994970491748410) (lf 135804653068487) (lf 135804653068487)) (node (lf 141303956283625) (lf 140750776721478) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 12416458905) (lf 8926117940) (lf 12416458905) (lf 12416458905)) (node (lf 16711622809) (lf 94566321913900) (lf 16711622809) (lf 16711622809)) (node (lf 107598678076773038304280644) (lf 8322318426) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3162383) (lf 7305658328797149446158) (lf 3162383) (lf 3162383))) (node (node (lf 11476967587) (lf 6711508999) (lf 11476967587) (lf 11476967587)) (node (lf 14161600707) (lf 1144009971320176686) (lf 14161600707) (lf 14161600707)) (node (lf 2056431) (lf 1022407285298987028) (lf 2056431) (lf 2056431)) (node (lf 3473723) (lf 6936714444521079078934) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1204357) (lf 3490125) (lf 1153043560464629782) (lf 1204357)) (node (lf 30239724199971) (lf 126450682937349) (lf 30239724199971) (lf 30239724199971)) (node (lf 1035945575462789254) (lf 100063880069172) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 16108069036) (lf 1022425977131155478) (lf 16108069036) (lf 16108069036))) (node (node (lf 5033271307) (lf 3416479) (lf 1153043561404153892) (lf 5033271307)) (node (lf 97318390243469) (lf 1144050653720461432) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107619411) (lf 100062269751350) (lf 6107619411) (lf 6107619411)) (node (lf 1859763) (lf 1022420481317765168) (lf 1859763) (lf 1859763))) (node (node (lf 10403094675) (lf 94566926204972) (lf 8560226107782356140102) (lf 10403094675)) (node (lf 31339638464533) (lf 10603937870) (lf 31339638464533) (lf 31339638464533)) (node (lf 136903762043081) (lf 139646433263692) (lf 136903762043081) (lf 136903762043081)) (node (lf 2089211) (lf 5682263784414951669772) (lf 2089211) (lf 2089211))) (node (node (lf 1269909) (lf 837769595309211702) (lf 1269909) (lf 1269909)) (node (lf 12685107373) (lf 94566322307116) (lf 12685107373) (lf 12685107373)) (node (lf 57731273498697) (lf 9372026979807314968678) (lf 57731273498697) (lf 57731273498697)) (node (lf 3178785) (lf 6789077440436839301140) (lf 3178785) (lf 3178785)))) (node (node (node (lf 172037) (lf 3440987) (lf 7674584212968361459744) (lf 172037)) (node (lf 3825541159) (lf 1080981567239487574) (lf 3825541159) (lf 3825541159)) (node (lf 15638012103) (lf 131948912164916) (lf 15638012103) (lf 15638012103)) (node (lf 17114718383) (lf 1022435873004388378) (lf 17114718383) (lf 17114718383))) (node (node (lf 9887797105876965343236) (lf 100064484048903) (lf 1153035864956862502) (lf 9887797105876965343236)) (node (lf 25841409253391) (lf 95668115243054) (lf 25841409253391) (lf 25841409253391)) (node (lf 16443449541) (lf 9372062982216054931510) (lf 16443449541) (lf 16443449541)) (node (lf 8523800679) (lf 1022435875017654328) (lf 8523800679) (lf 8523800679))) (node (node (lf 10256777044238889312262) (lf 95666437521454) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 101717107859607) (lf 126454441230436) (lf 101717107859607) (lf 101717107859607)) (node (lf 8523604055) (lf 8322236494) (lf 8523604055) (lf 8523604055)) (node (lf 17114718431) (lf 8191147079233580695564) (lf 17114718431) (lf 17114718431))) (node (node (lf 88521357615247) (lf 100064618840118) (lf 88521357615247) (lf 88521357615247)) (node (lf 17114259615) (lf 819750794927980590) (lf 17114259615) (lf 17114259615)) (node (lf 132506789404841) (lf 1022408384273760268) (lf 132506789404841) (lf 132506789404841)) (node (lf 3440941) (lf 7674638249566820237332) (lf 3440941) (lf 3440941)))) (node (node (node (lf 57349) (lf 3408231) (lf 7305793446681575456800) (lf 57349)) (node (lf 15637815465) (lf 139646433181703) (lf 15637815465) (lf 15637815465)) (node (lf 59928820162573) (lf 8322318388) (lf 59928820162573) (lf 59928820162573)) (node (lf 132506789224625) (lf 1130525562998865952) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1187857) (lf 102265185673274) (lf 8191291214212866113584) (lf 1187857)) (node (lf 26941189365777) (lf 10604019764) (lf 26941189365777) (lf 26941189365777)) (node (lf 103367511432038939215151174) (lf 1080966172667232314) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 9372063017957162926262) (lf 1022425980218163268) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 2214797333) (lf 1080959577006932014) (lf 2214797333) (lf 2214797333)) (node (lf 66524279119913) (lf 6862972516317008347180) (lf 66524279119913) (lf 66524279119913)) (node (lf 5973352481) (lf 1080981565830021206) (lf 5973352481) (lf 5973352481)) (node (lf 3383707) (lf 7674521152677973508110) (lf 3383707) (lf 3383707))) (node (node (lf 14966579351) (lf 1116994971095728186) (lf 14966579351) (lf 14966579351)) (node (lf 17248526513) (lf 95663552053294) (lf 17248526513) (lf 17248526513)) (node (lf 1007727) (lf 1022413881966198798) (lf 1007727) (lf 1007727)) (node (lf 3408183) (lf 1153040261795479572) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1646727) (lf 3539313) (lf 7305658340891777351716) (lf 1646727)) (node (lf 26941055131661) (lf 1117019160485757030) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535523156041) (lf 9371783759039157452854) (lf 44535523156041) (lf 44535523156041)) (node (lf 811059) (lf 140748495020068) (lf 811059) (lf 811059))) (node (node (lf 11879456909) (lf 10604216327) (lf 8191237177614407335996) (lf 11879456909)) (node (lf 11879686289) (lf 102265185206330) (lf 11879686289) (lf 11879686289)) (node (lf 9076798002144061571270) (lf 136347495546956) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 136905641107641) (lf 1022439175163199568) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1269787) (lf 8926298164) (lf 1269787) (lf 1269787)) (node (lf 11585104750433446281258) (lf 819749696221659180) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 57731273252903) (lf 131949717749850) (lf 57731273252903) (lf 57731273252903)) (node (lf 3326223) (lf 7969786151448175050766) (lf 3326223) (lf 3326223))) (node (node (lf 29140078338083) (lf 131950455947340) (lf 29140078338083) (lf 29140078338083)) (node (lf 11953832472922519257092) (lf 95665833934894) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1859755) (lf 1022420479438716948) (lf 1859755) (lf 1859755)) (node (lf 3350935) (lf 7674638250666331865110) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 90119) (lf 3260741) (lf 1153022669743390742) (lf 90119)) (node (lf 88253503491431971867082756) (lf 9060712524) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 56630687899719) (lf 9371981913024715604014) (lf 56630687899719) (lf 56630687899719)) (node (lf 7584194661) (lf 1022439171136667668) (lf 7584194661) (lf 7584194661))) (node (node (lf 1253521) (lf 3539315) (lf 1153018272636338212) (lf 1253521)) (node (lf 33538393350157) (lf 1144040758115811430) (lf 33538393350157) (lf 33538393350157)) (node (lf 62127843418185) (lf 1144014369366573110) (lf 62127843418185) (lf 62127843418185)) (node (lf 2007267) (lf 1022418281623388198) (lf 2007267) (lf 2007267))) (node (node (lf 7674638256168252850316) (lf 139648581034110) (lf 8191291220809935880252) (lf 7674638256168252850316)) (node (lf 1466419) (lf 1080966175754420282) (lf 1466419) (lf 1466419)) (node (lf 9076798001593970114710) (lf 1117010363385823308) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9445854497302812360920) (lf 1022439175700070488) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 10671579283) (lf 126450682724359) (lf 10671579283) (lf 10671579283)) (node (lf 9224218816401005428890) (lf 837764094731173932) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 128108608413863) (lf 1080990361923141732) (lf 128108608413863) (lf 128108608413863)) (node (lf 3293461) (lf 1153024868229808142) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1335431) (lf 3244369) (lf 1153018271965249562) (lf 1335431)) (node (lf 88859811120685952419553286) (lf 136348368306254) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5973286983) (lf 102262903357492) (lf 5973286983) (lf 5973286983)) (node (lf 8523735143) (lf 1044959918186889238) (lf 8523735143) (lf 8523735143))) (node (node (lf 10403029131) (lf 3359103) (lf 8560081975002093977638) (lf 10403029131)) (node (lf 6936768500368374268044) (lf 139646433460231) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14430134467) (lf 1035927976699265078) (lf 14430134467) (lf 14430134467)) (node (lf 8121131109) (lf 1022439173015715888) (lf 8121131109) (lf 8121131109))) (node (node (lf 14161240211) (lf 1080958477495304236) (lf 1153049061244076102) (lf 14161240211)) (node (lf 93091568025196665124454420) (lf 117658348109910) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 52232909905947) (lf 136347764326476) (lf 52232909905947) (lf 52232909905947)) (node (lf 1711436586065690684) (lf 1153006176397639692) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 12684894357) (lf 963870384741597238) (lf 12684894357) (lf 12684894357)) (node (lf 2089147) (lf 9371981911925203976236) (lf 2089147) (lf 2089147)) (node (lf 66528037642341) (lf 9372063014101892137072) (lf 66528037642341) (lf 66528037642341)) (node (lf 3178789) (lf 6493974571253223391252) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1351813) (lf 3375457) (lf 6789194540624220913696) (lf 1351813)) (node (lf 3825606697) (lf 1144031962022789206) (lf 3825606697) (lf 3825606697)) (node (lf 15638077641) (lf 117654455762996) (lf 15638077641) (lf 15638077641)) (node (lf 13577312605488510992432) (lf 1022407286104293408) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 774698310208405636) (lf 94568604278828) (lf 7674674293757002055728) (lf 774698310208405636)) (node (lf 97318524510351) (lf 95668115636270) (lf 97318524510351) (lf 97318524510351)) (node (lf 16443285653) (lf 1035930175722324026) (lf 16443285653) (lf 16443285653)) (node (lf 7986667575) (lf 140752723574840) (lf 7986667575) (lf 7986667575))) (node (node (lf 118209782210711) (lf 837765192095219719) (lf 118209782210711) (lf 118209782210711)) (node (lf 12282290327) (lf 1080990365010231398) (lf 12282290327) (lf 12282290327)) (node (lf 69825364418639) (lf 8322318414) (lf 69825364418639) (lf 69825364418639)) (node (lf 17249018097) (lf 1153024868095590412) (lf 17249018097) (lf 17249018097))) (node (node (lf 10805829775) (lf 102263507484730) (lf 10805829775) (lf 10805829775)) (node (lf 2105533) (lf 837765193437495342) (lf 2105533) (lf 2105533)) (node (lf 1117024664621465800) (lf 1022425976460066828) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3522863) (lf 8191201126827155750932) (lf 3522863) (lf 3522863)))) (node (node (node (lf 204817) (lf 3309929) (lf 7969885240535582031904) (lf 204817)) (node (lf 3020251171) (lf 131950455947364) (lf 3020251171) (lf 3020251171)) (node (lf 44535523139599) (lf 1144040757645852724) (lf 44535523139599) (lf 44535523139599)) (node (lf 9445818464107209818288) (lf 1022408385884373028) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 2214731789) (lf 10604019717) (lf 1153049059767681072) (lf 2214731789)) (node (lf 11215841098488869093392) (lf 139648580960308) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 122610110881991) (lf 102262903701562) (lf 122610110881991) (lf 122610110881991)) (node (lf 13872496543863466033208) (lf 140752723673156) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 5973155865) (lf 1144009971924451374) (lf 5973155865) (lf 5973155865)) (node (lf 11511308765289616048152) (lf 837764092583641132) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 827491) (lf 1080981565830103126) (lf 827491) (lf 827491)) (node (lf 3293449) (lf 6493974567954688507918) (lf 3293449) (lf 3293449))) (node (node (lf 1319071) (lf 1144016568860000314) (lf 1319071) (lf 1319071)) (node (lf 17248428193) (lf 963865983809404974) (lf 17248428193) (lf 17248428193)) (node (lf 109412288176133264657432618) (lf 1022431474152505358) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3211577) (lf 6789122477532624715798) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 155659) (lf 3211591) (lf 1153024868766679062) (lf 155659)) (node (lf 774711505958748292) (lf 139647037456460) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 98531217821732469624815622) (lf 9372062977818008420398) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8389501029) (lf 1022405086409916438) (lf 8389501029) (lf 8389501029))) (node (node (lf 1646745) (lf 3424633) (lf 1153022670682914852) (lf 1646745)) (node (lf 90673421238059478307651620) (lf 131950456045680) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 101553901283135817486237712) (lf 100063880265782) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2023651) (lf 1022431475763118118) (lf 2023651) (lf 2023651))) (node (node (lf 3422724115) (lf 94567060111404) (lf 8560289152679581302844) (lf 3422724115)) (node (lf 12550856883) (lf 10603839564) (lf 12550856883) (lf 12550856883)) (node (lf 66526426882121) (lf 136347495645260) (lf 66526426882121) (lf 66526426882121)) (node (lf 9445854497302006923448) (lf 1044959923018727518) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 12550627467) (lf 136347495333895) (lf 12550627467) (lf 12550627467)) (node (lf 68723570860077) (lf 9371783753541599313964) (lf 68723570860077) (lf 68723570860077)) (node (lf 9076870068535266394278) (lf 1117024657037197412) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3227927) (lf 8560226076996030562318) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1597579) (lf 3211609) (lf 1153035864151556122) (lf 1597579)) (node (lf 8486285992611741450374) (lf 9060712526) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7047028805) (lf 6040420404) (lf 7047028805) (lf 7047028805)) (node (lf 8523735087) (lf 1022407285701640218) (lf 8523735087) (lf 8523735087))) (node (node (lf 11476787339) (lf 3473791) (lf 1153022670817132582) (lf 11476787339)) (node (lf 8707709974640019669132) (lf 819749700785061932) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14564352149) (lf 1144014369366769718) (lf 14564352149) (lf 14564352149)) (node (lf 7852564533) (lf 140752723509296) (lf 7852564533) (lf 7852564533))) (node (node (lf 10182836929063844724740) (lf 1116987274648551468) (lf 1153049061915164752) (lf 10182836929063844724740)) (node (lf 11437512781245968695318) (lf 117658348388438) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 12765696389844702937114) (lf 117654455763022) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 1720444884832141406) (lf 1153009474932572172) (lf 1720444884832141406) (lf 1720444884832141406))) (node (node (lf 1548449) (lf 100064618643510) (lf 1548449) (lf 1548449)) (node (lf 1433759) (lf 9372062976718496792620) (lf 1433759) (lf 1433759)) (node (lf 66527500738601) (lf 124807724097604) (lf 66527500738601) (lf 66527500738601)) (node (lf 3309861) (lf 8191075026037589147668) (lf 3309861) (lf 3309861)))) (node (node (node (lf 188423) (lf 3514795) (lf 1153018272367902752) (lf 188423)) (node (lf 11879653543) (lf 136348368306266) (lf 11879653543) (lf 11879653543)) (node (lf 6107553867) (lf 131948912263220) (lf 6107553867) (lf 6107553867)) (node (lf 132507192074417) (lf 1022420480244023328) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 9961593089371192508422) (lf 10604290100) (lf 8191201142220318539824) (lf 9961593089371192508422)) (node (lf 131403519221903) (lf 1144009973467955246) (lf 131403519221903) (lf 131403519221903)) (node (lf 48934106587159) (lf 1035930175722340410) (lf 48934106587159) (lf 48934106587159)) (node (lf 16712130743) (lf 1022425979681292348) (lf 16712130743) (lf 16712130743))) (node (node (lf 7896026205551489900678) (lf 95666571952174) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 9076626847213796245654) (lf 1117024659587399792) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 139652943757470) (lf 1117024657037197390) (lf 139652943757470) (lf 139652943757470)) (node (lf 3260675) (lf 1153040261258608652) (lf 3260675) (lf 3260675))) (node (node (lf 10671579287) (lf 963872583899070522) (lf 10671579287) (lf 10671579287)) (node (lf 1450145) (lf 8855274920576303972398) (lf 1450145) (lf 1450145)) (node (lf 9150666052579047833768) (lf 1044959917515800588) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3260721) (lf 8560172037099036901396) (lf 3260721) (lf 3260721)))) (node (node (node (lf 598041) (lf 3506539) (lf 8560226086891635212320) (lf 598041)) (node (lf 3959775267) (lf 8926494820) (lf 3959775267) (lf 3959775267)) (node (lf 43435743043599) (lf 136347764326452) (lf 43435743043599) (lf 43435743043599)) (node (lf 958563) (lf 1130506871569350692) (lf 958563) (lf 958563))) (node (node (lf 5436088337) (lf 131951999623280) (lf 1153029269094957112) (lf 5436088337)) (node (lf 11879702701) (lf 963870386419318838) (lf 11879702701) (lf 11879702701)) (node (lf 122609976631495) (lf 9371981919621785370682) (lf 122609976631495) (lf 122609976631495)) (node (lf 136905775456473) (lf 1022439174492110918) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 14563877015) (lf 102258474123271) (lf 14563877015) (lf 14563877015)) (node (lf 136901614297257) (lf 94564711301164) (lf 136901614297257) (lf 136901614297257)) (node (lf 1859779) (lf 1117010363654537302) (lf 1859779) (lf 1859779)) (node (lf 3260685) (lf 1153009475066789902) (lf 3260685) (lf 3260685))) (node (node (lf 2617548835) (lf 8926216268) (lf 2617548835) (lf 2617548835)) (node (lf 5570650179) (lf 1080959575597465646) (lf 5570650179) (lf 5570650179)) (node (lf 1941707) (lf 140754333843470) (lf 1941707) (lf 1941707)) (node (lf 3359035) (lf 1153009475603660822) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 548883) (lf 3342663) (lf 8191291199919214952470) (lf 548883)) (node (lf 1368103) (lf 9060433998) (lf 1368103) (lf 1368103)) (node (lf 963880284776317062) (lf 100061598367796) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 8389500973) (lf 1022418280549646358) (lf 8389500973) (lf 8389500973))) (node (node (lf 1006739467) (lf 3219847) (lf 1153030367264423972) (lf 1006739467)) (node (lf 97318390292621) (lf 136348368339064) (lf 97318390292621) (lf 97318390292621)) (node (lf 131955422724240) (lf 8855401025763917086774) (lf 131955422724240) (lf 131955422724240)) (node (lf 2056403) (lf 140752723427366) (lf 2056403) (lf 2056403))) (node (node (lf 5570224147) (lf 94566926106668) (lf 1153043563551637572) (lf 5570224147)) (node (lf 33538930286643) (lf 10604216396) (lf 33538930286643) (lf 33538930286643)) (node (lf 14564384969) (lf 131948912345164) (lf 14564384969) (lf 14564384969)) (node (lf 1040507) (lf 5903597691702104670220) (lf 1040507) (lf 1040507))) (node (node (lf 1319067) (lf 139646903238708) (lf 1319067) (lf 1319067)) (node (lf 1423205656064065580) (lf 963864886579478572) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 1908841) (lf 1144050653250650212) (lf 1908841) (lf 1908841)) (node (lf 3162395) (lf 1153043559927758862) (lf 3162395) (lf 3162395)))) (node (node (node (lf 7158066364012550996100) (lf 3342681) (lf 6125057710773940551712) (lf 7158066364012550996100)) (node (lf 1384489) (lf 117656670470230) (lf 1384489) (lf 1384489)) (node (lf 13490512069) (lf 8322121780) (lf 13490512069) (lf 13490512069)) (node (lf 16175194287) (lf 1022424877887946778) (lf 16175194287) (lf 16175194287))) (node (node (lf 7453250302387237781643) (lf 95666437472263) (lf 1153029267886997542) (lf 7453250302387237781643)) (node (lf 26941189349391) (lf 1116987276192055340) (lf 26941189349391) (lf 26941189349391)) (node (lf 1777861) (lf 1080963974449463350) (lf 1777861) (lf 1777861)) (node (lf 8121147495) (lf 1022420481854636088) (lf 8121147495) (lf 8121147495))) (node (node (lf 10256632912558071889926) (lf 1144008872278605868) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 12416639143) (lf 136350046027866) (lf 12416639143) (lf 12416639143)) (node (lf 6376087631) (lf 1144031961552699470) (lf 6376087631) (lf 6376087631)) (node (lf 17249067247) (lf 6936723446222775697420) (lf 17249067247) (lf 17249067247))) (node (node (lf 1548429) (lf 1116992772072472630) (lf 1548429) (lf 1548429)) (node (lf 12550856863) (lf 95665833541678) (lf 12550856863) (lf 12550856863)) (node (lf 108807751488355205487591464) (lf 1022401787203895308) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3260711) (lf 7231862348601457147924) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1237127) (lf 3457381) (lf 1153022670414479392) (lf 1237127)) (node (lf 12416524453) (lf 8322236423) (lf 12416524453) (lf 12416524453)) (node (lf 44535388921869) (lf 126450683117620) (lf 44535388921869) (lf 44535388921869)) (node (lf 132507057660081) (lf 1022431475360464928) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 783705509597364358) (lf 100066162417718) (lf 1153029268558086192) (lf 783705509597364358)) (node (lf 8781442908838841073806) (lf 10603839540) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 52232641470487) (lf 963872580879171642) (lf 52232641470487) (lf 52232641470487)) (node (lf 16577781975) (lf 1044959920737026108) (lf 16577781975) (lf 16577781975))) (node (node (lf 2214797335) (lf 95666437914670) (lf 2214797335) (lf 2214797335)) (node (lf 66524279136309) (lf 1144050655398183032) (lf 66524279136309) (lf 66524279136309)) (node (lf 6376071249) (lf 1144050653250650190) (lf 6376071249) (lf 6376071249)) (node (lf 3482023) (lf 8191020979543525720078) (lf 3482023) (lf 3482023))) (node (node (lf 14966579355) (lf 1035930177802911802) (lf 14966579355) (lf 14966579355)) (node (lf 12685090977) (lf 95662746730542) (lf 12685090977) (lf 12685090977)) (node (lf 893003) (lf 1022405085873045518) (lf 893003) (lf 893003)) (node (lf 3473717) (lf 8191291198819703324692) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1187975) (lf 3441009) (lf 1153043561135718432) (lf 1187975)) (node (lf 12550758563) (lf 139646433263623) (lf 12550758563) (lf 12550758563)) (node (lf 100949364644900102929465358) (lf 837769592289312822) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 974931) (lf 1022435873675477028) (lf 974931) (lf 974931))) (node (node (lf 11879456911) (lf 136350046150776) (lf 1153040264211398712) (lf 11879456911)) (node (lf 16174686383) (lf 1080963976731164726) (lf 16174686383) (lf 16174686383)) (node (lf 122609976533143) (lf 9372062984415078187066) (lf 122609976533143) (lf 122609976533143)) (node (lf 141303956283609) (lf 140752723689542) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 14563942553) (lf 9060335668) (lf 14563942553) (lf 14563942553)) (node (lf 1116994424628641944) (lf 1144008871808237612) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 107598678076773038304280612) (lf 139646433263706) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3211535) (lf 8191102044336818536462) (lf 3211535) (lf 3211535))) (node (node (lf 12013838499) (lf 126450682920965) (lf 12013838499) (lf 12013838499)) (node (lf 1613893) (lf 1035923578652753966) (lf 1613893) (lf 1613893)) (node (lf 1958091) (lf 1022408384810631188) (lf 1958091) (lf 1958091)) (node (lf 3522875) (lf 1153011674626949142) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1335429) (lf 3408207) (lf 1153049058022850582) (lf 1335429)) (node (lf 56628540203047) (lf 126452763508814) (lf 56628540203047) (lf 56628540203047)) (node (lf 1035945575395639430) (lf 1144014369366392884) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7584211047) (lf 1022431474689376278) (lf 7584211047) (lf 7584211047))) (node (node (lf 1812062219) (lf 3441021) (lf 1153049058962374692) (lf 1812062219)) (node (lf 130304007577765) (lf 1144050653250650119) (lf 130304007577765) (lf 130304007577765)) (node (lf 5839151123) (lf 1035927976699183158) (lf 5839151123) (lf 5839151123)) (node (lf 1728691) (lf 1130506872374657072) (lf 1728691) (lf 1728691))) (node (node (lf 10403111059) (lf 94566926286892) (lf 1153035867104346182) (lf 10403111059)) (node (lf 33538661720085) (lf 131951999451214) (lf 33538661720085) (lf 33538661720085)) (node (lf 136903762043033) (lf 1117019159478976588) (lf 136903762043033) (lf 136903762043033)) (node (lf 2056379) (lf 6051198665889813790732) (lf 2056379) (lf 2056379))) (node (node (lf 12684845197) (lf 100064484229174) (lf 12684845197) (lf 12684845197)) (node (lf 1548461) (lf 1144008871808630828) (lf 1548461) (lf 1548461)) (node (lf 57731273498665) (lf 1117019159747559526) (lf 57731273498665) (lf 57731273498665)) (node (lf 3211553) (lf 7674521155976508391444) (lf 3211553) (lf 3211553)))) (node (node (node (lf 303109) (lf 3473755) (lf 1153011675298037792) (lf 303109)) (node (lf 7046766631) (lf 1080981567373705302) (lf 7046766631) (lf 7046766631)) (node (lf 14027399365) (lf 136347495546932) (lf 14027399365) (lf 14027399365)) (node (lf 1144046262788341934) (lf 1022439171539320858) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 81000834017446539126980612) (lf 9060319237) (lf 1153040263003439142) (lf 81000834017446539126980612)) (node (lf 11142328842871013457958) (lf 819750800296689710) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 14564237461) (lf 1144014369366966326) (lf 14564237461) (lf 14564237461)) (node (lf 8523800663) (lf 1022439173552586808) (lf 8523800663) (lf 8523800663))) (node (node (lf 118208171548823) (lf 819750798618968110) (lf 118208171548823) (lf 118208171548823)) (node (lf 135802102669463) (lf 131951999451236) (lf 135802102669463) (lf 135802102669463)) (node (lf 8523604047) (lf 139646433181774) (lf 8523604047) (lf 8523604047)) (node (lf 9445881521099734106334) (lf 1153018271025725452) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 10805829787) (lf 1144014369366392837) (lf 10805829787) (lf 10805829787)) (node (lf 1144016572148727966) (lf 819750795733286958) (lf 1144016572148727966) (lf 1144016572148727966)) (node (lf 136904835915977) (lf 1022413881831981068) (lf 136904835915977) (lf 136904835915977)) (node (lf 3457325) (lf 8191147083631627206676) (lf 3457325) (lf 3457325)))) (node (node (node (lf 139271) (lf 3424615) (lf 7674728328156437577760) (lf 139271)) (node (lf 15637881001) (lf 139647037456474) (lf 15637881001) (lf 15637881001)) (node (lf 12249124497688531386436) (lf 139646433263668) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 141303419117745) (lf 1044959918857977888) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1140973581) (lf 102265185058823) (lf 8560226095687728234544) (lf 1140973581)) (node (lf 62125695688749) (lf 126454441230388) (lf 62125695688749) (lf 62125695688749)) (node (lf 103367511432038939215151126) (lf 102262903619642) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2039929) (lf 1022431477776384068) (lf 2039929) (lf 2039929))) (node (node (lf 3825410069) (lf 1116988374025961518) (lf 3825410069) (lf 3825410069)) (node (lf 66524279119897) (lf 9150368781461153497132) (lf 66524279119897) (lf 66524279119897)) (node (lf 193520355442768) (lf 1117010363385856086) (lf 193520355442768) (lf 193520355442768)) (node (lf 3178761) (lf 8191029986742780477454) (lf 3178761) (lf 3178761))) (node (node (lf 14966579343) (lf 102262903357445) (lf 14966579343) (lf 14966579343)) (node (lf 17248526497) (lf 1080959575597367342) (lf 17248526497) (lf 17248526497)) (node (lf 909387) (lf 1022418280012775438) (lf 909387) (lf 909387)) (node (lf 3424567) (lf 1153043560330412052) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1187973) (lf 3359091) (lf 1153012775078117412) (lf 1187973)) (node (lf 33538124898341) (lf 126452159528965) (lf 33538124898341) (lf 33538124898341)) (node (lf 5436465229) (lf 100060793241654) (lf 5436465229) (lf 5436465229)) (node (lf 679987) (lf 140752723410980) (lf 679987) (lf 679987))) (node (node (lf 14026940557) (lf 10604306556) (lf 1153029269363392572) (lf 14026940557)) (node (lf 16174686381) (lf 102265185222714) (lf 16174686381) (lf 16174686381)) (node (lf 8191327264458147414166) (lf 8322138188) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 141303956185305) (lf 1044959922079203408) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 50031738707987) (lf 6711312391) (lf 50031738707987) (lf 50031738707987)) (node (lf 94905178115550791936065562) (lf 819749696892747820) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 108203214782563847118798918) (lf 1144046255204073562) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3178773) (lf 1153018271159943182) (lf 3178773) (lf 3178773))) (node (node (lf 55528894275619) (lf 136348368306252) (lf 55528894275619) (lf 55528894275619)) (node (lf 11953940559313576148996) (lf 1144009971320258606) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 2056363) (lf 1022424877485293588) (lf 2056363) (lf 2056363)) (node (lf 3547567) (lf 8191147084731138834454) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 155655) (lf 3293509) (lf 7305757412386998288406) (lf 155655)) (node (lf 88255274378863047984037892) (lf 139646433067013) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 56630687948871) (lf 1080959576402952238) (lf 56630687948871) (lf 56630687948871)) (node (lf 8389533805) (lf 1044959918052671508) (lf 8389533805) (lf 8389533805))) (node (node (lf 1384593) (lf 3252619) (lf 6936804524210208047140) (lf 1384593)) (node (lf 33538124849165) (lf 1144040757645852679) (lf 33538124849165) (lf 33538124849165)) (node (lf 7583965261) (lf 100061598564406) (lf 7583965261) (lf 7583965261)) (node (lf 2007251) (lf 1022420480646676518) (lf 2007251) (lf 2007251))) (node (node (lf 1204243) (lf 783720902088310828) (lf 1153035866433257532) (lf 1204243)) (node (lf 3691421747) (lf 1116994972773449786) (lf 3691421747) (lf 3691421747)) (node (lf 1777753) (lf 117656066375756) (lf 1777753) (lf 1777753)) (node (lf 9445854497302812360888) (lf 1044959922616074328) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10671579275) (lf 126452897726516) (lf 10671579275) (lf 10671579275)) (node (lf 1548349) (lf 837764095402262572) (lf 1548349) (lf 1548349)) (node (lf 131407143297191) (lf 1117019159478976612) (lf 131407143297191) (lf 131407143297191)) (node (lf 3326229) (lf 1153029266276384782) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1597575) (lf 3408215) (lf 1153022670011826202) (lf 1597575)) (node (lf 127004935774371) (lf 136348502523982) (lf 127004935774371) (lf 127004935774371)) (node (lf 7047028807) (lf 1144016568389681204) (lf 7047028807) (lf 7047028807)) (node (lf 7449927759) (lf 140752723296278) (lf 7449927759) (lf 7449927759))) (node (node (lf 11476770955) (lf 3383707) (lf 1153018272770555942) (lf 11476770955)) (node (lf 8707709976289488486564) (lf 139647037456508) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14430134419) (lf 1080963973644058678) (lf 14430134419) (lf 14430134419)) (node (lf 8121131061) (lf 1130525564072607792) (lf 8121131061) (lf 8121131061))) (node (node (lf 7748434236364146507923) (lf 1080958476085460999) (lf 8191327260602071187536) (lf 7748434236364146507923)) (node (lf 1499191) (lf 1035945572643422294) (lf 1499191) (lf 1499191)) (node (lf 50033349713947) (lf 1144050653250650188) (lf 50033349713947) (lf 50033349713947)) (node (lf 2089087) (lf 6051252709085342334988) (lf 2089087) (lf 2089087))) (node (node (lf 1319061) (lf 963870384875814966) (lf 1319061) (lf 1319061)) (node (lf 1499311) (lf 1080958476891324460) (lf 1499311) (lf 1499311)) (node (lf 62129454227529) (lf 1144046255204171888) (lf 62129454227529) (lf 62129454227529)) (node (lf 3195173) (lf 6789122476433113088020) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1613957) (lf 3408225) (lf 7674638256163890004000) (lf 1613957)) (node (lf 7046832169) (lf 1144031962157006934) (lf 7046832169) (lf 7046832169)) (node (lf 15638143177) (lf 1144031961552699444) (lf 15638143177) (lf 15638143177)) (node (lf 13577312605488510795824) (lf 1022408385615937568) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1171471) (lf 95668115906606) (lf 8191183127821809025072) (lf 1171471)) (node (lf 11879702695) (lf 1080959578684653614) (lf 11879702695) (lf 11879702695)) (node (lf 1098997070428668052) (lf 102262903504954) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 17114800375) (lf 140749837393976) (lf 17114800375) (lf 17114800375))) (node (node (lf 6715326495144419672198) (lf 837765197262700590) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 16577388711) (lf 1117019162029260902) (lf 16577388711) (lf 16577388711)) (node (lf 140202699579551) (lf 139646433263694) (lf 140202699579551) (lf 140202699579551)) (node (lf 141304291852528) (lf 1153029266142167052) (lf 141304291852528) (lf 141304291852528))) (node (node (lf 122606352326799) (lf 102263641702458) (lf 122606352326799) (lf 122606352326799)) (node (lf 1515697) (lf 7896044228741662457902) (lf 1515697) (lf 1515697)) (node (lf 1117024664621465768) (lf 1022431474018287628) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3178801) (lf 1153024868632461332) (lf 3178801) (lf 3178801)))) (node (node (node (lf 335889) (lf 3359083) (lf 8560181050895361425440) (lf 335889)) (node (lf 3959791659) (lf 136348368306276) (lf 3959791659) (lf 3959791659)) (node (lf 52232238784583) (lf 1117024657037197364) (lf 52232238784583) (lf 52232238784583)) (node (lf 9445818464106941382832) (lf 1022413883442593828) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 3288473613) (lf 10604290148) (lf 7231970454783723536440) (lf 3288473613)) (node (lf 91882494582086001678942224) (lf 837769596852715574) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 122610110881943) (lf 1144016568390025274) (lf 122610110881943) (lf 122610110881943)) (node (lf 13872496543862660726840) (lf 140754334285892) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 10268893333) (lf 100064484048948) (lf 10268893333) (lf 10268893333)) (node (lf 12416639145) (lf 94563100688428) (lf 12416639145) (lf 12416639145)) (node (lf 843875) (lf 117656066490454) (lf 843875) (lf 843875)) (node (lf 3326217) (lf 6789122473134578204686) (lf 3326217) (lf 3326217))) (node (node (lf 1319065) (lf 1144016568994218042) (lf 1319065) (lf 1319065)) (node (lf 1153024871049330848) (lf 963865986091106350) (lf 1153024871049330848) (lf 1153024871049330848)) (node (lf 1958125) (lf 1022435872199081998) (lf 1958125) (lf 1958125)) (node (lf 3227961) (lf 7674566193072293806102) (lf 3227961) (lf 3227961))))) (node (node (node (node (lf 286731) (lf 3227975) (lf 1153029266813255702) (lf 286731)) (node (lf 92370051022980) (lf 117656670355534) (lf 92370051022980) (lf 92370051022980)) (node (lf 98531217821735768226848774) (lf 1144009971320455214) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7315693645) (lf 1022407285433204758) (lf 7315693645) (lf 7315693645))) (node (node (lf 1646761) (lf 3449251) (lf 8191201135623248773156) (lf 1646761)) (node (lf 90673421238059478307651596) (lf 1144046255673950320) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 16107839688) (lf 1144014369366589494) (lf 16107839688) (lf 16107839688)) (node (lf 2023635) (lf 1022435873809694758) (lf 2023635) (lf 2023635))) (node (node (lf 5570207763) (lf 819749699107340332) (lf 1153043563014766652) (lf 5570207763)) (node (lf 12550824099) (lf 117658348077132) (lf 12550824099) (lf 12550824099)) (node (lf 8120901705) (lf 8322236492) (lf 8120901705) (lf 8120901705)) (node (lf 9445854496202495295672) (lf 140752723886174) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 837756402512576650) (lf 8926494772) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 68723570810925) (lf 94566322110508) (lf 68723570810925) (lf 68723570810925)) (node (lf 8781695141208057757862) (lf 131949717749860) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3277079) (lf 1153035863346249742) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1335443) (lf 3227993) (lf 1153040262198132762) (lf 1335443)) (node (lf 8486322021408760414342) (lf 139646903238734) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5973352521) (lf 6711509044) (lf 5973352521) (lf 5973352521)) (node (lf 7449731119) (lf 1022413882771505178) (lf 7449731119) (lf 7449731119))) (node (node (lf 13624270987) (lf 3506559) (lf 7231970444888118886438) (lf 13624270987)) (node (lf 8707709976289488437388) (lf 837764099294576684) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1728709) (lf 9150620988537844842550) (lf 1728709) (lf 1728709)) (node (lf 2040053) (lf 140749300523056) (lf 2040053) (lf 2040053))) (node (node (lf 1243022086067363844) (lf 94566926483500) (lf 1153043564893814872) (lf 1243022086067363844)) (node (lf 11437512780695877238806) (lf 1144031963700510806) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 12765696388194831515674) (lf 1035945568885194830) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 1720444884832075870) (lf 6125057699778824273932) (lf 1720444884832075870) (lf 1720444884832075870))) (node (node (lf 12684796045) (lf 1035927978779656246) (lf 12684796045) (lf 12684796045)) (node (lf 2089135) (lf 1144008871808827436) (lf 2089135) (lf 2089135)) (node (lf 66528037642313) (lf 1022395190134030348) (lf 66528037642313) (lf 66528037642313)) (node (lf 3326245) (lf 8560009907512451268628) (lf 3326245) (lf 3326245)))) (node (node (node (lf 319495) (lf 3375461) (lf 6936804522011184791584) (lf 319495)) (node (lf 12416524455) (lf 136348502523994) (lf 12416524455) (lf 12416524455)) (node (lf 6107521091) (lf 136347495645236) (lf 6107521091) (lf 6107521091)) (node (lf 132507191877809) (lf 1022424878290599968) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 9961593105863934074886) (lf 10603626503) (lf 1153024870511509552) (lf 9961593105863934074886)) (node (lf 11745452175) (lf 100066161770548) (lf 11745452175) (lf 11745452175)) (node (lf 52232775721031) (lf 1116994970222968890) (lf 52232775721031) (lf 52232775721031)) (node (lf 17114783975) (lf 1022431477239513148) (lf 17114783975) (lf 17114783975))) (node (node (lf 7896026205551422750854) (lf 963865986695086126) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1515577) (lf 131951999549552) (lf 1515577) (lf 1515577)) (node (lf 17047478430) (lf 131949717749838) (lf 17047478430) (lf 17047478430)) (node (lf 3326211) (lf 1153043559793541132) (lf 3326211) (lf 3326211))) (node (node (lf 122606218076311) (lf 102263641817146) (lf 122606218076311) (lf 122606218076311)) (node (lf 2105521) (lf 9150422825756193669166) (lf 2105521) (lf 2105521)) (node (lf 1117024664621220008) (lf 140752723214348) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3309873) (lf 1153029266679037972) (lf 3309873) (lf 3309873)))) (node (node (node (lf 598057) (lf 3285391) (lf 1153035864554209312) (lf 598057)) (node (lf 11745468587) (lf 9060712548) (lf 11745468587) (lf 11745468587)) (node (lf 52232104501263) (lf 1144050653250650164) (lf 52232104501263) (lf 52232104501263)) (node (lf 958547) (lf 1022424878559035428) (lf 958547) (lf 958547))) (node (node (lf 5436219409) (lf 131951999639664) (lf 1153030368606601272) (lf 5436219409)) (node (lf 132503030849709) (lf 100066162065462) (lf 132503030849709) (lf 132503030849709)) (node (lf 122609976631447) (lf 1080966173472718906) (lf 122609976631447) (lf 122609976631447)) (node (lf 136905775456441) (lf 1130525565549002822) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12416393365) (lf 8926101556) (lf 12416393365) (lf 12416393365)) (node (lf 136901614297241) (lf 1035922479140732972) (lf 136901614297241) (lf 136901614297241)) (node (lf 1859747) (lf 1144031961553010774) (lf 1859747) (lf 1859747)) (node (lf 3293453) (lf 6125057700878335901710) (lf 3293453) (lf 3293453))) (node (node (lf 87650737709102135901454371) (lf 9060433996) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 13356277955) (lf 1116988373153300526) (lf 13356277955) (lf 13356277955)) (node (lf 1941675) (lf 1022401787740766228) (lf 1941675) (lf 1941675)) (node (lf 3391803) (lf 6125057705276382412822) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375437) (lf 1153035863883120662) (lf 77978150488493595035746308)) (node (lf 30239724216359) (lf 8926298190) (lf 30239724216359) (lf 30239724216359)) (node (lf 1035937878814244998) (lf 100062269456436) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7315497005) (lf 1022420479572934678) (lf 7315497005) (lf 7315497005))) (node (node (lf 1812045835) (lf 3375485) (lf 1153035864822644772) (lf 1812045835)) (node (lf 95119232770189) (lf 136348502556792) (lf 95119232770189) (lf 95119232770189)) (node (lf 131955422724240) (lf 9150548930943806783542) (lf 131955422724240) (lf 131955422724240)) (node (lf 2056371) (lf 140754334040102) (lf 2056371) (lf 2056371))) (node (node (lf 5570256915) (lf 94567060324396) (lf 1153049061109858372) (lf 5570256915)) (node (lf 33538930286629) (lf 139648580960332) (lf 33538930286629) (lf 33538930286629)) (node (lf 16711885015) (lf 136347495727180) (lf 16711885015) (lf 16711885015)) (node (lf 1007707) (lf 6493893502061884063756) (lf 1007707) (lf 1007707))) (node (node (lf 10403094669) (lf 139647037456436) (lf 10403094669) (lf 10403094669)) (node (lf 12685107373) (lf 94566322225196) (lf 12685107373) (lf 12685107373)) (node (lf 62129454243941) (lf 139646433460324) (lf 62129454243941) (lf 62129454243941)) (node (lf 3244315) (lf 1153049057485979662) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1089541) (lf 3359067) (lf 6789140497428692369440) (lf 1089541)) (node (lf 2751782949) (lf 117656804687958) (lf 2751782949) (lf 2751782949)) (node (lf 14027399367) (lf 139646433067060) (lf 14027399367) (lf 14027399367)) (node (lf 17114718439) (lf 1022425977399590938) (lf 17114718439) (lf 17114718439))) (node (node (lf 1155085) (lf 9060122629) (lf 1153030367398641702) (lf 1155085)) (node (lf 26941189316623) (lf 94568604205100) (lf 26941189316623) (lf 26941189316623)) (node (lf 2007257) (lf 9372026953419035902006) (lf 2007257) (lf 2007257)) (node (lf 8121147479) (lf 1022424879901212728) (lf 8121147479) (lf 8121147479))) (node (node (lf 10256777027746147745798) (lf 1144008871808172039) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12416639127) (lf 10604216410) (lf 12416639127) (lf 12416639127)) (node (lf 8523604059) (lf 131948912263246) (lf 8523604059) (lf 8523604059)) (node (lf 17249067231) (lf 1153012773467504652) (lf 17249067231) (lf 17249067231))) (node (node (lf 846764701211852940) (lf 100064484622390) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 12550791327) (lf 1144009971319865390) (lf 12550791327) (lf 12550791327)) (node (lf 136905372803303) (lf 1022405085738827788) (lf 136905372803303) (lf 136905372803303)) (node (lf 3309863) (lf 1153011674492731412) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1368199) (lf 3539301) (lf 7674692299359418548256) (lf 1368199)) (node (lf 15637749925) (lf 9060712538) (lf 15637749925) (lf 15637749925)) (node (lf 42336231399437) (lf 131948912345140) (lf 42336231399437) (lf 42336231399437)) (node (lf 141303419314385) (lf 1022435873407041568) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 783713206245908614) (lf 100066162434102) (lf 7674737344151785357360) (lf 783713206245908614)) (node (lf 1450033) (lf 117658348077108) (lf 1450033) (lf 1450033)) (node (lf 47834326425623) (lf 9371909862027747311674) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577781943) (lf 140752723607612) (lf 16577781943) (lf 16577781943))) (node (node (lf 3825410071) (lf 1035923580733145134) (lf 3825410071) (lf 3825410071)) (node (lf 66524279136297) (lf 139648580960380) (lf 66524279136297) (lf 66524279136297)) (node (lf 6376071201) (lf 139646433460302) (lf 6376071201) (lf 6376071201)) (node (lf 3514795) (lf 1153002877996924942) (lf 3514795) (lf 3514795))) (node (node (lf 10671546511) (lf 1080966174076698682) (lf 10671546511) (lf 10671546511)) (node (lf 17248526521) (lf 1144009971320061998) (lf 17248526521) (lf 17248526521)) (node (lf 892971) (lf 1022407284896333838) (lf 892971) (lf 892971)) (node (lf 3522869) (lf 8560226080294565445652) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1253511) (lf 3457393) (lf 1153049058693939232) (lf 1253511)) (node (lf 6862972516324592599178) (lf 139647037456484) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 100949364644899552838074382) (lf 9150422830154240180278) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 974899) (lf 1022439172210409508) (lf 974899) (lf 974899))) (node (node (lf 14026940559) (lf 10604216325) (lf 1153043562746331192) (lf 14026940559)) (node (lf 11879686313) (lf 100066162343990) (lf 11879686313) (lf 11879686313)) (node (lf 135804653068439) (lf 1144016568390221882) (lf 135804653068439) (lf 135804653068439)) (node (lf 136905641238745) (lf 140754334302278) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 14564139161) (lf 117656670355508) (lf 14564139161) (lf 14564139161)) (node (lf 1531963) (lf 6863008545114027376684) (lf 1531963) (lf 1531963)) (node (lf 107598678076771388835266596) (lf 126452159529050) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3244303) (lf 1153012773601722382) (lf 3244303) (lf 3244303))) (node (node (lf 12013854883) (lf 126452763508812) (lf 12013854883) (lf 12013854883)) (node (lf 55530505150531) (lf 1080959575597547566) (lf 55530505150531) (lf 55530505150531)) (node (lf 1958059) (lf 1022413882368851988) (lf 1958059) (lf 1958059)) (node (lf 3195197) (lf 7305658333195195957270) (lf 3195197) (lf 3195197))))) (node (node (node (node (lf 1597573) (lf 3440975) (lf 1153009475872096282) (lf 1597573)) (node (lf 88858040197222780681601030) (lf 126452897726542) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1646665) (lf 102259816349748) (lf 1646665) (lf 1646665)) (node (lf 8523751535) (lf 1022435872735952918) (lf 8523751535) (lf 8523751535))) (node (node (lf 2885804043) (lf 3473789) (lf 6789194543922755797030) (lf 2885804043)) (node (lf 130304007577741) (lf 1144050653854679160) (lf 130304007577741) (lf 130304007577741)) (node (lf 6107586627) (lf 1080963973643976758) (lf 6107586627) (lf 6107586627)) (node (lf 9224480056518695862450) (lf 1022424879364341808) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12013723795) (lf 1035922481221517356) (lf 8191327255104513048646) (lf 12013723795)) (node (lf 93091568025198314593337380) (lf 136350046027854) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16711885001) (lf 126452159529036) (lf 16711885001) (lf 16711885001)) (node (lf 1711436586065756268) (lf 7231790286609372577804) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1269901) (lf 100064618446902) (lf 1269901) (lf 1269901)) (node (lf 1532087) (lf 8855473077860397006892) (lf 1532087) (lf 1532087)) (node (lf 66528037642343) (lf 9372063008604333998182) (lf 66528037642343) (lf 66528037642343)) (node (lf 3244321) (lf 1153003977911222292) (lf 3244321) (lf 3244321)))) (node (node (node (lf 565253) (lf 3490139) (lf 7674593220167616217120) (lf 565253)) (node (lf 3288670245) (lf 1117010364392734806) (lf 3288670245) (lf 3288670245)) (node (lf 14564270277) (lf 8322138164) (lf 14564270277) (lf 14564270277)) (node (lf 1974385) (lf 1044959918455324698) (lf 1974385) (lf 1974385))) (node (node (lf 9887797121270329483268) (lf 9060335621) (lf 1153043561538371622) (lf 9887797121270329483268)) (node (lf 11142328842871013457934) (lf 837765198806204462) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 16443449493) (lf 102259816497210) (lf 16443449493) (lf 16443449493)) (node (lf 8523800631) (lf 1130525564609478712) (lf 8523800631) (lf 8523800631))) (node (node (lf 118209782161559) (lf 819750798753185838) (lf 118209782161559) (lf 118209782161559)) (node (lf 12282388647) (lf 136350046027876) (lf 12282388647) (lf 12282388647)) (node (lf 52232909938767) (lf 126450683117646) (lf 52232909938767) (lf 52232909938767)) (node (lf 141304358969585) (lf 6936804511016068513804) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 88521357582479) (lf 1144014369836744758) (lf 88521357582479) (lf 88521357582479)) (node (lf 1548473) (lf 819750798014988334) (lf 1548473) (lf 1548473)) (node (lf 136904835915945) (lf 1022418279878557708) (lf 136904835915945) (lf 136904835915945)) (node (lf 3522861) (lf 1153018271562596372) (lf 3522861) (lf 3522861)))) (node (node (node (lf 204807) (lf 3457383) (lf 8560172043696106668064) (lf 204807)) (node (lf 8560118009301034123428) (lf 126452763508836) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 12248998395249496195084) (lf 1080990361923141684) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 9445818464107210014928) (lf 140748226584608) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 2214731791) (lf 102265185689658) (lf 1153035865627951152) (lf 2214731791)) (node (lf 62125695688745) (lf 131951999451188) (lf 62125695688745) (lf 62125695688745)) (node (lf 103367511405016791359471638) (lf 1144016568389943354) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 66527500640313) (lf 1022435875822960708) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 5972893717) (lf 95666438111278) (lf 5972893717) (lf 5972893717)) (node (lf 11511025036863824265240) (lf 783720901484331052) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 193520355442720) (lf 117656066408534) (lf 193520355442720) (lf 193520355442720)) (node (lf 3211529) (lf 8559964868217642598414) (lf 3211529) (lf 3211529))) (node (node (lf 8191075032088930599054) (lf 102263507877946) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12416589985) (lf 1116988373153202222) (lf 12416589985) (lf 12416589985)) (node (lf 909355) (lf 1022420479036063758) (lf 909355) (lf 909355)) (node (lf 3473719) (lf 1153049057888632852) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1253509) (lf 3391859) (lf 6789194542823244169252) (lf 1253509)) (node (lf 33538124898317) (lf 126452763689062) (lf 33538124898317) (lf 33538124898317)) (node (lf 62127843434573) (lf 963870381587398710) (lf 62127843434573) (lf 62127843434573)) (node (lf 111830139851395718072385586) (lf 140748495216676) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 11879587985) (lf 139648580960261) (lf 7969885255928744820796) (lf 11879587985)) (node (lf 16174686377) (lf 102265185321018) (lf 16174686377) (lf 16174686377)) (node (lf 9076798002144061571222) (lf 117653784674380) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 141303956185273) (lf 140751447810128) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 50031738707979) (lf 9060515892) (lf 50031738707979) (lf 50031738707979)) (node (lf 11585104749883086422042) (lf 819749698503360556) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 108203214782563847118798886) (lf 136347764326490) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3195157) (lf 6936804512115580141582) (lf 3195157) (lf 3195157))) (node (node (lf 29140078370853) (lf 136348502523980) (lf 29140078370853) (lf 29140078370853)) (node (lf 109964384813188) (lf 8855473078959908634670) (lf 109964384813188) (lf 109964384813188)) (node (lf 1663147) (lf 1022425976996937748) (lf 1663147) (lf 1663147)) (node (lf 3178821) (lf 1153018271696814102) (lf 3178821) (lf 3178821)))))))
set_option maxRecDepth 524288 in
private def p32740 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x290a6a3c5f31a8e198274ec38d071624226a3c6830d160f1c38343d59a8a17cc90b83d504b2170c3304d458d1617cc34185c10cbe308e221870487ab485c90d83d51846488c38e8ed906023a72611d21724360f542fe85f30e3a199433085b71a8a3b6474e80fd0556487c6a38c22a43f0e2c90f4e9d9d3a45b44e8838b12f53a764e9838b12fd351623c871b0e2217f438e8d971ae633945368a6f1b12024431280fd18b60aac6a28d191736084c29b844d0c2e099c1c48e6d102e0a0c74e52258202024290bd21b07aa1a2c34187070b86170490b522394da29bc906522183c20f9a90bcec91db2485c912838907160c645cd92211c15485e2f9871d13a6274490b9223012148962fe921ea447199408083e6a44317f417e83e703460aaa90fc97f18b625ec1c68091241a2db406182aaa4370f54345871d0d063b641b987091d9205d40b88e0b0632316c61183e7071a0bf45b64d47871e2e1a1eac6830d160f54384921b1a8d48763b488950f15486e28b921b0a7614dc6ac521b8e3648626a3c71b0d061a2c1ea8d750e12351c29a851724331524788521793a6274490652158f4e1d7a1eac3d5242a0f4c7585215847208fc74b918f1d010f5690a87031e1617041ea83d31cc63ac40b180eb0366382c01d8f0b0d2a1a0c263804707fe0fbc77b81a100a21094721807102161d8e3b1812b10de1e0a412c761110e209290ac5f307a619823d4c8870f5129de5398a770121484e07b8090a42305dc048520f8a8634ca906c30105fe024241cc71923c920a644788288927124c41c481d8c4211fc2f2881d08e1482e426882295c32b846375209820602423fac7fd0fe9481e3ef920590f2217a452c8a50fda1cae38a872b0cee0dea901d165112d480618591ff8e320dea570c3b115c147f624d85330a5147ee44d8846a3f31aec3128728a3a3101c2be51bd909646f2434c441012120e641c886923a11e564498794a3ef1e848c9d19300e147d63cf87e7910e1f9a40ec86911362072419c8330fd7210c3f551f38c3e1ca28f8c86b0bc947be319873ca3db1b4439e47518ea222628f5c47f0c8d46c638b844b0c2646c23adc75b112e1c828f4c8a7106d46f638b852d0a5617748de51e7908e15828f2c6bf0e59212e38988a511521d6c3a88897107247923abc75710954796296852b0baa19bc38f51e3823a053a8f0c61f23ab1afc3944c3da39a30f2281c61523aa1ca227ec5030d1e13f28efc62d23bb1c5435f872aa3b71c5438f91d98f8a475e38a86bb0c4a1caa8eac7c50e49474e2b5856f045944fe89f8728a3a314a433c85e4902f11848cf88170cf2219e3ad88670bc91f062f282bd10d2226c3e051cf8bca225c4538866907f1d5c41f51cd8c26472e2a1871523921c7c44b875b106e22948ac51c98a86113431587150cd619bc39491c30a51471e44d8838a38b1ca48e1c493107147062418646a37f187c397c7150e5d46ae8d588aaa37b19d439451bb8ada15bc01a51b98d7a1514394481990f220628dbc899113621ca8dad13b10e146ce2258715236322a43a88839114a1d6c44b871f0cde14a28d7c61f235b1c5439547c5a33622922c0c5670bca21a43a887c110b622a4160858108de1cc23aac5670fde1fcc3a887550f82216c43582c10b0211b42f247598eb21f128d5c88f10b946a613582bca27b44f42f251a78e6246668cc82bca34b0bf415351a38bae178c32382b508e946863548c588e531c54394519f8a52118441b88a7102d1d4e42e875311561ca28cec8372337229c44b47c390f21f0a8ccc7c310f222b28cbc6cd06d61c2a8cac36300e21fa48c9c86f0ec546461f78416a31f011412581f1041d463602b824d058e08aa8c5c77f226f22543ce506b81ca078a031c06700c6025c05c50658dae44da831c6910d3a13ea829d06320ca108c8355045a0a64114124904aa0a709141239052a0c710942179062a0db010c0b78090a0cf161421d9180a0bf093412582a6a0bb417482f842920d9416e82d90670842417a82dc427085a416a82ec431085a41728c4c71d04e618028c0c0572301461e02b824f01214616122835e8003003c00082410409460e44a87c8a30308bc0198418a2ff10dc24a517d80b210ec048517ba0ee19048375073a0e61cdc83b517987960f1c8264fad9f621cdc7d651778ad61c6c367869ea2eb111437f86570b991e9e44a87a6a2e7092c02b81f1045d45c6163916f80ae0934118480b9126202a8b6c37106e602428b5c445012145a6440888f0fe1459e365851b09f5459645387eca2c71c5418586bf06fe4534395515da2aa1572249c7511151123e24780890925455e23e844908c1454623e8560a28f15943568611228d33a66cd915719d2225c3ad88a522b933a66cc8d9b0e2a2d1462f86ab22a20e2c1d18ce8a2c31e344438776a2bf1b6434f515d8e2a35248adc62b0e5d456638a862b089a1ca433a8528a2af14f46a45155a27621128a9c6ab0c2a0e3c39051518e4218346c2514f8e2a1cb4397866b0ba21c828a6c8a92297226c3f7514986120dea8a3c2030aed451623e855ca2871c5441b88390eb61d4444b88a90e3e174439451418e2a18b4131872b227f1794454913d913621a289dc8a7114944e63ab88aea26f15ac31c82290b2544d61f8841c8b8f14e4224840708e117162e2808f0b8d) (ReplayFast.packedGroup 6 0x80c84647238e261c8a8a4c26b229148562db86c910b9466e1019090a30716dc8b4c6310cc13c2e24d85410a552296390919b1149208643c88209dcf1504394475b8eb61fb22c0cee70b013bde189869e9dcf079447c485f8e3209ac1bd47bb85fa3b9a2c0c5810b2a29b42b287bb10ae24bc308898f0d5a080c2ba884f114e1fb41d383a1136e277c13383892401215618f885510f21f5242bc041008a0bbc13782a88f77257c785898f0b0216dc53f86290b2a29b42b286ad0f7626dc361821d0afe2164453884f0aea183c50147bb94da1ab42c085950aca0dac3dd8ef707ce24bc1c383ab073e18441318aa313be15d438a830910be215a3ddc6ad0aca0b5c17e892f0c22098c2ba8853111e1eec1468389226f0e7c4ef4f6f843a41f2788c853111e1eea785c98f14da080c49782fd1ded3c0e2bf922306f53bde02280411dcf0e741574e918f861fca714d1690cfd388e1018e6a8b0316040228e7d0b02011c5368ee51a8f15c47894d45846e3a4a4f6ce2300e126a60388e23017d254645387ed06f51606357858090d7080c83c485f8fea0dea42ec6310b1916062c08aa30d8e18cc38383c70cc116062c08a28906f20dc45388450ab9160629e85810e2318d417a86608b0318ac2c0881f136e1afc17e87108b0329b4039801d010224bc2c08a7f0d9218c42c6870706d608aa2c0c08100e600742bc822d0106007c20b861112be098c00c807d01aa011440f89b70b02080c4c745818d7618ac38a821d1ede41ec2368580903f0dac36687068e23010402282af070e263c154871504c209cc4ef8731061222a48a5837a87ab2174447881e82a305446a283d500fa12422f9c51709f5140e43c885487ab05446a385b707aa1c6c38885f30e3a199442f82fd10d628244fb89c5122627b435d86251d3a14dc281486b8082011c7818ee708b2374242fc56514a62a8c4ef8a7f14061aec31282fd0c1e112c49782670bca21ac43c88ad0e62150c51448258c4a15f23b0c8870ec201c23a9c82500e11a56038921504091a2e429888f11391a0e0b5809082a30f546a381510ea61a542f986651a8a1c6c3458683060248348b6885f0e111e26163822c8d2f224c3c440ff82e603fa34ac60d00a6016434b870312a226a434a487f913621fc33f49a99e063bdc2348dec8d2b1a5402a80590d1614045088f0b09a63bda4a8c0551c511a5e02b80550e361a5c345834d12a238a44d483291d9126a602b8e9692a326a44d191cb13851d4e6a38d451d221a2c34187530e12196c4a8916c8ec71d8c0384eefa4561e324a8cf0b1d621a5434585fd0be60154029805700b238a46f68e9705aa3bdc28082b709a625423bfc8950efd3a461ea8d4702a21d4c32d859501b603f408080f71d211da63b4918305d53afe5ba8ea787162e32748c6a90c1a15943888eb11e16398c6e88ded02c600e404a804b0e3e227c43c88550aea15cc11f82830856396e03880b91c47487c3af47538a2e1c6c3a94d2b821204da42fc51d0ea71524788871b0ea61fbe29985350a6e34d23a9c71b0927124c6b085391a79124e29d853d1a5505466a385b70b8616541ea8d450be6485c33284930d161a0c38485f30bfa1a5c388871b0ea61a5442f83a7075a054416a822f006600bc20b854f0fde318e0b6814682a30ac434586830e121c6c31f86dd01ee0b4404881510a3a05d40b6854d244e3afc7538e231cb63a4412280eb06520ba41b187e70f95217e34586830e121c4438d885f18c639b607b84909807078c5f3d1370ed1217e2b28c0f17e2300c29b86250d761cc4456887910be145c5f391d117c1318e34585f30bfa1a5c388871b0ea6318c74b8ded056e3ac2631c71b0d2a1a2c1188345045a0ea4019854f082e1fbe3f78505244d1fbe38d86950d16153c20b85051dde2cb45a4840716411d4e2b2805500a6015c52b8aa715020b541a686250d7625844dd821d0a6e1d4c2bf44939a8e1c0c90b85b70b8616541ea8d450bfa0dac24987ef22da009410783bf054d1fbe2f986650bfa03f41df82aa8927084c249871d13c624c473689928927084c2b2871b0e221a543459219083648cc2498133246e1fbc638922918c548de5d19229175d48ce38d92330fde2e5c5d7854317211fbe73687eea4671c6c6388c510a8630fa90cc6950d16486409984930a6213ec9134493869e1c6c388871d246618443f78e6d18e2318c35d84929cdb0e2410183bf1cd91fbe38e8c2504063a02249d23504ce1c6c3888493065a1f6c3f0889b0ffa1fbc458837b071231c4312873089271c6c3888ca1197a320c31287310896124a91ac3090616306a919cb8b17462dfc5d786bf06161894398832d246322ac917c88f0fb9486638d86950d164862916c6ad1103223c440867ea43314049139218905f221c417477391261dca915c8870f3d489e38d920f1b06355c29f8d6ea42f485c91352298d76189428084ff0a62100439891ab0af9489e3458683078e1c22911d2050fe5485e6a385c3242e351438d8aa724460c04048851d0a91488e38d8d831e2214d46ab521f912a1da2907d21f0a82483a90fcd5f0a8a34ea90bd21714ae487c29e8d3aa42f351c2db85370e220f542b28595242e487e6a28f110e36152428e920ca43705d407fc0ff0121485e29b8a810c4a1aec5168731115a21e442f91d10a2e)) (q (ReplayFast.packedGroup 6 0x21e60268d2a904b159c41247ed8c321fb243bc61924651e2602b878881ff096407f486f8e2a3c2a436c71723f9219638a91e490b3110c2484851879245e22b9c5650ae515f62b3857c840f00f41034209807a0822102c03d04090fee01f83fa87fb00fc1fe40bd807202f205cc039017102ee01c80ba817f00e405f4139809a04e209bc04d026d04ee026813a826b013409a412d807604b2065c04b0195033602580cc819f012c0674221809e0882111c04f0445087e027821e825f00ec097420b807a082a112c04f044904ae01d812a88170144205440d80a21032204c0510811103e028840e8e5b1c54396457f8ace15fa426c89b10a11d9645387649023229c42c47d9914e1f623a6c86f0e99201643788048f6b21bc3da47ab90de1eaa3b6c86f0ed91f3643787cc8ef321bc3bc480f90de20423a5c8870e95200e44388028f67221c3d9478d910e1e323c0c8870f011ff6443880e83df1ff40f747e18ffa1f823dfc7fd0f7d20ae426882a9037213440d485390f247c2421c87910ed20d6447888c8fa7223c3e94809911e214a3fdc7fb101120563fd883490031fec40a47f7908621923e7c8430f9d1ede42187b68f5b210c3d647b1912a20023d1c8950fed1d2644987488ecf224c3d8467f910619fa3b2c87d0cfd179643685e483df1e8c0f740718ece01c23afc76500e11d763af80708e9f1d7403840178e9e005a3a6c74d002d1d2e3a58016a2b71c548ad437f8e320dfa1bec71906f91c7e389871e8e4b1c4c392452d8e2e14b2294c7170a5114ae38b852a8a5f1c5c29745758aca15d22bbc5650aed318e02a8c6290bb15ac42e51ef8e3647ba8f6c71b23d9464602c9190a3c701548f151b98c5646e2833c25120cd45d612e91748457015c115422d80ae08b2117c057045d08ce02b82328833016420c441d80b2107220bc059082d105602c84148837016420d513580b244d239ec71b0e7908c602b823081ab014c06a40d980a603622c9c56b0b25052602a8148829701540a5414f80aa053a0a6c0550299035e02980d681a3014c06840d380a6034a062c0410189051e02a81468b2315ac2c8458f8ad6163a2c6c56b0b19162e2b5858a841b01141064213808a084a107c045041d0846022821087ff011c1ff43858e3a0e128a9c71322a522160298884a4471c4c9114f6f8e263dba44cc0451131215e30c8856a3a7015c8e95251850a0a04799524f87320ef23a4c749002d493606880ad249702bc3005249a1ca438436f90caa48f10642b683f30d3d491634f81272455490682c91070ab6442a915c5fb0bf202d48dd51398c4a15fa411d1391045221607b8884a42b1a143468704910b02bc06947d780a6015c16a47318ad608a490a44d5860e1c543568203063e1f5c3e887fd114e22c444287d90e6219fc26a832ca4471c5c38c8cdca3f72c842a28b2ca3b31844101828c9fa714dc59b4f6f8e2e1c546c1495192a23d5602c84fc9e0715bc2fd820f05512756224847d08e90dbe35785210e110db61b7836c93071b2c35785170e11254636584fd09fe0fcc20b470f8a7a14dc69d470d8e1a1a0438749098df21bdc0bc436d86da0242474c6cd0b860db4383489980f2009410745819faa3d542348fd280e7160403983a1244601cc38885b707420ebc2c088990c2a23a44e8897b14be29cc13386ab121123a61d086a90c2a1c442db8635075e1c4c1d688db04ce23a44ca89831213189445248e984ce080c18489512455226603987110b6e0ebc42b85811212247c49a86ab23b248ec48e47bb8ace18a436192448eb7247c48789071222159c31486c3043a09ac781475584d622ea1bdd1fb113101ce2c088e924461c4c039801d01021eec193822b246e1d6c49d897b12d6260c306826b06160dec10e86c30c521d544b9475b80e6020400e858111d2488c3dd8327045648dc38992410c2a1d6c4aa89d114be098c8a4821d0d8618a43aa8a168eb7160447492230f76490430a83070d561c4c4ea894304ce1d6c1bd49d58b0223a491187bb2482007430a86ab00e60204193822b0e2627543ad914893ab080c91b80451ede2752922c21d0afd488e0208045070e1fb474e896b071e24423f6c2fd055d1eee47487bb0c2a1fb449d897b12ce25ac13186a90756265445dc62d114b1c4c45247ed8c2a1c4c01b86dd0d56488c4cc89ab117624f413583092292159410187ed114e213c3dc87d10aea15dc146831f064a091c21682db248705748ca52238e26488c4aa89d122921fb4453889722a5488e36686ab0c2a1c4c101922312860c24133837b0fda229c357923ea447080c00c807d00e60ea4068836b003a01140409223212208b41e09182a44701147b89223078241f415b90848f77010402292410f762422920c8e9008201143dd86ab0e26241c488891d229218343ad52398d0e138c38448e9873e01140209233074648e447488c5071e2332474c3a311ce020400e8073073e01140209233045648dc1d188c5119a080c474523f8aca213c3e88575063e16541a7870691d30e8c02288c711d208741cc9078a47b1aa491dc60d0e431c4c39052398746235291bc56b242948ce17e827305511f7644787dd065948ae2b2884f0f7215d4146859505ae1982913d0871fe60ca483c47d58faa1ef643c87bca447010c0229219a1223f1c18d90eaa42f) (ReplayFast.packedGroup 6 0x193c30045b58b6a1fdc3c253d7a2da02442e1870ca7ab0bf4330539ba73622229e9c25504254f460ea854ea79f1af424d91428cd3126c8ce46678cd2179c33353cd8ff6005a449c5671125467638f919d247149f638f927d0dc11d9618386c50ec94f2e2be86e108024f2628384faa78f204444b53c5913e210c32153c38a0e13fa773c6bd1dcd4b8636692e0a783112423853bf889a11c29dec7450b6e207a970c71d25c14eee45588350dc14ee63fa88b123594ede07382e50172487c3e453b5a35a177c8ff53b38dc620d443a53b18c6647b2982d30523594ebe12b8212a75b11041ff53aba47220fc4508724a753187c30484870c854e9e13391fea74b07c4115539da73a22b298ed31d11554e8e2ba86e327432134445539fa27646b2447c61f0a6e223c394539d908619129cdd13b0e514e66355838b0e414e5e8da87288fc31eec10e88610fc20cba9cac1490776052a9c9c5c300e6024237bc11f02421bdc376869ea723037c0f1538f863608129c6c16b0e061bec378858d06764e2e0a593898242047c34f477b90021dea9c3c16d09d205229c2c10902594b0e2e492c30b9d09d6187827507094e0e096938186be4dfe3f58784a6fb05ac127833b06e94dee34b81348f63039401c804d02121d8a328c6510c961802100c703088e172a035c7b10efe01bc035812b025e005410083fc8f2720043c953798ebe1f3c173512f8ab644ba9bbc5cd26eb022c2915373a1b211bc7be53718206125a9b7c0850a4544868909130a6db03f424a536b826a004c10f53698d5e1c1a9b3c43b08354d960ba852297b32f64299853917b52f665f2853517b14d8e3209132a6c3023c0438494a6bf1c0c2e6535d884e1d82114c6d70c7208a42c6535b848200f4026815723254d660f6806500ce1edc3f587ad04460d842cc8208895712ac25d869ea63f03c498f535782461a7a9aac10902554d4e0fa820ea6a301b4034806f040a1eb43c2876f269f04b400680b8a68f01b4034800f00264d1a9a6c33d06661a7a9a5c3430d3d4d263b580b8a68f02e4977812aa68b042c095534389ea10529a0c78b267f1dfc095533d801a02ea99dc109267304ac3be869710f14cde3d68784a66b0ca40f68222a65f02549975333a43e1dd297bc12d25ee04da998c2b101a94cbe066932f0ee91e5e0888183026e1e343cb532fa43e02ea996c0a301e2034a395d13b22ca1caa995c69b0d1a0d32994d1ad264f45348ff532584a6083a991c25504194aee29b92baa643055498881110eee1e3409b4869808e21a298fc0a301894c7641a86e2a5531504954531b8d6e142429984daa63317448d653178cee47fa98ac11102694c4e07080df208d4c4604e80cca61f03b40718f649f6b00ec01f803d1f694c362178efca6170cdc0a653098d76475c8d58824a60f09ac15f5149886a4522982c83511554c0e0f68204a6030a6c10652ff9c0e0c7473c51db8d52476a8afd1550ac10c3638e830d22bd4bf60b4814ca5f703cc06b52f9825a4bde3bf878aa5eb18b439452f38fa60c82978c6a30e454bbe3b68782a5d7464c97552ed8d661cb2975c8310a254ba608e8148a5cf19d42ee8528a5cb0c1c19652e38cd61c7a970c30d0d3d4b7e35992c8914f18b445352dd888e173a96dc2030d5a15d296cc38b10f94b5e316872ea5ab0dac4c152d384de0aaa968c203063d4b3e357836b0e114b36618847d18754b2e10e90aca5931c7c3e2872c8bc3178429452c7814600d2962c6150e3d4b0e3648592a583059c0a352bf8daa163295ec6c3043a1eec903d20706554aee425872ca2b318bc8ac52b98d561c8a95bc7f90f0204b295ac765112d47de8fb81e2a5671d843bb52b18d46497a957c16d029949de1cd9276a55b05a40a352ab8efe1d723a9c431049212363a9848ca5531acc3519142a54f22a43a8871ea54b1834354871ea5471b3c31b873ca287450c29485d50bba1c7c3e28728a543211c422875122761c7c2e88728a53f44ec29485dd0e514a762ca84010b154a6e3e28720a53307d4106529787de105294ad25f08fa495692a88a0a52718dc3678439088e162a948c6370d9e164c2c582510b9d4a3e280802f028d4a36837906908d23db2945c25104554a26450871ea50f471c294528587f61fec0385283a0e241a42698fec8cff20fc33f52818156034293fc6af0a3e1c2293ec751111549ee12e85c8a4f31a942cc86e2a4ef09cc1c2527581560362939d07720e21b7c82a52718ebe1f3c174526f849208ec443526d827249ae34b874ea4d302ac069463b8c76499e363873ca4cb0bcc1788090a4c7112c436526186120dfa92fc6130e3d171e23e85c6a4bb1a8c929c61324a6496e8ce871ea4b303dc06b5257904220f292ac7570ab9494e24d924d889614a291fc253042548e62268528a4670bec17b8090a45300c40a351fd823a051a8f8c44b0a5947963af87cf05d5129e27e84fb094e051a8e8c25b0b9146ce28486e0a34f09ac1bf51a384b617328cfc82909b545e607a80d6a2b3098c4295121a17a15ec890514987de106226ac6bd09a944e6356923e9e171c5491448178e2e205a4d4c03913512076224881c9a5718bc8d148a78e2a469a44dc717233d2256029924c91271b048e8488f8c0e46ca446c54322b1171e31385c6910f159c89c48838d1e48e243ec7192291))) (q (q (ReplayFast.packedGroup 6 0x522604e9488a9ab00e4076949782aa525aa69c1d9265953460e3932ca99f18fc24754c980625322a66c0f701a5532e04b80e913da52e2157c7850fd60d92152c2a50bde0abaa64c4e90829531e09c933f8f261032416c513267e20b2a62c1770e060dd2a61c43b082d53060d882aaa97f10ec20a5409a812078aa5ed4a5025952ee07980d2a97303a422c80baa96f025c05d54b588461022a59c25d012152c60ab8249287f04d41b187eb0f214d060a99341287d52be0dc92e8a95b025406e80cca9574e240a454a98212529a8fac1e323ea0d8aa53c12b294b1dfc3ce81e2a9470d041a4869ea94310e420a43398232075c0a4433186720cc434f549fa65a0edca0b549d84ae45f2482c90512020242a4dc4430a454d76028935ca93300640108090a91b073ca46534fa43e4d3a8c2c15d063246149bfd37f025d525e02691f6a92b110c9a554938d961b2420c549180a20fa4942548f84ba172a054c15b2689029e05380a90c015236273947c9ecf03b40718f66a7bb092c9ee548b8f3e078aa44c4690199521e1a2918ca90b022c0478149029a148c36693888ec700ec3b154838076057c2178762a9030fa42bd840aa8ff0744940547d82da4ba2a3dc4a30a0951e62218496859b1a8c39042c5858a0b343005477839e4ba2a3ac4d3026d51ce07e80a9018951c6085831b025951be22085cea8db05b42738148a8d7013ca34c75f28cf1fac1af44ef8f6e088a090c4ef02420522a32c11d18c5518e1d58550841308dc0f68208a8c3128c28b86af098d517e0a9933a8a5f0444089867f0a5d02b605682c501a94a5e21a9296a2d7040c8b5545d859208b401580d4a8b70274065545989a63892426c575109a216aa2bc64127fd51566e3855b1b91514e78385571e19514605591baa89f38ec2ad8e38a88f17eca23544d80aa015c995544ba85239a475a831d1bf1379606f8de4a893107c9b69422a88f0ab499282aaa88b190472a40bf88b203a405f544386320574096544182a650fe08481349a3b165c68e543d8ad6509662a8c590b3e315aa11d4231dc610a477e4d45a84a351473c543b863a4c0a32cc6590b8950e60b1815b1c0550de19d822ea86b03c405180d0a867011402082aca863464c36f87e906c950be072942d812e02e2992c56f264950ae07780e11bc9319e6338c60a85350a46fd83171be550a618c831b1cd537d674383191be9509e767855b1da15096121823d1cc9508e218842d1db91a560f68694a83b50743ae542181ca03b46e3541f8ec21d743b5934f8efe4d3aa0ec77f025d35266a48e04a8373bf42ad8f06a833013c0258dd8a82f028c06a53f38c824fcaa0ad4151d5208e47495415848e08f474153f588724fd2a09cf051cae39642aa8e549e0b3c1477c85571df53c162ad85591e095046701855b1c0135262b58e071c0237dc6fa86411bfe119c2bd8d48a7e34fc43ce4c678b2e319aa07cc57281b166462f540b8ee6032aa04d37b0f35501e211875c9c6315bc5344def9c6238b418d8deea80b15c4727540382aa04daa00c051009a386a9ffc0eb23c94ff634686990ad615b420b8500a7f73c4c78486df1d894fe62b793f784ae083a781c07d010e03f40818f02a7eb15ac2b684e508314fce15b9378a7e3487c05c53ef9e123c042ad8e60a7db10f41ff42f985f2097433053eb8652383227cc04309f14fa62cb93e19cf2381c18d8ec0a71b10f49b6518181fa1242611c68d0d0a11146114e218ece1d3a534c255041d26363568571063d24ae7258e45063637c2419ceed1e0a134c710458985de198227cc11b014a46ea278c56b011a022c2e444c5888a196c9b844b38c3e1acc8d643f38a7633521a1c04d06863d821a5c3631066144a1a1cded1bd601440278f891eee0d2c2c285870b1213141a187050e0e13a49c64343809e3ddc9be8f811bd637b40288f890696162426293890b0a3e5c8c78f7107e63e4c8c086df131a29a418d831704063d5c7c2892b09660e6c34f834303ee0c4a1f9c04f1eee463c7b88deb1bda01447c4834b0b1213149c485851f2e4f9c1a1869f095612b41f944c580a23e240278f77069616147cb85891bda37ac34486af26fa463c7c08f71098a3e4c25584bf07e73e1c27c8f568697013c7bb80511f1201546f68deb07e60d2c1a1833b1f024f8427484f113063e4c8c793eb1ee213147cb53e19f02013c7bb80511f1245247c393e10d5e463c7b893eb1f2e13142b88f9312fa12fc9f453eb84a24faa9f0c0511f1245247c0804f1eee37b49238439087649fc7c9918f23033e5c7c391811ee10fce0278f7700a23e246f68deb27c208bc01781f727da13c41f9814aa7db01447c4804f1eee4f84117802f27ce3e4c8b98f710d5e4df47c084c51f2e4fae21d85ca898b1abc8c086df1f0e263426293e986363d5a9f3c16d09d2052a9f0c04f1eee45cc7b880511f12023c04593e11f2613a420c93e58062052a9f0c04f1eee093c7c082511f2e022c28386df0e1a263418d83171eae3e1408c81a527c23db29a5c1010921460636f857114d120c6402883089f30c6c2b8897c89e313c427c869e87e70234045841923020fcc1a5934aa7c7093c11753e180a23e240a584f509d24f7e7ca85571f254f760f8820ca637126c98d528b8b264a2c2c54f439e86423c14190cca7b703cc94053d98caa) (ReplayFast.packedGroup 6 0x1b5420884faabb30a4c14e8600abaf18ac5f05537aa6e0dfaaead18d07cd574e318858e8b1716e436a86310822162aae8c34f07cd573e17a83bcab9b077c1d69416a23f18b488f55cb82ce052a972c35525c95726a8d929aab8f225c2ef91652401571613595acab87186433055ada3fe480c390539fab5a174c2ec939f0e3d557e31b86cf2abd54f62d2953cab831f4c18f55bf8c0e1c7aadec085060556ee2b292b5254956e6979889c90bb1b5442e53b984ce4ee217cc2552a0a0be2adbc21d0fe248bc195529d8892190c94e84708bc3227444b888123d21782adac38f253556ce2228490a54f187c95355b19072564c45585d91101554e2249552ab5f08742bf55ad8e2621fc44088a9113a4c622bec59f0af9564e38b87291156564c45455ab8ad617147894f118c0a0b7496d8f1123b14ca6316826b265156a6440883b0a51569e8b2884eaafb1134abe4eef9dde04ea8cfd19f115556962fb82aaa6334c6438f55a38c320aaa45dc38d04ce185445d55a1841e0a92a8fc38b2a3d567e3028852ab3b1854a94545d849a5172acdc24d0605566699682d4aa7309bca9c5597a216444436f90eaaa77059ca9d55958c5a4a6aac9c881238e1782ac8c62d23594e7e9cf8896a387470c91c551faa3e21f205ec09501ba02f2252c4ff09fa129420b558f8e6e077aab9c10902a655ca935d26b026d563631b858aaadb55b409b558b83c206da22ec81908b95626094832090bb085442e558788621d82ac2cb9d0b2e2e92ac1c6c90b15560634486910e1555fe2248852aafb18bc429557b80ae01642c947b5843e1ed43c7554f8c3a553aabcc44b08c115fe30e859f0d6a15faabbc5dd08c155d601f803908c555ce97c8134aae3042c096556f8b3e1ad437155658ace559277bc03100663bdaab6c74d0f1d189e2b3862710a555ae04585ceaad318142d28642aacf11fc32155658d822202ab1c6370d9e1632ab0c04500820a92aafc2150b19557622a8646aab718243028d18aab300c40c74125824a063aaabc6d510b9555607d80c4aaa7185c4295551823a53828f5c62123d5553e2cf86449b33368c6c785991b3155362d28d9caa97188c32255498d921632209c059082600d2aa3c5971b4120464088870aa8b167c6c552879dce126c2a092871151550e17e95418c321992a9fc32b057a1f0c3ef553d8a06210c2ba82810c8954ee08c8148aa7318d417786190cc20a9c2ca81f92a6954de2ef91acaa6b18343548574aa1700d402c950aaa67186413982a6a63b4c74259539d8c3e181425985a52739481e10e92072a6316643dd552f8d5a1694a92552da7661912426c6050b2e2134a93552b871e098c16e915323b21efe3df88a2a5374a6c8d65529a732480c96c55278b2e1eea9d3c30907124e9aa92c3550d721b8a26ac56509a90d2e0b2834aa7af1d149eb452f894214ba9c9c5c127253c2e2b38f0a902f112c40b52a78c0e4a9a416c15f105952462109490a75714d49d5538382ba4e0a923c059248d2076304881c9137112c44d53b98d7e4ee2418c4251061544e0b2951287e714dc1f947b182aa1ec29c8c1612721080612e8200a6ef111c9bb47e18d861f82a91c43d0921548618593a6aa1718dca9051dd8c3e4772a84c25b2a15540e0ae9508a98b10f4a81522580aa4892a38c15d28e152260719488a90310b4a40547582b251d2a1dc2372875517607a945c85f3186417c538f82b604aa997c0dd265d4d7e120938ea59f09749af52798d6a49e22b4c6cd259d07be2b481eea34711148d1549f82ea526aa37c0f1293d0ce60b38338a88f095ca37540b84ba5312981c23726053c0e2f48f02a68717a4a2348938c4e224a989c43726854c061299300a61f038c989530b81de4c3a937c16b2615221e35d926e90f31aec443482582a621e23e3c6bb10491e26126878885d30384174940b0f8d4e9612593a48687012c1a1541781e2505a0a8c5eb02a1464621a9190a7734ee490055218d9e4a2a953d2a723b94b4e17792d2aa3f1fd44518722a3131b1c8c4551d8a8614b28e2d1c50a59546e2e885d72651546636b8592a4230964908551784a60832418c15907d2134c1fe88310a25545621b841aaa271b7c1b155118daa1642a87c1d924b1543602681590ec1492e0f68206815b03d406a80ad2495542e329829d060549a607b81d324d1200e01f88030ec2002c1fd528181ea4a029a8cbe720d54d1e9a39350aa130c6c0975507856e516a948d2910b8954162f385f7054d540e02380fd0122009c1ff55018f9a1e82434c175020221a2a7fc0f701a945ae07e80c48167096c8b540b1816602c430054fd8206096c32d8302a347196c8d154fb80660832a7cc3ef07fd53de309844b08b948960b49224a3131cfc8f74895a4ee46240c6c18d031646ea162c2c501ea2252a7ac44908b9220e27e86cb110613eaa79c437082d53c65978b230a7e2ce2a77c7730d2e03340068134a6df02249b754ed91621cbaa75c7450b6e1c32893c89f0a0615da88fc26b22c53e467c8912708d2447aa74c6310b15539e0c187950ef94d060849340a9cb054c9aa54e389ea0522a70c16b066e051aa6fd21f296d4d5e13c8210824b04949ab54db812a536aa6ec6df0a25536e06e80baa9b30fa4a5a5321807e10a48c94797813a037c0aa93210a6a1e5aa6bc4390121)) (q (ReplayFast.packedGroup 6 0x1b44282568d8a6a11f4af3d68b2bcd5a26b4489c8ad17471c3a8924d0cde497a666c62b19995a264e989e30d5214c42839295138d5a1e31b86cf2af55a162db9582a93b0114a4e54c9887253249f354d78e8a207a960c53b0a6e356a8d5c05500b214126d2ca23144200d2186c6af0619368e08c92c09b1b0164a6b4d79966a14dc5aa4b4d969a35e26a6c1cd28c92d365a685351a992d366d18b4d1b4a46ac4548751254a36325a6c3b116994eae38b93ab0cf255f2b41c62905795a061c6826723af18b433851aba2b6353243cd1d7235621e2b3fc437083159f618486ab2b5956de36195b6accb05548fb559f8aca567a8e7c5650c1a473c91e4463912e1c9222fc4630baa117a993c56b0b952296b3288968ce32294b3e8671264d59f68d6866b114959ee3038720a76b1afc9da567986124ed2748c5650c1e11242f2458d8b2616341f894be857b55b410e8e91057959de3039528aceb095c106551d889a5472b39c0a50069476e30691daac93164cb24858c80bf1e043a5805f0259417e82f8230ace3480c91e51b38d6e46caab3c6212acd59be318928aacb71594b2d52d38c324b4a9e5c6b527954f5630c93d4acdb197c330966b82061242b34d0d50ae24212b2fc3272749332eb2f8b028f8f16643e34c87990e0884665566799ba08846505665a276477aab3c5a52acd598e14880e7051959861209534a8cf519c3c84cd199a20884646565f844232c294fd1e9253d59768a28d0eacb718448ac5659878e199a710c449273d08967108224a62f0e34ae345df8e5e1cb42ef9316acaf09acabe56558c32541433252f98212054c97c56538a86456a900c7ab0fd138a638a830b1c524802b28c597168d122617084890c8d593e2cb9530a97b042c0ad94bcac9b07940db564b8d7e571ab24c43b2c8f095c2e756458ca61802b21c35f29171f9ca45562d889a58b2b20cacb05ba2adab1fc6210c462f8ab1ec59f0b2e364ab1dc6af0e1158e621c8418ac6f1b2c385563585fa568ab19d271048a091c3715289834e131a92dc6130cea19ac92d924c824b02c409251bda5de5392425c84b237a4aec397883f0cd6174494456318e86153ab17c469202d154e2648552a9674cb47c24cc5888a52ca581ccc5160558b63159286ac57187c9434ced8a761af48f94ceb82c247da1bdc4830c0e15741bd871e999b1acc3944cc599d6331466683b119d933663a191ee999b33348e68cd8ac53058c12391f6ac4f128c28b84fea6d719bc38f4695846e1a523d9c78d0f664daab12c0950195588e0a681470d964e22b10c43f008e014c07a9210ac3f1e0c096467f8e2e498c24d867eac3b1d343cc8180ab83454c1c782032b822272abbd5770c85586e24d853f24715866a9a868b8d164a92b0bc8490ab958564f6942eac27462c0975611871a5794390560f82121d8aaadc44b10a5544e1249512aa0f0384a8353cf8a6e4f3a96dc6072ab54b3e30892da94d3111c96741f583ea29a2a35c03d28d54e862cc93a124f1215630892db04062152b06c15b0ec5582e2cc8d90ab6f0c2cadb956cac1319fc436558d8d9e5632b03c39d175d0be617e82f8ac0b0e245d756038c66550ab00c59f0b32315a26fc051009a137aaffc6211aad57f60428490abef11f4a7a55e7908e1572af2d2032ad9578631084830c8554c630e8642a78f4a949e39530a0c71c6c368869f0a0a418c0b69389028d55b6185885ea5ef042497b51eb8c1247aaab4c621090655a29d0d3a12bcd1626345871e8a4b186431a858884431494afe830b1152452c1108267274e22ac29286b90e3255b42b286a50c222204454914b06fe22b438c8c510a4e578442955258cf24932110c8ab106a48bc1108525061657dc5cd9525174d56c624386090c8d54965b986a50d720d54a92832b0dca49e42ca82150a122e8caab8b94aadb088429288a922962e6c9d38c5aa783187c321531981ca47da8a8c609171d217629e915084431494110866f0d4e314429b88391152471c9268c348bc711f49e042218a4a1ae41108d731a1e159430785e326322fc445695e52be9178e2928221075a2cda110c2790a4a1ae418587190a6e20e4ad888ad115622a424f84a109361f4c91788352296178c0bf852710ba0eb4aff86b92bf20d54a92832d06561b940ac8137047a1e443c5877f02560c8c01e956d044157fe62d8bb5273e30d242ecb41165a2b8c35c83552a5e549493c832b169e165442e8b48abfb1c3c41c55e5889234eaa80c1e507794c6641c95910a6e2fc2444c88b11121d4489d9318987354040f14525abca0e2c35186b90a4a1834afd92c90a7a30e2afdc537259114961858c490a4a30baafcc04f009a0cbaafbc835173654bc5b9557f83e24fdaa9bc6132afd4e7e2b2860f2be9149630992c924be4e7c292889722764594a9b55f58e3218b41358852abe71a94185835504064e9c1c495c10fe157c63539524aadb1ae4195832d0dca086c0ac956cabdf1c64133860b10a557b62438c28abd714f48ad55e981d647da8e1d5d70a86470a8e2c13106e9178e1bf85df0bc64712af3c6a50c1e15d2110c1ed0441579635c86a32b8d578e29b924c84431edc3d6822124f2081a8a2c53d228957863158c3eabbf18ac61d55d78c56150c39455c98c5a575aae3c30b2a361c84ae395c8abbb021c0428374abb7) (ReplayFast.packedGroup 6 0x2dd2a9ed4d70732581ca6b839d2a7955be2f885e92a8f0f14330553da9ae0e1c5ce8b8d0c1a0e9c5b0952d84d659f2a6bc34b073e54b417e82f529ae0d2ca9683cf05fa0e7c1a68ebd18e2309c1c68ed6aa5b17ec1cf834d0bd20a9c1d383a929ae2b9475ed52d19ee207c75e552da2a60e3c44b8e6b22ca080c9d38ce6a9af2e745d78b7516c22e34a60c60d2a511f2e7608e791daa0c5c1408b74869b51341b3834b0c7e0c9c34685f10d3617a42b7856d008a4c941078211231e4fe411a8279069a3b043308ea9078a0f449a18ed51cba4f840b087cb0fce0d7c18c80c12d5e381aa02c68d0d0a1c2c32b8708a7c3091407582ea86cf0d2c342859529ae0d9a6bcc56b0ada13a420c43699cca15c47444367ad560d9c2ca834b0ad61f541b493e11b3e35e41e793faa7c30da49f08599069615ac2b782ff05fa0834a13839f078233d41c68e232d2135e68c2816d289a17c42f4920d08862d2e1e7865e86d34f842ca834b0be217a4331847906d2141c95288a10eae0ea45a585991af215725a5c56b16951f56542859915350da61a585950bd217c4331856d27da16542f4834b0be2198434c8685098e0da42fd85e90ade08441e294c086d31a1434c84c70bd217ec1b481b3054d0da63428699098e15aca1381b3298a5a421b3d3e10faa0da4a0285950bd20d2c2f886610bf615ac2b7836707ae083cb4882a7284e53161c78e22a84f2eb42cc8ba486d316541a5868529ae1f549f0856b1b16365435a86a30b2a17a41a585f10cc2198c1a786990bf615bc342836706d20f5c1079691073e0a9c6738b9d07160c248a98e6b1d36227414187d3106a370419086e5298a04a428384c68fab0d3c9f0834b0ad60b5ca0283e107a60bf4b48839f0faa2e741c78ed68fab509c2cc8b030faa2e92a13cbad19ea1f561c787d4a80b16541a5868529ad4fa60c68384a7c30d2c34285951b2e15ac6d0859929ae36a28c2c56b0ade1e249955167a80a3912747d4271c990f76360867e869715acb4c834b07ba31beaa38d9687bb0d2c747839f19ee0f741e28f1287bb0d2c55183dd1d1e3b04637944d0d1a1a6c2b7856d1daa0c6418b83891c0e39e45d7918f26860d3406096ae9d1f31bc1ee834b2d3217ec2f493f9073e0e9c747944b2da20f3c67b82a71e23207c5d78ebd871239aa747c387073a2ebc6cb8f11181d31be1a58c7087bb0d2c638969906d655142b585c507ba0f5c78943dd8ad60dac2e296992a8a38c473c834b07ba207e6cb8203175d0f762fd85e9078e0a9a1a5d6990bf617a42b5860706960d3c1b58e310b8a55141ee86ab103e0e7c76a838b071e2c0c67a8b8d0c3a1ad415382d72a59207e1a5836b0ad617141eb8e8e87bb55142b585c51c620d3c30385fb0bd231746328c6f0d521874ad5956f07ae0f844488ed5054e54f45ba434bad320c9ca26834b22ce4fa41ee8ec11c0e207c9f08e7904824e0c083810b237638fc0c38ae4903f15bc99282111d520e748c28ed487bb5a641a5916727d2513434685fb0d3617a42b5856f0ada5b1c2d383dd264a083c108918f011e021c1ce82ab069a0ea40609479006a050c20c855129e2352475e83191da5169e2b596cc87bb5a64aa2868522ce207c1a5832728960f6c1ee839d125656142d396ab87522d0a2d3d5450dba15ac2cb85a70b52080c5418a871cd2399c0b080eb23294fa62b58045132a29cc9f48a84a2cf459cb5556b586364e0ab55c56b0b8a0ea496a85512d6d459e2b585c506961a642b686850dfa4eb42634e8fad321a1440f96aa8d1714cc929434b86963174b4c8607073e0e9cb65434bad320c9c2b596c90b8a5ad436e96d10dfa5b0c1d4953b0992459c1d383c507a25b3c34585950c0e191432180ef0d5254d42b9823f08520d2c75d8ed11cae3a3c18b816128d5459eb59856b0b8a010c098869904a217248be854f22cd5b46b5a856b0b8a4b541d4953aad935b44b6486850972465ab68c4b92d8d4b0e12b949d088e4b0ab67c6230c3a3012b66cc5d0b2e31922c4c5890ae50d2e3218645047e0d2c2ad8e4aad972ff4a948ce6ad6b4cac1d396b4ad931d1cad556c7ad321a142ca91972a895b167748edb08b23712b61c8732d831d4495256bf86120e2c18f56bd810601ec34686990d361a4c34281a7032a4912b5dce7d1d5a0a0c6e756b99cfa3b1418d8e08ad6f53c478756b584a2474ab59c56b2d63022404385c8ad5f046401a56ad8ad615b4a6156abab5655162b59544ab0b15acac25545aa8a16942cb8d9eaa8b15acaa28d94ad53190475656a78ade0a64a8b54459cba511472456a584062ea2b51c2031cf91f5618486ad04ce080c8ec87d5063d58567278dc31c6a03940ad9614ad4300349c7569f8b3256aab4ec709088e4742b4dce711de215c476d5451823a5142b4cc3a916a15a5e22385c8ad2b0c1c1954f1184c63c42b49c445264d5a466378c5d0b323192b47c0e52d13056c0f152138886484a166c61505994aa686f909705063d2a186c4a306193e5628b870487ab171c1ea889293b3126c95445c38b82170c04849d39f1e11bc88e49cfa256448c2348f948a0b278c4e785050a6a2722282c9c92d12141c282855d090627644e689e7239618344e949cd80ee01ec8c485230da2128c8d54505889a016402a8847108a471c89d923910da223424c89cd13ce)))) (q (q (q (ReplayFast.packedGroup 6 0x39346ef80df28b6216e3b9884d8f36078a1bfc05500ae0dfa0c6c2bd069617c42fd85e90ad621349a1818d05da0a9c8b982d5075a4cb2427c3551d8106362fd869b181e2edc1c5818d17a521362fd869b0fae0e840c6c18d07091f5e75f8cf72c0a31c23e5c5a7079e1f2a3ddce111c4a15ec70d459ba7d6391a160c56b1b420af460282c1075a166c2b58ba51b1615bc1088e2318c9166e2b5834b0be217ec2f482ed054e0aac8b99598858315ac1d08c6f16050af62b5856f06960ac411982c11d2a0af410e83990ad62a141a582b12d4a4f5a15ec2c1057a15ac2b7834b056208cc3eb8e9485830af42b5856f06960ac411982c1043a0f3c1e2859b19ce33dc42786a903f221346788745278e33d22cdce871d0617ec34d83850f76166c6dd82852a79166e74385a71d0a15bc2cd821116ea0a0473247bb8d3617ec1c285a71d0a17a413c9433055622542cdc1971be90b0615e856b15122a141608b0286ff385c1948e8685830f149eb42bd94e20af42cd826b061615ac2b7834b056208cc2d38629043a1f843dd8e931d0a216c43083cf07a2452c3ac8e831c8e0dfc16080eb02224e4404e879b0ee61a5c0669403080e5ab47454a71861615ac6c58da11b3659c442f42bd8b360c2c2b582bd070e217c3f987f5240a228c3dd8a831b150af62d3837706960ac460486850d1a169c53887070e12111c2cd826b06ee15ac2b7834b056208cc16b91d105fa0d9c53a8629043a0af4b648e6494eb15ac5438d8a94e315ac538821d14ea0f0476b8da11b3715ac637c38b18c929d61a582b106ee169c53a8c09aa020f9a53ac56b069629c415896dd043a0c2c1c3885f0fea228c53a4a87974a46946324a83a47a368253ac3870ad6362c352923b1b4129c62b5856f06960ac41198e94909f39942fd85e91d0e0a9cb64459b8ad615bc1a582b10466166c74a868d0d0a169c2ca859b0e0e582c2f485f10cc20bf442782b1069615ac10e96dd1b1657ccb48459b856215ac2cd86dd0e8a5b8c538821d1812362a538c56b0ade0d2c11985a71d0a09241e783d1078a3a0c7238e8701d605841c5948b06c9166e2b5856f06960ac411985a72a8a31bc7428249079e0f441e28e831c8e3a1c0758161150629c454c8d95153a36a42cd8d9a94e316642d08a7114ea366c6cb4a83aa8a15ac5418a871b16367c6d085ab1b370e348f24c6f8ad608746c58da118131834a948c648b4f0f2c2d347d7960608745e945a78fae3c4c1df834b27c61f5c2f885fb0bd215ac2d38c09078e19846cd8cb7043a38c473282a727d130261e385a70bd20efc3eb85f10bf615bc330960b2dc630241b883a1041e31ac67882a707164fa473545a78bd20efc2fd856f0c7e55141b8820f0b4e5b84b6f83a118de0a9c75e958498df31bc17696e4adc355142d3856f06e2083c1df8c6f078e5b82b72cebf1dad5b862fd85e9054e5614b70838f1d355b8e6378da6adc30b74ac256df8ad63014604859717f95b766cf8cbb043a303295ac49b0d8a4ad2b6cd6d91dd15b5eb6b8e50ac1755142b58b4d2c16366a986d30d086610c477c530da61a3c1ab6dc56d27d95b6677e857b1d195b5e723857b1cb95b2eb658f12a24f1834354912725495b5621684331dbd5b4e73782091d114f8e2b5856f27c55b462b5856d082d5b3e76d85711ce15b3614282871ccd5b2e74a857b1de95a964e18a89043a2592637c56b18dd5a8e2b88e74ab4f3c4c77285711cf9509e8b38e5ca7d33644b528c6aa7af17ec34d93e89e0732f460e838b18f51f5e78194270dfe1c0c2b5834b0ade097411785f10bf617a41b983c707921f5c16a93ef01ee11149c9927a9e07509c37f85fb0bd20f1c1df93f9054e4f5ca1393f907920dcc37f87030ad60d2c2b7825d045e569c9f78e951cfa111410e927b17fa258c78155a7869632b4a1386ff0bf617a41e383bf27f230741538e7d04062e029ebc56b1b163194b518ba49e072edc4b2820327ae3c0c5b054278ad60d2c12e85cb011a0dd28d2d2cf2b4e4e9a4cbc447132d3a9e12e9692932f096c993484f8ad6509c5ce43678ade545a1a6ce49050239321a5c34d06ce09741a585f10bd215ac1b585cb2d2638c42238997234a0e7c4278ebf1d9e3b44753866507be156c7264ea7932e0f8c74749978be217a41e983d70cc9213e1a68c711c620d2c8d2839f109d0d9e1a6836706963a9cb6696cb132e3b52b66c34d06ce0d2cb6696cb1daa0e7c75f56cd869a0d2c2fd85e905fa5b2c71882a69d4f0d341a58ea72d9717c42f483d307ae1982753c34d06ce0d2c2fd869b1daa38c473c8ea7032e0e148d296c99d7e207e40f8c709d7f5b2475f51a58bf617a48d256c9871e0e346134ea786ce0d347188e791daa17ec2f48dcd055a0a1c5d78b75073e3a9a4cbce3125fe31c244ac5f10bf21a6c2f48c27132e22545ba56c79b823b2c22c8ece831b258c4b2818cad87215c49a56079b6e39241418e44aa7b24e449a818ca9af0adc7234e2f84a208b2716ce2d1c5e0a0c6da4f119c8a392c18b8e4c8f9717a42fd82a70f963aa2427cf1119ed0d361a694d72a7a581c427838707320f14b6196a319cd5b0e35596b78c2a0c24b57c2672b59213eb0394d72a7a0d9c6cb92cf109e45941cc93a719ed5aae74c8e69050636fab4cc241048a399ab03c3a915c954f6a6b953d073a) (ReplayFast.packedGroup 6 0x1e9c094803b0d321a6c2b7856d019e3a240278e8314e23a7c11c8ebd1c9e056c6ef82b1056e37840298ebf1b16010407880a3006a0dfc0684d8b9d7e3af40678e8914e23a7c11c804f1b1600ec6e18df52c293afe5388e9f019e3a2401d804f05ce1e9c74182391d7a393c0ad8ddf056e378415881d124e9377e76e8ddf1b1649c26efcddf1dc93af65388e9f05ce1e9c0678e891d06487c75e81ab1b853af66fa942d032a38d26fac56f04f20a0c9918e6e94e30b9c3d380cf1d123a0c90f8df51bc23af46e1809514e2393c05c827906ce3afc7374a719bea378475e8dc3012a0b9c3d380cf1d123a0c0278d8b1dba487c01d815b14e239bca6d82370ec21ddc23e80cc9d7b0f4c2b793011cde033c74482e70f4e1dfc765831d287609e4aaa80a51c6a042c096815b187129d60858a749beb0b9c3bf80531c6239bc6fa8e4f02b63af402080a32376041c0da8ecb24630c740964ebd819e3a2417387a71c6239bc6e18ebd22e70f4c7654df585ce1e9c0678e891cde37d46e18ebf835a3b2c75ec287287537d60d4931f1bea3b2a741cedd0ade03bc07180e901da3a7c6f08dc31c9e06a4980931f1d9639bc6fac2792875033e6c58edd049e474c06780ef01c63a7c1648de09b17107c6fa40cf819e4f8c19d8e1902a63194193803b23261e3ca2040cf849e474c158856f1b161e3c3bc8e831d3e0b246f09625019e370c23493011db639bcb5682431dc53a0e11f8d9e9c470c9ca2042e78f160b9c6c5cd8b27c530e61ef8e4e85cf3a241738e1902a630e401d804f13821d741e38e231d3d27062b5856d083e37d44e08e171dc6109c712c4171db5385e12e87032d25270620f868d0d361a4c2b586851dbe10949fe89c09beb15ac6fa8edc99770374b1242e785ce0f1c74f42e79d12013c01d85f10bf615ac2b682d70472385c16a8e2305ce022407980f7082e393c76e8edb02b6501a173ce231d1208e465d804f0f9200ec2b583c91c9e056c3ae841f180a0b9c7414e2381d6388a70bce1701b6039c07580e11b86393c6f080a30382034270bce89047232ec02787c90076385c75e82e71c4a1d72173c2d702d601542b5841f180a3b8c12e927b0dfe024431f804500825aec1734ebd9d12013c01d856b1c4a1d7420f8c051d07523c7714e179d1200ec2b580891c2e523c7414e179d1200ec70b8e839dc630146378e2582b6388e1e48e4e9c2f1bfc7724cbb82d632ec744804f007615ac15883c71d3e08e415b8de103ae051c01480d10112036c07980f71c9e3b740ad875d1beb10bca118edf0e06523a6efc56b0c7e190477186ff0b8932ee19b8cba9b3f38c47374c39847208f474f8c391dc532ee193878b1975366e264856b0ada134426c8edf2c723b6a6c5c33b064e32eea208e1898df013c11e875c98cb013c0268e890676386261cc56b1dca1bfc32c4c0987ca3b92602c41f2daa109c5d2cd791db52a1e36e856b0cb23b92541c1a91d9529d60ad812c94e30d9c13c80b89383491c76d421f84760ca410f4187830e46ea172c0eb18720b924dec0df01d6376a3e5c36b27c5165e2cc85971699169e918832e86970d545c442bd81d6078a0c6c34b0ad606346598cad057a32f43e58745196e165c2d3834b031a0af465e83c5079e4fe44de47cb8696063465e82bd0ad632ec3e5865927f20f144dec34b195a17ec2f489c08f970d2c2b5818d196632b42cc8cbd057a169e1e287cb03f2586215ec18d057a0d2c642834b0d1a1a142d387070b2a15ac659898319320f54647484f8be217a4332810127250af6427834b031a32b42f885fb0bd226f465e82bd0cc21994b49825713830a9c5c094c5183926f61a5856b031a32cc6568cbb0b3256ac1e1834b031a32ec42785f10bd218fcab7866505a25a4c11a825714e20e1c1a58cad0d4a15ac6598599137a27042d38ead1d8a39f474a8e611e1203ac0b08cbd0c1a48f444f85030ae610aca35820323c929c61c3834b0ad6063465986b5195a1a942cc85070dc2222c3a8923d1979213e0c683c1069626fc4e185a70d1a15bc342884f0e0e1c24388825b0b820bf41808091041a05c4a258c1c909f0d2c65e8ed7057a0bf45c0838f18390af61a5856b196632b4b4f8cba831b06341e082bc8e231a342b586852d3a1c1a2cdc56b0ade093411742c18b36392a15ec2bd075a2b9415e884f031a169c1a5868d0ade1a141cc839d19ce08445c682031cd20d541e28711075a33d4160870905a239941948e0f02da260c0a6411b808615bc2b680ab023600d2427c2bd031a213c388c3c50e21225604b93b6909f06341ce82bd075a2252160c5a7109e0b0244acab9234a2d0a388c5a70d1a17a434285950e221c1cb0542bd831a0e7415e8b6117fa06342f885e907322f4c5db91a50b2a551cb6f48618ade08421bfc1d7024d0b462b5856f04a208ba160c5a70d1a17a434287070e2233d46ca8bad2c1646920c6c2bd0582063416842e981be216c06542d185a22edc1d68ae485a3169c75a837f069615ac2b7835110c23a1c117823305a245c48b982511bbe3a6c735944b1daa0ba471984f91b820a0c04a93b685d302741748597075a2d0a430c5a71d6a0d4c1a5856f0652385c44a88610116059c1079428912b169c75a856b0ade15b408c942927f2083c76a808f0af6105c7664861828e07340e081d71c66)) (q (ReplayFast.packedGroup 6 0x38dc9eb8107268a2e0c3c182790eda02e26cdc56b1a874644774410f814a043c69696db07a23c0269fc1532c1d34be1e68ea0972315ac5c84d2d8ada4fb472a4b918cb6474219dc33b27c5167608c94e0821f100402580a50d1a1a642b580e308462e4425a8e57150e3974260810f1be23834280815f09a6583c696859d1a5d043e5c880a508022a1c72e84b51cae1a342b5856f0ada1a141ff808f021e34fcb6b822f0676392c38586df1a85043e2b680a508022e441ff808f098237c425a8a871cba395c6d580e300961a342b5856f0d0a043c6a596d70b3208bc6a9833b0e15043e0af803b08461aa49529127113a090ca418071002a043c086880108165594a5a4b91814a17e406380e30096011c2fd869b0ade15b40d584b5032a06b40d380b5070a0ffc03d808f08825af401a810726862e0e2b5856f041a2e0c5c88e6b1cea307ca41944b286e35125c8cd9b1da23b541219482970736c46fd8df3050e307c5c8838b1705366e18e8c1f983e30fc1c68b689b1715ac8c84d799e265aa478049a78652269a653cefb08d23bb22c4c6a90c1a1622637cf011e1e15547844833906631bc26784d11c3531be77584d91c3d30e60b494ae98131bf42e24a878ada4eb2538c46b08de3ba20d4d333017104a621c8d78814b02946fe80430ad606a46048c391dbe31945438167023213d476d8051084a066c0d981a7036238d47658e4f1b8648ac0b1803901ca04a40ec942f028e1dac3b0855b1dba3b945388eb71c620cec8ba8d4498cb1a3434c805500b2140261ccc090352139c5434c09814a37f4604953b150f38640528dfd0336069c5438e34981306a40ed8e191872302471a4c3983aa06a2604c1a903922a1e5438e4e980b014c9634ba582aa0444a04484d8d2e2132543c155014a37f40d981b11d96370c0728129180650ba1b3c11923750b4634686990a9e152415ec1d90a010ae632b85c4835302946fe84b91dc202946fe8edf0aae06a208dc05302350ace2b5856d2cfd06a60d38e4e825309e414382851cde0d9c74f40a58252029475b824504823a7c9928e6e825304a476e80a51d6e05740d48e1902120acc6e182b9025a1e0c15e87ab01de3a0c74f8e89230a166a15cc0a51d6e15bc18d83191cde3b2c1508210856706a470c8109009a04a476e80a51d6e057401d8dad0be217a42b780e9057a04b418d83191cde4c948c793f904223a7c744932b1dc6508c3318279065219044d48ca726f232d422a82b90566473a15ec109009a3b740528eb702ba00ec2b5856d0efa1e0c34b9193083e508c2118edb0832132409c832706520b4474441a982523b740528eb702ba00ec02a81a9057a1e0c5438ba51bc2012c3ae87a7180a39bc18d9471025a38d40838013040a30246e1828703423b2a604c56f0ada0104b394c0582523b7454381a9174a378405293251d3e012c75b815d007615bc8c793f904223a24771827927e52e960948edd150e0af43c181a900aa029475b815d007615bc5d28e9f180a39bc02294511c6a042c0968319231e4fe41088ecb1d123b8c13c82a118de370c90f89c0980b0af43c18ba51d3e04a476e8a87035201540528eb702ba00ec18d9471025a38d4003801328a21d7402087a71b860a0c1024ba5814a3adc9928e6f28e238d40e582cb25012a1e07780ed1d3e302472742bd82523b743d582bd01de038c7418e9f1bc23a24541c24d0592474a15ec1291dba06a40528eb702ba00ec34685f10bd21a148c98051009e012c76d8e891bc20af404784390876474c76f8ee30e160b2436f8e9f0cc619045a642bd807604a476e81a9014a3adc0ae919300a25b4476d41a9883e10bc2118ba51dbd04a60948e350216029475b815d035204b43bf879d1506393c54382bd1d3d2a1e0529325025238d40858eb702ba06a409687850fd61e0c3d58a710ad64e0c1b28327150e166c7728ee32da619742d2940c95070f4477249c1812e039c05c41a9825238d40528eb714e2057401d856b0ade15b418d83191cde3b2c992820f27f208441508e9f011e3b8c13c8dc301ce50b40d4876a825304a40ca8e4e8253029475b815d0252270407580e501be3a7c6e18de1264a01040ce805324d25144a258ee11c32366c97b49c1814a3adc0ae89c103c529c62b58235049209147718e9f0cb611142e449c1814a3adc3cf80cf1cde029475b93251d3e09140ae803b0ad615bc2b693f9041e3b8c04781a9a6ba3892067c79d0efe540a052c56b019e029474f81a91c9e056c15e879f13823b8c8ba8ee49383029474f82470352393c075815b150600ec4e0876085cf025405c41a9832a06a2052c1a905ce1dfc2b78a711b8601040529301033a39bc765831d0326393c0ad812d020e04248dd80551c3129c66028a7105ce38c473783df1c9e056c9a7828722e530160728c3894e338c4737831d22e50dfe165947e83530dfc72782e7243e38d40d48dc314e20f7c74f4a7181ce37d4a1641a99c6a06a453849c1980a2702541c04f18ca4f8c74441a99b163a7c0d48a8302160b9c3bf812d063a367a0d4c173019e03f402082e70f4e057c0a98edf1c32110c8c392251d12095473781a91d960a04a1d4d8b819e010408582e70efe09646c5812d02be054c76f8e19088648926c5c56f260239bc18e8a8294e3393c1bfce3505ce1dfc05440cf85ce) (ReplayFast.packedGroup 6 0x10340c1853f1b950b464de80ed01b61fdc16881b500a6028c5418ecf1d1a201c27c8dfd18dd13e62b793011ce613e4700943b04f20312637c7f705a2014c02080a323761a6434d8df4900f03b43fb856f137a4c0473982d115063a340298041014646ec08381b500ca1e943d58783100e38749bd8329078e3ae2403cecf00820d9c9188e008fef15bc4de856b0f12037c63787f71c06378c00a89bd172237a42b793011bae15c46ec857b100e0f846f548079bce37a4346856b0d0a1c2c6ee86df1b0d1fde06f8c6f1c06378c00a89bd172237a42b793011bae15c402080db0ad6110c3fb8dd31c1e37642bd8a63242246146ee832919491fde221801501be31bc7018de307d226f45c88de90ade4c046eb8571008201a406d805502da48440488ddd049a37642bd87f7100e0ff23fbc1ed00d2019c3db87ad0fee088c10483550b65383e02b859b242246121b4c01507ea5b3c2bd83689c0715ac2b694f29bfb075c16580d0972311145c84de187d21022637c0a3137a036c16580d48f6b1ed409a49bd81d603b406d86990d3626f46378ea100a6028c02091bb1bc204cc0cf8df58362049a6f0ce1329a63a942ab88591d45316612382490486378474c4c098ad6302215cc56b0571302632b8c08950f487c3bf96a10175249e07284cb8152029697794b6802b029425a8014845b108c8c940f3884e464a00ac0a5150e132c00a80f31c62249a079c015014a5b6c079856f18b2091c121822d194e4c046cdc55b1d41329e2ad8e72845b00542658ca71b36005462c8243099608d41238de100ce0cec1164de19c62399a116c56b0ade08b415893e3064e2a0c7188df31b72383c6eb962522c25102653ce311a89316605296db283603ca493cf07048639d200ac927014a5b6c98680f30ad63c1462c8dc9002a452427a84c11c3e1ec4a08401589960d3c62c8ca7124e372405296db261a350c77580f3014a5b6c7828ef901da15b41ff84c1011a50e4a08875d00e21ec46f2921f10021d8c70f944f001a0054a3b80bb099211f4a5a4c5981e60294b6d89271df203b4265930d0ada1304a1c941107fe10d46a18de5033e513a493c4cb014a5b6c07981e127de156c49380eb07c23a82493c0f30ab6132c05296db261a249c6a181631bc200ec3ae80710efe200440a8c591bca144ca2786dd1bea067c6e34df59dd24e3c3d880151c3a10349be96d89bc303cc05296db098250426c5d4df0eb9329e01e8039194d350e62f833b2801316626480f302c60294b6d8ee900a2133c2698efb1c3a05aca3b8e391bca130470049279b160292265c0a52db603cca0d80a501e65b6c2658ebb0ab63ae2265c0a5098237846a1868d0d0a1c2c07989272db64c342b683ff086a37d42658ef91c063724076819f0ec6042c71d44cb8dbe155c2ad94111b8e3ba40cf81b5289e3b3c085831918663164627882d0c1e132c44d4df5814a15b41ff84352db603cc0288eeb0ab63ba26f2c10b0ec537862b782351bc20924121820f1cd1378611a856f1d8209041078e789b5701446ff4d4381e6249c05296db261a15ac782941b1b3650446a18ebb049236ac775914909ea1ec470f4dab849203cc07280390ade01449ae875d0ed61dfc9c79503001a39d49ab80b89a8703cc05296db2836366ca088f0501ca00e4493930d0ab63ae436f82491a8636ac77480510eba01c43bf881529ca144c70e84c9039e152a6d5c0f3014a15ac8a484f50f6238726a1c0f3014a5b6c072856b289e350c08580510ec5366e26080a4866b091c11f82451cf238c4760422f8ad615bc1278335045d329e6dc8e311b7d0d9e02a836698df03ac0728dbc98cf058c0aa8e1e98bf01440278e8a970715bc107492782c61a560b08eba85a303b46f241439e0e5164778410f8ad650f40a185970b4a317a079c0f307a2043a0afc6570929043e052810f1baa15b49d696db0982397472a84311be21a546db80e9124e0b440ae815f1c96588472b42d185a239145418e47009e3974121803d0eba1dfc1bf93451c550dfe07a837e924f395434a8db701d237c472e843105a23914121803d00a6011c2f885fb0bd2511433196070552249c5c194511a7e38325c1c9271b6e37c4715942d0ed62e0c3b046959be21a545c1c15f096a395a34ace550d2a03bc7248a718596505a34ace5d05a239141218e5508621a54029856d0ade011c0518035020e1d8c6f846958ada0144728843507fd0b4672e8e311c965b6c3468685096a395c38586df264a17c42f494450cc62d32079c10f1cc2029425a80a51b5637ac0798c6e828715ac633943c81e7071c07980d70ad646441d782d0821f02940878b83014a36ac0d3856b232229c465380c70ada12d40ca81ad03560ffcb5e808f0386152c1e6814301ba038c6e341438ade17a42fd82ab041a15ac8c886990d1a140463280c7008e48ac0a1822f0d2a11a471c8e8d1d423b3c6e3809d04720a1415b93b68d2b012c6e28eeb1bfe3a2c7388d9b1d9a00e4217815f063a0a1c34a4ddf82a64bda6e1c1091b5b0ca49c14dabadb602926cfc5491a5b0ec42a54b838ad6464472884691a59043e052856b021e2e0c8c88e50970702942b693ed1705061e0c281869707029454381a70356031c6c58dff1b36038c02580470ada371404a83ff00f6023c21f8eeb02be5af40ca81ad2456))) (q (q (ReplayFast.packedGroup 6 0x1f14adf47938b2a4f022c3c8ad10864f02206c6bf262d0f6630f864480bf0e9c02f40638d5625ea02fc40d1356103453685870d7e1034031891d0f26017c4e8838712f61aacae34063881a2494454858700c618ac50b40638b0e1afc023806300865184393807f00fa020404183d90e5124963a8915312f5247e0268d3e87b30f6451a49158d9216dc382440d923e103495289b6881b103445492a514a6011c031804328c229048e39263140510362c3804700c6010ca30840d13d218e42c386bf00c6011c0219461003e020c39491f30c5624544928a8b22a626224d0c6a924bd247e2c3891f0d7e018c023804328c2225c89d89e91342283c30f840d0e51283e2c38897227628ec8dc8a2093d3161c20685870d7e1ca48fc862b143926f63a287049343011c041801f00c6010ca308635124b1054b42491f80c6011c0219461112e44ec2c389a52372268242ec925246e247a42bc6bf1c511fee8a98721071a25aa132c44b250d018e2c387fb137a018c50182650faa27a2277c355060e0c7a1fbc04d24d9018e3fd89bd00c616942c3807d010612441fb885d09de215c545485d8b3216542c3807f008a02041fb84ef125e29fc5148203045211f41ba84ad211113be2d285990b2a161c958889f113a225c28187d322761f5448a8a1d071e451c11489a109de0c1c4c643f792e6263c3ea87c52561018e0318587137a1fec42e83f70faa284a42ec5870e4e01f4040808310ae173c24b87470082011c7a8911708b244b21fbc265144a246a132d6c11151018e22587fb0c1e26f42b285870e2a0ac401b8537141e29142878511145218ac23e8ccd115a22a445788191042214c8e3875722ae53d423884750132578c296885d01ca0fdc028945b09421ddc3ba874b0ec2487c1328062948b161c4de8537141e28a48a29155199928964568503259e263a48aca2110ae2452507c7fb0b0e183c4de86b30d4a57ea4dfc98d228d26f62c38a9513fa29348e68a24902719d48f94807890e4f123fdca6713e229b495888972276161c50b87d58a7a33322c3c3af14120ebc3ea858715362a8c3518a8f2b7e227c421860914e6559c51747d5875e2a8c1d78995075e161c54d8a730d4a5b0c8a9889f0a064b3c2ca87d5045226fc18383552b81161e1d78a09075e2964023804328c22914931883f114226542c3893522a62a8a3fbc56524591e6614290808f270e5c02f47878c0e1c923a6d037063a413a2cdc69d098d161e1ce805e89df2684512835512e512b64db898f06aa2a5221ac6152d5d06a604a80dd03525892206c53d0a76283a1ecca770a8a285a02fc2ed2ac1017607a959a80b703dc8bf400b886a53e2003c05b00160024003800500ba0c7402f934886730b24a2e85870159050e9af933728e1046e25684bf0d3d019600b811b00ca06ac706412da856376c0718ea080cb046c0d8811b033e0b0408d8041002e019406d801507ea1a6434d856f024e050c19c8df11baa042407180e11caa392422193011722383c72294271c8e06d4726831d025a4cdc10443398356046a160c01507ea1a6434284c6828701042b7856d1809046e00b801507ea1a64342811b01ce0ce40a192891c91050e1ec833905a20acc00b801507ea15ac5c8814305820c9c2cd83df1c1a395c72e96d71ca2134c6b18e3122cd0b060a1811b01ba005c1608a8307be3752160c14307b22e4419c82d10566005c032806900ce005416083df1cae391cb6b8e5107d2134c20694c71026004c27742c18286005c1ef8e0c82870f645c8833905a20acc00b91850b360b040a1868d0d0a1c2c3a68e4a828746142cd868d17221a1438582d105664c940a183e527f5050e2b58ca9195e325c1b481428e9b15ac72b8e5d2dae1b7c65742c1a30a166c1e682c085a31a3434c82d10a0113e674983291d810f6608d80e701d2005c6978e548673046c07483391e0203a400b8e5501ce0f947504339a92a110c08d80e7002e036c72484950cba3982168c43727f9046e00b8db7034e046c6e2856b0ada10746d88db30992042403293388237046c6d982d11b5e0ce46e380ef1b7a2a0c6dd8db10212005c6db806707be0f649928dbf289636b219cc0171b6e046c00a83f50d321a14a4a84c685a3046c6d8801507d236cc03480e301c2371c6de8b911b9a0b442b893251b710b4600a83fd0ff61e1ca72411b802e069c6db401780d2005407280df137a0b44a108daf17222a0c6e68dbb1c0637141f4857b002e36cc08d8db502220ce427c840d0f26500a27cce031b8a134c25c8dc886730b4407280171b6601a4a1080df1b5e26f45418dbb172237347018dc50af60ce400a83e900a6036c2b58db109f2134c6e4844324224c946df91851b720c6c1948c18823700547018dc507d2046c9348db11b96136427cd33f1049005e07282d1137a50845c88dcd01be36bc5418dbb1c0637142bd833900a6514400b4339802a15ac02284f914bd005e16880e5137a037c6d78a831b7650845c88dcd1c0637142bd8053002a1a3434c856b002e010c0b382cb03ae0ce4a8784fb2426094c59d84f98ae236e200bc0e505a236d44de80df1b5e036cac596a71bfa0b4407289bd01be36bc5418dbb1b7207b400a9421172237342b88db10216380c6e2857b07d20174034803f0ad6024c00b874d167620043cc81d92902) (ReplayFast.packedGroup 6 0x18a4b3e8b0287d759f44e841fb8102017c00e822b0c3218fc487885d141e246448d83070ace0116361867e803700641cc801b003e01fc03e8081010629dc1d888e68037006c02283ab07622352022c01b00821ec400c8387003e27941ce893514b209ac00f8aa30c1a007c5518a2f22a64eac44f4041803e017c4b183ab1279006e3d886ad00320e1c02f8041003a01140408327060e08ac00d895f12862574306835503f62154483861905fa0aa413095ac83f7007c02f89630b2a1664ab189568037020403f832706ea1ec400c838700362a544ed860d2a59006e00f801b154653044f2401b80360ec447c401b8e860d54022801b242e1834a9489108037183402080450c320bf41548261076259f446d4019803e00643aa8041008a1fb400f81fb00360fac551892f074a0e244ef43eb803e3a741c78911074a24d20fdc041008a1fb400f83ab073e2a8c49a89e50d560faa00dc041008a1fb402f801d010208ac91b801b136e24f448789ab133a26bc38982630c520a4200dc08100be00741159237008201143f6801b12be24bc5368a7f043a21aa00dc3070102017c00e822b246e011c02080450fda18fc00f8713003624d4483885d123a0e9410e875b20f215c4857401b8102017c00e822b003e01fc03e8041008a020c00d8a7713d225541d2821d13a23cd483c82830bc9006e02288768033010402287ed003e017c03f801b003a020400c8a9b131624a454a83ab071e08ac1ba89b514ce080c0fd92268033010402287ed003e01fc0408019132a1d0c1d5837512ce263c00f899510e23a744b583f9119921c6040805f003a08ac03f801b21d642cc194900d03f70ec40a34019808201143f6805f00fe006c00e80810d4e07ec1d5822b06ea0ec41d28019028e27444ef891113320e3c3fdc203244d07ee0fd8041008a1fb400f89350d4e27941f5c309003e017c4b1826315460e3c30a95ac83f7007c1d18900806f0d54875401980be007402080450fda0eac03f801b0762051c040822b003226dc49e959d121d006600c805f00fa03441aa86b9118a0c2438c8043008200dc022804707124e9c9138f3f21ce3f0475990a91efe40043f881fb0506220402780950212430c1f58749079a1df49c7904e8f63007c3aac99507622332338d0cf1e7a0a1c84245e584d65a0a256c6ad25a110362b28a6c803f007c16b85e4803f007c2568a8b0ce2179416e840d125d179600f84ad151619c4316875510e217945364755803e19c489d91df136e0ea447c45e58c0a191c2418a28895b19c400f87fb131e12b42f28a950d661ec41cc89de8bcb007c4c786710eaa098c316871500860104022804714da1d142b2861104063ccc8498a0308ae1794a30883f148221b452944ad803e1fec4c78755008a12b453688778e8a466a256c01f131e1d54256820314d912b600f86710ff6263c54a86b30f6244dc03f804501020dd425690868ff7007c3aa898f070e007c1c489df07f223e23d8c30926511d563aa801f008201143f6892e8eab007c49786190eaa284c54a4755803e0104022875510ee277a3aac6b3070e19c400f93290612263a338c05f003e257a26ac38b06a110361ce956087f3010c02081892c99018e1ce82a4803f007c021804700c60fe444b913b19da27aca3084b313f90fe6031801f2b7e1aac4b7406387f2018c44f8a1d24bd018e03e8083003e18fc24b84870e4e0fe43a380472226011484b861f00c6181c42186430ae212cc53343f9803e187c0318ced00be010c0239461129e477c4d289770d5656fc44b916525b20e7c4e54063890e181c02f88ad1152210c3a8864713421c9416b83872ac2255416e891c803f018c4c486ab00be256c00f925f112e44ec8b292d913ae017c4ad91df13660ed44764291871e184c2b282030522451c8a9889f0f7a10344294291901222748a94063803e017c0318953239a252a031c4d500c60fe400f8291123a19c44548751134119c68ef890f076a2312148c4d500c60fe4148897b22a6225c89d91df13560ed4473429184c618b400f86130e2a1594148838f0eaa44f445491df0ce11d5622489728523098c316801f0e2a48f48e7889f0892140c1488457228e25ca148d23d112e44ec8ef889f0f7a007c13186130522080c338c39f12cd0fe600f861307f21d54488867113a11d5674e87548ce3159431686130e2a098c3fd88bb113e25ac28187bd10a60e3c1019147081b115c14843f9803e184c02f8037116a24ec4838955128619c41c791530406099c2068309113e227428187bd0fa620d48a392cf051a598cb5f832507f209240ae9633232919c602f8043008e1acc35e895d28c2253a26ac041008a0e743f6401f803e27e44b7891313e2183402f894900820114a94887713891066318968486a309ac8eb431f871a19c200fc61500be285c35f801f12b6262431686ab2b69007e040805f003a0c9c115807f0086010400d801f008a011c041831f246e25244b789f113ee5184316838f040608740a589eb08323cbc7f78fb320f2135483d83c306a210143d89034863f017c50e89fd12de454c1838355071e227444b87d322760c7c8ef820312a9287635186ab1315285e50b80638d52018a50bc05f133a252445d839f1389284e3a28072941f186448949e9a46e297a1cdc39b2ac1249618387f68f8b)) (q (ReplayFast.packedGroup 6 0x12be24c84a3095e136c92684df907e1cc226ec487278216548cb44db9abe294452a8d7b0d7a1824243861f23e622b445788430eae191c9e085610aba03ac123843302c647da257c49909463dbc1f484af107e578c6af86bd091a22ac45484db1ae63dbc62887f706120e7c66e44db9ae6128c6af86bd0932328443f8c50895f12a4251868f0d0e22bc24688af23f235b46b485b71379123635e872c88171d144eb43e9940612642518a0f0a761acc25484af0962102c45688ab115222bc9028829106a471c3ab85090abe157426d84dd09be284c076842302aa0fa469d886f249a280450b848d0b46221c3734a178afe167c4d586e69427586cb2e43e98d6614242af855d09b6137407683e8908b05540f1440ba37234ec359853b0e5217748fc850923724a7c29488451076157c2ae882901da4c6c26e83e9884605540f1879b0f3a202c3bf840b29ca0fa47e54a0f8d66357c68395e3107e22bcaeb8d329407128c5018a0f14261a8c4548751254a497c6854a138d6614ec3964a0f8d66310c67f92b1112e44ec8b28a0919aa0e2cb3c4a0987462c92501c6a30d66126405d49fd83b6368a4fcc0e51749096612c8255054927de08596b493eb0424a2149f181ba50b24f6c03901ce464a4f5c6091086557442949e98d6614dc39445d78716175a3a9c0ed0dca1b8443b875293cb17742ec95a893bf04440c147b58a6e1cc4396872f107e4b9a3d9c2492cc1003e11c87b30eee032c006800f0f69276e0e1953a93a31afc36585171306128c03f834f0b2a0cb40998f0a90cb10dc73647318a6e22bc97687311142456c396872f0cd6174438f8d528e6314dc45791bf11422744432915b0e5a1cbc33585d10e3e1cc46a748658a6e22bc43249d78d9210642db84010e0a141c26d49d18a6e22bc39788af114214dc2e889d125c61cb24e8c537115e47e43158d4a8e6357243988c8c93971afc65849c582ca51a24dbc3ab0a6a14dc1d48b22814f029c06249b5888a125a4d9c2dd2a9526be38b955a93570ca45d241e783d2079c2e1445f807200fc22f49a58d56497a4cac03d007e18344ca49a1a13a42542bd907c933b03ec18149998e060f9a4c0c98114f9117e243845e8aef00f401f86ad0aed260650d803913ea184c8ab8819113e497c3558980932b1aa42bb498f822206024c5c3292ae52626073823913da27024bdd43b063a1eac3c1891292ef08e4194818786324e0a00cc019030d0d9e00c836692e70064909496f803251424b5c01927ad170e00c85c292cf00646c644138032104a4b1c0192a15257e00c922481670064059495d803249924adc0192489255e00c922a92ab0064919436d80320db24a9c019243503fe00c80fe929f0064906494b803246ea4a4c019230d250e00c917c806b006401a40918032024249ec28523c924ee7a28283212124d69b7947890ff1594356830710fd24be00c8443241124a60ab81348cd314cc334422d80a208b219cca83067124760728a8692371c5cb2b49198d565702476c6a911d916362fa858c9227054c9c249118216510a487c4211bc10b2607a8dfc80bb0b2402e4007850e001a483c0df28b5240630f963e916b128c45a41bb83764f6a47cc2fd072e54ca476c7132b75178638b85e08d871b0c903452f8e2e14ba473c7132a6d2156356885491b71aaca8f48d58e2e55f2466c6b32639200e01f9490817714dc8a1401d8032111c12d921a80231164401876b01760014008801c845b03b411648c788b207ea2ebc75122960c249cc85d723fd2296452925e918b1b54abd48bb9346447c4a648b580b2015428b86cb0a0121de0b181610dc921c62698f9090d74044234901490bb498c92b85c6901f0d0434f47b183da050a3bcc09d01be1df43b98795262214d40c1475b89ce4aba27bc16b02424d340a3814d09ee4e223aac49b238516ee2dd91688dbf0a144e04683803245b233fc53d0a6a2ce22f9c0191989103601c8d8a819f0574067906a88133d047a886df1e99101e3bc880f019a004420443fd82ba0c6c1af43f987d210841fe43eb885200fc07681610eb90e6e07280ed1e950df625186cb0be50a46203931a83f70394a5b40838c42210c410847f2539020641a922f0d720d54af8832b0b2a557a03fc6cb0d5e3e5203ec38904ce0c2410186ad0c22227c44e88970a061ef43e99165228e0a34b3196bf064a0df4216824502ba3792039c30706aa12b202fc1cd2aa1011e0ac8136808b006408180b324221c1a021c01900aa1a0a00fc03901ca525a00ec03f08b210a49424019803a0ec447c801d074a0ec446d80190c0e007ca9487b0803f00741d8805f118d006600e8019076223b200ec7b10032007c02f807f00fa0204041896315462a3c51786230e261aac30384831412112492f889f1086191c00e89e504d6567c53b40418d5656fa00ec01f00be258c16b82dd073624d200dcfbf063a433a00cc01f00fe01f404080830f62006c3a280730c32006419383ab00822a8c49a8a7714121c4c13182910c521abc9de8a848033006c3d88019008e010ca30808100be007411592370e8a01cc1c3839903f610344db8a6d14fe280c5208a53060e1ab402241fb8102017c00e822b246e180c35581fb07d625544a1893d12ae25244a789530aca0c2402243eb84c60facb3e89c487d7098c91183eb0522) (q (ReplayFast.packedGroup 6 0x3ca58cc4d128bd2ac6216891e954704740a54a9b886650c254ac63f0929001690f800501712a3e0ad94a5025d0fae3bf83ea95174db49c68443098d2a1e27a814e950b0f9c1d7874694ff05749c0812e94fb3ebc48f8fea8fdf056c60142298fde08a253bc5230992517a539c43909d229b60b6852294cf134c51c4a5f8a6e14f433fcc871a71174e2e9867f1645296621494ca8ef711a4a44877b121d295615b82850351294e5298a55048e08e48554a5594a6427c11e90c894a708ec1248245214929368568239219529160f8918c94830c641c84a3b8492561a115c24d045528d636a85008c870d5410e8642945f0d6419681590dc9003e15b800e901f138c4074a29838a4bea512d1bd017128860ae87629277273c23584671f11004621480108ce319c4928893a943b18541318713089a18bc50e8853107a227c91c866f2589287633c866d23390c7e133831e9437459489d830b276901f644f850300fa4b3a50bc6152d01284e2518515098d21ce38b84870896191c43991c72a4a44f24b9c05312e507ce0f9820c941f00eca0f4a0ba9f64eb2504c0fd2a45057e222815e8ee320043b84a078212500a501caf506aa2d32500c08b2b790c4e0158312937f0c241858c1c937b1afc35d86bd192526de2ad902c934b335c2998cde91db156c7ec489b81ea0242447c61f2bbd21fe1fa93ad002a3bda189c029062521be02b8251012120ee10993af06e21c32413c59500fd1fbe29b853b188508a61148c528f333d0c396c72d05020a1c79d472d8f323cc22eec3890bb91b9e897912a8d6f0a1c345c57103f90226044808f06051a1e36596268cd740948168641206517662ec94f08c9315642ab91288c871afc19545dd861246949d385950fe61fc438685030fa60d3c4df45d98a7a14ec58c44938fde124a13bc02d006609da2e9c53d0a6e2c6a2c4c1df075a0352295cc7b060e309a167c2cf110a180226ec44b273d136e2ea866f0a5112be243915e83fb07f45c383a315610fa6398883f2bc507f65cd8ab103fa2e741d483e916f91236355838b2c95122e2eb88a887d3122c1f4964a89170e2c5b6420783da08dc103933729c90fa63558b6c83fb0ec4558417d86aa1ae437240bb873a06da031c3e900c602ec7b78499091605f46888cdf0c26314c355838b06121c8444e87f71ae905f6246848b07d205f403180bb1ede12640fe8c3724c620fc45092a518b907f635584af199207f418485d30baa5822257c6ab0d15123624583e902fa018c05d8499091a34446428cc90a6630dc18586ab07161784391448d89160fa40be80bb091a1aac257868b19bd12be05d817d09161234355861300c63dbc24c830907161c8444e88970fee47a49318d74891b122c1f480630176126460e8c27061623b462e448b817631c40be80bb1b0634a4931883b07d233dc0318f6f09320c243fb8d9688171824243953087d302ec1f483a316ad0fa60be80bb07462ce458b9263107e22844d28ae482fb018c05d84a3093234246b08d6f0c2605f464c8c4703fa335c1da8b2e83fb1aac184838b0e4226dc2f0417d8176128c6b08d091ade018c62384a309321fbc18386ab0bc2497a031c0bb0946018c6848d611ade496c03184a301761fbc6b0406381761adc0318d811a4e07f46d440638d8a0fa433580bb09521264343817d1a52360c65e92630a6620f428188430ad21d148cb8da70b2a18242438d97113619249678575016e0b5c5d781f900c505f61f480bb09521264343817d0ad21b146428ca303fb14cc92d417d8d8a19ac3a2817d1a22328c6be861324be465c243889f0b2a35d428188191086586496795770c9207e45cc80b705ae018a0bec6c50cd614cc92d8a071416321469191970c0e56fc2ca8d1b113e225cb0c8589108647a40fe852b10da17742278451073e190c664848b02fa4f341fd43e9817631c462980bb186e02ec251925b045314cc62340bb8946123411480bb0d7a30ac3738c42817708a424683e90946126434384af0176310c29d8c490d524a943e2889d112e3134414913b23f2102c625426596d60e3461040bb8932128c246822901761aa46178c450932123429b80bb0d521a1c25183e9045212bc132888f2d1618944138c5708163152257cc4f234212ba114c48d07d2128c24c86ab0452136c2578d5d1a1a14ec30992c8845312347b784a30932137411486bd1ab214dc92d8d0084531aac05d872d0a761f14685925f113a225c89d91f90e5217643168881060e0c244378d710b6e326c1148be88f8b1f14676472d8d5602ec6ac44dd891a1aac2518499254a225c89d887f19da137405d88ed06121cb226ec48d254a225c89d887f19da47a444f88430c1a12a425184990d0e1afc4de8a0109ba33fa500c49909461234952889723d244ec43f8ced0c1a578c8e58cf8937b3244af18c7e90ff1234952889723d212a4251868f09321a1c43f86bf0d761af450089bd0b6e1d142b48c929403356caf18d02937b1c148cb8745192921fe30686ab017623b4184872d0a764b22437cbeb193a0ecc581472d94123352373c53724b5136e33586bd1aba12be29b9143279e496c682448d894612642548f6f07d2483c2578d251a0e1af426d848d1a3222a43a28569186a21fc64145a386121fda26dc4a3241e12bc6878d071a42187c943844d19f9) (ReplayFast.packedGroup 6 0x436260ccc491831003e86f90bb21e6405c7c780e102ae003a6c6c38d16052b5e837902d1fb2312c652430584ae19c4152807912b60c1456b8aaf1552236c55b4d89992a097c8964d879e7a3d443208f4a9ad301ec03b85229ac73efc7ef86411fb1358612291f695e759a48724aed8d524a521eacae915d62bcc1ea8aec9abf325c7df45bf8b7e02426a4d17b209925de084897695af2b6c56c8ae315ae2b3c2b286a9254a1c5c95a4d3f82ae349a093c69b0d32049a697c1192b95349e194800e967f013459f4aa382da2a8a3cbc7971abe41fc12190c89a2705dc1ba46d382da1b4a681c08f26e9200e00a8dff1bf205844014cc5a0b6392c5108df0855b17a42fd82ac852b0a5414f8600990b17a42fd82aa8da71c6c0a492af0da64e222f3c5e72b4931562d2859f1a252ac66428ab0971310e420d4a7f8c7e58042d28c54818b0f4406246e7955e0e2c55b44bb97560e2c5c442b5863229fa062c3cb018904b60ad91f6818b1cdc06282b5018a33143a08d2709d60ebc28a8a730e3618fc25d83ab079e0f141d88d0328ca4e9452981b718c612dc9b686e7020e4e24a118ba1288a04b4b068d48897712ec0624d2782da148c047820f005e4e52681c4470dfa591a662ccc5088e1d04062863f14e64a42662c0c5198a0ad61d583b11b4509ee13d82b503513316062874114e618fc25b84a907560f141d892af20c6512c247810f14fa3bf23a6c74d1f463e9c18b8fa8994b5a248c580a8980b181c30591508e6758f4aa68d8889770fd400a84bb02da1c6c3998c052712203c1d88c62992f056c6f24be982c247d25d0c051009e012c7b940c58e6e03120c7c02b031d0a8e01d803f00723c7a062c733018a1d0438d863f096e12a41d583a5075e33e49d282a3088e591a151c71b2ac61cd4047808b05451cd610793531a7d186e39a861a967f01445f44ab1998a3e640ab8fa6950b0c6c5474a7d890657b24b1c5a5174103161e580c48f2f357c693473581d6325a30dcc9701de039c7954125807600f401c8f1c805b00b4aac40c58e661cd406287410e3618fc1e783c5074a0ec415284b90249114ea13960703f9107600a82a51b7a3a6c75486b71ccd0a8e6c68522824b06dc25b861b024a15aca2585c5021e37347038b1b1cb9031639b80c484bf097c59f859f16750a5e28a895484bf1694b2840c5833e03120c7c02f031d03161e581b1018908ce67c8416844f027442d40c58e360f1425b84a9079e1ccc1d283ab19f20ec439a863f0e821b9c54280c50182030c54584b514fa114c6248c85044e111c6d784c90a3251eca4e8796844f1c6c11382a3052e2264300869b024f049c4a54227990a312420e84c90a3214548d5947b0122105c11a825f044e258c0838c95156208cc6c3804b1ad1107620e9293082a563220ecc851892107464a8ab103c6357c3ce82330efe01446438fd0846732147da81e323ee1e74652877f190e34bc2148d02818b1c6c1e284b7095218fc3a084b515160f3c39983ab074a33e4542931f2b1e29f46248c850466132428a947b082e45dc18980c5010e4a64642879783c61e743bf8c87192a3f547a98fa10f2e3e72119cdad046533e62b68ef684674c7c38d936f018a00b4015831322ee1a7c20e8233284650646a494150422512c66b4a7d878a12a425b958f096a1d0431f8d6304f2030c1e78c1919f21ccc53e8daf0a3251ec437949d192a35826d7d56b1889358e31f83cf183233e41d583a514fa36b428c8c951ac536b69b79377018a0c4c8bb4d8d882e51ea680c44326d933e62238443183229f2643d4e519f129f6643905d208a29f46804cff809a33fa6c5c4c90a9531260758c48990f321c7d54c199832312267cccf9025d361e0758d75909a500a642c15b190935b60aa8eef03c535a67ad86411ebd358e7f38a771f5530660778c189ac33f9c7d59057207625ec81f40ab815653326afc247047e0914699908a9abb00cc20a4d5997d65392697cfc90c823f32652cd2f1949352e06d8497192d349e6998d26816302c401a4d3f8ade1a7a699d18f14a534be214843121a5349e12082492105344601f91f6990f3e943208fae94fb11e453e8641190d3076120831b183934361228d0b86323072682c313031d340e2168fd69a03417448f8fe699ff01440278ff699f333e47f8831d20011d363a68319063640e267cc31906363fca373ca85076250d2324c6490dcd335e01d941c9537092454d4ccd81d203b47964c4b81da312a662c15d02b6054c7f24cb19d623ab434f4ab19f76437486890c515623fea44dc0531135231e8128f3d118e4352654d4990189329686e842d21a12ac61248ab086c30ca41b04c9d993a44b4213911c993b10c42119124993707a4a3c4c999efa4cbc79e4c97992e03940768f38992f3ca40749046988f311c7b280dd1e51325624384831619324e86e80f321ad321e823904b1fc610c448f4c8582c205547cd4c6f875e505a625c0df1f1d3126987930b1ef12db621e8b6c988f039406f8f16988b111c29149bd937a1ca25b6c0fd16d930861228c1d82ba4dfc1b24c1981c23da22e6c5cd2d0e0242602c71b272a1ccc9c44beb82b652925f4c04b1eb12e76141868a973703840738f14970f042409c4b7d81d62df242dc85b01992df60708f6c96db52648b54b1b82b6584cb4740f380a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x42c2377c6f90dde1a7a6ebcdd70549386e83a855520dd386608594e72ae1269632789a4852b03ec14a80a68dcf1b9c1c4838f1611384e13996349c1f077c1d48d2e9c171afc35492c89c0b1d142b44dfd888a4db26fac08509292a3e18c8a8e9bd70a6c91f4de982b205947f24de59bca41247b590511fd234fc8204de782c205548014dbb81be0c64a5e49a58caa0bf46dd43f387e626923f6d3f103c51bce17e86190fda0aac12c8271041d1ba68358be7285d161e37986e90d3d026e2c391be8133026c04c88529bcb379407580df1ef5379682480e11ed5216e06f885a9537059454d465b82ae3fa2265c6150995195e32b865b07cd34966638d250442320a6f0c6a325bd3776359939b0dc5376e35286e29b6336c45a94dd9985e0e2c66145a38e32168a4dad6b11369375604695fc9b7f091c8c9422781be089a6ddc0fd014d36d68e493ce89bf137c9314db19612088457b4d279f16436c87890b91a4e40526c4cac7160a2b7c46d8b4e9b0f1b54b374d639a4611f46a84d4b86360a0c5b34d33a74e45349764ba1a02640742bd8ff88163448c899857b217d00b60c7802d023a02c25cdc4470886198a59fcd7f2cce360a589c4431cd92b5e22384430ccd2ac600a842d08423bc2493c0151b9639647028e3d1df611644934a858fea53b2534c85f23fe099c55449cb966614d458e44db8e4a136c391491fa3921c8c44b91e922762232407d14d25e913c691a885f0fea22c48fc89cb25e9132e30681fc890b2c4c23e8b1c882714dc2ae43059b7e36d46d88db90f6236ea171d6cb14c502f61e080bc820b037c5d240bd878a02f408294cf1af104160d0863f017a15ac27884472d6621bc2f892c314d206cc0da8ec51d2a39f47208e092d761ec205ec1ad03422b5c0da94cf017a04146c44125882651ea082c4eb096e02f428c84b9101e37447218e631c16039465240bd836a247c2238517097202f428c81051f6229dc7f64105923e145c05e8447097212d431f8519077e0414075848f1562132426581e31ac61e6c34b8dd508b2403c53b8fce817b247c28b84b914e6051425a940b017a413480f90691f6241547969061021601440ae824501ce10843b140bd923e051428b940b0179041625c863f204a3efc6a58ca4817b111c25c816d096a18fc53984e700aa075c247810510de02445d0823504ae048c0928305150a12140918b9b017a0b8c16f8b3e817b0a8c1a181e323ee1e7490f8d3308423e1c05e8f469a6740aca5b8f48817b1e6c3ce8773243e02f2265cab10992132c8268f2d01ce34ca265c4cb1ffe3cf481280e51ae9132e07584cb1b0e078a265c0eb1f3e3f842658f229b0f1e6c34b8825026e361c0888f1a9bab3c844128f229b13132464a8d638c36405c8378d75205934ce7d88f2d203e34cc7f6491fa99e06d456b84b91ac606840d6891e880f2094203878e9b0f1e6c3ce8697243e4cf409b4d7582aa35260888d749a67209490e94b69a5b0444a014d1d85ba2e32242c48523ed203e9c4880f028d004607480108a5726fc29549b38c1626ca68bc6072bc10ff612083fc9a0b08dc99a4b8782a62e1a505c2571415326611b924a92df014c4b7404588860112206c0e5081931be1938be898ab4b84b114a859fb243cc5429096988f1a8cb3d4b9ba1c64dcc64c4b3f83c60b943cd82450ee63d0465d8f8095af145c31f80c50e8d1e5e6998796945328a429e853717b528a65f9853517c502f605e82dd1975277e04e89de942f09145f440a581d202924e9d12b26c6438a2d9c4310b65036662a80d887b346bc8da83d8939f03b406f8f8a926b0a041428f268cd700ec921463ba72e191a1eacae515562b8c5688a171575036668e8d16801f12e400783b10cd5003e1ea80d9033e003c1d880c5265a18fc49a8c9515ad0f5606c83d5088603f454a43d5818a34b406c8c6f25462e2431d83b1074a24ec5608b2115fa59dc56a400f879a0f2469680c525460ec41d783d5293e0364a1a8d03075608c464a800e87ab036407c8175018a34b41d886c70792147c357870710de165495183ab07a924ee49d89d3139d1b4e07180ef1ef9003e6ec800e81b30ec406c866b87564aba06cc3b101b219ac31f8b9b018a34b495193771b1119ae06c80c51a5a4a8c31f93770cd60364062863f126a28a468183ab03423752335c0c51a5a4a8c5c483af0762036431f949f25f6340c9bb8b3f1ac606541d5866b0462344c0858a530da52e6e22193709453358c48fcd490c36329433546d39b0e358c64e86d301ce03a486f46d3923e288480245c9848208ec83e43819a0a42da182cb9b188d048e0ad81611f85036669680c501b21abc93385f10d8e1c6c1d883a5075612a4091869e81b31c6c69680c524ce17c436386af09521a7c31f848f0a3e1484951863b07621b4c18281b707020eac1e083bf06261c1c06c8595020a21bc1ea43058d5e34b406292670be20ec436984a90c7e147c951863b0d8e1c6c51481ad07560f241d283cd0e0e0c142e443d58c7e123c64a83d51bb3405c85d832921e5375e12b93529bab344c1f34dd381be039478c4d058652404a091c1231a09371e82a8fed0652410a6e2c8c911d6087446b4dbd95c62aac1c68ad0989331248724db38d0a1a6c34c895a9b5f535c6ea4b9b81d62e6a6d6c15502c24012624d0a70af6) (ReplayFast.packedGroup 6 0x1fb21f5c22f126a1a3434283eb12af0f6c3834935802a0fd40da8e6907d615ac2b6816f045e145cb1c856f073a1e5c1088453126a014477896c52d9e27ca49ac92b002a0fd4a118d109257056c0b08df887d705bc37e892b03420faa495c5f10bd215ac99282570cca5a5a1f5c22f02de1bf4495856b0ada145cb1c834d002a39847808e7d1c123904762824107d651c2495c22f02de1bf43f6c6dd0d1a1a6434d86851962382476296b9184108be0d0822e8f9717ec2f482a9002a0fd478242d1802a351c73e422f82de1c0c71881770e021a342b5856d0d0a0b4411785171a8a58e46a18ab1036a1f2c022805500ca0cee19d8e608f97351400a83f50bf617a478f82a908a60cee7048c971c810b460b787031c621c042b5856d0a2e58e46a181b505a20cec6a28015007e39847808e091c82373c0ad8a5885a305bc38187010be217a432f80150ad635e473e8f130ae236143e596ca82df0b040cd816f127a15ac168940513691bfe688801485a305bc342868d0e120f3c16842bd802e0af21a6c04b1506317a168cdb30bf639d40b78695127a17a42b78e691d1e3ca41558f152cea0af472a8e4b1e2239141a68e49121626a215ed44f194e025c14387ec856739544958a7c82df0b040cd816e85073914a13834d03f905be1608f2b036238c40d982ad02de1bfc1f087cb06d60a0c63382b28507046414142b385a238441598de91e2d0a0e346869900aa34bc6d189571c060af20b7c2c11e5606c471881b302de005401f868d0ad61a143828c23172249ec1178f1f1d5a18fc1418e951cca013c49a8e870be6046407b8e0318ce37a48fb8ed0926b013c00a803f00aa01646338de923ee38ac6db893513113b466d792709d0f17cc07b89568507005401f8ed11c6638346e08e6b1d363a1c2158283009e2622795cf29058238c400a93ef0dfe3c540d98e8f055a3c6ca0d86b7194d3c6e1568f1b002939d60d982c0994f329c73a4f2983620b025cec0151b8239ac5ce8ed49e4f01ec03a84909e3f005c72480e71b6d3c5e6a28015007e0fd4229801723ed38e60ed95ce817f0054a1680bf1c713c56a2a8db69df315bc9914e69802e39540778e489caf076c9374de99bd20052706ce4d02c63b426f1cf152d3208fc7344c6798ce383234acf170d2a395a025c0510096378a6d9c015085210ac77c433b8d1a1a4c02b8a83067636ca74cc015007e1d7c3f583651d325aac8f24f1d84ae5a5a78dce451c9a36dc35b8e5c9e2f05940b18e4a9e2b5a6474c4e0d9cae05647064e11809e01347084e65847e08e47324f0b80f601d424b4f0788665432782d5a72d7607f271ac5f10bd238d277ec5f10bd23bf43304e4780f601e49934d059c8e38340328015007e50043af87b72dae341270ace151c96055c7064e1582aa058470a4efd9d4e1992542c6a315093bde32696449ddf055c0b08fec9ddb36c45ab4e3589ce3bb2526ce3514993bb65cd8a6c9dd704048bf49b7936e40ba203d283080d3b96aa186670c62523a1bac08d011e0dd2771c5cb0ccd37a6210842b1dd534966928d28968b199433386310b9505e628c81788cb737a46f3865b20a102f605e800e8d1f2b1c5a295b716091a06340868e80871a1c03f837d0876010a770c6b3260a1b92203d0531f623db47f6928d080e41a276fc3a906e932ce35c8cb29dbb0904124909c9db700ec01f8fce9107220c4a1870c9c5356acb5c810e9427374c7148f2c89f7128c21b843d09f61a045094ecf8a7a14dc69c4d1d9a3a2f4a6d7cdaf1c91386e31682be89e7386c7a644ed9b0214d46aa423389e613b41194ecd8492090c8434e898d96145c7444e2f8b0a38ba6a9cc0f1aa62f42657c6b30d7e32ba765c4a30a011a2e886908f21f61e643454cb38d6a32ca75fc0e308d711ac9884caf8d7632ba15ec2bd09f537a60b18de8824b1b5409245bf8b7e552228ec23d048e428228dc51d0a3602425b5cb750a6e2daa2dfc5bd0b7d3af60fa83848c7b160c31e4bf58b3e16945fa4233887608ca75dd10909a6402a53eca7d25993adea078b4c9c87152472144af8a7612bc676417d8a1205f2542c59f2b7e46dc68b485f950a217a74fc83f115e478274ec49b0a661782746c6a702f91d4e2af88350ea5133e26784d9201118a62b38629135d3a2e36289249d131abc3854e838d4656fa6ccd4fd0e1918e631c9582851f182c16e8263051d1cce3998d988d1f1a3c2634e738d461b82738cc1b044231b26a9cbbf0442302a668ccd11aa52f8e35995908b7702444a785ba97772f8c5ef82211775134688090ff09a2401a408c8112a9d020618380809cdf1a443844e67a2164034268910e810718240414525ab66149243ed23d0e4218540fe42ef8c6a0bbcaa0480f901e21f2728d2f51c9f45348d34e438926443a69fc0e11a7d38f693f886f26d138de01d92ab122138d611d8245214d38a66e980dd1ed926a601c8245050a26a2712cb3715fe0e2c56c4df5811a37d2242cc95090919263248e24936f26dc80f4e1b9e5a156c7a549a981de26a424391e48c93192470d4e258c9241c249ec6850d1a1c2a442c2451279193e7129030858b221432a864f058938968718f4f1fba443c71290f68ed30a143b486de9c4b244497786de9b7b1b9c6de49a981de09144d44441888221ba70fc2cb077938768668f83056e)) (q (ReplayFast.packedGroup 6 0x19603282b308190f5e76a8e5d1d8239e47038e3f002e24ac1208e36847b00d400c815f07ae06c411e43d787c217c42f4865f264a0d9e789801d002a0fd42b595a70fda50920afc01d0ad6265c32c93ee806b0064b5381b3003a17c42f4803505060f6c0af4335803a17c42f4815e850700744cb82c0806b0f4c00cc019034e00d205ac01d0ad607f42cb8963173d00d600c84b9003206c478f80350bf617a4155896b003a15bc05a82831c0637a419a869507ce13e431f82110bf617a41558015007e0fd420e8de3173a0a140fe91e500a25a6a19ac019006a06c44b5819b016a0a0c7018de91e3e17ec2f482ab002a00fc7188d43017a107419a8b9d050a123c31f82eb23ca1f240b1921f1c761b7c6e442838bd217c4331801d09f24fba05ac01d0ad6171405a80bf9d4e195a05ac5fb0bd206c4155856f2cea00742b585c50b2a066c2f88665016a1a546f180bf009e1d0c0c6887905a22c0c49091a514c102d600e856b0bd217ec0d882ab0ade59d40cd85f9291e10ec6a18283017e319c7068367016a07646de42838ade59d41418e49047e3912141cca7047e366c75140bf9b663c7c00a803f0eba487c7478f152d9a02fa05ec5fb0bd20a9c00a83f5050500d60d980198582007434685f10d321a6c34985e90d0a006401a8195035602f471a895b16260f44332433b82ba38da05ec5fb0bd206ac15581e10a0e14c400e856b0b8a218420e8b9d050a1f2c2af83e31092512c421810f16e22d9c2058b6e806b06b400cc2c1067617a42f883d70cc62e6c01a80bd230200640db43eb803a13e219dc01d09f200d605e83e707ae17a42f88661017a25ac16093f51562350c01a8ef9190a030c0cf9479231e39a4a0a833a806b17a42fd82a712ae17a42f886610bf60a9c01a8d011af100d61f583b100690fae00e8b4d0ad633a43f696011e250f5e05e82c127ea007400a803f0ad6111c2e29327291e38d411a8d0304ae019470a94010992512c1f38c090dfe1d3c66b880b1be238046ff880308fa536205ec56f017a0e7410840bd8e020b0438383d7036a3c7c9fa8ab1003a14c400a83f50be217ec2f48de30552114c05e86631c6a0faa05ec01d0e8e02f40d081b51562141c00e80150e22043c6188c4d18d2373422c95e68e2337bc1598ca51b551c1e0da8f1f03424fd455887cb231e505462f833a8e03007416093f5002a00fc34686990d361a4c2b58685088e1714993948f1c6a08d412b825100ca385470881b50342256c58986ff0eba487c1b491f72c0d006600c96308dfb005c15944f98e6e1d1a21ac01d0ad6171477e85f10bd2195c332423d9c620f84156416f9e3600541fa96c71c1a08f44f9816e86d302fc182415f8cbe38a201ac01d0ad617146de823d1679007649a801d00b2015c02a80350ad6069c0af87010dfa51340d68899289625fc4c3896906d213e43dd415f806a24d400e81a70bf61a6c388819503560e14282815f289a22649a1944b12fe25a44c9890d06161aa40b9c38d0869057e38880350356057c49a8e1707be17a400e80790bf615bc155820d12ad057e38889350bf61a6c01a8195070a25f400e85050356069c00a83f513224c949a1944b12e2264c486838d2d8d007601a801d0d1a1a140af817502e60f940224173806a1c442b781ab268608444b5815f02e61bf420e8989173905ce0b9803502be05d400e81010d1a1a14383884f28f1057e0b98035003a040434686850e12057c49e4173806a0074080817308861a0a0b9c03502e6007408085f307c6485235bc6b71da50076388896b006a24d4346868512fa00744c883e50e0d26461ef803492fb00d40d581a70bf617a42b782ab12fa08444b78989806a26160f28dbc92fb17ec2f482ab0e021c0c77c895692df4d0c00a83f51d3637ec7358dc12d8e352c75a46b7802a3c346e586b71ced24d63428035002a0fd434c92888e2306b401a440d956208bc70a8e4b1a0a391211ec0151cd615c476a422f845e092411e8e84845f3b0411d8e9282df005476a8dc11c6610b42064035806a0f3c0b784b9006a4c9449a8711045e512c4ba8971006a1a3434289350e0e2e4423e8f008e2305bc29080350d1a1a1449a870702de111c4a7871085c700541fa856b2b4e0b8a156c2ad12af005476b8f131b9e1adc73e4935878e00d23f6ced71c120c7473e43eb87d6380ca00456d831a1a3434c8531045214dc8d5801915b10b462b5899112fa476c4c2404b802a00fc00b892b2c1a47946fb403585a226240b784b902de0b4437e801507ea508c734822f0e0200fc2b5856f0ada1e5ca309639009608441078899049609e46428c5f018200d40838cc52c1a24ac6fb8e0728ae3802159c015007e24d2025c01507ea05bc16886fd0e0208bc3cb94230bd217c43318e690dba17eca2582a700964c7c0db8f1b083a25bc495940119ae3a6470386411c01012e02582b314fa24ac66b8e0085a31fb40b7868d0d0a1c1c16884430bd217c4330822f0bf64db44ab428585020a146dc495785563be43e542d182de145c34686850fda1c1c718856b0fda35e42f885e90cca0b446a08d651b0a345442e8d708fdb08bc4cc816e8dff005421084291dd10fae00b8e150dfd08be0d9868d0d0a08bc1f587ed1722255a3f6c3eb0fda26263a2848e926b24ac8fb47ed845e1a34342870727f2) (ReplayFast.packedGroup 6 0x4c22132c54104ca0e3c1c58b848a8333745cb838918a10a3630a843b0f7e0a3227dc0551ea913de293959e899f2c3c27b8cc109f634241d484ce89f70ec458744f787462c3a268c6bf2b29133e63f8d07091a30aa231d51b1436118a255c6cb0d5e129e2518284894b181c33444538d56454c1c795b88877185439044358d7a3b9c2a0849b233d10763108866881b10342cb8bff0b4a3002206cbf917ea2fda205c30b17610ff60ac933a87d71a8c93e43e5a942440a1f1c4a7086e53cc91484a487c30e742f343db8d724b921ebcd9907cd0b4e26884cf1d750b3e92c82d3059d010e03f898304ba010a1e9c54316410016002865086d3001477b4295800a0a521b3c0050ddd0d8600294a2858b0014162434d800a269219ac0050b0d00b6002802c86630014a55431f800a4e2a167c005059d029e00280a6861b001427b4305800a5762171c0052699046e002811a85ab001418642d1800a588a056c00501590b060029484857b001419842b9800a4f62159c00527110ab600286f68557001425542a9800a1802142c0050d3d0a0e00284a30e3a1abc4c1868702d6315211fd20107f908f647c82fd072e09cc75e83e6845f1aac3548c2e8423332c6d042018d6a18742be418d95ca2d541aa8af882df1acc35e8b2a82bf1a2473740438086260a096c62d10bd04a61b78e3c824f0c1c321410f888613ea00bc157002d033e3598cb281830e5c70940bf82c6379a05ed1b124b647ca05ac6b9145d01963048872809717b4b364035ab26176c4f2401d81d6285a00cc615063d005e11d8360802b09044fb40118d821d52003c0e70ed1001600283d1002d0016002807500f612442f485f1003a001472380070a62004425c80150032198c1f08334803300742838747018a29945468a2315da27ea008c0050032004401a87431e1500d6002800718ca152200cc00518ca0074723805900ae01542b58f091c4e5b2c5338ef4802f001400ac057003a391c03c8b8300b20b8a008c005003a391c03c85f10bd215bc9f78e750022198c16081b103360bf41f0820d02dd004600293ef07d6001e00e8e4700b2015c02a868d0d3215ac8d58d69106628fc51b8a390b32514cb6b4005803200140d3800709720f3c0084007800a069c0038005003217ec2f4856f03660aac25c8017042217ec2f482ab017a107435b8b9d050a00540fe4017806a007415c8016806b006400284b92825005e00281b30869005600a94530aae5a8a003c1b1000b001c0028017006a06b41f2815e806b001c002801d002a0fd434c8685132e4a22003c007000a17ec2f48017055600d4430841d00962e7201ac0070bf617a400b82ab000a00742b79675006a0ae41f1896f009725ac4c24035800e17ec2f48017055615bcb3a801d0ad6171400c8efd00c9005e0d58004800f06b4002c007002e00141e7828302bd005e00296a7002e001c1ed80ce802f0f4c00240119e1e39842ab8f08800f001407d8201000a06d4141819f000e17c42f48b4a800f15bc9808283003a001ca25810f1cba381c71f80172979001e2b7930107c20d9a002c015007e17ec2f48011017e00d41558f1f10c202f420e8b9d050a07f4003842d18b202d42b8863f1b7237cc175815b0f9200149ff4007850a39e47038dcd25fe08fc003815b268e283a01ac0bf002200d400e868d0d321a4c2b58685025a1e5c0c688610e6a463c13c808f033e03044a581270582041c0948d031562317c0a0822f0c7e012c7268df11c965b5c18c8adc845f2ac4160801d002a0fd43a3936d018a39a40258cc4831b004409680bf0be217a40cf818d0cc603f4100c85905810636a2585fb0bd20a9c00e801507ea51240878ea91daa39e41eb8281121504b61e58034817f0f1401a4011806a006400e82b9002204b42b785fb0bd20aacb3a81b7003a15ac2e2863f002a00fc34680bf12de512c6f18cd90ada063472c8ea51df61cb4168892b08524ffa096c01d0ad604b412b85cb088e0b02096c0110bf617a415380190d1a007401a82b91cd215ac2e285f1017e512c6f18cd9031a0b441608447263e4c9c12896ad05aa1bfc1598e591b5e28a205fc56b04020b02008c01d006a0ae4734856b0b8a18fc00c81b503424fe41608927088e080499382510022581c7168ca50ab23802008cde31cd200541b483050ede1f3c05f892b00223a849f08eb8817f005472a8df11c9605740084035803217c434c85e90d0a00d409680bf0cc20d9c4308a8b190902fe00e856b017e1712096c22f036a3c7c00a803f1cc23c4c70487cb085a31648c78e95009e04b2117c019006a0074753969304ae06d4032c5fb0bd20aa42f8868d0e7a3c3cb5c96bb16d500d67878f010ab2398200cc019006a01940d681ab07ca08ba032c019006a01940d881b3045e1974247422f9722057e99282ac80cb057c00c80351722380c558834d003a4c9403283db0cba512c0878e5d1d8239e400b8241056501960af8019264a00d45c8823d055a2e442b7856b0f1208bc992944b1c062ac41a6801d0be2067c03283d703b6043c9ea9555005251b49fd8c610dfa5b5a11ec15f00324c940da80cf9cc23b1473e8e09019e373a0afc3c7003100d600c83cd00324c9400c8035047a0cd40cd81b102be12e40b7cf1b057a3b54766816e857b1a5415e8f14866b057c99283cf0669))) (q (q (ReplayFast.packedGroup 6 0x67c812820902b606c47df420981da00f4027875d0e9e1e9c3b994891efa4c7c0d881b504f23efca1d90ce8037432c0f2904d0a32437c076825d0582103c12a9085007a021c047808b1292429c027823506da1d743d3819f204a006c2608d5e803742145798209036a06c400d436d810e01e4047815502c6056c7ff90e11f7e29cc08c836d27cd1466160808f2301103e8728431085a437c50490d48583432c0f2904d04ba439479e82c121c6076c7ff840f086610b4199440f846a021c04794d507ff124486f42c1a1960794826825d21ca155c87082c1085a0cc2160c23521960974043808f01162524853804f04aa421401e81e5209a3cf407291f7209a01b40aa816302b63ffc8708fbf03b6017c19b81d70232438c8128d2f27ce3df426490d918920b042378771081d0b0679e942f036619c2159c53f2959097e0ca81a71f7e097c0ae82b284bf097c159c3c92195097e0d38fbf204a042c0f2825f21be0d3c15987850fd60b0420f8443088a438487292492a2620b419384c925f90b0681282b30efa202c0f2825f21be04040b480551d6202441ff90d50a320b0426484e909ce4364871890f08de39b47be451987fe43540b4805504be437c0808091204a0acc3c287eb069e069c7df810b03ca43842158519064e4bf4264882d2492095c4379085214e1ec41e181ab0ce1146600a9513210a095c87243ff82d2409415987850fd607940d38fbf035a433c28c814700620ffa160d3650d5e0b02159c1a7268a3efa12fc1ad0382069c7df81e110a2432c8678195204a24443c287eb0a324bf415984e721c213d486c842502ba01440b487830eda07a40d58f3d01d2025c05c8e37297209e412f90d48567438c0d381c102d23efc0f088512196433c0ca902512221e143f58519028e4bf4758855521c213ac25b82b28a330574193834f06320d7c1a28a4c89af092407944bfa65a3df222dd4db197652b404a845508b6456405c446b833e4092214c1ad219d0dbe58c8ffe86d335647df433d885e10a4199d0e1066312d486a40d381b6034a188ceb102c605840aa815b21c2432c7ff8fbf1b4654ec19e8333097e138c14242cd82124d6c18d961e852f1b4c235427784ba250a12fc25f275e11042e4425f8476092476e93dd2181062e18c823b19ad05e64358f5c829f23b47ed414d9e9e3cb42ab8f4c814f0c440c59276806f1afcafd402d866200dc1e383c107620ebc1d583cf074a0f3416b802d254645c40a78179014e260c0a64179a5460b5c8c4814d9b7a0b32053ca01029a022450092a326e2029c36386af0e1236f4007856d0d1d053e1e7802d075e0ec48bc83cd05fa0bec0bc814f091e19220bcc3cf005a15041d883ab079a47b41b48519052d053e951800f28f22e2449d8b1c814f148c324402d879e0f0412f87390a820f1c39d8331006e0ec41d783a5079a053c16b82fd06020dbc2a58dbd0e360b342c585bb026205e401680a7036d053e1d2825f05fa0ec41e783c11b7a1ce42a083c706de0cc401b83af07560f3416b8655029e09dc166858b129e04c40bc42778eb649020a7c03705fa0ec419883af074a1ce41e383c107560f3c1e6814f05ae0bf46de856f0bca194c26b827722de57546ae94e88adf2b245548abb2be62b1226bc6551b7a0b5c2f2827722de4a4c920427784ee15bc1858719164e2d1c5598add0d8a0d5435393a70712400475990e90fe2135c440456f84ee0b5c9b38b891b7a1794acb8b4684bf0ec412f854a882b3ddc1948f6084bf1054298803706620c2c2a083b1075e0e946c4856f04be25546de8a690fea228c3c3425f87560ebc1d8873b0e72105425185150afa0f3c1e38983074a14c46c4848f04bd15f6208928f2515097e1d883cf079a097c2e2913120e6156c896456f85ae2b2c5908b3704d618bc0328b14882b0f1c1e083b1075e0f3c1e691791bea04c42428f8f21e63f64883906f01be2a3a166c30b14d21fd445184150bca2d1c5a482cd156510565648acb059a2aa21b4c6d10e7618dc31983690c91053e6d1814e866300dc1d883af07560cc455e88db159d0f8e1c68aac86d337d41f1433187620eac57b403787620eac1d28ae7066200dc1e383b1079e0e944c186c7160a003cb1d433185fa150401b923f074a0f341e783ab07620f041e3836922e20bfc180856f0662368c20a4331860200dc2a083cf078e1c342e186c70e120f344848037079e0f1c3868595074a0f341d583af07620f042a08369160645c417e813315a20c1c3f0833117a1053e8f1814f036e00a4aaa456f8a364abc20acaaf16022b446de87fa86d30bfc18086330b6e552420c94eb2baa10e428d8d5c84ef1b3c319871b2ac6164c2c685b9082a09dc1b44037874a0ec458383cf0ade0bf41e383c115a236f401b456f8ade0f1c1e083b1075e0eac1e783a5079a0b5c5838abf160a181c2be8b030b0e21d40408ad08b0f0b5c55f86070afa2c0c95191790c46237446c86450c8e16542d885af2b1a558caea802f15a22a1c1aa900520aa3d9cb32457d902256ba2b7c3b10ad70e94584454187620e9446f83b10a8223f41c588d08a830ec41d782d70ad61504464456da01a0ca4859456b87560ec446b4541ad0e1794475436f86de49fc4a743318d8e1cfc38d8bb916b60e3c5e5923f0406489c4c186af06de0cc2201c4030b42) (ReplayFast.packedGroup 6 0x65c7b68f6328ce34b2079c34f004a01e40d68f71041a03cc150829b1f0a0c647ab81a307cd03ce03c8025035a3dc4106801700ae015420a8f7704763d840ab80591f123c6401c81391eae2e1c18c878f1f0a0a6400d80e701e64fdc7cb41399e32005c02b8055082a3d840ab81cb1eda06940c88f851ec6044409c878b243e1b7c1e6801a8397005c02b8055082a3d846e98d6c835b0c6c18b8f5703663e1200bc0551ec201647c484d31f2607440d681cb00aa3d8402c8f8909a63e4c264807700f63e3c29180591f12108c02a80571ec23ddc11d815706861b7400b87e9116e464c11686d3079a3db20e8c4b91ead072e02a8f6100b23e242698f9300ea21620d6c31b033b22647b841378f4e034e3f2835e819b4be45c340ab84760ca41fb4087863a244a023c4c3036d006e00d84c901560674871401b810e3efc00d904d008e438412f83fd1ffd02ae0438fbf008e438400d904d04be0dba043c01b034e4132023c0872196006c826825f1ffe069c0d68fbf219e0c644c590a700ae02ac0808443008d02ae00d904d03563cf40ca9025012e069c7df81ad219e021c86589110f061db486f94b90661021e00d83c92099011e00d904d02ea024411a825f1ffe054c53b86dd0d06432c18c82af13e9006e069902503363efc02390df0036156487180870a95011e0699025008e066c7df81371e7a0394b44891d0f39011e00d80d3204a011c0558f7c808f04dc79e80d3204a011c870801b062202540668fff291a04749c390e321b211bc42d40cd826e3cf404a804721c2034c812819b1f7e11e40728eaf1d5612d4a72945f144a43543be861708ae1dcc0668cbb0a724564b0b41bd8682046a09bc46b01a7006c09b804721c212e406941af8d2e0742069cca51f7d021e02390e10992139c0ec4047810e034c0de81e10ab6437c0238a09036d011e043902501a63efc085804721aa10ac41684c9035d021e0e9808701a63efc0e5805f03b3517c7ff41cb8036362a069c0d303364092069c1b11e7a034c0de801b062207840f1879d243e50bc13c867127a60f9a023c1d30396011c81241cb839615ba0e9c1bd2441011e0e58fbf003616747ff811103963efc00d83110a12011c0d886971e7a07463cd906a8397034c0e58ca52049034e07280d31e79072e0e8805f039507460de90cf151e432a0dec1b3037a3efa0e5cfff0a12517a0dec1a1204a02a40da8f3d01ca006c18894a481a7006c06f8f7d0146034a0d7c087033b006c2a541858b064d9a09bc0e501be12fc79e401b83ca413409b8f7d003643840c281af2049061609b8f7d037a437c0f2904d030a3cf4072801b21c206747ff81550222219486c81c9909a51d20dec01b21c207942ad904c830b006c87081e5209a061409b8f7d01e34c7c07894170a4a123a0d7c1d3010d06162ad90de80370794826801b21be06747ff8155030a1e7407681e2830b06140d88185243e04dc7be81e5209a006c86f855921c6074c25e88c6830b1dfc09b8f7d03ca413400d90df0ab2438c0e981d92049006e09b8f7d003625cc0b8817721963efc09b8f7d03a2077481290e310ca04dc7be80f7033a3ffc0f2904d0036436426c88251bbe1e443c5831906361edc90f90cf210a06149ee820d214e00ac0f59331043d067628c813783ca413409b9025039a3ffc06f819b06d106664268824826f079409b817b018e077c0cc83b10a9106660f281371ffe41340aa80df032713246a441378326076c87181e5209a12e409b419383ca413406f8fbf17d63efc0f280a92099061613c82a1285e3cf209bc55721c1023e19481552629022e237890e8037006c870808b204a06f40ea904d010f155c871401b8116409400d80871e7a064c0ce95d0810f021c04582c0810f04dc0c284e521c641342ac90df010e023c2484185816e340c36e818503323ffa0c2c08b204a061409b801b046a097c0e593e7209a374c6374199811640940de801b069e022c812904d01ca0f9c0cc83688117021c047808b035e072487141d981523efa0e4d04d0ab20ffa0d7c1c9035e3cf4045904d026e08d443281d921be3ffc19e94d48393022c82681af1e7a039401c801b02c208d41a191f71efa4134043808f20d6089c3ce921f092208240fd41af8116413400d81af036206d47df90cf063252f406f840e835f006c045904d035e09447ff41afa1c6022c826817b026e04cc0ef88650ab2437a045c08b003606ac79e81af0391082623d90de835f097c7ff81a71f7e10a404e815712220c643be8ddf1c321dcc1594137835e413409b81ab1e7904de1b690250072006c86c81af209a097c7ff8111026e1e3c0ab820900a208d41999192826f097c7ff8157026e13640e4c1c921c506be11a801b21b206bc79e80510666039401c8cea835f06bc7ff801b06da4094128c1b50362433c7df83190ada52f20d7c01b06da409486c816103c20d3c11a83e7035e3efc01d80a926821e0c1948805045a429c86f82510496282457983f921a90db60e690d9033e0db40de904c86671094210833286db3cf41b68fff09b207447be846f295a1ddc3c68a070adf066c7df456d81be14660eb8f7c881f07747be436d83aa438a160c1bd2049082606e808b838a3df200dd0cb03ca413416085190036436486f825d081e09548428087011e022c4a490a7046a)) (q (ReplayFast.packedGroup 6 0x1acc3a885030c561c540558053002e016402b805500f201ec15780cf0b2a172c73982a10c62231415d8469085e3bcc85b8381047626b445c860d04490aee02c805700aa447480b90bb09a6269a067c7510c561c54029801700b2015c02a8c9d2ba626045318565247a18343d98387044a447480b90bb08da0ca489e89b105762564a9c83b3019d0896029801700b2015c024805501c611a42329013216e0e0489e815705760892157c6a3240a1c540558053002e016402b804900aa01e403d85790806221c2e58ba102ae0acc46182af05824474071846514761d7c3b587770f5a0c44175887c862302ac029801700b244740718057216e199c2b3802504f232644d0930108b63d22175c05900ae009403c84cb041a07f4313827d13410b06234857b21750abe1579308856716643e382af88d244b210fc0bf22b622a43a88a97254a29aa0bcd15b11521d444558835115a140c3158053002e016402b815902f22a5c535923d043e29ecae986310b2a550c1e39535125a0a0400d421f80f201ec2bc85cb2cb105e6359821f0d4605e46ee421f80b2015c5378ddb24f21654ae98a8082f31654b2c4159a1e611a48774125944e28b497688ad115622a428188350ea22864359805900ae48f409285950b32574c50f41258d461b8ca9a831712e902fe055805900a61064092893b017e22a43a88a19254a28b2092c72702b102fe8fc915b143d02ae09280ab017e087c0bc82af0e82293c5138607035a1aac3348a3f0a8e23d2157c0ab043e05643a3421f817e04943a18745153e289c52791cd13fd05e65a68027004a00840118da50e822a4c532860d2396292a0acc8b50a9102fe05580bf02f1033e6c68922818b279c4b289c312720c2c30a821e817f02ac0929631075a0ea41d183cb079e0f443a180cf024a1a8c0558531017e031435992c90c26271c110899e818b279c4b28a0d0a1209ac9588613018a227c3148a5c817f014c60c863f024a1a8c055853100ae01546f280bf03c61e7c3d082af0f9a1a8c02c805700921acc964888902b2185430986e50b2a147417588bd1476324a067c3ad07520e8c3a186a30dba14c403b8059004a01ec28385230a0a361c06782af04424b2430689ac855f28c494a8a0c82b31a8c73983eb1112184c5064125815604940bc831b02b105e636e84f882b3278c3a18aa7044226ec1d488fc824b049454b8741151a2a9c45a8a4319da22a48e38a05116a290c9318a56824b02ac2988059152e1cfc20c8aa7150247e44568821116a290c50285c71459031602c80551512291c2518a34815702ac47183b1024902ae092805900aa02ac062853902b213f45194159939a1d0415740c5824a02ac0ac8a4b0906031402c911900a601540bc84fd1f22134c51941598e860492055c535024a0164029831101563e4406289cd00b201541608a3c81570494188805300b201540bc844d2d0e015c283815909fa290c4608a390ace0c7451e873f147e1a8c28786b50a5e133cb45847d108e222c85c91190ac20acc4e780ab0dc50c7602c80550a0e13f452181252d0e28e45428741147d0c46029805900aa05e426483110906003c438911886235a1c1888a7910ba27ea188d68700b2014c39f89cd1f22142453d885d13fd0b06368947a824b04941608311063a58b4029805900aa14fc0bc849b04be20f441f881911424a94506861324ba11f4afb968d1062446218ec2c10622049418e8a4709f6141cb468a0c863b0b041888125063a4734267431d8582049427d805300b201542a1817900ee01ec45a84b914ee1602188c05900aa04945538311148651ec45a86d9152e26ec11089e306370e8c47e4311ac5a2a9a160ca57058213ec2838125116a293c52e86a30a7a4a544f742c1824a014c02c805514ba124c51989ef02f246e423e88af22321d5c2699144824b016445f8a2d146201240118021004a0154160863f142a0c4429b8a11116a049427d947b144e287c28386b10d4647e495088ab23621d4c209431193b21d1451342c1945a28c45118747116a25d450886ab0f890ace02b80530af63dd423490b8855f01dc03a807900f6173429a82b31496293c241859f055d0aceb438a48855f0164029911b08de3e32150c05900ae18c4a8c42998c26495439242838c42470212fc5352471094635993bb096508deb208b4e845b5794391421f871a5712104c309081507ee3628e9c83b333bc6348389174d074e9a9833483a31884224847f08e9072e29e925f112e44ec8ad41bd96c60e3460d41ad98da06966278ae1187a30ca0cec537107a22b4409852882730d240de411d8a2e003a079c53105061762066c11d2559021e18e8a74802f005c0668f84802f021c7b680f303463d5c02b8f7700aa3d8400b897b0339005e0438f6d002e3e04012827926463dc4140813881e7021c7b681a71eae03cc78c413987be006a079c0551ec2015c7bb819d050e25ea043c19d00aa3d840aa80591f12015c7bb807700f200f411b80f31f0e04e40d88f5712f6021c13c878316da08b47c7413981e63e1c02b8f7700aa3d8478c828712f613047ab40f380b23e24210805500ae3ddc11b803d002e3e047b0949701d60f1c00d40cd802e0efc7c0401780ae01547b08415002e03cc09c80cd1ead04e6079801700ae015420a8f7704763d840ab81390346) (q (ReplayFast.packedGroup 6 0x91412090cf1bd6424207cc1cf2052042c01f80f9024243ac0b2816929a20b941a18763046a09244a19110841b0484875910b02ca073c814803f02d2070c106910309ea0b94a7189db0062041c7e39313220e029422c90fd062202443b1420d824243ac8858165084a00e4028820d23261e0c0e79029007e4d140d38fc6841b048404841cf832a00fa090c3c9007f00fc72b81db039e40a4875905902424904885833102c600fc19a953b1f8e06dc01d94d30686358486784c52222092464b41cf8242490401f81cf033e49a47a2854d005a0cca090c16d1db2076c3ad8121016712dc1b04091a1d60904186403fa0b20cd426484e709ea440c01f8091016608347a2430d86364242106d10b084a014482c81632482083482c910b248243ac7e3816300360ccc12289ed24d21e0c9a29028841b43ac7e3803b22161314888959704924baa059c09121d600fc7e3803b09ce442c27a9103084a014482c816309920cd4920819f2052042c6b090cf098a565c4164091812205ac01f8fc709ce442c27a9103084a014482c8335248203f4059819f222240a4085820d0036091cb06420d82d603f405991111f8e37ac10690908123076c76c830d00be011a01fd059066a3b6401f809103b6130c186403f807e130487e433581ca037c7a294d31f0902460b390eb09ce442c27a9103084a014482c81631ac24904867809123ee092488842e5885e0b94989910686673e1482c90eb012a02dc00d816101d6078c174879d056e487c85980b904f24f7433843318856109487e800b2205027e87587ab1e8a00e4080801b01ce091426b91932222108421290fd221605d404f844104ae42cc8488671260612f490c431d81d6037c8678a711f090c6e875823b049242ccabf91108623014494b910285d70a74b3a42e5884a10ac88183ef21f90296052934485c3487c431407784a601da162c0fd00ad028e05182c88373093403b4033a7ee00cc9d640cd83720332160c2c5091d0af63a285b700fd0aee30f95fe856709ac9db42afac52158213dc4490c42182440c88211086214c23089d504f60a0a150c4eb0d9a526a134c717089a1072128c44f08a21d22013c537090e009a0d2c6ab0d460692121cbd117922f2c95288a10eae225c8f4889d106a227c410825117a6090c3518269178a14d42b0847d178509a6121826907562ee41aa8bb284d3090c4a2894124f22c0c5e2844d04be14d433a852d0dca1b8c43b850f0ab616542d6958d080211cc48380df256509465e58bc90c1a0942121cbc9179e2f441348897227647a41218bd3111a2f12134d2a5179509468e58bc484872f145e486c70e36090c8c4873f17962f4430686a90466151c3348bc684671abc2a584a30a2e01fc4c182bd122a0c34119850084872f3424186210d8e047435787410e0a2f445d985950c0e4f1402042259c9e4b5a10fc4852255086653f81ac841b090c64b42018cea14a20f3d3d5088a550a050c0a104d609a4b0e4179a58235f42998d6a82b31aecac888ad1086481430384d50d46167c11082010afe553c12888cd04320b8421289c4826b1d0c9ea412582da02fa089c389101d03fe0b192ea802f005c2df40cb802e146a062c01703cd02fe00b892e808b005c02240b3802e17ca055c0170b85027e00b88688123005c059407b802e257203cc01712a901de00b895280eb005c07f4059802e41b202bc0170121015600b86828093012480c4053829e3eb2024cfed0ab6405a013c61f0c750096302964e8047457439440218d5e1c1200bcf27024a02fc00b8a9300460084012802711de3694315809e802f05e403b807900ea01ec0928621013e241405580c500ae01542988053002e01648ad88ad108601240ac8d3f23d62382024c07700f201d403d81250c42027c48280ab00aa14c48ad88ad108622cc062805700a6005c02c804907920f1c946801b1832055411c82b705ca47dc30584810f26327204fc0ab018a015c09280550a62014c00b8059074607949468c4b02aa078c3cd877307520eb4089832902b20f1c00d82b72a0e032c4b28947013e458a089c15503c61e6c34b8ba51ada04d44e1899b127e1af40898e5082f3238c1d189c9075a253451686072a5225d202ac07500b200840298055127628c447183a303ca27242c483a9075a05ec45d4125824a0ec4471412581565a1c02b83af07620eac6e240cf85ba006a062c053002e016402a962f202502fe05580bf00b2014c298893b018a28449d88a310a6e2852062c533142902fe0628a2d0156015c05f80c5154e5a1c06782ef1502258447e821d077626ea067c0c5140a01dc03a807b00f232a4012820d015602fc0628aa708fa24c401692a8818b02fc03b807500f201ec0628905018a02ac067805700a6005c1d7854100360adc46440cf815618cc50c860d0d520eac1d783a52a86268c4a689c92c22245a062c3b1018a02fc51883ad0156015c02c841907525a9202bc053002e016402b90b708d242ea062c0bf015601dc03a807900f6033c54f86a3120a07941d683a30752031417e839d1dbe0f9a067c0ab00f201ecb43802d1dc502fe05f80ab00a6005c02b805500f201ec092915b115a22ac4549205106a05e410f80cf14de0894234901721760ca44dd82a10b960acc540422580b2015c02a83810f8e26ec1508a80819f) (ReplayFast.packedGroup 6 0x12a4385411f823e34dc2998d30823f14e429a8d5a821f4adc1c841078e8e007207cc5950d4a46ca078c30b0d7e118a00ac745002903a69058e90818b54ec97481b6802b03a406286af1c0a23a400a40ef8716007200ac1a10e8a145c1b583a901ba154419385d30366084c00a40e9873a03163a2836b0d9a01ac1f380c526d103763a283b1074a1b1c8f78151046502ce3548ada80d700b41e0806a815304240c340a58d4e13ba04fc6330269025e152868a8123039c44240758196220a025c5f5009501ae035854900e901de20a8f8080eb0f1c3a283cd06020bfc17a82fd00ea0f5c32440758a3e148402b406b8e8a0c0403580550b8201fa035c745130500fe035803f071e0e2c5bb406b96fe31e41c48c1a808b2bdc1f18ae6807f06f4608403b95ca2c2c1c58b56802b40c47ee90f7002a426a017c2111b3900a65db8c0f071e2d8200fc6890b35007601d8029006200740178e67003e3e140e3803e803f00c4885801d201a00bc2699103099200ec0348067003e3f1c0a980e301c2441c86784371dd6545403a84c50c7e15e49aa91112b2e16d201fd32d00763b647a280e901ce441c16090ce80770074806801f1f8e04240a9812b0062442c00e900d005e134c88184c9007e441c217801f1f8e054c01d804d1db21e0c8c9804521d60b3411d82450492424485990cf222207c42c28e2f030a0bac89a82c30551011600e900d009a007c7e3803b02a600c4885803f220e10bc3c191930efa1a5c01784d32206132492083df0036091c11c91112166388c833403f803a403400f8fc70212054c01f94a720b100fe01f9103086e4d2a01fc0312216007480684d3005d00c600e900d003e3f1c0848153025600c48838077221e0074806806b0ab241640ba801f1f8e1df43c18697104a132426c8539220610e42918045007e2b52035c01d201a01dc887806b205200c4883801f1f8e04240a9855920b205d4095945f26821df43c184c909b21dcc88184390a4601148758329216607140dc82971f0901de03b806b832a01aa03bc06b0a6200c4883850720520074806801f1f8e04240a9812b0efa1e54a2f81e10356157c7a28847014a025c8e3845510da060a038c0e328b501ae0189107003a403400f8fc720b203b46ac4045803a403400f8fc702a600ec02680750e06006c88880ef086236fa01fc01d201a007c7e3815300760134875921900ee006c077824523264c8421890fd00664442018c01f088600c401f81e1230206da01fd0590886007c7e3801d201a05d40808a7700aa43ac221810102ea015c00e900d003e3f1c0848a770dba00fc859898b06524864a588257222100fe36e90eb00ae007c7e3824b183a4242018c195003a403400f8fc70212054c82c8045294d00be00f8fc7003a517c806401f834e06c400e900d20b205547a280e50972130488590fd085649040cd9029022200c4017801f0392440a00fc01b2a2a007c123823922221614859401f803a007c806402f89724904885801d201a040c01784d3220610dc248402f9e8a066c814802f20b100c67a2819b2052416400e900d01ca05540c9402f81ca00746ba900c8053011482c401d805e00a482c803f221e3b642ac8557220e442c221816d14da1abc254803105420b8c00e90ea806300a482c803f221e155c8858559220e110c017816d09723f1c0ad84b51db629b435780451db22a8c0a5831f205200c415686f10152524c88890eb0f06135c881402f80524164017910b007e155c887402f8052416401f910f005e1564883402f80524164035809f005d01ae014905902b612e47e3402f80e213a4881805109c613ac264802f1db212e425a84b71f8e43f476d8285121e2034405874f046a01ac9a9909080e313a4881842101210116072831d1e89007619386dd02da00a482c8045003a006a017c071016600bc06e4071816601c40149059007e443c2ac8557220e442c221918128fa06da059c02920b200fc88780b30aae442a059c03f221e13a4881846708de02cc88340dd8052416401f910f0ab2155c883910b024202ce5898f84813f039406f8f4501e23e12038c02920b200fc88785570972442a014c03f221e00a488580710aaa441a038c1a7007e0404038810f092101c60f292fd007e443c1d585d880533b6401484e909d6440c038844312be08d40598107023e04640a082ab1f8e43f476d80dd21d605741e6812b0036108402887832326027c07094b281bb3b6401484eb0166047c15590fd00e20504221895f09d2440c12e8255049e444484890b32a2215c42bd8b3a816702cc0b481c1028d01c605980cd205200a427491030992441c03881bf1f0a1dec048c4b521f901c601f910f005213a4881910708ce108c059805109d6132476c8c631b46047c7e3803b079a006c07782ab21fa243c40083c921d602440ae8070816700a42718ed9016500a60b480290292052c017c3bb1c8500a661c9029007e443c01481191f8e06ac0f294bb1e8a00c47c2802f295a11bc1f2402f9e8a3e1406e802f0eee1dd407c921f21d650b41ef8279264619c2090c03f221e11bca64910281f31e04083815d025500fe01f81c301f2139ca31875a81f300fc07c81211e8a039c1e690ce824306ac01f40f9a21600fc1068f450346073c8148fc702160484875816501f2440c02884250ec6))))) (q (q (q (ReplayFast.packedGroup 6 0x158407282dd1382058c60142c196820eac57b80dd16a62b8c1d28b090e8618ccaf98ab7073a550c04f81e702021242156c35515c50aae09682ab165a2cbc30391cb16490aae15582ad15c61ab45a042ad855604b435482ad23722d0a156c60711520a3c59842ab825a0aac25287c516710aae5ab962d166d04b659082ab025a0e9459183a1073e2b0457588a516190aae59086ab15a904b615682ab025a0e9c560412d95fa2c845918ad507160c242e9812c85572bf45908aeb055a0aac59142ad95fa2c841d78ac115aa54a43098b0c8557123456a42a9858e463413a83bc8543093c0d642979082228c26d428fa38e1d449b5825e851b03b40f1879d243e025442d847d29b509a63eb8221007d097635f92ba84af47a4226825f0a6a14b433c837904d10956403925e849f175c454838b0bbe480c8a74245a2f251bc15242398cf219d489f41bf840620243e992cf228e12b41928249085a28820a3c63f0e8d006611c8147070e0e64122861f035a093c00c81bf0485093e65c93b919e508e631f82390e8e093a122c2390c1636a4606824519e909460449370849f007431f821f0746092e12581ac83ff0f041e2801a828f07fc127819104c60b741da81ad049609448ec81470c160d446c94147876a33cc8a9889f0496051a128c24b0f721ef411a889f22a633ca125c38f071233ca0ffc24f047236a40d6952b1b2906fe38a82630c460b7430591530d5654ac44f929b051a1ef43e188430ce61aec0ff828f1c3626cc32381bf0495093e5ef8239181a302c30591cb17dd092ea6d82e10b650916a9481ac847318fc1d8821e828f225c8b2913b0c7e210c1d88107028e182c11c828305ba09141dc83b719ea31dc29e91e0848b0e641214239999e35541da8c8b23be0e845ef423584d618b439542338cf209ea10fc1911699086e69483b11629078657d81e1075231ca10cd1c70ea2136a109c0c32c6908463a2918283c3078466486bf197e18ac66391ad11521d449528cc2841b4d941e68ad683c30ec457d41d38e160f2c38241c999ea072467840fd8bd617f4153405581fa110c02a41cfaa0a0a94b2a82f92b861114162406f80de143c68541c998f6309c0e485a519cd072667b95f111161d4402040bf82e202fa062c0e71cb5011e02381a30189071e572838f157107160e28b7b17022de45bf84cb239507161d88aac81e32cdc59c8aff01e22bba0b5c33702d60b420e1c051009a13820e0c16d063d0406aee81010cad06e60dc91a48137120c04d41bf84c61ef44f5828e837b159c1ee4145828a1a1a0ddc62d04c6080c30885650e2a0c1c35f8729115a22ac4588503135e214c91789250aee4b3c8a383ed2bf2128421683fb0ffe094410d81ee8373080c30886ad04ce0e2418487f30fe2140c3de87d3228e4764b3184ad064a10b4122866a80bf182402f41a38db2129a0c9cb3707a62d5a0c8cb53034a181c47888f30e3e227c44b88a11042210c8f48757163e02c459a41898c0e1c7c4508757113e210c2418539050657841bd8561030f091c219850b2bd1061618486a71101060e2eb87db07b505de311848882d305c403c415f888a001424a415d82ca53720a9c15b109a51020a5c22101e500d633c867b006905269318533106d051e9d381ac8283297c5cc8535172504ae28a84a32bb5048676784ec81ff297c6518535191d03ce65580ff01e632b207fc3b115e103ce64080f303963222079c6ab182d036647b899511c9033630b9140815702ac33340b18c0e113431085351a2e120c141961b08ea11c42ae8561048e038421380fe80bf112c243845d0339005e0d5800b84e60a942f395a3074a017c005918f016205d41e4819503d20e1400b83d10d223c749b440b18162033406c8383097202ea06cc71d00c60a12066c6f50df60f9a058c6eb0de20f9a005c273054a03340fa838501b2017c1d295a30bce0f2c0fa8189231e1c7435780f30336018c2638367001655244e980b119d1033606c805f028e0e0c0a0812b073e0e8c06691e30d960482095c05f02820e9415283e700c604aa0a3c2a504e609d41c295a104ae56020a0c05f04e60f440af8195070904ae12b871d03a5036613995a3091d033630d865b07460e84152918f074a09ccad19275090a174c69340a7848a08ec851405f84e6029c348838500be0e94ad180d904e60e94ad1874704e6029c34883a307420e7c152918f070a017c1d283e7019a06ec00e801b0282174c7ee812b2035050600e8f41215a29547c041359fba406c87b812b92ee42fa06cc1910269029e1d282732b46017c0538747034e0f9a053c39f04e6568c15285e700be463cb2485c5074a050405380d907464ab43a38107203a006c87c90c112ee3f7a06cc0a7054a179c13995a300be463cb24814103c20e94399812b0d560e8c956874700360e84206814701b2190492f88a1032a1d5c93b864f0ac61a749e185d8828f2bd450192cb19d1050613995a300be0e9409ac74707cd017e1d282732b460a9412c81f5070a017c1cf83cb074604d4689806309fe57741ba85d9092e087a09ac2a50bce09ccad183a504b207d41c2839f238a04d402f86db0282002c25a84fc82830e7c12c91c51a261a0209ac3a1274a592409a86d50d0205dc96e858f26de259a09ad4470016163a095c2191d6d048638e86af050a) (ReplayFast.packedGroup 6 0x22c25e90ec834f11bca6490ee82ab0f1c1e78087021640141e6905503b643dc2ab90f482170f1c1e79027010e0f3482a802d02aa042c0ee8f8101be078c3cd869703d1042e1e783c7079a04cc043809b2b9a3d02043c3c7079e021c80283cd20aa04a404d8f41024a3e0406f81e30f3a1dfc3cd87950d2e1dcc08590f70302409c69693110a7e277a0c0c19729ca3f0a085c3c7079e021c80283cd20aa04a404d8f41024a3e0406f81e30f361a5c016810b204e065c7e185530331042e2a98d2c810f0f1c1e783cd20aa04a404d8f41024a3e0406f81e30f3a1dfc3cd87950782069c813809d010e0ddc1cf81811b46042c7e14087a04e415400e81b11f86021c6de829b2119069e1e783c70136067c7a04125859650d204dc3c7079e0f3482a8125025203941e0801d20d61e7490f81bf04f204e41e383cf034e401409280b707820f346d1809b035606da0d3c3c7079e0f3482a8125025241ac3cd8795005a069c193809b1f0203d41bf82cb1c3e034481383770126263a04dc3c1079e00741e383cd20aa0394092812920d61e7490f81bf051609e43cd87731d8e3b0c01694db295a32ec22482b122b2026c456838f2bd62b920d3c3cf078e0f3482a80e502a627e47e1819b204d04e61cf8dbc82533b240b181231b5a43d409c8da2824b0ea41d683a3079e0f1c1e6905501ca00b409490f3034e0bfc09290f71c7207546d69005204e06bc0f4cd2d09921522092c55721ea12e40928fc3024652a480241a78206069c87b855728f243d20d3c1a704f20942094d055025207740ed8f811b5a0a320dfd42d0172409c04a81ab86fe3e020d3c1dd03aa076c7c090271b5a4d444f841958bfe17dc2f7829482eb1c14a61850080a3014421291f70ac104d6265871e825343dc2ac9054823f15946cb411587722f72053c487090633f2007c409001e49ca048d05520e22a6c83b4031a17e013c87b9075217e3d3c0b0823b001f00e498c4007800e07942a540078122001c01880dd001e07941d592fd0d8e0ebc0d381e907860f441e683c92546326c5c492fb0252045409a80a68123001c01880dd001e047a018c0070dba0f0c1e881e5079a006c0188091034e154468685d91fb902461e881e507920a02003c19507860f440f281a7079a0f240d580070a9a17643274007a6ca10fc0d381ab0546001c0f283d1041a0f340ba949b188a06fc5a68439083e340c1e183c9075608dc97e8af519fe0d6400d80310122085a003cd0326ca0f440f283c9000e08dc140c5510bb243da11bc3af07564a4c118400782ea3114a4d83d103ca0f3400381bf801e06fa003c3cd079205d46228a5307a206541e181ab0062006c7a08007204d085e79b8f211e4625dc7a040a7a18e3ef47fe90cd2146029c18c8dc2837f15342ec89d2822b38747c19105220211a45ee40fd81062d5a04dcb570c5a026c55b808300422d4c5658af700360b6416d8eed0732007414082ad15ee020c0108eed16ae2d4c1cc801d11ee23ec07e86a5168103f635991ad115648bc3e982211dc2142428785110ec21fe41c9830707b60ff4191409b9596020c5ab8af700422adc1318b530d661c5447b88fb05ae0f3457186a706aa0c1ca9f8217078e46b477090551d8622b445581630f8648bc41a8881057e0f6c37184cd022a037c219926a8043020c5ab8021037e026c55b80fd169e182c0188dbd073e0e8457b823723ba22b44218283025903f604d8ae301062d5c00a8af70d7e03f4565862d059a1ca4456809b156e2b8c07e8acb04c6020c5ab862d16821594096808316ae1c54aa98b1481fb005457b83070c7e2adc47b88fb05620e8458486e71682099ca9091a5040618443f987f10a061ef43e9914723b2598c256842d048e0d4c938409b8582026c035861904222d2407e8b2c837f2b8c0108517073a2cb41c3808316ae23ec55b82c3002a2bdc18382d107422c245a082672a42159410186110d5a1fcc3f888570f7a1274b3181be85a30054041924e85872adc0418b57169e33b40ff88a9046e452c1d082c281372d3c04d82c18a2e008204dc08305550086160802101062d5c2ca85c1169e2d04302809a858b099c55b4021804215a457b402180422d241688983165a020c5ab870d0b2a0b1417091f885a30c9c0418b5700422d24571830705821be417582d1115648bc4e842d186e6020c5ab80211692189435d91af0e522d3c298815105a22542175c59501062d5c0108b490c4a2cb417091fb13790b864569205112604b2161d3a716110b0603f8b2d00422d2407ec08316ae14ec58a812d23f2208c2e340218d9200840418b570b6e2d3c07e839f15ee1afc8d788ad10860b0204dc09b02590b065a7859501062d5c9d48b1481fb15a407e409b8a7a026a07ecae316120c245a086ad0b6e2d3c30285bd0b2a1b240418b570e2a2bdc35f85dd156e46bc45688ab0a061f4c3fb85750ae612640fc83f50d5e58ec1a7837300f2007c07e84c7070e562200fc6af050a007c0d981b11bad020e1d582c3240a0b045a783af15962bdc1708083166d0b962d28b4081071b3c31b812d0a6a020a171d56902590b865a495271681020e16182c1169e020c58a42c385822d3c64a82c3059b2cdc29a812c858b2cb429c812c858715ac59b83af159609ac424883d05822d3c3118b150c12205c8f880650aba)) (q (ReplayFast.packedGroup 6 0x4e4404e80df0ab2010c84b80fb02560bfc9b0410f81160ddc00483c1079e0074069c3ad1b79022e004808707820f3c00e802d078e022c83e810d038a0ca47fa80d307420eb46d18fb706322d92069c1c506523fd400e80d30746368c7db83191555034e0e283291fea00741de81cd03ae034c08c410d879e00241e080a30039022e00483c1079e007404580a3875204e2045c3c7049a0f041638215079e3a0404381610012007401683cd038a08ac11881f701163edc085810d04ea0dfc09b80a2821b0d2c5b2410b879e0f1c364811b2c75034e6d189fd1a5e0e8c4c181412135022e18c810f16b22dd4084810d23be1afc2d34009810e0f041e7801d005a0f1c1e682d704f20bdc17e800906ee0e7c1d1808b0686026c051816101be034c08582a9026e3edc18c8a410ff21e04097410b81be05841a1801d0b9241f408583191f6e368c7fa832917d22bdc57a8af911a647dc35986070b5e0f62085c37704f200741c887a30f3a4e42069c01d007a0c5c12083910ff21f9c3d4876106ca050c1059303083e1b742d581eb0b9e575486040a3803a3dc418b83910ff21ea40a1930303d657547bb409b803a40f418b83910ff21ea40a1930303d65754821408b80120e8c17683c10489016e81e80e51e65010e3ce80d3243e02e4799400985fa0bb417b8279010e0f041e7801d005a0f1c1e6804302c2026c04580a3007a0c5c120805b021604941d481e30f3a1e7c3d387e70286082c981836503d6002436e95d50ec2107c2d585cf2181042e02d808707820f3c01682ed0086026c04580a302c209e41e383cd03c6034e120801d062e1e743cf921f0f4e1f9c0a1800126060d7c0f580b91e6e0c9caea405b8116026c02182fd05da0bdc1e783cd01ca034c1cd805b1e463d248bc81dd1e9e1364a2f81059e4202fc0a640d385da505c04540a38146039408540a39fea0dfc8108e8102c209e40f1810513561e6c3ce832720fa1a5c90f83bd1a5a50b40ee8f3321360a7c26c83392129022e04d80870086058417d82f704f20f041e7801d079a028c069832702623dc4045813781be065c0f18be7034d04c61a18161007a0c5c120835f0fc61f943f581310d2e1e9c02b8143083e004c3af80df12523d82069c0a3079e0d0c04d80870086058417682790782007401683c7079a0ef406985c9026e00f418b815500ee037c8fb841f026201e209bc1611fea41f47b8832901be022c6b681e303aa1e6c84d94ef0a8a3c0a069c2ed0146010c13c808707820f3c00e822b03d6034c3ce921f0f4e050c7b880df026e069a0a1c3170482081209bc1b10145034e0438161079e078c0d88dd28147026c043804302c20bf4176827907820f3c00e83c702a6028c3ce81e3091e312a051c327003a1dfc3d38c871f3e3edc1948317048208147dc81eb0455026e043804305fa0bec17682f707820f3c00e802d01360c9c1de81cd03ae076c069812b026e028c00981ed20463ddc85f8fb90ef2244209bc08707820f3c00e82f705f6010c01682ed01360c9c1de81cd03ae076c095803d05fa034c2e4834302c2059c69780570a2a107c8fb80df27bd04ae0b08f712042046484d822702ce15642378057212e10dc84a40d383b6075ca4381eb0146426c2ac848f212d028e0b08279003a0c5c12082050f4e1eac3ce878303c604bc06f8dd303623d5a04dc08700860584176827907820f3c00e802d078e026ca438345005607ac1de82c901460c5c12081370409028e0e681191a5e260c0a1409b810e010c0b0827907820f3c00e85c90146026c15a8fb68147021c1e785c90086058417d82ed05ee09e41e0801d005a059c02b841f01463a0409583630dba034c0a1c3a903b603fc84d412b8fce1e7c09581d703c6037c7b8412b9d02034e1de953b0682130c0d140a382c200f418b835f0fca1e9c1029303001251a406f80e51eee028c79b404384f2021c1e083cf003a0f1c1e68e63207a0c5c120815700860c9c1a083450692410c0c0811b260641c43d3816501a5010e04383c1079e007418b82fb05da0bdc13c802d078e0f341de81cd03ae076c80f8f6d20ea04ac82187b126063ec43d287af02ce34bc3b9881500ae132402184a30a2a3afc20f95db20e241bc8d1815d20ed04aeaea823103d6050c7d881671a5e04ac02b4157810e0f341e7903d04820f0400e8317007a0bf417d82ed05ee09e401683c705ae3fb4026815703560c9c6e383292baa07ac10287a70f521eac3f287f90f060d941ca839113ea08847d88c6b176e30dc09886230c0e015c8d4841f0eb21d7443d81768357021c1e783cd1fda055c81e82410782007418b827906be1f8c3f286970f4e08140098928834f3dc41738f3282a705840a9831704820d7c3f187e50d2e1e9c1028013270624a47cf41539fea3dc47db80df02a5026e18b835f0fca1dfc3d3809a830340f48218fb10e9a08fc981415586be1f8c3f286970f4e0814981801312523fe2091c32928ce023a08cd0211ee236ec7db410ba82e3cca082cff5174a408204dc2052606004ca218fb8811740f47fa8f71020a4082043c3c7079e0f3482a809b1e82021c045837f039a3e046d6900501be078c3ce877f0301022e04383a9079e0f1c1e69055204e042c80281d703b63e0487b80df013a05540d3885b2622048c3bb81191a5e1ff49f384c921de) (ReplayFast.packedGroup 6 0x487ca5c8a0b216900fe1e78087005608ec01e824921823a5c000825301ea0c0ca84864d015900ae021803d00120f341e780871dde000412983c1003a00ac50080890606226c06d810300ae21143cf87e7007e0d7a02bceef064e0ca49d28f3721760a347bb402b8086013401e8009079a0f3c0438eef0002094c1e0801d060200ac1938329274a3cdc01c80e5108a4c643ce841f0efe015c4fa8fb902e242f42178433217653f4860402b808600f400483cd079e021c777802b1426590c1e083cf003a00fe022803f073e1b9a01fc09d038900ae180800107820f3c00e837f2a2e00ac13a803f01a1010e01e8009079a0f3c0438eef00020f0400e83c7000a010c07a80d7008b0e8c01fc3a9007d010e1e683cf0002021c021823b27ba410a021c3cd079e3cb401c8a13008601340008087078200740548fb1008a4ebc83b4045879a0f3c8378f2d142600e404383c70b2a10c48ca84b924e5010e026808707820f3c00e83c7079a53f483b824901523ec425c907124e610cc8ca403d879a0f3c00482cb0562021c777803d1fda3d84791809505d100f61e683cf00120b2c1d382c7075a0e8415880871dde00041e0801d078e00f4002803e807b00f403b803e807b01141748329012a3cda01bd23f000100266f58000800b0c9c5228dc68003021c1e083cf003a00b41e383cd001200dc81e83170482010c034806d00023cb40358fb1021a001402e8fed0212022c9c14005879a00dc1e783c7078200b40438009008601a403680011e5a03ec030801d207a0c5c01e8e6320e20244217842520de41a4a398195000a45fa02ec08707820f3c1e68037078e00b4004804300d201b40008f2d01f6107c731816d00f6015c02e825b20de10c483b406b879e0f04004801d01460f3401b83cf078e0f0401680870012010c034806d00023cb4035806f0117371c163822b00565552037c3cd006e0f3c1e080870012007481e8317007e0e8c567406b879a00dc1e783c7078200b40438009008601a403680011e5a03ec030841f003a40f418b803d1a5e059c02b825b20ee024421384e920d1000681e8241003a0c5c14380010fca0d7c1b283270136016e1bb826880870f3c1e0801d0012028c04383c1079e00741e68037207a0c5c72f8009005a0f1c16b804316e62dd45b1809b0d7e0ddc134810f00d62dc430f860723ba0f6445685950f86210c386864700b60eb45ac95f5260e11945b4405b805a0f3c1e383cd077a0bcc17882c701964abc6e34043810e0f341e78037207a0f0400e831700862b8c04383c1079e00741e68037207a0c5c0168c7118361afc1448e5f00120b5c1d183ad184a2ed4ac88e710c5a4504456806b0f86210c0ec93070c8e119461f4043879a00dc1e7903d0782007413e8087062e002401682d7071a010c02d83a3075a1f5c01f824323be22b43e18e1b0192307a02dc3c1079e00741e68037207a0a1c7968e63001204947b680e320de01bc6de404387820f3c00e838d079a00dc81e82871e5a021c18b824100b625b4021405b879a00dc1e7903d078200741438f2d010e09041d181250686010e0cf81b1203e0cec7d84037810e0f041e7801d00860c5c045805b04820584004802d03c61e7c3f3835f06ca00dc5728ae31b7a1a8c1d08abb23be22a43a88134806f00741d187d704d22d9461282890d4600dc132408b811e0b2c8bc808f05960dfc06d805b079a075c0ee808b045600ac2c4408b811e075c165837f01ca03b4043804304820f041e7801d062e002406f94fd01a63d447918f371e4a0ca404540df82c2405c81681232175034e538808f81be0f3c1e68a131896023c1e78009075a37b402e408f80120f041e7801d1b7a0f341e78a130012312c06f8ded00dd022e04793590f2101be1d0805d869a02249b6405b810e010c1e083cf003a0c5c004802d07520e9c1cf83d480031e9c90f8317050e000405c404380120f041e7801d014600241e083cf003a010c1d080d280870f3c02e907d010e00241e0801d00860e8c02d800900de022402183cf03b6426c2ac9371212d01be021808707820f3c00e830105fe01bc0e681d703b604aa037c04307460f3c02e907d0012021c1e0801d00b73fd4194803e80870f3c02e907d010e010c1e0801d22f2016c7fa832915ee0e3c567405b879e0f3402d805d20fa013c0438161078200746d18fb70232353484c806f0315017602183cf1cf639fc043816100120f0400e82d7042a0934163822b00ba09d41bf8f71011626741818f3302060254145827f212e216c174862f08ca1f02045c3cf07820b1c02e83a3042a010c043801d005a01ac04581ad071e2d4a045c2d7031a022c1aa809d871e2bda045cabb17c618b4045405d87820b1c10a8043010e058400483cf003a00b416b87d7007e1afc02e806b049609a4121862d2b22022e131919880bb093410a82d700ba26741818f711e66040c04a827f212e0ba42ac88a680870f3c740800907820074016808b06ee010c12682c7013a08ac118826903ee043c035810b00ba26747db8dd30fde069a087c4bb035902761e0808b06ee00241e7809d0039010e045837700120f041e7801d008602761d48dbc80b7037c02d81251ee1010e1e7907d010e022c1bb816100120f0400e802d078e0f340e283291fea043c1de81cd03ae076c8108f712136))) (q (q (ReplayFast.packedGroup 6 0x1704002404f8e860012026c6630009012e3338004808f2ff41018bb6803300645ae403f8a6a0a3c8f340358ce600d2013c609004d00f66ec8d188027004c47d40399b6203f201bc001042100c63a196028057112c316872f1152471c29486790cea0332007c0011dc900260ad94a6800b00141d88005001200c45a687470056003c6358cb7006e33c41c592b9003a22741ce87d3175201cc6c8403787460012007c0090072003c95292f107160e8c670400f912e44ec00486a3001e27a42e880368073003c01c88972276223c4f44039807a0022015c031000a00240158c6b007222a43a8803da54a315a015c009000a00c41da803d19e20e2c95c8747003a2a441ce802b175100f6004800f076a14dc01c88a90ea20864952838b19c100e60078b4d13d21f543168114806300c436e80050992003c004803f007231ac355871f1a46227c45088190eae35446b185352bee455cb4685610856058c289882f0f3e41aa01cc03f007200fc01e8008807f003c00485d10baa184c3068c571b2200fc1c580438746078201fc5372572086444b88a923d20804394403d8d5600de00780090e3e00dc44b4039801e002463591cb187500164e58009001e001401c8b51123e04b201cc03f0012003c14b87f507560ebc57a956d158d001601e8897007200145a8403f874a2c12002c009074a0014582403d80124a9459e4039801e00de89d87b48063003c0048031165200dc0188039160a00241d78ac711b62b7a01cc0311652002400783a5006f2d449e786ab15bd00c61d88179006235ac691800f0012494c3558c6a8063003c0048031279e00dc8e68d30806f003c0048031279e133a018c0090d561aa462b402d873a0032015c07d1b21003e59983a3001e0ec4599400f99b635f40078009091a3132007cc9f005a003c0158cda801f35f40048c4d07162ccc0078897046a0ee45f6402d8756327a015c3b51665003e004923d1ae1003600083e680132d3c0048cef001a35ec1d883ad0752369c6038cb50c5a47544568d8f09ba3482006cd7b0a6a353a004c3a3169d00161c58ade800731c47388c24800300b41e083cf079a00740438001000600241d483a7073e0014a9d8dbd00760a6c0db817b001a38942ec884a801b2b8c0108b0915962cb418a816f0a763942002c009073e0ea400083c1079e0074002829b1b7900160048003027e0ea41a48341073e0e9c0008005010e0f041e7801d005a0f3416b8dbd00760bf403c841f001a004c00792d5043d004e467838b11b9003e359800f15be232c5688abb0c0e05641ec8add0b2a10442c8400f87162c149ce8b00801b23dc57188fb00422c245a98acb169e0d741ad86b304d618b48d788ad11521f0c8a5930724c2031c0bd8a13008e47dc7314009800600240ed8001000a00dc14d81cd078e0f341e783c1001a04f403c841f0062094c17d8075005a0484001800903b60f341e083a3039a000401b829b001a04f403c802d079e094c1e382fb00ea1454002841f0062075c1a1808701fe107c1ac8357001e1114324400d9a5e06da004c003002647f4042808d1a9a0f341e08da30002021c1e7801d00120bf414d800d092e053c01584f28013000c00991fd010a02341e0800104a60f3c00e8dbd03e61c741d0830300120ae4a7e804a8013000c1e683cf00263534004864880570c6458d40138006368c00083c1079e00741e681b7053636f413a9516801b00241e783cd005a174c83a4009805a4f42002c2c7068a4e92001c02b0002002414d82fd05da09e41e683cf010e3bbc12983c1003a00b41e3803d1426000c73180051e5a3db401c809501721dac3c0878d13ea04ec7d884c9001a41dc00992830c7a52fc1f883048027111c0b4400d809a092451d8f0720de02fc8384003809a0a6c13c801d108a1e6c3ce86970ece1dfc4fa800d1e4200fc6b689290006004c0218f3703e24e9419f8347009e09249fb8f50809f37448fb8be90a1a046c7a64043899208ec11191f70af2101420f841b1e9100fe1938329274a3cda006c79d243e1e6c34b80b9001a02544948327274a01da01ec02b0002002414e829b05da094c04383c1079e00741e6803d00ce00fc072839b1ba20b3c1d481dd274a3cdc19480a9020900fe1e7800100120a6c1e6803d199a019c1bf802b05260bec17680871dde094c1e0801d078e398c002901f20de02a40888fb1287e035405f80af02be49ca01ec37f00560004004829b05f60bb413c8087079e0f1c1e6803d000a3cb480f8111285a4874494403d807a3c944d58ba52cbe3cda01ec8450f3a487c3cd8697017250bc049800d01a224a41d48329274a408a015c00100120a6c13c83cd079e021c7778fed1e4603940f1879d243e02e4a1780951fc20dfc7b04009810e0f3c015803f1ff208ec02783cd1fda002479180e5007200f4777800104a60f0400e81e326321e7420f921f0efe010c02b8f61012a216ca6d847b202e040ca7e901d085a548c80740579fda0dfc44d81dd1fc2406c4888f9f02e2155c80c4043879e00ac01e804322f23d82021c3cf079a00ac7f680091e4603940438eef03c61e7490f803f1ff208ec02780392632107c04a885b29b611ecb359016807f4f74000402b80024f74043802b047609240338043007a002400083cf21823cdca7e90bb007e3ddc42280950f3a) (ReplayFast.packedGroup 6 0x90a01cc3b5001100ce606952919e900c60db825900b100ae0d2871e80430794004401780ba02ba009c3a30011002e1d88009804200e4005800915ca1aac009889f0e460e7c01d4013801604b40108039167200245728013161600ec95c889723d2097c33c83a7159a246c3098b1680270e7c004400b875600260058009002e00ac1d28021075e004c55a8aa9155e59dc0514013875e00041d2802122a6225c8b28013274e028c3a080cf048500ae1d28dbd035a2aac05183af0e822aec00e82dd03fd005e00583a5001236f401086a3002e2b3c5688aab0876225c8b2956d075e2aea00bc00b00120e946de802100020ebc00b804f003a006c1df83c300561ae4183835520aa04a407581e30f3a1dfc0188aaf22a6114c44e94e50fb900c61aa830700421a8c53481830fe25394979402b80422b9c0e2959d1579005e1d780210d460e94b3d889d112e20d48b280172be20c1c040859f14d22c0a00bcae7274e0712009c021035a2c1c96c8ac880130024005839d002600c404e80b92b65004e0108009034a002c0c88017113e2274421802b002620d40c8952f0042181c1d28b012a520ebc562402b8012064401081a5002e227c42182e315b5005eadf8020802704b4ab480f28013002c051811d0042002c1d2874101460e7400e8e2500261b1c36e80090e0a1a84adf889f112e22842818821108647a43ab80d90099002600583a50e82028c00b837306e20f2400086c7075e1c6c37c816b005650d4061819f012606c460c864904ee26dc0248531080e0444004805280570e741528033003e12c405d818f041d005e01080a30c0e1b1c3a087090e1a1a842ca95bf113e210c015400b80160e7401c802115f22b9455c9153113a1f4c0058387002e010401c802115f22b9435583071672454c0fd8b2f113e140c5728b43104e4b3a00bc02100722ce45728ab922a622843ab88ff112e47a444f8843120620840058387113a1f4c0388017028d01c601c8af915ca01ac020cb5500e62d0a005c02100722b9457c8307001601040358b55031a01c455c8919168501c601c8ae5162e09e401080391672184c958889f113a225c40c883523d23a34288812d0ba611f48ab803f0dd247c2020c00b00722ce40a3803915ca008402088a10eae23fc44b91e9113e210c4818821002f1b74026400b804200e400581c70039002e01c80711616005c0008039167200845728041113e20643038b17090e55e405b854f0015005e01c8071161600042a78017011a067c04d407180722b940778020809b02c4096403980421c9c01c804d00e2389457f80f111b60e9c5614071809a00e40968021123e472c1c5860d16010136026839f15de04b4010839f239a2ba2026c02100721aac39386bf025a174c315872911521d4492f92a5162100e60108ad30072072c096403981660082013c1a92af1008607e802716a600843ea812c804301f402688a92296008401c8ae2809b009c5a9807105ca03f438a802716a61acc45580c915c6061445680c7166e0134293860300ba0b14429404d81fa1c540138b530d6622ac06480710b2a2b8c0c28091094622b44108b370a4e01340308b490b322d02026c083032604b4063802101221b6407e802716a61acc000804d08f2153c23884012792008a038c071019315945a0407180e22d2445692050122128c4558835018e008436c802716a6020c57186a70a9e4f2a038c071025a03f44568b411c422c52038c0211596419420088ab106a03f40138b530d662d043528ddb0dc2032408b867d02ca04b445688211162031c04188fb11ee2cdc0c9844d02fe127c2388477085e01c407187770e961d841368241047607ba064c02716a622ac07e86b30e2a061457140c7818e03f2048c0fd0122031e315812c812303f4596812d237222ac41a8829004e2d4c01080830a122cdc21a829108022d2415586d7012203e45a040398612469c01c407d80420e7c5844027962a03f47e98021002a2cdc225962b165a009c16a8b08804f03f430f86090042009c01cc3a71595009e225871504d608e41f440218106009c01082b10779008657b80270072008458a807d01fa2bdc35f80270072008458491af115a210c58a93a90c3e56c412384870c1222a48a58ae3274e206444a9579166d00aeaf0812c804f2c54015860901fa187c57b86bf11f623dc59b844b1fa6121c0ce805f004e47840118819108622bc215957927521d5c07382ae80fb2cdc07e8fd31d3e47c2015c3a1159601f455b80fd166e3f4c015407d81fa2bdc1d08acb0d7e564445491c7115648bc4568821072e09cc09680fd159618b429e85e3080201f41c2817b23e22cda03ecacb00422d4c57b80fd0d220c3c03e8ae3024e2d22010c06b0041030631f81c8800b073c00240bf8426001201bc037000902e60808004815f2d1400240ab81560012056c63f020d00c6018800481530af40024015802a0012051c0dd0009027e0f38004813b027c002409b847a001204ac2ef0009003e0078004812718fc6fe4091a9d20012047c91500090236060800481171bcc00240899b0e0012043d541000902164eb800480fb59bc002407ba5a6001203cd557000901de17c800480eb550c002406f82a20012036c5b7000901ae3a2800480d3192c00240678c6a0012030c6310009017630c800480af)) (q (ReplayFast.packedGroup 6 0x241d180250046006407c80f51d12044405c80d9069e0e2c4c694f680734a9444f88432b621aa430382550b52225c8f488190aca00241d18713004601648ab805301c50096012860700461c7c44f8897103247a4008845f24c6041c0c480d8804b1aa435580670047187c01180250072010c35e8ced0a761f1445688ab115e19bc42188290eae070c4bc8011090e12bc9d495b1030e1572021c0390086008c6214039804a1aac3e280430c0e008c9538c9100720e9c66a84d517c9010e01280190d96010c8ee88ad1152210c3a880112752497c2ca86a10a2e074a021c00907460ea41d680250c0e008c5de8c7509aa3052013c3ad0011009600483a90046328435f870f23e622ac91788ad1086208469d8a51004e00240f2861f0e2a0044a67860923d6010c0e885e32752038420084270b2a091c0128bf11a560adc429867b1ca6525c1974025804e008c00c86391aee00946b940278046120c69d40238012008c29b80bd0021008e1d483ad00462efc0328be10d7e150caeb8bb5115a22a440c882122964e9c008860908fe009c0e84023804619d435f8c8d2ca622a48e395e30021008e30f91ad115e1d5c45491c7115a210c40c8715010209e4008860908961c3c053805f07d256c49d49575004615842308059085a19e416f8163013228ac062408187461c3c30f91ad1152452c4568843180a01ec1358041246a08940408083050630fa040c8ab115a187c38a838903fa13dc3fb407b8a6e31e40328b8b19ca06ec6124041a46a02048ff4019810a00443048013003201ec67980410c3e1c545d582671afe14dc225819d10a600d63368034810b004424386090252004c00c807b19e6010430f800903ca00b41d68c0b075209ac1ba95dd19722a548ee8eff115a26bc6bf407b8252004c0208715003200241d484b3115a334452f807a8083006406a80bb009e035c1aa86b90196010407f40198032021425988a90ea23a0a042c129015a0e1c1ce83c10032311c44b9165113a006c0098009075a0ea408e8085012202ba056c013001202b41d480c0815b02b400c86a30c0e0e2c008925f112e037c12b80b88033069400c80eb0212042c303871f113e225c4508821108647a43ab80b101dd00660968607001206b426a838b015a0e741d68018825b00440d280130396333a048c83501824e9c04881c4806700cc0d6412b82963392048d52f0d4e0242028c2d31f8a517c805400b80160142019c00b0065030600580c0815b002c05640478016011a094c00b028d000e0058002824b002c40f405b8016016a091c00b07e500be005802e8053002c014412180162cfa08fc00b1aa504760058d1c8237002c5dd4119801608a208bc00b0a55045600584928223002c4df40638016018a087c00b0fad043600589008217002c54c410980162a72083c00b14b5041600589328207002c5c6410180162a9207fc00b1b2d03f60058aa081f7002c5e040f9801634d207ac00b19a503c60058c0c81df002c6aa40ed801633d2075c00b1b01039e0058bb681cb002c63d40e38016337a06fc00b18a503760058bf281b7002c65140d9801634f206bc00b197903560058da881a7002c60740d1801635ba067c00b19ed03360058da08197002c6ab40c980162eba063c00b1b0502ee0058c708173002c62040b38016309a057c00b16e9028e0058bac813b002c5b0409b801624da04ac00b19cd024e0058bfc80cf002c62e404989221abc024401f80ce007a048c30706aa1ae43e9922f014a0c8419682070655023610e9694810b0b74133820923fd020e5da82dd16e50206133826b16bd01f688a8f4f08b244aa03dc4830022533c77f827a80cb0e8c1214059890e097c29a823280a7112431086070e2657bc4738099056501466b78d57002211f4028850700a501466b780510a1236a43578d57002201346c1885d1b4201ac04740518022355c23e8058809b00440058d8319ee355c15d8009023e14d42438719154209ec424855d0ac2058c026826b00ca207407582df00a101666b78053802205246c1404d875a303a021c449089634ea008c0110436002c0048043002230dc00880091a361834a9483ad17ad00f6033806b003f0e7404a807b013e4602008c00907460134008801f007a005430391bf11521d44117871e809b00440f0803d049e06b400881e1049e4bb44548751254a30ba01ec03d0a7a002400f81e100220ee467d8bd517c6122c614403d8a6200f4267801f028a002201ec53b002207841278c29002207842a2824f002236d4616401f83c2004400f848d185a0784008801f091a00f42a18c28807b007c0f0883911521d440088219254a00f200fc1e11826007c29e8c7c803f093c008c0530e4e00440098d24802300440268c83186a343c35786bf235e22a4455922f115a210c41083070a6e187c03e801f02660cb41a796370b2a016467e407da38e133cb0d8cfc803f1b2c765840119fa029c9df4011986a343c0098c830d5e01ac037800103c2004426786cb00fe145c251887f0b2a346400f91a5171d00463578731105614dc03586bf0936021468f801119f901c61ce808b0059016696d95e080a70ea458a404d8a2e0134027c3a9001101362678ced1156320c2678c350e2a343c24d8e8b1a31012621e84c6808355a435285a5276500ee89d8a1b23be) (q (ReplayFast.packedGroup 6 0xe2001c0050752000c00c800100d6004c05c80f5075a236c08d40058752000c1d68007001a001400c889d0fa6000403581a5001e03ec07880e70052027402380a4801f14d444b91e9247219f433a8a1d020a026c0074005803200040358004801f113444f88970bc247a433c84a1093e14b405084cb11a9003600c800100d609e40d28011089a14d4309968d08fa497c01f889f112e058c40c91e922ae1ba4296400780320eb41d48003000201ac06e80eb01b61a8c00980e3045a0e2c06f4003875a000a002c1a50269000e00188a90ea2004400c800100d6184c01540038f6a0064000806b2bd634e45f18bda8003000c0008007001a003c003800300020014150400f800e003c0028013199e000caf588a90ea24a94671400f80060004003800d8022184c6f040078012001c00e8021001a00141d183a9021e57741ba8019004200340028491001d001e1c3839d073200540818009000e0eb412140078006001c351843b113e185407a82632756038a00ac0090006001c1c3839d002e006c3fa801504d60eb404e401b8d46228c43e4017870e000c00386a304ce10ec44b9165001200561cc83870752045c8ff4007801200141d180ed000606940d6838b003a0e74b5b80a2800300241d48007003a0e641ce8021077e00040084007800a001c29e853700120e8c1d4867e800f000c0038535001200541c5853501bd00561d180e2800f000c00980f5071602e2000c0010036000c3098005034a1c8444b913b113a20d4917800700120eb400a8065002e134416d80330166045c0be8355016a0f6c229819920a9005e63b8be301c900560b98677022e56441044007834a009c0e2803b0206027408b95c4800b002400c80030022184c0028517000e141c00083a3002a1bb4378804b001a0eb423c8387053204645ec95290245005600c83a3003e004400284b500c6145c00386af002a01bc0e082850626005c381800d034206d41d6811503be53fc03e40178032018c357806f050a0e8c00f80030022184c00284b50a2e001c000801500964da402a81f500e204541df8016803f001428b8d9e800b0064357801500de023c00483a300c600143658cf9003e076c0ba401f803201fc02b806f002a1abc03183a30d9633e4047841706f9001600c80030022184c000800903ca0e8c00a8d9f0c92045400284c10366066c0d88e0f01ee01c441d95b3002f1e6404b81c503fa382c0874005803200240f28d9f0c92375408a806307461abc001801f00924a5c50480f7000a0efc04581b702f607340288045021e097413240058032079400a800d0e1a06849d693e503bd000e00483a90032001401b800b0e1e0e8c0f28003075a047c00b8061004600945d581c5044201ea012c019005a01d404f95dd0921005e00c80050746002c66883ad023e18ac001870f03ca0004657802f0e5222ac454922f229600f413584f124c200941c3817b005a01dcaee83750062460400b403d801633cc0938c78804b4e9c020805b175500161d68019002a00dc005870f0e2a5724002802516e630fc60d8bb5089a4754456965b18b500960028037001657243878019002a1b741d1800b00f648d4012803d0d7e26e40e281b9274d00f600c801500161ca445588a9245e168c8a5849b274e2e540e280a913a22e8a012c00b01e607f40128bfa800b006401b800b0e62206c03781e500020e74016808b06e602dc06180ab000a004423c81f509be55e430784ab1acd00de00c800b0e1e0e8c0f28d3b19ba18ac6288039002a328435f91d5115622a4917914b274e2e5c02e803d005a00dc5f8834f011a35da01cc3a307520482011c00b004633cc65c80258d7e044a011c00b0d661a9c69992ed18f233944558355060e080c3e9922f106a0c8c196817d28bd007e03184c68017006407f80110c1e007c03580d50d4a013c06b86b9001600941ce800100ba02ec1aa8023054e07e48c793a1019a018495f85952745008e00c8011009e035c012801f00d6004c067830b0e32035400580ff04c209bc13880d30d86033404480cb080218bc23e8449004603a4238401f8042006400f80d3002200941ce800100ba09e402780d7020203f4065847d007217dc03083e120be02fc0669417043a010c025918110b2107c21b801b224243045be9043048e058c8f24043803201a485d403980320094000809f010e4604038401f8032007c012400b8026002a012c019004a034401c806b00860d3c4c14043807203fc0218019009e035c05d8307019216540368855019a043c1d092bd01a5010e00c803900d6009403f80d080730094068804f01ae02ec18380ff019218442b280d506aa1ae401c810f0742034c1318043042a0cac3ef80cb11aa031a021c0190176013c06b80d506aa00e408783a101a60c1c36180cd00c21ae406492bf0b2a4b3c28188911bb500e600c804f01ae035435c80bb06aa0c1c064807310aa1f442ca85990fb2033403c82150655009607f8125018e006402780d701761ab418380c90c22159438b849b0eca1f4401c80d500d61abc01291390d9203340de8010807301cc012c013021d008e29a80c68033006401180130099006600483a900120eb400c80090746181c0118067012a54a404940198022002400c83ad0219006601c92a5113e1aa430382550b2a121c44e87d31032) (ReplayFast.packedGroup 2 0x120064000806b0006001400983a9075a047c00680190016000429b92d7115a1cc441f806b002600d4003951d19a1001e005801107d2127c00583e909ba12844f08006801b002c0958d92800f002c316860f09ba26bc4ee80a0800b0064001800100d6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32740 : (runProg 6 (evenMask 217) (s32740,get4 s32740 0) p32740).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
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
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [14] [1, 2] 0 1 (by decide))
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4059 := (m.poolC true [14, 25] [2] 0 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4065 := (m.poolC true [14, 28] [1] 0 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4111 := (m.poolC true [14, 59] [2] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [48, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 39] [48] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6397 := (m.poolC false [17, 63] [48] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [60] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6649 := (m.poolC false [34, 63] [48] 0 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h48 h64 h78 h90 h95 h96 h103 h106 h110 h114
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u31 := (R u95 Z1553 95)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u46 := (R u110 Z2348 110)
  have u109 := (R u110 (R u106 (R u78 Z2381 78) 106) 110)
  have u112 := (R u110 (R u106 (R u78 Z2387 78) 106) 110)
  have u102 := (R u110 (R u106 (R u78 Z2392 78) 106) 110)
  have u126 := (R u110 (R u106 (R u78 Z2393 78) 106) 110)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s32740 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3633,Z7238,(R u1 Z4 1)⟩,⟨Z879,(R (R Z4505 u102 102) u126 126),Z879,Z879⟩,⟨Z1765,Z5304,Z1765,Z1765⟩,⟨(R u117 Z2752 117),Z6146,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z166 68),Z3837,Z7509,(R u68 Z166 68)⟩,⟨Z1087,(R Z4704 u126 126),Z1087,Z1087⟩,⟨Z2036,(R (R Z5448 u102 102) u114 114),Z2036,Z2036⟩,⟨(R u121 Z2930 121),(R Z6400 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4118 u15 15),Z7751,(R u68 Z378 68)⟩,⟨(R u96 Z1228 96),(R (R Z4973 u15 15) u114 114),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2239,(R (R Z5674 u102 102) u114 114),Z2239,Z2239⟩,⟨Z3097,(R Z6670 u64 64),Z3097,Z3097⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R Z4293 u90 90),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R u95 Z1474 95),Z5101,(R u95 Z1474 95),(R u95 Z1474 95)⟩,⟨Z2639,(R Z5836 u109 109),Z2639,Z2639⟩,⟨Z3415,(R Z6991 u64 64),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3684,(R Z7319 u64 64),(R u65 Z24 65)⟩,⟨Z940,(R Z4538 u103 103),Z940,Z940⟩,⟨(R u4 Z1822 4),(R (R Z5332 u90 90) u109 109),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2809 53),Z6222,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u1 Z192 1),Z3878,Z7573,(R u1 Z192 1)⟩,⟨Z1119,(R Z4729 u126 126),Z1119,Z1119⟩,⟨(R u57 Z2102 57),(R (R Z5486 u109 109) u126 126),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z2946,Z6470,Z2946,Z2946⟩⟩,⟨⟨(R u65 Z428 65),Z4171,(R Z7826 u64 64),(R u65 Z428 65)⟩,⟨Z1311,(R (R (R Z5010 u15 15) u103 103) u126 126),Z1311,Z1311⟩,⟨(R u106 Z2284 106),(R (R Z5703 u102 102) u126 126),(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R Z3180 u64 64),(R Z6747 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u110 (R u78 Z688 78) 110),(R Z4326 u103 103),(R u110 (R u78 Z688 78) 110),(R u110 (R u78 Z688 78) 110)⟩,⟨(R u96 (R u95 Z1581 95) 96),Z5184,(R u96 (R u95 Z1581 95) 96),(R u96 (R u95 Z1581 95) 96)⟩,⟨Z2674,(R Z5868 u126 126),Z2674,Z2674⟩,⟨Z3472,Z7062,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3741,Z7418,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z984 4),(R Z4614 u126 126),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1860 68),(R (R Z5372 u90 90) u103 103),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2878,(R Z6290 u64 64),Z2878,Z2878⟩⟩,⟨⟨(R u78 Z262 78),Z3938,(R Z7632 u64 64),(R u78 Z262 78)⟩,⟨(R Z1155 u31 31),(R (R Z4926 u15 15) u103 103),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨(R u110 (R u106 Z2180 106) 110),(R Z5523 u102 102),(R u110 (R u106 Z2180 106) 110),(R u110 (R u106 Z2180 106) 110)⟩,⟨(R u57 Z3013 57),Z6526,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z532,Z4197,Z532,Z532⟩,⟨(R u95 Z1379 95),(R (R (R Z5045 u15 15) u114 114) u126 126),(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨Z2413,(R (R Z5739 u103 103) u114 114),Z2413,Z2413⟩,⟨(R u96 Z3297 96),(R Z6838 u64 64),(R u96 Z3297 96),(R u96 Z3297 96)⟩⟩,⟨⟨(R u95 Z737 95),Z4367,(R u95 Z737 95),(R u95 Z737 95)⟩,⟨(R u96 (R u95 Z1634 95) 96),Z5221,(R u96 (R u95 Z1634 95) 96),(R u96 (R u95 Z1634 95) 96)⟩,⟨Z2709,Z5990,Z2709,Z2709⟩,⟨Z3538,Z7118,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3792,(R Z7467 u64 64),(R u4 Z147 4)⟩,⟨Z1023,(R Z4675 u114 114),Z1023,Z1023⟩,⟨(R Z1948 u46 46),(R Z5409 u90 90),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2907,(R Z6346 u64 64),Z2907,Z2907⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4076 u15 15) u102 102),(R Z7681 u64 64),(R u4 Z340 4)⟩,⟨Z1192,(R (R Z4949 u15 15) u90 90),Z1192,Z1192⟩,⟨Z2215,(R Z5573 u114 114),Z2215,Z2215⟩,⟨(R Z3073 u64 64),Z6618,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4248 u126 126),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1418,Z5072,Z1418,Z1418⟩,⟨(R (R u48 (R Z2478 u46 46) 48) u64 64),(R Z5795 u109 109),(R (R u48 (R Z2478 u46 46) 48) u64 64),(R (R u48 (R Z2478 u46 46) 48) u64 64)⟩,⟨Z3353,(R Z6916 u64 64),Z3353,Z3353⟩⟩,⟨⟨Z758,(R Z4415 u126 126),Z758,Z758⟩,⟨(R u96 Z1650 96),(R (R Z5266 u103 103) u126 126),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u53 Z2731 53),Z6070,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3579,(R Z7187 u64 64),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3641,Z7252,(R u1 Z10 1)⟩,⟨Z888,(R Z4510 u102 102),Z888,Z888⟩,⟨Z1787,Z5309,Z1787,Z1787⟩,⟨(R u53 Z2756 53),(R Z6166 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z170 68),Z3858,Z7516,(R u68 Z170 68)⟩,⟨Z1094,Z4708,Z1094,Z1094⟩,⟨Z2046,(R (R Z5458 u103 103) u114 114),Z2046,Z2046⟩,⟨(R u121 Z2934 121),Z6418,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4126 u90 90),Z7760,(R u1 Z389 1)⟩,⟨(R u57 Z1242 57),(R (R Z4977 u15 15) u126 126),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u48 Z2248 48),(R Z5679 u102 102),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3101,(R Z6686 u64 64),Z3101,Z3101⟩⟩,⟨⟨(R u78 Z628 78),(R Z4298 u90 90),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1505,Z5112,Z1505,Z1505⟩,⟨Z2659,(R (R Z5855 u114 114) u126 126),Z2659,Z2659⟩,⟨Z3422,(R Z7021 u64 64),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3719,(R Z7361 u64 64),(R u65 Z28 65)⟩,⟨Z961,(R (R Z4546 u103 103) u126 126),Z961,Z961⟩,⟨(R u4 Z1831 4),(R (R (R Z5352 u90 90) u102 102) u103 103),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2819 53),(R Z6232 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z208 65),Z3882,Z7578,(R u65 Z208 65)⟩,⟨Z1125,(R Z4904 u15 15),Z1125,Z1125⟩,⟨(R u110 (R u106 Z2163 106) 110),(R Z5496 u114 114),(R u110 (R u106 Z2163 106) 110),(R u110 (R u106 Z2163 106) 110)⟩,⟨(R u57 Z2951 57),Z6486,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z440,Z4178,(R Z7836 u64 64),Z440⟩,⟨Z1349,(R Z5025 u15 15),Z1349,Z1349⟩,⟨(R Z2316 u46 46),(R (R Z5707 u102 102) u126 126),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R Z3232 u64 64),Z6781,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u78 Z692 78),(R Z4340 u109 109),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u96 (R u95 Z1585 95) 96),Z5189,(R u96 (R u95 Z1585 95) 96),(R u96 (R u95 Z1585 95) 96)⟩,⟨Z2679,(R Z5872 u126 126),Z2679,Z2679⟩,⟨Z3491,Z7072,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z88,Z3761,Z7429,Z88⟩,⟨(R u4 Z990 4),(R Z4632 u109 109),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u53 Z1874 53),(R (R (R Z5391 u90 90) u109 109) u114 114),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R Z2885 u64 64),Z6302,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨Z291,(R Z4056 u15 15),Z7641,Z291⟩,⟨Z1161,(R Z4934 u15 15),Z1161,Z1161⟩,⟨Z2189,(R Z5531 u102 102),Z2189,Z2189⟩,⟨(R u121 Z3027 121),(R Z6532 u64 64),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z541,(R Z4206 u102 102),Z541,Z541⟩,⟨(R u95 Z1386 95),(R (R Z5049 u15 15) u126 126),(R u95 Z1386 95),(R u95 Z1386 95)⟩,⟨(R (R (R Z2448 u103 103) u109 109) u112 112),(R Z5743 u103 103),(R (R (R Z2448 u103 103) u109 109) u112 112),(R (R (R Z2448 u103 103) u109 109) u112 112)⟩,⟨Z3317,(R Z6868 u64 64),Z3317,Z3317⟩⟩,⟨⟨(R u95 Z741 95),(R Z4380 u103 103),(R u95 Z741 95),(R u95 Z741 95)⟩,⟨(R u96 (R u95 Z1638 95) 96),(R Z5227 u109 109),(R u96 (R u95 Z1638 95) 96),(R u96 (R u95 Z1638 95) 96)⟩,⟨(R Z2715 u114 114),Z6010,(R Z2715 u114 114),(R Z2715 u114 114)⟩,⟨Z3546,Z7146,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3803,(R Z7473 u64 64),(R u4 Z154 4)⟩,⟨(R u53 Z1036 53),(R Z4683 u114 114),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z1984,(R (R Z5413 u90 90) u126 126),Z1984,Z1984⟩,⟨Z2911,Z6358,Z2911,Z2911⟩⟩,⟨⟨(R u4 Z347 4),(R Z4102 u15 15),Z7690,(R u4 Z347 4)⟩,⟨(R Z1207 u32 32),(R (R Z4954 u15 15) u102 102),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2224,Z5577,Z2224,Z2224⟩,⟨Z3083,Z6630,Z3083,Z3083⟩⟩,⟨⟨(R u68 Z577 68),(R Z4256 u90 90),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u96 Z1426 96),(R (R Z5077 u90 90) u103 103),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z5809 u126 126),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3373,Z6940,Z3373,Z3373⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),(R (R Z4470 u102 102) u103 103),(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R u1 Z1663 1),(R (R Z5286 u109 109) u114 114),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u117 Z2738 117),Z6094,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3585,Z7197,Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3647,Z7275,(R u1 Z14 1)⟩,⟨(R (R Z915 u90 90) u114 114),(R Z4520 u103 103),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z1799,(R Z5313 u90 90),Z1799,Z1799⟩,⟨(R u53 Z2760 53),Z6182,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z174 68),Z3862,(R Z7530 u64 64),(R u68 Z174 68)⟩,⟨Z1101,Z4719,Z1101,Z1101⟩,⟨(R (R (R Z2078 u102 102) u103 103) u112 112),(R Z5473 u109 109),(R (R (R Z2078 u102 102) u103 103) u112 112),(R (R (R Z2078 u102 102) u103 103) u112 112)⟩,⟨(R u121 Z2938 121),Z6440,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4134,(R Z7768 u64 64),(R u1 Z398 1)⟩,⟨(R u121 Z1280 121),(R (R (R Z4996 u15 15) u102 102) u114 114),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u48 Z2261 48),(R (R Z5686 u102 102) u109 109),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3105,(R Z6708 u64 64),Z3105,Z3105⟩⟩,⟨⟨(R u78 Z679 78),(R (R Z4307 u90 90) u126 126),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R (R Z1521 u14 14) u32 32),(R (R Z5146 u103 103) u126 126),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2663,(R Z5859 u114 114),Z2663,Z2663⟩,⟨Z3428,Z7028,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3729,(R Z7396 u64 64),(R u65 Z32 65)⟩,⟨Z968,(R Z4552 u103 103),Z968,Z968⟩,⟨(R u4 Z1837 4),(R (R Z5359 u90 90) u102 102),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2833 117),Z6250,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u65 Z218 65),Z3886,Z7594,(R u65 Z218 65)⟩,⟨Z1129,(R (R Z4915 u15 15) u114 114),Z1129,Z1129⟩,⟨(R u110 (R u106 Z2169 106) 110),(R Z5501 u126 126),(R u110 (R u106 Z2169 106) 110),(R u110 (R u106 Z2169 106) 110)⟩,⟨Z2999,(R Z6492 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u106 (R u78 Z479 78) 106),(R Z4184 u126 126),(R Z7848 u64 64),(R u106 (R u78 Z479 78) 106)⟩,⟨(R u95 Z1368 95),(R (R (R Z5030 u15 15) u109 109) u114 114),(R u95 Z1368 95),(R u95 Z1368 95)⟩,⟨Z2401,(R Z5721 u103 103),Z2401,Z2401⟩,⟨(R Z3237 u31 31),Z6803,(R Z3237 u31 31),(R Z3237 u31 31)⟩⟩,⟨⟨(R u110 (R u78 Z696 78) 110),Z4352,(R u110 (R u78 Z696 78) 110),(R u110 (R u78 Z696 78) 110)⟩,⟨(R u96 (R u95 Z1589 95) 96),(R Z5193 u90 90),(R u96 (R u95 Z1589 95) 96),(R u96 (R u95 Z1589 95) 96)⟩,⟨Z2684,Z5958,Z2684,Z2684⟩,⟨Z3498,(R Z7081 u64 64),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3776,Z7439,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1006 68),(R (R Z4641 u109 109) u126 126),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u53 Z1891 53),(R (R (R Z5395 u90 90) u109 109) u126 126),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2897,Z6322,Z2897,Z2897⟩⟩,⟨⟨Z328,(R (R Z4060 u15 15) u90 90),Z7661,Z328⟩,⟨(R u95 Z1172 95),(R (R Z4938 u15 15) u90 90),(R u95 Z1172 95),(R u95 Z1172 95)⟩,⟨Z2196,(R (R Z5540 u103 103) u126 126),Z2196,Z2196⟩,⟨(R u121 Z3037 121),Z6550,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z546,Z4220,Z546,Z546⟩,⟨Z1396,(R Z5053 u15 15),Z1396,Z1396⟩,⟨(R (R Z2452 u103 103) u112 112),(R Z5749 u103 103),(R (R Z2452 u103 103) u112 112),(R (R Z2452 u103 103) u112 112)⟩,⟨Z3331,(R Z6883 u64 64),Z3331,Z3331⟩⟩,⟨⟨(R u95 Z745 95),(R Z4398 u114 114),(R u95 Z745 95),(R u95 Z745 95)⟩,⟨(R u96 (R u95 Z1642 95) 96),(R Z5233 u126 126),(R u96 (R u95 Z1642 95) 96),(R u96 (R u95 Z1642 95) 96)⟩,⟨(R u53 Z2721 53),(R Z6028 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3563,Z7152,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3826,(R Z7482 u64 64),(R u4 Z158 4)⟩,⟨(R u117 Z1056 117),(R Z4689 u114 114),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1998,(R (R Z5417 u90 90) u126 126),Z1998,Z1998⟩,⟨(R u57 Z2918 57),Z6374,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4109 u15 15),Z7720,(R u68 Z361 68)⟩,⟨(R u96 Z1213 96),(R (R Z4960 u15 15) u114 114),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2230,Z5583,Z2230,Z2230⟩,⟨Z3088,Z6646,Z3088,Z3088⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4268 u90 90) u102 102),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u96 Z1438 96),(R Z5084 u90 90),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2576,(R (R Z5824 u109 109) u114 114),Z2576,Z2576⟩,⟨Z3380,(R Z6958 u64 64),Z3380,Z3380⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4490 u102 102) u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1698 65),(R (R Z5290 u109 109) u126 126),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u117 Z2742 117),Z6110,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3593,Z7204,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3675,(R Z7286 u64 64),(R u65 Z20 65)⟩,⟨Z924,(R (R Z4532 u103 103) u114 114),Z924,Z924⟩,⟨Z1815,(R Z5322 u90 90),Z1815,Z1815⟩,⟨(R u117 Z2783 117),Z6202,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u1 Z181 1),Z3874,(R Z7560 u64 64),(R u1 Z181 1)⟩,⟨Z1113,Z4725,Z1113,Z1113⟩,⟨Z2083,Z5480,Z2083,Z2083⟩,⟨(R u121 Z2942 121),Z6450,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4154,Z7820,(R u65 Z415 65)⟩,⟨Z1300,(R (R Z5003 u15 15) u103 103),Z1300,Z1300⟩,⟨(R u106 Z2272 106),(R (R (R Z5696 u102 102) u114 114) u126 126),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z6730 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u78 Z684 78),Z4314,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u96 (R u78 Z1529 78) 96),(R Z5171 u109 109),(R u96 (R u78 Z1529 78) 96),(R u96 (R u78 Z1529 78) 96)⟩,⟨Z2668,(R Z5864 u126 126),Z2668,Z2668⟩,⟨Z3446,Z7038,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3735,Z7401,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z976 4),Z4604,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1853 68),(R (R (R Z5365 u90 90) u103 103) u109 109),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2845 117),Z6270,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R Z249 u14 14),Z3914,Z7620,(R Z249 u14 14)⟩,⟨Z1136,(R Z4920 u15 15),Z1136,Z1136⟩,⟨(R u110 (R u106 Z2175 106) 110),(R Z5506 u126 126),(R u110 (R u106 Z2175 106) 110),(R u110 (R u106 Z2175 106) 110)⟩,⟨(R u57 Z3003 57),Z6510,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z517,Z4188,Z517,Z517⟩,⟨(R u95 Z1374 95),(R (R Z5035 u15 15) u109 109),(R u95 Z1374 95),(R u95 Z1374 95)⟩,⟨(R u48 Z2406 48),(R (R Z5729 u103 103) u109 109),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨(R u95 Z3256 95),Z6823,(R u95 Z3256 95),(R u95 Z3256 95)⟩⟩,⟨⟨Z732,(R Z4363 u126 126),Z732,Z732⟩,⟨(R u95 Z1596 95),Z5208,(R u95 Z1596 95),(R u95 Z1596 95)⟩,⟨Z2698,Z5974,Z2698,Z2698⟩,⟨Z3527,(R Z7106 u64 64),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3784,(R Z7452 u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1013 68),(R Z4646 u109 109),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1937,(R (R Z5405 u90 90) u114 114),Z1937,Z1937⟩,⟨Z2903,Z6338,Z2903,Z2903⟩⟩,⟨⟨(R Z333 u103 103),(R Z4065 u15 15),(R Z7672 u64 64),(R Z333 u103 103)⟩,⟨Z1183,(R (R (R Z4944 u15 15) u90 90) u109 109),Z1183,Z1183⟩,⟨Z2207,(R Z5561 u109 109),Z2207,Z2207⟩,⟨(R u121 Z3041 121),(R Z6568 u64 64),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u4 Z555 4),Z4236,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1404,(R Z5057 u90 90),Z1404,Z1404⟩,⟨(R u48 Z2463 48),(R (R Z5790 u109 109) u114 114),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3339,Z6910,Z3339,Z3339⟩⟩,⟨⟨Z749,Z4408,Z749,Z749⟩,⟨(R u96 Z1646 96),(R Z5259 u103 103),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u53 Z2726 53),Z6050,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3572,(R Z7162 u64 64),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3830,Z7491,(R u68 Z162 68)⟩,⟨Z1076,Z4696,Z1076,Z1076⟩,⟨Z2030,(R Z5429 u126 126),Z2030,Z2030⟩,⟨(R u57 Z2926 57),Z6394,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4114 u15 15) u126 126),(R Z7732 u64 64),(R u68 Z371 68)⟩,⟨Z1221,(R Z4965 u15 15),Z1221,Z1221⟩,⟨Z2235,(R (R Z5654 u102 102) u103 103),Z2235,Z2235⟩,⟨Z3093,Z6654,Z3093,Z3093⟩⟩,⟨⟨Z595,(R (R Z4281 u90 90) u109 109),Z595,Z595⟩,⟨Z1455,(R Z5091 u103 103),Z1455,Z1455⟩,⟨Z2613,(R Z5832 u109 109),Z2613,Z2613⟩,⟨Z3386,Z6976,Z3386,Z3386⟩⟩,⟨⟨Z864,(R Z4498 u102 102),Z864,Z864⟩,⟨Z1724,(R Z5300 u114 114),Z1724,Z1724⟩,⟨(R u117 Z2747 117),Z6126,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3601,(R Z7226 u64 64),Z3601,Z3601⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3635,Z7243,(R u1 Z5 1)⟩,⟨Z882,(R (R Z4506 u102 102) u126 126),Z882,Z882⟩,⟨Z1771,(R Z5305 u126 126),Z1771,Z1771⟩,⟨Z2753,Z6150,Z2753,Z2753⟩⟩,⟨⟨(R u68 Z167 68),Z3840,Z7510,(R u68 Z167 68)⟩,⟨Z1088,Z4705,Z1088,Z1088⟩,⟨(R u48 Z2038 48),(R (R Z5452 u102 102) u126 126),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u121 Z2931 121),Z6402,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4119 u15 15),(R Z7753 u64 64),(R u68 Z379 68)⟩,⟨Z1231,(R Z4974 u15 15),Z1231,Z1231⟩,⟨Z2240,(R Z5676 u102 102),Z2240,Z2240⟩,⟨Z3098,(R Z6672 u64 64),Z3098,Z3098⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z4294 u90 90),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u95 Z1485 95),(R Z5104 u103 103),(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨Z2645,(R (R Z5837 u109 109) u126 126),Z2645,Z2645⟩,⟨Z3417,Z6998,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3686,(R Z7331 u64 64),(R u65 Z25 65)⟩,⟨Z941,(R Z4540 u103 103),Z941,Z941⟩,⟨(R u4 Z1825 4),(R (R Z5334 u90 90) u114 114),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2810 53),Z6224,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z202 65),Z3879,Z7575,(R u65 Z202 65)⟩,⟨Z1121,(R Z4730 u126 126),Z1121,Z1121⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z5487 u109 109),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u57 Z2947 57),Z6474,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4172,(R Z7831 u64 64),(R u65 Z430 65)⟩,⟨Z1312,(R (R Z5011 u15 15) u103 103),Z1312,Z1312⟩,⟨(R Z2293 u112 112),(R Z5704 u102 102),(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z6763 u64 64),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u78 Z689 78),(R Z4328 u103 103),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u96 (R u95 Z1582 95) 96),(R Z5185 u126 126),(R u96 (R u95 Z1582 95) 96),(R u96 (R u95 Z1582 95) 96)⟩,⟨Z2675,(R Z5869 u126 126),Z2675,Z2675⟩,⟨Z3486,Z7068,Z3486,Z3486⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3756,(R Z7422 u64 64),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z986 4),(R Z4616 u126 126),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1862 68),(R (R Z5382 u90 90) u109 109),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R Z2880 u64 64),(R Z6292 u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u78 Z268 78),(R Z3950 u114 114),Z7633,(R u78 Z268 78)⟩,⟨Z1156,(R (R Z4929 u15 15) u109 109),Z1156,Z1156⟩,⟨(R u110 (R u106 Z2181 106) 110),(R (R Z5526 u102 102) u114 114),(R u110 (R u106 Z2181 106) 110),(R u110 (R u106 Z2181 106) 110)⟩,⟨(R u57 Z3014 57),(R Z6529 u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z535,Z4198,Z535,Z535⟩,⟨Z1381,(R (R Z5046 u15 15) u114 114),Z1381,Z1381⟩,⟨Z2415,(R (R Z5740 u103 103) u114 114),Z2415,Z2415⟩,⟨(R u96 Z3299 96),Z6845,(R u96 Z3299 96),(R u96 Z3299 96)⟩⟩,⟨⟨Z738,Z4368,Z738,Z738⟩,⟨(R u96 (R u95 Z1635 95) 96),(R Z5223 u102 102),(R u96 (R u95 Z1635 95) 96),(R u96 (R u95 Z1635 95) 96)⟩,⟨Z2710,Z5998,Z2710,Z2710⟩,⟨Z3540,(R Z7127 u64 64),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3794,Z7468,(R u4 Z150 4)⟩,⟨(R u53 Z1027 53),(R Z4676 u114 114),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z1950 u46 46),(R (R Z5410 u90 90) u126 126),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2908,(R Z6348 u64 64),Z2908,Z2908⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4080 u15 15) u103 103),(R Z7686 u64 64),(R u4 Z341 4)⟩,⟨Z1195,(R (R (R Z4950 u15 15) u90 90) u126 126),Z1195,Z1195⟩,⟨Z2219,(R Z5574 u114 114),Z2219,Z2219⟩,⟨(R Z3074 u64 64),Z6622,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u4 Z564 4),Z4250,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1419 u32 32),(R Z5073 u90 90),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R (R u48 (R Z2480 u46 46) 48) u64 64),(R Z5802 u114 114),(R (R u48 (R Z2480 u46 46) 48) u64 64),(R (R u48 (R Z2480 u46 46) 48) u64 64)⟩,⟨Z3355,(R Z6931 u64 64),Z3355,Z3355⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R Z4416 u126 126),(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R u96 Z1651 96),(R Z5267 u103 103),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u53 Z2735 53),Z6074,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3581,Z7190,Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3642,Z7254,(R u1 Z11 1)⟩,⟨Z890,(R Z4511 u102 102),Z890,Z890⟩,⟨Z1788,(R Z5310 u126 126),Z1788,Z1788⟩,⟨(R u53 Z2757 53),(R Z6168 u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z171 68),Z3859,Z7520,(R u68 Z171 68)⟩,⟨Z1096,(R Z4714 u126 126),Z1096,Z1096⟩,⟨(R u48 Z2047 48),(R Z5461 u103 103),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u121 Z2935 121),Z6422,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4127 u90 90),(R Z7762 u64 64),(R u1 Z392 1)⟩,⟨(R u57 Z1248 57),(R Z4978 u15 15),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u48 Z2249 48),(R (R (R Z5681 u102 102) u109 109) u114 114),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3102,(R Z6688 u64 64),Z3102,Z3102⟩⟩,⟨⟨(R u78 Z631 78),(R Z4302 u90 90),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1507,(R Z5113 u126 126),Z1507,Z1507⟩,⟨Z2660,(R Z5856 u114 114),Z2660,Z2660⟩,⟨Z3424,Z7024,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3722,(R Z7382 u64 64),(R u65 Z29 65)⟩,⟨Z964,(R (R Z4547 u103 103) u126 126),Z964,Z964⟩,⟨(R u4 Z1833 4),(R (R Z5354 u90 90) u102 102),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2820 53),Z6234,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z212 65),Z3883,Z7586,(R u65 Z212 65)⟩,⟨Z1126,(R (R Z4905 u15 15) u90 90),Z1126,Z1126⟩,⟨(R u106 Z2164 106),(R (R Z5497 u114 114) u126 126),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u57 Z2953 57),(R Z6489 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z4179,(R Z7841 u64 64),(R (R Z462 u14 14) u42 42)⟩,⟨(R Z1363 u31 31),(R Z5026 u15 15),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨(R Z2318 u46 46),(R (R Z5717 u103 103) u109 109),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R (R Z3233 u31 31) u64 64),Z6787,(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩,⟨⟨(R u110 (R u78 Z693 78) 110),(R Z4346 u114 114),(R u110 (R u78 Z693 78) 110),(R u110 (R u78 Z693 78) 110)⟩,⟨(R u96 (R u95 Z1586 95) 96),(R Z5190 u126 126),(R u96 (R u95 Z1586 95) 96),(R u96 (R u95 Z1586 95) 96)⟩,⟨Z2680,Z5895,Z2680,Z2680⟩,⟨Z3493,Z7076,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3762,Z7432,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z999 68),(R Z4636 u109 109),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u53 Z1879 53),(R (R Z5392 u90 90) u109 109),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2891,Z6306,Z2891,Z2891⟩⟩,⟨⟨(R Z302 u15 15),(R (R Z4057 u15 15) u90 90),(R Z7642 u64 64),(R Z302 u15 15)⟩,⟨(R u95 Z1163 95),(R (R Z4935 u15 15) u126 126),(R u95 Z1163 95),(R u95 Z1163 95)⟩,⟨Z2191,(R (R Z5534 u103 103) u109 109),Z2191,Z2191⟩,⟨(R u121 Z3028 121),Z6538,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z543,(R Z4210 u103 103),Z543,Z543⟩,⟨Z1387,(R Z5050 u15 15),Z1387,Z1387⟩,⟨(R (R (R Z2449 u103 103) u109 109) u112 112),(R (R Z5745 u103 103) u126 126),(R (R (R Z2449 u103 103) u109 109) u112 112),(R (R (R Z2449 u103 103) u109 109) u112 112)⟩,⟨Z3321,(R Z6873 u64 64),Z3321,Z3321⟩⟩,⟨⟨Z742,Z4386,Z742,Z742⟩,⟨(R u96 (R u95 Z1639 95) 96),(R Z5229 u114 114),(R u96 (R u95 Z1639 95) 96),(R u96 (R u95 Z1639 95) 96)⟩,⟨(R Z2716 u114 114),Z6018,(R Z2716 u114 114),(R Z2716 u114 114)⟩,⟨Z3547,Z7147,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3806,Z7474,(R u4 Z155 4)⟩,⟨(R u53 Z1038 53),(R Z4684 u114 114),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1986,(R Z5414 u90 90),Z1986,Z1986⟩,⟨(R u57 Z2914 57),Z6362,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4104 u15 15),(R Z7696 u64 64),(R u4 Z351 4)⟩,⟨(R Z1208 u32 32),(R (R Z4955 u15 15) u103 103),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2225,(R Z5579 u126 126),Z2225,Z2225⟩,⟨Z3084,Z6634,Z3084,Z3084⟩⟩,⟨⟨(R u68 Z580 68),(R Z4258 u90 90),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u96 Z1427 96),(R (R Z5080 u90 90) u109 109),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5813,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3375,Z6941,Z3375,Z3375⟩⟩,⟨⟨Z811,(R Z4478 u102 102),Z811,Z811⟩,⟨(R u1 Z1668 1),(R Z5287 u109 109),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u117 Z2739 117),(R Z6098 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3586,Z7200,Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3649,(R Z7277 u64 64),(R u1 Z15 1)⟩,⟨(R (R Z916 u90 90) u114 114),(R (R Z4522 u103 103) u109 109),(R (R Z916 u90 90) u114 114),(R (R Z916 u90 90) u114 114)⟩,⟨Z1805,(R (R Z5315 u90 90) u102 102),Z1805,Z1805⟩,⟨(R u53 Z2761 53),Z6186,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z175,Z3866,(R Z7545 u64 64),Z175⟩,⟨Z1103,Z4720,Z1103,Z1103⟩,⟨(R (R (R Z2080 u102 102) u103 103) u112 112),Z5476,(R (R (R Z2080 u102 102) u103 103) u112 112),(R (R (R Z2080 u102 102) u103 103) u112 112)⟩,⟨(R u121 Z2939 121),Z6442,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4142 u102 102),(R Z7807 u64 64),(R u1 Z401 1)⟩,⟨(R Z1282 u90 90),(R (R Z4998 u15 15) u102 102),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2266 u42 42),(R (R Z5693 u102 102) u114 114),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6710 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u78 Z680 78),(R (R Z4308 u90 90) u126 126),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R (R Z1523 u14 14) u32 32),(R Z5147 u103 103),(R (R Z1523 u14 14) u32 32),(R (R Z1523 u14 14) u32 32)⟩,⟨Z2665,(R (R Z5860 u114 114) u126 126),Z2665,Z2665⟩,⟨Z3430,(R Z7030 u64 64),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3730,(R Z7397 u64 64),(R u65 Z33 65)⟩,⟨Z969,(R Z4592 u109 109),Z969,Z969⟩,⟨(R u4 Z1838 4),(R (R Z5360 u90 90) u102 102),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2834 117),Z6254,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u65 Z219 65),(R Z3898 u15 15),(R Z7596 u64 64),(R u65 Z219 65)⟩,⟨Z1130,(R Z4916 u15 15),Z1130,Z1130⟩,⟨(R u106 Z2171 106),Z5502,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u57 Z3000 57),Z6493,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z493,Z4185,(R Z7852 u64 64),Z493⟩,⟨Z1370,(R (R Z5032 u15 15) u109 109),Z1370,Z1370⟩,⟨(R u48 Z2402 48),(R (R Z5723 u103 103) u126 126),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨(R u95 Z3244 95),(R Z6805 u64 64),(R u95 Z3244 95),(R u95 Z3244 95)⟩⟩,⟨⟨(R u110 (R u78 Z697 78) 110),Z4354,(R u110 (R u78 Z697 78) 110),(R u110 (R u78 Z697 78) 110)⟩,⟨(R u95 Z1590 95),(R Z5194 u90 90),(R u95 Z1590 95),(R u95 Z1590 95)⟩,⟨Z2690,Z5962,Z2690,Z2690⟩,⟨Z3501,Z7082,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3778,Z7442,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1008 68),(R (R Z4642 u109 109) u126 126),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R (R (R Z1919 u102 102) u103 103) u109 109),(R (R Z5396 u90 90) u109 109),(R (R (R Z1919 u102 102) u103 103) u109 109),(R (R (R Z1919 u102 102) u103 103) u109 109)⟩,⟨Z2898,Z6325,Z2898,Z2898⟩⟩,⟨⟨(R Z329 u103 103),(R Z4061 u15 15),Z7665,(R Z329 u103 103)⟩,⟨(R u95 Z1175 95),(R (R (R Z4940 u15 15) u90 90) u102 102),(R u95 Z1175 95),(R u95 Z1175 95)⟩,⟨Z2198,(R Z5541 u103 103),Z2198,Z2198⟩,⟨(R u121 Z3038 121),Z6558,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4222 u109 109),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1397,(R (R Z5054 u15 15) u126 126),Z1397,Z1397⟩,⟨(R (R Z2453 u103 103) u109 109),(R (R Z5750 u103 103) u126 126),(R (R Z2453 u103 103) u109 109),(R (R Z2453 u103 103) u109 109)⟩,⟨Z3333,Z6895,Z3333,Z3333⟩⟩,⟨⟨Z746,(R Z4400 u114 114),Z746,Z746⟩,⟨(R u96 Z1643 96),Z5234,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u53 Z2722 53),Z6034,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3566,Z7155,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3827,Z7486,(R u68 Z159 68)⟩,⟨(R u117 Z1058 117),(R Z4690 u114 114),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1999,(R Z5419 u102 102),Z1999,Z1999⟩,⟨(R u57 Z2920 57),Z6378,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4111 u15 15),(R Z7722 u64 64),(R u68 Z365 68)⟩,⟨(R u96 Z1216 96),(R Z4961 u15 15),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2232,(R Z5584 u126 126),Z2232,Z2232⟩,⟨Z3089,(R Z6649 u64 64),Z3089,Z3089⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4270 u90 90) u103 103),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u96 Z1439 96),(R (R Z5086 u90 90) u126 126),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2581,(R (R (R Z5826 u109 109) u114 114) u126 126),Z2581,Z2581⟩,⟨Z3382,Z6964,Z3382,Z3382⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4491 u102 102) u114 114),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1700 65),(R Z5291 u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u117 Z2743 117),Z6114,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3594,Z7205,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3677,(R Z7291 u64 64),(R u65 Z21 65)⟩,⟨Z928,(R Z4533 u103 103),Z928,Z928⟩,⟨(R Z1816 u103 103),(R (R Z5325 u90 90) u126 126),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R (R (R Z2805 u102 102) u114 114) u126 126),Z6206,(R (R (R Z2805 u102 102) u114 114) u126 126),(R (R (R Z2805 u102 102) u114 114) u126 126)⟩⟩,⟨⟨(R u1 Z182 1),Z3875,(R Z7565 u64 64),(R u1 Z182 1)⟩,⟨Z1114,Z4726,Z1114,Z1114⟩,⟨(R u57 Z2095 57),(R (R Z5482 u109 109) u114 114),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2943 121),Z6454,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4158 u109 109),Z7821,(R u65 Z418 65)⟩,⟨Z1302,(R (R (R Z5004 u15 15) u103 103) u109 109),Z1302,Z1302⟩,⟨Z2276,(R (R Z5697 u102 102) u114 114),Z2276,Z2276⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6732,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u110 (R u78 Z685 78) 110),Z4316,(R u110 (R u78 Z685 78) 110),(R u110 (R u78 Z685 78) 110)⟩,⟨(R u78 Z1534 78),(R (R Z5181 u114 114) u126 126),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2669,Z5865,Z2669,Z2669⟩,⟨Z3469,Z7042,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3737,Z7405,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z978 4),Z4606,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1854 68),(R (R Z5369 u90 90) u103 103),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2847 117),Z6274,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R Z250 u14 14),Z3915,(R Z7622 u64 64),(R Z250 u14 14)⟩,⟨Z1141,(R (R Z4921 u15 15) u90 90),Z1141,Z1141⟩,⟨(R u106 Z2176 106),Z5507,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u57 Z3010 57),Z6514,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R Z518 u15 15),(R Z4190 u90 90),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1375,(R (R Z5042 u15 15) u114 114),Z1375,Z1375⟩,⟨(R u48 Z2407 48),(R (R (R Z5730 u103 103) u109 109) u126 126),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨(R u95 Z3257 95),Z6826,(R u95 Z3257 95),(R u95 Z3257 95)⟩⟩,⟨⟨Z733,(R Z4364 u126 126),Z733,Z733⟩,⟨(R u95 Z1598 95),(R Z5211 u103 103),(R u95 Z1598 95),(R u95 Z1598 95)⟩,⟨Z2699,Z5978,Z2699,Z2699⟩,⟨Z3530,Z7112,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3786,Z7461,(R u4 Z143 4)⟩,⟨(R u68 Z1015 68),(R Z4647 u109 109),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1940,(R (R (R Z5406 u90 90) u114 114) u126 126),Z1940,Z1940⟩,⟨Z2904,Z6340,Z2904,Z2904⟩⟩,⟨⟨Z334,(R Z4066 u15 15),Z7675,Z334⟩,⟨Z1185,(R (R (R Z4946 u15 15) u90 90) u114 114),Z1185,Z1185⟩,⟨Z2210,(R Z5562 u109 109),Z2210,Z2210⟩,⟨Z3050,Z6602,Z3050,Z3050⟩⟩,⟨⟨(R u4 Z557 4),Z4238,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1409,Z5059,Z1409,Z1409⟩,⟨(R u48 Z2472 48),(R Z5792 u109 109),(R u48 Z2472 48),(R u48 Z2472 48)⟩,⟨Z3341,Z6911,Z3341,Z3341⟩⟩,⟨⟨(R u95 Z750 95),Z4410,(R u95 Z750 95),(R u95 Z750 95)⟩,⟨(R u96 Z1647 96),(R (R Z5260 u103 103) u109 109),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u53 Z2727 53),Z6054,(R u53 Z2727 53),(R u53 Z2727 53)⟩,⟨Z3574,(R Z7166 u64 64),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3832,Z7494,(R u68 Z163 68)⟩,⟨Z1079,Z4700,Z1079,Z1079⟩,⟨Z2031,Z5430,Z2031,Z2031⟩,⟨(R u57 Z2927 57),(R Z6397 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4115 u15 15) u126 126),Z7745,(R u68 Z372 68)⟩,⟨(R u96 Z1222 96),(R (R Z4967 u15 15) u102 102),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2236,(R (R Z5660 u102 102) u103 103),Z2236,Z2236⟩,⟨Z3094,Z6662,Z3094,Z3094⟩⟩,⟨⟨Z599,(R (R Z4290 u90 90) u114 114),Z599,Z599⟩,⟨(R Z1469 u31 31),(R Z5094 u109 109),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨Z2623,(R (R Z5833 u109 109) u126 126),Z2623,Z2623⟩,⟨Z3390,Z6977,Z3390,Z3390⟩⟩,⟨⟨Z869,(R Z4500 u102 102),Z869,Z869⟩,⟨(R Z1734 u42 42),(R (R Z5301 u114 114) u126 126),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u117 Z2748 117),Z6130,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3613,Z7232,Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3637,(R Z7247 u64 64),(R u1 Z8 1)⟩,⟨Z885,(R (R Z4508 u102 102) u126 126),Z885,Z885⟩,⟨Z1773,Z5306,Z1773,Z1773⟩,⟨(R u53 Z2754 53),Z6158,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z168 68),Z3841,(R Z7511 u64 64),(R u68 Z168 68)⟩,⟨Z1090,Z4706,Z1090,Z1090⟩,⟨Z2042,(R Z5453 u102 102),Z2042,Z2042⟩,⟨(R u121 Z2932 121),Z6406,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z384,(R Z4120 u15 15),Z7756,Z384⟩,⟨Z1235,(R Z4975 u15 15),Z1235,Z1235⟩,⟨Z2241,(R Z5677 u102 102),Z2241,Z2241⟩,⟨Z3099,Z6678,Z3099,Z3099⟩⟩,⟨⟨(R u78 Z626 78),(R Z4295 u90 90),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1498,(R Z5107 u109 109),Z1498,Z1498⟩,⟨Z2649,(R Z5853 u114 114),Z2649,Z2649⟩,⟨Z3418,(R Z7000 u64 64),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3691,(R Z7342 u64 64),(R u65 Z26 65)⟩,⟨Z942,(R Z4542 u103 103),Z942,Z942⟩,⟨(R u4 Z1827 4),(R (R Z5338 u90 90) u126 126),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2817 53),Z6226,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z206 65),Z3880,Z7576,(R u65 Z206 65)⟩,⟨Z1123,(R Z4731 u126 126),Z1123,Z1123⟩,⟨(R u121 Z2123 121),(R Z5494 u114 114),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2948 57),Z6482,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4174,(R Z7832 u64 64),(R u65 Z431 65)⟩,⟨Z1313,(R (R Z5021 u15 15) u109 109),Z1313,Z1313⟩,⟨Z2308,(R (R Z5705 u102 102) u126 126),Z2308,Z2308⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z6778 u64 64),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u78 Z690 78),Z4334,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u96 (R u95 Z1583 95) 96),Z5186,(R u96 (R u95 Z1583 95) 96),(R u96 (R u95 Z1583 95) 96)⟩,⟨Z2677,Z5870,Z2677,Z2677⟩,⟨Z3488,Z7070,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3758,Z7423,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z987 4),Z4618,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1863 68),(R (R Z5384 u90 90) u114 114),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R Z2881 u64 64),Z6294,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R Z277 u102 102),(R Z4050 u15 15),Z7637,(R Z277 u102 102)⟩,⟨Z1158,(R (R Z4931 u15 15) u114 114),Z1158,Z1158⟩,⟨(R u106 Z2182 106),(R Z5527 u102 102),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u57 Z3015 57),(R Z6530 u64 64),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z538,Z4199,Z538,Z538⟩,⟨(R u95 Z1384 95),(R Z5047 u15 15),(R u95 Z1384 95),(R u95 Z1384 95)⟩,⟨Z2418,(R (R (R Z5741 u103 103) u114 114) u126 126),Z2418,Z2418⟩,⟨(R u96 Z3308 96),(R Z6847 u64 64),(R u96 Z3308 96),(R u96 Z3308 96)⟩⟩,⟨⟨(R u95 Z739 95),(R Z4374 u102 102),(R u95 Z739 95),(R u95 Z739 95)⟩,⟨(R u96 (R u95 Z1636 95) 96),(R Z5224 u103 103),(R u96 (R u95 Z1636 95) 96),(R u96 (R u95 Z1636 95) 96)⟩,⟨(R Z2713 u114 114),Z6002,(R Z2713 u114 114),(R Z2713 u114 114)⟩,⟨Z3543,Z7134,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3799,Z7469,(R u4 Z152 4)⟩,⟨(R u53 Z1030 53),(R Z4680 u114 114),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1981,(R Z5411 u90 90),Z1981,Z1981⟩,⟨Z2909,Z6350,Z2909,Z2909⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4097 u15 15) u114 114),(R Z7687 u64 64),(R u4 Z345 4)⟩,⟨(R Z1203 u32 32),(R (R Z4951 u15 15) u90 90),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2220,(R (R Z5575 u114 114) u126 126),Z2220,Z2220⟩,⟨(R Z3075 u64 64),(R Z6626 u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u4 Z566 4),Z4252,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1420 u32 32),(R Z5074 u90 90),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z5803 u114 114),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3357,Z6934,Z3357,Z3357⟩⟩,⟨⟨(R u96 (R u78 Z787 78) 96),Z4418,(R u96 (R u78 Z787 78) 96),(R u96 (R u78 Z787 78) 96)⟩,⟨(R u96 Z1652 96),(R Z5277 u109 109),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u53 Z2736 53),Z6078,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3582,Z7191,Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3644,(R Z7256 u64 64),(R u1 Z12 1)⟩,⟨(R Z911 u90 90),(R Z4512 u102 102),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z1789,Z5311,Z1789,Z1789⟩,⟨(R u53 Z2758 53),Z6174,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z172 68),Z3860,(R Z7521 u64 64),(R u68 Z172 68)⟩,⟨Z1098,(R Z4716 u126 126),Z1098,Z1098⟩,⟨Z2053,(R (R Z5462 u103 103) u126 126),Z2053,Z2053⟩,⟨(R u121 Z2936 121),Z6426,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4128 u90 90),Z7766,(R u1 Z395 1)⟩,⟨(R u121 Z1274 121),(R (R (R Z4991 u15 15) u102 102) u103 103),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2250,(R (R Z5684 u102 102) u109 109),Z2250,Z2250⟩,⟨Z3103,Z6702,Z3103,Z3103⟩⟩,⟨⟨(R u78 Z633 78),(R Z4303 u90 90),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1509,Z5114,Z1509,Z1509⟩,⟨Z2661,(R Z5857 u114 114),Z2661,Z2661⟩,⟨Z3425,Z7025,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3726,(R Z7387 u64 64),(R u65 Z30 65)⟩,⟨Z966,(R (R Z4548 u103 103) u126 126),Z966,Z966⟩,⟨(R u4 Z1834 4),(R (R (R Z5355 u90 90) u102 102) u109 109),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2821 53),Z6238,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z213 65),Z3884,(R Z7587 u64 64),(R u65 Z213 65)⟩,⟨Z1127,(R Z4906 u15 15),Z1127,Z1127⟩,⟨(R u106 Z2166 106),(R Z5498 u114 114),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u57 Z2955 57),(R Z6490 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z464 u42 42),Z4180,(R Z7842 u64 64),(R Z464 u42 42)⟩,⟨(R Z1364 u31 31),(R (R Z5027 u15 15) u126 126),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R Z2319 u46 46),(R (R Z5719 u103 103) u114 114),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R (R Z3234 u31 31) u64 64),(R Z6792 u64 64),(R (R Z3234 u31 31) u64 64),(R (R Z3234 u31 31) u64 64)⟩⟩,⟨⟨(R u110 (R u78 Z694 78) 110),(R Z4348 u114 114),(R u110 (R u78 Z694 78) 110),(R u110 (R u78 Z694 78) 110)⟩,⟨(R u96 (R u95 Z1587 95) 96),Z5191,(R u96 (R u95 Z1587 95) 96),(R u96 (R u95 Z1587 95) 96)⟩,⟨Z2681,Z5923,Z2681,Z2681⟩,⟨Z3495,Z7079,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3763,(R Z7433 u64 64),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1002 68),(R Z4638 u109 109),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u53 Z1885 53),(R (R Z5393 u90 90) u109 109),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2892,Z6310,Z2892,Z2892⟩⟩,⟨⟨(R Z303 u15 15),(R (R Z4058 u15 15) u90 90),Z7649,(R Z303 u15 15)⟩,⟨Z1165,(R Z4936 u15 15),Z1165,Z1165⟩,⟨Z2193,(R Z5537 u103 103),Z2193,Z2193⟩,⟨(R u121 Z3029 121),Z6542,(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨Z544,(R Z4212 u103 103),Z544,Z544⟩,⟨Z1391,(R Z5051 u15 15),Z1391,Z1391⟩,⟨(R (R Z2450 u109 109) u112 112),(R Z5747 u103 103),(R (R Z2450 u109 109) u112 112),(R (R Z2450 u109 109) u112 112)⟩,⟨Z3323,(R Z6877 u64 64),Z3323,Z3323⟩⟩,⟨⟨(R u95 Z743 95),Z4388,(R u95 Z743 95),(R u95 Z743 95)⟩,⟨(R u96 (R u95 Z1640 95) 96),Z5231,(R u96 (R u95 Z1640 95) 96),(R u96 (R u95 Z1640 95) 96)⟩,⟨Z2717,Z6022,Z2717,Z2717⟩,⟨Z3548,Z7150,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3808,Z7477,(R u4 Z156 4)⟩,⟨(R u53 Z1041 53),(R (R Z4686 u114 114) u126 126),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1990,(R (R Z5415 u90 90) u126 126),Z1990,Z1990⟩,⟨(R u57 Z2916 57),Z6364,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4106 u15 15),(R Z7711 u64 64),(R u4 Z352 4)⟩,⟨(R u96 Z1210 96),(R Z4957 u15 15),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2226,Z5580,Z2226,Z2226⟩,⟨Z3086,Z6642,Z3086,Z3086⟩⟩,⟨⟨(R u68 Z581 68),(R Z4259 u90 90),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1429,(R (R Z5082 u90 90) u114 114),Z1429,Z1429⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5814 u126 126),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3376,(R Z6945 u64 64),Z3376,Z3376⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4482 u102 102) u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1677 1),(R Z5288 u109 109),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u117 Z2740 117),(R Z6100 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3589,(R Z7201 u64 64),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3651,Z7280,(R u1 Z16 1)⟩,⟨Z917,(R (R Z4524 u103 103) u109 109),Z917,Z917⟩,⟨(R Z1813 u103 103),(R (R Z5319 u90 90) u109 109),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u53 Z2762 53),Z6190,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u1 Z176 1),Z3868,(R Z7551 u64 64),(R u1 Z176 1)⟩,⟨Z1105,(R Z4722 u126 126),Z1105,Z1105⟩,⟨(R (R Z2081 u103 103) u112 112),Z5477,(R (R Z2081 u103 103) u112 112),(R (R Z2081 u103 103) u112 112)⟩,⟨(R u121 Z2940 121),(R Z6446 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4146 u103 103),(R Z7816 u64 64),(R u1 Z402 1)⟩,⟨Z1289,(R (R (R Z5000 u15 15) u102 102) u126 126),Z1289,Z1289⟩,⟨(R u106 Z2270 106),(R (R Z5694 u102 102) u114 114),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6716,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u110 (R u78 Z682 78) 110),(R Z4310 u90 90),(R u110 (R u78 Z682 78) 110),(R u110 (R u78 Z682 78) 110)⟩,⟨(R (R Z1526 u14 14) u32 32),(R Z5163 u126 126),(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨Z2666,(R Z5861 u114 114),Z2666,Z2666⟩,⟨Z3441,(R Z7035 u64 64),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3732,Z7398,(R u65 Z34 65)⟩,⟨Z970,(R Z4598 u114 114),Z970,Z970⟩,⟨(R u68 Z1848 68),(R (R (R Z5361 u90 90) u102 102) u126 126),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2836 117),Z6262,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z225,Z3907,(R Z7611 u64 64),Z225⟩,⟨Z1132,(R Z4918 u15 15),Z1132,Z1132⟩,⟨(R u110 (R u106 Z2173 106) 110),(R Z5504 u126 126),(R u110 (R u106 Z2173 106) 110),(R u110 (R u106 Z2173 106) 110)⟩,⟨(R u57 Z3001 57),Z6494,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R Z514 u15 15),Z4186,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u95 Z1372 95),(R (R Z5033 u15 15) u109 109),(R u95 Z1372 95),(R u95 Z1372 95)⟩,⟨(R u48 Z2403 48),(R Z5724 u103 103),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨(R u95 Z3246 95),Z6808,(R u95 Z3246 95),(R u95 Z3246 95)⟩⟩,⟨⟨(R u110 (R u78 Z698 78) 110),Z4358,(R u110 (R u78 Z698 78) 110),(R u110 (R u78 Z698 78) 110)⟩,⟨(R u95 Z1591 95),(R (R Z5206 u90 90) u126 126),(R u95 Z1591 95),(R u95 Z1591 95)⟩,⟨Z2691,Z5966,Z2691,Z2691⟩,⟨Z3503,Z7087,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3780,(R Z7443 u64 64),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1010 68),(R (R Z4643 u109 109) u126 126),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1928,(R (R Z5403 u90 90) u114 114),Z1928,Z1928⟩,⟨Z2901,Z6326,Z2901,Z2901⟩⟩,⟨⟨(R Z330 u103 103),(R Z4062 u15 15),(R Z7666 u64 64),(R Z330 u103 103)⟩,⟨Z1178,(R (R (R Z4941 u15 15) u90 90) u103 103),Z1178,Z1178⟩,⟨Z2202,(R Z5551 u109 109),Z2202,Z2202⟩,⟨(R u121 Z3039 121),Z6562,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4230 u114 114),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1398,(R Z5055 u15 15),Z1398,Z1398⟩,⟨(R u48 Z2459 48),(R Z5751 u103 103),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3335,Z6898,Z3335,Z3335⟩⟩,⟨⟨(R u95 Z747 95),Z4402,(R u95 Z747 95),(R u95 Z747 95)⟩,⟨(R u96 Z1644 96),(R (R Z5247 u102 102) u103 103),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u53 Z2724 53),Z6042,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3568,Z7160,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3828,(R Z7487 u64 64),(R u68 Z160 68)⟩,⟨(R u117 Z1067 117),(R Z4691 u114 114),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2001,(R Z5423 u109 109),Z2001,Z2001⟩,⟨(R u57 Z2921 57),Z6382,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4112 u15 15),(R Z7726 u64 64),(R u68 Z366 68)⟩,⟨(R u96 Z1217 96),(R Z4962 u15 15),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2233,Z5585,Z2233,Z2233⟩,⟨Z3090,(R Z6650 u64 64),Z3090,Z3090⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4272 u90 90) u103 103),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1444 u90 90),(R Z5087 u90 90),(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨Z2582,(R (R Z5827 u109 109) u114 114),Z2582,Z2582⟩,⟨Z3384,Z6968,Z3384,Z3384⟩⟩,⟨⟨(R u65 Z845 65),(R Z4493 u102 102),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1712,(R Z5298 u114 114),Z1712,Z1712⟩,⟨(R u117 Z2744 117),Z6118,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3596,(R Z7214 u64 64),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3682,(R Z7292 u64 64),(R u65 Z22 65)⟩,⟨Z935,(R Z4534 u103 103),Z935,Z935⟩,⟨(R Z1817 u103 103),(R Z5326 u90 90),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u53 Z2807 53),Z6210,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u1 Z186 1),Z3876,(R Z7566 u64 64),(R u1 Z186 1)⟩,⟨Z1115,Z4727,Z1115,Z1115⟩,⟨(R u57 Z2099 57),(R Z5483 u109 109),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2944 121),Z6456,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4166 u114 114),(R Z7822 u64 64),(R u65 Z424 65)⟩,⟨Z1305,(R (R Z5008 u15 15) u103 103),Z1305,Z1305⟩,⟨Z2278,(R Z5699 u102 102),Z2278,Z2278⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6734,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u78 Z686 78),(R Z4322 u102 102),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u96 (R u78 Z1540 78) 96),(R Z5182 u114 114),(R u96 (R u78 Z1540 78) 96),(R u96 (R u78 Z1540 78) 96)⟩,⟨Z2670,(R Z5866 u126 126),Z2670,Z2670⟩,⟨Z3470,Z7047,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3738,(R Z7410 u64 64),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z980 4),Z4608,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1857 68),(R (R Z5370 u90 90) u103 103),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R Z2857 u103 103),Z6282,(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨Z251,(R Z3926 u102 102),(R Z7626 u64 64),Z251⟩,⟨(R Z1151 u31 31),(R Z4922 u15 15),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨(R u106 Z2177 106),(R Z5508 u126 126),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u57 Z3011 57),Z6522,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z526,Z4194,Z526,Z526⟩,⟨Z1377,(R (R Z5043 u15 15) u114 114),Z1377,Z1377⟩,⟨(R u48 Z2409 48),(R (R Z5731 u103 103) u109 109),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3258,(R Z6828 u64 64),Z3258,Z3258⟩⟩,⟨⟨(R u95 Z734 95),Z4365,(R u95 Z734 95),(R u95 Z734 95)⟩,⟨(R u95 Z1605 95),(R Z5214 u109 109),(R u95 Z1605 95),(R u95 Z1605 95)⟩,⟨Z2700,Z5982,Z2700,Z2700⟩,⟨Z3531,Z7115,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3787,Z7462,(R u4 Z144 4)⟩,⟨(R u68 Z1016 68),(R Z4648 u109 109),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z1945 u46 46),(R (R Z5407 u90 90) u114 114),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2905,Z6342,Z2905,Z2905⟩⟩,⟨⟨(R u4 Z335 4),(R Z4067 u15 15),Z7676,(R u4 Z335 4)⟩,⟨Z1186,(R (R Z4947 u15 15) u90 90),Z1186,Z1186⟩,⟨Z2212,(R (R Z5564 u109 109) u126 126),Z2212,Z2212⟩,⟨Z3052,Z6606,Z3052,Z3052⟩⟩,⟨⟨(R u4 Z560 4),Z4242,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1410,Z5070,Z1410,Z1410⟩,⟨(R (R u48 (R Z2475 u46 46) 48) u64 64),(R Z5793 u109 109),(R (R u48 (R Z2475 u46 46) 48) u64 64),(R (R u48 (R Z2475 u46 46) 48) u64 64)⟩,⟨Z3351,Z6914,Z3351,Z3351⟩⟩,⟨⟨(R u95 Z751 95),(R Z4413 u126 126),(R u95 Z751 95),(R u95 Z751 95)⟩,⟨(R u96 Z1648 96),(R Z5264 u103 103),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u53 Z2728 53),Z6058,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3575,(R Z7171 u64 64),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3833,(R Z7500 u64 64),(R u68 Z164 68)⟩,⟨Z1081,(R Z4701 u126 126),Z1081,Z1081⟩,⟨(R u48 Z2032 48),(R (R Z5443 u102 102) u103 103),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u57 Z2928 57),(R Z6398 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4116 u15 15) u126 126),(R Z7747 u64 64),(R u68 Z373 68)⟩,⟨(R u96 Z1223 96),(R (R Z4968 u15 15) u103 103),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2237,(R (R (R Z5661 u102 102) u103 103) u126 126),Z2237,Z2237⟩,⟨Z3095,Z6666,Z3095,Z3095⟩⟩,⟨⟨Z618,(R (R Z4291 u90 90) u114 114),Z618,Z618⟩,⟨Z1472,(R Z5096 u114 114),Z1472,Z1472⟩,⟨Z2634,(R Z5834 u109 109),Z2634,Z2634⟩,⟨Z3412,(R Z6981 u64 64),Z3412,Z3412⟩⟩,⟨⟨Z873,(R Z4502 u102 102),Z873,Z873⟩,⟨(R Z1736 u42 42),(R Z5302 u114 114),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u117 Z2750 117),Z6138,(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3620,Z7235,Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3639,Z7250,(R u1 Z9 1)⟩,⟨Z887,(R Z4509 u102 102),Z887,Z887⟩,⟨Z1782,(R Z5308 u126 126),Z1782,Z1782⟩,⟨(R u53 Z2755 53),Z6162,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z169 68),Z3854,Z7512,(R u68 Z169 68)⟩,⟨Z1093,Z4707,Z1093,Z1093⟩,⟨(R u48 Z2044 48),(R (R Z5456 u103 103) u109 109),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u121 Z2933 121),Z6410,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z387,Z4122,(R Z7758 u64 64),Z387⟩,⟨(R u57 Z1239 57),(R Z4976 u15 15),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2242,(R (R Z5678 u102 102) u126 126),Z2242,Z2242⟩,⟨Z3100,Z6682,Z3100,Z3100⟩⟩,⟨⟨(R u78 Z627 78),(R Z4296 u90 90),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z1500,(R Z5109 u114 114),Z1500,Z1500⟩,⟨Z2658,(R Z5854 u114 114),Z2658,Z2658⟩,⟨Z3420,(R Z7015 u64 64),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3718,(R Z7352 u64 64),(R u65 Z27 65)⟩,⟨Z947,(R Z4544 u103 103),Z947,Z947⟩,⟨(R u4 Z1828 4),(R Z5339 u90 90),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2818 53),(R Z6230 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z207 65),Z3881,(R Z7577 u64 64),(R u65 Z207 65)⟩,⟨Z1124,(R Z4732 u126 126),Z1124,Z1124⟩,⟨(R u121 Z2125 121),(R Z5495 u114 114),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2950 57),Z6484,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z436,Z4175,Z7834,Z436⟩,⟨Z1341,(R Z5024 u15 15),Z1341,Z1341⟩,⟨Z2313,(R Z5706 u102 102),Z2313,Z2313⟩,⟨Z3211,Z6779,Z3211,Z3211⟩⟩,⟨⟨(R u110 (R u78 Z691 78) 110),Z4336,(R u110 (R u78 Z691 78) 110),(R u110 (R u78 Z691 78) 110)⟩,⟨(R u96 (R u95 Z1584 95) 96),(R Z5188 u126 126),(R u96 (R u95 Z1584 95) 96),(R u96 (R u95 Z1584 95) 96)⟩,⟨Z2678,(R Z5871 u126 126),Z2678,Z2678⟩,⟨Z3489,Z7071,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3759,Z7428,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z989 4),Z4620,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1864 68),(R Z5389 u90 90),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R Z2883 u64 64),Z6298,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z281,(R Z4054 u15 15),Z7640,Z281⟩,⟨(R u95 Z1160 95),(R Z4933 u15 15),(R u95 Z1160 95),(R u95 Z1160 95)⟩,⟨(R u106 Z2186 106),(R (R Z5530 u102 102) u126 126),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u121 Z3026 121),(R Z6531 u64 64),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z540,Z4200,Z540,Z540⟩,⟨(R u95 Z1385 95),(R Z5048 u15 15),(R u95 Z1385 95),(R u95 Z1385 95)⟩,⟨Z2446,(R (R Z5742 u103 103) u114 114),Z2446,Z2446⟩,⟨(R (R Z3311 u112 112) u126 126),(R Z6862 u64 64),(R (R Z3311 u112 112) u126 126),(R (R Z3311 u112 112) u126 126)⟩⟩,⟨⟨Z740,(R Z4376 u102 102),Z740,Z740⟩,⟨(R u96 (R u95 Z1637 95) 96),Z5226,(R u96 (R u95 Z1637 95) 96),(R u96 (R u95 Z1637 95) 96)⟩,⟨(R Z2714 u114 114),Z6006,(R Z2714 u114 114),(R Z2714 u114 114)⟩,⟨Z3545,(R Z7136 u64 64),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3801,Z7472,(R u4 Z153 4)⟩,⟨(R u53 Z1032 53),(R Z4682 u114 114),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1982,(R Z5412 u90 90),Z1982,Z1982⟩,⟨Z2910,Z6354,Z2910,Z2910⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4098 u15 15) u114 114),Z7689,(R u4 Z346 4)⟩,⟨Z1205,(R Z4952 u15 15),Z1205,Z1205⟩,⟨Z2222,(R Z5576 u114 114),Z2222,Z2222⟩,⟨(R Z3077 u64 64),(R Z6628 u64 64),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4254 u90 90),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u96 Z1425 96),(R (R Z5076 u90 90) u102 102),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z5805 u114 114) u126 126),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3359,Z6935,Z3359,Z3359⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),Z4420,(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨(R u96 Z1658 96),(R Z5283 u126 126),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u117 Z2737 117),Z6082,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3583,Z7196,Z3583,Z3583⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3645,(R Z7271 u64 64),(R u1 Z13 1)⟩,⟨(R (R Z914 u90 90) u114 114),(R Z4518 u103 103),(R (R Z914 u90 90) u114 114),(R (R Z914 u90 90) u114 114)⟩,⟨Z1790,(R Z5312 u126 126),Z1790,Z1790⟩,⟨(R u53 Z2759 53),Z6178,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z173 68),Z3861,Z7528,(R u68 Z173 68)⟩,⟨Z1100,Z4718,Z1100,Z1100⟩,⟨(R (R (R Z2077 u102 102) u103 103) u112 112),(R Z5463 u103 103),(R (R (R Z2077 u102 102) u103 103) u112 112),(R (R (R Z2077 u102 102) u103 103) u112 112)⟩,⟨(R u121 Z2937 121),Z6430,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u1 Z396 1),Z4130,(R Z7767 u64 64),(R u1 Z396 1)⟩,⟨(R u121 Z1279 121),(R (R Z4993 u15 15) u102 102),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u48 Z2259 48),(R (R (R Z5685 u102 102) u109 109) u126 126),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3104,(R Z6706 u64 64),Z3104,Z3104⟩⟩,⟨⟨(R Z651 u109 109),(R (R Z4306 u90 90) u126 126),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1518,(R (R Z5136 u102 102) u126 126),Z1518,Z1518⟩,⟨Z2662,(R (R Z5858 u114 114) u126 126),Z2662,Z2662⟩,⟨Z3427,(R Z7026 u64 64),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3727,(R Z7391 u64 64),(R u65 Z31 65)⟩,⟨Z967,(R Z4550 u103 103),Z967,Z967⟩,⟨(R u4 Z1836 4),(R (R (R Z5357 u90 90) u102 102) u114 114),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2822 53),Z6246,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z214 65),Z3885,Z7589,(R u65 Z214 65)⟩,⟨Z1128,(R Z4907 u15 15),Z1128,Z1128⟩,⟨(R u110 (R u106 Z2167 106) 110),Z5500,(R u110 (R u106 Z2167 106) 110),(R u110 (R u106 Z2167 106) 110)⟩,⟨(R u121 (R u106 Z2975 106) 121),(R Z6491 u64 64),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R Z4182 u126 126),(R Z7847 u64 64),(R (R Z466 u14 14) u42 42)⟩,⟨(R Z1367 u31 31),(R Z5028 u15 15),(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨(R Z2320 u46 46),(R Z5720 u103 103),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R (R Z3235 u31 31) u64 64),Z6793,(R (R Z3235 u31 31) u64 64),(R (R Z3235 u31 31) u64 64)⟩⟩,⟨⟨(R u78 Z695 78),Z4350,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u96 (R u95 Z1588 95) 96),(R Z5192 u126 126),(R u96 (R u95 Z1588 95) 96),(R u96 (R u95 Z1588 95) 96)⟩,⟨Z2683,Z5954,Z2683,Z2683⟩,⟨Z3496,Z7080,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3775,Z7434,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1004 68),(R Z4640 u109 109),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u53 Z1888 53),(R (R Z5394 u90 90) u109 109),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2895,Z6318,Z2895,Z2895⟩⟩,⟨⟨(R Z306 u15 15),(R (R Z4059 u15 15) u90 90),(R Z7651 u64 64),(R Z306 u15 15)⟩,⟨(R u95 Z1169 95),(R (R Z4937 u15 15) u90 90),(R u95 Z1169 95),(R u95 Z1169 95)⟩,⟨Z2194,(R Z5539 u103 103),Z2194,Z2194⟩,⟨(R u121 Z3036 121),Z6546,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z545,Z4218,Z545,Z545⟩,⟨Z1394,(R (R Z5052 u15 15) u126 126),Z1394,Z1394⟩,⟨(R (R (R Z2451 u103 103) u109 109) u112 112),(R (R Z5748 u103 103) u126 126),(R (R (R Z2451 u103 103) u109 109) u112 112),(R (R (R Z2451 u103 103) u109 109) u112 112)⟩,⟨Z3327,(R Z6882 u64 64),Z3327,Z3327⟩⟩,⟨⟨Z744,(R Z4392 u109 109),Z744,Z744⟩,⟨(R u96 (R u95 Z1641 95) 96),Z5232,(R u96 (R u95 Z1641 95) 96),(R u96 (R u95 Z1641 95) 96)⟩,⟨(R Z2718 u114 114),(R Z6026 u64 64),(R Z2718 u114 114),(R Z2718 u114 114)⟩,⟨Z3550,(R Z7151 u64 64),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3823,(R Z7478 u64 64),(R u4 Z157 4)⟩,⟨(R u117 Z1053 117),(R (R Z4688 u114 114) u126 126),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1995,(R Z5416 u90 90),Z1995,Z1995⟩,⟨(R u57 Z2917 57),Z6370,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4108 u15 15),(R Z7717 u64 64),(R u4 Z353 4)⟩,⟨Z1212,(R (R Z4958 u15 15) u109 109),Z1212,Z1212⟩,⟨Z2228,(R Z5582 u126 126),Z2228,Z2228⟩,⟨Z3087,Z6644,Z3087,Z3087⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4266 u90 90) u102 102),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1430,(R Z5083 u90 90),Z1430,Z1430⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5816 u126 126),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3378,Z6946,Z3378,Z3378⟩⟩,⟨⟨Z833,(R (R Z4484 u102 102) u109 109),Z833,Z833⟩,⟨(R u65 Z1689 65),(R Z5289 u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u117 Z2741 117),Z6106,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3591,Z7202,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3671,(R Z7282 u64 64),(R u1 Z18 1)⟩,⟨Z922,(R (R Z4530 u103 103) u114 114),Z922,Z922⟩,⟨(R Z1814 u103 103),(R (R Z5321 u90 90) u114 114),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u53 Z2763 53),Z6194,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u1 Z180 1),Z3873,(R Z7556 u64 64),(R u1 Z180 1)⟩,⟨Z1108,(R Z4724 u126 126),Z1108,Z1108⟩,⟨(R (R Z2082 u102 102) u112 112),Z5478,(R (R Z2082 u102 102) u112 112),(R (R Z2082 u102 102) u112 112)⟩,⟨(R u121 Z2941 121),(R Z6448 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4148 u103 103),(R Z7817 u64 64),(R u1 Z405 1)⟩,⟨Z1299,(R (R Z5001 u15 15) u102 102),Z1299,Z1299⟩,⟨(R u106 Z2271 106),(R (R Z5695 u102 102) u114 114),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6719,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4312 u90 90),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u96 Z1528 96),(R (R Z5170 u109 109) u126 126),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2667,(R (R Z5862 u114 114) u126 126),Z2667,Z2667⟩,⟨Z3445,(R Z7036 u64 64),Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z35,Z3733,Z7400,Z35⟩,⟨(R u4 Z973 4),(R Z4600 u114 114),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1851 68),(R (R Z5362 u90 90) u102 102),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2843 117),Z6266,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z228,(R Z3910 u90 90),(R Z7617 u64 64),Z228⟩,⟨Z1135,(R (R Z4919 u15 15) u126 126),Z1135,Z1135⟩,⟨(R u110 (R u106 Z2174 106) 110),Z5505,(R u110 (R u106 Z2174 106) 110),(R u110 (R u106 Z2174 106) 110)⟩,⟨(R u57 Z3002 57),Z6502,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R Z515 u15 15),Z4187,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u95 Z1373 95),(R (R (R Z5034 u15 15) u109 109) u126 126),(R u95 Z1373 95),(R u95 Z1373 95)⟩,⟨(R u48 Z2404 48),(R (R Z5728 u103 103) u109 109),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨(R u95 Z3247 95),(R Z6817 u64 64),(R u95 Z3247 95),(R u95 Z3247 95)⟩⟩,⟨⟨(R u78 Z699 78),(R Z4362 u126 126),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u95 Z1593 95),(R Z5207 u90 90),(R u95 Z1593 95),(R u95 Z1593 95)⟩,⟨Z2697,Z5970,Z2697,Z2697⟩,⟨Z3505,(R Z7094 u64 64),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3783,Z7447,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1012 68),(R (R Z4644 u109 109) u126 126),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1931,(R (R Z5404 u90 90) u114 114),Z1931,Z1931⟩,⟨Z2902,Z6330,Z2902,Z2902⟩⟩,⟨⟨(R Z332 u103 103),(R Z4064 u15 15),Z7667,(R Z332 u103 103)⟩,⟨Z1182,(R (R Z4943 u15 15) u90 90),Z1182,Z1182⟩,⟨Z2204,Z5558,Z2204,Z2204⟩,⟨(R u121 Z3040 121),(R Z6566 u64 64),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u4 Z554 4),Z4234,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1403,(R (R Z5056 u15 15) u126 126),Z1403,Z1403⟩,⟨(R u48 Z2461 48),(R (R Z5752 u103 103) u126 126),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3337,(R Z6900 u64 64),Z3337,Z3337⟩⟩,⟨⟨(R u95 Z748 95),Z4406,(R u95 Z748 95),(R u95 Z748 95)⟩,⟨(R u96 Z1645 96),(R Z5257 u102 102),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u53 Z2725 53),Z6046,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3570,Z7161,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3829,(R Z7488 u64 64),(R u68 Z161 68)⟩,⟨Z1070,(R Z4692 u114 114),Z1070,Z1070⟩,⟨Z2003,Z5428,Z2003,Z2003⟩,⟨(R u57 Z2922 57),Z6390,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4113 u15 15) u126 126),(R Z7731 u64 64),(R u68 Z367 68)⟩,⟨(R u96 Z1219 96),(R (R Z4964 u15 15) u126 126),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2234,(R Z5586 u126 126),Z2234,Z2234⟩,⟨Z3092,(R Z6652 u64 64),Z3092,Z3092⟩⟩,⟨⟨(R u68 Z592 68),(R Z4278 u90 90),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1447,Z5088,Z1447,Z1447⟩,⟨Z2585,(R (R Z5830 u109 109) u126 126),Z2585,Z2585⟩,⟨Z3385,(R Z6970 u64 64),Z3385,Z3385⟩⟩,⟨⟨(R u65 Z851 65),(R Z4494 u102 102),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1718,(R Z5299 u114 114),Z1718,Z1718⟩,⟨(R u117 Z2745 117),Z6122,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3599,Z7220,Z3599,Z3599⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3683,(R Z7306 u64 64),(R u65 Z23 65)⟩,⟨Z938,(R Z4536 u103 103),Z938,Z938⟩,⟨Z1818,(R (R Z5329 u90 90) u103 103),Z1818,Z1818⟩,⟨(R u53 Z2808 53),Z6214,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u1 Z187 1),Z3877,Z7567,(R u1 Z187 1)⟩,⟨Z1118,Z4728,Z1118,Z1118⟩,⟨(R u57 Z2100 57),(R Z5484 u109 109),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2945 121),Z6462,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4170,Z7824,(R u65 Z427 65)⟩,⟨Z1310,(R (R Z5009 u15 15) u103 103),Z1310,Z1310⟩,⟨(R u106 Z2282 106),(R (R Z5700 u102 102) u126 126),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R (R Z3179 u46 46) u64 64),Z6740,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u110 (R u78 Z687 78) 110),(R Z4324 u102 102),(R u110 (R u78 Z687 78) 110),(R u110 (R u78 Z687 78) 110)⟩,⟨(R u96 (R u95 Z1580 95) 96),Z5183,(R u96 (R u95 Z1580 95) 96),(R u96 (R u95 Z1580 95) 96)⟩,⟨Z2671,Z5867,Z2671,Z2671⟩,⟨Z3471,(R Z7052 u64 64),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3739,Z7417,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z982 4),Z4612,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1859 68),(R (R (R Z5371 u90 90) u103 103) u126 126),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2859,Z6286,Z2859,Z2859⟩⟩,⟨⟨(R Z254 u14 14),(R Z3930 u103 103),(R Z7631 u64 64),(R Z254 u14 14)⟩,⟨(R Z1153 u31 31),(R Z4923 u15 15),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R u106 Z2178 106),(R (R Z5521 u102 102) u103 103),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u57 Z3012 57),Z6524,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z529,Z4196,Z529,Z529⟩,⟨(R u95 Z1378 95),(R (R Z5044 u15 15) u114 114),(R u95 Z1378 95),(R u95 Z1378 95)⟩,⟨Z2412,(R (R Z5738 u103 103) u114 114),Z2412,Z2412⟩,⟨Z3295,Z6829,Z3295,Z3295⟩⟩,⟨⟨Z736,Z4366,Z736,Z736⟩,⟨(R u96 (R u95 Z1633 95) 96),(R Z5220 u126 126),(R u96 (R u95 Z1633 95) 96),(R u96 (R u95 Z1633 95) 96)⟩,⟨Z2701,Z5986,Z2701,Z2701⟩,⟨Z3534,(R Z7117 u64 64),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3789,Z7466,(R u4 Z145 4)⟩,⟨Z1018,(R Z4674 u114 114),Z1018,Z1018⟩,⟨(R Z1946 u46 46),(R Z5408 u90 90),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2906,(R Z6345 u64 64),Z2906,Z2906⟩⟩,⟨⟨(R u4 Z339 4),(R Z4068 u15 15),(R Z7677 u64 64),(R u4 Z339 4)⟩,⟨Z1189,(R (R Z4948 u15 15) u90 90),Z1189,Z1189⟩,⟨Z2213,(R Z5565 u109 109),Z2213,Z2213⟩,⟨Z3072,Z6610,Z3072,Z3072⟩⟩,⟨⟨(R u4 Z561 4),(R Z4246 u126 126),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1415 u32 32),(R Z5071 u126 126),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R (R u48 (R Z2477 u46 46) 48) u64 64),(R (R Z5794 u109 109) u126 126),(R (R u48 (R Z2477 u46 46) 48) u64 64),(R (R u48 (R Z2477 u46 46) 48) u64 64)⟩,⟨Z3352,Z6915,Z3352,Z3352⟩⟩,⟨⟨Z753,(R Z4414 u126 126),Z753,Z753⟩,⟨(R u96 Z1649 96),(R Z5265 u103 103),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u53 Z2729 53),Z6062,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3577,(R Z7172 u64 64),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3835,Z7501,(R u68 Z165 68)⟩,⟨Z1084,(R Z4702 u126 126),Z1084,Z1084⟩,⟨Z2033,(R Z5445 u102 102),Z2033,Z2033⟩,⟨(R u57 Z2929 57),(R Z6399 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4117 u15 15),Z7749,(R u68 Z377 68)⟩,⟨(R u96 Z1226 96),(R (R Z4971 u15 15) u109 109),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2238,(R (R Z5672 u102 102) u109 109),Z2238,Z2238⟩,⟨Z3096,(R Z6669 u64 64),Z3096,Z3096⟩⟩,⟨⟨Z619,(R (R Z4292 u90 90) u114 114),Z619,Z619⟩,⟨(R Z1473 u31 31),(R Z5100 u126 126),(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨Z2635,(R (R Z5835 u109 109) u126 126),Z2635,Z2635⟩,⟨Z3413,Z6982,Z3413,Z3413⟩⟩,⟨⟨Z875,(R Z4504 u102 102),Z875,Z875⟩,⟨(R (R Z1761 u102 102) u114 114),Z5303,(R (R Z1761 u102 102) u114 114),(R (R Z1761 u102 102) u114 114)⟩,⟨(R u117 Z2751 117),Z6142,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3632,(R Z7237 u64 64),Z3632,Z3632⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32740 ok32740)
